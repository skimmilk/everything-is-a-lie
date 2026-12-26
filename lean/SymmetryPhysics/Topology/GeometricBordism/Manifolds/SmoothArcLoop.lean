/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothOneManifoldArc

/-!
# Smooth Loop Closing on Compact Connected 1-Manifolds

Defines `PeriodicSmoothParam M` (a `P`-periodic `C^∞` local diffeomorphism `ℝ → M` injective on
`[0, P)` and surjective) and proves `SmoothArc.close_loop_periodic`: when a cluster point
`q ∉ γ.carrier` as `t → γ.T⁻` returns to the initial chart `V₀` on a connected Hausdorff smooth
1-manifold `M`, `γ` smoothly closes into a `PeriodicSmoothParam M`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-- A `P`-periodic `C^∞` local diffeomorphism `ℝ → M` that is injective on `[0, P)` and surjective. -/
structure PeriodicSmoothParam (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] where
  P : ℝ
  hP : 0 < P
  toFun : ℝ → M
  periodic : ∀ t : ℝ, toFun (t + P) = toFun t
  injOn_Ico : InjOn toFun (Ico 0 P)
  surjective : Surjective toFun
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ toFun
  localInv : ∀ t : ℝ, ∃ s : M → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ s (toFun t) ∧
    ∀ᶠ w in 𝓝 (toFun t), toFun (s w) = w

namespace SmoothArc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  {V₀ : SmoothIntervalChart M}

/-- When a cluster point `q ∉ γ.carrier` of `γ(t_n)` as `t_n → γ.T⁻` returns to the initial chart
`V₀` on a connected Hausdorff 1-manifold `M`, smoothly close the loop into a `PeriodicSmoothParam M`. -/
theorem close_loop_periodic [T2Space M] [ConnectedSpace M]
    (γ : SmoothArc V₀) {tSeq : ℕ → ℝ} (htSeq_mem : ∀ n, tSeq n ∈ Ioo (-1 / 2 : ℝ) γ.T)
    (htSeq_tend : Tendsto tSeq atTop (𝓝[<] γ.T))
    {q : M} (hqV₀ : q ∈ (V₀.carrier : Set M)) (hq_not_mem : q ∉ (γ.carrier : Set M))
    (hq_cl : ClusterPt q (Filter.map (fun n ↦ γ.val ⟨tSeq n, htSeq_mem n⟩) atTop)) :
    Nonempty (PeriodicSmoothParam M) := by
  classical
  let p₀ := V₀.val ⟨0, by norm_num, by norm_num⟩
  let S₀ : Set ℝ := {t | ∃ ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T, γ.val ⟨t, ht⟩ ∈ (V₀.carrier : Set M)}
  have hS₀_open : IsOpen S₀ := by
    obtain ⟨Uℝ, hUℝo, hUℝeq⟩ := isOpen_induced_iff.mp
      (V₀.carrier.isOpen.preimage (continuous_subtype_val.comp γ.toDiffeomorph.continuous))
    have hSeq : S₀ = Ioo (-1 / 2 : ℝ) γ.T ∩ Uℝ := by
      ext t; constructor
      · rintro ⟨ht, htV⟩; exact ⟨ht, show (⟨t, ht⟩ : iooOpen (-1 / 2) γ.T) ∈ Subtype.val ⁻¹' Uℝ by rw [hUℝeq]; exact htV⟩
      · rintro ⟨ht, htU⟩; exact ⟨ht, by have h : (⟨t, ht⟩ : iooOpen (-1 / 2) γ.T) ∈ Subtype.val ⁻¹' Uℝ := htU; rwa [hUℝeq] at h⟩
    rw [hSeq]; exact isOpen_Ioo.inter hUℝo
  have hq_le : (V₀.toDiffeomorph.symm ⟨q, hqV₀⟩).1 ≤ -1 / 2 := by
    by_contra hgt; push Not at hgt
    have hmem := γ.covers_right_V₀ _ ⟨hgt, (V₀.toDiffeomorph.symm ⟨q, hqV₀⟩).2.2⟩
    have hEq : V₀.val (V₀.toDiffeomorph.symm ⟨q, hqV₀⟩) = q := by unfold SmoothIntervalChart.val; simp
    exact hq_not_mem (hEq ▸ hmem)
  have hval_agree : ∀ (t : ℝ) (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)),
      γ.val ⟨t, ht.1, ht.2.trans γ.hT⟩ = V₀.val ⟨t, by linarith [ht.1], by linarith [ht.2]⟩ :=
    fun t ht ↦ γ.agree_V₀ t ht
  -- `γ` must exit `V₀` at some `tStar ∈ [0, γ.T)`
  have hex_notS₀ : ∃ tStar ∈ Ico (0 : ℝ) γ.T, tStar ∉ S₀ := by
    by_contra hall; push Not at hall
    have hIoo_sub : ∀ t (ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T), γ.val ⟨t, ht⟩ ∈ (V₀.carrier : Set M) := fun t ht ↦ by
      by_cases ht0 : 0 ≤ t
      · exact (hall t ⟨ht0, ht.2⟩).2
      · rw [hval_agree t ⟨ht.1, by linarith⟩]; exact (V₀.toDiffeomorph _).2
    let g_all := V₀.symmExt ∘ γ.extFun p₀
    obtain ⟨hg_cont, hg_inj⟩ := chart_coord_continuousOn_injOn γ V₀ le_rfl le_rfl hIoo_sub p₀
    have hg_id : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), g_all t = t := fun t ht ↦ by
      have ht_dom : t ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ht.1, ht.2.trans γ.hT⟩
      dsimp only [g_all]; rw [Function.comp_apply, γ.extFun_of_mem p₀ ht_dom, V₀.symmExt_of_mem (hIoo_sub t ht_dom)]
      have hEq : (⟨γ.val ⟨t, ht_dom⟩, hIoo_sub t ht_dom⟩ : V₀.carrier) =
          V₀.toDiffeomorph ⟨t, by linarith [ht.1], by linarith [ht.2]⟩ := Subtype.ext (hval_agree t ht)
      rw [hEq]; simp
    have hg_mono : StrictMonoOn g_all (Ioo (-1 / 2 : ℝ) γ.T) := by
      rcases strictMonoOn_or_strictAntiOn_Ioo' hg_cont hg_inj with hm | ha
      · exact hm
      · exfalso
        have hlt := ha ⟨by norm_num, by linarith [γ.hT]⟩ ⟨by norm_num, by linarith [γ.hT]⟩ (by norm_num : (0 : ℝ) < 1 / 4)
        change g_all (1 / 4) < g_all 0 at hlt
        rw [hg_id 0 ⟨by norm_num, by norm_num⟩, hg_id (1 / 4) ⟨by norm_num, by norm_num⟩] at hlt; linarith
    have hVopen : IsOpen ((Subtype.val : V₀.carrier → M) ''
        ((fun x : V₀.carrier ↦ (V₀.toDiffeomorph.symm x).1) ⁻¹' Iio (0 : ℝ))) :=
      V₀.carrier.isOpen.isOpenMap_subtype_val _
        (isOpen_Iio.preimage (continuous_subtype_val.comp V₀.toDiffeomorph.symm.continuous))
    have hq_lt0 : (V₀.toDiffeomorph.symm ⟨q, hqV₀⟩).1 < 0 := by linarith
    have hfreq := frequently_of_clusterPt' hq_cl (hVopen.mem_nhds ⟨⟨q, hqV₀⟩, hq_lt0, rfl⟩)
    have hev : ∀ᶠ n in atTop, 0 < tSeq n :=
      (tendsto_order.mp (htSeq_tend.mono_right nhdsWithin_le_nhds)).1 0 (by linarith [γ.hT])
    obtain ⟨n, ⟨⟨w, hw⟩, (hw0 : (V₀.toDiffeomorph.symm ⟨w, hw⟩).1 < 0), hwEq⟩, hpos⟩ :=
      (hfreq.and_eventually hev).exists
    have hval : g_all (tSeq n) = (V₀.toDiffeomorph.symm ⟨w, hw⟩).1 := by
      dsimp only [g_all]; rw [Function.comp_apply, γ.extFun_of_mem p₀ (htSeq_mem n),
        V₀.symmExt_of_mem (hIoo_sub _ (htSeq_mem n))]
      exact congrArg (fun z : V₀.carrier ↦ (V₀.toDiffeomorph.symm z).1) (Subtype.ext hwEq.symm)
    have hge0 : 0 < g_all (tSeq n) := by
      rw [← hg_id 0 ⟨by norm_num, by norm_num⟩]
      exact hg_mono ⟨by norm_num, by linarith [γ.hT]⟩ (htSeq_mem n) hpos
    linarith
  obtain ⟨tStar, htStarIco, htStarnotS⟩ := hex_notS₀
  -- Left exit `s_exit` of the initial component containing `0`, and `g_init` on `(-1/2, s_exit)`
  let s_exit := sInf (Icc (0 : ℝ) tStar ∩ S₀ᶜ)
  have hs_exit_mem : s_exit ∈ Icc (0 : ℝ) tStar ∩ S₀ᶜ :=
    (isClosed_Icc.inter hS₀_open.isClosed_compl).csInf_mem ⟨tStar, ⟨htStarIco.1, le_rfl⟩, htStarnotS⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
  have hs_exit_ge : (1 / 2 : ℝ) ≤ s_exit := by
    by_contra hlt; push Not at hlt
    exact hs_exit_mem.2 ⟨⟨by linarith [hs_exit_mem.1.1], hs_exit_mem.1.2.trans_lt htStarIco.2⟩,
      by rw [hval_agree s_exit ⟨by linarith [hs_exit_mem.1.1], hlt⟩]; exact (V₀.toDiffeomorph _).2⟩
  have hs_exit_ltT : s_exit < γ.T := hs_exit_mem.1.2.trans_lt htStarIco.2
  have hinit_in : ∀ s (hs : s ∈ Ioo (-1 / 2 : ℝ) s_exit),
      γ.val ⟨s, hs.1, hs.2.trans hs_exit_ltT⟩ ∈ (V₀.carrier : Set M) := fun s hs ↦ by
    rcases lt_or_ge s 0 with hneg | hnn
    · rw [hval_agree s ⟨hs.1, by linarith⟩]; exact (V₀.toDiffeomorph _).2
    · by_contra hsS
      exact not_lt_of_ge (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩
        (show s ∈ Icc (0 : ℝ) tStar ∩ S₀ᶜ from ⟨⟨hnn, hs.2.le.trans hs_exit_mem.1.2⟩, fun h ↦ hsS h.2⟩)) hs.2
  let g_init := V₀.symmExt ∘ γ.extFun p₀
  obtain ⟨hgi_cont, hgi_inj⟩ := chart_coord_continuousOn_injOn γ V₀ le_rfl hs_exit_ltT.le hinit_in p₀
  have hgi_id : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), g_init s = s := fun s hs ↦ by
    have hs' : s ∈ Ioo (-1 / 2 : ℝ) s_exit := ⟨hs.1, hs.2.trans_le hs_exit_ge⟩
    dsimp only [g_init]; rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨hs'.1, hs'.2.trans hs_exit_ltT⟩,
      V₀.symmExt_of_mem (hinit_in s hs')]
    have hEq : (⟨γ.val ⟨s, hs'.1, hs'.2.trans hs_exit_ltT⟩, hinit_in s hs'⟩ : V₀.carrier) =
        V₀.toDiffeomorph ⟨s, by linarith [hs.1], by linarith [hs.2]⟩ := Subtype.ext (hval_agree s hs)
    rw [hEq]; simp
  have hgi_mono : StrictMonoOn g_init (Ioo (-1 / 2 : ℝ) s_exit) := by
    rcases strictMonoOn_or_strictAntiOn_Ioo' hgi_cont hgi_inj with hm | ha
    · exact hm
    · exfalso
      have hlt := ha ⟨by norm_num, by linarith [hs_exit_ge]⟩ ⟨by norm_num, by linarith [hs_exit_ge]⟩ (by norm_num : (0 : ℝ) < 1 / 4)
      change g_init (1 / 4) < g_init 0 at hlt
      rw [hgi_id 0 ⟨by norm_num, by norm_num⟩, hgi_id (1 / 4) ⟨by norm_num, by norm_num⟩] at hlt; linarith
  have hgi_sup : sSup (g_init '' Ioo (0 : ℝ) s_exit) = 1 :=
    sSup_eq_one_of_exit_smooth γ V₀ (by norm_num) (by linarith [hs_exit_ge]) hs_exit_ltT
      (fun h ↦ hs_exit_mem.2 ⟨⟨by linarith [hs_exit_ge], hs_exit_ltT⟩, h⟩)
      (fun s hs ↦ hinit_in s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ by
        dsimp only [g_init]; rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨by linarith [hs.1], hs.2.trans hs_exit_ltT⟩,
          V₀.symmExt_of_mem (hinit_in s ⟨by linarith [hs.1], hs.2⟩)])
      (hgi_mono.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
  -- No bounded component of `S₀` after `s_exit`
  have hno_bounded : ∀ a b, s_exit ≤ a → a < b → b < γ.T → a ∉ S₀ → b ∉ S₀ →
      (∀ t ∈ Ioo a b, t ∈ S₀) → False := fun a b hsa hab hbT haS hbS hIooS ↦ by
    have hcov := chart_subset_range_of_bounded_component_smooth γ V₀ (by linarith) hab hbT
      (fun h ↦ haS ⟨⟨by linarith, hab.trans hbT⟩, h⟩) (fun h ↦ hbS ⟨⟨by linarith, hbT⟩, h⟩)
      (fun t ht ↦ (hIooS t ht).2)
    have h0V : γ.val ⟨0, by norm_num, by linarith [γ.hT]⟩ ∈ (V₀.carrier : Set M) := by
      rw [hval_agree 0 ⟨by norm_num, by norm_num⟩]; exact (V₀.toDiffeomorph _).2
    obtain ⟨t, htIoo, hteq⟩ := hcov h0V
    have h0eq : t.1 = 0 := congrArg Subtype.val (γ.toDiffeomorph.injective (Subtype.ext hteq))
    linarith [htIoo.1]
  -- Find the tail component `(r, γ.T)` of `S₀`
  have hfreq_q := frequently_of_clusterPt' hq_cl (V₀.carrier.isOpen.mem_nhds hqV₀)
  have hev_gt : ∀ᶠ n in atTop, s_exit < tSeq n :=
    (tendsto_order.mp (htSeq_tend.mono_right nhdsWithin_le_nhds)).1 s_exit hs_exit_ltT
  obtain ⟨n₀, hn₀V, hn₀gt⟩ := (hfreq_q.and_eventually hev_gt).exists
  let t_hit := tSeq n₀
  have ht_hit_S : t_hit ∈ S₀ := ⟨htSeq_mem n₀, hn₀V⟩
  have hbddL : BddAbove (Icc s_exit t_hit ∩ S₀ᶜ) := ⟨t_hit, fun _ hx ↦ hx.1.2⟩
  let r := sSup (Icc s_exit t_hit ∩ S₀ᶜ)
  have hr_mem : r ∈ Icc s_exit t_hit ∩ S₀ᶜ :=
    (isClosed_Icc.inter hS₀_open.isClosed_compl).csSup_mem ⟨s_exit, ⟨le_rfl, hn₀gt.le⟩, hs_exit_mem.2⟩ hbddL
  have hrt_hit : r < t_hit := lt_of_le_of_ne hr_mem.1.2 (fun heq ↦ hr_mem.2 (heq ▸ ht_hit_S))
  have hrT : r < γ.T := hrt_hit.trans (htSeq_mem n₀).2
  have htail_in_S₀ : ∀ t ∈ Ioo r γ.T, t ∈ S₀ := fun t ⟨hrt, htT⟩ ↦ by
    rcases le_total t t_hit with hle | hge
    · by_contra htS; exact not_lt_of_ge (le_csSup hbddL ⟨⟨hr_mem.1.1.trans hrt.le, hle⟩, htS⟩) hrt
    · by_contra htS
      have hbddR : BddBelow (Icc t_hit t ∩ S₀ᶜ) := ⟨t_hit, fun _ hx ↦ hx.1.1⟩
      let b := sInf (Icc t_hit t ∩ S₀ᶜ)
      have hb_mem : b ∈ Icc t_hit t ∩ S₀ᶜ :=
        (isClosed_Icc.inter hS₀_open.isClosed_compl).csInf_mem ⟨t, ⟨hge, le_rfl⟩, htS⟩ hbddR
      have htb : t_hit < b := lt_of_le_of_ne hb_mem.1.1 (fun heq ↦ hb_mem.2 (heq ▸ ht_hit_S))
      exact hno_bounded r b hr_mem.1.1 (hrt_hit.trans htb) (hb_mem.1.2.trans_lt htT) hr_mem.2 hb_mem.2
        fun s ⟨hrs, hsb⟩ ↦ by
          by_contra hsS; rcases le_total s t_hit with h1 | h2
          · exact not_lt_of_ge (le_csSup hbddL ⟨⟨hr_mem.1.1.trans hrs.le, h1⟩, hsS⟩) hrs
          · exact not_lt_of_ge (csInf_le hbddR ⟨⟨h2, hsb.le.trans hb_mem.1.2⟩, hsS⟩) hsb
  have hr' : (-1 / 2 : ℝ) < r := by linarith [hs_exit_ge, hr_mem.1.1]
  have hIoo_tail : ∀ t (ht : t ∈ Ioo r γ.T), γ.val ⟨t, hr'.trans ht.1, ht.2⟩ ∈ (V₀.carrier : Set M) :=
    fun t ht ↦ (htail_in_S₀ t ht).2
  -- Analyze `g = V₀⁻¹ ∘ γ` on `(r, γ.T)`
  let g := V₀.symmExt ∘ γ.extFun p₀
  have hg_eq : ∀ t (ht : t ∈ Ioo r γ.T),
      g t = (V₀.toDiffeomorph.symm ⟨γ.val ⟨t, hr'.trans ht.1, ht.2⟩, hIoo_tail t ht⟩).1 := fun t ht ↦ by
    dsimp only [g]; rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨hr'.trans ht.1, ht.2⟩, V₀.symmExt_of_mem (hIoo_tail t ht)]
  have hg_lt_half : ∀ t ∈ Ioo r γ.T, g t ≤ -1 / 2 := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    have hg_mem : g t ∈ Ioo (-1 : ℝ) 1 := by rw [hg_eq t ht]; exact (V₀.toDiffeomorph.symm _).2
    have hbddA : BddAbove (g_init '' Ioo (0 : ℝ) s_exit) := ⟨1, by
      rintro _ ⟨s, hs, rfl⟩; dsimp only [g_init]
      rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨by linarith [hs.1], hs.2.trans hs_exit_ltT⟩,
        V₀.symmExt_of_mem (hinit_in s ⟨by linarith [hs.1], hs.2⟩)]
      exact (V₀.toDiffeomorph.symm _).2.2.le⟩
    have hne : (g_init '' Ioo (0 : ℝ) s_exit).Nonempty := ⟨g_init (1 / 4), 1 / 4, ⟨by norm_num, by linarith [hs_exit_ge]⟩, rfl⟩
    obtain ⟨_, ⟨s₂, hs₂, rfl⟩, hgt_lt⟩ := (lt_csSup_iff hbddA hne).mp (by rw [hgi_sup]; exact hg_mem.2)
    let s₁ := min (g t) 0
    have hs₁_mem : s₁ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨lt_min hgt (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hs₁₂ : s₁ ≤ s₂ := (min_le_right _ _).trans hs₂.1.le
    have hsub : Icc s₁ s₂ ⊆ Ioo (-1 / 2 : ℝ) s_exit := fun s ⟨h1, h2⟩ ↦ ⟨hs₁_mem.1.trans_le h1, h2.trans_lt hs₂.2⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hs₁₂ (hgi_cont.mono hsub)
      ⟨by change g_init s₁ ≤ g t; rw [hgi_id s₁ hs₁_mem]; exact min_le_left _ _, hgt_lt.le⟩
    have hsIoo := hsub hs
    have hgs1 : g_init s = g t := hgs
    have hgs' : (V₀.toDiffeomorph.symm ⟨γ.val ⟨s, hsIoo.1, hsIoo.2.trans hs_exit_ltT⟩, hinit_in s hsIoo⟩).1 =
        (V₀.toDiffeomorph.symm ⟨γ.val ⟨t, hr'.trans ht.1, ht.2⟩, hIoo_tail t ht⟩).1 := by
      rw [← hg_eq t ht, ← hgs1]; dsimp only [g_init]
      rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨hsIoo.1, hsIoo.2.trans hs_exit_ltT⟩, V₀.symmExt_of_mem (hinit_in s hsIoo)]
    have hval_eq := congrArg Subtype.val (V₀.toDiffeomorph.symm.injective (Subtype.ext hgs'))
    have hst : s = t := congrArg Subtype.val (γ.toDiffeomorph.injective (Subtype.ext hval_eq))
    linarith [hsIoo.2, hr_mem.1.1, ht.1]
  obtain ⟨hg_cont, hg_inj⟩ := chart_coord_continuousOn_injOn γ V₀ hr'.le le_rfl hIoo_tail p₀
  have hg_mono : StrictMonoOn g (Ioo r γ.T) := by
    rcases strictMonoOn_or_strictAntiOn_Ioo' hg_cont hg_inj with hm | ha
    · exact hm
    · exfalso
      have hInf := sInf_eq_neg_one_of_exit_smooth γ V₀.flip hr' hrT le_rfl
        (fun h ↦ hr_mem.2 ⟨⟨hr', hrT⟩, h⟩) hIoo_tail
        (g := -g) (fun t ht ↦ by change -g t = _; rw [hg_eq t ht]; rfl)
        (fun x hx y hy hxy ↦ neg_lt_neg (ha hx hy hxy))
      have hmid : (r + γ.T) / 2 ∈ Ioo r γ.T := ⟨by linarith, by linarith⟩
      have hge : 1 / 2 ≤ sInf ((-g) '' Ioo r γ.T) := le_csInf ⟨_, ⟨_, hmid, rfl⟩⟩ fun _ ⟨t, ht, hEq⟩ ↦ by
        subst hEq; change 1 / 2 ≤ -g t; linarith [hg_lt_half t ht]
      linarith
  obtain ⟨hg_diff, hg_deriv⟩ := chart_transition_smooth_deriv_pos γ V₀ hr'.le le_rfl hIoo_tail hg_eq hg_mono
  have hInf := sInf_eq_neg_one_of_exit_smooth γ V₀ hr' hrT le_rfl
    (fun h ↦ hr_mem.2 ⟨⟨hr', hrT⟩, h⟩) hIoo_tail hg_eq hg_mono
  have hbddB : BddBelow (g '' Ioo r γ.T) := ⟨-1, by
    rintro _ ⟨t, ht, rfl⟩; rw [hg_eq t ht]; exact (V₀.toDiffeomorph.symm _).2.1.le⟩
  have hg_tend : Tendsto g (𝓝[>] r) (𝓝 (-1)) := hInf ▸ tendsto_sInf_nhdsGT' hrT hg_mono hbddB
  have hmid : (r + γ.T) / 2 ∈ Ioo r γ.T := ⟨by linarith, by linarith⟩
  have hmid2 : (r + 3 * γ.T) / 4 ∈ Ioo r γ.T := ⟨by linarith, by linarith⟩
  have hgt_lt : g ((r + γ.T) / 2) < -1 / 2 :=
    (hg_mono hmid hmid2 (by linarith)).trans_le (hg_lt_half _ hmid2)
  obtain ⟨t₁, t₂, P, h, hrt₁, ht₁₂, ht₂T, ht₂P, hh_diff, hh_deriv, hh_mono, hh_left, hh_right, hh_tend⟩ :=
    smooth_glue_linear hg_diff hg_deriv hg_mono hg_tend ⟨(r + γ.T) / 2, hmid, hgt_lt⟩
  have hP_pos : 0 < P := by linarith [hs_exit_ge, hr_mem.1.1]
  have ht₂_lt_P : t₂ < P - 1 / 2 := by linarith
  have hh_mem : ∀ t ∈ Ioo r (P + 1 / 2), h t ∈ Ioo (-1 : ℝ) 1 := fun t ⟨hrt, htP⟩ ↦ by
    refine ⟨neg_one_lt_of_tendsto_nhdsGT hh_mono hh_tend hrt, ?_⟩
    have hval : h (P + 1 / 2) = 1 / 2 := by rw [hh_right (P + 1 / 2) (by linarith)]; ring
    have hlt_half : h t < 1 / 2 := hval ▸ hh_mono hrt (show r < P + 1 / 2 by linarith) htP
    linarith
  let α₀ : ℝ → M := fun t ↦
    if ht : t ∈ Ioo (-1 / 2 : ℝ) t₁ then γ.val ⟨t, ht.1, ht.2.trans (ht₁₂.trans ht₂T)⟩
    else if ht2 : t ∈ Ioo r (P + 1 / 2) then V₀.val ⟨h t, hh_mem t ht2⟩ else p₀
  have hα₀_tail : ∀ t (ht : t ∈ Ioo r (P + 1 / 2)), α₀ t = V₀.val ⟨h t, hh_mem t ht⟩ := fun t ht ↦ by
    by_cases ht1 : t ∈ Ioo (-1 / 2 : ℝ) t₁
    · simp only [α₀, dif_pos ht1]
      have hEq : (⟨h t, hh_mem t ht⟩ : iooOpen (-1) 1) =
          V₀.toDiffeomorph.symm ⟨γ.val ⟨t, ht1.1, ht1.2.trans (ht₁₂.trans ht₂T)⟩,
            hIoo_tail t ⟨ht.1, ht1.2.trans (ht₁₂.trans ht₂T)⟩⟩ :=
        Subtype.ext ((hh_left t ⟨ht.1, ht1.2.le⟩).trans (hg_eq t ⟨ht.1, ht1.2.trans (ht₁₂.trans ht₂T)⟩))
      rw [hEq]; unfold SmoothIntervalChart.val; simp
    · simp only [α₀, dif_neg ht1, dif_pos ht]
  have hα₀_wrap : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), α₀ (s + P) = α₀ s := fun s hs ↦ by
    have hsP : s + P ∈ Ioo r (P + 1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs1 : s ∈ Ioo (-1 / 2 : ℝ) t₁ := ⟨hs.1, hs.2.trans_le (by linarith [hs_exit_ge, hr_mem.1.1])⟩
    rw [hα₀_tail (s + P) hsP]; simp only [α₀, dif_pos hs1]
    have hγs : γ.val ⟨s, hs1.1, hs1.2.trans (ht₁₂.trans ht₂T)⟩ =
        V₀.val ⟨s, by linarith [hs.1], by linarith [hs.2]⟩ := hval_agree s hs
    rw [hγs]
    exact congrArg V₀.val (Subtype.ext (by change h (s + P) = s; rw [hh_right (s + P) (by linarith [hs.1])]; ring))
  let α : ℝ → M := fun t ↦ α₀ (t - P * ⌊t / P⌋)
  have hmod_mem : ∀ t : ℝ, t - P * ⌊t / P⌋ ∈ Ico 0 P := fun t ↦
    ⟨by have := (le_div_iff₀ hP_pos).mp (Int.floor_le (t / P)); linarith,
     by have := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (t / P)); linarith⟩
  have hα_per : ∀ t : ℝ, α (t + P) = α t := fun t ↦ by
    dsimp only [α]; have hdiv : (t + P) / P = t / P + 1 := by field_simp [hP_pos.ne']
    rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 1; ring
  have hα_eq_α₀ : ∀ s ∈ Ioo (-1 / 2 : ℝ) P, α s = α₀ s := fun s ⟨hs1, hs2⟩ ↦ by
    by_cases h0 : 0 ≤ s
    · have hfl : ⌊s / P⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 hP_pos.le, (div_lt_one hP_pos).mpr hs2⟩
      simp [α, hfl]
    · push Not at h0
      have hfl : ⌊s / P⌋ = -1 := Int.floor_eq_iff.mpr ⟨by
        rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hP_pos]; linarith [hs1, hs_exit_ge, hr_mem.1.1, hrt₁, ht₁₂, ht₂_lt_P],
        by rw [Int.cast_neg, Int.cast_one, neg_add_cancel]; exact div_neg_of_neg_of_pos h0 hP_pos⟩
      have harg : s - P * ((-1 : ℤ) : ℝ) = s + P := by simp
      simp only [α, hfl, harg]; exact hα₀_wrap s ⟨hs1, h0.trans (by norm_num)⟩
  -- Local smoothness and local smooth inverse of `α`
  have hα_local : ∀ t : ℝ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ α t ∧
      ∃ s : M → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ s (α t) ∧ ∀ᶠ w in 𝓝 (α t), α (s w) = w := by
    intro t
    let k : ℤ := ⌊t / P⌋
    let u : ℝ := t - P * k
    have hu : u ∈ Ico 0 P := hmod_mem t
    have hshift : ∀ x : ℝ, α (x + P * k) = α x := fun x ↦ by
      dsimp only [α]; have hdiv : (x + P * k) / P = x / P + k := by field_simp [hP_pos.ne']
      rw [hdiv, Int.floor_add_intCast, Int.cast_add]; congr 1; ring
    have hα_at_u : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ α u ∧
        ∃ s : M → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ s (α u) ∧ ∀ᶠ w in 𝓝 (α u), α (s w) = w := by
      by_cases hu1 : u < t₁
      · have hAt := γ.contMDiffAt_extFun p₀ ⟨by linarith [hu.1], hu1.trans (ht₁₂.trans ht₂T)⟩
        have hev : α =ᶠ[𝓝 u] γ.extFun p₀ := by
          filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hu.1], hu1⟩)] with x hx
          rw [hα_eq_α₀ x ⟨hx.1, hx.2.trans (ht₁₂.trans (ht₂_lt_P.trans (by linarith)))⟩,
            γ.extFun_of_mem p₀ ⟨hx.1, hx.2.trans (ht₁₂.trans ht₂T)⟩]; simp only [α₀, dif_pos hx]
        refine ⟨hAt.congr_of_eventuallyEq hev, ?_⟩
        have hαu : α u = γ.val ⟨u, by linarith [hu.1], hu1.trans (ht₁₂.trans ht₂T)⟩ := by
          rw [hα_eq_α₀ u ⟨by linarith [hu.1], hu.2⟩]; simp only [α₀, dif_pos (show u ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hu.1], hu1⟩)]
        refine ⟨γ.symmExt, γ.contMDiffAt_symmExt (hαu ▸ (γ.toDiffeomorph _).2), ?_⟩
        let Uo : Set M := γ.val '' {x : iooOpen (-1 / 2) γ.T | x.1 < t₁}
        have hUo : IsOpen Uo := by
          have h1 := γ.carrier.isOpen.isOpenMap_subtype_val _
            (γ.toDiffeomorph.toHomeomorph.isOpenMap {x : iooOpen (-1 / 2) γ.T | x.1 < t₁}
              (isOpen_lt continuous_subtype_val continuous_const))
          convert h1 using 1; ext w; simp only [Uo, SmoothArc.val, mem_image, mem_ofPred_eq, Subtype.exists]
          exact ⟨fun ⟨a, hx, ha, hEq⟩ ↦ ⟨w, hEq ▸ (γ.toDiffeomorph ⟨a, hx⟩).2, ⟨a, hx, ha, Subtype.ext hEq⟩, rfl⟩,
            fun ⟨_, _, ⟨a, hx, ha, hEq⟩, rfl⟩ ↦ ⟨a, hx, ha, congrArg Subtype.val hEq⟩⟩
        filter_upwards [hUo.mem_nhds ⟨⟨u, by linarith [hu.1], hu1.trans (ht₁₂.trans ht₂T)⟩, hu1, hαu.symm⟩] with w hw
        rcases hw with ⟨x, (hx1 : x.1 < t₁), rfl⟩
        have hsw : γ.symmExt (γ.val x) = x.1 := by
          rw [γ.symmExt_of_mem (w := γ.val x) (γ.toDiffeomorph x).2]; simp [SmoothArc.val]
        rw [hsw, hα_eq_α₀ x.1 ⟨x.2.1, hx1.trans (ht₁₂.trans (ht₂_lt_P.trans (by linarith)))⟩]
        simp only [α₀, dif_pos (show x.1 ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨x.2.1, hx1⟩)]
      · have hur : r < u := hrt₁.trans_le (not_lt.mp hu1)
        have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (V₀.extFun p₀ ∘ h) u :=
          (V₀.contMDiffAt_extFun p₀ (hh_mem u ⟨hur, by linarith [hu.2]⟩)).comp u
            (hh_diff.contDiffAt (isOpen_Ioi.mem_nhds hur)).contMDiffAt
        have hev : α =ᶠ[𝓝 u] (V₀.extFun p₀ ∘ h) := by
          filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Ioo r P from ⟨hur, hu.2⟩)] with x hx
          rw [hα_eq_α₀ x ⟨hr'.trans hx.1, hx.2⟩, hα₀_tail x ⟨hx.1, by linarith [hx.2]⟩,
            Function.comp_apply, V₀.extFun_of_mem p₀ (hh_mem x ⟨hx.1, by linarith [hx.2]⟩)]
        refine ⟨hcomp.congr_of_eventuallyEq hev, ?_⟩
        have hfu : ContDiffAt ℝ ∞ h u := hh_diff.contDiffAt (isOpen_Ioi.mem_nhds hur)
        have hdu : HasDerivAt h (deriv h u) u := (hfu.differentiableAt (by simp)).hasDerivAt
        let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h u) (hh_deriv u hur).ne')
        have heq : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h u) := by ext; simp [e]
        have hf' : HasFDerivAt h (e : ℝ →L[ℝ] ℝ) u := heq ▸ hdu.hasFDerivAt
        let hloc := hfu.localInverse hf' (by simp)
        have hhloc_diff : ContDiffAt ℝ ∞ hloc (h u) := hfu.to_localInverse hf' (by simp)
        have hαu : α u = V₀.val ⟨h u, hh_mem u ⟨hur, by linarith [hu.2]⟩⟩ := by
          rw [hα_eq_α₀ u ⟨hr'.trans hur, hu.2⟩, hα₀_tail u ⟨hur, by linarith [hu.2]⟩]
        have hfVu : V₀.symmExt (α u) = h u := by
          rw [V₀.symmExt_of_mem (hαu ▸ (V₀.toDiffeomorph _).2)]
          have : (⟨α u, hαu ▸ (V₀.toDiffeomorph _).2⟩ : V₀.carrier) = V₀.toDiffeomorph ⟨h u, hh_mem u ⟨hur, by linarith [hu.2]⟩⟩ :=
            Subtype.ext hαu
          rw [this]; simp
        refine ⟨hloc ∘ V₀.symmExt, (hfVu ▸ hhloc_diff.contMDiffAt).comp (α u) (V₀.contMDiffAt_symmExt (hαu ▸ (V₀.toDiffeomorph _).2)), ?_⟩
        have hev_r : ∀ᶠ y in 𝓝 (h u), h (hloc y) = y := (hfu.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
        have hev_dom : ∀ᶠ y in 𝓝 (h u), hloc y ∈ Ioo r P :=
          hhloc_diff.continuousAt.eventually (by
            have hinv_u : hloc (h u) = u := hfu.localInverse_apply_image hf' (by simp)
            rw [hinv_u]; exact isOpen_Ioo.mem_nhds ⟨hur, hu.2⟩)
        have hcont_fV : ContinuousAt V₀.symmExt (α u) := (V₀.contMDiffAt_symmExt (hαu ▸ (V₀.toDiffeomorph _).2)).continuousAt
        filter_upwards [V₀.carrier.isOpen.mem_nhds (hαu ▸ (V₀.toDiffeomorph _).2),
          hcont_fV.eventually (hfVu ▸ hev_r), hcont_fV.eventually (hfVu ▸ hev_dom)] with w hwV hwr hwdom
        rw [Function.comp_apply, hα_eq_α₀ (hloc (V₀.symmExt w)) ⟨hr'.trans hwdom.1, hwdom.2⟩,
          hα₀_tail (hloc (V₀.symmExt w)) ⟨hwdom.1, by linarith [hwdom.2]⟩]
        have hEq : (⟨h (hloc (V₀.symmExt w)), hh_mem _ ⟨hwdom.1, by linarith [hwdom.2]⟩⟩ : iooOpen (-1) 1) =
            V₀.toDiffeomorph.symm ⟨w, hwV⟩ := Subtype.ext (hwr.trans (V₀.symmExt_of_mem hwV))
        rw [hEq]; unfold SmoothIntervalChart.val; simp
    have htu : t = u + P * k := by dsimp only [u]; ring
    have hαt : α t = α u := by rw [htu, hshift]
    refine ⟨((hα_at_u.1.comp t ((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun x : ℝ ↦ x - P * k).contMDiff.contMDiffAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by show α x = α (x - P * k); rw [← hshift (x - P * k)]; ring_nf)), ?_⟩
    obtain ⟨s, hs_at, hs_ev⟩ := hα_at_u.2
    exact ⟨s, hαt ▸ hs_at, hαt ▸ hs_ev⟩
  -- Helper ruling out `γ(x) = V₀(h(y))` for `x ∈ [0, r]` and `y ∈ (r, P)`
  have hno_cross : ∀ {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < t₁) (_hxr : x ≤ r) (hyr : r < y) (hyP : y < P),
      γ.val ⟨x, by linarith, by linarith [ht₁₂, ht₂T]⟩ = V₀.val ⟨h y, hh_mem y ⟨hyr, by linarith⟩⟩ → False :=
    fun {x y} hx0 hx1 hxr hyr hyP hxy ↦ by
      have hxV : γ.val ⟨x, by linarith, hx1.trans (ht₁₂.trans ht₂T)⟩ ∈ (V₀.carrier : Set M) := by
        rw [hxy]; exact (V₀.toDiffeomorph _).2
      have hxS : x ∈ S₀ := ⟨⟨by linarith, hx1.trans (ht₁₂.trans ht₂T)⟩, hxV⟩
      have hxs : x < s_exit := by
        by_contra hge; push Not at hge
        have hxr' : x < r := lt_of_le_of_ne hxr (fun heq ↦ hr_mem.2 (heq ▸ hxS))
        have hbddL' : BddAbove (Icc s_exit x ∩ S₀ᶜ) := ⟨x, fun _ hz ↦ hz.1.2⟩
        have hbddR' : BddBelow (Icc x r ∩ S₀ᶜ) := ⟨x, fun _ hz ↦ hz.1.1⟩
        let a' := sSup (Icc s_exit x ∩ S₀ᶜ); let b' := sInf (Icc x r ∩ S₀ᶜ)
        have ha'_mem : a' ∈ Icc s_exit x ∩ S₀ᶜ := (isClosed_Icc.inter hS₀_open.isClosed_compl).csSup_mem ⟨s_exit, ⟨le_rfl, hge⟩, hs_exit_mem.2⟩ hbddL'
        have hb'_mem : b' ∈ Icc x r ∩ S₀ᶜ := (isClosed_Icc.inter hS₀_open.isClosed_compl).csInf_mem ⟨r, ⟨hxr'.le, le_rfl⟩, hr_mem.2⟩ hbddR'
        have hax : a' < x := lt_of_le_of_ne ha'_mem.1.2 (fun heq ↦ ha'_mem.2 (heq ▸ hxS))
        have hxb : x < b' := lt_of_le_of_ne hb'_mem.1.1 (fun heq ↦ hb'_mem.2 (heq ▸ hxS))
        exact hno_bounded a' b' ha'_mem.1.1 (hax.trans hxb) (hb'_mem.1.2.trans_lt hrT) ha'_mem.2 hb'_mem.2
          fun z ⟨haz, hzb⟩ ↦ by
            by_contra hzS; rcases le_total z x with h1 | h2
            · exact not_lt_of_ge (le_csSup hbddL' ⟨⟨ha'_mem.1.1.trans haz.le, h1⟩, hzS⟩) haz
            · exact not_lt_of_ge (csInf_le hbddR' ⟨⟨h2, hzb.le.trans hb'_mem.1.2⟩, hzS⟩) hzb
      have hgx_ge : 0 ≤ g_init x := by
        rw [← hgi_id 0 ⟨by norm_num, by norm_num⟩]
        exact hgi_mono.monotoneOn ⟨by norm_num, by linarith [hs_exit_ge]⟩ ⟨by linarith, hxs⟩ hx0
      have hgx_eq : g_init x = h y := by
        dsimp only [g_init]
        rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨by linarith, hxs.trans hs_exit_ltT⟩,
          V₀.symmExt_of_mem (hinit_in x ⟨by linarith, hxs⟩)]
        have hEq : (⟨γ.val ⟨x, by linarith, hxs.trans hs_exit_ltT⟩, hinit_in x ⟨by linarith, hxs⟩⟩ : V₀.carrier) =
            V₀.toDiffeomorph ⟨h y, hh_mem y ⟨hyr, by linarith⟩⟩ := Subtype.ext hxy
        rw [hEq]; simp
      have hhy_lt : h y < 0 := by
        have hval : h P = 0 := by rw [hh_right P (by linarith)]; ring
        exact hval ▸ hh_mono hyr (show r < P by linarith) hyP
      linarith
  -- Injectivity on `[0, P)`
  have hα_inj : InjOn α (Ico 0 P) := fun x hx y hy hxy ↦ by
    rw [hα_eq_α₀ x ⟨by linarith [hx.1], hx.2⟩, hα_eq_α₀ y ⟨by linarith [hy.1], hy.2⟩] at hxy
    by_cases hx1 : x < t₁ <;> by_cases hy1 : y < t₁
    · simp only [α₀, dif_pos (show x ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hx.1], hx1⟩),
        dif_pos (show y ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hy.1], hy1⟩)] at hxy
      exact congrArg Subtype.val (γ.toDiffeomorph.injective (Subtype.ext hxy))
    · have hyr : r < y := hrt₁.trans_le (not_lt.mp hy1)
      rw [hα₀_tail y ⟨hyr, by linarith [hy.2]⟩] at hxy
      simp only [α₀, dif_pos (show x ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hx.1], hx1⟩)] at hxy
      by_cases hxr : r < x
      · have hEq := congrArg (fun z : iooOpen (-1) 1 ↦ z.1) (V₀.toDiffeomorph.injective
          (Subtype.ext ((hα₀_tail x ⟨hxr, by linarith [hx.2]⟩).symm.trans (by
            simp only [α₀, dif_pos (show x ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hx.1], hx1⟩)]; exact hxy))))
        exact hh_mono.injOn hxr hyr hEq
      · exact False.elim (hno_cross hx.1 hx1 (not_lt.mp hxr) hyr hy.2 hxy)
    · have hxr : r < x := hrt₁.trans_le (not_lt.mp hx1)
      rw [hα₀_tail x ⟨hxr, by linarith [hx.2]⟩] at hxy
      simp only [α₀, dif_pos (show y ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨by linarith [hy.1], hy1⟩)] at hxy
      by_cases hyr : r < y
      · have hy_eq : γ.val ⟨y, hr'.trans hyr, hy1.trans (ht₁₂.trans ht₂T)⟩ = α₀ y := by
          simp only [α₀, dif_pos (show y ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hr'.trans hyr, hy1⟩)]
        have hEq := congrArg (fun z : iooOpen (-1) 1 ↦ z.1) (V₀.toDiffeomorph.injective
          (Subtype.ext (hxy.trans (hy_eq.trans (hα₀_tail y ⟨hyr, by linarith [hy.2]⟩)))))
        exact hh_mono.injOn hxr hyr hEq
      · exact False.elim (hno_cross hy.1 hy1 (not_lt.mp hyr) hxr hx.2 hxy.symm)
    · have hxr : r < x := hrt₁.trans_le (not_lt.mp hx1)
      have hyr : r < y := hrt₁.trans_le (not_lt.mp hy1)
      rw [hα₀_tail x ⟨hxr, by linarith [hx.2]⟩, hα₀_tail y ⟨hyr, by linarith [hy.2]⟩] at hxy
      exact hh_mono.injOn hxr hyr (congrArg Subtype.val (V₀.toDiffeomorph.injective (Subtype.ext hxy)))
  -- Surjectivity by connectedness
  have hα_mdiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ α := fun t ↦ (hα_local t).1.contMDiffWithinAt
  have hα_cont : Continuous α := hα_mdiff.continuous
  have hrange_eq : Set.range α = α '' Icc 0 P := by
    ext w; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t - P * ⌊t / P⌋, ⟨(hmod_mem t).1, (hmod_mem t).2.le⟩, by
        dsimp only [α]
        have hfl : ⌊(t - P * ⌊t / P⌋) / P⌋ = 0 := Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg (hmod_mem t).1 hP_pos.le, (div_lt_one hP_pos).mpr (hmod_mem t).2⟩
        simp [hfl]⟩
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hrange_closed : IsClosed (Set.range α) := hrange_eq ▸ (isCompact_Icc.image hα_cont).isClosed
  have hrange_open : IsOpen (Set.range α) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨t, rfl⟩
    obtain ⟨s, _, hs_ev⟩ := (hα_local t).2
    exact Filter.mem_of_superset hs_ev fun w hw ↦ ⟨s w, hw⟩
  have hrange_univ : Set.range α = univ :=
    (isClopen_iff.mp ⟨hrange_closed, hrange_open⟩).resolve_left (Set.range_nonempty α).ne_empty
  exact ⟨⟨P, hP_pos, α, hα_per, hα_inj, fun w ↦ by rw [← Set.mem_range, hrange_univ]; trivial,
    hα_mdiff, fun t ↦ (hα_local t).2⟩⟩

end SmoothArc

end SymmetryPhysics.Topology.GeometricBordism
