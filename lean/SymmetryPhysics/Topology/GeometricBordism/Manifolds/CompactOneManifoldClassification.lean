/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.ClosedDiskTwo
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.PeriodicCircleDiffeo
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Card

/-!
# Classification of Compact Smooth 1-Manifolds and `𝔑₁ = 0`

Combines the smooth arc-extension and loop-closing theorems (`SmoothOneManifoldArc`,
`SmoothArcLoop`, `PeriodicCircleDiffeo`) with the closed 2-disk null-bordism of `S¹`
(`ClosedDiskTwo`) to prove:
1. Every nonempty connected compact Hausdorff boundaryless smooth 1-manifold is `C^∞`
   diffeomorphic to `SmoothSphere 1` (`connected_compact_oneManifold_diffeo_sphere`).
2. Every compact Hausdorff boundaryless smooth 1-manifold `M` is `C^∞` diffeomorphic to a finite
   disjoint union `Fin m × SmoothSphere 1` (`compact_closed_oneManifold_diffeo_fin_spheres`).
3. The 1-dimensional smooth unoriented bordism group vanishes:
   `Subsingleton (UnorientedBordismGroup 1 PUnit)` (`unorientedBordismGroup_one_eq_zero`).
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Classification of Connected Compact Smooth 1-Manifolds -/

/-- Helper: for any smooth arc `γ` in a compact Hausdorff 1-manifold `C`, an approaching sequence
`t_n → γ.T⁻` admits a cluster point `q ∉ γ.carrier`. -/
private lemma exists_arc_tail_clusterPt {C : Type*} [TopologicalSpace C] [T2Space C]
    [CompactSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] {V₀ : SmoothIntervalChart C}
    (γ : SmoothArc V₀) :
    ∃ (tSeq : ℕ → ℝ) (htSeq_mem : ∀ n, tSeq n ∈ Ioo (-1 / 2 : ℝ) γ.T)
      (_htSeq_tend : Tendsto tSeq atTop (𝓝[<] γ.T)) (q : C),
      q ∉ (γ.carrier : Set C) ∧
      ClusterPt q (Filter.map (fun n ↦ γ.val ⟨tSeq n, htSeq_mem n⟩) atTop) := by
  let tSeq : ℕ → ℝ := fun n ↦ γ.T * (1 - 1 / ((n : ℝ) + 2))
  have htSeq_mem : ∀ n, tSeq n ∈ Ioo (-1 / 2 : ℝ) γ.T := fun n ↦ by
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
  obtain ⟨q, hq_cl⟩ := exists_clusterPt_of_compactSpace (Filter.map (fun n ↦ γ.val ⟨tSeq n, htSeq_mem n⟩) atTop)
  have hq_not_mem : q ∉ (γ.carrier : Set C) := fun hq ↦ by
    let s_pt := γ.toDiffeomorph.symm ⟨q, hq⟩
    let s' := (s_pt.1 + γ.T) / 2
    have hOo : IsOpen (γ.val '' {x : iooOpen (-1 / 2) γ.T | x.1 < s'}) := by
      have h1 := γ.carrier.isOpen.isOpenMap_subtype_val _
        (γ.toDiffeomorph.toHomeomorph.isOpenMap {x : iooOpen (-1 / 2) γ.T | x.1 < s'}
          (isOpen_lt continuous_subtype_val continuous_const))
      convert h1 using 1; ext w; simp only [SmoothArc.val, mem_image, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨a, hx, ha, hEq⟩ ↦ ⟨w, hEq ▸ (γ.toDiffeomorph ⟨a, hx⟩).2, ⟨a, hx, ha, Subtype.ext hEq⟩, rfl⟩,
        fun ⟨_, _, ⟨a, hx, ha, hEq⟩, rfl⟩ ↦ ⟨a, hx, ha, congrArg Subtype.val hEq⟩⟩
    have hq_eq : γ.val s_pt = q := by unfold SmoothArc.val; simp [s_pt]
    have hfreq := frequently_of_clusterPt' hq_cl (hOo.mem_nhds ⟨s_pt, by dsimp [s']; linarith [s_pt.2.2], hq_eq⟩)
    have hev : ∀ᶠ n in atTop, s' < tSeq n :=
      (tendsto_order.mp (htSeq_tend.mono_right nhdsWithin_le_nhds)).1 s' (by dsimp [s']; linarith [s_pt.2.2])
    obtain ⟨n, ⟨x, (hxlt : x.1 < s'), hxeq⟩, hsn⟩ := (hfreq.and_eventually hev).exists
    have : x.1 = tSeq n := congrArg Subtype.val (γ.toDiffeomorph.injective (Subtype.ext hxeq)); linarith
  exact ⟨tSeq, htSeq_mem, htSeq_tend, q, hq_not_mem, hq_cl⟩

/-- Every nonempty connected compact Hausdorff boundaryless smooth 1-manifold is `C^∞`
diffeomorphic to `SmoothSphere 1`. -/
theorem connected_compact_oneManifold_diffeo_sphere
    (C : Type*) [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [Nonempty C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] :
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) C (SmoothSphere 1) ∞) := by
  classical
  obtain ⟨p₀⟩ := ‹Nonempty C›
  obtain ⟨V₀, _, _⟩ := exists_smoothIntervalChart_avoiding isClosed_empty (q := p₀) (Set.notMem_empty p₀)
  let K₀ : Set C := V₀.extFun p₀ '' Icc (-1 / 2 : ℝ) (1 / 2)
  have hK₀_compact : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn fun u hu ↦
      (V₀.contMDiffAt_extFun p₀ ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.continuousWithinAt
  have hK₀_closed : IsClosed K₀ := hK₀_compact.isClosed
  have hK₀_sub_V₀ : K₀ ⊆ (V₀.carrier : Set C) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [V₀.extFun_of_mem p₀ ⟨by linarith [hu.1], by linarith [hu.2]⟩]; exact (V₀.toDiffeomorph _).2
  have hexChart : ∀ q : C, q ∉ K₀ →
      ∃ V : SmoothIntervalChart C, q ∈ (V.carrier : Set C) ∧ Disjoint (V.carrier : Set C) K₀ :=
    fun q hq ↦ exists_smoothIntervalChart_avoiding hK₀_closed hq
  choose V_of hq_mem hq_disj using hexChart
  let ι := Option {q : C // q ∉ K₀}
  let Ucov : ι → Set C := fun | none => V₀.carrier | some q => (V_of q.1 q.2).carrier
  have hUcov_open : ∀ i : ι, IsOpen (Ucov i) := fun | none => V₀.carrier.isOpen | some q => (V_of q.1 q.2).carrier.isOpen
  have hUcov_univ : (univ : Set C) ⊆ ⋃ i : ι, Ucov i := fun w _ ↦ by
    by_cases h : w ∈ K₀
    · exact mem_iUnion.mpr ⟨none, hK₀_sub_V₀ h⟩
    · exact mem_iUnion.mpr ⟨some ⟨w, h⟩, hq_mem w h⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Ucov hUcov_open hUcov_univ
  let sInt : Finset {q : C // q ∉ K₀} := s.biUnion fun o ↦ o.toFinset
  let eqv := sInt.equivFin
  let m := sInt.card
  let V : Fin m → SmoothIntervalChart C := fun i ↦ V_of (eqv.symm i).1.1 (eqv.symm i).1.2
  have hV_disj : ∀ i : Fin m, Disjoint ((V i).carrier : Set C) K₀ := fun i ↦ hq_disj _ _
  have hcov : (V₀.carrier : Set C) ∪ ⋃ i : Fin m, ((V i).carrier : Set C) = univ :=
    eq_univ_of_forall fun w ↦ by
      obtain ⟨j, hjs, hwj⟩ := mem_iUnion₂.mp (hs (mem_univ w))
      cases j with
      | none => exact Or.inl hwj
      | some q =>
        have hq_mem_sInt : q ∈ sInt := Finset.mem_biUnion.mpr ⟨some q, hjs, Option.mem_toFinset.mpr rfl⟩
        refine Or.inr (mem_iUnion.mpr ⟨eqv ⟨q, hq_mem_sInt⟩, ?_⟩)
        change w ∈ ((V_of (eqv.symm (eqv ⟨q, hq_mem_sInt⟩)).1.1 _).carrier : Set C)
        simpa only [Equiv.symm_apply_apply] using hwj
  have hstep : ∀ (k : ℕ) (γ : SmoothArc V₀),
      (Finset.univ.filter fun i : Fin m ↦ ¬ ((V i).carrier : Set C) ⊆ (γ.carrier : Set C)).card ≤ k →
      Nonempty (PeriodicSmoothParam C) := by
    intro k; induction k with
    | zero =>
      intro γ hk
      have hall : ∀ i : Fin m, ((V i).carrier : Set C) ⊆ (γ.carrier : Set C) := fun i ↦ by
        by_contra h
        have hpos : 0 < (Finset.univ.filter fun j : Fin m ↦ ¬ ((V j).carrier : Set C) ⊆ (γ.carrier : Set C)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩; omega
      obtain ⟨tSeq, htSeq_mem, htSeq_tend, q, hq_not_mem, hq_cl⟩ := exists_arc_tail_clusterPt γ
      have hqV₀ : q ∈ (V₀.carrier : Set C) := by
        rcases (by rw [hcov]; exact mem_univ q : q ∈ (V₀.carrier : Set C) ∪ ⋃ i : Fin m, ((V i).carrier : Set C)) with
          h0 | ⟨_, ⟨i, rfl⟩, hi⟩
        exacts [h0, False.elim (hq_not_mem (hall i hi))]
      exact SmoothArc.close_loop_periodic γ htSeq_mem htSeq_tend hqV₀ hq_not_mem hq_cl
    | succ k ih =>
      intro γ hk
      obtain ⟨tSeq, htSeq_mem, htSeq_tend, q, hq_not_mem, hq_cl⟩ := exists_arc_tail_clusterPt γ
      rcases (by rw [hcov]; exact mem_univ q : q ∈ (V₀.carrier : Set C) ∪ ⋃ i : Fin m, ((V i).carrier : Set C)) with
        hqV₀ | ⟨_, ⟨i, rfl⟩, hqV⟩
      · exact SmoothArc.close_loop_periodic γ htSeq_mem htSeq_tend hqV₀ hq_not_mem hq_cl
      · have hi_not_sub : ¬ ((V i).carrier : Set C) ⊆ (γ.carrier : Set C) := fun hsub ↦ hq_not_mem (hsub hqV)
        have hγ_half_eq : γ.val ⟨1 / 2, by norm_num, γ.hT⟩ = V₀.val ⟨1 / 2, by norm_num, by norm_num⟩ := by
          have h1 : Tendsto (γ.extFun p₀) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (γ.val ⟨1 / 2, by norm_num, γ.hT⟩)) := by
            have hc := (γ.continuousOn_extFun p₀ (1 / 2) ⟨by norm_num, γ.hT⟩).tendsto.mono_left
              (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 1 / 2))
                fun t ht ↦ ⟨ht.1, ht.2.trans γ.hT⟩))
            rwa [γ.extFun_of_mem p₀ ⟨by norm_num, γ.hT⟩] at hc
          have h2 : Tendsto (V₀.extFun p₀) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (V₀.val ⟨1 / 2, by norm_num, by norm_num⟩)) := by
            have hc := (V₀.contMDiffAt_extFun p₀ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)).continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds (s := Iio (1 / 2 : ℝ)))
            rwa [V₀.extFun_of_mem p₀ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)] at hc
          have h12 : Tendsto (γ.extFun p₀) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (V₀.val ⟨1 / 2, by norm_num, by norm_num⟩)) :=
            h2.congr' (by
              filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 1 / 2)] with t ht
              rw [V₀.extFun_of_mem p₀ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
                γ.extFun_of_mem p₀ ⟨ht.1, ht.2.trans γ.hT⟩]; exact (γ.agree_V₀ t ht).symm)
          exact tendsto_nhds_unique h1 h12
        let S : Set ℝ := {t | ∃ ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T, γ.val ⟨t, ht⟩ ∈ ((V i).carrier : Set C)}
        have hS_gt_half : ∀ t ∈ S, (1 / 2 : ℝ) < t := fun t ⟨ht, htV⟩ ↦ by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · have hmemK : γ.val ⟨1 / 2, by norm_num, γ.hT⟩ ∈ K₀ := by
              rw [hγ_half_eq]; exact ⟨1 / 2, ⟨by norm_num, le_rfl⟩, V₀.extFun_of_mem p₀ ⟨by norm_num, by norm_num⟩⟩
            exact Set.disjoint_left.mp (hV_disj i) htV hmemK
          · have hmemK : γ.val ⟨t, ht⟩ ∈ K₀ := by
              have hEq : γ.val ⟨t, ht⟩ = V₀.val ⟨t, by linarith [ht.1], by linarith [hlt]⟩ := γ.agree_V₀ t ⟨ht.1, hlt⟩
              rw [hEq]; exact ⟨t, ⟨ht.1.le, hlt.le⟩, V₀.extFun_of_mem p₀ ⟨by linarith [ht.1], by linarith [hlt]⟩⟩
            exact Set.disjoint_left.mp (hV_disj i) htV hmemK
        have hhalf_notS : (1 / 2 : ℝ) ∉ S := fun h ↦ lt_irrefl _ (hS_gt_half _ h)
        have hS_open : IsOpen S := by
          obtain ⟨Uℝ, hUℝo, hUℝeq⟩ := isOpen_induced_iff.mp
            ((V i).carrier.isOpen.preimage (continuous_subtype_val.comp γ.toDiffeomorph.continuous))
          have hSeq : S = Ioo (-1 / 2 : ℝ) γ.T ∩ Uℝ := by
            ext t; constructor
            · rintro ⟨ht, htV⟩; exact ⟨ht, show (⟨t, ht⟩ : iooOpen (-1 / 2) γ.T) ∈ Subtype.val ⁻¹' Uℝ by rw [hUℝeq]; exact htV⟩
            · rintro ⟨ht, htU⟩; exact ⟨ht, by have h : (⟨t, ht⟩ : iooOpen (-1 / 2) γ.T) ∈ Subtype.val ⁻¹' Uℝ := htU; rwa [hUℝeq] at h⟩
          rw [hSeq]; exact isOpen_Ioo.inter hUℝo
        have hno_right_exit : ∀ t₁ ∈ S, ∀ t₂ ∈ Ico t₁ γ.T, t₂ ∈ S := fun t₁ ht₁ t₂ ⟨h12, h2T⟩ ↦ by
          by_contra ht₂
          have ht₁_gt : (1 / 2 : ℝ) < t₁ := hS_gt_half t₁ ht₁
          have hbddR : BddBelow (Icc t₁ t₂ ∩ Sᶜ) := ⟨t₁, fun _ hx ↦ hx.1.1⟩
          have hbddL : BddAbove (Icc (1 / 2 : ℝ) t₁ ∩ Sᶜ) := ⟨t₁, fun _ hx ↦ hx.1.2⟩
          let b := sInf (Icc t₁ t₂ ∩ Sᶜ); let a := sSup (Icc (1 / 2 : ℝ) t₁ ∩ Sᶜ)
          have hb_mem : b ∈ Icc t₁ t₂ ∩ Sᶜ := (isClosed_Icc.inter hS_open.isClosed_compl).csInf_mem ⟨t₂, ⟨h12, le_rfl⟩, ht₂⟩ hbddR
          have ha_mem : a ∈ Icc (1 / 2 : ℝ) t₁ ∩ Sᶜ := (isClosed_Icc.inter hS_open.isClosed_compl).csSup_mem ⟨1 / 2, ⟨le_rfl, ht₁_gt.le⟩, hhalf_notS⟩ hbddL
          have ht₁b : t₁ < b := lt_of_le_of_ne hb_mem.1.1 (fun heq ↦ hb_mem.2 (heq ▸ ht₁))
          have hat₁ : a < t₁ := lt_of_le_of_ne ha_mem.1.2 (fun heq ↦ ha_mem.2 (heq ▸ ht₁))
          have hcovV := SmoothArc.chart_subset_range_of_bounded_component_smooth γ (V i)
            (by linarith [ha_mem.1.1]) (hat₁.trans ht₁b) (hb_mem.1.2.trans_lt h2T)
            (fun h ↦ ha_mem.2 ⟨⟨by linarith [ha_mem.1.1], (hat₁.trans ht₁b).trans (hb_mem.1.2.trans_lt h2T)⟩, h⟩)
            (fun h ↦ hb_mem.2 ⟨⟨by linarith [ha_mem.1.1], hb_mem.1.2.trans_lt h2T⟩, h⟩)
            fun t ⟨hat, htb⟩ ↦ by
              have htS : t ∈ S := by
                by_contra htS; rcases le_total t t₁ with hle | hge
                · exact not_lt_of_ge (le_csSup hbddL ⟨⟨ha_mem.1.1.trans hat.le, hle⟩, htS⟩) hat
                · exact not_lt_of_ge (csInf_le hbddR ⟨⟨hge, htb.le.trans hb_mem.1.2⟩, htS⟩) htb
              exact htS.2
          exact hi_not_sub (hcovV.trans fun _ ⟨t, _, ht⟩ ↦ ht ▸ (γ.toDiffeomorph t).2)
        obtain ⟨n₀, hn₀⟩ := (frequently_of_clusterPt' hq_cl ((V i).carrier.isOpen.mem_nhds hqV)).exists
        let t₁ := tSeq n₀; have ht₁ : t₁ ∈ S := ⟨htSeq_mem n₀, hn₀⟩
        have ht₁_gt : (1 / 2 : ℝ) < t₁ := hS_gt_half t₁ ht₁
        have hbddL : BddAbove (Icc (1 / 2 : ℝ) t₁ ∩ Sᶜ) := ⟨t₁, fun _ hx ↦ hx.1.2⟩
        let r := sSup (Icc (1 / 2 : ℝ) t₁ ∩ Sᶜ)
        have hr_mem : r ∈ Icc (1 / 2 : ℝ) t₁ ∩ Sᶜ :=
          (isClosed_Icc.inter hS_open.isClosed_compl).csSup_mem ⟨1 / 2, ⟨le_rfl, ht₁_gt.le⟩, hhalf_notS⟩ hbddL
        have hrt₁ : r < t₁ := lt_of_le_of_ne hr_mem.1.2 (fun heq ↦ hr_mem.2 (heq ▸ ht₁))
        have hS_eq : S = Ioo r γ.T := by
          ext t; constructor
          · intro ht; refine ⟨?_, ht.1.2⟩
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            exacts [hr_mem.2 ht, hr_mem.2 (hno_right_exit t ht r ⟨hlt.le, hrt₁.trans (htSeq_mem n₀).2⟩)]
          · rintro ⟨hrt, htT⟩; rcases le_total t t₁ with hle | hge
            · by_contra htS; exact not_lt_of_ge (le_csSup hbddL ⟨⟨hr_mem.1.1.trans hrt.le, hle⟩, htS⟩) hrt
            · exact hno_right_exit t₁ ht₁ t ⟨hge, htT⟩
        obtain ⟨γ', hsub, hVi⟩ := SmoothArc.extend_smoothArc_across_chart γ (V i) hr_mem.1.1 (hrt₁.trans (htSeq_mem n₀).2) hS_eq
        have hssub : (Finset.univ.filter fun j : Fin m ↦ ¬ ((V j).carrier : Set C) ⊆ (γ'.carrier : Set C)) ⊂
            (Finset.univ.filter fun j : Fin m ↦ ¬ ((V j).carrier : Set C) ⊆ (γ.carrier : Set C)) := by
          rw [Finset.ssubset_iff_of_subset fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact fun h ↦ hj (h.trans hsub)]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_sub⟩, fun h ↦ (Finset.mem_filter.mp h).2 hVi⟩
        exact ih γ' (Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hk))
  obtain ⟨α⟩ := hstep m (SmoothArc.initial V₀) (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _)
  exact ⟨diffeo_smoothSphere_of_periodic α⟩

/-! ### 2. Finite Disjoint Unions `Fin m × M`, Classification, and `𝔑₁ = 0` -/

/-- Pull back a chart on `M` to the `i`-th sheet `{i} × M` of `Fin m × M`. -/
def finProdChart {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    (m : ℕ) (i : Fin m) (e : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph (Fin m × M) H where
  toFun p := e p.2
  invFun y := (i, e.symm y)
  source := ({i} : Set (Fin m)) ×ˢ e.source
  target := e.target
  map_source' _ hp := e.map_source hp.2
  map_target' _ hy := ⟨rfl, e.map_target hy⟩
  left_inv' _ hp := Prod.ext hp.1.symm (e.left_inv hp.2)
  right_inv' _ hy := e.right_inv hy
  open_source := (isOpen_discrete ({i} : Set (Fin m))).prod e.open_source
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn_toFun.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  continuousOn_invFun := continuousOn_const.prodMk e.continuousOn_invFun

/-- Charted space structure on the finite disjoint union `Fin m × M`. -/
instance instChartedSpaceFinProd {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (m : ℕ) : ChartedSpace H (Fin m × M) where
  atlas := {c | ∃ (i : Fin m) (e : OpenPartialHomeomorph M H), e ∈ atlas H M ∧ c = finProdChart m i e}
  chartAt p := finProdChart m p.1 (chartAt H p.2)
  mem_chart_source p := ⟨rfl, mem_chart_source H p.2⟩
  chart_mem_atlas p := ⟨p.1, chartAt H p.2, chart_mem_atlas H p.2, rfl⟩

/-- Smooth manifold structure on the finite disjoint union `Fin m × M`. -/
instance instIsManifoldFinProd {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : WithTop ℕ∞}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M] (m : ℕ) :
    IsManifold I k (Fin m × M) := by
  refine isManifold_of_contDiffOn I k (Fin m × M) ?_
  rintro _ _ ⟨i, e₁, he₁, rfl⟩ ⟨j, e₂, he₂, rfl⟩
  by_cases hij : i = j
  · subst hij
    have hcd : ContDiffOn ℝ k (I ∘ (e₁.symm.trans e₂) ∘ I.symm)
        (I.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range I) := ((contDiffGroupoid k I).compatible he₁ he₂).1
    exact hcd.congr_mono (fun _ _ ↦ rfl) fun y ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2.2⟩, h3⟩
  · have hempty : I.symm ⁻¹' ((finProdChart m i e₁).symm.trans (finProdChart m j e₂)).source ∩ range I = ∅ := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, _⟩; exact hij h2.1
    rw [hempty]; exact contDiffOn_empty

/-- Inclusion of the `i`-th sheet `M → Fin m × M` is `C^k`. -/
lemma contMDiff_finProd_mk {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : WithTop ℕ∞}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M] {m : ℕ} (i : Fin m) :
    ContMDiff I I k (fun x : M ↦ (i, x)) := fun x ↦ by
  let c₁ := chartAt H x
  let c₂ := finProdChart m i c₁
  have hc₁ := IsManifold.subset_maximalAtlas (I := I) (n := k) (chart_mem_atlas H x)
  have hc₂_atl : c₂ ∈ atlas H (Fin m × M) := ⟨i, c₁, chart_mem_atlas H x, rfl⟩
  have hc₂ := IsManifold.subset_maximalAtlas (I := I) (n := k) hc₂_atl
  have hon : ContMDiffOn I I k (fun y : M ↦ (i, y)) c₁.source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := fun y : M ↦ (i, y)) hc₁ hc₂ subset_rfl (fun _ hy ↦ ⟨rfl, hy⟩)]
    exact contDiffOn_id.congr fun y ⟨z, hz, hy⟩ ↦ by
      subst hy
      change (c₂.extend I) (i, (c₁.extend I).symm (c₁.extend I z)) = c₁.extend I z
      rw [c₁.extend_left_inv (I := I) hz]; rfl
  exact ((hon x (mem_chart_source H x)).contMDiffAt
    (c₁.open_source.mem_nhds (mem_chart_source H x))).contMDiffWithinAt

/-- Projection `Fin m × M → M` is `C^k`. -/
lemma contMDiff_finProd_snd {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : WithTop ℕ∞}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M] {m : ℕ} :
    ContMDiff I I k (fun p : Fin m × M ↦ p.2) := fun ⟨i, x⟩ ↦ by
  let c₂ := chartAt H x
  let c₁ := finProdChart m i c₂
  have hc₁_atl : c₁ ∈ atlas H (Fin m × M) := ⟨i, c₂, chart_mem_atlas H x, rfl⟩
  have hc₁ := IsManifold.subset_maximalAtlas (I := I) (n := k) hc₁_atl
  have hc₂ := IsManifold.subset_maximalAtlas (I := I) (n := k) (chart_mem_atlas H x)
  have hon : ContMDiffOn I I k (fun p : Fin m × M ↦ p.2) c₁.source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := fun p : Fin m × M ↦ p.2) hc₁ hc₂ subset_rfl (fun _ hp ↦ hp.2)]
    exact contDiffOn_id.congr fun y ⟨p, hp, hy⟩ ↦ by
      subst hy
      change (c₂.extend I) ((c₁.extend I).symm (c₁.extend I p)).2 = c₁.extend I p
      rw [c₁.extend_left_inv (I := I) hp]; rfl
  exact ((hon (i, x) ⟨rfl, mem_chart_source H x⟩).contMDiffAt
    (c₁.open_source.mem_nhds ⟨rfl, mem_chart_source H x⟩)).contMDiffWithinAt

/-- A map out of `Fin m × M` is `C^k` whenever its restriction to each sheet `M` is `C^k`. -/
lemma contMDiff_finProd_elim {E H E' H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {k : WithTop ℕ∞}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M]
    [TopologicalSpace N] [ChartedSpace H' N] {m : ℕ} {f : Fin m × M → N}
    (hf : ∀ i : Fin m, ContMDiff I I' k (fun x : M ↦ f (i, x))) :
    ContMDiff I I' k f := fun ⟨i, x⟩ ↦ by
  have hAt : ContMDiffAt I I' k (fun p : Fin m × M ↦ f (i, p.2)) (i, x) :=
    (hf i).contMDiffAt.comp (i, x) contMDiff_finProd_snd.contMDiffAt
  have hUo : IsOpen (({i} : Set (Fin m)) ×ˢ (univ : Set M)) :=
    (isOpen_discrete ({i} : Set (Fin m))).prod isOpen_univ
  exact (hAt.congr_of_eventuallyEq (by
    filter_upwards [hUo.mem_nhds ⟨rfl, mem_univ x⟩] with ⟨j, y⟩ ⟨hj, _⟩
    rw [show j = i from hj])).contMDiffWithinAt

/-- `Fin 0 × M` is smoothly diffeomorphic to `PEmpty`. -/
def finZeroProdDiffeoPEmpty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Diffeomorph I I (Fin 0 × M) PEmpty k where
  toFun p := p.1.elim0; invFun e := e.elim
  left_inv p := p.1.elim0; right_inv e := e.elim
  contMDiff_toFun p := p.1.elim0; contMDiff_invFun e := e.elim

/-- `Fin (m + 1) × M` is smoothly diffeomorphic to `(Fin m × M) ⊕ M`. -/
def finSuccProdDiffeoSum {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞)
    (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M] :
    Diffeomorph I I (Fin (m + 1) × M) ((Fin m × M) ⊕ M) k where
  toFun p := Fin.lastCases (Sum.inr p.2) (fun j ↦ Sum.inl (j, p.2)) p.1
  invFun := Sum.elim (fun q ↦ (q.1.castSucc, q.2)) (fun x ↦ (Fin.last m, x))
  left_inv := fun ⟨i, _⟩ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv := fun | .inl (_, _) => by simp | .inr _ => by simp
  contMDiff_toFun := contMDiff_finProd_elim fun i ↦
    Fin.lastCases (by simpa using (ContMDiff.inr : ContMDiff I I k (Sum.inr : M → (Fin m × M) ⊕ M)))
      (fun j ↦ by
        have h : ContMDiff I I k (fun x : M ↦ (Sum.inl (j, x) : (Fin m × M) ⊕ M)) :=
          ContMDiff.inl.comp (contMDiff_finProd_mk j)
        simpa using h) i
  contMDiff_invFun :=
    (contMDiff_finProd_elim fun j ↦ contMDiff_finProd_mk j.castSucc).sumElim
      (contMDiff_finProd_mk (Fin.last m))

/-- `Fin m × SmoothSphere 1` packaged as a `HausdorffSingularManifold` over `PUnit`. -/
abbrev finSmoothSphereOneHSM (m : ℕ) : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 1) where
  M := Fin m × SmoothSphere 1
  f := fun _ ↦ PUnit.unit
  hf := continuous_const

/-- Every finite disjoint union of circles `Fin m × SmoothSphere 1` is null-bordant in `𝔑₁(pt)`. -/
theorem finSmoothSphereOne_nullBordant (m : ℕ) :
    (UnorientedBordismGroupK.mk (finSmoothSphereOneHSM m) : UnorientedBordismGroup 1 PUnit) = 0 := by
  induction m with
  | zero =>
    exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      (finZeroProdDiffeoPEmpty (𝓡 1) ∞ (SmoothSphere 1)) (fun _ ↦ rfl)⟩
  | succ m ih =>
    have hstep : (UnorientedBordismGroupK.mk (finSmoothSphereOneHSM (m + 1)) : UnorientedBordismGroup 1 PUnit) =
        UnorientedBordismGroupK.mk ((finSmoothSphereOneHSM m).sum smoothSphereOneHSM) :=
      Quotient.sound ⟨SmoothBordism.ofDiffeomorph
        (finSuccProdDiffeoSum (𝓡 1) ∞ m (SmoothSphere 1)) (fun _ ↦ rfl)⟩
    rw [hstep, ← UnorientedBordismGroupK.mk_add_mk, ih, smoothSphereOne_nullBordant, zero_add]

/-- Every compact Hausdorff boundaryless smooth 1-manifold is `C^∞` diffeomorphic to a
finite disjoint union of copies of `SmoothSphere 1`. -/
theorem compact_closed_oneManifold_diffeo_fin_spheres
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) (∞ : WithTop ℕ∞) M] [BoundarylessManifold (𝓡 1) M] :
    ∃ m : ℕ, Nonempty (Diffeomorph (𝓡 1) (𝓡 1) M (Fin m × SmoothSphere 1) (∞ : WithTop ℕ∞)) := by
  classical
  have hcomp_open : ∀ x : M, IsOpen (connectedComponent x) := fun x ↦ by
    rw [isOpen_iff_forall_mem_open]; intro y hy
    obtain ⟨V, hyV, _⟩ := exists_smoothIntervalChart_avoiding isClosed_empty (q := y) (Set.notMem_empty y)
    have hIoo_conn : ConnectedSpace (iooOpen (-1) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1))
    have hV_conn : IsConnected (V.carrier : Set M) := by
      have h1 : IsConnected (Subtype.val '' (V.toDiffeomorph '' (univ : Set (iooOpen (-1) 1)))) :=
        (isConnected_univ.image _ V.toDiffeomorph.continuous.continuousOn).image _
          continuous_subtype_val.continuousOn
      convert h1 using 1; ext w; simp only [mem_image, mem_univ, true_and, Subtype.exists]
      exact ⟨fun hw ↦ ⟨w, hw, ⟨(V.toDiffeomorph.symm ⟨w, hw⟩).1, (V.toDiffeomorph.symm ⟨w, hw⟩).2,
        V.toDiffeomorph.apply_symm_apply ⟨w, hw⟩⟩, rfl⟩,
        fun ⟨_, hw, _, hEq⟩ ↦ hEq ▸ hw⟩
    have hV_sub : (V.carrier : Set M) ⊆ connectedComponent x := by
      rw [connectedComponent_eq hy]
      exact hV_conn.isPreconnected.subset_connectedComponent hyV
    exact ⟨V.carrier, hV_sub, V.carrier.isOpen, hyV⟩
  have hsurj : Function.Surjective (ConnectedComponents.mk : M → ConnectedComponents M) :=
    Quotient.mk_surjective
  have hdisc : DiscreteTopology (ConnectedComponents M) := by
    rw [discreteTopology_iff_isOpen_singleton]; intro c
    obtain ⟨x, rfl⟩ := hsurj c
    change IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    have hpre : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x := by
      ext y
      exact ⟨fun h ↦ (show connectedComponent y = connectedComponent x by simpa using h) ▸ mem_connectedComponent,
        fun hy ↦ by simpa using (connectedComponent_eq hy).symm⟩
    rw [hpre]; exact hcomp_open x
  have hcomp_Q : CompactSpace (ConnectedComponents M) :=
    ⟨by
      rw [show (univ : Set (ConnectedComponents M)) = ConnectedComponents.mk '' univ by
        ext c; simp only [mem_univ, mem_image, true_and, true_iff]; exact hsurj c]
      exact isCompact_univ.image continuous_quotient_mk'⟩
  have hfin_Q : Finite (ConnectedComponents M) := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun c : ConnectedComponents M ↦ ({c} : Set _))
      (fun c ↦ isOpen_discrete {c}) (fun c _ ↦ mem_iUnion.mpr ⟨c, rfl⟩)
    exact @Finite.of_fintype _ ⟨s, fun c ↦ by
      obtain ⟨c', hc's, hc'eq⟩ := mem_iUnion₂.mp (hs (mem_univ c))
      exact (mem_singleton_iff.mp hc'eq) ▸ hc's⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents M)
  let compOpen : Fin m → Opens M := fun i ↦
    ⟨(e ∘ ConnectedComponents.mk) ⁻¹' {i},
      (isOpen_discrete ({i} : Set (Fin m))).preimage
        ((continuous_of_discreteTopology (f := e)).comp continuous_quotient_mk')⟩
  have hcomp_closed : ∀ i : Fin m, IsClosed (compOpen i : Set M) := fun i ↦
    (isClosed_discrete ({i} : Set (Fin m))).preimage
      ((continuous_of_discreteTopology (f := e)).comp continuous_quotient_mk')
  have hcomp_diffeo : ∀ i : Fin m,
      Nonempty (Diffeomorph (𝓡 1) (𝓡 1) (compOpen i) (SmoothSphere 1) ∞) := fun i ↦ by
    obtain ⟨x, hx⟩ := hsurj (e.symm i)
    have hx_mem : x ∈ compOpen i := by change e (ConnectedComponents.mk x) = i; rw [hx]; simp
    have hset_eq : (compOpen i : Set M) = connectedComponent x := by
      ext y; change e (ConnectedComponents.mk y) = i ↔ y ∈ connectedComponent x
      rw [← e.eq_symm_apply, ← hx]
      exact ⟨fun h ↦ (show connectedComponent y = connectedComponent x by simpa using h) ▸ mem_connectedComponent,
        fun hy ↦ by simpa using (connectedComponent_eq hy).symm⟩
    have : CompactSpace (compOpen i) := isCompact_iff_compactSpace.mp (hcomp_closed i).isCompact
    have : Nonempty (compOpen i) := ⟨⟨x, hx_mem⟩⟩
    have : ConnectedSpace (compOpen i) :=
      isConnected_iff_connectedSpace.mp (hset_eq.symm ▸ isConnected_connectedComponent)
    exact connected_compact_oneManifold_diffeo_sphere (compOpen i)
  let φ : ∀ i : Fin m, Diffeomorph (𝓡 1) (𝓡 1) (compOpen i) (SmoothSphere 1) ∞ :=
    fun i ↦ Classical.choice (hcomp_diffeo i)
  let toF : M → Fin m × SmoothSphere 1 := fun x ↦
    (e (ConnectedComponents.mk x), φ (e (ConnectedComponents.mk x)) ⟨x, rfl⟩)
  let invF : Fin m × SmoothSphere 1 → M := fun p ↦ ((φ p.1).symm p.2).1
  refine ⟨m, ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x ↦ by dsimp only [toF, invF]; simp
    right_inv := fun ⟨i, z⟩ ↦ by
      dsimp only [toF, invF]
      have hi : e (ConnectedComponents.mk ((φ i).symm z).1) = i := ((φ i).symm z).2
      refine Prod.ext hi ?_
      have h1 : ∀ (j : Fin m) (hj : j = i) (hmem : ((φ i).symm z).1 ∈ compOpen j),
          φ j ⟨((φ i).symm z).1, hmem⟩ = φ i ((φ i).symm z) := fun j hj _ ↦ by subst hj; rfl
      exact (h1 _ hi rfl).trans (by simp)
    contMDiff_toFun := fun x ↦ by
      let i := e (ConnectedComponents.mk x)
      have hx : x ∈ compOpen i := rfl
      let f : M → Fin m × SmoothSphere 1 := fun y ↦
        if hy : y ∈ compOpen i then (i, φ i ⟨y, hy⟩) else (i, smoothSphereBasepoint 1)
      have hf_at : ContMDiffAt (𝓡 1) (𝓡 1) ∞ f x :=
        (contMDiffAt_subtype_iff (U := compOpen i) (f := f) (x := ⟨x, hx⟩)).mp <|
          ((contMDiff_finProd_mk i).comp (φ i).contMDiff).contMDiffAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y : compOpen i ↦ by
              have hy : y.1 ∈ compOpen i := y.2; dsimp only [Function.comp_apply, f]; rw [dif_pos hy])
      refine (hf_at.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(compOpen i).isOpen.mem_nhds hx] with y hy
      have hy_mem : y ∈ compOpen i := hy
      change toF y = f y
      dsimp only [toF, f]; rw [dif_pos hy_mem]
      have hy' : e (ConnectedComponents.mk y) = i := hy
      have h1 : ∀ (j : Fin m) (hj : j = i) (hmem : y ∈ compOpen j),
          (j, φ j ⟨y, hmem⟩) = (i, φ i ⟨y, hj ▸ hmem⟩) := fun j hj _ ↦ by subst hj; rfl
      exact h1 (e (ConnectedComponents.mk y)) hy' rfl
    contMDiff_invFun := contMDiff_finProd_elim fun i ↦
      contMDiff_subtype_val.comp (φ i).symm.contMDiff }⟩⟩

/-- Every closed smooth 1-manifold bounds a compact smooth 2-manifold (finite disjoint union
of closed 2-disks), hence `𝔑₁ = 0`. -/
theorem unorientedBordismGroup_one_eq_zero :
    Subsingleton (UnorientedBordismGroup 1 PUnit) := by
  have hall_zero : ∀ a : UnorientedBordismGroup 1 PUnit, a = 0 := fun a ↦
    Quotient.inductionOn' a fun s ↦ by
      obtain ⟨m, ⟨φ⟩⟩ := compact_closed_oneManifold_diffeo_fin_spheres s.M
      have h1 : (UnorientedBordismGroupK.mk s : UnorientedBordismGroup 1 PUnit) =
          UnorientedBordismGroupK.mk (finSmoothSphereOneHSM m) :=
        Quotient.sound ⟨SmoothBordism.ofDiffeomorph φ (fun _ ↦ Subsingleton.elim _ _)⟩
      exact h1.trans (finSmoothSphereOne_nullBordant m)
  exact Subsingleton.intro fun a b ↦ (hall_zero a).trans (hall_zero b).symm

/-! ### 3. Concrete Non-Vacuous Sanity Checks -/

/-- `SmoothSphere 1` is nonempty (`e₀ ∈ S¹`). -/
theorem smoothSphereOne_nonempty : Nonempty (SmoothSphere 1) :=
  inferInstance

/-- `SmoothSphere 1` satisfies `compact_closed_oneManifold_diffeo_fin_spheres` with `m = 1`. -/
theorem smoothSphereOne_diffeo_finOne_spheres :
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) (SmoothSphere 1) (Fin 1 × SmoothSphere 1) (∞ : WithTop ℕ∞)) :=
  ⟨{ toFun := fun z ↦ (0, z)
     invFun := fun p ↦ p.2
     left_inv := fun _ ↦ rfl
     right_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
     contMDiff_toFun := contMDiff_finProd_mk (0 : Fin 1)
     contMDiff_invFun := contMDiff_finProd_snd }⟩

end SymmetryPhysics.Topology.GeometricBordism
