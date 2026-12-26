/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SeamPushUT

/-!
# Connected-Fiber Monodromy, Parameterized Path Lifting, and Circle Loop

Establishes:
1. `monodromy_deck_of_connected`: any continuous lift of an embedded `S¹` into a smooth double
   cover whose preimage is connected reverses sheets after one full period.
2. `exists_param_path_lift`: local parameterized path lifting on `[a, b]` into a smooth double
   cover.
3. `seamCircleLoop`: continuous `2π`-periodic parameterization of `S¹` starting at `seamUnitNeg`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

section MonodromyAndParamLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type u} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

omit [IsManifold I ∞ B] in
/-- If `γ : ℝ → B` maps `[0, 2π)` injectively onto a set whose preimage in `P` is connected, and
`γ(2π) = γ(0)`, then any continuous lift `Γ` on `[0, 2π]` reverses sheets: `Γ(2π) = P.deck (Γ(0))`. -/
lemma monodromy_deck_of_connected (P : SmoothDoubleCover.{u} I B) {γ : ℝ → B}
    (hγ_inj : InjOn γ (Ico 0 (2 * Real.pi))) (hγ_per : γ (2 * Real.pi) = γ 0)
    (hconn : IsConnected (P.proj ⁻¹' (γ '' Icc 0 (2 * Real.pi))))
    {Γ : Icc (0 : ℝ) (2 * Real.pi) → P.Total} (hΓ_cont : Continuous Γ)
    (hΓ_proj : ∀ t, P.proj (Γ t) = γ t.1) :
    Γ ⟨2 * Real.pi, by positivity, le_rfl⟩ = P.deck (Γ ⟨0, le_rfl, by positivity⟩) := by
  have h0_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rcases P.fiber_two (Γ ⟨0, le_rfl, h0_le⟩) (Γ ⟨2 * Real.pi, h0_le, le_rfl⟩)
      ((hΓ_proj ⟨0, le_rfl, h0_le⟩).trans (hγ_per.symm.trans (hΓ_proj ⟨2 * Real.pi, h0_le, le_rfl⟩).symm)) with heq | heq
  · exfalso
    let K : Set P.Total := Set.range Γ
    have hKc : IsClosed K := (isCompact_range hΓ_cont).isClosed
    have hDKc : IsClosed (P.deck '' K) := ((isCompact_range hΓ_cont).image P.continuous_deck).isClosed
    have hdisj : Disjoint K (P.deck '' K) := by
      rw [Set.disjoint_left]; rintro _ ⟨t₁, rfl⟩ ⟨_, ⟨t₂, rfl⟩, h⟩
      have hγ_eq : γ t₁.1 = γ t₂.1 := by rw [← hΓ_proj t₁, ← h, P.proj_deck, hΓ_proj t₂]
      have ht_eq : Γ t₁ = Γ t₂ := by
        by_cases h1 : t₁.1 = 2 * Real.pi
        · have ht1 : t₁ = ⟨2 * Real.pi, h0_le, le_rfl⟩ := Subtype.ext h1
          by_cases h2 : t₂.1 = 2 * Real.pi
          · rw [ht1, show t₂ = ⟨2 * Real.pi, h0_le, le_rfl⟩ from Subtype.ext h2]
          · have ht2 : t₂.1 ∈ Ico 0 (2 * Real.pi) := ⟨t₂.2.1, lt_of_le_of_ne t₂.2.2 h2⟩
            have h0 : t₂.1 = 0 := (hγ_inj ⟨le_rfl, by positivity⟩ ht2
              (hγ_per.symm.trans ((congrArg γ h1).symm.trans hγ_eq))).symm
            rw [ht1, show t₂ = ⟨0, le_rfl, h0_le⟩ from Subtype.ext h0]; exact heq
        · have ht1 : t₁.1 ∈ Ico 0 (2 * Real.pi) := ⟨t₁.2.1, lt_of_le_of_ne t₁.2.2 h1⟩
          by_cases h2 : t₂.1 = 2 * Real.pi
          · have h0 : t₁.1 = 0 := (hγ_inj ⟨le_rfl, by positivity⟩ ht1
              (hγ_per.symm.trans ((congrArg γ h2).symm.trans hγ_eq.symm))).symm
            rw [show t₁ = ⟨0, le_rfl, h0_le⟩ from Subtype.ext h0,
              show t₂ = ⟨2 * Real.pi, h0_le, le_rfl⟩ from Subtype.ext h2]; exact heq.symm
          · exact congrArg Γ (Subtype.ext (hγ_inj ht1 ⟨t₂.2.1, lt_of_le_of_ne t₂.2.2 h2⟩ hγ_eq))
      exact P.deck_ne (Γ t₂) (h.trans ht_eq)
    have hcov : P.proj ⁻¹' (γ '' Icc 0 (2 * Real.pi)) ⊆ K ∪ P.deck '' K := by
      rintro q ⟨t, ht, hqt⟩
      rcases P.fiber_two (Γ ⟨t, ht⟩) q ((hΓ_proj ⟨t, ht⟩).trans hqt) with rfl | rfl
      · exact Or.inl ⟨⟨t, ht⟩, rfl⟩
      · exact Or.inr ⟨Γ ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
    have hK_ne : (P.proj ⁻¹' (γ '' Icc 0 (2 * Real.pi)) ∩ K).Nonempty :=
      ⟨Γ ⟨0, le_rfl, h0_le⟩, ⟨⟨0, ⟨le_rfl, h0_le⟩, (hΓ_proj ⟨0, le_rfl, h0_le⟩).symm⟩, ⟨⟨0, le_rfl, h0_le⟩, rfl⟩⟩⟩
    have hDK_ne : (P.proj ⁻¹' (γ '' Icc 0 (2 * Real.pi)) ∩ (P.deck '' K)).Nonempty :=
      ⟨P.deck (Γ ⟨0, le_rfl, h0_le⟩), ⟨⟨0, ⟨le_rfl, h0_le⟩, by rw [P.proj_deck, hΓ_proj]⟩,
        ⟨Γ ⟨0, le_rfl, h0_le⟩, ⟨⟨0, le_rfl, h0_le⟩, rfl⟩, rfl⟩⟩⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected K (P.deck '' K) hKc hDKc hcov
        (by rw [hdisj.inter_eq, Set.inter_empty]) with hsub | hsub
    · rcases hDK_ne with ⟨q, hqS, hqDK⟩; exact Set.disjoint_left.mp hdisj (hsub hqS) hqDK
    · rcases hK_ne with ⟨q, hqS, hqK⟩; exact Set.disjoint_left.mp hdisj hqK (hsub hqS)
  · exact heq

/-- Local parameterized path lifting on `[a, b]` into a smooth double cover `P`. -/
lemma exists_param_path_lift {X : Type*} [TopologicalSpace X] (P : SmoothDoubleCover.{u} I B)
    {β : X × ℝ → B} (hβ : Continuous β) {x₀ : X} {V₀ : Set X} (hV₀ : IsOpen V₀) (hx₀ : x₀ ∈ V₀)
    {a b : ℝ} (hab : a ≤ b) {σ : V₀ → P.Total} (hσ : Continuous σ)
    (hσ_proj : ∀ x : V₀, P.proj (σ x) = β (x.1, a)) :
    ∃ (W : Set X), IsOpen W ∧ x₀ ∈ W ∧ ∃ (hWV : W ⊆ V₀)
      (Γ : W × Icc a b → P.Total),
      Continuous Γ ∧ (∀ x : W, Γ (x, ⟨a, left_mem_Icc.mpr hab⟩) = σ ⟨x.1, hWV x.2⟩) ∧
      (∀ p : W × Icc a b, P.proj (Γ p) = β (p.1.1, p.2.1)) := by
  have hcov_t : ∀ t : Icc a b, ∃ (U_x : Set X) (δ : ℝ) (V : Set P.Total) (U : Set B) (s : B → P.Total),
      IsOpen U_x ∧ x₀ ∈ U_x ∧ 0 < δ ∧ IsOpen V ∧ IsOpen U ∧
      Disjoint V (P.deck '' V) ∧ (∀ b ∈ U, s b ∈ V ∧ P.proj (s b) = b) ∧
      (∀ p ∈ V, s (P.proj p) = p) ∧ ContinuousOn s U ∧
      ∀ x ∈ U_x, ∀ r ∈ Metric.ball t.1 δ, β (x, r) ∈ U := fun t ↦ by
    obtain ⟨qt, hqt⟩ := P.proj_surjective (β (x₀, t.1))
    obtain ⟨V, U, s, hVo, _, hUo, hqU, hdisj, _, hU, hV, hs⟩ := P.evenlyCoveredAt qt
    rw [hqt] at hqU
    obtain ⟨U_x, U_r, hUxo, hUro, hxUx, htUr, hsub⟩ := isOpen_prod_iff.mp (hUo.preimage hβ) x₀ t.1 hqU
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hUro t.1 htUr
    exact ⟨U_x, δ, V, U, s, hUxo, hxUx, hδpos, hVo, hUo, hdisj, hU, hV, hs.continuousOn,
      fun x hx r hr ↦ hsub ⟨hx, hδ hr⟩⟩
  choose Ux δ V U s hUxo hxUx hδpos hVo hUo hdisj hU hV hs hmap using hcov_t
  obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b ↦ Metric.ball t.1 (δ t))
    (fun _ ↦ Metric.isOpen_ball) (fun r hr ↦ mem_iUnion.mpr ⟨⟨r, hr⟩, Metric.mem_ball_self (hδpos ⟨r, hr⟩)⟩)
  let W : Set X := V₀ ∩ ⋂ t ∈ F, Ux t
  have hWo : IsOpen W := hV₀.inter (isOpen_biInter_finset fun t _ ↦ hUxo t)
  have hx₀W : x₀ ∈ W := ⟨hx₀, mem_iInter₂.mpr fun t _ ↦ hxUx t⟩
  have hWV : W ⊆ V₀ := inter_subset_left
  let S : Set ℝ := {t | ∃ (hat : a ≤ t), t ≤ b ∧ ∃ Γ : W × Icc a t → P.Total,
    Continuous Γ ∧ (∀ x : W, Γ (x, ⟨a, le_rfl, hat⟩) = σ ⟨x.1, hWV x.2⟩) ∧
    ∀ p : W × Icc a t, P.proj (Γ p) = β (p.1.1, p.2.1)}
  have haS : a ∈ S := ⟨le_rfl, hab, fun p ↦ σ ⟨p.1.1, hWV p.1.2⟩,
    hσ.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _),
    fun _ ↦ rfl, fun p ↦ by have : p.2.1 = a := le_antisymm p.2.2.2 p.2.2.1; rw [this]; exact hσ_proj _⟩
  have hbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.choose_spec.1⟩
  let c := sSup S
  have hac : a ≤ c := le_csSup hbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.choose_spec.1
  obtain ⟨t₀, ht₀F, hc_ball⟩ := mem_iUnion₂.mp (hFcov ⟨hac, hcb⟩)
  obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball c hc_ball
  have ht1 : ∃ t₁ ∈ S, c - ε < t₁ ∧ t₁ ≤ c := by
    by_cases hca : c = a
    · exact ⟨a, haS, by linarith, hca.symm.le⟩
    · obtain ⟨t₁, ht₁S, ht₁gt⟩ := (lt_csSup_iff hbdd ⟨a, haS⟩).mp (show c - ε < c by linarith)
      exact ⟨t₁, ht₁S, ht₁gt, le_csSup hbdd ht₁S⟩
  obtain ⟨t₁, ⟨hat₁, _, Γ₁, hΓ₁_cont, hΓ₁_0, hΓ₁_proj⟩, ht₁_gt, ht₁_le⟩ := ht1
  let d := min b (c + ε / 2)
  have ht₁d : t₁ ≤ d := le_min (ht₁_le.trans hcb) (by linarith)
  have hmapU : ∀ (x : W) (r : ℝ), r ∈ Icc t₁ d → β (x.1, r) ∈ U t₀ := fun x r hr ↦
    hmap t₀ x.1 (mem_iInter₂.mp x.2.2 t₀ ht₀F) r (hε <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2, min_le_right b (c + ε / 2)]⟩)
  let g : W × Icc t₁ d → P.Total := fun p ↦
    open Classical in
    if Γ₁ (p.1, ⟨t₁, hat₁, le_rfl⟩) ∈ V t₀ then s t₀ (β (p.1.1, p.2.1))
    else P.deck (s t₀ (β (p.1.1, p.2.1)))
  have hs_comp : Continuous (fun p : W × Icc t₁ d ↦ s t₀ (β (p.1.1, p.2.1))) :=
    (continuousOn_iff_continuous_domRestrict.mp (hs t₀)).comp
      (Continuous.subtype_mk (hβ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) fun p ↦ hmapU p.1 p.2.1 p.2.2)
  have hg_cont : Continuous g := by
    let P_set : Set (W × Icc t₁ d) := {p | Γ₁ (p.1, ⟨t₁, hat₁, le_rfl⟩) ∈ V t₀}
    have hP_open : IsOpen P_set := (hVo t₀).preimage (hΓ₁_cont.comp (continuous_fst.prodMk continuous_const))
    have hP_compl : P_setᶜ = {p | Γ₁ (p.1, ⟨t₁, hat₁, le_rfl⟩) ∈ P.deck '' V t₀} := by
      ext p; simp only [mem_compl_iff, mem_ofPred_eq, P_set]
      have hbU : β (p.1.1, t₁) ∈ U t₀ := hmapU p.1 t₁ ⟨le_rfl, ht₁d⟩
      rcases P.fiber_two (s t₀ (β (p.1.1, t₁))) (Γ₁ (p.1, ⟨t₁, hat₁, le_rfl⟩))
          ((hU t₀ _ hbU).2.trans (hΓ₁_proj (p.1, ⟨t₁, hat₁, le_rfl⟩)).symm) with hEq | hEq
      · exact ⟨fun hnot ↦ (hnot (hEq ▸ (hU t₀ _ hbU).1)).elim,
          fun hmem ↦ (Set.disjoint_left.mp (hdisj t₀) (hEq ▸ (hU t₀ _ hbU).1) hmem).elim⟩
      · exact ⟨fun _ ↦ ⟨s t₀ (β (p.1.1, t₁)), (hU t₀ _ hbU).1, hEq.symm⟩,
          fun _ hmem ↦ Set.disjoint_left.mp (hdisj t₀) hmem ⟨s t₀ (β (p.1.1, t₁)), (hU t₀ _ hbU).1, hEq.symm⟩⟩
    have hP_clopen : IsClopen P_set :=
      ⟨by rw [← isOpen_compl_iff, hP_compl]
          have hDV_open : IsOpen (P.deck '' V t₀) := by
            have : P.deck '' V t₀ = P.deck ⁻¹' V t₀ := by
              ext q; exact ⟨fun ⟨p, hp, h⟩ ↦ by change P.deck q ∈ V t₀; rw [← h, P.deck_deck]; exact hp,
                fun hq ↦ ⟨P.deck q, hq, P.deck_deck q⟩⟩
            rw [this]; exact (hVo t₀).preimage P.continuous_deck
          exact hDV_open.preimage (hΓ₁_cont.comp (continuous_fst.prodMk continuous_const)), hP_open⟩
    rw [continuous_iff_isClosed]; intro K hK
    have hpre : g ⁻¹' K = (P_set ∩ (fun p : W × Icc t₁ d ↦ s t₀ (β (p.1.1, p.2.1))) ⁻¹' K) ∪
        (P_setᶜ ∩ (fun p : W × Icc t₁ d ↦ P.deck (s t₀ (β (p.1.1, p.2.1)))) ⁻¹' K) := by
      ext p; by_cases hp : Γ₁ (p.1, ⟨t₁, hat₁, le_rfl⟩) ∈ V t₀
      · simp [g, P_set, hp]
      · simp [g, P_set, hp]
    rw [hpre]
    exact (hP_clopen.isClosed.inter (hK.preimage hs_comp)).union
      (hP_clopen.isOpen.isClosed_compl.inter (hK.preimage (P.continuous_deck.comp hs_comp)))
  have hg_eq : ∀ x : W, g (x, ⟨t₁, le_rfl, ht₁d⟩) = Γ₁ (x, ⟨t₁, hat₁, le_rfl⟩) := fun x ↦ by
    have hbU : β (x.1, t₁) ∈ U t₀ := hmapU x t₁ ⟨le_rfl, ht₁d⟩
    by_cases hmem : Γ₁ (x, ⟨t₁, hat₁, le_rfl⟩) ∈ V t₀
    · simp only [g, if_pos hmem]; rw [← hΓ₁_proj (x, ⟨t₁, hat₁, le_rfl⟩)]; exact hV t₀ _ hmem
    · simp only [g, if_neg hmem]
      rcases P.fiber_two (s t₀ (β (x.1, t₁))) (Γ₁ (x, ⟨t₁, hat₁, le_rfl⟩))
          ((hU t₀ _ hbU).2.trans (hΓ₁_proj (x, ⟨t₁, hat₁, le_rfl⟩)).symm) with hEq | hEq
      · exact (hmem (hEq ▸ (hU t₀ _ hbU).1)).elim
      · exact hEq.symm
  have hg_proj : ∀ p : W × Icc t₁ d, P.proj (g p) = β (p.1.1, p.2.1) := fun p ↦ by
    by_cases hmem : Γ₁ (p.1, ⟨t₁, hat₁, le_rfl⟩) ∈ V t₀
    · simp only [g, if_pos hmem]; exact (hU t₀ _ (hmapU p.1 p.2.1 p.2.2)).2
    · simp only [g, if_neg hmem]; rw [P.proj_deck]; exact (hU t₀ _ (hmapU p.1 p.2.1 p.2.2)).2
  let Γ₂ : W × Icc a d → P.Total := fun p ↦
    if h : p.2.1 ≤ t₁ then Γ₁ (p.1, ⟨p.2.1, p.2.2.1, h⟩) else g (p.1, ⟨p.2.1, le_of_not_ge h, p.2.2.2⟩)
  have hΓ₂_cont : Continuous Γ₂ := by
    let f1 : W × Icc a d → P.Total := fun p ↦ Γ₁ (p.1, ⟨min p.2.1 t₁, le_min p.2.2.1 hat₁, min_le_right _ _⟩)
    let f2 : W × Icc a d → P.Total := fun p ↦ g (p.1, ⟨max p.2.1 t₁, le_max_right _ _, max_le p.2.2.2 ht₁d⟩)
    have hf1 : Continuous f1 := hΓ₁_cont.comp (continuous_fst.prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).min continuous_const) _))
    have hf2 : Continuous f2 := hg_cont.comp (continuous_fst.prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).max continuous_const) _))
    rw [continuous_iff_isClosed]; intro K hK
    have hpre : Γ₂ ⁻¹' K = ({p : W × Icc a d | p.2.1 ≤ t₁} ∩ f1 ⁻¹' K) ∪
        ({p : W × Icc a d | t₁ ≤ p.2.1} ∩ f2 ⁻¹' K) := by
      ext p; by_cases h : p.2.1 ≤ t₁
      · have hF : Γ₂ p = f1 p := by
          simp only [Γ₂, f1, dif_pos h]; congr 1; exact Prod.ext rfl (Subtype.ext (min_eq_left h).symm)
        refine ⟨fun hp ↦ Or.inl ⟨h, by change f1 p ∈ K; rw [← hF]; exact hp⟩, ?_⟩
        rintro (⟨_, h1⟩ | ⟨hge, h2⟩)
        · change Γ₂ p ∈ K; rw [hF]; exact h1
        · have ht : p.2.1 = t₁ := le_antisymm h hge
          have h12 : f1 p = f2 p := by
            simp only [f1, f2]
            have ha' : (⟨min p.2.1 t₁, le_min p.2.2.1 hat₁, min_le_right _ _⟩ : Icc a t₁) = ⟨t₁, hat₁, le_rfl⟩ :=
              Subtype.ext (by simp [ht])
            have hb' : (⟨max p.2.1 t₁, le_max_right _ _, max_le p.2.2.2 ht₁d⟩ : Icc t₁ d) = ⟨t₁, le_rfl, ht₁d⟩ :=
              Subtype.ext (by simp [ht])
            rw [ha', hb', hg_eq p.1]
          change Γ₂ p ∈ K; rw [hF, h12]; exact h2
      · have hge : t₁ ≤ p.2.1 := le_of_not_ge h
        have hF : Γ₂ p = f2 p := by
          simp only [Γ₂, f2, dif_neg h]; congr 1; exact Prod.ext rfl (Subtype.ext (max_eq_left hge).symm)
        refine ⟨fun hp ↦ Or.inr ⟨hge, by change f2 p ∈ K; rw [← hF]; exact hp⟩, ?_⟩
        rintro (⟨hle, _⟩ | ⟨_, h2⟩)
        · exact (h hle).elim
        · change Γ₂ p ∈ K; rw [hF]; exact h2
    rw [hpre]
    exact ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter (hK.preimage hf1)).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter (hK.preimage hf2))
  have hdS : d ∈ S := ⟨hat₁.trans ht₁d, min_le_left _ _, Γ₂, hΓ₂_cont,
    fun x ↦ by simp only [Γ₂, dif_pos hat₁]; exact hΓ₁_0 x,
    fun p ↦ by by_cases h : p.2.1 ≤ t₁ <;> simp [Γ₂, h, hΓ₁_proj, hg_proj]⟩
  have hdc : d ≤ c := le_csSup hbdd hdS
  have hbc : b ≤ c := by by_contra hlt; push Not at hlt; have : c < d := lt_min hlt (by linarith); linarith
  have hdb : d = b := le_antisymm (min_le_left _ _) (le_min le_rfl (by linarith))
  rw [hdb] at hdS; exact ⟨W, hWo, hx₀W, hWV, hdS.choose_spec.2⟩

end MonodromyAndParamLift

/-- Parameterization of `S¹` starting at `seamUnitNeg = (0, -1)`. -/
def seamCircleLoop (t : ℝ) : SmoothSphere 1 :=
  ⟨!₂[Real.sin t, -Real.cos t], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [Real.sin_sq_add_cos_sq]⟩

lemma continuous_seamCircleLoop : Continuous seamCircleLoop :=
  Continuous.subtype_mk (PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun i ↦ by
    fin_cases i; exact Real.continuous_sin; exact Real.continuous_cos.neg)) _

lemma seamCircleLoop_zero : seamCircleLoop 0 = seamUnitNeg := by
  apply Subtype.ext; rw [seamUnitNeg_val]; ext i; fin_cases i <;> simp [seamCircleLoop]

lemma seamCircleLoop_two_pi : seamCircleLoop (2 * Real.pi) = seamCircleLoop 0 := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [seamCircleLoop]

lemma seamCircleLoop_injOn : InjOn seamCircleLoop (Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ h
  have hsin : Real.sin t₁ = Real.sin t₂ := congrArg (fun u : SmoothSphere 1 ↦ u.1 0) h
  have hcos : Real.cos t₁ = Real.cos t₂ := neg_injective (congrArg (fun u : SmoothSphere 1 ↦ u.1 1) h)
  have hcm : Complex.exp (t₁ * Complex.I) = Complex.exp (t₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hcm; obtain ⟨k, hk⟩ := hcm
  have hr : t₁ = t₂ + k * (2 * Real.pi) := by have := congrArg Complex.im hk; simp at this; linarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [ht₁.2, ht₂.1, Real.pi_pos])
    have h2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [ht₁.1, ht₂.2, Real.pi_pos])
    omega
  rw [hk0] at hr; simpa using hr

lemma seamCircleLoop_surj : Set.range (fun t : Icc (0 : ℝ) (2 * Real.pi) ↦ seamCircleLoop t.1) = univ := by
  ext u; simp only [mem_range, mem_univ, iff_true]
  let z : ℂ := ⟨-u.1 1, u.1 0⟩
  have hz : ‖z‖ = 1 := by
    have hn : ‖u.1‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp u.2]
    rw [EuclideanSpace.norm_eq] at hn
    have hsq : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hn; rw [Real.sq_sqrt (by positivity)] at this
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
    rw [Complex.norm_def, Complex.normSq_apply]; change Real.sqrt _ = 1
    have : (-u.1 1) * (-u.1 1) + u.1 0 * u.1 0 = 1 := by nlinarith
    rw [this, Real.sqrt_one]
  let θ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hθ : θ ∈ Icc 0 (2 * Real.pi) := by
    dsimp only [θ]; split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
  refine ⟨⟨θ, hθ⟩, Subtype.ext (by
    have hcos : Real.cos θ = -u.1 1 := by
      have hc := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz; norm_num at hz)
      rw [hz, div_one] at hc; dsimp only [θ]; split_ifs
      · exact hc
      · rw [Real.cos_add_two_pi]; exact hc
    have hsin : Real.sin θ = u.1 0 := by
      have hs := Complex.sin_arg z; rw [hz, div_one] at hs; dsimp only [θ]; split_ifs
      · exact hs
      · rw [Real.sin_add_two_pi]; exact hs
    ext i; fin_cases i
    · exact hsin
    · change -Real.cos θ = u.1 1; rw [hcos, neg_neg])⟩

end SymmetryPhysics.Topology.GeometricBordism
