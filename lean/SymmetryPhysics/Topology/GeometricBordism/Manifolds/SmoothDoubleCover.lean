/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryCollar

/-!
# Smooth 2-Sheeted Covering Spaces

Defines smooth 2-sheeted covering spaces (`SmoothDoubleCover`) over a smooth manifold `B` with a
free smooth deck involution transitive on fibers, together with cover isomorphisms
(`SmoothDoubleCoverIso`), evenly covered neighborhoods (`evenlyCoveredAt`), the trivial cover
(`B ⊕ B → B`), pullbacks along smooth maps (`pullback`), empty covers, and disjoint unions.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-- A smooth 2-sheeted covering space `proj : Total → B` over a smooth manifold `B` with free
smooth deck involution transitive on fibers. -/
structure SmoothDoubleCover.{u} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (B : Type u) [TopologicalSpace B] [ChartedSpace H B] where
  Total : Type u
  [topSpace : TopologicalSpace Total]
  [t2Space : T2Space Total]
  [chartedSpace : ChartedSpace H Total]
  [isManifold : IsManifold I ∞ Total]
  [compactSpace : CompactSpace Total]
  proj : Total → B
  isLocalDiffeomorph_proj : IsLocalDiffeomorph I I ∞ proj
  proj_surjective : Surjective proj
  deck : Total → Total
  contMDiff_deck : ContMDiff I I ∞ deck
  deck_deck : ∀ p, deck (deck p) = p
  deck_ne : ∀ p, deck p ≠ p
  proj_deck : ∀ p, proj (deck p) = proj p
  fiber_two : ∀ p q, proj p = proj q → q = p ∨ q = deck p

namespace SmoothDoubleCover

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

instance (P : SmoothDoubleCover I B) : TopologicalSpace P.Total := P.topSpace
instance (P : SmoothDoubleCover I B) : T2Space P.Total := P.t2Space
instance (P : SmoothDoubleCover I B) : ChartedSpace H P.Total := P.chartedSpace
instance (P : SmoothDoubleCover I B) : IsManifold I ∞ P.Total := P.isManifold
instance (P : SmoothDoubleCover I B) : CompactSpace P.Total := P.compactSpace

lemma contMDiff_proj (P : SmoothDoubleCover I B) : ContMDiff I I ∞ P.proj :=
  P.isLocalDiffeomorph_proj.contMDiff

lemma continuous_proj (P : SmoothDoubleCover I B) : Continuous P.proj :=
  P.contMDiff_proj.continuous

lemma continuous_deck (P : SmoothDoubleCover I B) : Continuous P.deck :=
  P.contMDiff_deck.continuous

lemma deck_injective (P : SmoothDoubleCover I B) : Injective P.deck :=
  Function.LeftInverse.injective P.deck_deck

end SmoothDoubleCover

/-- An isomorphism of smooth 2-sheeted covering spaces over the same base `B`. -/
structure SmoothDoubleCoverIso.{u} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
    (P₁ P₂ : SmoothDoubleCover.{u} I B) where
  toDiffeomorph : Diffeomorph I I P₁.Total P₂.Total ∞
  proj_comp : ∀ p, P₂.proj (toDiffeomorph p) = P₁.proj p

namespace SmoothDoubleCover

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type u} [TopologicalSpace B] [ChartedSpace H B]

/-- Any cover isomorphism automatically commutes with the deck involutions. -/
lemma iso_map_deck {P₁ P₂ : SmoothDoubleCover.{u} I B} (e : SmoothDoubleCoverIso P₁ P₂)
    (p : P₁.Total) : e.toDiffeomorph (P₁.deck p) = P₂.deck (e.toDiffeomorph p) := by
  have hproj : P₂.proj (e.toDiffeomorph p) = P₂.proj (e.toDiffeomorph (P₁.deck p)) := by
    rw [e.proj_comp, e.proj_comp, P₁.proj_deck]
  rcases P₂.fiber_two _ _ hproj with heq | hdeck
  · exact absurd (e.toDiffeomorph.injective heq) (P₁.deck_ne p)
  · exact hdeck

/-- Reflexivity of smooth double cover isomorphisms. -/
def isoRefl (P : SmoothDoubleCover.{u} I B) : SmoothDoubleCoverIso P P where
  toDiffeomorph := Diffeomorph.refl I P.Total ∞
  proj_comp _ := rfl

/-- Symmetry of smooth double cover isomorphisms. -/
def isoSymm {P₁ P₂ : SmoothDoubleCover.{u} I B} (e : SmoothDoubleCoverIso P₁ P₂) :
    SmoothDoubleCoverIso P₂ P₁ where
  toDiffeomorph := e.toDiffeomorph.symm
  proj_comp q := by
    have h := e.proj_comp (e.toDiffeomorph.symm q)
    simpa using h.symm

/-- Transitivity of smooth double cover isomorphisms. -/
def isoTrans {P₁ P₂ P₃ : SmoothDoubleCover.{u} I B}
    (e₁ : SmoothDoubleCoverIso P₁ P₂) (e₂ : SmoothDoubleCoverIso P₂ P₃) :
    SmoothDoubleCoverIso P₁ P₃ where
  toDiffeomorph := e₁.toDiffeomorph.trans e₂.toDiffeomorph
  proj_comp p := (e₂.proj_comp _).trans (e₁.proj_comp p)

/-- Around every point `q ∈ P.Total`, `P.proj` restricts to a smooth diffeomorphism on an open
neighborhood `V ∋ q` disjoint from `P.deck '' V`, yielding a smooth local section on `U ∋ P.proj q`. -/
lemma evenlyCoveredAt [IsManifold I ∞ B] (P : SmoothDoubleCover.{u} I B) (q : P.Total) :
    ∃ (V : Set P.Total) (U : Set B) (s : B → P.Total),
      IsOpen V ∧ q ∈ V ∧ IsOpen U ∧ P.proj q ∈ U ∧
      Disjoint V (P.deck '' V) ∧
      (∀ p ∈ V, P.proj p ∈ U) ∧
      (∀ b ∈ U, s b ∈ V ∧ P.proj (s b) = b) ∧
      (∀ p ∈ V, s (P.proj p) = p) ∧
      ContMDiffOn I I ∞ s U := by
  obtain ⟨φ, hqφ, hφ_eq⟩ := P.isLocalDiffeomorph_proj q
  obtain ⟨O₁, O₂, hO₁o, hO₂o, hqO₁, hdqO₂, hdisjO⟩ := t2_separation (P.deck_ne q).symm
  let V : Set P.Total := φ.source ∩ O₁ ∩ P.deck ⁻¹' O₂
  have hVo : IsOpen V := (φ.open_source.inter hO₁o).inter (hO₂o.preimage P.continuous_deck)
  have hqV : q ∈ V := ⟨⟨hqφ, hqO₁⟩, hdqO₂⟩
  have hVsub : V ⊆ φ.source := inter_subset_left.trans inter_subset_left
  let U : Set B := φ.target ∩ φ.toPartialEquiv.symm ⁻¹' V
  have hUo : IsOpen U := φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage φ.open_target hVo
  have hproj_eq : ∀ p ∈ V, P.proj p = φ.toPartialEquiv p := fun p hp ↦ hφ_eq (hVsub hp)
  refine ⟨V, U, φ.toPartialEquiv.symm, hVo, hqV, hUo, ?_, ?_, ?_, ?_, ?_,
    φ.contMDiffOn_invFun.mono inter_subset_left⟩
  · refine ⟨?_, ?_⟩
    · rw [hproj_eq q hqV]; exact φ.map_source hqφ
    · change φ.toPartialEquiv.symm (P.proj q) ∈ V
      rw [hproj_eq q hqV, φ.toPartialEquiv.left_inv hqφ]; exact hqV
  · rw [Set.disjoint_left]; rintro p hp ⟨p', hp', rfl⟩
    exact Set.disjoint_left.mp hdisjO hp.1.2 hp'.2
  · intro p hp
    refine ⟨?_, ?_⟩
    · rw [hproj_eq p hp]; exact φ.map_source (hVsub hp)
    · change φ.toPartialEquiv.symm (P.proj p) ∈ V
      rw [hproj_eq p hp, φ.toPartialEquiv.left_inv (hVsub hp)]; exact hp
  · intro b hb
    refine ⟨hb.2, ?_⟩
    rw [hproj_eq _ hb.2]; exact φ.toPartialEquiv.right_inv hb.1
  · intro p hp; rw [hproj_eq p hp]; exact φ.toPartialEquiv.left_inv (hVsub hp)

/-- Trivial (disconnected) smooth 2-sheeted cover `B ⊕ B → B` with deck involution `Sum.swap`. -/
def trivial [T2Space B] [CompactSpace B] [IsManifold I ∞ B] : SmoothDoubleCover.{u} I B where
  Total := B ⊕ B
  proj := Sum.elim id id
  isLocalDiffeomorph_proj p := by
    rcases p with b | b
    · refine ⟨{
        toFun := Sum.elim id id
        invFun := Sum.inl
        source := Set.range Sum.inl
        target := univ
        map_source' _ _ := mem_univ _
        map_target' x _ := ⟨x, rfl⟩
        left_inv' := by rintro _ ⟨x, rfl⟩; rfl
        right_inv' _ _ := rfl
        open_source := isOpen_range_inl
        open_target := isOpen_univ
        contMDiffOn_toFun := (contMDiff_id.sumElim contMDiff_id).contMDiffOn
        contMDiffOn_invFun := ContMDiff.inl.contMDiffOn
      }, ⟨b, rfl⟩, fun _ _ ↦ rfl⟩
    · refine ⟨{
        toFun := Sum.elim id id
        invFun := Sum.inr
        source := Set.range Sum.inr
        target := univ
        map_source' _ _ := mem_univ _
        map_target' x _ := ⟨x, rfl⟩
        left_inv' := by rintro _ ⟨x, rfl⟩; rfl
        right_inv' _ _ := rfl
        open_source := isOpen_range_inr
        open_target := isOpen_univ
        contMDiffOn_toFun := (contMDiff_id.sumElim contMDiff_id).contMDiffOn
        contMDiffOn_invFun := ContMDiff.inr.contMDiffOn
      }, ⟨b, rfl⟩, fun _ _ ↦ rfl⟩
  proj_surjective b := ⟨.inl b, rfl⟩
  deck := Sum.swap
  contMDiff_deck := ContMDiff.inr.sumElim ContMDiff.inl
  deck_deck p := Sum.swap_swap p
  deck_ne := fun
    | .inl _ => Sum.inr_ne_inl
    | .inr _ => Sum.inl_ne_inr
  proj_deck := fun | .inl _ => rfl | .inr _ => rfl
  fiber_two p q hpq := by
    rcases p with x | x <;> rcases q with y | y
    · exact Or.inl (congrArg Sum.inl hpq.symm)
    · exact Or.inr (congrArg Sum.inr hpq.symm)
    · exact Or.inr (congrArg Sum.inl hpq.symm)
    · exact Or.inl (congrArg Sum.inr hpq.symm)

/-- Pullback of a smooth 2-sheeted covering space along a smooth map `f : M → B`. -/
def pullback {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace HM M]
    [IsManifold IM ∞ M] [CompactSpace M]
    [T2Space B] [IsManifold I ∞ B]
    (P : SmoothDoubleCover.{u} I B) {f : M → B} (hf : ContMDiff IM I ∞ f) :
    SmoothDoubleCover.{u} IM M :=
  let Total := {p : M × P.Total // f p.1 = P.proj p.2}
  letI : CompactSpace Total :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (hf.continuous.comp continuous_fst)
        (P.continuous_proj.comp continuous_snd)).isCompact
  let mkChart (e : OpenPartialHomeomorph M HM) (V : Set P.Total) (U : Set B) (s : B → P.Total)
      (hVo : IsOpen V) (hUo : IsOpen U)
      (hU : ∀ b ∈ U, s b ∈ V ∧ P.proj (s b) = b)
      (hV : ∀ q ∈ V, s (P.proj q) = q)
      (hs_cont : ContinuousOn s U) : OpenPartialHomeomorph Total HM :=
    let S : Set M := e.source ∩ f ⁻¹' U
    have hSo : IsOpen S := e.open_source.inter (hUo.preimage hf.continuous)
    let T : Set HM := e.target ∩ e.symm ⁻¹' (f ⁻¹' U)
    have hTo : IsOpen T := e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hUo.preimage hf.continuous)
    { toFun := fun p ↦ e p.1.1
      invFun := fun y ↦ open Classical in
        if hy : y ∈ T then ⟨(e.symm y, s (f (e.symm y))), (hU _ hy.2).2.symm⟩
        else ⟨(e.symm y, (P.proj_surjective (f (e.symm y))).choose),
          (P.proj_surjective (f (e.symm y))).choose_spec.symm⟩
      source := {p : Total | p.1.1 ∈ S ∧ p.1.2 ∈ V}
      target := T
      map_source' := fun p hp ↦ ⟨e.map_source hp.1.1, by simp [e.left_inv hp.1.1, hp.1.2]⟩
      map_target' := fun y hy ↦ by
        simp only [mem_ofPred_eq, dif_pos hy]
        exact ⟨⟨e.map_target hy.1, hy.2⟩, (hU _ hy.2).1⟩
      left_inv' := fun p hp ↦ by
        have hT : e p.1.1 ∈ T := ⟨e.map_source hp.1.1, by simp [e.left_inv hp.1.1, hp.1.2]⟩
        simp only [dif_pos hT]
        apply Subtype.ext; apply Prod.ext
        · exact e.left_inv hp.1.1
        · dsimp only
          rw [e.left_inv hp.1.1, p.2]
          exact hV p.1.2 hp.2
      right_inv' := fun y hy ↦ by simp only [dif_pos hy]; exact e.right_inv hy.1
      open_source :=
        (hSo.preimage (continuous_fst.comp continuous_subtype_val)).inter
          (hVo.preimage (continuous_snd.comp continuous_subtype_val))
      open_target := hTo
      continuousOn_toFun := e.continuousOn_toFun.comp
        (continuous_fst.comp continuous_subtype_val).continuousOn (fun _ hp ↦ hp.1.1)
      continuousOn_invFun := by
        have h1 : ContinuousOn (fun y ↦ e.symm y) T := e.continuousOn_invFun.mono inter_subset_left
        have h2 : ContinuousOn (fun y ↦ s (f (e.symm y))) T :=
          hs_cont.comp (hf.continuous.comp_continuousOn h1) (fun _ hy ↦ hy.2)
        have hpair : ContinuousOn (fun y ↦ (e.symm y, s (f (e.symm y)))) T := h1.prodMk h2
        have hsub : ContinuousOn
            (fun y ↦ open Classical in
              if hy : y ∈ T then (⟨(e.symm y, s (f (e.symm y))), (hU _ hy.2).2.symm⟩ : Total)
              else ⟨(e.symm y, (P.proj_surjective (f (e.symm y))).choose),
                (P.proj_surjective (f (e.symm y))).choose_spec.symm⟩) T := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hc : Continuous (fun y : T ↦
              (⟨(e.symm y.1, s (f (e.symm y.1))), (hU _ y.2.2).2.symm⟩ : Total)) :=
            Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hpair) _
          exact hc.congr fun ⟨y, hy⟩ ↦ by simp only [Set.domRestrict, dif_pos hy]
        exact hsub }
  letI : ChartedSpace HM Total :=
    { atlas := {φ | ∃ (e : OpenPartialHomeomorph M HM) (_ : e ∈ atlas HM M)
        (V : Set P.Total) (U : Set B) (s : B → P.Total)
        (hVo : IsOpen V) (hUo : IsOpen U)
        (hU : ∀ b ∈ U, s b ∈ V ∧ P.proj (s b) = b)
        (hV : ∀ q ∈ V, s (P.proj q) = q)
        (hs_cont : ContinuousOn s U),
        φ = mkChart e V U s hVo hUo hU hV hs_cont}
      chartAt := fun p ↦
        let h := P.evenlyCoveredAt p.1.2
        mkChart (chartAt HM p.1.1) h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
          h.choose_spec.choose_spec.choose_spec.1
          h.choose_spec.choose_spec.choose_spec.2.2.1
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.continuousOn
      mem_chart_source := fun p ↦ by
        let h := P.evenlyCoveredAt p.1.2
        refine ⟨⟨mem_chart_source HM p.1.1, ?_⟩, h.choose_spec.choose_spec.choose_spec.2.1⟩
        show f p.1.1 ∈ h.choose_spec.choose
        rw [p.2]
        exact h.choose_spec.choose_spec.choose_spec.2.2.2.1
      chart_mem_atlas := fun p ↦ by
        let h := P.evenlyCoveredAt p.1.2
        exact ⟨chartAt HM p.1.1, chart_mem_atlas HM p.1.1,
          h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
          h.choose_spec.choose_spec.choose_spec.1,
          h.choose_spec.choose_spec.choose_spec.2.2.1,
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1,
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.continuousOn, rfl⟩ }
  haveI : IsManifold IM ∞ Total := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨e₁, he₁, V₁, U₁, s₁, hV₁o, hU₁o, hU₁, hV₁, hs₁, rfl⟩
               ⟨e₂, he₂, V₂, U₂, s₂, hV₂o, hU₂o, hU₂, hV₂, hs₂, rfl⟩
    have hc := (StructureGroupoid.compatible (contDiffGroupoid ∞ IM) he₁ he₂).1
    have hfst : ∀ y', ((mkChart e₁ V₁ U₁ s₁ hV₁o hU₁o hU₁ hV₁ hs₁).symm y').1.1 = e₁.symm y' := by
      intro y'
      change (open Classical in
        if hy : y' ∈ e₁.target ∩ e₁.symm ⁻¹' (f ⁻¹' U₁) then
          (⟨(e₁.symm y', s₁ (f (e₁.symm y'))), (hU₁ _ hy.2).2.symm⟩ : Total)
        else ⟨(e₁.symm y', (P.proj_surjective (f (e₁.symm y'))).choose),
          (P.proj_surjective (f (e₁.symm y'))).choose_spec.symm⟩).1.1 = e₁.symm y'
      split_ifs <;> rfl
    refine (hc.mono ?_).congr ?_
    · rintro y ⟨⟨hy1, hy2⟩, hyr⟩
      have hy1' : IM.symm y ∈ e₁.target ∩ e₁.symm ⁻¹' (f ⁻¹' U₁) := hy1
      refine ⟨⟨hy1'.1, ?_⟩, hyr⟩
      have h2 : ((mkChart e₁ V₁ U₁ s₁ hV₁o hU₁o hU₁ hV₁ hs₁).symm (IM.symm y)).1.1 ∈ e₂.source ∩ f ⁻¹' U₂ := hy2.1
      rw [hfst] at h2
      exact h2.1
    · rintro y _
      change IM (e₂ (((mkChart e₁ V₁ U₁ s₁ hV₁o hU₁o hU₁ hV₁ hs₁).symm (IM.symm y)).1.1)) =
        IM (e₂ (e₁.symm (IM.symm y)))
      rw [hfst]
  { Total := Total
    proj := fun p ↦ p.1.1
    isLocalDiffeomorph_proj := fun p ↦ by
      classical
      obtain ⟨V, U, s, hVo, hpV, hUo, hpU, _, _, hU, hV, hs⟩ := P.evenlyCoveredAt p.1.2
      let e := chartAt HM p.1.1
      let ch := mkChart e V U s hVo hUo hU hV hs.continuousOn
      have hch_mem : ch ∈ IsManifold.maximalAtlas IM ∞ Total :=
        IsManifold.subset_maximalAtlas ⟨e, chart_mem_atlas HM p.1.1, V, U, s, hVo, hUo, hU, hV, hs.continuousOn, rfl⟩
      have he_mem : e ∈ IsManifold.maximalAtlas IM ∞ M :=
        IsManifold.subset_maximalAtlas (chart_mem_atlas HM p.1.1)
      let S : Set M := e.source ∩ f ⁻¹' U
      have hSo : IsOpen S := e.open_source.inter (hUo.preimage hf.continuous)
      let g : M → Total := fun x ↦
        if hx : x ∈ S then ⟨(x, s (f x)), (hU _ hx.2).2.symm⟩
        else ⟨(x, (P.proj_surjective (f x)).choose), (P.proj_surjective (f x)).choose_spec.symm⟩
      have hgfst : ∀ x, (g x).1.1 = x := fun x ↦ by dsimp [g]; split_ifs <;> rfl
      refine ⟨{
        toFun := fun q ↦ q.1.1
        invFun := g
        source := ch.source
        target := S
        map_source' := fun _ hq ↦ hq.1
        map_target' := fun x hx ↦ by
          dsimp only [g]; rw [dif_pos hx]; exact ⟨hx, (hU _ hx.2).1⟩
        left_inv' := fun q hq ↦ by
          dsimp only [g]; rw [dif_pos hq.1]
          refine Subtype.ext (Prod.ext rfl ?_)
          dsimp only; rw [q.2]; exact hV q.1.2 hq.2
        right_inv' := fun x _ ↦ hgfst x
        open_source := ch.open_source
        open_target := hSo
        contMDiffOn_toFun := by
          rw [contMDiffOn_iff_of_mem_maximalAtlas' (e := ch) (e' := e) hch_mem he_mem Subset.rfl (fun _ hq ↦ hq.1.1)]
          refine contDiffOn_id.congr ?_
          rintro _ ⟨q, hq, rfl⟩
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv ch hq, id_eq]; rfl
        contMDiffOn_invFun := by
          rw [contMDiffOn_iff_of_mem_maximalAtlas' (e := e) (e' := ch) he_mem hch_mem inter_subset_left
            (fun x hx ↦ by dsimp only [g]; rw [dif_pos hx]; exact ⟨hx, (hU _ hx.2).1⟩)]
          refine contDiffOn_id.congr ?_
          rintro _ ⟨x, hx, rfl⟩
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv e hx.1, id_eq]
          change IM (e (g x).1.1) = IM (e x); rw [hgfst]
      }, ⟨⟨mem_chart_source HM p.1.1, by show f p.1.1 ∈ U; rw [p.2]; exact hpU⟩, hpV⟩, fun _ _ ↦ rfl⟩
    proj_surjective := fun x ↦ by
      obtain ⟨q, hq⟩ := P.proj_surjective (f x)
      exact ⟨⟨(x, q), hq.symm⟩, rfl⟩
    deck := fun p ↦ ⟨(p.1.1, P.deck p.1.2), p.2.trans (P.proj_deck p.1.2).symm⟩
    contMDiff_deck := fun p ↦ by
      obtain ⟨V, U, s, hVo, hpV, hUo, hpU, _, _, hU, hV, hs⟩ := P.evenlyCoveredAt p.1.2
      let e := chartAt HM p.1.1
      let ch₁ := mkChart e V U s hVo hUo hU hV hs.continuousOn
      let V' := P.deck '' V
      have hV'o : IsOpen V' := by
        have heq : V' = P.deck ⁻¹' V := by
          ext q; constructor
          · rintro ⟨r, hr, rfl⟩; show P.deck (P.deck r) ∈ V; rwa [P.deck_deck]
          · intro hq; exact ⟨P.deck q, hq, P.deck_deck q⟩
        rw [heq]; exact hVo.preimage P.continuous_deck
      let s' := P.deck ∘ s
      have hU' : ∀ b ∈ U, s' b ∈ V' ∧ P.proj (s' b) = b := fun b hb ↦
        ⟨⟨s b, (hU b hb).1, rfl⟩, (P.proj_deck _).trans (hU b hb).2⟩
      have hV' : ∀ q ∈ V', s' (P.proj q) = q := by
        rintro _ ⟨r, hr, rfl⟩; simp only [s', comp_apply, P.proj_deck, hV r hr]
      have hs' : ContinuousOn s' U := P.continuous_deck.comp_continuousOn hs.continuousOn
      let ch₂ := mkChart e V' U s' hV'o hUo hU' hV' hs'
      have hch₁ : ch₁ ∈ IsManifold.maximalAtlas IM ∞ Total :=
        IsManifold.subset_maximalAtlas ⟨e, chart_mem_atlas HM p.1.1, V, U, s, hVo, hUo, hU, hV, hs.continuousOn, rfl⟩
      have hch₂ : ch₂ ∈ IsManifold.maximalAtlas IM ∞ Total :=
        IsManifold.subset_maximalAtlas ⟨e, chart_mem_atlas HM p.1.1, V', U, s', hV'o, hUo, hU', hV', hs', rfl⟩
      have hmd : ContMDiffOn IM IM ∞
          (fun q : Total ↦ (⟨(q.1.1, P.deck q.1.2), q.2.trans (P.proj_deck q.1.2).symm⟩ : Total))
          ch₁.source := by
        rw [contMDiffOn_iff_of_mem_maximalAtlas'
          (f := fun q : Total ↦ (⟨(q.1.1, P.deck q.1.2), q.2.trans (P.proj_deck q.1.2).symm⟩ : Total))
          (e := ch₁) (e' := ch₂) hch₁ hch₂ Subset.rfl
          (fun q hq ↦ ⟨hq.1, ⟨q.1.2, hq.2, rfl⟩⟩)]
        refine contDiffOn_id.congr ?_
        rintro _ ⟨q, hq, rfl⟩
        simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv ch₁ hq, id_eq]; rfl
      have hp_mem : p ∈ ch₁.source :=
        ⟨⟨mem_chart_source HM p.1.1, by show f p.1.1 ∈ U; rw [p.2]; exact hpU⟩, hpV⟩
      exact (hmd p hp_mem).contMDiffAt (ch₁.open_source.mem_nhds hp_mem)
    deck_deck := fun p ↦ Subtype.ext (Prod.ext rfl (P.deck_deck p.1.2))
    deck_ne := fun p h ↦ P.deck_ne p.1.2 (congrArg (fun r : Total ↦ r.1.2) h)
    proj_deck := fun _ ↦ rfl
    fiber_two := fun p q hpq ↦ by
      have hproj : P.proj p.1.2 = P.proj q.1.2 := by rw [← p.2, ← q.2, hpq]
      rcases P.fiber_two p.1.2 q.1.2 hproj with heq | hdeck
      · left; exact Subtype.ext (Prod.ext hpq.symm heq)
      · right; exact Subtype.ext (Prod.ext hpq.symm hdeck) }

/-- Empty smooth 2-sheeted covering space over an empty base manifold. -/
def empty [IsEmpty B] : SmoothDoubleCover.{u} I B :=
  letI : ChartedSpace H PEmpty.{u + 1} := ChartedSpace.empty H PEmpty.{u + 1}
  { Total := PEmpty.{u + 1}
    isManifold := by
      apply isManifold_of_contDiffOn; intro e _ he; exact he.elim
    proj := fun e ↦ e.elim
    isLocalDiffeomorph_proj := fun e ↦ e.elim
    proj_surjective := fun b ↦ (IsEmpty.false b).elim
    deck := fun e ↦ e.elim
    contMDiff_deck := fun e ↦ e.elim
    deck_deck := fun e ↦ e.elim
    deck_ne := fun e ↦ e.elim
    proj_deck := fun e ↦ e.elim
    fiber_two := fun e ↦ e.elim }

/-- Disjoint union of two smooth 2-sheeted covering spaces over `B₁` and `B₂`. -/
def sum {B₁ B₂ : Type u} [TopologicalSpace B₁] [ChartedSpace H B₁]
    [TopologicalSpace B₂] [ChartedSpace H B₂]
    (P₁ : SmoothDoubleCover.{u} I B₁) (P₂ : SmoothDoubleCover.{u} I B₂) :
    SmoothDoubleCover.{u} I (B₁ ⊕ B₂) where
  Total := P₁.Total ⊕ P₂.Total
  proj := Sum.map P₁.proj P₂.proj
  isLocalDiffeomorph_proj := fun p ↦ by
    rcases p with p₁ | p₂
    · obtain ⟨φ, hp₁, hφ⟩ := P₁.isLocalDiffeomorph_proj p₁
      refine ⟨{
        toFun := Sum.map P₁.proj P₂.proj
        invFun := Sum.elim (fun b ↦ .inl (φ.toPartialEquiv.symm b)) (fun _ ↦ .inl p₁)
        source := Sum.inl '' φ.source
        target := Sum.inl '' φ.target
        map_source' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨φ.toPartialEquiv x, φ.map_source hx, by simp [Sum.map, hφ hx]⟩
        map_target' := by rintro _ ⟨b, hb, rfl⟩; exact ⟨φ.toPartialEquiv.symm b, φ.map_target hb, rfl⟩
        left_inv' := by
          rintro _ ⟨x, hx, rfl⟩
          simp [Sum.map, hφ hx, φ.toPartialEquiv.left_inv hx]
        right_inv' := by
          rintro _ ⟨b, hb, rfl⟩
          simp [Sum.map, hφ (φ.map_target hb), φ.toPartialEquiv.right_inv hb]
        open_source := isOpenMap_inl _ φ.open_source
        open_target := isOpenMap_inl _ φ.open_target
        contMDiffOn_toFun :=
          ((ContMDiff.inl.comp P₁.contMDiff_proj).sumElim
            (ContMDiff.inr.comp P₂.contMDiff_proj)).contMDiffOn
        contMDiffOn_invFun := by
          rintro _ ⟨b, hb, rfl⟩
          have h1 : ContMDiffAt I I ∞ (fun y : B₁ ↦ Sum.inl (φ.toPartialEquiv.symm y) : B₁ → P₁.Total ⊕ P₂.Total) b :=
            ContMDiff.inl.contMDiffAt.comp b (φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hb))
          have h2 : ContMDiffAt I I ∞ (Sum.elim (fun y ↦ Sum.inl (φ.toPartialEquiv.symm y)) (fun _ ↦ .inl p₁) :
              B₁ ⊕ B₂ → P₁.Total ⊕ P₂.Total) (.inl b) := by
            have hopen : IsOpen (Set.range (@Sum.inl B₁ B₂)) := isOpen_range_inl
            have h3 : ContMDiffAt I I ∞
                ((fun y : B₁ ↦ Sum.inl (φ.toPartialEquiv.symm y) : B₁ → P₁.Total ⊕ P₂.Total) ∘
                  Sum.elim id (fun _ : B₂ ↦ b)) (.inl b) :=
              h1.comp (.inl b) (contMDiff_id.sumElim contMDiff_const).contMDiffAt
            exact h3.congr_of_eventuallyEq (by
              filter_upwards [hopen.mem_nhds ⟨b, rfl⟩] with z hz
              rcases hz with ⟨b', rfl⟩; rfl)
          exact h2.contMDiffWithinAt
      }, ⟨p₁, hp₁, rfl⟩, fun _ _ ↦ rfl⟩
    · obtain ⟨φ, hp₂, hφ⟩ := P₂.isLocalDiffeomorph_proj p₂
      refine ⟨{
        toFun := Sum.map P₁.proj P₂.proj
        invFun := Sum.elim (fun _ ↦ .inr p₂) (fun b ↦ .inr (φ.toPartialEquiv.symm b))
        source := Sum.inr '' φ.source
        target := Sum.inr '' φ.target
        map_source' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨φ.toPartialEquiv x, φ.map_source hx, by simp [Sum.map, hφ hx]⟩
        map_target' := by rintro _ ⟨b, hb, rfl⟩; exact ⟨φ.toPartialEquiv.symm b, φ.map_target hb, rfl⟩
        left_inv' := by
          rintro _ ⟨x, hx, rfl⟩
          simp [Sum.map, hφ hx, φ.toPartialEquiv.left_inv hx]
        right_inv' := by
          rintro _ ⟨b, hb, rfl⟩
          simp [Sum.map, hφ (φ.map_target hb), φ.toPartialEquiv.right_inv hb]
        open_source := isOpenMap_inr _ φ.open_source
        open_target := isOpenMap_inr _ φ.open_target
        contMDiffOn_toFun :=
          ((ContMDiff.inl.comp P₁.contMDiff_proj).sumElim
            (ContMDiff.inr.comp P₂.contMDiff_proj)).contMDiffOn
        contMDiffOn_invFun := by
          rintro _ ⟨b, hb, rfl⟩
          have h1 : ContMDiffAt I I ∞ (fun y : B₂ ↦ Sum.inr (φ.toPartialEquiv.symm y) : B₂ → P₁.Total ⊕ P₂.Total) b :=
            ContMDiff.inr.contMDiffAt.comp b (φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hb))
          have h2 : ContMDiffAt I I ∞ (Sum.elim (fun _ ↦ .inr p₂) (fun y ↦ Sum.inr (φ.toPartialEquiv.symm y)) :
              B₁ ⊕ B₂ → P₁.Total ⊕ P₂.Total) (.inr b) := by
            have hopen : IsOpen (Set.range (@Sum.inr B₁ B₂)) := isOpen_range_inr
            have h3 : ContMDiffAt I I ∞
                ((fun y : B₂ ↦ Sum.inr (φ.toPartialEquiv.symm y) : B₂ → P₁.Total ⊕ P₂.Total) ∘
                  Sum.elim (fun _ : B₁ ↦ b) id) (.inr b) :=
              h1.comp (.inr b) (contMDiff_const.sumElim contMDiff_id).contMDiffAt
            exact h3.congr_of_eventuallyEq (by
              filter_upwards [hopen.mem_nhds ⟨b, rfl⟩] with z hz
              rcases hz with ⟨b', rfl⟩; rfl)
          exact h2.contMDiffWithinAt
      }, ⟨p₂, hp₂, rfl⟩, fun _ _ ↦ rfl⟩
  proj_surjective := fun
    | .inl b₁ => let ⟨p, hp⟩ := P₁.proj_surjective b₁; ⟨.inl p, congrArg Sum.inl hp⟩
    | .inr b₂ => let ⟨p, hp⟩ := P₂.proj_surjective b₂; ⟨.inr p, congrArg Sum.inr hp⟩
  deck := Sum.map P₁.deck P₂.deck
  contMDiff_deck := (ContMDiff.inl.comp P₁.contMDiff_deck).sumElim (ContMDiff.inr.comp P₂.contMDiff_deck)
  deck_deck := fun | .inl p => congrArg Sum.inl (P₁.deck_deck p) | .inr p => congrArg Sum.inr (P₂.deck_deck p)
  deck_ne := fun | .inl p => fun h ↦ P₁.deck_ne p (Sum.inl_injective h) | .inr p => fun h ↦ P₂.deck_ne p (Sum.inr_injective h)
  proj_deck := fun | .inl p => congrArg Sum.inl (P₁.proj_deck p) | .inr p => congrArg Sum.inr (P₂.proj_deck p)
  fiber_two := fun p q h ↦ by
    rcases p with p₁ | p₂ <;> rcases q with q₁ | q₂
    · rcases P₁.fiber_two p₁ q₁ (Sum.inl_injective h) with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · rcases P₂.fiber_two p₂ q₂ (Sum.inr_injective h) with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]

end SmoothDoubleCover

end SymmetryPhysics.Topology.GeometricBordism
