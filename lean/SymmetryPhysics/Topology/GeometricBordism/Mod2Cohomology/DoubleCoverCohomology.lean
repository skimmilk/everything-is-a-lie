/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2CoveringLift
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCircleClassification

/-!
# Mod-2 Cohomology Classifying Class of a 2-Sheeted Covering Space

Defines topological 2-sheeted covering spaces (`TopDoubleCover B`) over any topological space `B`,
upgrades any `SmoothDoubleCover I B` via `toTopDoubleCover`, defines continuous pullbacks and
isomorphisms, and constructs the canonical mod-2 classifying cohomology class
`doubleCoverClass P : topCohomology B 1` via singular 1-simplex lifting.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Topological 2-Sheeted Covering Spaces -/

/-- A topological 2-sheeted covering space `proj : Total → B` with free deck involution `deck`. -/
structure TopDoubleCover (B : Type) [TopologicalSpace B] where
  Total : Type
  [topSpace : TopologicalSpace Total]
  proj : Total → B
  continuous_proj : Continuous proj
  deck : Total → Total
  continuous_deck : Continuous deck
  deck_deck : ∀ p, deck (deck p) = p
  deck_ne : ∀ p, deck p ≠ p
  proj_deck : ∀ p, proj (deck p) = proj p
  proj_surjective : Surjective proj
  fiber_two : ∀ p q, proj p = proj q → q = p ∨ q = deck p
  isCoveringMap_proj : IsCoveringMap proj
attribute [instance] TopDoubleCover.topSpace
/-- An isomorphism of topological 2-sheeted covering spaces over `B`. -/
structure TopDoubleCoverIso {B : Type} [TopologicalSpace B] (P₁ P₂ : TopDoubleCover B) where
  toHomeomorph : P₁.Total ≃ₜ P₂.Total
  proj_comp : ∀ p, P₂.proj (toHomeomorph p) = P₁.proj p

namespace TopDoubleCover

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

lemma iso_map_deck {P₁ P₂ : TopDoubleCover B} (e : TopDoubleCoverIso P₁ P₂) (p : P₁.Total) :
    e.toHomeomorph (P₁.deck p) = P₂.deck (e.toHomeomorph p) := by
  have hp : P₂.proj (e.toHomeomorph p) = P₂.proj (e.toHomeomorph (P₁.deck p)) := by
    rw [e.proj_comp, e.proj_comp, P₁.proj_deck]
  rcases P₂.fiber_two (e.toHomeomorph p) (e.toHomeomorph (P₁.deck p)) hp with h | h
  · exact absurd (e.toHomeomorph.injective h) (P₁.deck_ne p)
  · exact h

/-- Any topological 2-sheeted cover of a Hausdorff base is Hausdorff. -/
lemma t2Space_total [T2Space B] (P : TopDoubleCover B) : T2Space P.Total := by
  refine ⟨fun p₁ p₂ hne ↦ ?_⟩
  by_cases hp : P.proj p₁ = P.proj p₂
  · obtain ⟨hdisc, U, hpU, _, hpreU, H, hH⟩ := P.isCoveringMap_proj (P.proj p₁)
    let _ : DiscreteTopology (P.proj ⁻¹' {P.proj p₁}) := hdisc
    have hp₂U : P.proj p₂ ∈ U := hp ▸ hpU
    let f₁ := (H ⟨p₁, hpU⟩).2; let f₂ := (H ⟨p₂, hp₂U⟩).2
    have hfne : f₁ ≠ f₂ := fun hEq ↦ hne <| congrArg Subtype.val <| H.injective <|
      Prod.ext (Subtype.ext ((hH ⟨p₁, hpU⟩).trans (hp.trans (hH ⟨p₂, hp₂U⟩).symm))) hEq
    refine ⟨Subtype.val '' (H ⁻¹' (Set.univ ×ˢ ({f₁} : Set _))),
      Subtype.val '' (H ⁻¹' (Set.univ ×ˢ ({f₂} : Set _))),
      hpreU.isOpenMap_subtype_val _ ((isOpen_univ.prod (isOpen_discrete {f₁})).preimage H.continuous),
      hpreU.isOpenMap_subtype_val _ ((isOpen_univ.prod (isOpen_discrete {f₂})).preimage H.continuous),
      ⟨⟨p₁, hpU⟩, ⟨mem_univ _, rfl⟩, rfl⟩, ⟨⟨p₂, hp₂U⟩, ⟨mem_univ _, rfl⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨q₁, ⟨_, h1⟩, rfl⟩ ⟨q₂, ⟨_, h2⟩, hq⟩
    exact hfne ((mem_singleton_iff.mp h1).symm.trans ((Subtype.ext hq.symm : q₁ = q₂) ▸ mem_singleton_iff.mp h2))
  · obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hd⟩ := t2_separation hp
    exact ⟨P.proj ⁻¹' U₁, P.proj ⁻¹' U₂, hU₁.preimage P.continuous_proj, hU₂.preimage P.continuous_proj,
      h1, h2, hd.preimage P.proj⟩

/-- Pullback of a topological 2-sheeted covering space along any continuous map `f : C(A, B)`. -/
def pullback (P : TopDoubleCover B) (f : C(A, B)) : TopDoubleCover A where
  Total := {p : A × P.Total // f p.1 = P.proj p.2}
  proj p := p.1.1; continuous_proj := continuous_fst.comp continuous_subtype_val
  deck p := ⟨(p.1.1, P.deck p.1.2), p.2.trans (P.proj_deck p.1.2).symm⟩
  continuous_deck := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (P.continuous_deck.comp (continuous_snd.comp continuous_subtype_val))) _
  deck_deck p := Subtype.ext (Prod.ext rfl (P.deck_deck p.1.2))
  deck_ne p h := P.deck_ne p.1.2 (congrArg (fun r : {p : A × P.Total // f p.1 = P.proj p.2} ↦ r.1.2) h)
  proj_deck _ := rfl; proj_surjective a := let ⟨q, hq⟩ := P.proj_surjective (f a); ⟨⟨(a, q), hq.symm⟩, rfl⟩
  fiber_two p q hpq := by
    rcases P.fiber_two p.1.2 q.1.2 (p.2.symm.trans ((congrArg f hpq).trans q.2)) with h | h
    · exact Or.inl (Subtype.ext (Prod.ext hpq.symm h))
    · exact Or.inr (Subtype.ext (Prod.ext hpq.symm h))
  isCoveringMap_proj a := by
    obtain ⟨hdisc, U, hfaU, hUo, _, H, hH⟩ := P.isCoveringMap_proj (f a)
    let _ : DiscreteTopology (P.proj ⁻¹' {f a}) := hdisc
    let V : Set A := f ⁻¹' U
    have hVo : IsOpen V := hUo.preimage f.continuous
    let pMap : {p : A × P.Total // f p.1 = P.proj p.2} → A := fun p ↦ p.1.1
    have hpU : ∀ z : pMap ⁻¹' V, P.proj z.1.1.2 ∈ U := fun z ↦ by
      rw [← z.1.2]; exact z.2
    have hinv_eq : ∀ u : ↥V × (P.proj ⁻¹' {f a}),
        f u.1.1 = P.proj (H.symm (⟨f u.1.1, u.1.2⟩, u.2)).1 := fun u ↦ by
      have h1 := hH (H.symm (⟨f u.1.1, u.1.2⟩, u.2))
      rw [H.apply_symm_apply] at h1; exact h1
    let Hpb : (pMap ⁻¹' V) ≃ₜ ↥V × (P.proj ⁻¹' {f a}) :=
      { toFun := fun z ↦ (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hpU z⟩).2)
        invFun := fun u ↦ ⟨⟨(u.1.1, (H.symm (⟨f u.1.1, u.1.2⟩, u.2)).1), hinv_eq u⟩, u.1.2⟩
        left_inv := fun z ↦ Subtype.ext <| Subtype.ext <| Prod.ext rfl <| by
          let w : P.proj ⁻¹' U := ⟨z.1.1.2, hpU z⟩
          have hw1 : (H w).1 = ⟨f z.1.1.1, z.2⟩ := Subtype.ext ((hH w).trans z.1.2.symm)
          have hpair : ((⟨f z.1.1.1, z.2⟩ : U), (H w).2) = H w := Prod.ext hw1.symm rfl
          change (H.symm (⟨f z.1.1.1, z.2⟩, (H w).2)).1 = w.1
          rw [hpair, H.symm_apply_apply]
        right_inv := fun u ↦ Prod.ext rfl <| by
          change (H (H.symm (⟨f u.1.1, u.1.2⟩, u.2))).2 = u.2; rw [H.apply_symm_apply]
        continuous_toFun :=
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun z ↦ z.2).prodMk
            (continuous_snd.comp (H.continuous.comp
              ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hpU)))
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp (H.symm.continuous.comp
              (((f.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk fun u ↦ u.1.2).prodMk
                continuous_snd)))) hinv_eq) (fun u ↦ u.1.2) }
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := P.proj ⁻¹' {f a})
      ⟨hdisc, V, hfaU, hVo, hVo.preimage (continuous_fst.comp continuous_subtype_val), Hpb, fun _ ↦ rfl⟩

/-- Any two continuous lifts of the same map from a connected space into `P` are either globally
equal or globally related by `P.deck`. -/
lemma lift_eq_or_deck {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (P : TopDoubleCover B) (F₁ F₂ : C(X, P.Total))
    (h : ∀ x, P.proj (F₁ x) = P.proj (F₂ x)) :
    (∀ x, F₁ x = F₂ x) ∨ (∀ x, F₁ x = P.deck (F₂ x)) := by
  let S : Set X := {x | F₁ x = F₂ x}
  let T : Set X := {x | F₁ x = P.deck (F₂ x)}
  have hopen_eq : ∀ G₁ G₂ : C(X, P.Total), (∀ x, P.proj (G₁ x) = P.proj (G₂ x)) →
      IsOpen {x | G₁ x = G₂ x} := fun G₁ G₂ hG ↦ by
    rw [isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨hdisc, U, hxU, hUo, _, H, hH⟩ := P.isCoveringMap_proj (P.proj (G₁ x))
    let _ : DiscreteTopology (P.proj ⁻¹' {P.proj (G₁ x)}) := hdisc
    let O₁ : Set X := (P.proj ∘ G₁) ⁻¹' U
    have hO₁o : IsOpen O₁ := hUo.preimage (P.continuous_proj.comp G₁.continuous)
    let gPair : O₁ → (P.proj ⁻¹' {P.proj (G₁ x)}) × (P.proj ⁻¹' {P.proj (G₁ x)}) := fun y ↦
      ((H ⟨G₁ y.1, y.2⟩).2, (H ⟨G₂ y.1, by change P.proj (G₂ y.1) ∈ U; rw [← hG y.1]; exact y.2⟩).2)
    have hgPair : Continuous gPair :=
      (continuous_snd.comp (H.continuous.comp ((G₁.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ y.2))).prodMk
        (continuous_snd.comp (H.continuous.comp ((G₂.continuous.comp continuous_subtype_val).subtype_mk
          fun y ↦ by change P.proj (G₂ y.1) ∈ U; rw [← hG y.1]; exact y.2)))
    let D : Set ((P.proj ⁻¹' {P.proj (G₁ x)}) × (P.proj ⁻¹' {P.proj (G₁ x)})) := {p | p.1 = p.2}
    refine ⟨Subtype.val '' (gPair ⁻¹' D), ?_, hO₁o.isOpenMap_subtype_val _ ((isOpen_discrete D).preimage hgPair),
      ⟨⟨x, hxU⟩, by show (H ⟨G₁ x, hxU⟩).2 = (H ⟨G₂ x, _⟩).2; congr 2; exact Subtype.ext hx, rfl⟩⟩
    rintro _ ⟨y, hyD, rfl⟩
    let q₁ : P.proj ⁻¹' U := ⟨G₁ y.1, y.2⟩
    let q₂ : P.proj ⁻¹' U := ⟨G₂ y.1, by change P.proj (G₂ y.1) ∈ U; rw [← hG y.1]; exact y.2⟩
    exact congrArg Subtype.val (H.injective (Prod.ext (Subtype.ext ((hH q₁).trans ((hG y.1).trans (hH q₂).symm))) hyD))
  have hcompl : Sᶜ = T := by
    ext x; simp only [mem_compl_iff, mem_ofPred_eq, S, T]
    exact ⟨fun hne ↦ (P.fiber_two (F₂ x) (F₁ x) (h x).symm).resolve_left hne,
      fun hdeck heq ↦ P.deck_ne (F₂ x) (heq.symm.trans hdeck).symm⟩
  have hclopen : IsClopen S :=
    ⟨by
      rw [← isOpen_compl_iff, hcompl]
      exact hopen_eq F₁ ⟨P.deck ∘ F₂, P.continuous_deck.comp F₂.continuous⟩
        (fun x ↦ (h x).trans (P.proj_deck (F₂ x)).symm),
      hopen_eq F₁ F₂ h⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · right; intro x
    have hx : x ∈ Sᶜ := by simp [hemp]
    rwa [hcompl] at hx
  · left; intro x
    have hx : x ∈ S := by simp [huniv]
    exact hx

/-- Unique continuous lift of a singular `m`-simplex into `P` with prescribed basepoint value. -/
lemma existsUnique_simplex_lift (P : TopDoubleCover B) {m : ℕ}
    (f : C(stdSimplex ℝ (Fin (m + 1)), B))
    (a₀ : stdSimplex ℝ (Fin (m + 1))) (e₀ : P.Total) (he : P.proj e₀ = f a₀) :
    ∃! F : C(stdSimplex ℝ (Fin (m + 1)), P.Total), F a₀ = e₀ ∧ P.proj ∘ F = f :=
  P.isCoveringMap_proj.existsUnique_continuousMap_lifts f a₀ e₀ he

end TopDoubleCover

/-! ### 2. Upgrading `SmoothDoubleCover` to `TopDoubleCover` -/

/-- Upgrade any `SmoothDoubleCover I B` over a smooth manifold `B` to a `TopDoubleCover B`. -/
def SmoothDoubleCover.toTopDoubleCover {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    (P : SmoothDoubleCover.{0} I B) : TopDoubleCover B where
  Total := P.Total; proj := P.proj; continuous_proj := P.continuous_proj
  deck := P.deck; continuous_deck := P.continuous_deck
  deck_deck := P.deck_deck; deck_ne := P.deck_ne; proj_deck := P.proj_deck
  proj_surjective := P.proj_surjective; fiber_two := P.fiber_two
  isCoveringMap_proj b := by
    classical
    obtain ⟨q₀, hq₀⟩ := P.proj_surjective b
    obtain ⟨V, U, s, hVo, _, hUo, hqU, hdisj, _, hU, hV, hs⟩ := P.evenlyCoveredAt q₀
    rw [hq₀] at hqU
    have hV'o : IsOpen (P.deck '' V) := by
      have heq : P.deck '' V = P.deck ⁻¹' V := by
        ext p; exact ⟨fun ⟨r, hr, h⟩ ↦ by rw [← h]; show P.deck (P.deck r) ∈ V; rwa [P.deck_deck],
          fun hp ↦ ⟨P.deck p, hp, P.deck_deck p⟩⟩
      rw [heq]; exact hVo.preimage P.continuous_deck
    have hmem_or : ∀ z : P.proj ⁻¹' U, z.1 ∈ V ∨ z.1 ∈ P.deck '' V := fun z ↦ by
      rcases P.fiber_two (s (P.proj z.1)) z.1 ((hU _ z.2).2) with h | h
      · exact Or.inl (h ▸ (hU _ z.2).1)
      · exact Or.inr ⟨s (P.proj z.1), (hU _ z.2).1, h.symm⟩
    let φ : (P.proj ⁻¹' U) ≃ₜ U × Bool :=
      { toFun := fun z ↦ (⟨P.proj z.1, z.2⟩, decide (z.1 ∈ V))
        invFun := fun ub ↦ ⟨if ub.2 then s ub.1.1 else P.deck (s ub.1.1), by
          cases ub.2 <;> simp [(hU _ ub.1.2).2, P.proj_deck, ub.1.2]⟩
        left_inv := fun z ↦ Subtype.ext <| by
          by_cases hzV : z.1 ∈ V
          · simp [hzV, hV _ hzV]
          · simp only [decide_eq_false hzV, Bool.false_eq_true, ↓reduceIte]
            rcases (hmem_or z).resolve_left hzV with ⟨r, hrV, hrEq⟩
            rw [← hrEq, P.proj_deck, hV r hrV]
        right_inv := fun ⟨u, b⟩ ↦ by
          cases b
          · refine Prod.ext (Subtype.ext (by simp [P.proj_deck, (hU _ u.2).2])) ?_
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
            exact fun hmem ↦ Set.disjoint_left.mp hdisj hmem ⟨s u.1, (hU _ u.2).1, rfl⟩
          · exact Prod.ext (Subtype.ext (by simp [(hU _ u.2).2])) (by simp [(hU _ u.2).1])
        continuous_toFun := by
          refine Continuous.prodMk ((P.continuous_proj.comp continuous_subtype_val).subtype_mk fun z ↦ z.2) ?_
          rw [continuous_discrete_rng]; intro b; cases b
          · have hEq : (fun z : P.proj ⁻¹' U ↦ decide (z.1 ∈ V)) ⁻¹' {false} = Subtype.val ⁻¹' (P.deck '' V) := by
              ext z; simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not]
              exact ⟨fun h ↦ (hmem_or z).resolve_left h, fun h hVmem ↦ Set.disjoint_left.mp hdisj hVmem h⟩
            rw [hEq]; exact hV'o.preimage continuous_subtype_val
          · have hEq : (fun z : P.proj ⁻¹' U ↦ decide (z.1 ∈ V)) ⁻¹' {true} = Subtype.val ⁻¹' V := by ext z; simp
            rw [hEq]; exact hVo.preimage continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          rw [continuous_iff_continuousAt]; rintro ⟨u, b⟩
          have hs_cont : Continuous (fun v : U ↦ s v.1) :=
            continuousOn_iff_continuous_domRestrict.mp hs.continuousOn
          have hnhds : (Set.univ ×ˢ ({b} : Set Bool)) ∈ 𝓝 (u, b) :=
            (isOpen_univ.prod (isOpen_discrete {b})).mem_nhds ⟨mem_univ _, rfl⟩
          cases b
          · refine (P.continuous_deck.comp (hs_cont.comp continuous_fst)).continuousAt.congr ?_
            filter_upwards [hnhds] with p hp; simp [mem_singleton_iff.mp hp.2]
          · refine (hs_cont.comp continuous_fst).continuousAt.congr ?_
            filter_upwards [hnhds] with p hp; simp [mem_singleton_iff.mp hp.2] }
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
      ⟨inferInstance, U, hqU, hUo, hUo.preimage P.continuous_proj, φ, fun _ ↦ rfl⟩

/-- Upgrade a `SmoothDoubleCoverIso` to a `TopDoubleCoverIso`. -/
def SmoothDoubleCoverIso.toTopDoubleCoverIso {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] [IsManifold I ∞ B] {P₁ P₂ : SmoothDoubleCover.{0} I B}
    (e : SmoothDoubleCoverIso.{0} P₁ P₂) :
    TopDoubleCoverIso P₁.toTopDoubleCover P₂.toTopDoubleCover :=
  ⟨e.toDiffeomorph.toHomeomorph, e.proj_comp⟩

/-! ### 3. Monodromy 1-Cocycle and Classifying Class `doubleCoverClass` -/

section MonodromyClass

variable {B : Type} [TopologicalSpace B]

/-- Mod-2 sheet sign of `p : P.Total` relative to a pointwise section `s : B → P.Total`. -/
def sheetSign (P : TopDoubleCover B) (s : B → P.Total) (p : P.Total) : ZMod 2 :=
  open Classical in if p = s (P.proj p) then 0 else 1

lemma sheetSign_section (P : TopDoubleCover B) {s : B → P.Total} (hs : ∀ b, P.proj (s b) = b)
    (b : B) : sheetSign P s (s b) = 0 := by unfold sheetSign; rw [hs b, if_pos rfl]

lemma sheetSign_deck (P : TopDoubleCover B) {s : B → P.Total} (hs : ∀ b, P.proj (s b) = b)
    (p : P.Total) : sheetSign P s (P.deck p) = sheetSign P s p + 1 := by
  unfold sheetSign; rw [P.proj_deck]
  rcases P.fiber_two (s (P.proj p)) p (hs (P.proj p)) with h | h
  · rw [h, hs, if_neg (P.deck_ne _), if_pos rfl]; decide
  · rw [h, P.proj_deck, hs, P.deck_deck, if_pos rfl, if_neg (P.deck_ne _)]; decide

/-- Canonical lift of a singular `m`-simplex starting at `s (σ v₀)`. -/
def canonicalLift (P : TopDoubleCover B) {s : B → P.Total} (hs : ∀ b, P.proj (s b) = b)
    {m : ℕ} (σ : (topSSet B).obj (op ⦋m⦌)) : C(stdSimplex ℝ (Fin (m + 1)), P.Total) :=
  Classical.choose (P.existsUnique_simplex_lift ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌) σ)
    (stdSimplex.vertex 0) _ (hs _))

lemma canonicalLift_v0 (P : TopDoubleCover B) {s : B → P.Total} (hs : ∀ b, P.proj (s b) = b)
    {m : ℕ} (σ : (topSSet B).obj (op ⦋m⦌)) :
    canonicalLift P hs σ (stdSimplex.vertex 0) =
      s ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌) σ (stdSimplex.vertex 0)) :=
  (Classical.choose_spec (P.existsUnique_simplex_lift ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌) σ)
    (stdSimplex.vertex 0) _ (hs _))).1.1

lemma canonicalLift_proj (P : TopDoubleCover B) {s : B → P.Total} (hs : ∀ b, P.proj (s b) = b)
    {m : ℕ} (σ : (topSSet B).obj (op ⦋m⦌)) (t : stdSimplex ℝ (Fin (m + 1))) :
    P.proj (canonicalLift P hs σ t) = (TopCat.of B).toSSetObjEquiv (op ⦋m⦌) σ t :=
  congrFun (Classical.choose_spec (P.existsUnique_simplex_lift ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌) σ)
    (stdSimplex.vertex 0) _ (hs _))).1.2 t

/-- Monodromy mod-2 singular 1-cochain associated to a pointwise section `s` of `P`. -/
def monodromyCochain (P : TopDoubleCover B) {s : B → P.Total} (hs : ∀ b, P.proj (s b) = b) :
    Mod2Cochain (topSSet B) 1 :=
  fun γ ↦ sheetSign P s (canonicalLift P hs γ (stdSimplex.vertex 1))

/-- Universal lift formula: for any continuous lift `F : Δ¹ → P.Total` of `γ`,
`monodromyCochain P hs γ = sheetSign P s (F v₀) + sheetSign P s (F v₁)`. -/
theorem monodromyCochain_eval_of_lift (P : TopDoubleCover B) {s : B → P.Total}
    (hs : ∀ b, P.proj (s b) = b) (γ : (topSSet B).obj (op ⦋1⦌))
    (F : C(stdSimplex ℝ (Fin 2), P.Total))
    (hF : ∀ t, P.proj (F t) = (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ t) :
    monodromyCochain P hs γ =
      sheetSign P s (F (stdSimplex.vertex 0)) + sheetSign P s (F (stdSimplex.vertex 1)) := by
  unfold monodromyCochain
  have hrel : ∀ t, P.proj (F t) = P.proj (canonicalLift P hs γ t) :=
    fun t ↦ (hF t).trans (canonicalLift_proj P hs γ t).symm
  have h0 : sheetSign P s (canonicalLift P hs γ (stdSimplex.vertex 0)) = 0 := by
    rw [canonicalLift_v0, sheetSign_section P hs]
  rcases P.lift_eq_or_deck F (canonicalLift P hs γ) hrel with heq | hdeck
  · rw [heq, heq, h0, zero_add]
  · rw [hdeck, hdeck, sheetSign_deck P hs, sheetSign_deck P hs, h0]
    have h1 : ∀ a : ZMod 2, a = (0 + 1) + (a + 1) := by decide
    exact h1 _

/-- `monodromyCochain P hs` is a mod-2 singular 1-cocycle. -/
theorem monodromyCochain_mem_cocycles (P : TopDoubleCover B) {s : B → P.Total}
    (hs : ∀ b, P.proj (s b) = b) :
    monodromyCochain P hs ∈ cocycles (topSSet B) 1 := by
  change coboundary (topSSet B) 1 (monodromyCochain P hs) = 0; funext τ
  change ∑ i : Fin 3, monodromyCochain P hs ((topSSet B).δ i τ) = 0; rw [Fin.sum_univ_three]
  let T := canonicalLift P hs τ
  have hface : ∀ i : Fin 3,
      monodromyCochain P hs ((topSSet B).δ i τ) =
        sheetSign P s (T (stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex 0))) +
        sheetSign P s (T (stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex 1))) := fun i ↦
    monodromyCochain_eval_of_lift P hs ((topSSet B).δ i τ)
      (T.comp ⟨stdSimplex.map (SimplexCategory.δ i), stdSimplex.continuous_map _⟩)
      (fun t ↦ canonicalLift_proj P hs τ (stdSimplex.map (SimplexCategory.δ i) t))
  rw [hface 0, hface 1, hface 2]; simp only [stdSimplex.map_vertex]
  rw [show (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) = 1 by decide,
    show (SimplexCategory.δ (0 : Fin 3)) (1 : Fin 2) = 2 by decide,
    show (SimplexCategory.δ (1 : Fin 3)) (0 : Fin 2) = 0 by decide,
    show (SimplexCategory.δ (1 : Fin 3)) (1 : Fin 2) = 2 by decide,
    show (SimplexCategory.δ (2 : Fin 3)) (0 : Fin 2) = 0 by decide,
    show (SimplexCategory.δ (2 : Fin 3)) (1 : Fin 2) = 1 by decide]
  exact (by decide : ∀ x y z : ZMod 2, (y + z) + (x + z) + (x + y) = 0) _ _ _

/-- The cohomology class of `monodromyCochain P hs` is independent of the choice of pointwise
section `s`. -/
theorem monodromyClass_indep_section (P : TopDoubleCover B)
    {s₁ s₂ : B → P.Total} (hs₁ : ∀ b, P.proj (s₁ b) = b) (hs₂ : ∀ b, P.proj (s₂ b) = b) :
    cohomologyMk (topSSet B) 1 ⟨monodromyCochain P hs₁, monodromyCochain_mem_cocycles P hs₁⟩ =
      cohomologyMk (topSSet B) 1 ⟨monodromyCochain P hs₂, monodromyCochain_mem_cocycles P hs₂⟩ := by
  rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  let c : Mod2Cochain (topSSet B) 0 :=
    fun v ↦ sheetSign P s₁ (s₂ ((TopCat.of B).toSSetObjEquiv (op ⦋0⦌) v (stdSimplex.vertex 0)))
  refine ⟨c, Subtype.ext (funext fun γ ↦ ?_)⟩
  change ∑ i : Fin 2, c ((topSSet B).δ i γ) = monodromyCochain P hs₁ γ - monodromyCochain P hs₂ γ
  rw [Fin.sum_univ_two, zmod2_sub_eq_add]
  let F := canonicalLift P hs₁ γ
  rw [monodromyCochain_eval_of_lift P hs₁ γ F (canonicalLift_proj P hs₁ γ),
    monodromyCochain_eval_of_lift P hs₂ γ F (canonicalLift_proj P hs₁ γ)]
  have hrel : ∀ p : P.Total,
      sheetSign P s₁ p + sheetSign P s₂ p = sheetSign P s₁ (s₂ (P.proj p)) := fun p ↦ by
    rcases P.fiber_two (s₂ (P.proj p)) p (hs₂ (P.proj p)) with h | h
    · rw [h, hs₂, sheetSign_section P hs₂, add_zero]
    · rw [h, P.proj_deck, hs₂, sheetSign_deck P hs₁, sheetSign_deck P hs₂, sheetSign_section P hs₂]
      have hz : ∀ a : ZMod 2, (a + 1) + (0 + 1) = a := by decide
      exact hz _
  have hv0 : (TopCat.of B).toSSetObjEquiv (op ⦋0⦌) ((topSSet B).δ 1 γ) (stdSimplex.vertex 0) =
      (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ (stdSimplex.vertex 0) := by
    change (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ (stdSimplex.map (SimplexCategory.δ 1) (stdSimplex.vertex 0)) = _
    rw [stdSimplex.map_vertex]; rfl
  have hv1 : (TopCat.of B).toSSetObjEquiv (op ⦋0⦌) ((topSSet B).δ 0 γ) (stdSimplex.vertex 0) =
      (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ (stdSimplex.vertex 1) := by
    change (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ (stdSimplex.map (SimplexCategory.δ 0) (stdSimplex.vertex 0)) = _
    rw [stdSimplex.map_vertex]; rfl
  dsimp only [c]; rw [hv0, hv1, ← canonicalLift_proj P hs₁ γ (stdSimplex.vertex 0),
    ← canonicalLift_proj P hs₁ γ (stdSimplex.vertex 1), ← hrel (F (stdSimplex.vertex 0)),
    ← hrel (F (stdSimplex.vertex 1))]
  ring

/-- The canonical mod-2 classifying cohomology class `w₁(P) ∈ H¹(B; 𝔽₂)` of a 2-sheeted covering
space `P : TopDoubleCover B`. -/
def doubleCoverClass (P : TopDoubleCover B) : topCohomology B 1 :=
  cohomologyMk (topSSet B) 1
    ⟨monodromyCochain P (fun b ↦ (P.proj_surjective b).choose_spec),
      monodromyCochain_mem_cocycles P (fun b ↦ (P.proj_surjective b).choose_spec)⟩

lemma doubleCoverClass_eq_of_section (P : TopDoubleCover B) {s : B → P.Total}
    (hs : ∀ b, P.proj (s b) = b) :
    doubleCoverClass P =
      cohomologyMk (topSSet B) 1 ⟨monodromyCochain P hs, monodromyCochain_mem_cocycles P hs⟩ :=
  monodromyClass_indep_section P _ hs

/-- Naturality of `doubleCoverClass` under pullback along any continuous map `f : C(A, B)`. -/
theorem doubleCoverClass_pullback {A : Type} [TopologicalSpace A]
    (P : TopDoubleCover B) (f : C(A, B)) :
    doubleCoverClass (P.pullback f) =
      Mod2CapProduct.cohomologyMap (topSSetMap f) 1 (doubleCoverClass P) := by
  let sB : B → P.Total := fun b ↦ (P.proj_surjective b).choose
  have hsB : ∀ b, P.proj (sB b) = b := fun b ↦ (P.proj_surjective b).choose_spec
  let sA : A → (P.pullback f).Total := fun a ↦ ⟨(a, sB (f a)), (hsB (f a)).symm⟩
  have hsA : ∀ a, (P.pullback f).proj (sA a) = a := fun _ ↦ rfl
  rw [doubleCoverClass_eq_of_section (P.pullback f) hsA]
  change cohomologyMk (topSSet A) 1 _ = cohomologyMk (topSSet A) 1 _
  congr 1; apply Subtype.ext; funext γ
  change monodromyCochain (P.pullback f) hsA γ = monodromyCochain P hsB ((topSSetMap f).app (op ⦋1⦌) γ)
  let F := canonicalLift (P.pullback f) hsA γ
  let F' : C(stdSimplex ℝ (Fin 2), P.Total) :=
    ⟨fun t ↦ (F t).1.2, continuous_snd.comp (continuous_subtype_val.comp F.continuous)⟩
  have hF' : ∀ t, P.proj (F' t) = (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) ((topSSetMap f).app (op ⦋1⦌) γ) t := fun t ↦ by
    change P.proj (F t).1.2 = f ((TopCat.of A).toSSetObjEquiv (op ⦋1⦌) γ t)
    rw [← (F t).2]; exact congrArg f (canonicalLift_proj (P.pullback f) hsA γ t)
  rw [monodromyCochain_eval_of_lift (P.pullback f) hsA γ F (canonicalLift_proj (P.pullback f) hsA γ),
    monodromyCochain_eval_of_lift P hsB _ F' hF']
  have hsign : ∀ p : (P.pullback f).Total, sheetSign (P.pullback f) sA p = sheetSign P sB p.1.2 := fun p ↦ by
    unfold sheetSign
    have hiff : p = sA ((P.pullback f).proj p) ↔ p.1.2 = sB (P.proj p.1.2) := by
      change p = sA p.1.1 ↔ p.1.2 = sB (P.proj p.1.2)
      exact ⟨fun h ↦ by simpa [sA, ← p.2] using congrArg (fun r : (P.pullback f).Total ↦ r.1.2) h,
        fun h ↦ Subtype.ext (Prod.ext rfl (by simpa [sA, ← p.2] using h))⟩
    by_cases hp : p = sA ((P.pullback f).proj p)
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (mt hiff.mpr hp)]
  rw [hsign, hsign]; rfl

/-- Isomorphic topological 2-sheeted covers have the same classifying class in `H¹(B; 𝔽₂)`. -/
theorem doubleCoverClass_eq_of_iso {P₁ P₂ : TopDoubleCover B} (e : TopDoubleCoverIso P₁ P₂) :
    doubleCoverClass P₁ = doubleCoverClass P₂ := by
  let s₁ : B → P₁.Total := fun b ↦ (P₁.proj_surjective b).choose
  have hs₁ : ∀ b, P₁.proj (s₁ b) = b := fun b ↦ (P₁.proj_surjective b).choose_spec
  let s₂ : B → P₂.Total := fun b ↦ e.toHomeomorph (s₁ b)
  have hs₂ : ∀ b, P₂.proj (s₂ b) = b := fun b ↦ (e.proj_comp _).trans (hs₁ b)
  rw [doubleCoverClass_eq_of_section P₁ hs₁, doubleCoverClass_eq_of_section P₂ hs₂]
  congr 1; apply Subtype.ext; funext γ
  change monodromyCochain P₁ hs₁ γ = monodromyCochain P₂ hs₂ γ
  let F₁ := canonicalLift P₁ hs₁ γ
  let F₂ : C(stdSimplex ℝ (Fin 2), P₂.Total) := ⟨e.toHomeomorph ∘ F₁, e.toHomeomorph.continuous.comp F₁.continuous⟩
  rw [monodromyCochain_eval_of_lift P₁ hs₁ γ F₁ (canonicalLift_proj P₁ hs₁ γ),
    monodromyCochain_eval_of_lift P₂ hs₂ γ F₂ (fun t ↦ (e.proj_comp _).trans (canonicalLift_proj P₁ hs₁ γ t))]
  have hsign : ∀ p : P₁.Total, sheetSign P₁ s₁ p = sheetSign P₂ s₂ (e.toHomeomorph p) := fun p ↦ by
    unfold sheetSign
    have hiff : p = s₁ (P₁.proj p) ↔ e.toHomeomorph p = s₂ (P₂.proj (e.toHomeomorph p)) := by
      rw [e.proj_comp]; exact e.toHomeomorph.injective.eq_iff.symm
    by_cases hp : p = s₁ (P₁.proj p)
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (mt hiff.mpr hp)]
  rw [hsign, hsign]; rfl

/-- Any 2-sheeted covering space admitting a continuous global section has `doubleCoverClass P = 0`. -/
theorem doubleCoverClass_eq_zero_of_section (P : TopDoubleCover B)
    (σ : C(B, P.Total)) (hσ : ∀ b, P.proj (σ b) = b) :
    doubleCoverClass P = 0 := by
  rw [doubleCoverClass_eq_of_section P hσ]
  have h0 : monodromyCochain P hσ = 0 := funext fun γ ↦ by
    let F : C(stdSimplex ℝ (Fin 2), P.Total) := σ.comp ((TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ)
    rw [monodromyCochain_eval_of_lift P hσ γ F (fun t ↦ hσ _)]
    change sheetSign P σ (σ _) + sheetSign P σ (σ _) = 0
    rw [sheetSign_section P hσ, sheetSign_section P hσ, add_zero]
  have hsub : (⟨monodromyCochain P hσ, monodromyCochain_mem_cocycles P hσ⟩ : cocycles (topSSet B) 1) = 0 :=
    Subtype.ext h0
  rw [hsub, map_zero]

/-- Explicit evaluation of `doubleCoverClass P` on a closed singular 1-simplex `γ` (a 1-cycle):
returns `0` if a continuous lift closes up and `1` if it swaps sheets. -/
theorem doubleCoverClass_eval_loop (P : TopDoubleCover B)
    (γ : (topSSet B).obj (op ⦋1⦌))
    (hclosed : (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ (stdSimplex.vertex 1) =
      (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ (stdSimplex.vertex 0))
    (hcyc : simplexChain (topSSet B) γ ∈ cycles (topSSet B) 1)
    (F : C(stdSimplex ℝ (Fin 2), P.Total))
    (hF : ∀ t, P.proj (F t) = (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) γ t) :
    homologyKronecker (topSSet B) 1 (doubleCoverClass P)
        (homologyMk (topSSet B) 1 ⟨simplexChain (topSSet B) γ, hcyc⟩) =
      open Classical in if F (stdSimplex.vertex 1) = F (stdSimplex.vertex 0) then 0 else 1 := by
  let s : B → P.Total := fun b ↦ (P.proj_surjective b).choose
  have hs : ∀ b, P.proj (s b) = b := fun b ↦ (P.proj_surjective b).choose_spec
  change kronecker (topSSet B) 1 (monodromyCochain P hs) (simplexChain (topSSet B) γ) = _
  rw [kronecker_simplexChain, monodromyCochain_eval_of_lift P hs γ F hF]
  rcases P.fiber_two (F (stdSimplex.vertex 0)) (F (stdSimplex.vertex 1)) (by rw [hF, hF, hclosed]) with h | h
  · rw [h, if_pos rfl, zmod2_add_self]
  · rw [h, if_neg (P.deck_ne _), sheetSign_deck P hs]
    have hz : ∀ a : ZMod 2, a + (a + 1) = 1 := by decide
    exact hz _

end MonodromyClass

/-! ### 4. Concrete Evaluation on `S¹`: `lieSpinCircle` vs. Connected Covers -/

/-- Standard closed singular 1-simplex wrapping once counterclockwise around `SmoothSphere 1`. -/
def circleLoopSimplex : (topSSet (SmoothSphere 1)).obj (op ⦋1⦌) :=
  ((TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun t ↦ spinCircleParam (2 * Real.pi * t.1 1),
      continuous_spinCircleParam.comp (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

lemma circleLoopSimplex_closed :
    (TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋1⦌) circleLoopSimplex (stdSimplex.vertex 1) =
      (TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋1⦌) circleLoopSimplex (stdSimplex.vertex 0) := by
  have h1 : (stdSimplex.vertex (1 : Fin 2) : stdSimplex ℝ (Fin 2)).1 1 = 1 := by simp
  have h0 : (stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ (Fin 2)).1 1 = 0 := by simp
  change spinCircleParam (2 * Real.pi * (stdSimplex.vertex (1 : Fin 2)).1 1) =
    spinCircleParam (2 * Real.pi * (stdSimplex.vertex (0 : Fin 2)).1 1)
  rw [h1, h0, mul_one, mul_zero]; simpa using spinCircleParam_add_two_pi 0

lemma circleLoopSimplex_mem_cycles :
    simplexChain (topSSet (SmoothSphere 1)) circleLoopSimplex ∈ cycles (topSSet (SmoothSphere 1)) 1 := by
  change boundary (topSSet (SmoothSphere 1)) 0 (simplexChain (topSSet (SmoothSphere 1)) circleLoopSimplex) = 0
  have hface : (topSSet (SmoothSphere 1)).δ 0 circleLoopSimplex = (topSSet (SmoothSphere 1)).δ 1 circleLoopSimplex := by
    apply ((TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋0⦌)).injective; apply ContinuousMap.ext; intro t
    have ht : t = stdSimplex.vertex 0 := Subtype.ext <| funext fun i ↦ by
      rw [Fin.eq_zero i]; simpa [stdSimplex.vertex] using t.2.2
    rw [ht]; exact (by simp only [stdSimplex.map_vertex]; exact circleLoopSimplex_closed :
      (TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋1⦌) circleLoopSimplex
        (stdSimplex.map (SimplexCategory.δ 0) (stdSimplex.vertex 0)) =
      (TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋1⦌) circleLoopSimplex
        (stdSimplex.map (SimplexCategory.δ 1) (stdSimplex.vertex 0)))
  change (Finsupp.single circleLoopSimplex (1 : ZMod 2)).sum (fun σ c ↦ ∑ i : Fin 2,
    Finsupp.single ((topSSet (SmoothSphere 1)).δ i σ) c) = 0
  rw [Finsupp.sum_single_index (by simp), Fin.sum_univ_two, hface]; ext σ; simp [zmod2_add_self]

/-- Explicit 1-cycle `[S¹] ∈ topHomology (SmoothSphere 1) 1` given by `circleLoopSimplex`. -/
def circleFundCycle : topHomology (SmoothSphere 1) 1 :=
  homologyMk (topSSet (SmoothSphere 1)) 1 ⟨simplexChain (topSSet (SmoothSphere 1)) circleLoopSimplex, circleLoopSimplex_mem_cycles⟩

/-- The Lie-framed spin circle has trivial classifying class: `doubleCoverClass lieSpinCircle = 0`. -/
theorem doubleCoverClass_lieSpinCircle :
    doubleCoverClass lieSpinCircle.toTopDoubleCover = 0 :=
  doubleCoverClass_eq_zero_of_section lieSpinCircle.toTopDoubleCover ⟨Sum.inl, continuous_inl⟩ (fun _ ↦ rfl)

/-- Every connected topological 2-sheeted cover of `S¹` evaluates to `1` on `circleFundCycle`. -/
theorem doubleCoverClass_connected_sphere1_eval (P : TopDoubleCover (SmoothSphere 1))
    [ConnectedSpace P.Total] :
    homologyKronecker (topSSet (SmoothSphere 1)) 1 (doubleCoverClass P) circleFundCycle = 1 := by
  have _ : T2Space P.Total := P.t2Space_total
  obtain ⟨p₀, hp₀⟩ := P.proj_surjective (smoothSphereBasepoint 1)
  have hp₀' : P.proj p₀ = (TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋1⦌) circleLoopSimplex (stdSimplex.vertex 0) := by
    rw [hp₀]; simp [circleLoopSimplex, spinCircleParam_zero]
  obtain ⟨F, ⟨_, hFproj⟩, _⟩ := P.existsUnique_simplex_lift _ (stdSimplex.vertex 0) p₀ hp₀'
  dsimp only [circleFundCycle]
  rw [doubleCoverClass_eval_loop P circleLoopSimplex circleLoopSimplex_closed circleLoopSimplex_mem_cycles F (congrFun hFproj)]
  suffices hne : F (stdSimplex.vertex 1) ≠ F (stdSimplex.vertex 0) by rw [if_neg hne]
  intro hclose
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let α : Icc (0 : ℝ) (2 * Real.pi) → stdSimplex ℝ (Fin 2) := fun r ↦
    ⟨fun i ↦ if i = 0 then 1 - r.1 / (2 * Real.pi) else r.1 / (2 * Real.pi),
      fun i ↦ by fin_cases i; exact sub_nonneg.mpr ((div_le_one hpi).mpr r.2.2); exact div_nonneg r.2.1 hpi.le,
      by simp [Fin.sum_univ_two]⟩
  let g : Icc (0 : ℝ) (2 * Real.pi) → P.Total := F ∘ α
  have hg_cont : Continuous g := F.continuous.comp (Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_const.sub (continuous_subtype_val.div_const _); exact continuous_subtype_val.div_const _]) _)
  have hg_proj : ∀ r : Icc (0 : ℝ) (2 * Real.pi), P.proj (g r) = spinCircleParam r.1 := fun r ↦ by
    have h1 := congrFun hFproj (α r)
    simp only [Function.comp_apply, circleLoopSimplex, Equiv.apply_symm_apply, ContinuousMap.coe_mk] at h1
    exact h1.trans (congrArg spinCircleParam (by
      change 2 * Real.pi * (if (1 : Fin 2) = 0 then 1 - r.1 / (2 * Real.pi) else r.1 / (2 * Real.pi)) = r.1
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]; field_simp [hpi.ne']))
  have hg_end : g ⟨2 * Real.pi, hpi.le, le_rfl⟩ = g ⟨0, le_rfl, hpi.le⟩ := by
    have h1 : α ⟨2 * Real.pi, hpi.le, le_rfl⟩ = stdSimplex.vertex 1 := Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [α])
    have h0 : α ⟨0, le_rfl, hpi.le⟩ = stdSimplex.vertex 0 := Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [α])
    change F (α _) = F (α _); rw [h1, h0, hclose]
  let K : Set P.Total := Set.range g
  have hdisj : Disjoint K (P.deck '' K) := by
    rw [Set.disjoint_left]; rintro _ ⟨r₁, rfl⟩ ⟨_, ⟨r₂, rfl⟩, hEq⟩
    have hgeq : g r₁ = g r₂ := by
      rcases spinCircleParam_eq_iff_Icc r₁.2 r₂.2 (by rw [← hg_proj r₁, ← hg_proj r₂, ← hEq, P.proj_deck]) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg g (Subtype.ext h)
      · rw [show r₁ = ⟨0, le_rfl, hpi.le⟩ from Subtype.ext h1, show r₂ = ⟨2 * Real.pi, hpi.le, le_rfl⟩ from Subtype.ext h2, hg_end]
      · rw [show r₁ = ⟨2 * Real.pi, hpi.le, le_rfl⟩ from Subtype.ext h1, show r₂ = ⟨0, le_rfl, hpi.le⟩ from Subtype.ext h2, hg_end]
    exact P.deck_ne (g r₂) (hEq.trans hgeq)
  have hcov : K ∪ P.deck '' K = Set.univ := by
    ext q; simp only [mem_union, mem_univ, iff_true]
    obtain ⟨θ, hθ, hθeq⟩ := spinCircleParam_surj_Icc (P.proj q)
    rcases P.fiber_two (g ⟨θ, hθ⟩) q ((hg_proj ⟨θ, hθ⟩).trans hθeq) with rfl | rfl
    · exact Or.inl ⟨⟨θ, hθ⟩, rfl⟩
    · exact Or.inr ⟨g ⟨θ, hθ⟩, ⟨⟨θ, hθ⟩, rfl⟩, rfl⟩
  have hclopen : IsClopen K := ⟨(isCompact_range hg_cont).isClosed, by
    rw [← isClosed_compl_iff, show Kᶜ = P.deck '' K from Set.ext fun q ↦
      ⟨fun hq ↦ ((Set.ext_iff.mp hcov q).mpr (mem_univ q)).resolve_left hq, fun hq hK ↦ Set.disjoint_left.mp hdisj hK hq⟩]
    exact ((isCompact_range hg_cont).image P.continuous_deck).isClosed⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hmem : g ⟨0, le_rfl, hpi.le⟩ ∈ K := ⟨⟨0, le_rfl, hpi.le⟩, rfl⟩; rwa [hemp] at hmem
  · exact Set.disjoint_left.mp hdisj (huniv.symm ▸ mem_univ (P.deck (g ⟨0, le_rfl, hpi.le⟩)))
      ⟨g ⟨0, le_rfl, hpi.le⟩, ⟨⟨0, le_rfl, hpi.le⟩, rfl⟩, rfl⟩

/-- The bounding spin circle has `⟨doubleCoverClass boundingSpinCircle, circleFundCycle⟩ = 1`. -/
theorem doubleCoverClass_boundingSpinCircle_eval :
    homologyKronecker (topSSet (SmoothSphere 1)) 1
      (doubleCoverClass boundingSpinCircle.toTopDoubleCover) circleFundCycle = 1 :=
  letI : ConnectedSpace boundingSpinCircle.toTopDoubleCover.Total := connectedSpace_smoothSphere_one
  doubleCoverClass_connected_sphere1_eval boundingSpinCircle.toTopDoubleCover

/-- Concrete non-vacuity check: `doubleCoverClass` distinguishes `lieSpinCircle` from `boundingSpinCircle`. -/
theorem doubleCoverClass_lie_ne_bounding :
    doubleCoverClass lieSpinCircle.toTopDoubleCover = 0 ∧
    doubleCoverClass boundingSpinCircle.toTopDoubleCover ≠ 0 :=
  ⟨doubleCoverClass_lieSpinCircle, fun h0 ↦
    zero_ne_one (α := ZMod 2) (by simpa [h0] using doubleCoverClass_boundingSpinCircle_eval)⟩

end SymmetryPhysics.Topology.GeometricBordism
