/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismTJunction

/-!
# Star Open-Gluing and `CutCore` Manifold Infrastructure

1. `StarGluingData`: glues three smooth manifolds with boundary `A 0, A 1, A 2` onto a central
   manifold with boundary `Core` along pairwise-disjoint open subsets via `C^∞` diffeomorphisms
   with closed graphs, producing a Hausdorff smooth manifold with boundary `D.Space` together with
   open diffeomorphic embeddings, boundary decomposition, compactness criterion, and continuous
   map lifting.
2. `contMDiff_icc_val` / `contMDiffAt_to_icc`: `C^∞` coordinate characterization for `Icc (0 : ℝ) 1`.
3. `CutCore d N`: `N × TJunction2D` repacked onto the model `(𝓡 (d + 1)).prod (𝓡∂ 1)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Generic `Fin 3` Star Open-Gluing of Manifolds with Boundary -/

section StarGluing

/-- Data for gluing three smooth manifolds with boundary `A : Fin 3 → Type` onto a central
manifold `Core` along pairwise-disjoint open subsets `V i ⊆ Core` via diffeomorphisms `φ i`. -/
structure StarGluingData {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (Core : Type) [TopologicalSpace Core] [T2Space Core] [ChartedSpace H Core] [IsManifold I ∞ Core]
    (A : Fin 3 → Type) [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, ChartedSpace H (A i)] [∀ i, IsManifold I ∞ (A i)] where
  O : ∀ i, Opens (A i)
  V : Fin 3 → Opens Core
  φ : ∀ i, Diffeomorph I I (O i) (V i) ∞
  hdisj : Pairwise fun i j ↦ Disjoint (V i : Set Core) (V j : Set Core)
  hclosed : ∀ i, IsClosed {p : A i × Core | ∃ ha : p.1 ∈ O i, (φ i ⟨p.1, ha⟩).1 = p.2}

namespace StarGluingData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {Core : Type} [TopologicalSpace Core] [T2Space Core] [ChartedSpace H Core] [IsManifold I ∞ Core]
  {A : Fin 3 → Type} [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
  [∀ i, ChartedSpace H (A i)] [∀ i, IsManifold I ∞ (A i)]
  (D : StarGluingData I Core A)

abbrev Raw (Core : Type) (A : Fin 3 → Type) := (Σ i : Fin 3, A i) ⊕ Core

def rel : Raw Core A → Raw Core A → Prop
  | .inl p, .inl q => p = q
  | .inr c₁, .inr c₂ => c₁ = c₂
  | .inl ⟨i, a⟩, .inr c => ∃ ha : a ∈ D.O i, (D.φ i ⟨a, ha⟩).1 = c
  | .inr c, .inl ⟨i, a⟩ => ∃ ha : a ∈ D.O i, (D.φ i ⟨a, ha⟩).1 = c

def setoid : Setoid (Raw Core A) where
  r := D.rel
  iseqv :=
    ⟨fun | .inl _ => rfl | .inr _ => rfl,
     fun {x y} h ↦ by cases x <;> cases y <;> simp_all [rel],
     fun {x y z} h₁ h₂ ↦ by
       cases x with
       | inl p => cases y with
         | inl q => cases z with
           | inl r => exact h₁.trans h₂
           | inr c => subst h₁; exact h₂
         | inr c => cases z with
           | inl r =>
             rcases p with ⟨i, a⟩; rcases r with ⟨j, b⟩; rcases h₁ with ⟨ha, rfl⟩; rcases h₂ with ⟨hb, hcb⟩
             have hij : i = j := by by_contra hne; exact Set.disjoint_left.mp (D.hdisj hne) (D.φ i ⟨a, ha⟩).2 (hcb ▸ (D.φ j ⟨b, hb⟩).2)
             subst hij; have heq : (⟨a, ha⟩ : D.O i) = ⟨b, hb⟩ := (D.φ i).injective (Subtype.ext hcb.symm)
             cases congrArg Subtype.val heq; rfl
           | inr c' => subst h₂; exact h₁
       | inr c => cases y with
         | inl q => cases z with
           | inl r => subst h₂; exact h₁
           | inr c' => rcases q with ⟨i, a⟩; rcases h₁ with ⟨ha, rfl⟩; rcases h₂ with ⟨_, h2⟩; exact h2
         | inr c' => subst h₁; exact h₂⟩

def Space : Type := Quotient D.setoid
instance : TopologicalSpace D.Space := instTopologicalSpaceQuotient
def quotMk : Raw Core A → D.Space := Quotient.mk D.setoid
def ιCore (c : Core) : D.Space := D.quotMk (.inr c)
def ιArm (i : Fin 3) (a : A i) : D.Space := D.quotMk (.inl ⟨i, a⟩)

lemma ιArm_eq_ιCore (i : Fin 3) (a : D.O i) : D.ιArm i a.1 = D.ιCore (D.φ i a).1 := Quotient.sound ⟨a.2, rfl⟩
lemma ιCore_injective : Injective D.ιCore := fun _ _ h ↦ Quotient.exact h
lemma ιArm_injective (i : Fin 3) : Injective (D.ιArm i) := fun _ _ h ↦ by
  have h' : (⟨i, _⟩ : Σ j, A j) = ⟨i, _⟩ := Quotient.exact h; exact eq_of_heq (Sigma.mk.inj h').2
lemma ιArm_ne_ιArm {i j : Fin 3} (hij : i ≠ j) (a : A i) (b : A j) : D.ιArm i a ≠ D.ιArm j b := fun h ↦
  hij (congrArg Sigma.fst (Quotient.exact h))
lemma ιArm_eq_ιCore_iff (i : Fin 3) (a : A i) (c : Core) :
    D.ιArm i a = D.ιCore c ↔ ∃ ha : a ∈ D.O i, (D.φ i ⟨a, ha⟩).1 = c := ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
lemma isOpenQuotientMap_quotMk : IsOpenQuotientMap D.quotMk := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU ↦ ?_⟩
  change IsOpen (D.quotMk ⁻¹' (D.quotMk '' U))
  rw [isOpen_sum_iff, isOpen_sigma_iff]
  have hU_arm : ∀ i, IsOpen {a : A i | Sum.inl ⟨i, a⟩ ∈ U} := fun i ↦ (isOpen_sigma_iff.mp (isOpen_sum_iff.mp hU).1) i
  have hU_core : IsOpen {c : Core | Sum.inr c ∈ U} := (isOpen_sum_iff.mp hU).2
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hEq : (fun a : A i ↦ D.quotMk (.inl ⟨i, a⟩)) ⁻¹' (D.quotMk '' U) =
        {a : A i | Sum.inl ⟨i, a⟩ ∈ U} ∪ Subtype.val '' ((D.φ i) ⁻¹' (Subtype.val ⁻¹' {c : Core | Sum.inr c ∈ U})) := by
      ext a; constructor
      · rintro ⟨x, hxU, hx⟩; cases x with
        | inl p => have hp : p = ⟨i, a⟩ := Quotient.exact hx; exact Or.inl (by change Sum.inl ⟨i, a⟩ ∈ U; rwa [← hp])
        | inr c => obtain ⟨ha, hca⟩ := (D.ιArm_eq_ιCore_iff i a c).mp hx.symm; exact Or.inr ⟨⟨a, ha⟩, by change Sum.inr (D.φ i ⟨a, ha⟩).1 ∈ U; rwa [hca], rfl⟩
      · rintro (ha | ⟨⟨a, ha⟩, hc, rfl⟩)
        · exact ⟨.inl ⟨i, a⟩, ha, rfl⟩
        · exact ⟨.inr (D.φ i ⟨a, ha⟩).1, hc, (D.ιArm_eq_ιCore i ⟨a, ha⟩).symm⟩
    rw [show Sigma.mk i ⁻¹' (Sum.inl ⁻¹' (D.quotMk ⁻¹' (D.quotMk '' U))) = (fun a : A i ↦ D.quotMk (.inl ⟨i, a⟩)) ⁻¹' (D.quotMk '' U) from rfl, hEq]
    exact (hU_arm i).union ((D.O i).isOpen.isOpenMap_subtype_val _ ((hU_core.preimage continuous_subtype_val).preimage (D.φ i).continuous))
  · have hEq : (Sum.inr ⁻¹' (D.quotMk ⁻¹' (D.quotMk '' U))) =
        {c : Core | Sum.inr c ∈ U} ∪ ⋃ i : Fin 3, Subtype.val '' ((D.φ i).symm ⁻¹' (Subtype.val ⁻¹' {a : A i | Sum.inl ⟨i, a⟩ ∈ U})) := by
      ext c; constructor
      · rintro ⟨x, hxU, hx⟩; cases x with
        | inr c' => have hc : c' = c := Quotient.exact hx; exact Or.inl (hc ▸ hxU)
        | inl p =>
          rcases p with ⟨i, a⟩; obtain ⟨ha, hca⟩ := (D.ιArm_eq_ιCore_iff i a c).mp hx
          refine Or.inr (mem_iUnion.mpr ⟨i, ⟨c, hca ▸ (D.φ i ⟨a, ha⟩).2⟩, ?_, rfl⟩)
          have hs : (D.φ i).symm ⟨c, hca ▸ (D.φ i ⟨a, ha⟩).2⟩ = ⟨a, ha⟩ := by
            have : (⟨c, hca ▸ (D.φ i ⟨a, ha⟩).2⟩ : D.V i) = D.φ i ⟨a, ha⟩ := Subtype.ext hca.symm
            rw [this, (D.φ i).symm_apply_apply]
          change Sum.inl ⟨i, ((D.φ i).symm ⟨c, hca ▸ (D.φ i ⟨a, ha⟩).2⟩).1⟩ ∈ U; rw [hs]; exact hxU
      · rintro (hc | hU')
        · exact ⟨.inr c, hc, rfl⟩
        · rcases mem_iUnion.mp hU' with ⟨i, ⟨c, hcV⟩, ha, rfl⟩
          exact ⟨.inl ⟨i, ((D.φ i).symm ⟨c, hcV⟩).1⟩, ha, by change D.ιArm i ((D.φ i).symm ⟨c, hcV⟩).1 = D.ιCore c; rw [D.ιArm_eq_ιCore, (D.φ i).apply_symm_apply]⟩
    rw [hEq]
    exact hU_core.union (isOpen_iUnion fun i ↦ (D.V i).isOpen.isOpenMap_subtype_val _
      (((hU_arm i).preimage continuous_subtype_val).preimage (D.φ i).symm.continuous))

lemma isOpenEmbedding_ιCore : Topology.IsOpenEmbedding D.ιCore :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inr) D.ιCore_injective
    (D.isOpenQuotientMap_quotMk.isOpenMap.comp isOpenMap_inr)

lemma isOpenEmbedding_ιArm (i : Fin 3) : Topology.IsOpenEmbedding (D.ιArm i) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk))
    (D.ιArm_injective i) (D.isOpenQuotientMap_quotMk.isOpenMap.comp (isOpenMap_inl.comp isOpenMap_sigmaMk))

instance instT2Space : T2Space D.Space where
  t2 := fun x y hxy ↦ Quotient.inductionOn₂' x y (fun p q hne ↦ by
    cases p with
    | inr c₁ => cases q with
      | inr c₂ =>
        obtain ⟨U, V, hU, hV, hc₁, hc₂, hdisj⟩ := t2_separation fun h ↦ hne (congrArg D.ιCore h)
        exact ⟨D.ιCore '' U, D.ιCore '' V, D.isOpenEmbedding_ιCore.isOpenMap U hU, D.isOpenEmbedding_ιCore.isOpenMap V hV,
          ⟨c₁, hc₁, rfl⟩, ⟨c₂, hc₂, rfl⟩, Set.disjoint_image_of_injective D.ιCore_injective hdisj⟩
      | inl s =>
        rcases s with ⟨i, a⟩
        have hnot : (a, c₁) ∉ {p : A i × Core | ∃ ha : p.1 ∈ D.O i, (D.φ i ⟨p.1, ha⟩).1 = p.2} :=
          fun h ↦ hne ((D.ιArm_eq_ιCore_iff i a c₁).mpr h).symm
        obtain ⟨U, V, hU, hV, haU, hcV, hsub⟩ := isOpen_prod_iff.mp (D.hclosed i).isOpen_compl a c₁ hnot
        refine ⟨D.ιCore '' V, D.ιArm i '' U, D.isOpenEmbedding_ιCore.isOpenMap V hV, (D.isOpenEmbedding_ιArm i).isOpenMap U hU,
          ⟨c₁, hcV, rfl⟩, ⟨a, haU, rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro _ ⟨c', hc', rfl⟩ ⟨a', ha', hEq⟩; exact hsub (Set.mk_mem_prod ha' hc') ((D.ιArm_eq_ιCore_iff i a' c').mp hEq)
    | inl s => cases q with
      | inr c₂ =>
        rcases s with ⟨i, a⟩
        have hnot : (a, c₂) ∉ {p : A i × Core | ∃ ha : p.1 ∈ D.O i, (D.φ i ⟨p.1, ha⟩).1 = p.2} :=
          fun h ↦ hne ((D.ιArm_eq_ιCore_iff i a c₂).mpr h)
        obtain ⟨U, V, hU, hV, haU, hcV, hsub⟩ := isOpen_prod_iff.mp (D.hclosed i).isOpen_compl a c₂ hnot
        refine ⟨D.ιArm i '' U, D.ιCore '' V, (D.isOpenEmbedding_ιArm i).isOpenMap U hU, D.isOpenEmbedding_ιCore.isOpenMap V hV,
          ⟨a, haU, rfl⟩, ⟨c₂, hcV, rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro _ ⟨a', ha', rfl⟩ ⟨c', hc', hEq⟩; exact hsub (Set.mk_mem_prod ha' hc') ((D.ιArm_eq_ιCore_iff i a' c').mp hEq.symm)
      | inl t =>
        rcases s with ⟨i, a⟩; rcases t with ⟨j, b⟩
        by_cases hij : i = j
        · subst hij
          obtain ⟨U, V, hU, hV, haU, hbV, hdisj⟩ := t2_separation fun h ↦ hne (congrArg (D.ιArm i) h)
          exact ⟨D.ιArm i '' U, D.ιArm i '' V, (D.isOpenEmbedding_ιArm i).isOpenMap U hU, (D.isOpenEmbedding_ιArm i).isOpenMap V hV,
            ⟨a, haU, rfl⟩, ⟨b, hbV, rfl⟩, Set.disjoint_image_of_injective (D.ιArm_injective i) hdisj⟩
        · exact ⟨Set.range (D.ιArm i), Set.range (D.ιArm j), (D.isOpenEmbedding_ιArm i).isOpen_range, (D.isOpenEmbedding_ιArm j).isOpen_range,
            ⟨a, rfl⟩, ⟨b, rfl⟩, Set.disjoint_left.mpr fun _ ⟨a', ha'⟩ ⟨b', hb'⟩ ↦ D.ιArm_ne_ιArm hij a' b' (ha'.trans hb'.symm)⟩) hxy

def coreOpen : Opens D.Space := ⟨Set.range D.ιCore, D.isOpenEmbedding_ιCore.isOpen_range⟩
def armOpen (i : Fin 3) : Opens D.Space := ⟨Set.range (D.ιArm i), (D.isOpenEmbedding_ιArm i).isOpen_range⟩

private lemma exists_preimage (x : D.Space) : (∃ c : Core, D.ιCore c = x) ∨ ∃ (i : Fin 3) (a : A i), D.ιArm i a = x :=
  Quotient.inductionOn' x fun | .inr c => Or.inl ⟨c, rfl⟩ | .inl ⟨i, a⟩ => Or.inr ⟨i, a, rfl⟩

private lemma nonempty_H_of_space (x : D.Space) : Nonempty H :=
  (D.exists_preimage x).elim (fun ⟨c, _⟩ ↦ ⟨chartAt H c c⟩) (fun ⟨_, a, _⟩ ↦ ⟨chartAt H a a⟩)

private noncomputable def pushChart {X : Type*} [TopologicalSpace X] (ι : X → D.Space)
    (hι : Topology.IsOpenEmbedding ι) (e : OpenPartialHomeomorph X H) : OpenPartialHomeomorph D.Space H where
  toFun z := if h : ∃ x, ι x = z then e h.choose else (D.nonempty_H_of_space z).some
  invFun v := ι (e.symm v)
  source := ι '' e.source
  target := e.target
  map_source' := by rintro _ ⟨x, hx, rfl⟩; rw [dif_pos ⟨x, rfl⟩, hι.injective (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, ι y = ι x))]; exact e.map_source hx
  map_target' v hv := ⟨e.symm v, e.map_target hv, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩; rw [dif_pos ⟨x, rfl⟩, hι.injective (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, ι y = ι x)), e.left_inv hx]
  right_inv' v hv := by
    rw [dif_pos ⟨e.symm v, rfl⟩, hι.injective (Exists.choose_spec (⟨e.symm v, rfl⟩ : ∃ y, ι y = ι (e.symm v))), e.right_inv hv]
  open_source := hι.isOpenMap _ e.open_source
  open_target := e.open_target
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : (ι '' e.source) → e.source := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
    have hf : Continuous f :=
      continuous_induced_rng.mpr (hι.isInducing.continuous_iff.mpr (continuous_subtype_val.congr fun z ↦ z.2.choose_spec.2.symm))
    exact (e.continuousOn_toFun.comp_continuous (continuous_subtype_val.comp hf) fun z ↦ z.2.choose_spec.1).congr fun z ↦ by
      rcases z with ⟨_, x, hx, rfl⟩
      change e (Exists.choose (⟨x, hx, rfl⟩ : ∃ a ∈ e.source, ι a = ι x)) =
        if h : ∃ y, ι y = ι x then e h.choose else (D.nonempty_H_of_space (ι x)).some
      rw [dif_pos ⟨x, rfl⟩, hι.injective (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, ι y = ι x)),
        hι.injective (Exists.choose_spec (⟨x, hx, rfl⟩ : ∃ a ∈ e.source, ι a = ι x)).2]
  continuousOn_invFun := hι.continuous.comp_continuousOn e.continuousOn_invFun

private lemma pushChart_apply {X : Type*} [TopologicalSpace X] {ι : X → D.Space}
    (hι : Topology.IsOpenEmbedding ι) (e : OpenPartialHomeomorph X H) (x : X) :
    D.pushChart ι hι e (ι x) = e x := by
  change (if h : ∃ y, ι y = ι x then e h.choose else (D.nonempty_H_of_space (ι x)).some) = e x
  rw [dif_pos ⟨x, rfl⟩, hι.injective (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, ι y = ι x))]
private noncomputable def coreChart (e : OpenPartialHomeomorph Core H) : OpenPartialHomeomorph D.Space H :=
  D.pushChart D.ιCore D.isOpenEmbedding_ιCore e
private noncomputable def armChart (i : Fin 3) (e : OpenPartialHomeomorph (A i) H) : OpenPartialHomeomorph D.Space H :=
  D.pushChart (D.ιArm i) (D.isOpenEmbedding_ιArm i) e
instance instChartedSpace : ChartedSpace H D.Space where
  atlas := {f | (∃ e ∈ atlas H Core, f = D.coreChart e) ∨ ∃ (i : Fin 3) (e : OpenPartialHomeomorph (A i) H), e ∈ atlas H (A i) ∧ f = D.armChart i e}
  chartAt x :=
    if h : ∃ c : Core, D.ιCore c = x then D.coreChart (chartAt H h.choose)
    else have hA := (D.exists_preimage x).resolve_left h; D.armChart hA.choose (chartAt H hA.choose_spec.choose)
  mem_chart_source x := by
    dsimp only; split_ifs with h
    · exact ⟨h.choose, mem_chart_source H h.choose, h.choose_spec⟩
    · set hA := (D.exists_preimage x).resolve_left h; exact ⟨hA.choose_spec.choose, mem_chart_source H hA.choose_spec.choose, hA.choose_spec.choose_spec⟩
  chart_mem_atlas x := by
    dsimp only; split_ifs with h
    · exact Or.inl ⟨chartAt H h.choose, chart_mem_atlas H _, rfl⟩
    · set hA := (D.exists_preimage x).resolve_left h; exact Or.inr ⟨hA.choose, chartAt H hA.choose_spec.choose, chart_mem_atlas H _, rfl⟩

instance instIsManifold : IsManifold I ∞ D.Space := by
  refine isManifold_of_contDiffOn I ∞ D.Space ?_
  rintro _ _ (⟨e₁, he₁, rfl⟩ | ⟨i, e₁, he₁, rfl⟩) (⟨e₂, he₂, rfl⟩ | ⟨j, e₂, he₂, rfl⟩)
  · refine ((I.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (n := ∞) he₁)
      (IsManifold.subset_maximalAtlas (n := ∞) he₂)).mono ?_).congr ?_
    · rintro _ ⟨hq, m, rfl⟩; rw [mem_preimage, I.left_inv] at hq
      exact ⟨⟨I.target_eq.symm ▸ mem_range_self m, by change I.symm (I m) ∈ e₁.target; rw [I.left_inv]; exact hq.1⟩,
        by rw [e₂.extend_source]; change e₁.symm (I.symm (I m)) ∈ e₂.source; rw [I.left_inv]; exact D.ιCore_injective.mem_set_image.mp hq.2⟩
    · rintro _ ⟨_, m, rfl⟩
      change I (D.pushChart D.ιCore D.isOpenEmbedding_ιCore e₂ (D.ιCore (e₁.symm (I.symm (I m))))) = I (e₂ (e₁.symm (I.symm (I m))))
      rw [D.pushChart_apply]
  · intro x hx; rcases hx with ⟨hxS, m, rfl⟩; rw [mem_preimage, I.left_inv] at hxS
    have hm1 : m ∈ e₁.target := hxS.1
    obtain ⟨a, hae₂, ha_eq⟩ := hxS.2
    obtain ⟨haO, haφ⟩ := (D.ιArm_eq_ιCore_iff j a (e₁.symm m)).mp ha_eq
    have hcV : e₁.symm m ∈ D.V j := haφ ▸ (D.φ j ⟨a, haO⟩).2
    have hcd : ContMDiffAt I I ∞ (fun c : D.V j ↦ ((D.φ j).symm c).1) ⟨e₁.symm m, hcV⟩ :=
      (contMDiff_subtype_val.comp (D.φ j).symm.contMDiff).contMDiffAt
    have hφ_cd : ContMDiffAt I I ∞ (fun c : Core ↦ if h : c ∈ D.V j then ((D.φ j).symm ⟨c, h⟩).1 else a) (e₁.symm m) :=
      (contMDiffAt_subtype_iff (U := D.V j) (x := ⟨e₁.symm m, hcV⟩)).mp
        (hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ dif_pos c.2))
    have hloc := contMDiffAt_iff_of_mem_maximalAtlas (I := I) (I' := I)
      (f := fun c : Core ↦ if h : c ∈ D.V j then ((D.φ j).symm ⟨c, h⟩).1 else a)
      (IsManifold.subset_maximalAtlas (n := ∞) he₁) (IsManifold.subset_maximalAtlas (n := ∞) he₂) (e₁.map_target hm1)
      (by rwa [dif_pos hcV, show ((D.φ j).symm ⟨e₁.symm m, hcV⟩).1 = a by
        have : (⟨e₁.symm m, hcV⟩ : D.V j) = D.φ j ⟨a, haO⟩ := Subtype.ext haφ.symm; rw [this, (D.φ j).symm_apply_apply]])
    have hcw := (hloc.mp hφ_cd).2; rw [show (e₁.extend I) (e₁.symm m) = I m by change I (e₁ (e₁.symm m)) = I m; rw [e₁.right_inv hm1]] at hcw
    refine (hcw.mono inter_subset_right).congr_of_eventuallyEq (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds
      (((D.coreChart e₁).symm.trans (D.armChart j e₂)).open_source.preimage I.continuous_symm |>.mem_nhds
        (by rw [mem_preimage, I.left_inv]; exact hxS))) self_mem_nhdsWithin) ?_) ?_
    · rintro y ⟨hy, _, w, rfl⟩; rw [mem_preimage, I.left_inv] at hy
      obtain ⟨a', _, ha'_eq⟩ := hy.2; obtain ⟨ha'O, ha'φ⟩ := (D.ιArm_eq_ιCore_iff j a' (e₁.symm w)).mp ha'_eq
      have hc'V : e₁.symm w ∈ D.V j := ha'φ ▸ (D.φ j ⟨a', ha'O⟩).2
      have ha'_eq' : D.ιArm j a' = D.ιCore (e₁.symm w) := ha'_eq
      change I (D.pushChart (D.ιArm j) (D.isOpenEmbedding_ιArm j) e₂ (D.ιCore (e₁.symm (I.symm (I w))))) = I (e₂ (if h : e₁.symm (I.symm (I w)) ∈ D.V j then ((D.φ j).symm ⟨_, h⟩).1 else a))
      rw [I.left_inv w, dif_pos hc'V, ← ha'_eq', D.pushChart_apply]
      have : (⟨e₁.symm w, hc'V⟩ : D.V j) = D.φ j ⟨a', ha'O⟩ := Subtype.ext ha'φ.symm; rw [this, (D.φ j).symm_apply_apply]
    · have ha_eq' : D.ιArm j a = D.ιCore (e₁.symm m) := ha_eq
      change I (D.pushChart (D.ιArm j) (D.isOpenEmbedding_ιArm j) e₂ (D.ιCore (e₁.symm (I.symm (I m))))) = I (e₂ (if h : e₁.symm (I.symm (I m)) ∈ D.V j then ((D.φ j).symm ⟨_, h⟩).1 else a))
      rw [I.left_inv m, dif_pos hcV, ← ha_eq', D.pushChart_apply]
      have : (⟨e₁.symm m, hcV⟩ : D.V j) = D.φ j ⟨a, haO⟩ := Subtype.ext haφ.symm; rw [this, (D.φ j).symm_apply_apply]
  · intro x hx; rcases hx with ⟨hxS, m, rfl⟩; rw [mem_preimage, I.left_inv] at hxS
    have hm1 : m ∈ e₁.target := hxS.1; obtain ⟨c, hce₂, hc_eq⟩ := hxS.2
    obtain ⟨haO, haφ⟩ := (D.ιArm_eq_ιCore_iff i (e₁.symm m) c).mp hc_eq.symm
    have hcd : ContMDiffAt I I ∞ (fun a : D.O i ↦ (D.φ i a).1) ⟨e₁.symm m, haO⟩ :=
      (contMDiff_subtype_val.comp (D.φ i).contMDiff).contMDiffAt
    have hφ_cd : ContMDiffAt I I ∞ (fun a : A i ↦ if h : a ∈ D.O i then (D.φ i ⟨a, h⟩).1 else c) (e₁.symm m) :=
      (contMDiffAt_subtype_iff (U := D.O i) (x := ⟨e₁.symm m, haO⟩)).mp
        (hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦ dif_pos a.2))
    have hloc := contMDiffAt_iff_of_mem_maximalAtlas (I := I) (I' := I)
      (f := fun a : A i ↦ if h : a ∈ D.O i then (D.φ i ⟨a, h⟩).1 else c)
      (IsManifold.subset_maximalAtlas (n := ∞) he₁) (IsManifold.subset_maximalAtlas (n := ∞) he₂) (e₁.map_target hm1) (by rwa [dif_pos haO, haφ])
    have hcw := (hloc.mp hφ_cd).2; rw [show (e₁.extend I) (e₁.symm m) = I m by change I (e₁ (e₁.symm m)) = I m; rw [e₁.right_inv hm1]] at hcw
    refine (hcw.mono inter_subset_right).congr_of_eventuallyEq (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds
      (((D.armChart i e₁).symm.trans (D.coreChart e₂)).open_source.preimage I.continuous_symm |>.mem_nhds
        (by rw [mem_preimage, I.left_inv]; exact hxS))) self_mem_nhdsWithin) ?_) ?_
    · rintro y ⟨hy, _, w, rfl⟩; rw [mem_preimage, I.left_inv] at hy
      obtain ⟨c', _, hc'_eq⟩ := hy.2; obtain ⟨ha'O, ha'φ⟩ := (D.ιArm_eq_ιCore_iff i (e₁.symm w) c').mp hc'_eq.symm
      have hc'_eq' : D.ιCore c' = D.ιArm i (e₁.symm w) := hc'_eq
      change I (D.pushChart D.ιCore D.isOpenEmbedding_ιCore e₂ (D.ιArm i (e₁.symm (I.symm (I w))))) = I (e₂ (if h : e₁.symm (I.symm (I w)) ∈ D.O i then (D.φ i ⟨_, h⟩).1 else c))
      rw [I.left_inv w, dif_pos ha'O, ← hc'_eq', D.pushChart_apply, ha'φ]
    · have hc_eq' : D.ιCore c = D.ιArm i (e₁.symm m) := hc_eq
      change I (D.pushChart D.ιCore D.isOpenEmbedding_ιCore e₂ (D.ιArm i (e₁.symm (I.symm (I m))))) = I (e₂ (if h : e₁.symm (I.symm (I m)) ∈ D.O i then (D.φ i ⟨_, h⟩).1 else c))
      rw [I.left_inv m, dif_pos haO, ← hc_eq', D.pushChart_apply, haφ]
  · by_cases hij : i = j
    · subst hij
      refine ((I.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (n := ∞) he₁)
        (IsManifold.subset_maximalAtlas (n := ∞) he₂)).mono ?_).congr ?_
      · rintro _ ⟨hq, m, rfl⟩; rw [mem_preimage, I.left_inv] at hq
        exact ⟨⟨I.target_eq.symm ▸ mem_range_self m, by change I.symm (I m) ∈ e₁.target; rw [I.left_inv]; exact hq.1⟩,
          by rw [e₂.extend_source]; change e₁.symm (I.symm (I m)) ∈ e₂.source; rw [I.left_inv]; exact (D.ιArm_injective i).mem_set_image.mp hq.2⟩
      · rintro _ ⟨_, m, rfl⟩
        change I (D.pushChart (D.ιArm i) (D.isOpenEmbedding_ιArm i) e₂ (D.ιArm i (e₁.symm (I.symm (I m))))) = I (e₂ (e₁.symm (I.symm (I m))))
        rw [D.pushChart_apply]
    · intro x hx; rcases hx with ⟨hxS, m, rfl⟩; rw [mem_preimage, I.left_inv] at hxS
      obtain ⟨b, _, hb⟩ := hxS.2; exact absurd hb.symm (D.ιArm_ne_ιArm hij (e₁.symm m) b)

private lemma contMDiff_of_push {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {ι : X → D.Space} (hι : Topology.IsOpenEmbedding ι)
    (hatlas : ∀ e ∈ atlas H X, D.pushChart ι hι e ∈ atlas H D.Space) :
    ContMDiff I I ∞ ι := fun x ↦ by
  let e := chartAt H x; have he := chart_mem_atlas H x
  rw [contMDiffAt_iff_of_mem_maximalAtlas (I := I) (I' := I) (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas (hatlas e he)) (mem_chart_source H x) ⟨x, mem_chart_source H x, rfl⟩]
  refine ⟨hι.continuous.continuousAt, (contDiffWithinAt_id (s := range I)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (e.open_target.preimage I.continuous_symm |>.mem_nhds
      (by change I.symm (I (e x)) ∈ e.target; rw [I.left_inv]; exact e.map_source (mem_chart_source H x)))) self_mem_nhdsWithin) ?_) ?_⟩
  · rintro _ ⟨hy, m, rfl⟩; rw [mem_preimage, I.left_inv] at hy
    change I (D.pushChart ι hι e (ι (e.symm (I.symm (I m))))) = I m; rw [I.left_inv m, D.pushChart_apply, e.right_inv hy]
  · change I (D.pushChart ι hι e (ι (e.symm (I.symm (I (e x)))))) = I (e x); rw [I.left_inv, D.pushChart_apply, e.left_inv (mem_chart_source H x)]

private def openEmbedDiffeoOfPush {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {ι : X → D.Space} (hι : Topology.IsOpenEmbedding ι)
    (hatlas : ∀ e ∈ atlas H X, D.pushChart ι hι e ∈ atlas H D.Space) :
    Diffeomorph I I X (⟨Set.range ι, hι.isOpen_range⟩ : Opens D.Space) ∞ where
  toEquiv := Equiv.ofBijective (fun x ↦ ⟨ι x, x, rfl⟩)
    ⟨fun _ _ h ↦ hι.injective (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  contMDiff_toFun := (BoundaryCollar.contMDiff_opens_iff).mpr (D.contMDiff_of_push hι hatlas)
  contMDiff_invFun := fun ⟨_, x, rfl⟩ ↦ by
    let U : Opens D.Space := ⟨Set.range ι, hι.isOpen_range⟩
    let e := chartAt H x; have he := chart_mem_atlas H x
    let inv := (Equiv.ofBijective (fun x' ↦ (⟨ι x', x', rfl⟩ : U))
      ⟨fun _ _ h ↦ hι.injective (congrArg Subtype.val h), fun ⟨_, x', rfl⟩ ↦ ⟨x', rfl⟩⟩).symm
    have hinv_eq : ∀ x', inv ⟨ι x', x', rfl⟩ = x' := fun x' ↦
      hι.injective (congrArg Subtype.val (Equiv.apply_symm_apply
        (Equiv.ofBijective (fun y ↦ (⟨ι y, y, rfl⟩ : U)) ⟨fun _ _ h ↦ hι.injective (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩)
        ⟨ι x', x', rfl⟩))
    have hcont : Continuous inv := continuous_def.mpr fun V hV ↦ by
      have hEq : inv ⁻¹' V = Subtype.val ⁻¹' (ι '' V) := by
        ext ⟨_, y, rfl⟩; simp [hinv_eq, hι.injective.mem_set_image]
      rw [hEq]; exact (hι.isOpenMap V hV).preimage continuous_subtype_val
    suffices h : ContMDiffAt I I ∞ (fun z ↦ if h : z ∈ U then inv ⟨z, h⟩ else x) (ι x) by
      exact ((contMDiffAt_subtype_iff (I := I) (I' := I) (U := U) (x := ⟨ι x, x, rfl⟩)).mpr h).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by dsimp only [Function.comp_apply]; rw [dif_pos w.2])
    rw [contMDiffAt_iff_of_mem_maximalAtlas (I := I) (I' := I) (IsManifold.subset_maximalAtlas (I := I) (n := ∞) (hatlas e he))
      (IsManifold.subset_maximalAtlas (I := I) (n := ∞) he) ⟨x, mem_chart_source H x, rfl⟩ (by rw [dif_pos (show ι x ∈ U from ⟨x, rfl⟩), hinv_eq]; exact mem_chart_source H x)]
    refine ⟨(continuousOn_iff_continuous_domRestrict.mpr (hcont.congr fun w ↦ by
        change inv w = if h : w.1 ∈ U then inv ⟨w.1, h⟩ else x; rw [dif_pos w.2])).continuousAt (U.isOpen.mem_nhds (show ι x ∈ (U : Set D.Space) from ⟨x, rfl⟩)),
      (contDiffWithinAt_id (s := range I)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (e.open_target.preimage I.continuous_symm |>.mem_nhds
          (by change I.symm (I (D.pushChart ι hι e (ι x))) ∈ e.target; rw [I.left_inv, D.pushChart_apply]; exact e.map_source (mem_chart_source H x)))) self_mem_nhdsWithin) ?_) ?_⟩
    · rintro _ ⟨hy, m, rfl⟩; rw [mem_preimage, I.left_inv] at hy
      change I (e (if h : ι (e.symm (I.symm (I m))) ∈ U then inv ⟨_, h⟩ else x)) = I m
      rw [I.left_inv m, dif_pos (show ι (e.symm m) ∈ U from ⟨e.symm m, rfl⟩), hinv_eq, e.right_inv hy]
    · change I (e (if h : ι (e.symm (I.symm (I (D.pushChart ι hι e (ι x))))) ∈ U then inv ⟨_, h⟩ else x)) = I (D.pushChart ι hι e (ι x))
      rw [I.left_inv, D.pushChart_apply, dif_pos (show ι (e.symm (e x)) ∈ U from ⟨e.symm (e x), rfl⟩), hinv_eq, e.left_inv (mem_chart_source H x)]

lemma contMDiff_ιCore : ContMDiff I I ∞ D.ιCore := D.contMDiff_of_push D.isOpenEmbedding_ιCore fun e he ↦ Or.inl ⟨e, he, rfl⟩
lemma contMDiff_ιArm (i : Fin 3) : ContMDiff I I ∞ (D.ιArm i) := D.contMDiff_of_push (D.isOpenEmbedding_ιArm i) fun e he ↦ Or.inr ⟨i, e, he, rfl⟩
def openEmbedCoreDiffeo : Diffeomorph I I Core D.coreOpen ∞ := D.openEmbedDiffeoOfPush D.isOpenEmbedding_ιCore fun e he ↦ Or.inl ⟨e, he, rfl⟩
def openEmbedArmDiffeo (i : Fin 3) : Diffeomorph I I (A i) (D.armOpen i) ∞ := D.openEmbedDiffeoOfPush (D.isOpenEmbedding_ιArm i) fun e he ↦ Or.inr ⟨i, e, he, rfl⟩

lemma boundary_eq :
    I.boundary D.Space = D.ιCore '' I.boundary Core ∪ ⋃ i : Fin 3, D.ιArm i '' I.boundary (A i) := by
  ext z; constructor
  · intro hz; rcases D.exists_preimage z with ⟨c, rfl⟩ | ⟨i, a, rfl⟩
    · refine Or.inl ⟨c, ?_, rfl⟩
      have h1 : D.openEmbedCoreDiffeo c ∈ I.boundary D.coreOpen := by rw [ModelWithCorners.boundary_open]; exact hz
      exact (D.openEmbedCoreDiffeo.preimage_boundary (by simp)).subset h1
    · refine Or.inr (mem_iUnion.mpr ⟨i, a, ?_, rfl⟩)
      have h1 : D.openEmbedArmDiffeo i a ∈ I.boundary (D.armOpen i) := by rw [ModelWithCorners.boundary_open]; exact hz
      exact ((D.openEmbedArmDiffeo i).preimage_boundary (by simp)).subset h1
  · rintro (⟨c, hc, rfl⟩ | hU)
    · have h1 : D.openEmbedCoreDiffeo c ∈ I.boundary D.coreOpen := by rw [← D.openEmbedCoreDiffeo.image_boundary (by simp)]; exact mem_image_of_mem _ hc
      rwa [ModelWithCorners.boundary_open] at h1
    · rcases mem_iUnion.mp hU with ⟨i, a, ha, rfl⟩
      have h1 : D.openEmbedArmDiffeo i a ∈ I.boundary (D.armOpen i) := by rw [← (D.openEmbedArmDiffeo i).image_boundary (by simp)]; exact mem_image_of_mem _ ha
      rwa [ModelWithCorners.boundary_open] at h1

lemma compactSpace_of_cover {KC : Set Core} (hKC : IsCompact KC) {KA : ∀ i, Set (A i)} (hKA : ∀ i, IsCompact (KA i))
    (hcov : ∀ z : D.Space, z ∈ D.ιCore '' KC ∨ ∃ i, z ∈ D.ιArm i '' KA i) : CompactSpace D.Space := by
  refine ⟨?_⟩
  have hEq : (univ : Set D.Space) = D.ιCore '' KC ∪ ⋃ i : Fin 3, D.ιArm i '' KA i := by
    ext z; simp only [mem_univ, true_iff, mem_union, mem_iUnion]; exact hcov z
  rw [hEq]
  exact (hKC.image D.isOpenEmbedding_ιCore.continuous).union (isCompact_iUnion fun i ↦ (hKA i).image (D.isOpenEmbedding_ιArm i).continuous)

def liftMap {X : Type*} (fC : Core → X) (fA : ∀ i, A i → X)
    (hcompat : ∀ (i : Fin 3) (a : D.O i), fA i a.1 = fC (D.φ i a).1) : D.Space → X :=
  Quotient.lift (Sum.elim (fun p ↦ fA p.1 p.2) fC) fun x y h ↦ by
    cases x with
    | inl p => cases y with
      | inl q => subst h; rfl
      | inr c => rcases p with ⟨i, a⟩; rcases h with ⟨ha, rfl⟩; exact hcompat i ⟨a, ha⟩
    | inr c => cases y with
      | inl q => rcases q with ⟨i, a⟩; rcases h with ⟨ha, rfl⟩; exact (hcompat i ⟨a, ha⟩).symm
      | inr c' => subst h; rfl

lemma continuous_liftMap {X : Type*} [TopologicalSpace X] (fC : Core → X) (fA : ∀ i, A i → X)
    (hfC : Continuous fC) (hfA : ∀ i, Continuous (fA i))
    (hcompat : ∀ (i : Fin 3) (a : D.O i), fA i a.1 = fC (D.φ i a).1) :
    Continuous (D.liftMap fC fA hcompat) :=
  continuous_quot_lift _ ((continuous_sigma_iff.mpr hfA).sumElim hfC)

end StarGluingData
end StarGluing

/-! ### 2. `Icc (0 : ℝ) 1` Smoothness Helpers and `CutCore d N` -/

section CutManifoldPieces

private lemma iccLeft_mem : IccLeftChart (0 : ℝ) 1 ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by
  have h := chart_mem_atlas (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)
  rwa [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 by norm_num)] at h

private lemma iccRight_mem : IccRightChart (0 : ℝ) 1 ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by
  have h := chart_mem_atlas (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)
  rwa [Icc_chartedSpaceChartAt_of_top_le (show (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) by norm_num)] at h

lemma contMDiff_icc_val : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := fun t ↦ by
  have h0_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (continuous_apply (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  have h0_cd : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).contDiff
  by_cases ht : t.1 < 1
  · rw [contMDiffAt_iff_of_mem_maximalAtlas (I := 𝓡∂ 1) (I' := 𝓘(ℝ, ℝ)) (IsManifold.subset_maximalAtlas iccLeft_mem)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ t.1)) ht (mem_univ _)]
    refine ⟨continuous_subtype_val.continuousAt, h0_cd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds ((isOpen_Iio.preimage h0_cont).mem_nhds
        (show ((IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1) t) 0 < 1 by simpa [IccLeftChart] using ht))) self_mem_nhdsWithin) ?_) ?_⟩
    · rintro _ ⟨hy, m, rfl⟩
      have hlt : m.1 0 < 1 := hy
      change (IccLeftChart (0 : ℝ) 1 |>.symm ((𝓡∂ 1).symm ((𝓡∂ 1) m))).1 = m.1 0
      rw [(𝓡∂ 1).left_inv]; simp [IccLeftChart, min_eq_left hlt.le]
    · change (IccLeftChart (0 : ℝ) 1 |>.symm ((𝓡∂ 1).symm ((𝓡∂ 1) (IccLeftChart (0 : ℝ) 1 t)))).1 = _
      rw [(𝓡∂ 1).left_inv, (IccLeftChart (0 : ℝ) 1).left_inv ht]; simp [IccLeftChart]
  · have ht0 : 0 < t.1 := by linarith [not_lt.mp ht]
    rw [contMDiffAt_iff_of_mem_maximalAtlas (I := 𝓡∂ 1) (I' := 𝓘(ℝ, ℝ)) (IsManifold.subset_maximalAtlas iccRight_mem)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ t.1)) ht0 (mem_univ _)]
    refine ⟨continuous_subtype_val.continuousAt, ((contDiff_const (c := (1 : ℝ))).sub h0_cd).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds ((isOpen_Iio.preimage h0_cont).mem_nhds
        (show ((IccRightChart (0 : ℝ) 1).extend (𝓡∂ 1) t) 0 < 1 by change 1 - t.1 < 1; linarith))) self_mem_nhdsWithin) ?_) ?_⟩
    · rintro _ ⟨hy, m, rfl⟩
      have hlt : m.1 0 < 1 := hy
      change (IccRightChart (0 : ℝ) 1 |>.symm ((𝓡∂ 1).symm ((𝓡∂ 1) m))).1 = 1 - m.1 0
      rw [(𝓡∂ 1).left_inv]; simp [IccRightChart, max_eq_left (show 0 ≤ 1 - m.1 0 by linarith)]
    · change (IccRightChart (0 : ℝ) 1 |>.symm ((𝓡∂ 1).symm ((𝓡∂ 1) (IccRightChart (0 : ℝ) 1 t)))).1 = _
      rw [(𝓡∂ 1).left_inv, (IccRightChart (0 : ℝ) 1).left_inv ht0]; simp [IccRightChart]

lemma contMDiffAt_to_icc {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {f : X → Icc (0 : ℝ) 1} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ (f z).1) x) :
    ContMDiffAt I (𝓡∂ 1) ∞ f x := by
  have hcont : ContinuousAt f x := (Topology.IsInducing.mk (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) rfl).continuousAt_iff.mpr hf.continuousAt
  have hcdVal : ContDiffWithinAt ℝ ∞ (fun z ↦ (f ((extChartAt I x).symm z)).1) (range I) (extChartAt I x x) := by
    have h1 := (contMDiffAt_iff.mp hf).2; simpa [extChartAt, Function.comp_def, chartAt_self_eq] using h1
  by_cases ht : (f x).1 < 1
  · rw [contMDiffAt_iff_of_mem_maximalAtlas (I := I) (I' := 𝓡∂ 1) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
      (IsManifold.subset_maximalAtlas iccLeft_mem) (mem_chart_source _ x) ht]
    refine ⟨hcont, (((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).contDiffAt.comp_contDiffWithinAt _ hcdVal).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by ext i; rw [Subsingleton.elim i 0]; simp [IccLeftChart, extChartAt])
      (by ext i; rw [Subsingleton.elim i 0]; simp [IccLeftChart, extChartAt])⟩
  · have ht0 : 0 < (f x).1 := by linarith [not_lt.mp ht]
    rw [contMDiffAt_iff_of_mem_maximalAtlas (I := I) (I' := 𝓡∂ 1) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
      (IsManifold.subset_maximalAtlas iccRight_mem) (mem_chart_source _ x) ht0]
    refine ⟨hcont, (((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_const (c := (1 : ℝ)) |>.sub contDiff_id)).contDiffAt.comp_contDiffWithinAt _ hcdVal).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by ext i; rw [Subsingleton.elim i 0]; simp [IccRightChart, extChartAt])
      (by ext i; rw [Subsingleton.elim i 0]; simp [IccRightChart, extChartAt])⟩

/-- Wrapper around `N × TJunction2D` carrying the repacked `(𝓡 (d + 1)).prod (𝓡∂ 1)` manifold structure. -/
structure CutCore (d : ℕ) (N : Type) where
  fst : N
  snd : TJunction2D

namespace CutCore

variable {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]

instance : TopologicalSpace (CutCore d N) := TopologicalSpace.induced (fun p ↦ (p.fst, p.snd)) inferInstance
instance [T2Space N] : T2Space (CutCore d N) :=
  (Topology.IsEmbedding.mk (Topology.IsInducing.mk (f := fun p : CutCore d N ↦ (p.fst, p.snd)) rfl)
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl).t2Space

private abbrev ModelRaw (d : ℕ) := ModelProd (EuclideanSpace ℝ (Fin d)) (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
private abbrev ModelRepack (d : ℕ) := ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)

private def repackHomeo (d : ℕ) : ModelRaw d ≃ₜ ModelRepack d where
  toFun p := (snocE p.1 (p.2.1 0), p.2.2)
  invFun q := (initE q.1, (WithLp.toLp 2 fun _ ↦ q.1 (Fin.last d), q.2))
  left_inv p := Prod.ext (initE_snocE _ _) (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change snocE p.1 (p.2.1 0) (Fin.last d) = p.2.1 0; exact snocE_last _ _) rfl)
  right_inv q := Prod.ext (snocE_initE_last _) rfl
  continuous_toFun := (contDiff_snocE.continuous.comp (continuous_fst.prodMk ((continuous_apply (0 : Fin 1)).comp
    ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp (continuous_fst.comp continuous_snd))))).prodMk (continuous_snd.comp continuous_snd)
  continuous_invFun := (contDiff_initE.continuous.comp continuous_fst).prodMk
    (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ (continuous_apply (Fin.last d)).comp
      ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).continuous.comp continuous_fst))).prodMk continuous_snd)

private def toProdHomeo : CutCore d N ≃ₜ N × TJunction2D where
  toFun p := (p.fst, p.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom; continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instChartedSpace : ChartedSpace (ModelRepack d) (CutCore d N) where
  atlas := {f | ∃ e ∈ atlas (ModelRaw d) (N × TJunction2D),
    f = (toProdHomeo.toOpenPartialHomeomorph.trans e).trans (repackHomeo d).toOpenPartialHomeomorph}
  chartAt p := (toProdHomeo.toOpenPartialHomeomorph.trans (chartAt (ModelRaw d) (p.fst, p.snd))).trans (repackHomeo d).toOpenPartialHomeomorph
  mem_chart_source p := ⟨⟨mem_univ _, mem_chart_source (ModelRaw d) (p.fst, p.snd)⟩, mem_univ _⟩
  chart_mem_atlas p := ⟨chartAt (ModelRaw d) (p.fst, p.snd), chart_mem_atlas _ _, rfl⟩

private lemma contDiff_repackModel :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      (snocE q.1 (q.2.1 0), q.2.2)) :=
  (contDiff_snocE.comp (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
    ((EuclideanSpace.equiv (Fin 1) ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd))))).prodMk (contDiff_snd.comp contDiff_snd)

private lemma contDiff_unrepackModel :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1) ↦
      (initE q.1, (WithLp.toLp 2 fun _ : Fin 1 ↦ q.1 (Fin.last d), q.2))) :=
  (contDiff_initE.comp contDiff_fst).prodMk
    (((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦
      (contDiff_apply ℝ ℝ (Fin.last d)).comp ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).contDiff.comp contDiff_fst))).prodMk contDiff_snd)

instance instIsManifold : IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (CutCore d N) := by
  let J := (𝓡 (d + 1)).prod (𝓡∂ 1); let Jraw := (𝓡 d).prod ((𝓡 1).prod (𝓡∂ 1))
  refine isManifold_of_contDiffOn J ∞ (CutCore d N) ?_
  rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  let φ₁ := (toProdHomeo (d := d) (N := N)).toOpenPartialHomeomorph.trans e₁ |>.trans (repackHomeo d).toOpenPartialHomeomorph
  let φ₂ := (toProdHomeo (d := d) (N := N)).toOpenPartialHomeomorph.trans e₂ |>.trans (repackHomeo d).toOpenPartialHomeomorph
  have hraw := Jraw.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (n := ∞) he₁) (IsManifold.subset_maximalAtlas (n := ∞) he₂)
  have hmaps : MapsTo (fun q : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1) ↦
      (initE q.1, (WithLp.toLp 2 fun _ : Fin 1 ↦ q.1 (Fin.last d), q.2)))
      (J.symm ⁻¹' (φ₁.symm.trans φ₂).source ∩ range J) (Jraw.extendCoordChange e₁ e₂).source := by
    rintro _ ⟨hq, ⟨v, s⟩, rfl⟩; rw [mem_preimage, J.left_inv] at hq
    refine ⟨⟨Jraw.target_eq.symm ▸ mem_range_self ((repackHomeo d).symm (v, s)), ?_⟩, ?_⟩
    · change Jraw.symm (Jraw ((repackHomeo d).symm (v, s))) ∈ e₁.target; rw [Jraw.left_inv]; exact hq.1.2.1
    · rw [e₂.extend_source]; change e₁.symm (Jraw.symm (Jraw ((repackHomeo d).symm (v, s)))) ∈ e₂.source
      rw [Jraw.left_inv]; exact hq.2.1.2
  refine (contDiff_repackModel.comp_contDiffOn (hraw.comp contDiff_unrepackModel.contDiffOn hmaps)).congr ?_
  rintro _ ⟨_, ⟨v, s⟩, rfl⟩
  change J (repackHomeo d (e₂ (e₁.symm ((repackHomeo d).symm (J.symm (J (v, s))))))) =
    (snocE (Jraw (e₂ (e₁.symm (Jraw.symm (Jraw ((repackHomeo d).symm (v, s))))))).1
      ((Jraw (e₂ (e₁.symm (Jraw.symm (Jraw ((repackHomeo d).symm (v, s))))))).2.1 0),
     (Jraw (e₂ (e₁.symm (Jraw.symm (Jraw ((repackHomeo d).symm (v, s))))))).2.2)
  rw [J.left_inv, Jraw.left_inv]; rfl

omit [IsManifold (𝓡 d) ∞ N] in
lemma contMDiff_toProd : ContMDiff ((𝓡 (d + 1)).prod (𝓡∂ 1)) ((𝓡 d).prod ((𝓡 1).prod (𝓡∂ 1))) ∞ (toProdHomeo (d := d) (N := N)) := fun p ↦ by
  let J := (𝓡 (d + 1)).prod (𝓡∂ 1); let Jraw := (𝓡 d).prod ((𝓡 1).prod (𝓡∂ 1))
  rw [contMDiffAt_iff]; refine ⟨toProdHomeo.continuous.continuousAt, ?_⟩
  have hopen : IsOpen (J.symm ⁻¹' ((repackHomeo d).symm ⁻¹' (chartAt (ModelRaw d) (p.fst, p.snd)).target)) :=
    ((chartAt (ModelRaw d) (p.fst, p.snd)).open_target.preimage (repackHomeo d).symm.continuous).preimage J.continuous_symm
  have hmem : extChartAt J p p ∈ J.symm ⁻¹' ((repackHomeo d).symm ⁻¹' (chartAt (ModelRaw d) (p.fst, p.snd)).target) := by
    change (repackHomeo d).symm (J.symm (J (repackHomeo d (chartAt (ModelRaw d) (p.fst, p.snd) (p.fst, p.snd))))) ∈ (chartAt (ModelRaw d) (p.fst, p.snd)).target
    rw [J.left_inv, (repackHomeo d).symm_apply_apply]; exact (chartAt _ _).map_source (mem_chart_source _ _)
  refine contDiff_unrepackModel.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) self_mem_nhdsWithin) ?_) ?_
  · rintro _ ⟨hy, ⟨v, s⟩, rfl⟩; rw [mem_preimage, mem_preimage, J.left_inv] at hy
    change Jraw (chartAt (ModelRaw d) (p.fst, p.snd) ((chartAt (ModelRaw d) (p.fst, p.snd)).symm ((repackHomeo d).symm (J.symm (J (v, s)))))) = _
    rw [J.left_inv, (chartAt _ _).right_inv hy]; rfl
  · change Jraw (chartAt (ModelRaw d) (p.fst, p.snd) ((chartAt (ModelRaw d) (p.fst, p.snd)).symm ((repackHomeo d).symm (J.symm (J (repackHomeo d (chartAt (ModelRaw d) (p.fst, p.snd) (p.fst, p.snd)))))))) =
      (initE (J (repackHomeo d (chartAt (ModelRaw d) (p.fst, p.snd) (p.fst, p.snd)))).1, (WithLp.toLp 2 fun _ ↦ (J (repackHomeo d (chartAt (ModelRaw d) (p.fst, p.snd) (p.fst, p.snd)))).1 (Fin.last d), (J (repackHomeo d (chartAt (ModelRaw d) (p.fst, p.snd) (p.fst, p.snd)))).2))
    rw [J.left_inv, (repackHomeo d).symm_apply_apply, (chartAt _ _).left_inv (mem_chart_source _ _)]
    exact Prod.ext (initE_snocE _ _).symm (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; exact (snocE_last _ _).symm) rfl)

omit [IsManifold (𝓡 d) ∞ N] in
lemma contMDiff_ofProd : ContMDiff ((𝓡 d).prod ((𝓡 1).prod (𝓡∂ 1))) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (toProdHomeo (d := d) (N := N)).symm := fun p ↦ by
  let J := (𝓡 (d + 1)).prod (𝓡∂ 1); let Jraw := (𝓡 d).prod ((𝓡 1).prod (𝓡∂ 1))
  rw [contMDiffAt_iff]; refine ⟨toProdHomeo.symm.continuous.continuousAt, ?_⟩
  have hmem : extChartAt Jraw p p ∈ Jraw.symm ⁻¹' (chartAt (ModelRaw d) p).target := by
    change Jraw.symm (Jraw (chartAt (ModelRaw d) p p)) ∈ (chartAt (ModelRaw d) p).target; rw [Jraw.left_inv]; exact (chartAt _ _).map_source (mem_chart_source _ _)
  refine contDiff_repackModel.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (((chartAt (ModelRaw d) p).open_target.preimage Jraw.continuous_symm).mem_nhds hmem)) self_mem_nhdsWithin) ?_) ?_
  · rintro _ ⟨hy, ⟨v, w, s⟩, rfl⟩; rw [mem_preimage, Jraw.left_inv] at hy
    change J (repackHomeo d (chartAt (ModelRaw d) p ((chartAt (ModelRaw d) p).symm (Jraw.symm (Jraw (v, w, s)))))) = _
    rw [Jraw.left_inv, (chartAt _ _).right_inv hy]; rfl
  · change J (repackHomeo d (chartAt (ModelRaw d) p ((chartAt (ModelRaw d) p).symm (Jraw.symm (Jraw (chartAt (ModelRaw d) p p)))))) = _
    rw [Jraw.left_inv, (chartAt _ _).left_inv (mem_chart_source _ _)]; rfl

lemma mem_boundary_iff (p : CutCore d N) :
    p ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutCore d N) ↔ p.snd ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D := by
  change ((𝓡 (d + 1)).prod (𝓡∂ 1)).IsBoundaryPoint p ↔ ((𝓡 1).prod (𝓡∂ 1)).IsBoundaryPoint p.snd
  rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ p) (mem_chart_source _ p),
    isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ p.snd) (mem_chart_source _ p.snd)]
  rfl

end CutCore
end CutManifoldPieces

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
