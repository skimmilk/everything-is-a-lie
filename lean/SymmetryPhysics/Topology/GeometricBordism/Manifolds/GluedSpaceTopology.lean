/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryCollar

/-!
# Topological Quotient and Seam Homeomorphism for Collar Gluing

This file defines `GluingData` and the quotient space `GluingData.GluedManifold` (`W₁ ∪_N W₂`)
obtained by identifying two collared boundary components of `W₁` and `W₂` along a common closed
manifold `N`. It establishes compactness, continuous map lifting, the three-piece open cover
(`U₁`, `U₂`, `U_seam`), the open embeddings `openEmbedLeft`/`openEmbedRight`, and the seam
open partial homeomorphism `seamHomeo : U_seam ≃ₜ N × (0, 2)`.

## Main definitions

- `GluingData`: two manifolds with boundary `W₁`, `W₂` carrying collars `c₁`, `c₂` of a common
  manifold `N` with closed boundary images.
- `GluingData.GluedManifold`: the quotient `W₁ ∪_N W₂` with its quotient topology and
  `CompactSpace` instance.
- `GluingData.liftMap`: descends pairs of maps agreeing on `N` to `W₁ ∪_N W₂`.
- `GluingData.openEmbedLeft`, `GluingData.openEmbedRight`, `GluingData.seamHomeo`:
  open partial homeomorphisms on the three covering pieces.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Data required to smoothly glue two manifolds with boundary `W₁`, `W₂` along a common
collared boundary component `N`. -/
structure GluingData {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] (k : WithTop ℕ∞)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I k N]
    (W₁ : Type*) [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
    [IsManifold (I.prod (𝓡∂ 1)) k W₁]
    (W₂ : Type*) [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
    [IsManifold (I.prod (𝓡∂ 1)) k W₂] where
  /-- Collar of `N` in `W₁`. -/
  c₁ : BoundaryCollar I k N W₁
  /-- Collar of `N` in `W₂`. -/
  c₂ : BoundaryCollar I k N W₂
  /-- The glued boundary component in `W₁` is closed. -/
  hclosed₁ : IsClosed (Set.range c₁.bdy)
  /-- The glued boundary component in `W₂` is closed. -/
  hclosed₂ : IsClosed (Set.range c₂.bdy)

namespace GluingData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {k : WithTop ℕ∞}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I k N]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (I.prod (𝓡∂ 1)) k W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (I.prod (𝓡∂ 1)) k W₂]
  (D : GluingData I k N W₁ W₂)

/-- Explicit equivalence relation on `W₁ ⊕ W₂` identifying `c₁.bdy x` with `c₂.bdy x`. -/
def rel : W₁ ⊕ W₂ → W₁ ⊕ W₂ → Prop
  | .inl w₁, .inl w₁' => w₁ = w₁'
  | .inr w₂, .inr w₂' => w₂ = w₂'
  | .inl w₁, .inr w₂ => ∃ x : N, w₁ = D.c₁.bdy x ∧ w₂ = D.c₂.bdy x
  | .inr w₂, .inl w₁ => ∃ x : N, w₁ = D.c₁.bdy x ∧ w₂ = D.c₂.bdy x

lemma rel_equivalence : Equivalence D.rel where
  refl := by rintro (w₁ | w₂) <;> rfl
  symm := by rintro (w₁ | w₂) (w₁' | w₂') h <;> first | exact h.symm | exact h
  trans := by
    rintro (a | a) (b | b) (c | c) h₁ h₂
    · exact h₁.trans h₂
    · rcases h₁ with rfl; exact h₂
    · rcases h₁ with ⟨x, rfl, rfl⟩; rcases h₂ with ⟨y, rfl, hy⟩
      rw [D.c₂.bdy_injective hy]; rfl
    · rcases h₂ with rfl; exact h₁
    · rcases h₂ with rfl; exact h₁
    · rcases h₁ with ⟨x, rfl, rfl⟩; rcases h₂ with ⟨y, hy, rfl⟩
      rw [D.c₁.bdy_injective hy]; rfl
    · rcases h₁ with rfl; exact h₂
    · exact h₁.trans h₂

/-- The gluing setoid on `W₁ ⊕ W₂`. -/
def setoid : Setoid (W₁ ⊕ W₂) := ⟨D.rel, D.rel_equivalence⟩

/-- The glued manifold `W₁ ∪_N W₂` as a quotient of `W₁ ⊕ W₂`. -/
def GluedManifold : Type _ := Quotient D.setoid

instance : TopologicalSpace D.GluedManifold := inferInstanceAs (TopologicalSpace (Quotient D.setoid))
instance [CompactSpace W₁] [CompactSpace W₂] : CompactSpace D.GluedManifold :=
  inferInstanceAs (CompactSpace (Quotient D.setoid))

/-- Canonical inclusion `W₁ → W₁ ∪_N W₂`. -/
def ι₁ (w : W₁) : D.GluedManifold := Quotient.mk D.setoid (.inl w)
/-- Canonical inclusion `W₂ → W₁ ∪_N W₂`. -/
def ι₂ (w : W₂) : D.GluedManifold := Quotient.mk D.setoid (.inr w)

lemma continuous_ι₁ : Continuous D.ι₁ := continuous_quotient_mk'.comp continuous_inl
lemma continuous_ι₂ : Continuous D.ι₂ := continuous_quotient_mk'.comp continuous_inr
lemma ι₁_injective : Injective D.ι₁ := fun _ _ h ↦ Quotient.exact h
lemma ι₂_injective : Injective D.ι₂ := fun _ _ h ↦ Quotient.exact h
lemma ι₁_bdy_eq_ι₂_bdy (x : N) : D.ι₁ (D.c₁.bdy x) = D.ι₂ (D.c₂.bdy x) := Quotient.sound ⟨x, rfl, rfl⟩
lemma ι₁_eq_ι₂_iff {w₁ : W₁} {w₂ : W₂} :
    D.ι₁ w₁ = D.ι₂ w₂ ↔ ∃ x : N, w₁ = D.c₁.bdy x ∧ w₂ = D.c₂.bdy x :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Lift a pair of maps agreeing on the glued boundary to `W₁ ∪_N W₂`. -/
def liftMap {X : Type*} (F₁ : W₁ → X) (F₂ : W₂ → X)
    (hagree : ∀ x : N, F₁ (D.c₁.bdy x) = F₂ (D.c₂.bdy x)) : D.GluedManifold → X :=
  Quotient.lift (Sum.elim F₁ F₂) (by
    rintro (a | a) (b | b) h
    · exact congrArg F₁ h
    · rcases h with ⟨x, rfl, rfl⟩; exact hagree x
    · rcases h with ⟨x, rfl, rfl⟩; exact (hagree x).symm
    · exact congrArg F₂ h)

@[simp] lemma liftMap_ι₁ {X : Type*} (F₁ : W₁ → X) (F₂ : W₂ → X)
    (hagree : ∀ x : N, F₁ (D.c₁.bdy x) = F₂ (D.c₂.bdy x)) (w : W₁) :
    D.liftMap F₁ F₂ hagree (D.ι₁ w) = F₁ w := rfl

@[simp] lemma liftMap_ι₂ {X : Type*} (F₁ : W₁ → X) (F₂ : W₂ → X)
    (hagree : ∀ x : N, F₁ (D.c₁.bdy x) = F₂ (D.c₂.bdy x)) (w : W₂) :
    D.liftMap F₁ F₂ hagree (D.ι₂ w) = F₂ w := rfl

lemma continuous_liftMap {X : Type*} [TopologicalSpace X] (F₁ : W₁ → X) (F₂ : W₂ → X)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hagree : ∀ x : N, F₁ (D.c₁.bdy x) = F₂ (D.c₂.bdy x)) :
    Continuous (D.liftMap F₁ F₂ hagree) :=
  Continuous.quotient_lift (hF₁.sumElim hF₂) _

lemma isOpen_iff_preimage (S : Set D.GluedManifold) :
    IsOpen S ↔ IsOpen (D.ι₁ ⁻¹' S) ∧ IsOpen (D.ι₂ ⁻¹' S) := by
  change IsOpen ((Quotient.mk D.setoid) ⁻¹' S) ↔ _; rw [isOpen_sum_iff]; rfl

/-! ### Three Open Pieces of `W₁ ∪_N W₂` -/

/-- The open image of `W₁ \ range c₁.bdy` in `W₁ ∪_N W₂`. -/
def U₁ : Set D.GluedManifold := D.ι₁ '' (Set.range D.c₁.bdy)ᶜ
/-- The open image of `W₂ \ range c₂.bdy` in `W₁ ∪_N W₂`. -/
def U₂ : Set D.GluedManifold := D.ι₂ '' (Set.range D.c₂.bdy)ᶜ
/-- The open seam neighborhood `c₁.target ∪_N c₂.target` in `W₁ ∪_N W₂`. -/
def U_seam : Set D.GluedManifold := D.ι₁ '' D.c₁.target ∪ D.ι₂ '' D.c₂.target

lemma isOpen_image_ι₁ {V : Set W₁} (hVo : IsOpen V) (hV : V ⊆ (Set.range D.c₁.bdy)ᶜ) :
    IsOpen (D.ι₁ '' V) := by
  rw [D.isOpen_iff_preimage]
  refine ⟨?_, ?_⟩
  · convert hVo; ext w; exact ⟨fun ⟨_, hw', h⟩ ↦ D.ι₁_injective h ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩
  · convert isOpen_empty; ext w₂
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro w₁ hw₁ h; rcases D.ι₁_eq_ι₂_iff.mp h with ⟨x, rfl, _⟩; exact hV hw₁ ⟨x, rfl⟩

lemma isOpen_image_ι₂ {V : Set W₂} (hVo : IsOpen V) (hV : V ⊆ (Set.range D.c₂.bdy)ᶜ) :
    IsOpen (D.ι₂ '' V) := by
  rw [D.isOpen_iff_preimage]
  refine ⟨?_, ?_⟩
  · convert isOpen_empty; ext w₁
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro w₂ hw₂ h; rcases D.ι₁_eq_ι₂_iff.mp h.symm with ⟨x, _, rfl⟩; exact hV hw₂ ⟨x, rfl⟩
  · convert hVo; ext w; exact ⟨fun ⟨_, hw', h⟩ ↦ D.ι₂_injective h ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩

lemma isOpen_U₁ : IsOpen D.U₁ := D.isOpen_image_ι₁ D.hclosed₁.isOpen_compl Subset.rfl
lemma isOpen_U₂ : IsOpen D.U₂ := D.isOpen_image_ι₂ D.hclosed₂.isOpen_compl Subset.rfl

/-- `U₁` bundled as an open set of `W₁ ∪_N W₂`. -/
abbrev U₁Open : Opens D.GluedManifold := ⟨D.U₁, D.isOpen_U₁⟩
/-- `U₂` bundled as an open set of `W₁ ∪_N W₂`. -/
abbrev U₂Open : Opens D.GluedManifold := ⟨D.U₂, D.isOpen_U₂⟩
/-- `(range c₁.bdy)ᶜ` bundled as an open set of `W₁`. -/
abbrev complBdy₁Open : Opens W₁ := ⟨(Set.range D.c₁.bdy)ᶜ, D.hclosed₁.isOpen_compl⟩
/-- `(range c₂.bdy)ᶜ` bundled as an open set of `W₂`. -/
abbrev complBdy₂Open : Opens W₂ := ⟨(Set.range D.c₂.bdy)ᶜ, D.hclosed₂.isOpen_compl⟩

lemma preimage_ι₁_U_seam : D.ι₁ ⁻¹' D.U_seam = D.c₁.target := by
  ext w₁; constructor
  · rintro (⟨_, hw₁', h⟩ | ⟨_, _, h⟩)
    · exact D.ι₁_injective h ▸ hw₁'
    · rcases D.ι₁_eq_ι₂_iff.mp h.symm with ⟨x, rfl, _⟩; exact D.c₁.bdy_mem_target x
  · intro hw₁; exact Or.inl ⟨w₁, hw₁, rfl⟩

lemma preimage_ι₂_U_seam : D.ι₂ ⁻¹' D.U_seam = D.c₂.target := by
  ext w₂; constructor
  · rintro (⟨_, _, h⟩ | ⟨_, hw₂', h⟩)
    · rcases D.ι₁_eq_ι₂_iff.mp h with ⟨x, _, rfl⟩; exact D.c₂.bdy_mem_target x
    · exact D.ι₂_injective h ▸ hw₂'
  · intro hw₂; exact Or.inr ⟨w₂, hw₂, rfl⟩

lemma isOpen_U_seam : IsOpen D.U_seam := by
  rw [D.isOpen_iff_preimage, D.preimage_ι₁_U_seam, D.preimage_ι₂_U_seam]
  exact ⟨D.c₁.isOpen_target, D.c₂.isOpen_target⟩

lemma disjoint_U₁_U₂ : Disjoint D.U₁ D.U₂ := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, _, h⟩
  rcases D.ι₁_eq_ι₂_iff.mp h.symm with ⟨x, rfl, _⟩; exact hw₁ ⟨x, rfl⟩

lemma mem_U_seam_or_U₁_or_U₂ (z : D.GluedManifold) : z ∈ D.U_seam ∨ z ∈ D.U₁ ∨ z ∈ D.U₂ := by
  refine Quotient.inductionOn' z fun p ↦ ?_
  rcases p with w₁ | w₂
  · by_cases h : w₁ ∈ Set.range D.c₁.bdy
    · rcases h with ⟨x, rfl⟩; exact Or.inl (Or.inl ⟨_, D.c₁.bdy_mem_target x, rfl⟩)
    · exact Or.inr (Or.inl ⟨w₁, h, rfl⟩)
  · by_cases h : w₂ ∈ Set.range D.c₂.bdy
    · rcases h with ⟨x, rfl⟩; exact Or.inl (Or.inr ⟨_, D.c₂.bdy_mem_target x, rfl⟩)
    · exact Or.inr (Or.inr ⟨w₂, h, rfl⟩)

lemma nonempty_N_of_mem_U_seam {z : D.GluedManifold} (hz : z ∈ D.U_seam) : Nonempty N := by
  rcases hz with ⟨w₁, hw₁, _⟩ | ⟨w₂, hw₂, _⟩
  · exact ⟨(D.c₁.symmVal ⟨w₁, hw₁⟩).1⟩
  · exact ⟨(D.c₂.symmVal ⟨w₂, hw₂⟩).1⟩

/-! ### Open Partial Homeomorphisms for the Three Pieces -/

private def openEmbedAux {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Injective f) (hcont : Continuous f) (S : Set A) (hS : IsOpen S)
    (hopen : ∀ V, IsOpen V → V ⊆ S → IsOpen (f '' V)) (a₀ : A) : OpenPartialHomeomorph A B where
  toFun := f
  invFun b := open Classical in if h : ∃ a, f a = b then h.choose else a₀
  source := S
  target := f '' S
  map_source' a ha := ⟨a, ha, rfl⟩
  map_target' _ := by
    rintro ⟨a, ha, rfl⟩; have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [dif_pos hex]; rwa [hf hex.choose_spec]
  left_inv' a _ := by
    have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [dif_pos hex]; exact hf hex.choose_spec
  right_inv' _ := by
    rintro ⟨a, _, rfl⟩; have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [dif_pos hex]; exact hex.choose_spec
  open_source := hS
  open_target := hopen S hS Subset.rfl
  continuousOn_toFun := hcont.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_open_iff (hopen S hS Subset.rfl)]
    intro V hV
    have heq : (f '' S) ∩ (fun b ↦ open Classical in
        if h : ∃ a, f a = b then h.choose else a₀) ⁻¹' V = f '' (V ∩ S) := by
      ext b; constructor
      · rintro ⟨⟨a, ha, rfl⟩, hVm⟩
        have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
        simp only [mem_preimage, dif_pos hex] at hVm
        exact ⟨a, ⟨hf hex.choose_spec ▸ hVm, ha⟩, rfl⟩
      · rintro ⟨a, ⟨haV, haS⟩, rfl⟩
        have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
        exact ⟨⟨a, haS, rfl⟩, by simp only [mem_preimage, dif_pos hex, hf hex.choose_spec]; exact haV⟩
    rw [heq]; exact hopen _ (hV.inter hS) inter_subset_right

/-- Open partial homeomorphism embedding `W₁ \ range c₁.bdy` onto `U₁`. -/
def openEmbedLeft (w₀ : W₁) : OpenPartialHomeomorph W₁ D.GluedManifold :=
  openEmbedAux D.ι₁ D.ι₁_injective D.continuous_ι₁ _ D.hclosed₁.isOpen_compl
    (fun _ hVo hV ↦ D.isOpen_image_ι₁ hVo hV) w₀

/-- Open partial homeomorphism embedding `W₂ \ range c₂.bdy` onto `U₂`. -/
def openEmbedRight (w₀ : W₂) : OpenPartialHomeomorph W₂ D.GluedManifold :=
  openEmbedAux D.ι₂ D.ι₂_injective D.continuous_ι₂ _ D.hclosed₂.isOpen_compl
    (fun _ hVo hV ↦ D.isOpen_image_ι₂ hVo hV) w₀

lemma openEmbedLeft_symm_ι₁ (w₀ w : W₁) (hw : w ∉ Set.range D.c₁.bdy) :
    (D.openEmbedLeft w₀).symm (D.ι₁ w) = w := (D.openEmbedLeft w₀).left_inv hw

lemma openEmbedRight_symm_ι₂ (w₀ w : W₂) (hw : w ∉ Set.range D.c₂.bdy) :
    (D.openEmbedRight w₀).symm (D.ι₂ w) = w := (D.openEmbedRight w₀).left_inv hw

/-- Forward seam map `U_seam → N × (0, 2)` with dummy point `x₀ : N` outside `U_seam`. -/
def seamToFun (x₀ : N) : D.GluedManifold → N × EuclideanHalfSpace 1 :=
  D.liftMap
    (fun w₁ ↦ open Classical in if hw : w₁ ∈ D.c₁.target then
      let p := D.c₁.symmVal ⟨w₁, hw⟩; (p.1, mkHalfClamped (1 - p.2.1 0)) else (x₀, 0))
    (fun w₂ ↦ open Classical in if hw : w₂ ∈ D.c₂.target then
      let p := D.c₂.symmVal ⟨w₂, hw⟩; (p.1, mkHalfClamped (1 + p.2.1 0)) else (x₀, 0))
    (fun x ↦ by
      simp only [D.c₁.bdy_mem_target x, D.c₂.bdy_mem_target x, ↓reduceDIte,
        D.c₁.symmVal_bdy, D.c₂.symmVal_bdy]
      change (x, mkHalfClamped (1 - 0)) = (x, mkHalfClamped (1 + 0)); simp)

/-- Inverse seam map `N × (0, 2) → U_seam` with dummy point `x₀ : N` outside `seamDomain N`. -/
def seamInvFun (x₀ : N) (p : N × EuclideanHalfSpace 1) : D.GluedManifold :=
  if p.2.1 0 ≤ 1 then
    if hlt : (mkHalfClamped (1 - p.2.1 0)).1 0 < 1 then
      D.ι₁ (D.c₁.val ⟨(p.1, mkHalfClamped (1 - p.2.1 0)), hlt⟩)
    else D.ι₁ (D.c₁.bdy x₀)
  else
    if hlt : (mkHalfClamped (p.2.1 0 - 1)).1 0 < 1 then
      D.ι₂ (D.c₂.val ⟨(p.1, mkHalfClamped (p.2.1 0 - 1)), hlt⟩)
    else D.ι₂ (D.c₂.bdy x₀)

lemma seamInvFun_of_le (x₀ : N) {p : N × EuclideanHalfSpace 1}
    (hp0 : 0 < p.2.1 0) (hp1 : p.2.1 0 ≤ 1) :
    ∃ hlt : (mkHalfClamped (1 - p.2.1 0)).1 0 < 1,
      D.seamInvFun x₀ p = D.ι₁ (D.c₁.val ⟨(p.1, mkHalfClamped (1 - p.2.1 0)), hlt⟩) := by
  have hlt : (mkHalfClamped (1 - p.2.1 0)).1 0 < 1 := by
    simp only [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hp1)]; linarith
  exact ⟨hlt, by rw [seamInvFun, if_pos hp1, dif_pos hlt]⟩

lemma seamInvFun_of_gt (x₀ : N) {p : N × EuclideanHalfSpace 1}
    (hp1 : 1 < p.2.1 0) (hp2 : p.2.1 0 < 2) :
    ∃ hlt : (mkHalfClamped (p.2.1 0 - 1)).1 0 < 1,
      D.seamInvFun x₀ p = D.ι₂ (D.c₂.val ⟨(p.1, mkHalfClamped (p.2.1 0 - 1)), hlt⟩) := by
  have hlt : (mkHalfClamped (p.2.1 0 - 1)).1 0 < 1 := by
    simp only [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hp1.le)]; linarith
  exact ⟨hlt, by rw [seamInvFun, if_neg (not_le.mpr hp1), dif_pos hlt]⟩

/-- Open partial homeomorphism identifying `U_seam` with `N × (0, 2)`. -/
def seamHomeo (x₀ : N) : OpenPartialHomeomorph D.GluedManifold (N × EuclideanHalfSpace 1) where
  toFun := D.seamToFun x₀
  invFun := D.seamInvFun x₀
  source := D.U_seam
  target := seamDomain N
  map_source' z hz := by
    rcases hz with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
    · have hlt := D.c₁.symmVal_mem_collar ⟨w₁, hw₁⟩
      have hnn := (D.c₁.symmVal ⟨w₁, hw₁⟩).2.2
      simp only [seamDomain, mem_ofPred_eq, seamToFun, liftMap_ι₁, hw₁, ↓reduceDIte,
        mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hlt.le)]
      constructor <;> linarith
    · have hlt := D.c₂.symmVal_mem_collar ⟨w₂, hw₂⟩
      have hnn := (D.c₂.symmVal ⟨w₂, hw₂⟩).2.2
      simp only [seamDomain, mem_ofPred_eq, seamToFun, liftMap_ι₂, hw₂, ↓reduceDIte,
        mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 1 + (D.c₂.symmVal ⟨w₂, hw₂⟩).2.1 0)]
      constructor <;> linarith
  map_target' p hp := by
    rcases hp with ⟨hp0, hp2⟩
    by_cases h1 : p.2.1 0 ≤ 1
    · rcases D.seamInvFun_of_le x₀ hp0 h1 with ⟨_, hEq⟩
      rw [hEq]; exact Or.inl ⟨_, D.c₁.val_mem_target _, rfl⟩
    · rcases D.seamInvFun_of_gt x₀ (lt_of_not_ge h1) hp2 with ⟨_, hEq⟩
      rw [hEq]; exact Or.inr ⟨_, D.c₂.val_mem_target _, rfl⟩
  left_inv' z hz := by
    rcases hz with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
    · have hlt := D.c₁.symmVal_mem_collar ⟨w₁, hw₁⟩
      have hnn := (D.c₁.symmVal ⟨w₁, hw₁⟩).2.2
      have h0 : 0 ≤ 1 - (D.c₁.symmVal ⟨w₁, hw₁⟩).2.1 0 := sub_nonneg.mpr hlt.le
      let q : N × EuclideanHalfSpace 1 :=
        ((D.c₁.symmVal ⟨w₁, hw₁⟩).1, mkHalfClamped (1 - (D.c₁.symmVal ⟨w₁, hw₁⟩).2.1 0))
      have hpos : 0 < q.2.1 0 := by simp [q, max_eq_left h0]; linarith
      have hle : q.2.1 0 ≤ 1 := by simp [q, max_eq_left h0, hnn]
      simp only [seamToFun, liftMap_ι₁, hw₁, ↓reduceDIte]
      rcases D.seamInvFun_of_le x₀ (p := q) hpos hle with ⟨hlt', hEq⟩
      change D.seamInvFun x₀ q = D.ι₁ w₁
      rw [hEq]; congr 1
      have hpair : (⟨(q.1, mkHalfClamped (1 - q.2.1 0)), hlt'⟩ : collarOpen N) =
          ⟨D.c₁.symmVal ⟨w₁, hw₁⟩, hlt⟩ := by
        ext1; simp [q, max_eq_left h0, mkHalfClamped_of_nonneg]
      rw [hpair, D.c₁.val_symmVal]
    · have hlt := D.c₂.symmVal_mem_collar ⟨w₂, hw₂⟩
      have hnn := (D.c₂.symmVal ⟨w₂, hw₂⟩).2.2
      have h0 : 0 ≤ 1 + (D.c₂.symmVal ⟨w₂, hw₂⟩).2.1 0 := by linarith
      let q : N × EuclideanHalfSpace 1 :=
        ((D.c₂.symmVal ⟨w₂, hw₂⟩).1, mkHalfClamped (1 + (D.c₂.symmVal ⟨w₂, hw₂⟩).2.1 0))
      simp only [seamToFun, liftMap_ι₂, hw₂, ↓reduceDIte]
      change D.seamInvFun x₀ q = D.ι₂ w₂
      by_cases hzero : (D.c₂.symmVal ⟨w₂, hw₂⟩).2.1 0 = 0
      · have hpos : 0 < q.2.1 0 := by simp [q, hzero]
        have hle : q.2.1 0 ≤ 1 := by simp [q, hzero]
        rcases D.seamInvFun_of_le x₀ (p := q) hpos hle with ⟨hlt', hEq⟩
        rw [hEq]
        have hpair : (⟨(q.1, mkHalfClamped (1 - q.2.1 0)), hlt'⟩ : collarOpen N) =
            ⟨((D.c₂.symmVal ⟨w₂, hw₂⟩).1, 0), mem_collarDomain_zero _⟩ := by
          ext1; simp [q, hzero, mkHalfClamped_eq_mkHalf le_rfl]
        rw [hpair]
        have hzero' : (D.c₂.symmVal ⟨w₂, hw₂⟩).2 = 0 := by ext i; rw [Subsingleton.elim i 0]; exact hzero
        calc D.ι₁ (D.c₁.bdy _) = D.ι₂ (D.c₂.bdy _) := D.ι₁_bdy_eq_ι₂_bdy _
          _ = D.ι₂ (D.c₂.val ⟨D.c₂.symmVal ⟨w₂, hw₂⟩, hlt⟩) := by
              apply congrArg (D.ι₂ ∘ D.c₂.val); ext1; exact Prod.ext rfl hzero'.symm
          _ = D.ι₂ w₂ := by rw [D.c₂.val_symmVal]
      · have hpos : 0 < (D.c₂.symmVal ⟨w₂, hw₂⟩).2.1 0 := lt_of_le_of_ne hnn (Ne.symm hzero)
        have hgt : 1 < q.2.1 0 := by simp [q, max_eq_left h0]; linarith
        have hlt2 : q.2.1 0 < 2 := by simp [q, max_eq_left h0]; linarith
        rcases D.seamInvFun_of_gt x₀ (p := q) hgt hlt2 with ⟨hlt', hEq⟩
        rw [hEq]; congr 1
        have hpair : (⟨(q.1, mkHalfClamped (q.2.1 0 - 1)), hlt'⟩ : collarOpen N) =
            ⟨D.c₂.symmVal ⟨w₂, hw₂⟩, hlt⟩ := by
          ext1; simp [q, max_eq_left h0, mkHalfClamped_of_nonneg]
        rw [hpair, D.c₂.val_symmVal]
  right_inv' p hp := by
    rcases hp with ⟨hp0, hp2⟩
    by_cases h1 : p.2.1 0 ≤ 1
    · rcases D.seamInvFun_of_le x₀ hp0 h1 with ⟨_, hEq⟩
      rw [hEq]; simp only [seamToFun, liftMap_ι₁, D.c₁.val_mem_target, ↓reduceDIte, D.c₁.symmVal_val]
      ext1; · rfl
      · simp [max_eq_left (sub_nonneg.mpr h1), mkHalfClamped_of_nonneg]
    · rcases D.seamInvFun_of_gt x₀ (lt_of_not_ge h1) hp2 with ⟨_, hEq⟩
      rw [hEq]; simp only [seamToFun, liftMap_ι₂, D.c₂.val_mem_target, ↓reduceDIte, D.c₂.symmVal_val]
      ext1; · rfl
      · simp [max_eq_left (sub_nonneg.mpr (lt_of_not_ge h1).le), mkHalfClamped_of_nonneg]
  open_source := D.isOpen_U_seam
  open_target := isOpen_seamDomain N
  continuousOn_toFun := by
    rw [continuousOn_open_iff D.isOpen_U_seam]; intro V hV
    rw [D.isOpen_iff_preimage, preimage_inter, preimage_inter, D.preimage_ι₁_U_seam, D.preimage_ι₂_U_seam]
    have hg₁ := (D.c₁.contMDiffOn_extendSymmVal (x₀, 0)).continuousOn
    have hg₂ := (D.c₂.contMDiffOn_extendSymmVal (x₀, 0)).continuousOn
    have hcont₁ : ContinuousOn (D.seamToFun x₀ ∘ D.ι₁) D.c₁.target :=
      ((continuous_fst.comp_continuousOn hg₁).prodMk (continuous_mkHalfClamped.comp_continuousOn
        ((continuousOn_const (c := (1 : ℝ))).sub ((continuous_halfCoord.comp continuous_snd).comp_continuousOn hg₁)))).congr
        fun w hw ↦ by
          change D.seamToFun x₀ (D.ι₁ w) = _
          simp only [seamToFun, liftMap_ι₁, dif_pos hw, Function.comp_apply, Pi.sub_apply, D.c₁.extendSymmVal_of_mem (x₀, 0) hw]
    have hcont₂ : ContinuousOn (D.seamToFun x₀ ∘ D.ι₂) D.c₂.target :=
      ((continuous_fst.comp_continuousOn hg₂).prodMk (continuous_mkHalfClamped.comp_continuousOn
        ((continuousOn_const (c := (1 : ℝ))).add ((continuous_halfCoord.comp continuous_snd).comp_continuousOn hg₂)))).congr
        fun w hw ↦ by
          change D.seamToFun x₀ (D.ι₂ w) = _
          simp only [seamToFun, liftMap_ι₂, dif_pos hw, Function.comp_apply, Pi.add_apply, D.c₂.extendSymmVal_of_mem (x₀, 0) hw]
    exact ⟨hcont₁.isOpen_inter_preimage D.c₁.isOpen_target hV, hcont₂.isOpen_inter_preimage D.c₂.isOpen_target hV⟩
  continuousOn_invFun := by
    have hf₁ := (D.c₁.contMDiffOn_extendVal (D.c₁.bdy x₀)).continuousOn
    have hf₂ := (D.c₂.contMDiffOn_extendVal (D.c₂.bdy x₀)).continuousOn
    let S₁ : Set (N × EuclideanHalfSpace 1) := {p | p.2.1 0 ≤ 1}
    let S₂ : Set (N × EuclideanHalfSpace 1) := {p | 1 ≤ p.2.1 0}
    have hS₁ : IsClosed S₁ := isClosed_le (continuous_halfCoord.comp continuous_snd) continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_halfCoord.comp continuous_snd)
    rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
    have huniv : ({q : seamDomain N | q.1 ∈ S₁} ∪ {q : seamDomain N | q.1 ∈ S₂}) = univ := by
      ext ⟨p, _⟩; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total (p.2.1 0) 1
    rw [← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hS₁.preimage continuous_subtype_val) (hS₂.preimage continuous_subtype_val)
    · have hL : ContinuousOn (fun q : seamDomain N ↦
          D.ι₁ (D.c₁.extendVal (D.c₁.bdy x₀) (q.1.1, mkHalfClamped (1 - q.1.2.1 0)))) {q | q.1 ∈ S₁} :=
        D.continuous_ι₁.comp_continuousOn (hf₁.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_mkHalfClamped.comp
            (continuous_const.sub (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))))).continuousOn
          fun q (hq : q.1.2.1 0 ≤ 1) ↦ by
            change (mkHalfClamped (1 - q.1.2.1 0)).1 0 < 1
            simp only [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hq)]; linarith [q.2.1])
      refine hL.congr fun q (hq : q.1.2.1 0 ≤ 1) ↦ ?_
      rcases D.seamInvFun_of_le x₀ q.2.1 hq with ⟨hlt, hEq⟩
      change D.seamInvFun x₀ q.1 = D.ι₁ (D.c₁.extendVal (D.c₁.bdy x₀) _)
      rw [hEq, D.c₁.extendVal_of_lt _ hlt]
    · have hR : ContinuousOn (fun q : seamDomain N ↦
          D.ι₂ (D.c₂.extendVal (D.c₂.bdy x₀) (q.1.1, mkHalfClamped (q.1.2.1 0 - 1)))) {q | q.1 ∈ S₂} :=
        D.continuous_ι₂.comp_continuousOn (hf₂.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_mkHalfClamped.comp
            ((continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val)).sub continuous_const))).continuousOn
          fun q (hq : 1 ≤ q.1.2.1 0) ↦ by
            change (mkHalfClamped (q.1.2.1 0 - 1)).1 0 < 1
            simp only [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hq)]; linarith [q.2.2])
      refine hR.congr fun q (hq : 1 ≤ q.1.2.1 0) ↦ ?_
      change D.seamInvFun x₀ q.1 = D.ι₂ (D.c₂.extendVal (D.c₂.bdy x₀) _)
      rcases lt_or_eq_of_le hq with hgt | heq1
      · rcases D.seamInvFun_of_gt x₀ hgt q.2.2 with ⟨hlt, hEq⟩
        rw [hEq, D.c₂.extendVal_of_lt _ hlt]
      · rcases D.seamInvFun_of_le x₀ q.2.1 heq1.symm.le with ⟨hlt, hEq⟩
        rw [hEq]
        have hzero : mkHalfClamped (1 - q.1.2.1 0) = 0 := by rw [← heq1, sub_self, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
        have hzero' : mkHalfClamped (q.1.2.1 0 - 1) = 0 := by rw [← heq1, sub_self, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
        have hlt' : (mkHalfClamped (q.1.2.1 0 - 1)).1 0 < 1 := by rw [hzero']; exact mem_collarDomain_zero q.1.1
        rw [D.c₂.extendVal_of_lt _ hlt']
        have hpair1 : (⟨(q.1.1, mkHalfClamped (1 - q.1.2.1 0)), hlt⟩ : collarOpen N) =
            ⟨(q.1.1, 0), mem_collarDomain_zero q.1.1⟩ := by ext1; simp [hzero]
        have hpair2 : (⟨(q.1.1, mkHalfClamped (q.1.2.1 0 - 1)), hlt'⟩ : collarOpen N) =
            ⟨(q.1.1, 0), mem_collarDomain_zero q.1.1⟩ := by ext1; simp [hzero']
        rw [hpair1, hpair2]; exact D.ι₁_bdy_eq_ι₂_bdy q.1.1

/-! ### Hausdorffness of the Glued Space -/

omit [I.Boundaryless] [IsManifold I k N] in
private lemma exists_closed_halfCollar {W : Type*} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] [CompactSpace N]
    (c : BoundaryCollar I k N W) :
    ∃ K : Set W, IsClosed K ∧ K ⊆ c.target ∧ Set.range c.bdy ⊆ K ∧
      ∀ w (hw : w ∈ c.target), (c.symmVal ⟨w, hw⟩).2.1 0 ≤ 1 / 2 → w ∈ K := by
  let fK : N × Icc (0 : ℝ) (1 / 2) → W := fun p ↦
    c.val ⟨(p.1, mkHalfClamped p.2.1), by
      change (mkHalfClamped p.2.1).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left p.2.2.1]; linarith [p.2.2.2]⟩
  have hfK : Continuous fK := continuous_subtype_val.comp (c.toDiffeomorph.continuous.comp
    ((continuous_fst.prodMk (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
  refine ⟨Set.range fK, (isCompact_range hfK).isClosed, by rintro _ ⟨p, rfl⟩; exact c.val_mem_target _, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; refine ⟨(a, ⟨0, le_rfl, by norm_num⟩), ?_⟩
    apply congrArg c.val; ext1; refine Prod.ext rfl ?_
    ext i; rw [Subsingleton.elim i 0]; simp [mkHalfClamped_val_zero]
  · intro w hw hle
    have hcol := c.symmVal_mem_collar ⟨w, hw⟩
    have hnn := (c.symmVal ⟨w, hw⟩).2.2
    refine ⟨((c.symmVal ⟨w, hw⟩).1, ⟨(c.symmVal ⟨w, hw⟩).2.1 0, hnn, hle⟩), ?_⟩
    trans c.val ⟨c.symmVal ⟨w, hw⟩, hcol⟩
    · apply congrArg c.val; ext1; refine Prod.ext rfl ?_
      ext i; rw [Subsingleton.elim i 0]; simp [mkHalfClamped_val_zero, max_eq_left hnn]
    · exact c.val_symmVal ⟨w, hw⟩

/-- Gluing two Hausdorff manifolds with boundary along a compact boundary component via smooth
collars yields a Hausdorff space. -/
instance instT2SpaceGluedManifold [CompactSpace N] [T2Space W₁] [T2Space W₂] :
    T2Space D.GluedManifold := by
  have : T2Space (EuclideanHalfSpace 1) := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have : T2Space N := ⟨fun {x y} hxy ↦ by
    have hcont : Continuous D.c₁.bdy := continuous_subtype_val.comp (D.c₁.toDiffeomorph.continuous.comp
      ((continuous_id.prodMk continuous_const).subtype_mk (fun a ↦ mem_collarDomain_zero a)))
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation (mt (fun h ↦ D.c₁.bdy_injective h) hxy)
    exact ⟨D.c₁.bdy ⁻¹' U, D.c₁.bdy ⁻¹' V, hUo.preimage hcont, hVo.preimage hcont, hxU, hyV, hUV.preimage _⟩⟩
  have hsepU₁ : ∀ {a b : W₁}, a ∉ Set.range D.c₁.bdy → b ∉ Set.range D.c₁.bdy → D.ι₁ a ≠ D.ι₁ b →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ D.ι₁ a ∈ U ∧ D.ι₁ b ∈ V ∧ Disjoint U V := fun ha hb hne ↦ by
    obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ := t2_separation (mt (congrArg D.ι₁) hne)
    exact ⟨D.ι₁ '' (U ∩ (Set.range D.c₁.bdy)ᶜ), D.ι₁ '' (V ∩ (Set.range D.c₁.bdy)ᶜ),
      D.isOpen_image_ι₁ (hUo.inter D.hclosed₁.isOpen_compl) inter_subset_right,
      D.isOpen_image_ι₁ (hVo.inter D.hclosed₁.isOpen_compl) inter_subset_right,
      ⟨_, ⟨h1, ha⟩, rfl⟩, ⟨_, ⟨h2, hb⟩, rfl⟩,
      Set.disjoint_left.mpr fun _ ⟨_, ⟨hu, _⟩, h1'⟩ ⟨_, ⟨hv, _⟩, h2'⟩ ↦
        Set.disjoint_left.mp hUV hu (D.ι₁_injective (h1'.trans h2'.symm) ▸ hv)⟩
  have hsepU₂ : ∀ {a b : W₂}, a ∉ Set.range D.c₂.bdy → b ∉ Set.range D.c₂.bdy → D.ι₂ a ≠ D.ι₂ b →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ D.ι₂ a ∈ U ∧ D.ι₂ b ∈ V ∧ Disjoint U V := fun ha hb hne ↦ by
    obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ := t2_separation (mt (congrArg D.ι₂) hne)
    exact ⟨D.ι₂ '' (U ∩ (Set.range D.c₂.bdy)ᶜ), D.ι₂ '' (V ∩ (Set.range D.c₂.bdy)ᶜ),
      D.isOpen_image_ι₂ (hUo.inter D.hclosed₂.isOpen_compl) inter_subset_right,
      D.isOpen_image_ι₂ (hVo.inter D.hclosed₂.isOpen_compl) inter_subset_right,
      ⟨_, ⟨h1, ha⟩, rfl⟩, ⟨_, ⟨h2, hb⟩, rfl⟩,
      Set.disjoint_left.mpr fun _ ⟨_, ⟨hu, _⟩, h1'⟩ ⟨_, ⟨hv, _⟩, h2'⟩ ↦
        Set.disjoint_left.mp hUV hu (D.ι₂_injective (h1'.trans h2'.symm) ▸ hv)⟩
  have hsepSeam : ∀ {z₁ z₂ : D.GluedManifold}, z₁ ∈ D.U_seam → z₂ ∈ D.U_seam → z₁ ≠ z₂ →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ z₁ ∈ U ∧ z₂ ∈ V ∧ Disjoint U V := by
    intro z₁ z₂ h1 h2 hne
    obtain ⟨x₀⟩ := D.nonempty_N_of_mem_U_seam h1
    let e := D.seamHomeo x₀
    have hne' : e z₁ ≠ e z₂ := fun h ↦ hne (by rw [← e.left_inv h1, ← e.left_inv h2, h])
    obtain ⟨U, V, hUo, hVo, hu, hv, hUV⟩ := t2_separation hne'
    exact ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hUo,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hVo,
      ⟨h1, hu⟩, ⟨h2, hv⟩, (hUV.preimage e).mono inter_subset_right inter_subset_right⟩
  have hSo : IsOpen {p : N × EuclideanHalfSpace 1 | 1 / 2 < p.2.1 0 ∧ p.2.1 0 < 3 / 2} :=
    (isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd)).inter
      (isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const)
  have hsepSeamLeft : ∀ (x : N) (w : W₁), w ∉ D.c₁.target →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ D.ι₁ (D.c₁.bdy x) ∈ U ∧ D.ι₁ w ∈ V ∧ Disjoint U V := fun x w hw ↦ by
    obtain ⟨K, hKc, hKsub, hbdyK, hKmem⟩ := exists_closed_halfCollar D.c₁
    let e := D.seamHomeo x
    refine ⟨e.source ∩ e ⁻¹' {p | 1 / 2 < p.2.1 0 ∧ p.2.1 0 < 3 / 2}, D.ι₁ '' Kᶜ,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hSo,
      D.isOpen_image_ι₁ hKc.isOpen_compl (compl_subset_compl.mpr hbdyK),
      ⟨Or.inl ⟨_, D.c₁.bdy_mem_target x, rfl⟩, by
        change 1 / 2 < (D.seamToFun x (D.ι₁ (D.c₁.bdy x))).2.1 0 ∧ (D.seamToFun x (D.ι₁ (D.c₁.bdy x))).2.1 0 < 3 / 2
        simp only [seamToFun, liftMap_ι₁, D.c₁.bdy_mem_target x, ↓reduceDIte, D.c₁.symmVal_bdy]
        have h1 : (mkHalfClamped (1 - (0 : EuclideanHalfSpace 1).1 0)).1 0 = 1 := by simp [mkHalfClamped_val_zero]
        rw [h1]; norm_num⟩,
      ⟨w, fun h ↦ hw (hKsub h), rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨hU₁, hU₂⟩ ⟨w', hw'K, rfl⟩
    have hw't : w' ∈ D.c₁.target := D.preimage_ι₁_U_seam ▸ hU₁
    have hlt : 1 / 2 < (D.seamToFun x (D.ι₁ w')).2.1 0 := hU₂.1
    simp only [seamToFun, liftMap_ι₁, hw't, ↓reduceDIte] at hlt
    rw [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (D.c₁.symmVal_mem_collar ⟨w', hw't⟩).le)] at hlt
    exact hw'K (hKmem w' hw't (by linarith))
  have hsepSeamRight : ∀ (x : N) (w : W₂), w ∉ D.c₂.target →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ D.ι₂ (D.c₂.bdy x) ∈ U ∧ D.ι₂ w ∈ V ∧ Disjoint U V := fun x w hw ↦ by
    obtain ⟨K, hKc, hKsub, hbdyK, hKmem⟩ := exists_closed_halfCollar D.c₂
    let e := D.seamHomeo x
    refine ⟨e.source ∩ e ⁻¹' {p | 1 / 2 < p.2.1 0 ∧ p.2.1 0 < 3 / 2}, D.ι₂ '' Kᶜ,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hSo,
      D.isOpen_image_ι₂ hKc.isOpen_compl (compl_subset_compl.mpr hbdyK),
      ⟨Or.inr ⟨_, D.c₂.bdy_mem_target x, rfl⟩, by
        change 1 / 2 < (D.seamToFun x (D.ι₂ (D.c₂.bdy x))).2.1 0 ∧ (D.seamToFun x (D.ι₂ (D.c₂.bdy x))).2.1 0 < 3 / 2
        simp only [seamToFun, liftMap_ι₂, D.c₂.bdy_mem_target x, ↓reduceDIte, D.c₂.symmVal_bdy]
        have h1 : (mkHalfClamped (1 + (0 : EuclideanHalfSpace 1).1 0)).1 0 = 1 := by simp [mkHalfClamped_val_zero]
        rw [h1]; norm_num⟩,
      ⟨w, fun h ↦ hw (hKsub h), rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨hU₁, hU₂⟩ ⟨w', hw'K, rfl⟩
    have hw't : w' ∈ D.c₂.target := D.preimage_ι₂_U_seam ▸ hU₁
    have hlt : (D.seamToFun x (D.ι₂ w')).2.1 0 < 3 / 2 := hU₂.2
    simp only [seamToFun, liftMap_ι₂, hw't, ↓reduceDIte] at hlt
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [(D.c₂.symmVal ⟨w', hw't⟩).2.2] :
      (0 : ℝ) ≤ 1 + (D.c₂.symmVal ⟨w', hw't⟩).2.1 0)] at hlt
    exact hw'K (hKmem w' hw't (by linarith))
  have hpart : ∀ z : D.GluedManifold, (∃ x, z = D.ι₁ (D.c₁.bdy x)) ∨ z ∈ D.U₁ ∨ z ∈ D.U₂ := fun z ↦
    Quotient.inductionOn' z fun
      | .inl w => by by_cases h : w ∈ Set.range D.c₁.bdy
                     · rcases h with ⟨x, rfl⟩; exact Or.inl ⟨x, rfl⟩
                     · exact Or.inr (Or.inl ⟨w, h, rfl⟩)
      | .inr w => by by_cases h : w ∈ Set.range D.c₂.bdy
                     · rcases h with ⟨x, rfl⟩; exact Or.inl ⟨x, (D.ι₁_bdy_eq_ι₂_bdy x).symm⟩
                     · exact Or.inr (Or.inr ⟨w, h, rfl⟩)
  refine ⟨fun {z₁ z₂} hne ↦ ?_⟩
  rcases hpart z₁ with ⟨x₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;>
    rcases hpart z₂ with ⟨x₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩
  · exact hsepSeam (Or.inl ⟨_, D.c₁.bdy_mem_target x₁, rfl⟩) (Or.inl ⟨_, D.c₁.bdy_mem_target x₂, rfl⟩) hne
  · by_cases ht : w₂ ∈ D.c₁.target
    · exact hsepSeam (Or.inl ⟨_, D.c₁.bdy_mem_target x₁, rfl⟩) (Or.inl ⟨w₂, ht, rfl⟩) hne
    · exact hsepSeamLeft x₁ w₂ ht
  · rw [D.ι₁_bdy_eq_ι₂_bdy x₁] at hne ⊢
    by_cases ht : w₂ ∈ D.c₂.target
    · exact hsepSeam (Or.inr ⟨_, D.c₂.bdy_mem_target x₁, rfl⟩) (Or.inr ⟨w₂, ht, rfl⟩) hne
    · exact hsepSeamRight x₁ w₂ ht
  · by_cases ht : w₁ ∈ D.c₁.target
    · exact hsepSeam (Or.inl ⟨w₁, ht, rfl⟩) (Or.inl ⟨_, D.c₁.bdy_mem_target x₂, rfl⟩) hne
    · obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ := hsepSeamLeft x₂ w₁ ht; exact ⟨V, U, hVo, hUo, h2, h1, hUV.symm⟩
  · exact hsepU₁ hw₁ hw₂ hne
  · exact ⟨D.U₁, D.U₂, D.isOpen_U₁, D.isOpen_U₂, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩, D.disjoint_U₁_U₂⟩
  · rw [D.ι₁_bdy_eq_ι₂_bdy x₂] at hne ⊢
    by_cases ht : w₁ ∈ D.c₂.target
    · exact hsepSeam (Or.inr ⟨w₁, ht, rfl⟩) (Or.inr ⟨_, D.c₂.bdy_mem_target x₂, rfl⟩) hne
    · obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ := hsepSeamRight x₂ w₁ ht; exact ⟨V, U, hVo, hUo, h2, h1, hUV.symm⟩
  · exact ⟨D.U₂, D.U₁, D.isOpen_U₂, D.isOpen_U₁, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩, D.disjoint_U₁_U₂.symm⟩
  · exact hsepU₂ hw₁ hw₂ hne

end GluingData

end SymmetryPhysics.Topology.GeometricBordism
