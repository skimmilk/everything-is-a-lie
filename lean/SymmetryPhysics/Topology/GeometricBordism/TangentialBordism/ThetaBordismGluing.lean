/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismEquiv

/-!
# Open-Overlap Manifold Gluing and Collar Pushing Helpers

Constructs:
1. `OpenGlueData m M₁ M₂`: smooth boundaryless `𝓡 m`-manifold structure on the quotient
   `(M₁ ⊕ M₂) / (x ~ φ x)` obtained by gluing two boundaryless smooth `m`-manifolds along a `C^∞`
   diffeomorphism `φ : O₁ ≃ₘ^∞ O₂` between open subsets, together with smoothness, immersion, and
   `normalSubspace` transfer across the open embeddings `ι₁, ι₂`.
2. `pushShiftedCollar`: restricts and shifts a smooth open collar `M × (a, b) ≃ₘ^∞ Oold` into an
   open subset `U' ⊆ U` and pushes it along an open smooth embedding `ι : U' → V`.
-/

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Open-Overlap Gluing of Smooth Boundaryless Manifolds -/

section OpenGluing

/-- Open-overlap gluing data for two boundaryless smooth `m`-manifolds `M₁` and `M₂` glued along a
`C^∞` diffeomorphism `φ : O₁ ≃ₘ^∞ O₂` between open subsets. -/
structure OpenGlueData (m : ℕ) (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂]
    [IsManifold (𝓡 m) ∞ M₁] [IsManifold (𝓡 m) ∞ M₂] where
  O₁ : TopologicalSpace.Opens M₁
  O₂ : TopologicalSpace.Opens M₂
  φ : Diffeomorph (𝓡 m) (𝓡 m) O₁ O₂ ∞

namespace OpenGlueData

variable {m : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂]
  [IsManifold (𝓡 m) ∞ M₁] [IsManifold (𝓡 m) ∞ M₂] (G : OpenGlueData m M₁ M₂)

def rel : M₁ ⊕ M₂ → M₁ ⊕ M₂ → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => ∃ hx : x ∈ G.O₁, (G.φ ⟨x, hx⟩).1 = y
  | .inr y, .inl x => ∃ hx : x ∈ G.O₁, (G.φ ⟨x, hx⟩).1 = y

def setoid : Setoid (M₁ ⊕ M₂) where
  r := G.rel
  iseqv :=
    ⟨fun x => by cases x <;> rfl,
     fun {x y} h => by cases x <;> cases y <;> first | exact h.symm | exact h,
     fun {x y z} h1 h2 => by
       cases x <;> cases y <;> cases z
       · exact h1.trans h2
       · exact h1 ▸ h2
       · rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
         exact congrArg Subtype.val (G.φ.injective (Subtype.ext (h1.trans h2.symm)))
       · exact h2 ▸ h1
       · exact h2 ▸ h1
       · rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
         exact h1.symm.trans h2
       · exact h1 ▸ h2
       · exact h1.trans h2⟩

def Space : Type _ := Quotient G.setoid

instance : TopologicalSpace G.Space := inferInstanceAs (TopologicalSpace (Quotient G.setoid))

def ι₁ : M₁ → G.Space := fun x => Quotient.mk G.setoid (.inl x)
def ι₂ : M₂ → G.Space := fun y => Quotient.mk G.setoid (.inr y)

lemma ι₁_injective : Injective G.ι₁ := fun _ _ h => Quotient.exact h
lemma ι₂_injective : Injective G.ι₂ := fun _ _ h => Quotient.exact h
lemma continuous_ι₁ : Continuous G.ι₁ := continuous_quotient_mk'.comp continuous_inl
lemma continuous_ι₂ : Continuous G.ι₂ := continuous_quotient_mk'.comp continuous_inr

lemma ι₁_eq_ι₂_iff (x : M₁) (y : M₂) : G.ι₁ x = G.ι₂ y ↔ ∃ hx : x ∈ G.O₁, (G.φ ⟨x, hx⟩).1 = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := G.setoid) h⟩

lemma isOpen_image_ι₁ {V : Set M₁} (hV : IsOpen V) : IsOpen (G.ι₁ '' V) := by
  change IsOpen (Quotient.mk G.setoid ⁻¹' (G.ι₁ '' V))
  rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · have h1 : Sum.inl ⁻¹' (Quotient.mk G.setoid ⁻¹' (G.ι₁ '' V)) = V := by
      ext x; exact ⟨fun ⟨x', hx', h⟩ => G.ι₁_injective h ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩
    rw [h1]; exact hV
  · have h2 : Sum.inr ⁻¹' (Quotient.mk G.setoid ⁻¹' (G.ι₁ '' V)) =
        Subtype.val '' ((fun q : G.O₂ => (G.φ.symm q).1) ⁻¹' V) := by
      ext y; constructor
      · rintro ⟨x, hxV, hxy⟩
        obtain ⟨hxO, hφx⟩ := (G.ι₁_eq_ι₂_iff x y).mp hxy
        refine ⟨⟨y, hφx ▸ (G.φ ⟨x, hxO⟩).2⟩, ?_, rfl⟩
        have hsym : G.φ.symm ⟨y, hφx ▸ (G.φ ⟨x, hxO⟩).2⟩ = ⟨x, hxO⟩ :=
          G.φ.injective (by
            change G.φ (G.φ.symm ⟨y, hφx ▸ (G.φ ⟨x, hxO⟩).2⟩) = G.φ ⟨x, hxO⟩
            rw [G.φ.apply_symm_apply]; exact Subtype.ext hφx.symm)
        simpa [hsym] using hxV
      · rintro ⟨q, hqV, rfl⟩
        exact ⟨(G.φ.symm q).1, hqV,
          (G.ι₁_eq_ι₂_iff _ _).mpr ⟨(G.φ.symm q).2, congrArg Subtype.val (G.φ.apply_symm_apply q)⟩⟩
    rw [h2]
    exact G.O₂.isOpen.isOpenMap_subtype_val _ (hV.preimage (continuous_subtype_val.comp G.φ.symm.continuous))

lemma isOpen_image_ι₂ {V : Set M₂} (hV : IsOpen V) : IsOpen (G.ι₂ '' V) := by
  change IsOpen (Quotient.mk G.setoid ⁻¹' (G.ι₂ '' V))
  rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · have h1 : Sum.inl ⁻¹' (Quotient.mk G.setoid ⁻¹' (G.ι₂ '' V)) =
        Subtype.val '' ((fun p : G.O₁ => (G.φ p).1) ⁻¹' V) := by
      ext x; constructor
      · rintro ⟨y, hyV, hyx⟩
        obtain ⟨hxO, hφx⟩ := (G.ι₁_eq_ι₂_iff x y).mp hyx.symm
        exact ⟨⟨x, hxO⟩, show (G.φ ⟨x, hxO⟩).1 ∈ V from hφx.symm ▸ hyV, rfl⟩
      · rintro ⟨p, hpV, rfl⟩
        exact ⟨(G.φ p).1, hpV, ((G.ι₁_eq_ι₂_iff p.1 (G.φ p).1).mpr ⟨p.2, rfl⟩).symm⟩
    rw [h1]
    exact G.O₁.isOpen.isOpenMap_subtype_val _ (hV.preimage (continuous_subtype_val.comp G.φ.continuous))
  · have h2 : Sum.inr ⁻¹' (Quotient.mk G.setoid ⁻¹' (G.ι₂ '' V)) = V := by
      ext y; exact ⟨fun ⟨y', hy', h⟩ => G.ι₂_injective h ▸ hy', fun hy => ⟨y, hy, rfl⟩⟩
    rw [h2]; exact hV

lemma isOpenEmbedding_ι₁ : Topology.IsOpenEmbedding G.ι₁ :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap G.continuous_ι₁ G.ι₁_injective
    fun _ hV => G.isOpen_image_ι₁ hV

lemma isOpenEmbedding_ι₂ : Topology.IsOpenEmbedding G.ι₂ :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap G.continuous_ι₂ G.ι₂_injective
    fun _ hV => G.isOpen_image_ι₂ hV

def embed₁ (x₀ : M₁) : OpenPartialHomeomorph M₁ G.Space :=
  letI : Nonempty M₁ := ⟨x₀⟩
  G.isOpenEmbedding_ι₁.toOpenPartialHomeomorph G.ι₁

def embed₂ (y₀ : M₂) : OpenPartialHomeomorph M₂ G.Space :=
  letI : Nonempty M₂ := ⟨y₀⟩
  G.isOpenEmbedding_ι₂.toOpenPartialHomeomorph G.ι₂

lemma embed₁_apply (x₀ x : M₁) : G.embed₁ x₀ x = G.ι₁ x := rfl
lemma embed₂_apply (y₀ y : M₂) : G.embed₂ y₀ y = G.ι₂ y := rfl
lemma embed₁_source (x₀ : M₁) : (G.embed₁ x₀).source = univ := rfl
lemma embed₂_source (y₀ : M₂) : (G.embed₂ y₀).source = univ := rfl
lemma embed₁_target (x₀ : M₁) : (G.embed₁ x₀).target = range G.ι₁ := by
  let _ : Nonempty M₁ := ⟨x₀⟩; exact G.isOpenEmbedding_ι₁.toOpenPartialHomeomorph_target G.ι₁
lemma embed₂_target (y₀ : M₂) : (G.embed₂ y₀).target = range G.ι₂ := by
  let _ : Nonempty M₂ := ⟨y₀⟩; exact G.isOpenEmbedding_ι₂.toOpenPartialHomeomorph_target G.ι₂

lemma embed₁_symm_ι₁ (x₀ x : M₁) : (G.embed₁ x₀).symm (G.ι₁ x) = x :=
  (G.embed₁ x₀).left_inv (by rw [embed₁_source]; trivial)

lemma embed₂_symm_ι₂ (y₀ y : M₂) : (G.embed₂ y₀).symm (G.ι₂ y) = y :=
  (G.embed₂ y₀).left_inv (by rw [embed₂_source]; trivial)

def leftChart (x₀ : M₁) (c : OpenPartialHomeomorph M₁ (EuclideanSpace ℝ (Fin m))) :
    OpenPartialHomeomorph G.Space (EuclideanSpace ℝ (Fin m)) :=
  (G.embed₁ x₀).symm.trans c

def rightChart (y₀ : M₂) (c : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin m))) :
    OpenPartialHomeomorph G.Space (EuclideanSpace ℝ (Fin m)) :=
  (G.embed₂ y₀).symm.trans c

def gluedAtlas : Set (OpenPartialHomeomorph G.Space (EuclideanSpace ℝ (Fin m))) :=
  {ψ | ∃ x₀ : M₁, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin m)) M₁, ψ = G.leftChart x₀ c} ∪
  {ψ | ∃ y₀ : M₂, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin m)) M₂, ψ = G.rightChart y₀ c}

instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin m)) G.Space where
  atlas := G.gluedAtlas
  chartAt z :=
    if h1 : ∃ x : M₁, G.ι₁ x = z then G.leftChart h1.choose (chartAt _ h1.choose)
    else
      have h2 : ∃ y : M₂, G.ι₂ y = z := by
        rcases Quotient.exists_rep z with ⟨x | y, rfl⟩
        · exact absurd ⟨x, rfl⟩ h1
        · exact ⟨y, rfl⟩
      G.rightChart h2.choose (chartAt _ h2.choose)
  mem_chart_source z := by
    by_cases h1 : ∃ x : M₁, G.ι₁ x = z
    · simp only [h1, ↓reduceDIte, leftChart, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, embed₁_target, mem_inter_iff, mem_preimage]
      refine ⟨⟨h1.choose, h1.choose_spec⟩, ?_⟩
      have heq : (G.embed₁ h1.choose).symm z = h1.choose :=
        (congrArg (G.embed₁ h1.choose).symm h1.choose_spec.symm).trans (G.embed₁_symm_ι₁ _ _)
      rw [heq]; exact mem_chart_source _ _
    · simp only [h1, ↓reduceDIte, rightChart, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, embed₂_target, mem_inter_iff, mem_preimage]
      have h2 : ∃ y : M₂, G.ι₂ y = z := by
        rcases Quotient.exists_rep z with ⟨x | y, rfl⟩
        · exact absurd ⟨x, rfl⟩ h1
        · exact ⟨y, rfl⟩
      refine ⟨⟨h2.choose, h2.choose_spec⟩, ?_⟩
      have heq : (G.embed₂ h2.choose).symm z = h2.choose :=
        (congrArg (G.embed₂ h2.choose).symm h2.choose_spec.symm).trans (G.embed₂_symm_ι₂ _ _)
      rw [heq]; exact mem_chart_source _ _
  chart_mem_atlas z := by
    by_cases h1 : ∃ x : M₁, G.ι₁ x = z
    · simp only [h1, ↓reduceDIte]; exact Or.inl ⟨_, _, chart_mem_atlas _ _, rfl⟩
    · simp only [h1, ↓reduceDIte]; exact Or.inr ⟨_, _, chart_mem_atlas _ _, rfl⟩

/-- Smoothness of a chart transition across a diffeomorphism `ψ : Oa ≃ₘ^∞ Ob`. -/
private lemma crossChart_contDiffAt {Ma Mb : Type*} [TopologicalSpace Ma] [TopologicalSpace Mb]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Ma] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mb]
    [IsManifold (𝓡 m) ∞ Ma] [IsManifold (𝓡 m) ∞ Mb]
    {Oa : TopologicalSpace.Opens Ma} {Ob : TopologicalSpace.Opens Mb}
    (ψ : Diffeomorph (𝓡 m) (𝓡 m) Oa Ob ∞)
    {c₁ : OpenPartialHomeomorph Ma (EuclideanSpace ℝ (Fin m))}
    {c₂ : OpenPartialHomeomorph Mb (EuclideanSpace ℝ (Fin m))}
    (hc₁ : c₁ ∈ atlas (EuclideanSpace ℝ (Fin m)) Ma) (hc₂ : c₂ ∈ atlas (EuclideanSpace ℝ (Fin m)) Mb)
    {v : EuclideanSpace ℝ (Fin m)} (hv1 : v ∈ c₁.target) (hxO : c₁.symm v ∈ Oa)
    (hyc₂ : (ψ ⟨c₁.symm v, hxO⟩).1 ∈ c₂.source) :
    ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun w : EuclideanSpace ℝ (Fin m) =>
      c₂ (ψ (if h : c₁.symm w ∈ Oa then ⟨c₁.symm w, h⟩ else ⟨c₁.symm v, hxO⟩)).1) v := by
  let g : EuclideanSpace ℝ (Fin m) → Oa := fun w => if h : c₁.symm w ∈ Oa then ⟨c₁.symm w, h⟩ else ⟨c₁.symm v, hxO⟩
  have hopen : IsOpen (c₁.target ∩ c₁.symm ⁻¹' Oa.carrier) :=
    c₁.continuousOn_invFun.isOpen_inter_preimage c₁.open_target Oa.isOpen
  have hc1s : ContMDiffAt (𝓡 m) (𝓡 m) ∞ c₁.symm v :=
    (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas hc₁)).contMDiffAt
      (c₁.open_target.mem_nhds hv1)
  have hsub : ContMDiffAt (𝓡 m) (𝓡 m) ∞ g v :=
    contMDiffAt_opens_mk (U := Oa) (f := g) <| hc1s.congr_of_eventuallyEq
      (Filter.Eventually.mono (hopen.mem_nhds ⟨hv1, hxO⟩) fun w hw => by
        change (if h : c₁.symm w ∈ Oa then (⟨c₁.symm w, h⟩ : Oa) else ⟨c₁.symm v, hxO⟩).1 = c₁.symm w
        rw [dif_pos (show c₁.symm w ∈ Oa from hw.2)])
  have hpt : g v = ⟨c₁.symm v, hxO⟩ := dif_pos hxO
  have hc2a : ContMDiffAt (𝓡 m) (𝓡 m) ∞ c₂ (ψ (g v)).1 := by
    rw [hpt]
    exact (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas hc₂)).contMDiffAt
      (c₂.open_source.mem_nhds hyc₂)
  have hmid : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun p : Oa => (ψ p).1) (g v) :=
    ((contMDiff_subtype_val (I := 𝓡 m) (n := ∞) (U := Ob)).comp ψ.contMDiff) (g v)
  exact hc2a.comp v (hmid.comp v hsub)

instance instIsManifold : IsManifold (𝓡 m) ∞ G.Space := by
  apply isManifold_of_contDiffOn
  rintro _ _ (⟨x₁, c₁, hc₁, rfl⟩ | ⟨y₁, c₁, hc₁, rfl⟩) (⟨x₂, c₂, hc₂, rfl⟩ | ⟨y₂, c₂, hc₂, rfl⟩)
  · have htr := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 m)) hc₁ hc₂).1
    have htr' : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
      simpa [contDiffPregroupoid, ModelWithCorners.range_eq_univ] using htr
    refine (htr'.mono fun v hv => ?_).congr fun v _ => ?_
    · refine ⟨hv.1.1.1, ?_⟩
      have h2 := hv.1.2.2
      change (G.embed₁ x₂).symm (G.ι₁ (c₁.symm v)) ∈ c₂.source at h2
      rw [G.embed₁_symm_ι₁] at h2; exact h2
    · simp [leftChart, embed₁_apply, G.embed₁_symm_ι₁]
  · intro v hv
    have hv1 : v ∈ c₁.target := hv.1.1.1
    have hmem : G.ι₁ (c₁.symm v) ∈ (G.rightChart y₂ c₂).source := hv.1.2
    obtain ⟨y, _, hy⟩ := hmem.1
    obtain ⟨hxO, hφx⟩ := (G.ι₁_eq_ι₂_iff (c₁.symm v) y).mp hy.symm
    have hyc₂ : (G.φ ⟨c₁.symm v, hxO⟩).1 ∈ c₂.source := by
      rw [hφx]; have h2 := hmem.2
      change (G.embed₂ y₂).symm (G.ι₁ (c₁.symm v)) ∈ c₂.source at h2
      rw [← hy, G.embed₂_symm_ι₂] at h2; exact h2
    have hopen : IsOpen (c₁.target ∩ c₁.symm ⁻¹' G.O₁.carrier) :=
      c₁.continuousOn_invFun.isOpen_inter_preimage c₁.open_target G.O₁.isOpen
    have hφc := crossChart_contDiffAt G.φ hc₁ hc₂ hv1 hxO hyc₂
    refine ((contMDiffAt_iff_contDiffAt.mp hφc).contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hv1, hxO⟩)] with w hw
      have h1 : G.ι₁ (c₁.symm w) = G.ι₂ (G.φ ⟨c₁.symm w, hw.2⟩).1 := (G.ι₁_eq_ι₂_iff _ _).mpr ⟨hw.2, rfl⟩
      have hwO : c₁.symm w ∈ G.O₁ := hw.2
      change c₂ ((G.embed₂ y₂).symm (G.ι₁ (c₁.symm w))) =
        c₂ (G.φ (if h : c₁.symm w ∈ G.O₁ then ⟨c₁.symm w, h⟩ else ⟨c₁.symm v, hxO⟩)).1
      rw [h1, G.embed₂_symm_ι₂, dif_pos hwO]
    · have h1 : G.ι₁ (c₁.symm v) = G.ι₂ (G.φ ⟨c₁.symm v, hxO⟩).1 := (G.ι₁_eq_ι₂_iff _ _).mpr ⟨hxO, rfl⟩
      change c₂ ((G.embed₂ y₂).symm (G.ι₁ (c₁.symm v))) =
        c₂ (G.φ (if h : c₁.symm v ∈ G.O₁ then ⟨c₁.symm v, h⟩ else ⟨c₁.symm v, hxO⟩)).1
      rw [h1, G.embed₂_symm_ι₂, dif_pos hxO]
  · intro v hv
    have hv1 : v ∈ c₁.target := hv.1.1.1
    have hmem : G.ι₂ (c₁.symm v) ∈ (G.leftChart x₂ c₂).source := hv.1.2
    obtain ⟨x, _, hx⟩ := hmem.1
    obtain ⟨hxO, hφx⟩ := (G.ι₁_eq_ι₂_iff x (c₁.symm v)).mp hx
    have hyO : c₁.symm v ∈ G.O₂ := hφx ▸ (G.φ ⟨x, hxO⟩).2
    have hsym_eq : (G.φ.symm ⟨c₁.symm v, hyO⟩).1 = x :=
      congrArg Subtype.val (G.φ.injective (by
        change G.φ (G.φ.symm ⟨c₁.symm v, hyO⟩) = G.φ ⟨x, hxO⟩
        rw [G.φ.apply_symm_apply]; exact Subtype.ext hφx.symm))
    have hxc₂ : (G.φ.symm ⟨c₁.symm v, hyO⟩).1 ∈ c₂.source := by
      rw [hsym_eq]; have h2 := hmem.2
      change (G.embed₁ x₂).symm (G.ι₂ (c₁.symm v)) ∈ c₂.source at h2
      rw [← hx, G.embed₁_symm_ι₁] at h2; exact h2
    have hopen : IsOpen (c₁.target ∩ c₁.symm ⁻¹' G.O₂.carrier) :=
      c₁.continuousOn_invFun.isOpen_inter_preimage c₁.open_target G.O₂.isOpen
    have hφc := crossChart_contDiffAt G.φ.symm hc₁ hc₂ hv1 hyO hxc₂
    refine ((contMDiffAt_iff_contDiffAt.mp hφc).contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hv1, hyO⟩)] with w hw
      have h1 : G.ι₂ (c₁.symm w) = G.ι₁ (G.φ.symm ⟨c₁.symm w, hw.2⟩).1 :=
        ((G.ι₁_eq_ι₂_iff _ _).mpr ⟨(G.φ.symm ⟨c₁.symm w, hw.2⟩).2, congrArg Subtype.val (G.φ.apply_symm_apply _)⟩).symm
      have hwO : c₁.symm w ∈ G.O₂ := hw.2
      change c₂ ((G.embed₁ x₂).symm (G.ι₂ (c₁.symm w))) =
        c₂ (G.φ.symm (if h : c₁.symm w ∈ G.O₂ then ⟨c₁.symm w, h⟩ else ⟨c₁.symm v, hyO⟩)).1
      rw [h1, G.embed₁_symm_ι₁, dif_pos hwO]
    · have h1 : G.ι₂ (c₁.symm v) = G.ι₁ (G.φ.symm ⟨c₁.symm v, hyO⟩).1 :=
        ((G.ι₁_eq_ι₂_iff _ _).mpr ⟨(G.φ.symm ⟨c₁.symm v, hyO⟩).2, congrArg Subtype.val (G.φ.apply_symm_apply _)⟩).symm
      change c₂ ((G.embed₁ x₂).symm (G.ι₂ (c₁.symm v))) =
        c₂ (G.φ.symm (if h : c₁.symm v ∈ G.O₂ then ⟨c₁.symm v, h⟩ else ⟨c₁.symm v, hyO⟩)).1
      rw [h1, G.embed₁_symm_ι₁, dif_pos hyO]
  · have htr := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 m)) hc₁ hc₂).1
    have htr' : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
      simpa [contDiffPregroupoid, ModelWithCorners.range_eq_univ] using htr
    refine (htr'.mono fun v hv => ?_).congr fun v _ => ?_
    · refine ⟨hv.1.1.1, ?_⟩
      have h2 := hv.1.2.2
      change (G.embed₂ y₂).symm (G.ι₂ (c₁.symm v)) ∈ c₂.source at h2
      rw [G.embed₂_symm_ι₂] at h2; exact h2
    · simp [rightChart, embed₂_apply, G.embed₂_symm_ι₂]

lemma contMDiff_ι₁ : ContMDiff (𝓡 m) (𝓡 m) ∞ G.ι₁ := fun x => by
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hc : G.leftChart x c ∈ atlas (EuclideanSpace ℝ (Fin m)) G.Space := Or.inl ⟨x, c, chart_mem_atlas _ x, rfl⟩
  have htgt : c x ∈ (G.leftChart x c).target :=
    ⟨c.map_source (mem_chart_source _ x), by change c.symm (c x) ∈ (G.embed₁ x).source; rw [embed₁_source]; trivial⟩
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas hc)).contMDiffAt
    ((G.leftChart x c).open_target.mem_nhds htgt)
  have h2 := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))).contMDiffAt
    (c.open_source.mem_nhds (mem_chart_source _ x))
  exact (h1.comp x h2).congr_of_eventuallyEq (Filter.Eventually.mono (c.open_source.mem_nhds (mem_chart_source _ x))
    fun w hw => by simp [leftChart, c.left_inv hw, embed₁_apply])

lemma contMDiff_ι₂ : ContMDiff (𝓡 m) (𝓡 m) ∞ G.ι₂ := fun y => by
  let c := chartAt (EuclideanSpace ℝ (Fin m)) y
  have hc : G.rightChart y c ∈ atlas (EuclideanSpace ℝ (Fin m)) G.Space := Or.inr ⟨y, c, chart_mem_atlas _ y, rfl⟩
  have htgt : c y ∈ (G.rightChart y c).target :=
    ⟨c.map_source (mem_chart_source _ y), by change c.symm (c y) ∈ (G.embed₂ y).source; rw [embed₂_source]; trivial⟩
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas hc)).contMDiffAt
    ((G.rightChart y c).open_target.mem_nhds htgt)
  have h2 := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ y))).contMDiffAt
    (c.open_source.mem_nhds (mem_chart_source _ y))
  exact (h1.comp y h2).congr_of_eventuallyEq (Filter.Eventually.mono (c.open_source.mem_nhds (mem_chart_source _ y))
    fun w hw => by simp [rightChart, c.left_inv hw, embed₂_apply])

lemma contMDiffAt_embed₁_symm (x₀ x : M₁) : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (G.embed₁ x₀).symm (G.ι₁ x) := by
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hc : G.leftChart x₀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) G.Space := Or.inl ⟨x₀, c, chart_mem_atlas _ x, rfl⟩
  have hsrc : G.ι₁ x ∈ (G.leftChart x₀ c).source :=
    ⟨⟨x, mem_univ x, rfl⟩, by change (G.embed₁ x₀).symm (G.ι₁ x) ∈ c.source; rw [G.embed₁_symm_ι₁]; exact mem_chart_source _ x⟩
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) (chart_mem_atlas _ x))).contMDiffAt
    (c.open_target.mem_nhds (c.map_source (mem_chart_source _ x)))
  have h2 := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) hc)).contMDiffAt ((G.leftChart x₀ c).open_source.mem_nhds hsrc)
  have hpt : G.leftChart x₀ c (G.ι₁ x) = c x := by simp [leftChart, G.embed₁_symm_ι₁]
  exact ((hpt ▸ h1).comp (G.ι₁ x) h2).congr_of_eventuallyEq
    (Filter.Eventually.mono ((G.leftChart x₀ c).open_source.mem_nhds hsrc) fun z hz => by
      change (G.embed₁ x₀).symm z = c.symm (c ((G.embed₁ x₀).symm z)); exact (c.left_inv hz.2).symm)

lemma contMDiffAt_embed₂_symm (y₀ y : M₂) : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (G.embed₂ y₀).symm (G.ι₂ y) := by
  let c := chartAt (EuclideanSpace ℝ (Fin m)) y
  have hc : G.rightChart y₀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) G.Space := Or.inr ⟨y₀, c, chart_mem_atlas _ y, rfl⟩
  have hsrc : G.ι₂ y ∈ (G.rightChart y₀ c).source :=
    ⟨⟨y, mem_univ y, rfl⟩, by change (G.embed₂ y₀).symm (G.ι₂ y) ∈ c.source; rw [G.embed₂_symm_ι₂]; exact mem_chart_source _ y⟩
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) (chart_mem_atlas _ y))).contMDiffAt
    (c.open_target.mem_nhds (c.map_source (mem_chart_source _ y)))
  have h2 := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) hc)).contMDiffAt ((G.rightChart y₀ c).open_source.mem_nhds hsrc)
  have hpt : G.rightChart y₀ c (G.ι₂ y) = c y := by simp [rightChart, G.embed₂_symm_ι₂]
  exact ((hpt ▸ h1).comp (G.ι₂ y) h2).congr_of_eventuallyEq
    (Filter.Eventually.mono ((G.rightChart y₀ c).open_source.mem_nhds hsrc) fun z hz => by
      change (G.embed₂ y₀).symm z = c.symm (c ((G.embed₂ y₀).symm z)); exact (c.left_inv hz.2).symm)

def liftMap {Y : Type*} (f₁ : M₁ → Y) (f₂ : M₂ → Y)
    (hcompat : ∀ p : G.O₁, f₁ p.1 = f₂ (G.φ p).1) : G.Space → Y :=
  Quotient.lift (Sum.elim f₁ f₂) fun
    | .inl _, .inl _, h => congrArg f₁ h
    | .inr _, .inr _, h => congrArg f₂ h
    | .inl x, .inr _, ⟨hx, hφ⟩ => (hcompat ⟨x, hx⟩).trans (congrArg f₂ hφ)
    | .inr _, .inl x, ⟨hx, hφ⟩ => ((hcompat ⟨x, hx⟩).trans (congrArg f₂ hφ)).symm

lemma continuous_liftMap {Y : Type*} [TopologicalSpace Y] (f₁ : M₁ → Y) (f₂ : M₂ → Y)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hcompat : ∀ p : G.O₁, f₁ p.1 = f₂ (G.φ p).1) :
    Continuous (G.liftMap f₁ f₂ hcompat) :=
  (hf₁.sumElim hf₂).quotient_lift _

/-- Transfer `ContMDiffAt`, immersion, and `normalSubspace` along an open smooth embedding. -/
private lemma contMDiffAt_imm_normal_of_openEmbed {M Z : Type*} {D : ℕ}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
    {ι : M → Z} {invι : Z → M} {g : Z → EuclideanSpace ℝ (Fin D)} {f : M → EuclideanSpace ℝ (Fin D)}
    (x : M) (hι_open : IsOpen (range ι)) (hι_cd : ContMDiff (𝓡 m) (𝓡 m) ∞ ι)
    (hinv_cd : ContMDiffAt (𝓡 m) (𝓡 m) ∞ invι (ι x))
    (hleft : ∀ w, invι (ι w) = w) (hcomp_eq : ∀ w, g (ι w) = f w)
    (hf : ContMDiffAt (𝓡 m) (𝓡 D) ∞ f x) (himm : Injective (mfderiv (𝓡 m) (𝓡 D) f x)) :
    ContMDiffAt (𝓡 m) (𝓡 D) ∞ g (ι x) ∧
    Injective (mfderiv (𝓡 m) (𝓡 D) g (ι x)) ∧
    normalSubspace m g (ι x) = normalSubspace m f x := by
  have hev : g =ᶠ[𝓝 (ι x)] f ∘ invι :=
    Filter.Eventually.mono (hι_open.mem_nhds ⟨x, rfl⟩) fun z ⟨w, hw⟩ => by
      subst hw; change g (ι w) = f (invι (ι w)); rw [hleft, hcomp_eq]
  have hcd : ContMDiffAt (𝓡 m) (𝓡 D) ∞ g (ι x) :=
    ((hleft x).symm ▸ hf).comp (ι x) hinv_cd |>.congr_of_eventuallyEq hev
  have hcomp := mfderiv_comp x (hcd.mdifferentiableAt (by simp)) ((hι_cd x).mdifferentiableAt (by simp))
  have hbij : Bijective (mfderiv (𝓡 m) (𝓡 m) ι x) := by
    have h1 := mfderiv_comp x (hinv_cd.mdifferentiableAt (by simp)) ((hι_cd x).mdifferentiableAt (by simp))
    rw [show invι ∘ ι = id from funext hleft, mfderiv_id] at h1
    have h2 := mfderiv_comp (ι x) ((hleft x).symm ▸ (hι_cd x).mdifferentiableAt (by simp))
      (hinv_cd.mdifferentiableAt (by simp))
    have heq2 : (ι ∘ invι) =ᶠ[𝓝 (ι x)] id :=
      Filter.Eventually.mono (hι_open.mem_nhds ⟨x, rfl⟩) fun z ⟨w, hw⟩ => by subst hw; simp [hleft]
    rw [heq2.mfderiv_eq, mfderiv_id] at h2
    refine ⟨fun v₁ v₂ hv => (DFunLike.congr_fun h1 v₁).trans ((congrArg _ hv).trans (DFunLike.congr_fun h1 v₂).symm),
      fun v => ?_⟩
    have hsurj : ∀ {a : M} (ha : a = x), Surjective (mfderiv (𝓡 m) (𝓡 m) ι a) →
        Surjective (mfderiv (𝓡 m) (𝓡 m) ι x) := by rintro _ rfl h; exact h
    exact hsurj (hleft x) (fun w => ⟨mfderiv (𝓡 m) (𝓡 m) invι (ι x) w, (DFunLike.congr_fun h2 w).symm⟩) v
  have hfg : g ∘ ι = f := funext hcomp_eq
  have hfg' : mfderiv (𝓡 m) (𝓡 D) (g ∘ ι) x = mfderiv (𝓡 m) (𝓡 D) f x := by rw [hfg]
  have htan : tangentSubspace m g (ι x) = tangentSubspace m f x := by
    ext v; constructor
    · rintro ⟨w, rfl⟩; obtain ⟨u, rfl⟩ := hbij.2 w
      exact ⟨u, DFunLike.congr_fun (hfg'.symm.trans hcomp) u⟩
    · rintro ⟨u, rfl⟩
      exact ⟨mfderiv (𝓡 m) (𝓡 m) ι x u, (DFunLike.congr_fun (hfg'.symm.trans hcomp) u).symm⟩
  refine ⟨hcd, fun v₁ v₂ hv => ?_, by unfold normalSubspace; rw [htan]⟩
  obtain ⟨u₁, rfl⟩ := hbij.2 v₁; obtain ⟨u₂, rfl⟩ := hbij.2 v₂
  exact congrArg _ (himm (by
    have h1 := DFunLike.congr_fun (hfg'.symm.trans hcomp) u₁
    have h2 := DFunLike.congr_fun (hfg'.symm.trans hcomp) u₂
    exact h1.trans (hv.trans h2.symm)))

lemma contMDiffAt_imm_normal_liftMap_ι₁ {D : ℕ} {f₁ : M₁ → EuclideanSpace ℝ (Fin D)}
    {f₂ : M₂ → EuclideanSpace ℝ (Fin D)} {hcompat : ∀ p : G.O₁, f₁ p.1 = f₂ (G.φ p).1}
    (x : M₁) (hf₁ : ContMDiffAt (𝓡 m) (𝓡 D) ∞ f₁ x)
    (himm₁ : Injective (mfderiv (𝓡 m) (𝓡 D) f₁ x)) :
    ContMDiffAt (𝓡 m) (𝓡 D) ∞ (G.liftMap f₁ f₂ hcompat) (G.ι₁ x) ∧
    Injective (mfderiv (𝓡 m) (𝓡 D) (G.liftMap f₁ f₂ hcompat) (G.ι₁ x)) ∧
    normalSubspace m (G.liftMap f₁ f₂ hcompat) (G.ι₁ x) = normalSubspace m f₁ x :=
  contMDiffAt_imm_normal_of_openEmbed x G.isOpenEmbedding_ι₁.isOpen_range G.contMDiff_ι₁
    (G.contMDiffAt_embed₁_symm x x) (G.embed₁_symm_ι₁ x) (fun _ => rfl) hf₁ himm₁

lemma contMDiffAt_imm_normal_liftMap_ι₂ {D : ℕ} {f₁ : M₁ → EuclideanSpace ℝ (Fin D)}
    {f₂ : M₂ → EuclideanSpace ℝ (Fin D)} {hcompat : ∀ p : G.O₁, f₁ p.1 = f₂ (G.φ p).1}
    (y : M₂) (hf₂ : ContMDiffAt (𝓡 m) (𝓡 D) ∞ f₂ y)
    (himm₂ : Injective (mfderiv (𝓡 m) (𝓡 D) f₂ y)) :
    ContMDiffAt (𝓡 m) (𝓡 D) ∞ (G.liftMap f₁ f₂ hcompat) (G.ι₂ y) ∧
    Injective (mfderiv (𝓡 m) (𝓡 D) (G.liftMap f₁ f₂ hcompat) (G.ι₂ y)) ∧
    normalSubspace m (G.liftMap f₁ f₂ hcompat) (G.ι₂ y) = normalSubspace m f₂ y :=
  contMDiffAt_imm_normal_of_openEmbed y G.isOpenEmbedding_ι₂.isOpen_range G.contMDiff_ι₂
    (G.contMDiffAt_embed₂_symm y y) (G.embed₂_symm_ι₂ y) (fun _ => rfl) hf₂ himm₂

end OpenGlueData

end OpenGluing

/-! ### 2. Pushing Shifted Smooth Open Collars -/

section CollarPush

/-- Restricts and shifts a collar `M × (a, b) ≃ₘ^∞ Oold` into an open subset `U' ⊆ U`
and pushes it along an open embedding `ι : U' → V` onto `Onew : Opens V`. -/
def pushShiftedCollar {n : ℕ} {M U V : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) V] [IsManifold (𝓡 (n + 1)) ∞ V]
    {a b c d s0 : ℝ} {Oold : TopologicalSpace.Opens U} {U' : TopologicalSpace.Opens U}
    {Onew : TopologicalSpace.Opens V}
    (C : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) Oold ∞)
    (ι : U' → V) (hι_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ ι)
    (invι : V → U') (hinvι_left : ∀ w : U', invι (ι w) = w)
    (hinvι_right : ∀ q : Onew, ι (invι q.1) = q.1)
    (hinvι_cd : ∀ q : Onew, ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ invι q.1)
    (h1 : ∀ r, r ∈ Set.Ioo c d → r - s0 ∈ Set.Ioo a b)
    (h2 : ∀ (x : M) (r : Set.Ioo c d), (C (x, ⟨r.1 - s0, h1 r.1 r.2⟩)).1 ∈ U')
    (h3 : ∀ (x : M) (r : Set.Ioo c d), ι ⟨(C (x, ⟨r.1 - s0, h1 r.1 r.2⟩)).1, h2 x r⟩ ∈ Onew)
    (h4 : ∀ q : Onew, (invι q.1).1 ∈ Oold)
    (h5 : ∀ q : Onew, (C.symm ⟨(invι q.1).1, h4 q⟩).2.1 + s0 ∈ Set.Ioo c d) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo c d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) Onew ∞ :=
  let Iold : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let Inew : TopologicalSpace.Opens ℝ := ⟨Set.Ioo c d, isOpen_Ioo⟩
  let sh : M × Inew → M × Iold := fun p => (p.1, ⟨p.2.1 - s0, h1 p.2.1 p.2.2⟩)
  let toOld : Onew → Oold := fun q => ⟨(invι q.1).1, h4 q⟩
  { toEquiv :=
      { toFun := fun p => ⟨ι ⟨(C (sh p)).1, h2 p.1 p.2⟩, h3 p.1 p.2⟩
        invFun := fun q => ((C.symm (toOld q)).1, ⟨(C.symm (toOld q)).2.1 + s0, h5 q⟩)
        left_inv := fun ⟨x, r⟩ => by
          dsimp only
          have hsub : toOld ⟨ι ⟨(C (sh (x, r))).1, h2 x r⟩, h3 x r⟩ = C (sh (x, r)) := by
            apply Subtype.ext; change (invι (ι ⟨(C (sh (x, r))).1, h2 x r⟩)).1 = _; rw [hinvι_left]
          have hsym : C.symm (toOld ⟨ι ⟨(C (sh (x, r))).1, h2 x r⟩, h3 x r⟩) = sh (x, r) := by
            rw [hsub, C.symm_apply_apply]
          apply Prod.ext
          · exact congrArg (fun p : M × Iold => p.1) hsym
          · apply Subtype.ext; change (C.symm _).2.1 + s0 = r.1
            rw [hsym]; change (r.1 - s0) + s0 = r.1; ring
        right_inv := fun q => Subtype.ext <| by
          set p := C.symm (toOld q)
          have hpair : sh (p.1, ⟨p.2.1 + s0, h5 q⟩) = p := Prod.ext rfl (Subtype.ext (by ring))
          change ι ⟨(C (sh (p.1, ⟨p.2.1 + s0, h5 q⟩))).1, _⟩ = q.1
          have hsub : (⟨(C (sh (p.1, ⟨p.2.1 + s0, h5 q⟩))).1, h2 p.1 ⟨p.2.1 + s0, h5 q⟩⟩ : U') = invι q.1 := by
            apply Subtype.ext
            exact (congrArg (fun r : M × Iold => (C r).1) hpair).trans (congrArg Subtype.val (C.apply_symm_apply (toOld q)))
          rw [hsub, hinvι_right] }
    contMDiff_toFun := by
      have hsh : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ sh :=
        contMDiff_fst.prodMk <| contMDiff_opens_mk (U := Iold) (f := fun p : M × Inew => (sh p).2)
          (((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := Inew)).comp contMDiff_snd).sub contMDiff_const)
      exact contMDiff_opens_mk (U := Onew) <| hι_cd.comp <| contMDiff_opens_mk (U := U') <|
        (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := Oold)).comp (C.contMDiff.comp hsh)
    contMDiff_invFun := by
      have htoOld : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ toOld := fun q => by
        have hv1 : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val : U' → U) (invι q.1) :=
          contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U') (invι q.1)
        have hv2 : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val : Onew → V) q :=
          contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := Onew) q
        have hcomp : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val ∘ (invι ∘ Subtype.val) : Onew → U) q :=
          hv1.comp q ((hinvι_cd q).comp q hv2)
        exact contMDiffAt_opens_mk (U := Oold) (f := toOld) hcomp
      have hsym : ContMDiff (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun q : Onew => C.symm (toOld q)) :=
        C.symm.contMDiff.comp htoOld
      exact (contMDiff_fst.comp hsym).prodMk <|
        contMDiff_opens_mk (U := Inew) (((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := Iold)).comp
          (contMDiff_snd.comp hsym)).add contMDiff_const) }

lemma pushShiftedCollar_val {n : ℕ} {M U V : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) V] [IsManifold (𝓡 (n + 1)) ∞ V]
    {a b c d s0 : ℝ} {Oold : TopologicalSpace.Opens U} {U' : TopologicalSpace.Opens U}
    {Onew : TopologicalSpace.Opens V}
    (C : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) Oold ∞)
    (ι : U' → V) (hι_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ ι)
    (invι : V → U') (hinvι_left : ∀ w : U', invι (ι w) = w)
    (hinvι_right : ∀ q : Onew, ι (invι q.1) = q.1)
    (hinvι_cd : ∀ q : Onew, ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ invι q.1)
    (h1 : ∀ r, r ∈ Set.Ioo c d → r - s0 ∈ Set.Ioo a b)
    (h2 : ∀ (x : M) (r : Set.Ioo c d), (C (x, ⟨r.1 - s0, h1 r.1 r.2⟩)).1 ∈ U')
    (h3 : ∀ (x : M) (r : Set.Ioo c d), ι ⟨(C (x, ⟨r.1 - s0, h1 r.1 r.2⟩)).1, h2 x r⟩ ∈ Onew)
    (h4 : ∀ q : Onew, (invι q.1).1 ∈ Oold)
    (h5 : ∀ q : Onew, (C.symm ⟨(invι q.1).1, h4 q⟩).2.1 + s0 ∈ Set.Ioo c d)
    (x : M) (r : (⟨Set.Ioo c d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    (pushShiftedCollar C ι hι_cd invι hinvι_left hinvι_right hinvι_cd h1 h2 h3 h4 h5 (x, r)).1 =
      ι ⟨(C (x, ⟨r.1 - s0, h1 r.1 r.2⟩)).1, h2 x r⟩ := rfl

end CollarPush

end SymmetryPhysics.Topology.GeometricBordism.Theta
