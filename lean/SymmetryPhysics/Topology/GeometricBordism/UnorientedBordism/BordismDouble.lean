/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismGluingOps

/-!
# Ambient-Chart Criterion and Structural Gluing Identities

1. `isManifold_subtype_of_ambientCharts`: general ambient-manifold criterion showing that a
   charted subset `S ⊆ Y` of a smooth manifold `Y` is a `C^∞` manifold with boundary whenever
   every chart inverse is `C^∞` into `Y` and every chart extends locally to a `C^∞` map on `Y`.
2. `seamDiffeo`, `contMDiff_seamFlip`, `gluedSwapDiffeo`, `gluedClosedClass_symm`,
   `gluedClosedClass_preComp`, and `gluedClosedClass_sum`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Universal Ambient-Manifold Criterion for Subtype Manifolds with Boundary -/

/-- If a subset `S ⊆ Y` of a `C^∞` manifold `Y` carries a `ChartedSpace H S` (modelled on `I`)
such that every chart `e ∈ atlas H S` has `Subtype.val ∘ e.symm : H → Y` smooth on `e.target` and
locally extends on an ambient open `U ⊆ Y` to a `C^∞` map `F : Y → E` matching `I ∘ e`, then `S`
is a `C^∞` `I`-manifold. -/
theorem isManifold_subtype_of_ambientCharts
    {E H EY HY Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    (IY : ModelWithCorners ℝ EY HY)
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
    {S : Set Y} [ChartedSpace H S]
    (hinv : ∀ e ∈ atlas H S, ContMDiffOn I IY ∞ (fun x ↦ (e.symm x).1) e.target)
    (hext : ∀ e ∈ atlas H S, ∃ (U : Set Y) (F : Y → E), IsOpen U ∧
      Subtype.val '' e.source ⊆ U ∧ ContMDiffOn IY 𝓘(ℝ, E) ∞ F U ∧
      ∀ w ∈ e.source, I (e w) = F w.1) :
    IsManifold I ∞ S := by
  apply isManifold_of_contDiffOn; intro e₁ e₂ he₁ he₂
  obtain ⟨U₂, F₂, _, hsub₂, hF₂, hEq₂⟩ := hext e₂ he₂
  have hcomp : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun x : H ↦ F₂ (e₁.symm x).1) (e₁.symm.trans e₂).source :=
    hF₂.comp ((hinv e₁ he₁).mono fun _ hx ↦ hx.1) fun x hx ↦ hsub₂ ⟨e₁.symm x, hx.2, rfl⟩
  have hcd : ContDiffOn ℝ ∞ ((fun x : H ↦ F₂ (e₁.symm x).1) ∘ I.symm)
      (I.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range I) := by
    have h0 := (contMDiffOn_iff_of_mem_maximalAtlas' (f := fun x : H ↦ F₂ (e₁.symm x).1)
      (e := OpenPartialHomeomorph.refl H) (e' := OpenPartialHomeomorph.refl E)
      (s := (e₁.symm.trans e₂).source) (IsManifold.subset_maximalAtlas (mem_singleton _))
      (IsManifold.subset_maximalAtlas (mem_singleton _)) (subset_univ _) (fun _ _ ↦ mem_univ _)).mp hcomp
    refine (h0.mono ?_).congr fun _ _ ↦ rfl
    rintro v ⟨hv₁, hv₂⟩; exact ⟨I.symm v, hv₁, I.right_inv hv₂⟩
  exact hcd.congr fun v ⟨hv₁, _⟩ ↦ hEq₂ (e₁.symm (I.symm v)) hv₁.2

/-! ### 2. Open Seam Diffeomorphism and Local Smoothness Helpers -/

section SeamDiffeo

variable {d : ℕ} {N P Q : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
  [TopologicalSpace Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]

/-- The open seam strip `N × (0, 2)` bundled as an open set of `N × EuclideanHalfSpace 1`. -/
def seamOpen (N : Type*) [TopologicalSpace N] : Opens (N × EuclideanHalfSpace 1) :=
  ⟨seamDomain N, isOpen_seamDomain N⟩

/-- The open seam neighborhood `D.U_seam` bundled as an open set of `D.GluedManifold`. -/
def gluedSeamOpen (D : GluingData (𝓡 d) ∞ N P Q) : Opens D.GluedManifold :=
  ⟨D.U_seam, D.isOpen_U_seam⟩

/-- Canonical `C^∞` diffeomorphism `D.U_seamOpen ≃ₘ^∞ seamOpen N` induced by `D.seamHomeo x₀`. -/
def seamDiffeo (D : GluingData (𝓡 d) ∞ N P Q) (x₀ : N) :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (gluedSeamOpen D) (seamOpen N) ∞ where
  toEquiv :=
    { toFun := fun z ↦ ⟨D.seamToFun x₀ z.1, (D.seamHomeo x₀).map_source z.2⟩
      invFun := fun p ↦ ⟨D.seamInvFun x₀ p.1, (D.seamHomeo x₀).map_target p.2⟩
      left_inv := fun z ↦ Subtype.ext ((D.seamHomeo x₀).left_inv z.2)
      right_inv := fun p ↦ Subtype.ext ((D.seamHomeo x₀).right_inv p.2) }
  contMDiff_toFun := by
    let J := (𝓡 d).prod (𝓡∂ 1); rw [BoundaryCollar.contMDiff_opens_iff]; intro z
    let eN := chartAt (EuclideanSpace ℝ (Fin d)) (D.seamToFun x₀ z.1).1
    let φ := D.seamChart x₀ eN; let ψ := eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
    have hφ : φ ∈ IsManifold.maximalAtlas J ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, eN, chart_mem_atlas _ _, rfl⟩)
    have hψ : ψ ∈ IsManifold.maximalAtlas J ∞ (N × EuclideanHalfSpace 1) :=
      IsManifold.subset_maximalAtlas (mem_image2_of_mem (chart_mem_atlas _ _) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
    have hzφ : z.1 ∈ φ.source := ⟨z.2, mem_chart_source _ _, mem_univ _⟩
    have hon : ContMDiffOn J J ∞ (D.seamToFun x₀) φ.source := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := D.seamToFun x₀) hφ hψ Subset.rfl (fun _ hw ↦ hw.2)]
      refine contDiffOn_id.congr ?_; rintro _ ⟨w, hw, rfl⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv φ hw, id_eq]; rfl
    exact (contMDiffAt_subtype_iff (U := gluedSeamOpen D) (x := z)).mpr
      ((hon z.1 hzφ).contMDiffAt (φ.open_source.mem_nhds hzφ))
  contMDiff_invFun := by
    let J := (𝓡 d).prod (𝓡∂ 1); rw [BoundaryCollar.contMDiff_opens_iff]; intro p
    let eN := chartAt (EuclideanSpace ℝ (Fin d)) p.1.1
    let φ := D.seamChart x₀ eN; let ψ := eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
    have hφ : φ ∈ IsManifold.maximalAtlas J ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, eN, chart_mem_atlas _ _, rfl⟩)
    have hψ : ψ ∈ IsManifold.maximalAtlas J ∞ (N × EuclideanHalfSpace 1) :=
      IsManifold.subset_maximalAtlas (mem_image2_of_mem (chart_mem_atlas _ _) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
    have hp : p.1 ∈ ψ.source ∩ seamDomain N := ⟨⟨mem_chart_source _ _, mem_univ _⟩, p.2⟩
    have hon : ContMDiffOn J J ∞ (D.seamInvFun x₀) (ψ.source ∩ seamDomain N) := by
      have hmaps : MapsTo (D.seamInvFun x₀) (ψ.source ∩ seamDomain N) φ.source := fun q hq ↦
        ⟨(D.seamHomeo x₀).map_target hq.2, by
          have hr : D.seamToFun x₀ (D.seamInvFun x₀ q) = q := (D.seamHomeo x₀).right_inv hq.2
          change D.seamToFun x₀ (D.seamInvFun x₀ q) ∈ ψ.source; rw [hr]; exact hq.1⟩
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := D.seamInvFun x₀) hψ hφ inter_subset_left hmaps]
      refine contDiffOn_id.congr ?_; rintro _ ⟨q, hq, rfl⟩
      have hr : D.seamToFun x₀ (D.seamInvFun x₀ q) = q := (D.seamHomeo x₀).right_inv hq.2
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv ψ hq.1, id_eq]
      change J (ψ (D.seamToFun x₀ (D.seamInvFun x₀ q))) = J (ψ q); rw [hr]
    exact (contMDiffAt_subtype_iff (U := seamOpen N) (x := p)).mpr
      ((hon p.1 hp).contMDiffAt ((ψ.open_source.inter (isOpen_seamDomain N)).mem_nhds hp))

@[simp] lemma seamDiffeo_val (D : GluingData (𝓡 d) ∞ N P Q) (x₀ : N) (z : gluedSeamOpen D) :
    (seamDiffeo D x₀ z).1 = D.seamToFun x₀ z.1 := rfl

/-- Smoothness at `x ∈ U₁` from agreement on `U₁` with a smooth map `U₁ → U₂`. -/
lemma contMDiffAt_of_open_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
    {g : M₁ → M₂} {U₁ : Opens M₁} {U₂ : Opens M₂} {φ : U₁ → U₂}
    (hφ : ContMDiff I I ∞ φ) {x : M₁} (hx : x ∈ U₁) (hEq : ∀ y : U₁, g y.1 = (φ y).1) :
    ContMDiffAt I I ∞ g x :=
  (contMDiffAt_subtype_iff (U := U₁) (f := g) (x := ⟨x, hx⟩)).mp
    ((contMDiff_subtype_val.comp hφ).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq))

/-- Smoothness at `z ∈ D₁.U_seam` when `g` conjugates via `seamDiffeo` to a smooth map on `seamOpen`. -/
lemma contMDiffAt_of_seam_eq {N₁ P₁ Q₁ N₂ P₂ Q₂ : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace P₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P₁]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P₁]
    [TopologicalSpace Q₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q₁]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace P₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P₂]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P₂]
    [TopologicalSpace Q₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q₂]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q₂]
    (D₁ : GluingData (𝓡 d) ∞ N₁ P₁ Q₁) (D₂ : GluingData (𝓡 d) ∞ N₂ P₂ Q₂)
    (x₀₁ : N₁) (x₀₂ : N₂) {g : D₁.GluedManifold → D₂.GluedManifold}
    {ψ : seamOpen N₁ → seamOpen N₂} (hψ : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ ψ)
    {z : D₁.GluedManifold} (hz : z ∈ D₁.U_seam)
    (hEq : ∀ w : gluedSeamOpen D₁, g w.1 ∈ D₂.U_seam ∧ D₂.seamToFun x₀₂ (g w.1) = (ψ (seamDiffeo D₁ x₀₁ w)).1) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ g z :=
  contMDiffAt_of_open_eq ((seamDiffeo D₂ x₀₂).symm.contMDiff.comp (hψ.comp (seamDiffeo D₁ x₀₁).contMDiff)) hz fun w ↦ by
    have hw := hEq w; have hl : D₂.seamInvFun x₀₂ (D₂.seamToFun x₀₂ (g w.1)) = g w.1 := (D₂.seamHomeo x₀₂).left_inv hw.1
    change g w.1 = D₂.seamInvFun x₀₂ (ψ (seamDiffeo D₁ x₀₁ w)).1; rw [← hw.2, hl]

/-- Smoothness of `t ↦ mkHalfClamped (2 - t.1 0)` on `seamOpen N`. -/
lemma contMDiff_seamFlip (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun p : seamOpen N ↦ (⟨(p.1.1, mkHalfClamped (2 - p.1.2.1 0)), by
        have hp := p.2; change 0 < (mkHalfClamped (2 - p.1.2.1 0)).1 0 ∧ (mkHalfClamped (2 - p.1.2.1 0)).1 0 < 2
        rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hp.2])]
        exact ⟨by linarith [hp.2], by linarith [hp.1]⟩⟩ : seamOpen N)) := by
  let J := (𝓡 d).prod (𝓡∂ 1); rw [BoundaryCollar.contMDiff_opens_iff]; intro p
  have hp : 0 < p.1.2.1 0 ∧ p.1.2.1 0 < 2 := p.2
  have h1 : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : EuclideanHalfSpace 1 ↦ mkHalfClamped (2 - t.1 0))
      {t : EuclideanHalfSpace 1 | t.1 0 < 2} := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))) (subset_univ _) (fun _ _ ↦ mem_univ _)]
    have haff : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ) - v 0)) :=
      PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ ↦ contDiff_const.sub ((contDiff_apply ℝ ℝ 0).comp PiLp.contDiff_ofLp))
    refine haff.contDiffOn.congr ?_; rintro _ ⟨t, ht, rfl⟩
    have ht' : t.1 0 < 2 := ht; ext i; rw [Subsingleton.elim i 0]
    have hmem : t ∈ (chartAt (EuclideanHalfSpace 1) (0 : EuclideanHalfSpace 1)).source := mem_univ t
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hmem]
    change max (2 - t.1 0) 0 = 2 - t.1 0; exact max_eq_left (by linarith)
  exact (contMDiffAt_subtype_iff (U := seamOpen N) (x := p)).mpr
    (contMDiff_fst.contMDiffAt.prodMk
      (((h1 p.1.2 hp.2).contMDiffAt ((isOpen_lt continuous_halfCoord continuous_const).mem_nhds hp.2)).comp
        p.1 contMDiff_snd.contMDiffAt))

/-- On an open subset `U ⊆ M₁ ⊕ M₂`, smoothness of `f ∘ val` follows from smoothness of `f ∘ inl`
and `f ∘ inr` at points of `U`. -/
lemma contMDiff_on_sum_open {E H E' H' M₁ M₂ N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {U : Opens (M₁ ⊕ M₂)} {f : M₁ ⊕ M₂ → N}
    (h1 : ∀ a, Sum.inl a ∈ U → ContMDiffAt I I' ∞ (f ∘ Sum.inl) a)
    (h2 : ∀ b, Sum.inr b ∈ U → ContMDiffAt I I' ∞ (f ∘ Sum.inr) b) :
    ContMDiff I I' ∞ (fun p : U ↦ f p.1) := fun p ↦ by
  rcases hp : p.1 with a | b
  · have hopen : IsOpen {q : U | q.1 ∈ Set.range (@Sum.inl M₁ M₂)} := isOpen_range_inl.preimage continuous_subtype_val
    let proj : U → M₁ := fun q ↦ Sum.elim id (fun _ ↦ a) q.1
    have hproj : ContMDiffAt I I ∞ proj p := ((contMDiff_id.sumElim contMDiff_const).comp contMDiff_subtype_val).contMDiffAt
    have h1a : ContMDiffAt I I' ∞ (f ∘ Sum.inl) (proj p) := by simpa [proj, hp] using h1 a (hp ▸ p.2)
    refine (h1a.comp p hproj).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨a, hp.symm⟩] with q ⟨x, hx⟩; simp [proj, ← hx]
  · have hopen : IsOpen {q : U | q.1 ∈ Set.range (@Sum.inr M₁ M₂)} := isOpen_range_inr.preimage continuous_subtype_val
    let proj : U → M₂ := fun q ↦ Sum.elim (fun _ ↦ b) id q.1
    have hproj : ContMDiffAt I I ∞ proj p := ((contMDiff_const.sumElim contMDiff_id).comp contMDiff_subtype_val).contMDiffAt
    have h2b : ContMDiffAt I I' ∞ (f ∘ Sum.inr) (proj p) := by simpa [proj, hp] using h2 b (hp ▸ p.2)
    refine (h2b.comp p hproj).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨b, hp.symm⟩] with q ⟨y, hy⟩; simp [proj, ← hy]

lemma seamInvFun_indep (D : GluingData (𝓡 d) ∞ N P Q) (x₁ x₂ x : N) {t : EuclideanHalfSpace 1}
    (ht : 0 < t.1 0 ∧ t.1 0 < 2) : D.seamInvFun x₁ (x, t) = D.seamInvFun x₂ (x, t) := by
  rcases le_or_gt (t.1 0) 1 with hle | hgt
  · obtain ⟨_, h1⟩ := D.seamInvFun_of_le (p := (x, t)) x₁ ht.1 hle
    obtain ⟨_, h2⟩ := D.seamInvFun_of_le (p := (x, t)) x₂ ht.1 hle; exact h1.trans h2.symm
  · obtain ⟨_, h1⟩ := D.seamInvFun_of_gt (p := (x, t)) x₁ hgt ht.2
    obtain ⟨_, h2⟩ := D.seamInvFun_of_gt (p := (x, t)) x₂ hgt ht.2; exact h1.trans h2.symm

end SeamDiffeo

/-! ### 3. Structural Bordism Identities (`symm`, `preComp`, `sum`) -/

section GluingIdentities
variable {X : Type*} [TopologicalSpace X] {d : ℕ}

/-- A `C^∞` diffeomorphism `D₁.GluedManifold ≃ₘ^∞ D₂.GluedManifold` compatible with the maps into
`X` yields equality in `UnorientedBordismGroup (d + 1) X`. -/
lemma gluedClosedClass_eq_of_diffeo {N₁ P₁ Q₁ N₂ P₂ Q₂ : Type}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁] [CompactSpace N₁]
    [TopologicalSpace P₁] [T2Space P₁] [CompactSpace P₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P₁]
    [TopologicalSpace Q₁] [T2Space Q₁] [CompactSpace Q₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂] [CompactSpace N₂]
    [TopologicalSpace P₂] [T2Space P₂] [CompactSpace P₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P₂]
    [TopologicalSpace Q₂] [T2Space Q₂] [CompactSpace Q₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q₂]
    {cP₁ : BoundaryCollar (𝓡 d) ∞ N₁ P₁} {cQ₁ : BoundaryCollar (𝓡 d) ∞ N₁ Q₁}
    {hP₁ : Set.range cP₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P₁} {hQ₁ : Set.range cQ₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q₁}
    {cP₂ : BoundaryCollar (𝓡 d) ∞ N₂ P₂} {cQ₂ : BoundaryCollar (𝓡 d) ∞ N₂ Q₂}
    {hP₂ : Set.range cP₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P₂} {hQ₂ : Set.range cQ₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q₂}
    {fP₁ : P₁ → X} {fQ₁ : Q₁ → X} {hfP₁ : Continuous fP₁} {hfQ₁ : Continuous fQ₁} {ha₁ : ∀ x, fP₁ (cP₁.bdy x) = fQ₁ (cQ₁.bdy x)}
    {fP₂ : P₂ → X} {fQ₂ : Q₂ → X} {hfP₂ : Continuous fP₂} {hfQ₂ : Continuous fQ₂} {ha₂ : ∀ x, fP₂ (cP₂.bdy x) = fQ₂ (cQ₂.bdy x)}
    (φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (fullGluingData cP₁ cQ₁ hP₁ hQ₁).GluedManifold (fullGluingData cP₂ cQ₂ hP₂ hQ₂).GluedManifold ∞)
    (hcompat : ∀ z, (fullGluingData cP₂ cQ₂ hP₂ hQ₂).liftMap fP₂ fQ₂ ha₂ (φ z) = (fullGluingData cP₁ cQ₁ hP₁ hQ₁).liftMap fP₁ fQ₁ ha₁ z) :
    gluedClosedClass cP₁ cQ₁ hP₁ hQ₁ fP₁ fQ₁ hfP₁ hfQ₁ ha₁ = gluedClosedClass cP₂ cQ₂ hP₂ hQ₂ fP₂ fQ₂ hfP₂ hfQ₂ ha₂ :=
  Quotient.sound ⟨SmoothBordism.ofDiffeomorph (EmptyBdyClosed.ofDiffeomorph φ) (fun p ↦ hcompat p.val)⟩

private lemma contMDiff_gluedSwap {N A B : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (G : GluingData (𝓡 d) ∞ N A B) :
    let G' : GluingData (𝓡 d) ∞ N B A := ⟨G.c₂, G.c₁, G.hclosed₂, G.hclosed₁⟩
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (G.liftMap G'.ι₂ G'.ι₁ (fun x ↦ (G'.ι₁_bdy_eq_ι₂_bdy x).symm)) := by
  intro G' z; rcases G.mem_U_seam_or_U₁_or_U₂ z with hz | hz | hz
  · obtain ⟨x₀⟩ := G.nonempty_N_of_mem_U_seam hz
    refine contMDiffAt_of_seam_eq G G' x₀ x₀ (contMDiff_seamFlip (d := d) N) hz fun ⟨w, hw⟩ ↦ ?_
    rcases hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · refine ⟨Or.inr ⟨a, ha, rfl⟩, ?_⟩
      simp only [GluingData.liftMap_ι₁, GluingData.seamToFun, GluingData.liftMap_ι₂, G', ha, ↓reduceDIte, seamDiffeo_val]
      refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      have hlt := G.c₁.symmVal_mem_collar ⟨a, ha⟩; have hnn := (G.c₁.symmVal ⟨a, ha⟩).2.2
      simp only [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hlt.le),
        max_eq_left (by linarith : (0 : ℝ) ≤ 1 + (G.c₁.symmVal ⟨a, ha⟩).2.1 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ 2 - (1 - (G.c₁.symmVal ⟨a, ha⟩).2.1 0))]; ring
    · refine ⟨Or.inl ⟨b, hb, rfl⟩, ?_⟩
      simp only [GluingData.liftMap_ι₂, GluingData.seamToFun, GluingData.liftMap_ι₁, G', hb, ↓reduceDIte, seamDiffeo_val]
      refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      have hlt := G.c₂.symmVal_mem_collar ⟨b, hb⟩; have hnn := (G.c₂.symmVal ⟨b, hb⟩).2.2
      simp only [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hlt.le),
        max_eq_left (by linarith : (0 : ℝ) ≤ 1 + (G.c₂.symmVal ⟨b, hb⟩).2.1 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ 2 - (1 + (G.c₂.symmVal ⟨b, hb⟩).2.1 0))]; ring
  · exact contMDiffAt_of_open_eq (G.openEmbedLeftDiffeo.symm.trans G'.openEmbedRightDiffeo).contMDiff hz fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
      change G'.ι₂ a = G'.ι₂ (G.openEmbedLeftDiffeo.symm (G.openEmbedLeftDiffeo ⟨a, ha⟩)).1; rw [G.openEmbedLeftDiffeo.symm_apply_apply]
  · exact contMDiffAt_of_open_eq (G.openEmbedRightDiffeo.symm.trans G'.openEmbedLeftDiffeo).contMDiff hz fun ⟨_, ⟨b, hb, rfl⟩⟩ ↦ by
      change G'.ι₁ b = G'.ι₁ (G.openEmbedRightDiffeo.symm (G.openEmbedRightDiffeo ⟨b, hb⟩)).1; rw [G.openEmbedRightDiffeo.symm_apply_apply]

/-- Symmetry diffeomorphism `P ∪_N Q ≃ₘ^∞ Q ∪_N P`. -/
def gluedSwapDiffeo {N P Q : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    [TopologicalSpace Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
    (D : GluingData (𝓡 d) ∞ N P Q) :
    let D' : GluingData (𝓡 d) ∞ N Q P := ⟨D.c₂, D.c₁, D.hclosed₂, D.hclosed₁⟩
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) D.GluedManifold D'.GluedManifold ∞ :=
  let D' : GluingData (𝓡 d) ∞ N Q P := ⟨D.c₂, D.c₁, D.hclosed₂, D.hclosed₁⟩
  { toEquiv := { toFun := D.liftMap D'.ι₂ D'.ι₁ (fun x ↦ (D'.ι₁_bdy_eq_ι₂_bdy x).symm)
                 invFun := D'.liftMap D.ι₂ D.ι₁ (fun x ↦ (D.ι₁_bdy_eq_ι₂_bdy x).symm)
                 left_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl
                 right_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl }
    contMDiff_toFun := contMDiff_gluedSwap D, contMDiff_invFun := contMDiff_gluedSwap D' }

/-- Symmetry of closed collar gluing: `[P ∪_N Q] = [Q ∪_N P]`. -/
theorem gluedClosedClass_symm {N P Q : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
    [TopologicalSpace P] [T2Space P] [CompactSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
    (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P) (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (fP : P → X) (fQ : Q → X) (hfP : Continuous fP) (hfQ : Continuous fQ) (hagree : ∀ x : N, fP (cP.bdy x) = fQ (cQ.bdy x)) :
    gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hagree = gluedClosedClass cQ cP hQ hP fQ fP hfQ hfP (fun x ↦ (hagree x).symm) :=
  gluedClosedClass_eq_of_diffeo (gluedSwapDiffeo (fullGluingData cP cQ hP hQ)) fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl

/-- Reparametrizing `N` by a `C^∞` diffeomorphism `φ : N' ≃ₘ^∞ N` preserves `[P ∪_N Q]`. -/
theorem gluedClosedClass_preComp {N N' P Q : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
    [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N'] [IsManifold (𝓡 d) ∞ N'] [CompactSpace N']
    [TopologicalSpace P] [T2Space P] [CompactSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
    (φ : Diffeomorph (𝓡 d) (𝓡 d) N' N ∞) (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P) (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (hP' : Set.range (cP.preComp φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P) (hQ' : Set.range (cQ.preComp φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (fP : P → X) (fQ : Q → X) (hfP : Continuous fP) (hfQ : Continuous fQ) (hagree : ∀ x : N, fP (cP.bdy x) = fQ (cQ.bdy x)) :
    gluedClosedClass (cP.preComp φ) (cQ.preComp φ) hP' hQ' fP fQ hfP hfQ (fun x ↦ hagree (φ x)) =
      gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hagree := by
  let D' := fullGluingData (cP.preComp φ) (cQ.preComp φ) hP' hQ'; let D := fullGluingData cP cQ hP hQ
  have hcarP : D'.complBdy₁Open.carrier = D.complBdy₁Open.carrier := congrArg compl (hP'.trans hP.symm)
  have hcarQ : D'.complBdy₂Open.carrier = D.complBdy₂Open.carrier := congrArg compl (hQ'.trans hQ.symm)
  let openCast : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
      {U V : Opens M}, U.carrier = V.carrier → Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) U V ∞ := fun hUV ↦
    { toEquiv := { toFun := fun a ↦ ⟨a.1, (Set.ext_iff.mp hUV a.1).mp a.2⟩, invFun := fun a ↦ ⟨a.1, (Set.ext_iff.mp hUV a.1).mpr a.2⟩
                   left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      contMDiff_toFun := by rw [BoundaryCollar.contMDiff_opens_iff]; exact contMDiff_subtype_val
      contMDiff_invFun := by rw [BoundaryCollar.contMDiff_opens_iff]; exact contMDiff_subtype_val }
  have hmapS : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun p : seamOpen N' ↦ (⟨(φ p.1.1, p.1.2), p.2⟩ : seamOpen N)) := by
    rw [BoundaryCollar.contMDiff_opens_iff]; exact ((φ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
  have hmapSI : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun p : seamOpen N ↦ (⟨(φ.symm p.1.1, p.1.2), p.2⟩ : seamOpen N')) := by
    rw [BoundaryCollar.contMDiff_opens_iff]; exact ((φ.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
  let hdiff : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) D'.GluedManifold D.GluedManifold ∞ :=
    { toEquiv :=
        { toFun := D'.liftMap D.ι₁ D.ι₂ (fun x ↦ D.ι₁_bdy_eq_ι₂_bdy (φ x))
          invFun := D.liftMap D'.ι₁ D'.ι₂ (fun x ↦ by simpa [D', D, fullGluingData, BoundaryCollar.preComp_bdy] using D'.ι₁_bdy_eq_ι₂_bdy (φ.symm x))
          left_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl
          right_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl }
      contMDiff_toFun := fun z ↦ by
        rcases D'.mem_U_seam_or_U₁_or_U₂ z with hz | hz | hz
        · obtain ⟨x₀'⟩ := D'.nonempty_N_of_mem_U_seam hz
          refine contMDiffAt_of_seam_eq D' D x₀' (φ x₀') hmapS hz fun ⟨w, hw⟩ ↦ ?_
          rcases hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
          · have haD : a ∈ D.c₁.target := ha; refine ⟨Or.inl ⟨a, ha, rfl⟩, ?_⟩
            change D.seamToFun (φ x₀') (D.ι₁ a) = (φ (D'.seamToFun x₀' (D'.ι₁ a)).1, (D'.seamToFun x₀' (D'.ι₁ a)).2)
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, haD, ↓reduceDIte]; exact Prod.ext (φ.apply_symm_apply _).symm rfl
          · have hbD : b ∈ D.c₂.target := hb; refine ⟨Or.inr ⟨b, hb, rfl⟩, ?_⟩
            change D.seamToFun (φ x₀') (D.ι₂ b) = (φ (D'.seamToFun x₀' (D'.ι₂ b)).1, (D'.seamToFun x₀' (D'.ι₂ b)).2)
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb, hbD, ↓reduceDIte]; exact Prod.ext (φ.apply_symm_apply _).symm rfl
        · exact contMDiffAt_of_open_eq ((D'.openEmbedLeftDiffeo.symm.trans (openCast hcarP)).trans D.openEmbedLeftDiffeo).contMDiff hz fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
            change D.ι₁ a = D.ι₁ (D'.openEmbedLeftDiffeo.symm (D'.openEmbedLeftDiffeo ⟨a, ha⟩)).1; rw [D'.openEmbedLeftDiffeo.symm_apply_apply]
        · exact contMDiffAt_of_open_eq ((D'.openEmbedRightDiffeo.symm.trans (openCast hcarQ)).trans D.openEmbedRightDiffeo).contMDiff hz fun ⟨_, ⟨b, hb, rfl⟩⟩ ↦ by
            change D.ι₂ b = D.ι₂ (D'.openEmbedRightDiffeo.symm (D'.openEmbedRightDiffeo ⟨b, hb⟩)).1; rw [D'.openEmbedRightDiffeo.symm_apply_apply]
      contMDiff_invFun := fun z ↦ by
        rcases D.mem_U_seam_or_U₁_or_U₂ z with hz | hz | hz
        · obtain ⟨x₀⟩ := D.nonempty_N_of_mem_U_seam hz
          refine contMDiffAt_of_seam_eq D D' x₀ (φ.symm x₀) hmapSI hz fun ⟨w, hw⟩ ↦ ?_
          rcases hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
          · have haD' : a ∈ D'.c₁.target := ha; refine ⟨Or.inl ⟨a, ha, rfl⟩, ?_⟩
            change D'.seamToFun (φ.symm x₀) (D'.ι₁ a) = (φ.symm (D.seamToFun x₀ (D.ι₁ a)).1, (D.seamToFun x₀ (D.ι₁ a)).2)
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, haD', ↓reduceDIte]; rfl
          · have hbD' : b ∈ D'.c₂.target := hb; refine ⟨Or.inr ⟨b, hb, rfl⟩, ?_⟩
            change D'.seamToFun (φ.symm x₀) (D'.ι₂ b) = (φ.symm (D.seamToFun x₀ (D.ι₂ b)).1, (D.seamToFun x₀ (D.ι₂ b)).2)
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb, hbD', ↓reduceDIte]; rfl
        · exact contMDiffAt_of_open_eq ((D.openEmbedLeftDiffeo.symm.trans (openCast hcarP.symm)).trans D'.openEmbedLeftDiffeo).contMDiff hz fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
            change D'.ι₁ a = D'.ι₁ (D.openEmbedLeftDiffeo.symm (D.openEmbedLeftDiffeo ⟨a, ha⟩)).1; rw [D.openEmbedLeftDiffeo.symm_apply_apply]
        · exact contMDiffAt_of_open_eq ((D.openEmbedRightDiffeo.symm.trans (openCast hcarQ.symm)).trans D'.openEmbedRightDiffeo).contMDiff hz fun ⟨_, ⟨b, hb, rfl⟩⟩ ↦ by
            change D'.ι₂ b = D'.ι₂ (D.openEmbedRightDiffeo.symm (D.openEmbedRightDiffeo ⟨b, hb⟩)).1; rw [D.openEmbedRightDiffeo.symm_apply_apply] }
  exact gluedClosedClass_eq_of_diffeo hdiff fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl

section SumHelpers
variable {A₁ A₂ B₁ B₂ : Type}
  [TopologicalSpace A₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A₁] [TopologicalSpace A₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A₂]
  [TopologicalSpace B₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B₁]
  [TopologicalSpace B₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B₂]

private lemma mem_sum_target_inl (c₁ : BoundaryCollar (𝓡 d) ∞ A₁ B₁) (c₂ : BoundaryCollar (𝓡 d) ∞ A₂ B₂) {a : B₁} (ha : a ∈ c₁.target) :
    Sum.inl a ∈ (c₁.sum c₂).target :=
  (show (c₁.sum c₂).val ⟨(.inl (c₁.symmVal ⟨a, ha⟩).1, (c₁.symmVal ⟨a, ha⟩).2), c₁.symmVal_mem_collar ⟨a, ha⟩⟩ = .inl a from
    congrArg Sum.inl (c₁.val_symmVal ⟨a, ha⟩)) ▸ (c₁.sum c₂).val_mem_target _

private lemma mem_sum_target_inr (c₁ : BoundaryCollar (𝓡 d) ∞ A₁ B₁) (c₂ : BoundaryCollar (𝓡 d) ∞ A₂ B₂) {a : B₂} (ha : a ∈ c₂.target) :
    Sum.inr a ∈ (c₁.sum c₂).target :=
  (show (c₁.sum c₂).val ⟨(.inr (c₂.symmVal ⟨a, ha⟩).1, (c₂.symmVal ⟨a, ha⟩).2), c₂.symmVal_mem_collar ⟨a, ha⟩⟩ = .inr a from
    congrArg Sum.inr (c₂.val_symmVal ⟨a, ha⟩)) ▸ (c₁.sum c₂).val_mem_target _

private lemma symmVal_sum_inl (c₁ : BoundaryCollar (𝓡 d) ∞ A₁ B₁) (c₂ : BoundaryCollar (𝓡 d) ∞ A₂ B₂) {a : B₁} (ha : a ∈ c₁.target)
    (has : Sum.inl a ∈ (c₁.sum c₂).target) : (c₁.sum c₂).symmVal ⟨.inl a, has⟩ = (.inl (c₁.symmVal ⟨a, ha⟩).1, (c₁.symmVal ⟨a, ha⟩).2) := by
  have h2 : (c₁.sum c₂).val ⟨(.inl (c₁.symmVal ⟨a, ha⟩).1, (c₁.symmVal ⟨a, ha⟩).2), c₁.symmVal_mem_collar ⟨a, ha⟩⟩ = .inl a :=
    congrArg Sum.inl (c₁.val_symmVal ⟨a, ha⟩)
  exact congrArg Subtype.val ((c₁.sum c₂).toDiffeomorph.injective (Subtype.ext (((c₁.sum c₂).val_symmVal ⟨.inl a, has⟩).trans h2.symm)))

private lemma symmVal_sum_inr (c₁ : BoundaryCollar (𝓡 d) ∞ A₁ B₁) (c₂ : BoundaryCollar (𝓡 d) ∞ A₂ B₂) {a : B₂} (ha : a ∈ c₂.target)
    (has : Sum.inr a ∈ (c₁.sum c₂).target) : (c₁.sum c₂).symmVal ⟨.inr a, has⟩ = (.inr (c₂.symmVal ⟨a, ha⟩).1, (c₂.symmVal ⟨a, ha⟩).2) := by
  have h2 : (c₁.sum c₂).val ⟨(.inr (c₂.symmVal ⟨a, ha⟩).1, (c₂.symmVal ⟨a, ha⟩).2), c₂.symmVal_mem_collar ⟨a, ha⟩⟩ = .inr a :=
    congrArg Sum.inr (c₂.val_symmVal ⟨a, ha⟩)
  exact congrArg Subtype.val ((c₁.sum c₂).toDiffeomorph.injective (Subtype.ext (((c₁.sum c₂).val_symmVal ⟨.inr a, has⟩).trans h2.symm)))
end SumHelpers

/-- Disjoint union of closed collar gluings: `[(P₁ ⊕ P₂) ∪_{N₁ ⊕ N₂} (Q₁ ⊕ Q₂)] = [P₁ ∪_{N₁} Q₁] + [P₂ ∪_{N₂} Q₂]`. -/
theorem gluedClosedClass_sum {N₁ P₁ Q₁ N₂ P₂ Q₂ : Type}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁] [CompactSpace N₁]
    [TopologicalSpace P₁] [T2Space P₁] [CompactSpace P₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P₁]
    [TopologicalSpace Q₁] [T2Space Q₁] [CompactSpace Q₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂] [CompactSpace N₂]
    [TopologicalSpace P₂] [T2Space P₂] [CompactSpace P₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P₂]
    [TopologicalSpace Q₂] [T2Space Q₂] [CompactSpace Q₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q₂]
    (cP₁ : BoundaryCollar (𝓡 d) ∞ N₁ P₁) (cQ₁ : BoundaryCollar (𝓡 d) ∞ N₁ Q₁)
    (hP₁ : Set.range cP₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P₁) (hQ₁ : Set.range cQ₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q₁)
    (cP₂ : BoundaryCollar (𝓡 d) ∞ N₂ P₂) (cQ₂ : BoundaryCollar (𝓡 d) ∞ N₂ Q₂)
    (hP₂ : Set.range cP₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P₂) (hQ₂ : Set.range cQ₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q₂)
    (hP : Set.range (cP₁.sum cP₂).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (P₁ ⊕ P₂)) (hQ : Set.range (cQ₁.sum cQ₂).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (Q₁ ⊕ Q₂))
    (fP₁ : P₁ → X) (fQ₁ : Q₁ → X) (hfP₁ : Continuous fP₁) (hfQ₁ : Continuous fQ₁) (ha₁ : ∀ x, fP₁ (cP₁.bdy x) = fQ₁ (cQ₁.bdy x))
    (fP₂ : P₂ → X) (fQ₂ : Q₂ → X) (hfP₂ : Continuous fP₂) (hfQ₂ : Continuous fQ₂) (ha₂ : ∀ x, fP₂ (cP₂.bdy x) = fQ₂ (cQ₂.bdy x)) :
    gluedClosedClass (cP₁.sum cP₂) (cQ₁.sum cQ₂) hP hQ (Sum.elim fP₁ fP₂) (Sum.elim fQ₁ fQ₂)
        (hfP₁.sumElim hfP₂) (hfQ₁.sumElim hfQ₂) (fun | .inl x => ha₁ x | .inr x => ha₂ x) =
      gluedClosedClass cP₁ cQ₁ hP₁ hQ₁ fP₁ fQ₁ hfP₁ hfQ₁ ha₁ + gluedClosedClass cP₂ cQ₂ hP₂ hQ₂ fP₂ fQ₂ hfP₂ hfQ₂ ha₂ := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let D₁ := fullGluingData cP₁ cQ₁ hP₁ hQ₁; let D₂ := fullGluingData cP₂ cQ₂ hP₂ hQ₂
  let Ds := fullGluingData (cP₁.sum cP₂) (cQ₁.sum cQ₂) hP hQ
  let toF : Ds.GluedManifold → D₁.GluedManifold ⊕ D₂.GluedManifold :=
    Ds.liftMap (Sum.map D₁.ι₁ D₂.ι₁) (Sum.map D₁.ι₂ D₂.ι₂) fun
      | .inl x => congrArg Sum.inl (D₁.ι₁_bdy_eq_ι₂_bdy x) | .inr x => congrArg Sum.inr (D₂.ι₁_bdy_eq_ι₂_bdy x)
  let invF : D₁.GluedManifold ⊕ D₂.GluedManifold → Ds.GluedManifold :=
    Sum.elim (D₁.liftMap (Ds.ι₁ ∘ Sum.inl) (Ds.ι₂ ∘ Sum.inl) fun x ↦ Ds.ι₁_bdy_eq_ι₂_bdy (.inl x))
      (D₂.liftMap (Ds.ι₁ ∘ Sum.inr) (Ds.ι₂ ∘ Sum.inr) fun x ↦ Ds.ι₁_bdy_eq_ι₂_bdy (.inr x))
  have hinv_cm : ContMDiff J J ∞ invF := by
    refine ContMDiff.sumElim (fun z ↦ ?_) (fun z ↦ ?_)
    · rcases D₁.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨x₀⟩ := D₁.nonempty_N_of_mem_U_seam hz
        have hm : ContMDiff J J ∞ (fun p : seamOpen N₁ ↦ (⟨(.inl p.1.1, p.1.2), p.2⟩ : seamOpen (N₁ ⊕ N₂))) := by
          rw [BoundaryCollar.contMDiff_opens_iff]; exact ((ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
        refine contMDiffAt_of_seam_eq D₁ Ds x₀ (.inl x₀) hm hz fun ⟨w, hw⟩ ↦ ?_
        rcases hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · have has : Sum.inl a ∈ Ds.c₁.target := mem_sum_target_inl cP₁ cP₂ ha; refine ⟨Or.inl ⟨.inl a, has, rfl⟩, ?_⟩
          change Ds.seamToFun (.inl x₀) (Ds.ι₁ (.inl a)) = (.inl (D₁.seamToFun x₀ (D₁.ι₁ a)).1, (D₁.seamToFun x₀ (D₁.ι₁ a)).2)
          have hEq : Ds.c₁.symmVal ⟨.inl a, has⟩ = (.inl (D₁.c₁.symmVal ⟨a, ha⟩).1, (D₁.c₁.symmVal ⟨a, ha⟩).2) := symmVal_sum_inl cP₁ cP₂ ha has
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, has, ha, ↓reduceDIte, hEq]
        · have hbs : Sum.inl b ∈ Ds.c₂.target := mem_sum_target_inl cQ₁ cQ₂ hb; refine ⟨Or.inr ⟨.inl b, hbs, rfl⟩, ?_⟩
          change Ds.seamToFun (.inl x₀) (Ds.ι₂ (.inl b)) = (.inl (D₁.seamToFun x₀ (D₁.ι₂ b)).1, (D₁.seamToFun x₀ (D₁.ι₂ b)).2)
          have hEq : Ds.c₂.symmVal ⟨.inl b, hbs⟩ = (.inl (D₁.c₂.symmVal ⟨b, hb⟩).1, (D₁.c₂.symmVal ⟨b, hb⟩).2) := symmVal_sum_inl cQ₁ cQ₂ hb hbs
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hbs, hb, ↓reduceDIte, hEq]
      · let fL : D₁.U₁Open → Ds.U₁Open := fun q ↦ Ds.openEmbedLeftDiffeo ⟨.inl (D₁.openEmbedLeftDiffeo.symm q).1, by
          rintro ⟨x | _, hx⟩; exact (D₁.openEmbedLeftDiffeo.symm q).2 ⟨x, Sum.inl_injective hx⟩; exact Sum.inr_ne_inl hx⟩
        exact contMDiffAt_of_open_eq (φ := fL) (Ds.openEmbedLeftDiffeo.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr
          (ContMDiff.inl.comp (contMDiff_subtype_val.comp D₁.openEmbedLeftDiffeo.symm.contMDiff)))) ⟨a, ha, rfl⟩ fun ⟨_, ⟨a', ha', rfl⟩⟩ ↦ by
          change Ds.ι₁ (.inl a') = Ds.ι₁ (.inl (D₁.openEmbedLeftDiffeo.symm (D₁.openEmbedLeftDiffeo ⟨a', ha'⟩)).1); rw [D₁.openEmbedLeftDiffeo.symm_apply_apply]
      · let fR : D₁.U₂Open → Ds.U₂Open := fun q ↦ Ds.openEmbedRightDiffeo ⟨.inl (D₁.openEmbedRightDiffeo.symm q).1, by
          rintro ⟨x | _, hx⟩; exact (D₁.openEmbedRightDiffeo.symm q).2 ⟨x, Sum.inl_injective hx⟩; exact Sum.inr_ne_inl hx⟩
        exact contMDiffAt_of_open_eq (φ := fR) (Ds.openEmbedRightDiffeo.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr
          (ContMDiff.inl.comp (contMDiff_subtype_val.comp D₁.openEmbedRightDiffeo.symm.contMDiff)))) ⟨b, hb, rfl⟩ fun ⟨_, ⟨b', hb', rfl⟩⟩ ↦ by
          change Ds.ι₂ (.inl b') = Ds.ι₂ (.inl (D₁.openEmbedRightDiffeo.symm (D₁.openEmbedRightDiffeo ⟨b', hb'⟩)).1); rw [D₁.openEmbedRightDiffeo.symm_apply_apply]
    · rcases D₂.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨x₀⟩ := D₂.nonempty_N_of_mem_U_seam hz
        have hm : ContMDiff J J ∞ (fun p : seamOpen N₂ ↦ (⟨(.inr p.1.1, p.1.2), p.2⟩ : seamOpen (N₁ ⊕ N₂))) := by
          rw [BoundaryCollar.contMDiff_opens_iff]; exact ((ContMDiff.inr.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
        refine contMDiffAt_of_seam_eq D₂ Ds x₀ (.inr x₀) hm hz fun ⟨w, hw⟩ ↦ ?_
        rcases hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · have has : Sum.inr a ∈ Ds.c₁.target := mem_sum_target_inr cP₁ cP₂ ha; refine ⟨Or.inl ⟨.inr a, has, rfl⟩, ?_⟩
          change Ds.seamToFun (.inr x₀) (Ds.ι₁ (.inr a)) = (.inr (D₂.seamToFun x₀ (D₂.ι₁ a)).1, (D₂.seamToFun x₀ (D₂.ι₁ a)).2)
          have hEq : Ds.c₁.symmVal ⟨.inr a, has⟩ = (.inr (D₂.c₁.symmVal ⟨a, ha⟩).1, (D₂.c₁.symmVal ⟨a, ha⟩).2) := symmVal_sum_inr cP₁ cP₂ ha has
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, has, ha, ↓reduceDIte, hEq]
        · have hbs : Sum.inr b ∈ Ds.c₂.target := mem_sum_target_inr cQ₁ cQ₂ hb; refine ⟨Or.inr ⟨.inr b, hbs, rfl⟩, ?_⟩
          change Ds.seamToFun (.inr x₀) (Ds.ι₂ (.inr b)) = (.inr (D₂.seamToFun x₀ (D₂.ι₂ b)).1, (D₂.seamToFun x₀ (D₂.ι₂ b)).2)
          have hEq : Ds.c₂.symmVal ⟨.inr b, hbs⟩ = (.inr (D₂.c₂.symmVal ⟨b, hb⟩).1, (D₂.c₂.symmVal ⟨b, hb⟩).2) := symmVal_sum_inr cQ₁ cQ₂ hb hbs
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hbs, hb, ↓reduceDIte, hEq]
      · let fL : D₂.U₁Open → Ds.U₁Open := fun q ↦ Ds.openEmbedLeftDiffeo ⟨.inr (D₂.openEmbedLeftDiffeo.symm q).1, by
          rintro ⟨_ | y, hx⟩; exact Sum.inl_ne_inr hx; exact (D₂.openEmbedLeftDiffeo.symm q).2 ⟨y, Sum.inr_injective hx⟩⟩
        exact contMDiffAt_of_open_eq (φ := fL) (Ds.openEmbedLeftDiffeo.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr
          (ContMDiff.inr.comp (contMDiff_subtype_val.comp D₂.openEmbedLeftDiffeo.symm.contMDiff)))) ⟨a, ha, rfl⟩ fun ⟨_, ⟨a', ha', rfl⟩⟩ ↦ by
          change Ds.ι₁ (.inr a') = Ds.ι₁ (.inr (D₂.openEmbedLeftDiffeo.symm (D₂.openEmbedLeftDiffeo ⟨a', ha'⟩)).1); rw [D₂.openEmbedLeftDiffeo.symm_apply_apply]
      · let fR : D₂.U₂Open → Ds.U₂Open := fun q ↦ Ds.openEmbedRightDiffeo ⟨.inr (D₂.openEmbedRightDiffeo.symm q).1, by
          rintro ⟨_ | y, hx⟩; exact Sum.inl_ne_inr hx; exact (D₂.openEmbedRightDiffeo.symm q).2 ⟨y, Sum.inr_injective hx⟩⟩
        exact contMDiffAt_of_open_eq (φ := fR) (Ds.openEmbedRightDiffeo.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr
          (ContMDiff.inr.comp (contMDiff_subtype_val.comp D₂.openEmbedRightDiffeo.symm.contMDiff)))) ⟨b, hb, rfl⟩ fun ⟨_, ⟨b', hb', rfl⟩⟩ ↦ by
          change Ds.ι₂ (.inr b') = Ds.ι₂ (.inr (D₂.openEmbedRightDiffeo.symm (D₂.openEmbedRightDiffeo ⟨b', hb'⟩)).1); rw [D₂.openEmbedRightDiffeo.symm_apply_apply]
  have hto_cm : ContMDiff J J ∞ toF := fun z ↦ by
    rcases Ds.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨x₀⟩ := Ds.nonempty_N_of_mem_U_seam hz
      let splitS : seamOpen (N₁ ⊕ N₂) → D₁.GluedManifold ⊕ D₂.GluedManifold := fun p ↦
        match p.1.1 with | .inl x => .inl (D₁.seamInvFun x (x, p.1.2)) | .inr y => .inr (D₂.seamInvFun y (y, p.1.2))
      have hsplitS : ContMDiff J J ∞ splitS := fun p ↦ by
        rcases hp : p.1.1 with x | y
        · have hopen : IsOpen {q : seamOpen (N₁ ⊕ N₂) | q.1.1 ∈ Set.range (@Sum.inl N₁ N₂)} :=
            (isOpen_range_inl.preimage continuous_fst).preimage continuous_subtype_val
          let proj : seamOpen (N₁ ⊕ N₂) → seamOpen N₁ := fun q ↦ ⟨(Sum.elim id (fun _ ↦ x) q.1.1, q.1.2), q.2⟩
          have hproj : ContMDiff J J ∞ proj := by
            rw [BoundaryCollar.contMDiff_opens_iff]
            exact (((contMDiff_id.sumElim contMDiff_const).comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
          refine (ContMDiff.inl.comp (contMDiff_subtype_val.comp ((seamDiffeo D₁ x).symm.contMDiff.comp hproj))).contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds ⟨x, hp.symm⟩] with q ⟨x', hx'⟩
          change splitS q = Sum.inl (D₁.seamInvFun x (Sum.elim id (fun _ ↦ x) q.1.1, q.1.2))
          simp only [splitS, ← hx', Sum.elim_inl, id_eq]; exact congrArg Sum.inl (seamInvFun_indep D₁ x' x x' q.2)
        · have hopen : IsOpen {q : seamOpen (N₁ ⊕ N₂) | q.1.1 ∈ Set.range (@Sum.inr N₁ N₂)} :=
            (isOpen_range_inr.preimage continuous_fst).preimage continuous_subtype_val
          let proj : seamOpen (N₁ ⊕ N₂) → seamOpen N₂ := fun q ↦ ⟨(Sum.elim (fun _ ↦ y) id q.1.1, q.1.2), q.2⟩
          have hproj : ContMDiff J J ∞ proj := by
            rw [BoundaryCollar.contMDiff_opens_iff]
            exact (((contMDiff_const.sumElim contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
          refine (ContMDiff.inr.comp (contMDiff_subtype_val.comp ((seamDiffeo D₂ y).symm.contMDiff.comp hproj))).contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds ⟨y, hp.symm⟩] with q ⟨y', hy'⟩
          change splitS q = Sum.inr (D₂.seamInvFun y (Sum.elim (fun _ ↦ y) id q.1.1, q.1.2))
          simp only [splitS, ← hy', Sum.elim_inr, id_eq]; exact congrArg Sum.inr (seamInvFun_indep D₂ y' y y' q.2)
      refine (contMDiffAt_subtype_iff (U := gluedSeamOpen Ds) (f := toF) (x := ⟨z, hz⟩)).mp
        ((hsplitS.comp (seamDiffeo Ds x₀).contMDiff).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨w, hw⟩ ↦ ?_))
      rcases hw with ⟨a | a, ha, rfl⟩ | ⟨b | b, hb, rfl⟩
      · rcases (cP₁.sum_target_subset cP₂) ha with ⟨a', ha', h2⟩ | ⟨_, _, h2⟩
        · cases Sum.inl_injective h2; have ha₁ : a ∈ D₁.c₁.target := ha'
          have hsym : Ds.c₁.symmVal ⟨.inl a, ha⟩ = (.inl (D₁.c₁.symmVal ⟨a, ha₁⟩).1, (D₁.c₁.symmVal ⟨a, ha₁⟩).2) := symmVal_sum_inl cP₁ cP₂ ha' ha
          have h1 : D₁.seamInvFun (D₁.c₁.symmVal ⟨a, ha₁⟩).1 (D₁.seamToFun (D₁.c₁.symmVal ⟨a, ha₁⟩).1 (D₁.ι₁ a)) = D₁.ι₁ a :=
            (D₁.seamHomeo _).left_inv (Or.inl ⟨a, ha₁, rfl⟩)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha₁, ↓reduceDIte] at h1
          dsimp only [Function.comp_apply, splitS, seamDiffeo_val, toF, GluingData.liftMap_ι₁]
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, ↓reduceDIte, hsym]; exact congrArg Sum.inl h1.symm
        · exact (Sum.inr_ne_inl h2).elim
      · rcases (cP₁.sum_target_subset cP₂) ha with ⟨_, _, h2⟩ | ⟨a', ha', h2⟩
        · exact (Sum.inl_ne_inr h2).elim
        · cases Sum.inr_injective h2; have ha₂ : a ∈ D₂.c₁.target := ha'
          have hsym : Ds.c₁.symmVal ⟨.inr a, ha⟩ = (.inr (D₂.c₁.symmVal ⟨a, ha₂⟩).1, (D₂.c₁.symmVal ⟨a, ha₂⟩).2) := symmVal_sum_inr cP₁ cP₂ ha' ha
          have h1 : D₂.seamInvFun (D₂.c₁.symmVal ⟨a, ha₂⟩).1 (D₂.seamToFun (D₂.c₁.symmVal ⟨a, ha₂⟩).1 (D₂.ι₁ a)) = D₂.ι₁ a :=
            (D₂.seamHomeo _).left_inv (Or.inl ⟨a, ha₂, rfl⟩)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha₂, ↓reduceDIte] at h1
          dsimp only [Function.comp_apply, splitS, seamDiffeo_val, toF, GluingData.liftMap_ι₁]
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, ↓reduceDIte, hsym]; exact congrArg Sum.inr h1.symm
      · rcases (cQ₁.sum_target_subset cQ₂) hb with ⟨b', hb', h2⟩ | ⟨_, _, h2⟩
        · cases Sum.inl_injective h2; have hb₁ : b ∈ D₁.c₂.target := hb'
          have hsym : Ds.c₂.symmVal ⟨.inl b, hb⟩ = (.inl (D₁.c₂.symmVal ⟨b, hb₁⟩).1, (D₁.c₂.symmVal ⟨b, hb₁⟩).2) := symmVal_sum_inl cQ₁ cQ₂ hb' hb
          have h1 : D₁.seamInvFun (D₁.c₂.symmVal ⟨b, hb₁⟩).1 (D₁.seamToFun (D₁.c₂.symmVal ⟨b, hb₁⟩).1 (D₁.ι₂ b)) = D₁.ι₂ b :=
            (D₁.seamHomeo _).left_inv (Or.inr ⟨b, hb₁, rfl⟩)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb₁, ↓reduceDIte] at h1
          dsimp only [Function.comp_apply, splitS, seamDiffeo_val, toF, GluingData.liftMap_ι₂]
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb, ↓reduceDIte, hsym]; exact congrArg Sum.inl h1.symm
        · exact (Sum.inr_ne_inl h2).elim
      · rcases (cQ₁.sum_target_subset cQ₂) hb with ⟨_, _, h2⟩ | ⟨b', hb', h2⟩
        · exact (Sum.inl_ne_inr h2).elim
        · cases Sum.inr_injective h2; have hb₂ : b ∈ D₂.c₂.target := hb'
          have hsym : Ds.c₂.symmVal ⟨.inr b, hb⟩ = (.inr (D₂.c₂.symmVal ⟨b, hb₂⟩).1, (D₂.c₂.symmVal ⟨b, hb₂⟩).2) := symmVal_sum_inr cQ₁ cQ₂ hb' hb
          have h1 : D₂.seamInvFun (D₂.c₂.symmVal ⟨b, hb₂⟩).1 (D₂.seamToFun (D₂.c₂.symmVal ⟨b, hb₂⟩).1 (D₂.ι₂ b)) = D₂.ι₂ b :=
            (D₂.seamHomeo _).left_inv (Or.inr ⟨b, hb₂, rfl⟩)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb₂, ↓reduceDIte] at h1
          dsimp only [Function.comp_apply, splitS, seamDiffeo_val, toF, GluingData.liftMap_ι₂]
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb, ↓reduceDIte, hsym]; exact congrArg Sum.inr h1.symm
    · have hfU : ContMDiff J J ∞ (fun p : Ds.complBdy₁Open ↦ Sum.map D₁.ι₁ D₂.ι₁ p.1) := contMDiff_on_sum_open
        (fun a' ha' ↦ (contMDiffAt_subtype_iff (U := D₁.complBdy₁Open) (x := ⟨a', fun ⟨x, hx⟩ ↦ ha' ⟨.inl x, by rw [← hx]; rfl⟩⟩)).mp
          (ContMDiff.inl.comp (contMDiff_subtype_val.comp D₁.openEmbedLeftDiffeo.contMDiff)).contMDiffAt)
        (fun a' ha' ↦ (contMDiffAt_subtype_iff (U := D₂.complBdy₁Open) (x := ⟨a', fun ⟨y, hy⟩ ↦ ha' ⟨.inr y, by rw [← hy]; rfl⟩⟩)).mp
          (ContMDiff.inr.comp (contMDiff_subtype_val.comp D₂.openEmbedLeftDiffeo.contMDiff)).contMDiffAt)
      refine (contMDiffAt_subtype_iff (U := Ds.U₁Open) (f := toF) (x := ⟨Ds.ι₁ a, ⟨a, ha, rfl⟩⟩)).mp
        ((hfU.comp Ds.openEmbedLeftDiffeo.symm.contMDiff).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨_, ⟨a', ha', rfl⟩⟩ ↦ by
          change Sum.map D₁.ι₁ D₂.ι₁ a' = Sum.map D₁.ι₁ D₂.ι₁ (Ds.openEmbedLeftDiffeo.symm (Ds.openEmbedLeftDiffeo ⟨a', ha'⟩)).1
          rw [congrArg Subtype.val (Ds.openEmbedLeftDiffeo.symm_apply_apply _)]))
    · have hfU : ContMDiff J J ∞ (fun p : Ds.complBdy₂Open ↦ Sum.map D₁.ι₂ D₂.ι₂ p.1) := contMDiff_on_sum_open
        (fun b' hb' ↦ (contMDiffAt_subtype_iff (U := D₁.complBdy₂Open) (x := ⟨b', fun ⟨x, hx⟩ ↦ hb' ⟨.inl x, by rw [← hx]; rfl⟩⟩)).mp
          (ContMDiff.inl.comp (contMDiff_subtype_val.comp D₁.openEmbedRightDiffeo.contMDiff)).contMDiffAt)
        (fun b' hb' ↦ (contMDiffAt_subtype_iff (U := D₂.complBdy₂Open) (x := ⟨b', fun ⟨y, hy⟩ ↦ hb' ⟨.inr y, by rw [← hy]; rfl⟩⟩)).mp
          (ContMDiff.inr.comp (contMDiff_subtype_val.comp D₂.openEmbedRightDiffeo.contMDiff)).contMDiffAt)
      refine (contMDiffAt_subtype_iff (U := Ds.U₂Open) (f := toF) (x := ⟨Ds.ι₂ b, ⟨b, hb, rfl⟩⟩)).mp
        ((hfU.comp Ds.openEmbedRightDiffeo.symm.contMDiff).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨_, ⟨b', hb', rfl⟩⟩ ↦ by
          change Sum.map D₁.ι₂ D₂.ι₂ b' = Sum.map D₁.ι₂ D₂.ι₂ (Ds.openEmbedRightDiffeo.symm (Ds.openEmbedRightDiffeo ⟨b', hb'⟩)).1
          rw [congrArg Subtype.val (Ds.openEmbedRightDiffeo.symm_apply_apply _)]))
  let φ : Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) (EmptyBdyClosed d Ds.GluedManifold (boundary_fullGluingData (cP₁.sum cP₂) (cQ₁.sum cQ₂) hP hQ))
      (EmptyBdyClosed d D₁.GluedManifold (boundary_fullGluingData cP₁ cQ₁ hP₁ hQ₁) ⊕ EmptyBdyClosed d D₂.GluedManifold (boundary_fullGluingData cP₂ cQ₂ hP₂ hQ₂)) ∞ :=
    { toEquiv :=
        { toFun := fun p ↦ Sum.map EmptyBdyClosed.mk EmptyBdyClosed.mk (toF p.val)
          invFun := fun q ↦ ⟨invF (Sum.map EmptyBdyClosed.val EmptyBdyClosed.val q)⟩
          left_inv := fun ⟨p⟩ ↦ by apply EmptyBdyClosed.ext; exact Quotient.inductionOn' p fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
          right_inv := fun
            | .inl ⟨p⟩ => Quotient.inductionOn' p fun | .inl _ => rfl | .inr _ => rfl
            | .inr ⟨p⟩ => Quotient.inductionOn' p fun | .inl _ => rfl | .inr _ => rfl }
      contMDiff_toFun := by rw [EmptyBdyClosed.contMDiff_from_iff]; exact ((ContMDiff.inl.comp (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id)).sumElim (ContMDiff.inr.comp (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id))).comp hto_cm
      contMDiff_invFun := by rw [EmptyBdyClosed.contMDiff_to_iff]; exact hinv_cm.comp ((ContMDiff.inl.comp (EmptyBdyClosed.contMDiff_to_iff.mp contMDiff_id)).sumElim (ContMDiff.inr.comp (EmptyBdyClosed.contMDiff_to_iff.mp contMDiff_id))) }
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph φ fun ⟨z⟩ ↦ Quotient.inductionOn' z fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl⟩

end GluingIdentities
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
