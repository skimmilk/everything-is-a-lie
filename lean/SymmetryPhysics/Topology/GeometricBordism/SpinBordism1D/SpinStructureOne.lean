/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothDoubleCover
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Oriented 1-Manifolds and 1-Dimensional Spin Structures

Defines compact Hausdorff boundaryless oriented smooth 1-manifolds (`OrientedSmoothManifold1`),
1-dimensional spin structures (`SpinStructure1`), the standard oriented smooth circle
`orientedSmoothSphere1` with its orientation-reversing reflection `reflS1`, the two concrete
spin structures on `S¹` (`lieSpinCircle` and `boundingSpinCircle`), connectedness of `S¹`, and
the proof that `lieSpinCircle` and `boundingSpinCircle` are non-isomorphic.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Oriented Smooth 1-Manifolds -/

/-- The scalar derivative of a map `ℝ¹ → ℝ¹` at `y`. -/
def deriv1 (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (fderiv ℝ f y (EuclideanSpace.single 0 1)) 0

/-- A compact Hausdorff boundaryless oriented smooth 1-manifold equipped with an explicit
positively-oriented subatlas. -/
structure OrientedSmoothManifold1.{u} where
  M : Type u
  [topSpace : TopologicalSpace M]
  [t2Space : T2Space M]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [isManifold : IsManifold (𝓡 1) ∞ M]
  [compactSpace : CompactSpace M]
  orientAtlas : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1)))
  orientAtlas_subset : orientAtlas ⊆ IsManifold.maximalAtlas (𝓡 1) ∞ M
  orientAtlas_cover : ∀ x : M, ∃ e ∈ orientAtlas, x ∈ e.source
  orientAtlas_pos : ∀ e₁ ∈ orientAtlas, ∀ e₂ ∈ orientAtlas,
    ∀ y ∈ (e₁.symm.trans e₂).source, 0 < deriv1 (e₁.symm.trans e₂) y

namespace OrientedSmoothManifold1

instance (X : OrientedSmoothManifold1) : TopologicalSpace X.M := X.topSpace
instance (X : OrientedSmoothManifold1) : T2Space X.M := X.t2Space
instance (X : OrientedSmoothManifold1) : ChartedSpace (EuclideanSpace ℝ (Fin 1)) X.M := X.chartedSpace
instance (X : OrientedSmoothManifold1) : IsManifold (𝓡 1) ∞ X.M := X.isManifold
instance (X : OrientedSmoothManifold1) : CompactSpace X.M := X.compactSpace

/-- Orientation-preserving diffeomorphism `X.M ≃ₘ^∞ Y.M` (`deriv1 > 0` in oriented charts). -/
def IsOrientPreserving {X Y : OrientedSmoothManifold1}
    (φ : Diffeomorph (𝓡 1) (𝓡 1) X.M Y.M ∞) : Prop :=
  ∀ e₁ ∈ X.orientAtlas, ∀ e₂ ∈ Y.orientAtlas,
    ∀ y ∈ e₁.target, e₁.symm y ∈ φ ⁻¹' e₂.source → 0 < deriv1 (e₂ ∘ φ ∘ e₁.symm) y

/-- Orientation-reversing diffeomorphism `X.M ≃ₘ^∞ Y.M` (`deriv1 < 0` in oriented charts). -/
def IsOrientReversing {X Y : OrientedSmoothManifold1}
    (φ : Diffeomorph (𝓡 1) (𝓡 1) X.M Y.M ∞) : Prop :=
  ∀ e₁ ∈ X.orientAtlas, ∀ e₂ ∈ Y.orientAtlas,
    ∀ y ∈ e₁.target, e₁.symm y ∈ φ ⁻¹' e₂.source → deriv1 (e₂ ∘ φ ∘ e₁.symm) y < 0

/-- Negate the target coordinate of a 1D chart `e`. -/
def negChart {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1)) where
  toFun x := -(e x); invFun y := e.symm (-y)
  source := e.source; target := Neg.neg ⁻¹' e.target
  map_source' x hx := by change -(-(e x)) ∈ e.target; rw [neg_neg]; exact e.map_source hx
  map_target' _ hy := e.map_target hy
  left_inv' x hx := by simp [e.left_inv hx]
  right_inv' y hy := by simp [e.right_inv hy]
  open_source := e.open_source; open_target := e.open_target.preimage continuous_neg
  continuousOn_toFun := continuous_neg.comp_continuousOn e.continuousOn_toFun
  continuousOn_invFun := e.continuousOn_invFun.comp continuous_neg.continuousOn (fun _ hy ↦ hy)

/-- Reverse the orientation of an `OrientedSmoothManifold1` by negating chart coordinates. -/
def reverse (X : OrientedSmoothManifold1.{u}) : OrientedSmoothManifold1.{u} where
  M := X.M
  orientAtlas := negChart '' X.orientAtlas
  orientAtlas_subset := by
    rintro _ ⟨e, he, rfl⟩
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact contDiff_neg.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he))
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he)).comp
        contDiff_neg.contMDiff.contMDiffOn (fun _ hy ↦ hy)
  orientAtlas_cover x := let ⟨e, he, hx⟩ := X.orientAtlas_cover x; ⟨negChart e, ⟨e, he, rfl⟩, hx⟩
  orientAtlas_pos := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ y hy
    have hy' : -y ∈ (e₁.symm.trans e₂).source := ⟨hy.1, hy.2⟩
    have hpos := X.orientAtlas_pos e₁ he₁ e₂ he₂ (-y) hy'
    have hmd : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source :=
      (contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he₂)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he₁)).mono inter_subset_left) (fun _ h ↦ h.2)
    have hdiff : DifferentiableAt ℝ (e₁.symm.trans e₂) (-y) :=
      ((contMDiffOn_iff_contDiffOn.mp hmd).contDiffAt
        ((e₁.symm.trans e₂).open_source.mem_nhds hy')).differentiableAt (by simp)
    have hneg : ∀ z : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ -w) (-(ContinuousLinearMap.id ℝ _)) z :=
      fun z ↦ (hasFDerivAt_id z).neg
    have hcomp : HasFDerivAt (fun z ↦ -((e₁.symm.trans e₂) (-z)))
        ((-(ContinuousLinearMap.id ℝ _)).comp
          ((fderiv ℝ (e₁.symm.trans e₂) (-y)).comp (-(ContinuousLinearMap.id ℝ _)))) y :=
      (hneg _).comp y (hdiff.hasFDerivAt.comp y (hneg y))
    have hEq : (fun z ↦ -((e₁.symm.trans e₂) (-z))) = ((negChart e₁).symm.trans (negChart e₂)) := rfl
    rw [← hEq]; unfold deriv1; rw [hcomp.fderiv]; simpa [deriv1] using hpos

/-- Empty oriented 1-manifold `PEmpty`. -/
def empty : OrientedSmoothManifold1.{u} :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) PEmpty.{u + 1} := ChartedSpace.empty _ PEmpty.{u + 1}
  { M := PEmpty.{u + 1}, isManifold := by apply isManifold_of_contDiffOn; intro e _ he; exact he.elim
    orientAtlas := ∅, orientAtlas_subset := empty_subset _
    orientAtlas_cover := fun e ↦ e.elim, orientAtlas_pos := fun _ h ↦ h.elim }

private def inlChart (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e : OpenPartialHomeomorph M₁ (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph (M₁ ⊕ M₂) (EuclideanSpace ℝ (Fin 1)) where
  toFun := Sum.elim e (fun _ ↦ 0); invFun y := .inl (e.symm y)
  source := Sum.inl '' e.source; target := e.target
  map_source' := by rintro _ ⟨x, hx, rfl⟩; exact e.map_source hx
  map_target' y hy := ⟨e.symm y, e.map_target hy, rfl⟩
  left_inv' := by rintro _ ⟨x, hx, rfl⟩; simp [e.left_inv hx]
  right_inv' _ hy := e.right_inv hy
  open_source := isOpenMap_inl _ e.open_source; open_target := e.open_target
  continuousOn_toFun := by
    rintro _ ⟨x, hx, rfl⟩
    refine (((e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hx)).comp
      (continuous_id.sumElim continuous_const : Continuous (Sum.elim id (fun _ : M₂ ↦ x))).continuousAt).congr ?_).continuousWithinAt
    filter_upwards [isOpen_range_inl.mem_nhds ⟨x, rfl⟩] with z hz; rcases hz with ⟨_, rfl⟩; rfl
  continuousOn_invFun := continuous_inl.comp_continuousOn e.continuousOn_invFun

private def inrChart (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph (M₁ ⊕ M₂) (EuclideanSpace ℝ (Fin 1)) where
  toFun := Sum.elim (fun _ ↦ 0) e; invFun y := .inr (e.symm y)
  source := Sum.inr '' e.source; target := e.target
  map_source' := by rintro _ ⟨y, hy, rfl⟩; exact e.map_source hy
  map_target' y hy := ⟨e.symm y, e.map_target hy, rfl⟩
  left_inv' := by rintro _ ⟨y, hy, rfl⟩; simp [e.left_inv hy]
  right_inv' _ hy := e.right_inv hy
  open_source := isOpenMap_inr _ e.open_source; open_target := e.open_target
  continuousOn_toFun := by
    rintro _ ⟨y, hy, rfl⟩
    refine (((e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hy)).comp
      (continuous_const.sumElim continuous_id : Continuous (Sum.elim (fun _ : M₁ ↦ y) id)).continuousAt).congr ?_).continuousWithinAt
    filter_upwards [isOpen_range_inr.mem_nhds ⟨y, rfl⟩] with z hz; rcases hz with ⟨_, rfl⟩; rfl
  continuousOn_invFun := continuous_inr.comp_continuousOn e.continuousOn_invFun

/-- Disjoint union of two oriented smooth 1-manifolds. -/
def sum (X Y : OrientedSmoothManifold1.{u}) : OrientedSmoothManifold1.{u} where
  M := X.M ⊕ Y.M
  orientAtlas := inlChart X.M Y.M '' X.orientAtlas ∪ inrChart X.M Y.M '' Y.orientAtlas
  orientAtlas_subset := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        have h1 := (contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he)).contMDiffAt (e.open_source.mem_nhds hx)
        have h2 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (e ∘ Sum.elim id (fun _ : Y.M ↦ x)) (.inl x) :=
          h1.comp (.inl x) (contMDiff_id.sumElim contMDiff_const).contMDiffAt
        refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [isOpen_range_inl.mem_nhds ⟨x, rfl⟩] with z hz
        rcases hz with ⟨_, rfl⟩; rfl
      · exact ContMDiff.inl.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he))
    · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        have h1 := (contMDiffOn_of_mem_maximalAtlas (Y.orientAtlas_subset he)).contMDiffAt (e.open_source.mem_nhds hy)
        have h2 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (e ∘ Sum.elim (fun _ : X.M ↦ y) id) (.inr y) :=
          h1.comp (.inr y) (contMDiff_const.sumElim contMDiff_id).contMDiffAt
        refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [isOpen_range_inr.mem_nhds ⟨y, rfl⟩] with z hz
        rcases hz with ⟨_, rfl⟩; rfl
      · exact ContMDiff.inr.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (Y.orientAtlas_subset he))
  orientAtlas_cover := fun
    | .inl x => let ⟨e, he, hx⟩ := X.orientAtlas_cover x; ⟨_, Or.inl ⟨e, he, rfl⟩, ⟨x, hx, rfl⟩⟩
    | .inr y => let ⟨e, he, hy⟩ := Y.orientAtlas_cover y; ⟨_, Or.inr ⟨e, he, rfl⟩, ⟨y, hy, rfl⟩⟩
  orientAtlas_pos := by
    rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) _ (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩) y hy
    · rcases hy.2 with ⟨x, hx, hEq⟩
      exact X.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy.1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inl_injective hEq]⟩
    · rcases hy.2 with ⟨_, _, hEq⟩; exact (Sum.inr_ne_inl hEq).elim
    · rcases hy.2 with ⟨_, _, hEq⟩; exact (Sum.inl_ne_inr hEq).elim
    · rcases hy.2 with ⟨x, hx, hEq⟩
      exact Y.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy.1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inr_injective hEq]⟩

end OrientedSmoothManifold1

/-- A spin structure on a smooth 1-manifold `M` is a smooth 2-sheeted covering space over `M`. -/
abbrev SpinStructure1.{u} (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] :=
  SmoothDoubleCover.{u} (𝓡 1) M

/-- An isomorphism of 1-dimensional spin structures over `M`. -/
abbrev SpinStructure1Iso.{u} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (P₁ P₂ : SpinStructure1.{u} M) :=
  SmoothDoubleCoverIso.{u} P₁ P₂

/-! ### 2. Concrete Circle Orientation and Spin Structures on `S¹` -/

section CircleSpinStructures

lemma sphere1_sq_sum (z : SmoothSphere 1) : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
  have h : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere z]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h

private lemma sphere1_stereo0_mem (t : ℝ) :
    WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hd : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2, ‖(WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)] :
      EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd.ne']; ring
  rw [hsq, Real.sqrt_one]

/-- Counterclockwise stereographic chart `S¹ \ {(-1, 0)} → ℝ¹`, `(x, y) ↦ y / (1 + x)`. -/
def s1StereoChart0 : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2 ![z.1 1 / (1 + z.1 0)]
  invFun t := ⟨WithLp.toLp 2 ![(1 - (t 0) ^ 2) / (1 + (t 0) ^ 2), 2 * t 0 / (1 + (t 0) ^ 2)],
    sphere1_stereo0_mem (t 0)⟩
  source := {z : SmoothSphere 1 | z.1 0 ≠ -1}; target := univ
  map_source' _ _ := mem_univ _
  map_target' t _ := by
    have hd : (0 : ℝ) < 1 + (t 0) ^ 2 := by positivity
    change (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) ≠ -1
    intro h; rw [div_eq_iff hd.ne'] at h; linarith
  left_inv' z hz := by
    have hx1 : 1 + z.1 0 ≠ 0 := fun h ↦ hz (by linarith)
    have hsq := sphere1_sq_sum z
    have hden : 1 + (z.1 1 / (1 + z.1 0)) ^ 2 = 2 / (1 + z.1 0) := by field_simp [hx1]; nlinarith
    apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    · change (1 - (z.1 1 / (1 + z.1 0)) ^ 2) / (1 + (z.1 1 / (1 + z.1 0)) ^ 2) = z.1 0
      rw [hden]; field_simp [hx1]; nlinarith
    · change 2 * (z.1 1 / (1 + z.1 0)) / (1 + (z.1 1 / (1 + z.1 0)) ^ 2) = z.1 1
      rw [hden]; field_simp [hx1]
  right_inv' t _ := by
    have hd : (0 : ℝ) < 1 + (t 0) ^ 2 := by positivity
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    change (2 * t 0 / (1 + (t 0) ^ 2)) / (1 + (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2)) = t 0
    field_simp [hd.ne']; ring
  open_source := isOpen_ne.preimage ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; rw [Subsingleton.elim i 0]
    exact (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).continuousOn).div
      (continuousOn_const.add (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).continuousOn))
      (fun z hz h ↦ hz (by linarith))
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_induced_rng.mpr ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_const.sub ((EuclideanSpace.proj (0 : Fin 1)).continuous.pow 2)).div
        (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.pow 2)) (fun t ↦ by positivity)
    · exact (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous).div
        (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.pow 2)) (fun t ↦ by positivity)

/-- Counterclockwise stereographic chart `S¹ \ {(1, 0)} → ℝ¹`, `(x, y) ↦ -y / (1 - x)`. -/
def s1StereoChart1 : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1)) where
  toFun z := s1StereoChart0 (-z); invFun t := -(s1StereoChart0.symm t)
  source := {z : SmoothSphere 1 | z.1 0 ≠ 1}; target := univ
  map_source' _ _ := mem_univ _
  map_target' t _ := by
    have hm := s1StereoChart0.map_target (mem_univ t)
    change -((s1StereoChart0.symm t).1 0) ≠ 1; intro h; exact hm (by linarith)
  left_inv' z hz := by
    have hz' : -z ∈ s1StereoChart0.source := by change -(z.1 0) ≠ -1; intro h; exact hz (by linarith)
    simp [s1StereoChart0.left_inv hz']
  right_inv' t _ := by simp [s1StereoChart0.right_inv (mem_univ t)]
  open_source := isOpen_ne.preimage ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := s1StereoChart0.continuousOn_toFun.comp continuous_neg.continuousOn
    (fun z hz ↦ by change -(z.1 0) ≠ -1; intro h; exact hz (by linarith))
  continuousOn_invFun := continuous_neg.comp_continuousOn s1StereoChart0.continuousOn_invFun

private lemma contMDiff_s1Stereo0_inv : ContMDiff (𝓡 1) (𝓡 1) ∞ s1StereoChart0.symm := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have h0 : ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hval : ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ (s1StereoChart0.symm t : EuclideanSpace ℝ (Fin 2))) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (contDiff_const.sub (h0.pow 2)).div (contDiff_const.add (h0.pow 2)) (fun t ↦ by positivity)
    · exact (contDiff_const.mul h0).div (contDiff_const.add (h0.pow 2)) (fun t ↦ by positivity)
  exact hval.contMDiff.codRestrict_sphere (n := 1) (fun t ↦ (s1StereoChart0.symm t).2)

lemma s1StereoChart0_mem_maximalAtlas :
    s1StereoChart0 ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (SmoothSphere 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ contMDiff_s1Stereo0_inv.contMDiffOn
  have hp0 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hf : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![v 1 / (1 + v 0)])
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ≠ -1} := by
    refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro i; rw [Subsingleton.elim i 0]
    exact hp1.contDiffOn.div (contDiffOn_const.add hp0.contDiffOn) (fun v hv h ↦ hv (by linarith))
  exact hf.contMDiffOn.comp (contMDiff_coe_sphere (m := ∞)).contMDiffOn (fun _ hz ↦ hz)

lemma s1StereoChart1_mem_maximalAtlas :
    s1StereoChart1 ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (SmoothSphere 1) :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas s1StereoChart0_mem_maximalAtlas).comp
      (antipodalSphereDiffeomorph 1).contMDiff.contMDiffOn
      (fun z hz ↦ by change -(z.1 0) ≠ -1; intro h; exact hz (by linarith)))
    ((antipodalSphereDiffeomorph 1).contMDiff.comp_contMDiffOn contMDiff_s1Stereo0_inv.contMDiffOn)

private lemma s1Stereo_transition_formula (t : EuclideanSpace ℝ (Fin 1)) (ht : t 0 ≠ 0) :
    (-(2 * t 0 / (1 + (t 0) ^ 2))) / (1 + -((1 - (t 0) ^ 2) / (1 + (t 0) ^ 2))) = -(1 / t 0) := by
  have hd : (0 : ℝ) < 1 + (t 0) ^ 2 := by positivity
  have hden : 1 + -((1 - (t 0) ^ 2) / (1 + (t 0) ^ 2)) = 2 * (t 0) ^ 2 / (1 + (t 0) ^ 2) := by
    field_simp [hd.ne']; ring
  rw [hden]; field_simp [hd.ne', ht]

private lemma deriv1_neg_inv {t : EuclideanSpace ℝ (Fin 1)} (ht : t 0 ≠ 0) :
    0 < deriv1 (fun s : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![-(1 / s 0)]) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / x)) ((t 0 ^ 2)⁻¹) (t 0) := by
    have hinv : HasDerivAt (fun x : ℝ ↦ -(x⁻¹)) (- -(t 0 ^ 2)⁻¹) (t 0) := (hasDerivAt_inv ht).neg
    rw [neg_neg] at hinv
    exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [one_div])
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h2 : HasFDerivAt ((fun x : ℝ ↦ -(1 / x)) ∘ p0) (((t 0 ^ 2)⁻¹ : ℝ) • p0) t :=
    h1.comp_hasFDerivAt t p0.hasFDerivAt
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h3 : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![-(1 / s 0)])
      (emb.comp (((t 0 ^ 2)⁻¹ : ℝ) • p0)) t := by
    rw [show (fun s : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![-(1 / s 0)]) =
      emb ∘ ((fun x : ℝ ↦ -(1 / x)) ∘ p0) by
        funext s; ext i; rw [Subsingleton.elim i 0]; simp [emb, p0]]
    exact emb.hasFDerivAt.comp t h2
  unfold deriv1; rw [h3.fderiv]
  have hval : (emb ((((t 0 ^ 2)⁻¹ : ℝ) • p0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) 0 = (t 0 ^ 2)⁻¹ := by
    simp [emb, p0]
  rw [ContinuousLinearMap.comp_apply, hval]; positivity

/-- The standard counterclockwise oriented smooth 1-manifold structure on `SmoothSphere 1`. -/
abbrev orientedSmoothSphere1 : OrientedSmoothManifold1.{0} where
  M := SmoothSphere 1
  orientAtlas := {s1StereoChart0, s1StereoChart1}
  orientAtlas_subset := by
    rintro e (rfl | rfl); exact s1StereoChart0_mem_maximalAtlas; exact s1StereoChart1_mem_maximalAtlas
  orientAtlas_cover z := by
    by_cases h : z.1 0 = -1
    · exact ⟨s1StereoChart1, Or.inr rfl, by change z.1 0 ≠ 1; linarith⟩
    · exact ⟨s1StereoChart0, Or.inl rfl, h⟩
  orientAtlas_pos := by
    rintro e₁ (rfl | rfl) e₂ (rfl | rfl) y hy
    · have hcongr : (s1StereoChart0.symm.trans s1StereoChart0) =ᶠ[𝓝 y] id := by
        filter_upwards [(s1StereoChart0.symm.trans s1StereoChart0).open_source.mem_nhds hy] with t ht
        exact s1StereoChart0.right_inv ht.1
      unfold deriv1; rw [hcongr.fderiv_eq, fderiv_id]; simp
    · have ht0 : y 0 ≠ 0 := fun h0 ↦ hy.2 (by change (1 - (y 0) ^ 2) / (1 + (y 0) ^ 2) = 1; rw [h0]; norm_num)
      have hcongr : (s1StereoChart0.symm.trans s1StereoChart1) =ᶠ[𝓝 y]
          (fun s : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![-(1 / s 0)]) := by
        filter_upwards [(isOpen_ne.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).mem_nhds ht0] with s hs
        ext i; rw [Subsingleton.elim i 0]; exact s1Stereo_transition_formula s hs
      unfold deriv1; rw [hcongr.fderiv_eq]; exact deriv1_neg_inv ht0
    · have ht0 : y 0 ≠ 0 := fun h0 ↦ hy.2 (by change -((1 - (y 0) ^ 2) / (1 + (y 0) ^ 2)) = -1; rw [h0]; norm_num)
      have hcongr : (s1StereoChart1.symm.trans s1StereoChart0) =ᶠ[𝓝 y]
          (fun s : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![-(1 / s 0)]) := by
        filter_upwards [(isOpen_ne.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).mem_nhds ht0] with s hs
        ext i; rw [Subsingleton.elim i 0]; exact s1Stereo_transition_formula s hs
      unfold deriv1; rw [hcongr.fderiv_eq]; exact deriv1_neg_inv ht0
    · have hcongr : (s1StereoChart1.symm.trans s1StereoChart1) =ᶠ[𝓝 y] id := by
        filter_upwards [(s1StereoChart1.symm.trans s1StereoChart1).open_source.mem_nhds hy] with t ht
        exact s1StereoChart1.right_inv ht.1
      unfold deriv1; rw [hcongr.fderiv_eq, fderiv_id]; simp

/-- The circle `SmoothSphere 1` is connected. -/
instance connectedSpace_smoothSphere_one : ConnectedSpace (SmoothSphere 1) := by
  let γ : ℝ → SmoothSphere 1 := fun θ ↦
    ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)) _
  have hγ_surj : Surjective γ := fun z ↦ by
    have hsq := sphere1_sq_sum z
    have hx : z.1 0 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    let θ := if 0 ≤ z.1 1 then Real.arccos (z.1 0) else -Real.arccos (z.1 0)
    refine ⟨θ, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    fin_cases i
    · by_cases hy : 0 ≤ z.1 1 <;> simp [γ, θ, hy, Real.cos_arccos hx.1 hx.2]
    · by_cases hy : 0 ≤ z.1 1
      · change Real.sin θ = z.1 1; simp only [θ, if_pos hy, Real.sin_arccos]
        rw [show 1 - (z.1 0) ^ 2 = (z.1 1) ^ 2 by linarith, Real.sqrt_sq hy]
      · change Real.sin θ = z.1 1; simp only [θ, if_neg hy, Real.sin_neg, Real.sin_arccos]
        rw [show 1 - (z.1 0) ^ 2 = (z.1 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hy), neg_neg]
  exact hγ_surj.connectedSpace hγ_cont

/-- The reflection `(x, y) ↦ (x, -y)` on `S¹` as a smooth diffeomorphism. -/
def reflS1 : Diffeomorph (𝓡 1) (𝓡 1) (SmoothSphere 1) (SmoothSphere 1) ∞ :=
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let f : SmoothSphere 1 → SmoothSphere 1 := fun z ↦
    ⟨WithLp.toLp 2 ![z.1 0, -z.1 1], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using congrArg Real.sqrt (sphere1_sq_sum z)⟩
  have hf_md : ContMDiff (𝓡 1) (𝓡 1) ∞ f := by
    have hcd : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![v 0, -v 1]) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg)
    exact (hcd.contMDiff.comp (contMDiff_coe_sphere (m := ∞))).codRestrict_sphere (n := 1) _
  { toFun := f, invFun := f
    left_inv := fun z ↦ Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [f])
    right_inv := fun z ↦ Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [f])
    contMDiff_toFun := hf_md, contMDiff_invFun := hf_md }

@[simp] lemma reflS1_val_zero (z : SmoothSphere 1) : (reflS1 z).1 0 = z.1 0 := rfl
@[simp] lemma reflS1_val_one (z : SmoothSphere 1) : (reflS1 z).1 1 = -(z.1 1) := rfl

/-- The Lie-framed (trivial/disconnected) spin structure `S¹ ⊕ S¹ → S¹`. -/
def lieSpinCircle : SpinStructure1 (SmoothSphere 1) := SmoothDoubleCover.trivial

/-- Complex squaring `z ↦ z²` on `SmoothSphere 1`, `(x, y) ↦ (x² - y², 2xy)`. -/
def sqS1 (z : SmoothSphere 1) : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![(z.1 0) ^ 2 - (z.1 1) ^ 2, 2 * z.1 0 * z.1 1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq := sphere1_sq_sum z
    simp [Fin.sum_univ_two, show ((z.1 0) ^ 2 - (z.1 1) ^ 2) ^ 2 + (2 * z.1 0 * z.1 1) ^ 2 = 1 by nlinarith]⟩

/-- Smooth diffeomorphism `ℝℙ¹ ≃ₘ^∞ S¹` descending from `sqS1 : S¹ → S¹`. -/
def rp1ToS1Diffeo : Diffeomorph (𝓡 1) (𝓡 1) (RealProjManifold 1) (SmoothSphere 1) ∞ :=
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let toFun : RealProjManifold 1 → SmoothSphere 1 :=
    Quotient.lift sqS1 fun x y h ↦ by
      rcases h with rfl | rfl; · rfl
      · apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [sqS1]
  let invFun : SmoothSphere 1 → RealProjManifold 1 := fun u ↦
    open Classical in
    if u.1 0 ≠ -1 then (rpAffineChart 1 0).symm (s1StereoChart0 u)
    else (rpAffineChart 1 1).symm (-(s1StereoChart1 u))
  have hto_chart0 : ∀ t : EuclideanSpace ℝ (Fin 1),
      toFun ((rpAffineChart 1 0).symm t) = s1StereoChart0.symm t := fun t ↦ by
    have hne : ‖rpLiftVec 1 0 t‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 1 0 t)
    have hnsq : ‖rpLiftVec 1 0 t‖ ^ 2 = 1 + (t 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, rpLiftVec]
    apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    · change (‖rpLiftVec 1 0 t‖⁻¹ * 1) ^ 2 - (‖rpLiftVec 1 0 t‖⁻¹ * t 0) ^ 2 = (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2)
      rw [← hnsq]; field_simp [hne]
    · change 2 * (‖rpLiftVec 1 0 t‖⁻¹ * 1) * (‖rpLiftVec 1 0 t‖⁻¹ * t 0) = 2 * t 0 / (1 + (t 0) ^ 2)
      rw [← hnsq]; field_simp [hne]
  have hto_chart1 : ∀ t : EuclideanSpace ℝ (Fin 1),
      toFun ((rpAffineChart 1 1).symm t) = s1StereoChart1.symm (-t) := fun t ↦ by
    have hne : ‖rpLiftVec 1 1 t‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 1 1 t)
    have h0 : rpLiftVec 1 1 t 0 = t 0 := rpLiftVec_apply_succAbove 1 1 t 0
    have h1 : rpLiftVec 1 1 t 1 = 1 := rpLiftVec_apply_self 1 1 t
    have hnsq : ‖rpLiftVec 1 1 t‖ ^ 2 = 1 + (t 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h0]; ring
    apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    · change (‖rpLiftVec 1 1 t‖⁻¹ * rpLiftVec 1 1 t 0) ^ 2 - (‖rpLiftVec 1 1 t‖⁻¹ * rpLiftVec 1 1 t 1) ^ 2 =
        -((1 - (-t 0) ^ 2) / (1 + (-t 0) ^ 2))
      rw [h0, h1, neg_sq, ← hnsq]; field_simp [hne]; ring
    · change 2 * (‖rpLiftVec 1 1 t‖⁻¹ * rpLiftVec 1 1 t 0) * (‖rpLiftVec 1 1 t‖⁻¹ * rpLiftVec 1 1 t 1) =
        -(2 * (-t 0) / (1 + (-t 0) ^ 2))
      rw [h0, h1, neg_sq, ← hnsq]; field_simp [hne]
  have hinv_eq1 : ∀ u : SmoothSphere 1, u.1 0 ≠ 1 →
      invFun u = (rpAffineChart 1 1).symm (-(s1StereoChart1 u)) := fun u hu1 ↦ by
    by_cases hu0 : u.1 0 ≠ -1
    · simp only [invFun, if_pos hu0]
      have ht0 : s1StereoChart0 u 0 ≠ 0 := fun h0 ↦ by
        have hu1_0 : u.1 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right (fun h ↦ hu0 (by linarith))
        have hsq := sphere1_sq_sum u; rw [hu1_0] at hsq
        rcases sq_eq_one_iff.mp (by linarith : (u.1 0) ^ 2 = 1) with h1 | hm1
        exacts [hu1 h1, hu0 hm1]
      have hsrc : (rpAffineChart 1 0).symm (s1StereoChart0 u) ∈ (rpAffineChart 1 1).source := by
        change ‖rpLiftVec 1 0 (s1StereoChart0 u)‖⁻¹ * rpLiftVec 1 0 (s1StereoChart0 u) 1 ≠ 0
        have h1 : rpLiftVec 1 0 (s1StereoChart0 u) 1 = s1StereoChart0 u 0 := rpLiftVec_apply_succAbove 1 0 _ 0
        rw [h1]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 1 0 _))) ht0
      have htran : (rpAffineChart 1 1) ((rpAffineChart 1 0).symm (s1StereoChart0 u)) = -(s1StereoChart1 u) := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (rpAffineChart_transition_eq 1 0 1 (s1StereoChart0 u))
        have h2 := s1Stereo_transition_formula (s1StereoChart0 u) ht0
        have h3 : (s1StereoChart1 u) 0 =
            (-(2 * s1StereoChart0 u 0 / (1 + (s1StereoChart0 u 0) ^ 2))) /
              (1 + -((1 - (s1StereoChart0 u 0) ^ 2) / (1 + (s1StereoChart0 u 0) ^ 2))) := by
          conv_lhs => rw [← s1StereoChart0.left_inv hu0]
          rfl
        apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
        change ((rpAffineChart 1 0).symm.trans (rpAffineChart 1 1)) (s1StereoChart0 u) 0 = -(s1StereoChart1 u 0)
        rw [h1, h3, h2]
        have hnum : rpLiftVec 1 0 (s1StereoChart0 u) ((1 : Fin 2).succAbove 0) = 1 := rpLiftVec_apply_self 1 0 _
        have hden : rpLiftVec 1 0 (s1StereoChart0 u) (1 : Fin 2) = s1StereoChart0 u 0 := rpLiftVec_apply_succAbove 1 0 _ 0
        change rpLiftVec 1 0 (s1StereoChart0 u) ((1 : Fin 2).succAbove 0) /
          rpLiftVec 1 0 (s1StereoChart0 u) (1 : Fin 2) = -(-(1 / s1StereoChart0 u 0))
        rw [hnum, hden, neg_neg]
      rw [← htran, (rpAffineChart 1 1).left_inv hsrc]
    · simp only [invFun, if_neg hu0]
  { toFun := toFun, invFun := invFun
    left_inv := fun p ↦ by
      obtain ⟨i, hi⟩ := rpAffineChart_exists_mem 1 p
      fin_cases i
      · have h0 : toFun p = s1StereoChart0.symm (rpAffineChart 1 0 p) := by
          rw [← hto_chart0, (rpAffineChart 1 0).left_inv hi]
        have hne : (toFun p).1 0 ≠ -1 := h0 ▸ (s1StereoChart0.map_target (mem_univ _))
        dsimp only [invFun]; rw [if_pos hne, h0, s1StereoChart0.right_inv (mem_univ _), (rpAffineChart 1 0).left_inv hi]
      · have h1 : toFun p = s1StereoChart1.symm (-(rpAffineChart 1 1 p)) := by
          rw [← hto_chart1, (rpAffineChart 1 1).left_inv hi]
        have hne : (toFun p).1 0 ≠ 1 := h1 ▸ (s1StereoChart1.map_target (mem_univ _))
        rw [hinv_eq1 _ hne, h1, s1StereoChart1.right_inv (mem_univ _), neg_neg, (rpAffineChart 1 1).left_inv hi]
    right_inv := fun u ↦ by
      by_cases hu0 : u.1 0 ≠ -1
      · dsimp only [invFun]; rw [if_pos hu0, hto_chart0, s1StereoChart0.left_inv hu0]
      · have hu1 : u.1 0 ≠ 1 := fun h ↦ hu0 (by linarith)
        rw [hinv_eq1 u hu1, hto_chart1, neg_neg, s1StereoChart1.left_inv hu1]
    contMDiff_toFun := fun p ↦ by
      obtain ⟨i, hi⟩ := rpAffineChart_exists_mem 1 p
      fin_cases i
      · have hAt := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞)
          (IsManifold.subset_maximalAtlas (I := 𝓡 1) (n := ∞) (⟨0, rfl⟩ :
            rpAffineChart 1 0 ∈ atlas _ (RealProjManifold 1)))).contMDiffAt ((rpAffineChart 1 0).open_source.mem_nhds hi)
        exact (contMDiff_s1Stereo0_inv.contMDiffAt.comp p hAt).congr_of_eventuallyEq (by
          filter_upwards [(rpAffineChart 1 0).open_source.mem_nhds hi] with q hq
          change toFun q = s1StereoChart0.symm (rpAffineChart 1 0 q)
          rw [← hto_chart0, (rpAffineChart 1 0).left_inv hq])
      · have hAt := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞)
          (IsManifold.subset_maximalAtlas (I := 𝓡 1) (n := ∞) (⟨1, rfl⟩ :
            rpAffineChart 1 1 ∈ atlas _ (RealProjManifold 1)))).contMDiffAt ((rpAffineChart 1 1).open_source.mem_nhds hi)
        have hinv1 : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun t ↦ s1StereoChart1.symm (-t)) :=
          (antipodalSphereDiffeomorph 1).contMDiff.comp (contMDiff_s1Stereo0_inv.comp contDiff_neg.contMDiff)
        exact (hinv1.contMDiffAt.comp p hAt).congr_of_eventuallyEq (by
          filter_upwards [(rpAffineChart 1 1).open_source.mem_nhds hi] with q hq
          change toFun q = s1StereoChart1.symm (-(rpAffineChart 1 1 q))
          rw [← hto_chart1, (rpAffineChart 1 1).left_inv hq])
    contMDiff_invFun := fun u ↦ by
      by_cases hu0 : u.1 0 ≠ -1
      · have hch0 : rpAffineChart 1 0 ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (RealProjManifold 1) :=
          IsManifold.subset_maximalAtlas ⟨0, rfl⟩
        have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas hch0).contMDiffAt
          ((rpAffineChart 1 0).open_target.mem_nhds (mem_univ _))).comp u
          ((contMDiffOn_of_mem_maximalAtlas s1StereoChart0_mem_maximalAtlas).contMDiffAt
            (s1StereoChart0.open_source.mem_nhds hu0))
        exact h1.congr_of_eventuallyEq (by
          filter_upwards [s1StereoChart0.open_source.mem_nhds hu0] with v hv
          have hv' : v.1 0 ≠ -1 := hv
          change invFun v = (rpAffineChart 1 0).symm (s1StereoChart0 v); dsimp only [invFun]; rw [if_pos hv'])
      · have hu1 : u.1 0 ≠ 1 := fun h ↦ hu0 (by linarith)
        have hch1 : rpAffineChart 1 1 ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (RealProjManifold 1) :=
          IsManifold.subset_maximalAtlas ⟨1, rfl⟩
        have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas hch1).contMDiffAt
          ((rpAffineChart 1 1).open_target.mem_nhds (mem_univ _))).comp u
          (contDiff_neg.contMDiff.contMDiffAt.comp u
            ((contMDiffOn_of_mem_maximalAtlas s1StereoChart1_mem_maximalAtlas).contMDiffAt
              (s1StereoChart1.open_source.mem_nhds hu1)))
        exact h1.congr_of_eventuallyEq (by
          filter_upwards [s1StereoChart1.open_source.mem_nhds hu1] with v hv
          exact hinv_eq1 v hv) }

@[simp] lemma rp1ToS1Diffeo_rpProj (z : SmoothSphere 1) : rp1ToS1Diffeo (rpProj 1 z) = sqS1 z := rfl

/-- The bounding (connected/nontrivial) spin structure `S¹ → S¹`, `z ↦ z²`, `deck z = -z`. -/
def boundingSpinCircle : SpinStructure1 (SmoothSphere 1) where
  Total := SmoothSphere 1; proj := sqS1
  isLocalDiffeomorph_proj := fun z ↦ by
    have hcomp : sqS1 = rp1ToS1Diffeo ∘ rpProj 1 := funext fun w ↦ (rp1ToS1Diffeo_rpProj w).symm
    rw [hcomp]
    exact (isLocalDiffeomorph_rpProj 1 z).comp (𝓡 1) (SmoothSphere 1)
      (rp1ToS1Diffeo.isLocalDiffeomorph (rpProj 1 z))
  proj_surjective := by
    have hcomp : sqS1 = rp1ToS1Diffeo ∘ rpProj 1 := funext fun w ↦ (rp1ToS1Diffeo_rpProj w).symm
    rw [hcomp]; exact rp1ToS1Diffeo.surjective.comp (rpProj_surjective 1)
  deck := antipodalSphereDiffeomorph 1
  contMDiff_deck := (antipodalSphereDiffeomorph 1).contMDiff
  deck_deck := neg_neg; deck_ne := antipodalSphereDiffeomorph_fixedPointFree 1
  proj_deck z := by apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [sqS1]
  fiber_two p q h := by
    have h' : rp1ToS1Diffeo (rpProj 1 p) = rp1ToS1Diffeo (rpProj 1 q) := h
    rcases rpProj_eq_iff.mp (rp1ToS1Diffeo.injective h') with rfl | hneg
    exacts [Or.inl rfl, Or.inr (by simp [hneg])]

/-- The Lie-framed spin structure and the bounding spin structure on `S¹` are NOT isomorphic:
`boundingSpinCircle.Total = S¹` is connected whereas `lieSpinCircle.Total = S¹ ⊕ S¹` is not. -/
theorem not_nonempty_spinStructure1Iso_lie_bounding :
    IsEmpty (SpinStructure1Iso lieSpinCircle boundingSpinCircle) := by
  refine ⟨fun e ↦ ?_⟩
  have : ConnectedSpace boundingSpinCircle.Total := connectedSpace_smoothSphere_one
  have hconn : ConnectedSpace (SmoothSphere 1 ⊕ SmoothSphere 1) :=
    e.toDiffeomorph.symm.toHomeomorph.surjective.connectedSpace e.toDiffeomorph.symm.continuous
  have hclopen : IsClopen (Set.range (@Sum.inl (SmoothSphere 1) (SmoothSphere 1))) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact Set.nonempty_iff_ne_empty.mp
      (⟨Sum.inl (smoothSphereBasepoint 1), mem_range_self _⟩ :
        (Set.range (@Sum.inl (SmoothSphere 1) (SmoothSphere 1))).Nonempty) hemp
  · have hmem : (Sum.inr (smoothSphereBasepoint 1) : SmoothSphere 1 ⊕ SmoothSphere 1) ∈
        Set.range Sum.inl := by rw [huniv]; exact mem_univ _
    rcases hmem with ⟨_, h⟩; exact Sum.inl_ne_inr h

end CircleSpinStructures

end SymmetryPhysics.Topology.GeometricBordism
