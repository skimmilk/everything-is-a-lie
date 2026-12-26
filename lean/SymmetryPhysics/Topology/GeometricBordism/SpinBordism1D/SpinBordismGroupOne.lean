/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinBordismOps
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCircleClassification
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.CompactOneManifoldClassification

/-!
# 1-Dimensional Spin Bordism Group `Ω₁^Spin`

Defines the 1-dimensional Spin bordism abelian group `SpinBordismGroup1` as the quotient of
`SpinManifold1` by collared 2-dimensional spin bordism (`SpinBordism1`), and proves:
1. `spinBordism1_boundingSpinCircle_eq_zero`: `[boundingSpinCircle] = 0` (bounded by
   `diskSpinStructure` on `ClosedDiskTwo`).
2. `spinBordism1_lieSpinCircle_add_self`: `[lieSpinCircle] + [lieSpinCircle] = 0`.
3. `spinBordism1_eq_zero_or_lie`: every class in `SpinBordismGroup1` is `0` or `[lieSpinCircle]`.
4. `spinBordism1_add_self`: every class `x : SpinBordismGroup1` satisfies `x + x = 0`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. The 1-Dimensional Spin Bordism Group `SpinBordismGroup1` -/

/-- Spin bordism equivalence relation on `SpinManifold1`. -/
def spinBordism1Setoid : Setoid SpinManifold1 where
  r s t := Nonempty (SpinBordism1 s t)
  iseqv := ⟨fun s ↦ ⟨SpinBordism1.refl s⟩, fun ⟨b⟩ ↦ ⟨b.symm⟩, fun ⟨b₁⟩ ⟨b₂⟩ ↦ ⟨b₁.trans b₂⟩⟩

/-- The 1-dimensional Spin bordism group `Ω₁^Spin`. -/
def SpinBordismGroup1 : Type 1 := Quotient spinBordism1Setoid

/-- The Spin bordism class `[s] ∈ Ω₁^Spin` of a 1-dimensional spin manifold `s`. -/
def spinBordism1Class (s : SpinManifold1) : SpinBordismGroup1 := Quotient.mk spinBordism1Setoid s

private lemma isOrientPreserving_sumComm (X Y : OrientedSmoothManifold1.{0}) :
    (X.sum Y).IsOrientPreserving (Y := Y.sum X)
      { toFun := Sum.swap, invFun := Sum.swap, left_inv := Sum.swap_swap, right_inv := Sum.swap_swap
        contMDiff_toFun := ContMDiff.inr.sumElim ContMDiff.inl
        contMDiff_invFun := ContMDiff.inr.sumElim ContMDiff.inl } := by
  rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) _ (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩) y hy1 hy2
  · rcases hy2 with ⟨_, _, h⟩; exact (Sum.inl_ne_inr h).elim
  · rcases hy2 with ⟨x, hx, hEq⟩
    exact X.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inr_injective hEq]⟩
  · rcases hy2 with ⟨x, hx, hEq⟩
    exact Y.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inl_injective hEq]⟩
  · rcases hy2 with ⟨_, _, h⟩; exact (Sum.inr_ne_inl h).elim

private lemma isOrientPreserving_sumAssoc (X Y Z : OrientedSmoothManifold1.{0}) :
    ((X.sum Y).sum Z).IsOrientPreserving (Y := X.sum (Y.sum Z))
      { toEquiv := Equiv.sumAssoc X.M Y.M Z.M
        contMDiff_toFun := (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inl)).sumElim (ContMDiff.inr.comp ContMDiff.inr)
        contMDiff_invFun := (ContMDiff.inl.comp ContMDiff.inl).sumElim ((ContMDiff.inl.comp ContMDiff.inr).sumElim ContMDiff.inr) } := by
  rintro _ (⟨_, (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩), rfl⟩ | ⟨e₁, he₁, rfl⟩)
    _ (⟨e₂, he₂, rfl⟩ | ⟨_, (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩), rfl⟩) y hy1 hy2
  · rcases hy2 with ⟨x, hx, hEq⟩
    exact X.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inl_injective hEq]⟩
  · rcases hy2 with ⟨_, _, h⟩; exact (Sum.inr_ne_inl h).elim
  · rcases hy2 with ⟨_, _, h⟩; exact (Sum.inr_ne_inl h).elim
  · rcases hy2 with ⟨_, _, h⟩; exact (Sum.inl_ne_inr h).elim
  · rcases hy2 with ⟨_, ⟨x, hx, hEq'⟩, hEq⟩
    exact Y.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inl_injective (hEq'.trans (Sum.inr_injective hEq))]⟩
  · rcases hy2 with ⟨_, ⟨_, _, hEq'⟩, hEq⟩; exact (Sum.inr_ne_inl (hEq'.trans (Sum.inr_injective hEq))).elim
  · rcases hy2 with ⟨_, _, h⟩; exact (Sum.inl_ne_inr h).elim
  · rcases hy2 with ⟨_, ⟨_, _, hEq'⟩, hEq⟩; exact (Sum.inl_ne_inr (hEq'.trans (Sum.inr_injective hEq))).elim
  · rcases hy2 with ⟨_, ⟨x, hx, hEq'⟩, hEq⟩
    exact Z.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1, by change e₁.symm y ∈ e₂.source; rwa [← Sum.inr_injective (hEq'.trans (Sum.inr_injective hEq))]⟩

private lemma spinBordism1Class_sum_comm (s t : SpinManifold1) :
    spinBordism1Class (s.sum t) = spinBordism1Class (t.sum s) := by
  let hswap : ContMDiff (𝓡 1) (𝓡 1) ∞ (Sum.swap : s.base.M ⊕ t.base.M → t.base.M ⊕ s.base.M) :=
    ContMDiff.inr.sumElim ContMDiff.inl
  let f : (s.sum t).spin.Total → ((t.sum s).spin.pullback hswap).Total :=
    Sum.elim (fun p ↦ ⟨(Sum.inl (s.spin.proj p), Sum.inr p), rfl⟩)
      (fun q ↦ ⟨(Sum.inr (t.spin.proj q), Sum.inl q), rfl⟩)
  have hf : Continuous f := by
    refine Continuous.sumElim ?_ ?_
    · exact Continuous.subtype_mk ((continuous_inl.comp s.spin.continuous_proj).prodMk continuous_inr) _
    · exact Continuous.subtype_mk ((continuous_inr.comp t.spin.continuous_proj).prodMk continuous_inl) _
  exact Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
    { toFun := Sum.swap, invFun := Sum.swap, left_inv := Sum.swap_swap, right_inv := Sum.swap_swap
      contMDiff_toFun := hswap, contMDiff_invFun := ContMDiff.inr.sumElim ContMDiff.inl }
    (isOrientPreserving_sumComm s.base t.base)
    ⟨SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
      (P₁ := (s.sum t).spin) (P₂ := (t.sum s).spin.pullback hswap) f hf
      (fun | .inl _ => rfl | .inr _ => rfl)
      (fun | .inl p => Subtype.ext (Prod.ext (congrArg Sum.inl (s.spin.proj_deck p)) rfl)
           | .inr q => Subtype.ext (Prod.ext (congrArg Sum.inr (t.spin.proj_deck q)) rfl)))⟩⟩

private lemma spinBordism1Class_sum_assoc (s t u : SpinManifold1) :
    spinBordism1Class ((s.sum t).sum u) = spinBordism1Class (s.sum (t.sum u)) := by
  let hassoc : ContMDiff (𝓡 1) (𝓡 1) ∞ (Equiv.sumAssoc s.base.M t.base.M u.base.M) :=
    (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inl)).sumElim (ContMDiff.inr.comp ContMDiff.inr)
  let f : ((s.sum t).sum u).spin.Total → ((s.sum (t.sum u)).spin.pullback hassoc).Total :=
    Sum.elim
      (Sum.elim (fun x ↦ ⟨(Sum.inl (Sum.inl (s.spin.proj x)), Sum.inl x), rfl⟩)
        (fun y ↦ ⟨(Sum.inl (Sum.inr (t.spin.proj y)), Sum.inr (Sum.inl y)), rfl⟩))
      (fun z ↦ ⟨(Sum.inr (u.spin.proj z), Sum.inr (Sum.inr z)), rfl⟩)
  have hf : Continuous f := by
    refine Continuous.sumElim (Continuous.sumElim ?_ ?_) ?_
    · exact Continuous.subtype_mk ((continuous_inl.comp (continuous_inl.comp s.spin.continuous_proj)).prodMk continuous_inl) _
    · exact Continuous.subtype_mk ((continuous_inl.comp (continuous_inr.comp t.spin.continuous_proj)).prodMk
        (continuous_inr.comp continuous_inl)) _
    · exact Continuous.subtype_mk ((continuous_inr.comp u.spin.continuous_proj).prodMk
        (continuous_inr.comp continuous_inr)) _
  exact Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
    { toEquiv := Equiv.sumAssoc s.base.M t.base.M u.base.M
      contMDiff_toFun := hassoc
      contMDiff_invFun := (ContMDiff.inl.comp ContMDiff.inl).sumElim ((ContMDiff.inl.comp ContMDiff.inr).sumElim ContMDiff.inr) }
    (isOrientPreserving_sumAssoc s.base t.base u.base)
    ⟨SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
      (P₁ := ((s.sum t).sum u).spin) (P₂ := (s.sum (t.sum u)).spin.pullback hassoc) f hf
      (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
      (fun | .inl (.inl p) => Subtype.ext (Prod.ext (congrArg (Sum.inl ∘ Sum.inl) (s.spin.proj_deck p)) rfl)
           | .inl (.inr p) => Subtype.ext (Prod.ext (congrArg (Sum.inl ∘ Sum.inr) (t.spin.proj_deck p)) rfl)
           | .inr p => Subtype.ext (Prod.ext (congrArg Sum.inr (u.spin.proj_deck p)) rfl)))⟩⟩

private lemma spinBordism1Class_empty_sum (s : SpinManifold1) :
    spinBordism1Class (SpinManifold1.empty.sum s) = spinBordism1Class s := by
  let hfun : ContMDiff (𝓡 1) (𝓡 1) ∞
      (Sum.elim (fun e : OrientedSmoothManifold1.empty.{0}.M ↦ e.elim) (id : s.base.M → s.base.M)) :=
    ContMDiff.sumElim (fun e ↦ e.elim) contMDiff_id
  let f : (SpinManifold1.empty.sum s).spin.Total → (s.spin.pullback hfun).Total :=
    Sum.elim (fun e ↦ e.elim) (fun p ↦ ⟨(Sum.inr (s.spin.proj p), p), rfl⟩)
  have hf : Continuous f :=
    Continuous.sumElim (by rw [continuous_iff_continuousAt]; exact fun e ↦ e.elim)
      (Continuous.subtype_mk ((continuous_inr.comp s.spin.continuous_proj).prodMk continuous_id) _)
  exact Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
    { toFun := Sum.elim (fun e : OrientedSmoothManifold1.empty.{0}.M ↦ e.elim) id
      invFun := Sum.inr
      left_inv := fun | .inl e => e.elim | .inr _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := hfun, contMDiff_invFun := ContMDiff.inr }
    (by rintro _ (⟨_, he, _⟩ | ⟨e₁, he₁, rfl⟩) e₂ he₂ y hy1 hy2; · exact he.elim
        exact s.base.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1, hy2⟩)
    ⟨SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
      (P₁ := (SpinManifold1.empty.sum s).spin) (P₂ := s.spin.pullback hfun) f hf
      (fun | .inl e => e.elim | .inr _ => rfl)
      (fun | .inl e => e.elim | .inr p => Subtype.ext (Prod.ext (congrArg Sum.inr (s.spin.proj_deck p)) rfl)))⟩⟩

instance : Zero SpinBordismGroup1 := ⟨spinBordism1Class SpinManifold1.empty⟩

instance : Add SpinBordismGroup1 :=
  ⟨Quotient.lift₂ (fun s t ↦ spinBordism1Class (s.sum t)) fun _ _ _ _ ⟨b₁⟩ ⟨b₂⟩ ↦ Quotient.sound ⟨b₁.sum b₂⟩⟩

instance : Neg SpinBordismGroup1 :=
  ⟨Quotient.lift (fun s ↦ spinBordism1Class s.reverse) fun s t ⟨b⟩ ↦ Quotient.sound ⟨{
    W := b.W.reverse, spinW := b.spinW
    leftCollar := b.leftCollar, rightCollar := b.rightCollar
    disjoint_collars := b.disjoint_collars, boundary_eq := b.boundary_eq
    left_orient := by simpa [OrientedSmoothManifold2.IsOrientPreservingCollar] using
      OrientedSmoothManifold2.isOrientCollarSign_reverseW (isOrientCollarSign_reverse b.left_orient)
    right_orient := by simpa [OrientedSmoothManifold2.IsOrientReversingCollar] using
      OrientedSmoothManifold2.isOrientCollarSign_reverseW (isOrientCollarSign_reverse b.right_orient)
    left_spin := b.left_spin, right_spin := b.right_spin }⟩⟩

@[simp] lemma spinBordism1Class_empty : spinBordism1Class SpinManifold1.empty = 0 := rfl
@[simp] lemma spinBordism1Class_sum (s t : SpinManifold1) :
    spinBordism1Class (s.sum t) = spinBordism1Class s + spinBordism1Class t := rfl
@[simp] lemma spinBordism1Class_reverse (s : SpinManifold1) :
    spinBordism1Class s.reverse = -(spinBordism1Class s) := rfl

instance : AddCommGroup SpinBordismGroup1 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun a b c ↦ Quotient.inductionOn₃ a b c spinBordism1Class_sum_assoc
  zero_add := fun a ↦ Quotient.inductionOn a spinBordism1Class_empty_sum
  add_zero := fun a ↦ Quotient.inductionOn a fun s ↦
    (spinBordism1Class_sum_comm s SpinManifold1.empty).trans (spinBordism1Class_empty_sum s)
  add_comm := fun a b ↦ Quotient.inductionOn₂ a b spinBordism1Class_sum_comm
  neg_add_cancel := fun a ↦ Quotient.inductionOn a fun s ↦
    (spinBordism1Class_sum_comm s.reverse s).trans (Quotient.sound ⟨SpinBordism1.sumReverseNull s⟩)

/-! ### 2. Main Theorems: `[bounding] = 0`, `2 · [lie] = 0`, and `Ω₁^Spin` Generated by `[lie]` -/

/-- The bounding spin circle `[boundingSpinCircle]` is zero in `SpinBordismGroup1` (bounded by `D²`). -/
theorem spinBordism1_boundingSpinCircle_eq_zero :
    spinBordism1Class SpinManifold1.boundingSpinCircleManifold = 0 :=
  Quotient.sound ⟨SpinBordism1.diskNullBordism⟩

/-- The Lie-framed spin circle satisfies `[lieSpinCircle] + [lieSpinCircle] = 0` in `SpinBordismGroup1`. -/
theorem spinBordism1_lieSpinCircle_add_self :
    spinBordism1Class SpinManifold1.lieSpinCircleManifold +
      spinBordism1Class SpinManifold1.lieSpinCircleManifold = 0 := by
  have hrev : spinBordism1Class SpinManifold1.lieSpinCircleManifold.reverse =
      spinBordism1Class SpinManifold1.lieSpinCircleManifold :=
    Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo reflS1
      (by rintro _ ⟨e₁, he₁, rfl⟩ e₂ he₂ y hy1 hy2
          have hlt := isOrientReversing_reflS1 e₁ he₁ e₂ he₂ (-y) hy1 hy2
          have hcd : ContDiffOn ℝ ∞ (e₂ ∘ reflS1 ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' (reflS1 ⁻¹' e₂.source)) :=
            contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (orientedSmoothSphere1.orientAtlas_subset he₂)).comp
              (reflS1.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas
                (orientedSmoothSphere1.orientAtlas_subset he₁)).mono inter_subset_left)) fun _ h ↦ h.2)
          have hdiff : DifferentiableAt ℝ (e₂ ∘ reflS1 ∘ e₁.symm) (-y) :=
            (hcd.contDiffAt (((reflS1.continuous.comp_continuousOn e₁.continuousOn_invFun).isOpen_inter_preimage
              e₁.open_target e₂.open_source).mem_nhds ⟨hy1, hy2⟩)).differentiableAt (by simp)
          have hcomp : HasFDerivAt (fun z ↦ (e₂ ∘ reflS1 ∘ e₁.symm) (-z))
              ((fderiv ℝ (e₂ ∘ reflS1 ∘ e₁.symm) (-y)).comp (-(ContinuousLinearMap.id ℝ _))) y :=
            hdiff.hasFDerivAt.comp y (hasFDerivAt_id y).neg
          change 0 < deriv1 (fun z ↦ (e₂ ∘ reflS1 ∘ e₁.symm) (-z)) y
          unfold deriv1; rw [hcomp.fderiv]; simpa [deriv1] using hlt)
      lieSpinCircle_pullback_reflS1⟩
  calc spinBordism1Class SpinManifold1.lieSpinCircleManifold +
        spinBordism1Class SpinManifold1.lieSpinCircleManifold
      = spinBordism1Class SpinManifold1.lieSpinCircleManifold.reverse +
        spinBordism1Class SpinManifold1.lieSpinCircleManifold := by rw [hrev]
    _ = 0 := by rw [spinBordism1Class_reverse, neg_add_cancel]

/-- An orientation atlas on a fixed smooth 1-manifold `M` (preserving its standard instances). -/
private structure Orientation1 (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] where
  orientAtlas : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1)))
  orientAtlas_subset : orientAtlas ⊆ IsManifold.maximalAtlas (𝓡 1) ∞ M
  orientAtlas_cover : ∀ x : M, ∃ e ∈ orientAtlas, x ∈ e.source
  orientAtlas_pos : ∀ e₁ ∈ orientAtlas, ∀ e₂ ∈ orientAtlas,
    ∀ y ∈ (e₁.symm.trans e₂).source, 0 < deriv1 (e₁.symm.trans e₂) y

private abbrev Orientation1.toManifold {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] (O : Orientation1 M) :
    OrientedSmoothManifold1.{0} where
  M := M
  orientAtlas := O.orientAtlas
  orientAtlas_subset := O.orientAtlas_subset
  orientAtlas_cover := O.orientAtlas_cover
  orientAtlas_pos := O.orientAtlas_pos

private def orientPullback {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N] (X : OrientedSmoothManifold1.{0}) (ψ : Diffeomorph (𝓡 1) (𝓡 1) N X.M ∞) :
    Orientation1 N where
  orientAtlas := (fun e ↦ ψ.toHomeomorph.toOpenPartialHomeomorph.trans e) '' X.orientAtlas
  orientAtlas_subset := by
    rintro _ ⟨e, he, rfl⟩
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he)).comp ψ.contMDiff.contMDiffOn fun _ h ↦ h.2)
      (ψ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he)).mono inter_subset_left))
  orientAtlas_cover x := let ⟨e, he, hx⟩ := X.orientAtlas_cover (ψ x); ⟨_, ⟨e, he, rfl⟩, ⟨mem_univ _, hx⟩⟩
  orientAtlas_pos := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ y hy
    have hy2 : e₁.symm y ∈ e₂.source := by simpa using hy.2.2
    have hEq : ((ψ.toHomeomorph.toOpenPartialHomeomorph.trans e₁).symm.trans
        (ψ.toHomeomorph.toOpenPartialHomeomorph.trans e₂)) =ᶠ[𝓝 y] (e₁.symm.trans e₂) := by
      filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds ⟨hy.1.1, hy2⟩] with z _
      change e₂ (ψ (ψ.symm (e₁.symm z))) = e₂ (e₁.symm z); simp
    unfold deriv1; rw [hEq.fderiv_eq]; exact X.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy.1.1, hy2⟩

private lemma spinClass_eq_pullback {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    (s : SpinManifold1) (ψ : Diffeomorph (𝓡 1) (𝓡 1) N s.base.M ∞) :
    spinBordism1Class ⟨(orientPullback s.base ψ).toManifold, s.spin.pullback ψ.contMDiff⟩ = spinBordism1Class s :=
  Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo ψ (by
    rintro _ ⟨e₁, he₁, rfl⟩ e₂ he₂ y hy1 hy2
    have hy2' : e₁.symm y ∈ e₂.source := by simpa using hy2
    have hEq : (e₂ ∘ ψ ∘ (ψ.toHomeomorph.toOpenPartialHomeomorph.trans e₁).symm) =ᶠ[𝓝 y] (e₁.symm.trans e₂) := by
      filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds ⟨hy1.1, hy2'⟩] with z _
      change e₂ (ψ (ψ.symm (e₁.symm z))) = e₂ (e₁.symm z); simp
    unfold deriv1; rw [hEq.fderiv_eq]; exact s.base.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy1.1, hy2'⟩)
    ⟨SmoothDoubleCover.isoRefl _⟩⟩

private def orientSumLeft {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
    [IsManifold (𝓡 1) ∞ A] [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B]
    (O : Orientation1 (A ⊕ B)) : Orientation1 A :=
  open Classical in
  if hA : Nonempty A then
    let a₀ := hA.some
    let mkC (e : OpenPartialHomeomorph (A ⊕ B) (EuclideanSpace ℝ (Fin 1))) :
        OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 1)) :=
      { toFun := e ∘ Sum.inl, invFun := fun y ↦ Sum.elim id (fun _ ↦ a₀) (e.symm y)
        source := Sum.inl ⁻¹' e.source, target := e.symm ⁻¹' (Set.range Sum.inl) ∩ e.target
        map_source' := fun a ha ↦ ⟨by change e.symm (e (.inl a)) ∈ Set.range Sum.inl; rw [e.left_inv ha]; exact ⟨a, rfl⟩,
          e.map_source ha⟩
        map_target' := fun y ⟨⟨a, ha⟩, hyt⟩ ↦ by
          change Sum.inl (Sum.elim id (fun _ ↦ a₀) (e.symm y)) ∈ e.source; rw [← ha]; exact ha ▸ e.map_target hyt
        left_inv' := fun a ha ↦ by change Sum.elim id (fun _ ↦ a₀) (e.symm (e (.inl a))) = a; rw [e.left_inv ha]; rfl
        right_inv' := fun y ⟨⟨a, ha⟩, hyt⟩ ↦ by
          change e (.inl (Sum.elim id (fun _ ↦ a₀) (e.symm y))) = y; rw [← ha]; change e (.inl a) = y; rw [ha, e.right_inv hyt]
        open_source := e.open_source.preimage continuous_inl
        open_target := by rw [inter_comm]; exact e.continuousOn_invFun.isOpen_inter_preimage e.open_target isOpen_range_inl
        continuousOn_toFun := e.continuousOn_toFun.comp continuous_inl.continuousOn fun _ h ↦ h
        continuousOn_invFun := (continuous_id.sumElim continuous_const).comp_continuousOn
          (e.continuousOn_invFun.mono inter_subset_right) }
    { orientAtlas := mkC '' O.orientAtlas
      orientAtlas_subset := by
        rintro _ ⟨e, he, rfl⟩
        refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
          ((contMDiffOn_of_mem_maximalAtlas (O.orientAtlas_subset he)).comp ContMDiff.inl.contMDiffOn fun _ h ↦ h)
          ((contMDiff_id.sumElim contMDiff_const).comp_contMDiffOn
            ((contMDiffOn_symm_of_mem_maximalAtlas (O.orientAtlas_subset he)).mono inter_subset_right))
      orientAtlas_cover := fun a ↦ let ⟨e, he, ha⟩ := O.orientAtlas_cover (.inl a); ⟨mkC e, ⟨e, he, rfl⟩, ha⟩
      orientAtlas_pos := by
        rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ y hy
        have hEq : ((mkC e₁).symm.trans (mkC e₂)) =ᶠ[𝓝 y] (e₁.symm.trans e₂) := by
          filter_upwards [(mkC e₁).open_target.mem_nhds hy.1] with z hz
          rcases hz.1 with ⟨a, ha⟩
          change e₂ (.inl (Sum.elim id (fun _ ↦ a₀) (e₁.symm z))) = e₂ (e₁.symm z); rw [← ha]; rfl
        unfold deriv1; rw [hEq.fderiv_eq]; rcases hy.1.1 with ⟨a, ha⟩
        exact O.orientAtlas_pos e₁ he₁ e₂ he₂ y ⟨hy.1.2, by
          change e₁.symm y ∈ e₂.source; rw [← ha]
          have h2 : Sum.elim id (fun _ ↦ a₀) (e₁.symm y) ∈ (mkC e₂).source := hy.2
          rw [← ha] at h2; exact h2⟩ }
  else
    { orientAtlas := ∅, orientAtlas_subset := empty_subset _
      orientAtlas_cover := fun a ↦ (hA ⟨a⟩).elim, orientAtlas_pos := fun _ h ↦ h.elim }

private def orientSumRight {A B : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A] [IsManifold (𝓡 1) ∞ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B]
    (O : Orientation1 (A ⊕ B)) : Orientation1 B :=
  orientSumLeft (orientPullback O.toManifold
    { toFun := Sum.swap, invFun := Sum.swap, left_inv := Sum.swap_swap, right_inv := Sum.swap_swap
      contMDiff_toFun := ContMDiff.inr.sumElim ContMDiff.inl
      contMDiff_invFun := ContMDiff.inr.sumElim ContMDiff.inl })

private lemma spinClass_sum_split {A B : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A] [IsManifold (𝓡 1) ∞ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B]
    (O : Orientation1 (A ⊕ B)) (P : SpinStructure1.{0} (A ⊕ B)) :
    spinBordism1Class ⟨O.toManifold, P⟩ =
      spinBordism1Class ⟨(orientSumLeft O).toManifold, P.pullback ContMDiff.inl⟩ +
        spinBordism1Class ⟨(orientSumRight O).toManifold, P.pullback ContMDiff.inr⟩ := by
  rw [← spinBordism1Class_sum]; symm
  refine Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo (Diffeomorph.refl (𝓡 1) (A ⊕ B) ∞) ?_ ?_⟩
  · rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) e₂ he₂ y hy1 hy2
    · by_cases hA : Nonempty A
      · simp only [Orientation1.toManifold, orientSumLeft, dif_pos hA] at he₁
        rcases he₁ with ⟨e₀, he₀, rfl⟩; rcases hy1.1 with ⟨a, ha⟩
        have hpos := O.orientAtlas_pos e₀ he₀ e₂ he₂ y ⟨hy1.2, by
          change e₀.symm y ∈ e₂.source; rw [← ha]
          have h2 : Sum.inl (Sum.elim id (fun _ ↦ hA.some) (e₀.symm y)) ∈ e₂.source := hy2
          rw [← ha] at h2; exact h2⟩
        unfold deriv1 at hpos ⊢
        suffices hfd : fderiv ℝ _ y = fderiv ℝ (e₀.symm.trans e₂) y by
          exact hfd.symm ▸ hpos
        exact Filter.EventuallyEq.fderiv_eq (by
          filter_upwards [(e₀.continuousOn_invFun.isOpen_inter_preimage e₀.open_target isOpen_range_inl).mem_nhds
            ⟨hy1.2, ⟨a, ha⟩⟩] with z ⟨_, ⟨a', ha'⟩⟩
          change e₂ (.inl (Sum.elim id (fun _ ↦ hA.some) (e₀.invFun z))) = e₂ (e₀.invFun z); rw [← ha']; rfl)
      · simp only [Orientation1.toManifold, orientSumLeft, dif_neg hA] at he₁; exact he₁.elim
    · by_cases hB : Nonempty B
      · simp only [Orientation1.toManifold, orientSumRight, orientSumLeft, dif_pos hB] at he₁
        rcases he₁ with ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩; rcases hy1.1 with ⟨b, hb⟩
        have hb' : Sum.inr b = e₀.symm y := (congrArg Sum.swap hb).trans (Sum.swap_swap (e₀.symm y))
        have hpos := O.orientAtlas_pos e₀ he₀ e₂ he₂ y ⟨hy1.2.1, by
          change e₀.symm y ∈ e₂.source; rw [← hb']
          have h2 : Sum.inr (Sum.elim id (fun _ ↦ hB.some) (Sum.swap (e₀.symm y))) ∈ e₂.source := hy2
          rw [← hb'] at h2; exact h2⟩
        unfold deriv1 at hpos ⊢
        suffices hfd : fderiv ℝ _ y = fderiv ℝ (e₀.symm.trans e₂) y by
          exact hfd.symm ▸ hpos
        exact Filter.EventuallyEq.fderiv_eq (by
          filter_upwards [(e₀.continuousOn_invFun.isOpen_inter_preimage e₀.open_target isOpen_range_inr).mem_nhds
            ⟨hy1.2.1, ⟨b, hb'⟩⟩] with z ⟨_, ⟨b', hb''⟩⟩
          change e₂ (.inr (Sum.elim id (fun _ ↦ hB.some) (Sum.swap (e₀.invFun z)))) = e₂ (e₀.invFun z)
          rw [← hb'']; rfl)
      · simp only [Orientation1.toManifold, orientSumRight, orientSumLeft, dif_neg hB] at he₁; exact he₁.elim
  · let f : ((P.pullback ContMDiff.inl).sum (P.pullback ContMDiff.inr)).Total →
        (P.pullback (Diffeomorph.refl (𝓡 1) (A ⊕ B) ∞).contMDiff).Total :=
      Sum.elim (fun p ↦ ⟨(Sum.inl p.1.1, p.1.2), p.2⟩) (fun p ↦ ⟨(Sum.inr p.1.1, p.1.2), p.2⟩)
    have hf : Continuous f :=
      (Continuous.subtype_mk ((continuous_inl.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _).sumElim
        (Continuous.subtype_mk ((continuous_inr.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _)
    exact ⟨SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
      (P₁ := (P.pullback ContMDiff.inl).sum (P.pullback ContMDiff.inr))
      (P₂ := P.pullback (Diffeomorph.refl (𝓡 1) (A ⊕ B) ∞).contMDiff) f hf
      (fun | .inl _ => rfl | .inr _ => rfl) (fun | .inl _ => rfl | .inr _ => rfl))⟩

private lemma spinClass_sphere1_eq_zero_or_lie (O : Orientation1 (SmoothSphere 1))
    (P : SpinStructure1.{0} (SmoothSphere 1)) :
    spinBordism1Class ⟨O.toManifold, P⟩ = 0 ∨
      spinBordism1Class ⟨O.toManifold, P⟩ = spinBordism1Class SpinManifold1.lieSpinCircleManifold := by
  obtain ⟨ψ, hψ⟩ := exists_orientPreserving_diffeo_sphere1 O.toManifold (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞)
  have hpb : ∀ Q : SpinStructure1 (SmoothSphere 1),
      Nonempty (SpinStructure1Iso (P.pullback ψ.symm.contMDiff) Q) →
      Nonempty (SpinStructure1Iso (Q.pullback ψ.contMDiff) P) := fun Q ⟨e⟩ ↦
    ⟨SmoothDoubleCover.isoTrans (SmoothDoubleCover.isoSymm (isoPullback e ψ.contMDiff))
      (SmoothDoubleCover.isoOfContinuousMap (fun p ↦ p.1.2.1.2)
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        (fun p ↦ by
          have h1 : ψ p.1.1 = p.1.2.1.1 := p.2
          have h2 : ψ.symm p.1.2.1.1 = P.proj p.1.2.1.2 := p.1.2.2
          exact h2.symm.trans (by rw [← h1, ψ.symm_apply_apply]; rfl))
        (fun _ ↦ rfl))⟩
  rcases spinStructure1_sphere1_cases (P.pullback ψ.symm.contMDiff) with hlie | hbd
  · right; exact Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo ψ hψ (hpb lieSpinCircle hlie)⟩
  · left
    have hEq : spinBordism1Class ⟨O.toManifold, P⟩ =
        spinBordism1Class SpinManifold1.boundingSpinCircleManifold :=
      Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo ψ hψ (hpb boundingSpinCircle hbd)⟩
    exact hEq.trans spinBordism1_boundingSpinCircle_eq_zero

private lemma spinClass_fin_spheres_eq_zero_or_lie : ∀ (m : ℕ)
    (O : Orientation1 (Fin m × SmoothSphere 1)) (P : SpinStructure1.{0} (Fin m × SmoothSphere 1)),
    spinBordism1Class ⟨O.toManifold, P⟩ = 0 ∨
      spinBordism1Class ⟨O.toManifold, P⟩ = spinBordism1Class SpinManifold1.lieSpinCircleManifold := by
  intro m; induction m with
  | zero =>
    intro O P; left
    change spinBordism1Class ⟨O.toManifold, P⟩ = spinBordism1Class SpinManifold1.empty
    refine Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
      (s := ⟨O.toManifold, P⟩) (t := SpinManifold1.empty)
      (finZeroProdDiffeoPEmpty (𝓡 1) ∞ (SmoothSphere 1)) (fun _ _ _ he₂ _ _ _ ↦ he₂.elim)
      ⟨SmoothDoubleCover.isoOfContinuousMap
        (P₁ := SpinManifold1.empty.spin.pullback (finZeroProdDiffeoPEmpty (𝓡 1) ∞ (SmoothSphere 1)).contMDiff)
        (P₂ := P) (fun p ↦ p.1.1.1.elim0) (by rw [continuous_iff_continuousAt]; exact fun p ↦ p.1.1.1.elim0)
        (fun p ↦ p.1.1.1.elim0) (fun p ↦ p.1.1.1.elim0)⟩⟩
  | succ m ih =>
    intro O P
    let φ := finSuccProdDiffeoSum (𝓡 1) ∞ m (SmoothSphere 1)
    have h1 := (spinClass_eq_pullback ⟨O.toManifold, P⟩ φ.symm).symm
    dsimp only at h1
    rw [spinClass_sum_split (orientPullback O.toManifold φ.symm) (P.pullback φ.symm.contMDiff)] at h1
    rw [h1]
    rcases ih (orientSumLeft (orientPullback O.toManifold φ.symm))
        ((P.pullback φ.symm.contMDiff).pullback ContMDiff.inl) with hL | hL <;>
      rcases spinClass_sphere1_eq_zero_or_lie (orientSumRight (orientPullback O.toManifold φ.symm))
        ((P.pullback φ.symm.contMDiff).pullback ContMDiff.inr) with hR | hR
    · left; rw [hL, hR, zero_add]
    · right; rw [hL, hR, zero_add]
    · right; rw [hL, hR, add_zero]
    · left; rw [hL, hR, spinBordism1_lieSpinCircle_add_self]

/-- Every element of `SpinBordismGroup1` is either `0` or `[lieSpinCircle]`, so `Ω₁^Spin` is
generated by `[lieSpinCircle]` and has cardinality at most 2. -/
theorem spinBordism1_eq_zero_or_lie (x : SpinBordismGroup1) :
    x = 0 ∨ x = spinBordism1Class SpinManifold1.lieSpinCircleManifold :=
  Quotient.inductionOn x fun s ↦ by
    have : BoundarylessManifold (𝓡 1) s.base.M := inferInstance
    obtain ⟨m, ⟨φ⟩⟩ := compact_closed_oneManifold_diffeo_fin_spheres s.base.M
    change spinBordism1Class s = 0 ∨ spinBordism1Class s = spinBordism1Class SpinManifold1.lieSpinCircleManifold
    rw [← spinClass_eq_pullback s φ.symm]
    exact spinClass_fin_spheres_eq_zero_or_lie m (orientPullback s.base φ.symm) (s.spin.pullback φ.symm.contMDiff)

/-- Every element of `SpinBordismGroup1` has order dividing 2: `x + x = 0`. -/
theorem spinBordism1_add_self (x : SpinBordismGroup1) : x + x = 0 := by
  rcases spinBordism1_eq_zero_or_lie x with rfl | rfl
  · exact add_zero 0
  · exact spinBordism1_lieSpinCircle_add_self

/-! ### 3. Concrete Non-Vacuous Sanity Checks -/

/-- `diskNullBordism` witnesses a concrete non-empty spin bordism from `boundingSpinCircleManifold`
to the empty spin manifold. -/
theorem diskNullBordism_nonempty :
    Nonempty (SpinBordism1 SpinManifold1.boundingSpinCircleManifold SpinManifold1.empty) :=
  ⟨SpinBordism1.diskNullBordism⟩

/-- `lieSpinCircleManifold` and `boundingSpinCircleManifold` have non-isomorphic spin structures
on the same oriented base circle `S¹`. -/
theorem lie_ne_bounding_spinStructure1 :
    IsEmpty (SpinStructure1Iso SpinManifold1.lieSpinCircleManifold.spin
      SpinManifold1.boundingSpinCircleManifold.spin) :=
  not_nonempty_spinStructure1Iso_lie_bounding

end SymmetryPhysics.Topology.GeometricBordism
