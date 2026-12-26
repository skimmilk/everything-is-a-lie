/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothCollarGluing
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Smooth Unoriented Bordism Groups `𝔑_n(X)`

Defines smooth unoriented bordisms on top of Mathlib's `SingularManifold` (extended with `T2Space`
in `HausdorffSingularManifold`), proves bordism is an equivalence relation via cylinder collars and
smooth collar gluing `W₁ ∪_N W₂`, constructs the `AddCommGroup` and `Module (ZMod 2)` structure on
`UnorientedBordismGroup n X` (at `k = ∞ : WithTop ℕ∞`, i.e. `C^∞`), proves functoriality and
homotopy invariance (`unorientedBordismGroup_structure`), and checks 0-dimensional sanity checks.

Smooth boundary collars (`BoundaryCollar`) are carried directly as data in `SmoothBordism` so
transitivity is constructed directly by smooth collar gluing without requiring a general
collar-neighborhood existence theorem in Mathlib.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Empty charted space instance on `PEmpty` over any model space `H`. -/
instance instChartedSpacePEmpty (H : Type*) [TopologicalSpace H] : ChartedSpace H PEmpty :=
  ChartedSpace.empty H PEmpty

/-! ### Smooth Cylinder Collars on `M × [0, 1]` -/

section CylinderCollars

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

private lemma iccLeftChart_mem_atlas :
    IccLeftChart (0 : ℝ) 1 ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by
  have h := chart_mem_atlas (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)
  rwa [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 by norm_num)] at h

private lemma iccRightChart_mem_atlas :
    IccRightChart (0 : ℝ) 1 ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by
  have h := chart_mem_atlas (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)
  rwa [Icc_chartedSpaceChartAt_of_top_le (show (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) by norm_num)] at h

private lemma contMDiffOn_halfScaleLeft :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) k
      (fun t : EuclideanHalfSpace 1 ↦ (⟨min (t.1 0 / 2) 1, by simp; exact div_nonneg t.2 zero_le_two⟩ : Icc (0 : ℝ) 1))
      {t : EuclideanHalfSpace 1 | t.1 0 < 1} := by
  let f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨min (t.1 0 / 2) 1, by simp; exact div_nonneg t.2 zero_le_two⟩
  have he := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))
  have he' := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) iccLeftChart_mem_atlas
  rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := f) he he' (subset_univ _) (fun t ht ↦ by
    have ht' : t.1 0 < 1 := ht; change min (t.1 0 / 2) 1 < 1; exact min_lt_iff.mpr (Or.inl (by linarith)))]
  refine (contDiff_id.const_smul (2⁻¹ : ℝ) : ContDiff ℝ k fun v : EuclideanSpace ℝ (Fin 1) ↦ (2⁻¹ : ℝ) • v).contDiffOn.congr ?_
  rintro _ ⟨t, ht, rfl⟩; have ht' : t.1 0 < 1 := ht
  have hmem : t ∈ (chartAt (EuclideanHalfSpace 1) (0 : EuclideanHalfSpace 1)).source := mem_univ t
  ext i; rw [Subsingleton.elim i 0]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hmem, id_eq, PiLp.smul_apply, smul_eq_mul]
  change min (t.1 0 / 2) 1 - 0 = 2⁻¹ * t.1 0; rw [min_eq_left (by linarith), sub_zero]; ring

private lemma contMDiffOn_iccScaleLeft :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) k (fun z : Icc (0 : ℝ) 1 ↦ mkHalfClamped (2 * z.1)) {z : Icc (0 : ℝ) 1 | z.1 < 1 / 2} := by
  have he := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) iccLeftChart_mem_atlas
  have he' := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))
  rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := fun z : Icc (0 : ℝ) 1 ↦ mkHalfClamped (2 * z.1))
    he he' (fun z hz ↦ by have hz' : (z : ℝ) < 1 / 2 := hz; change z.1 < 1; linarith) (fun _ _ ↦ mem_univ _)]
  refine (contDiff_id.const_smul (2 : ℝ) : ContDiff ℝ k fun v : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • v).contDiffOn.congr ?_
  rintro _ ⟨z, hz, rfl⟩; have hz' : (z : ℝ) < 1 / 2 := hz
  have hlt1 : z ∈ (IccLeftChart (0 : ℝ) 1).source := by change z.1 < 1; linarith
  ext i; rw [Subsingleton.elim i 0]; simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hlt1]
  change max (2 * z.1) 0 = 2 * (z.1 - 0); rw [max_eq_left (mul_nonneg zero_le_two z.2.1), sub_zero]

private lemma contMDiffOn_halfScaleRight :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) k
      (fun t : EuclideanHalfSpace 1 ↦ (⟨max (1 - t.1 0 / 2) 0, le_max_right _ _, max_le (by linarith [t.2]) zero_le_one⟩ : Icc (0 : ℝ) 1))
      {t : EuclideanHalfSpace 1 | t.1 0 < 1} := by
  let f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨max (1 - t.1 0 / 2) 0, le_max_right _ _, max_le (by linarith [t.2]) zero_le_one⟩
  have he := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))
  have he' := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) iccRightChart_mem_atlas
  rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := f) he he' (subset_univ _) (fun t ht ↦ by
    have ht' : t.1 0 < 1 := ht; change 0 < max (1 - t.1 0 / 2) 0; exact lt_max_iff.mpr (Or.inl (by linarith)))]
  refine (contDiff_id.const_smul (2⁻¹ : ℝ) : ContDiff ℝ k fun v : EuclideanSpace ℝ (Fin 1) ↦ (2⁻¹ : ℝ) • v).contDiffOn.congr ?_
  rintro _ ⟨t, ht, rfl⟩; have ht' : t.1 0 < 1 := ht
  have hmem : t ∈ (chartAt (EuclideanHalfSpace 1) (0 : EuclideanHalfSpace 1)).source := mem_univ t
  ext i; rw [Subsingleton.elim i 0]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hmem, id_eq, PiLp.smul_apply, smul_eq_mul]
  change 1 - max (1 - t.1 0 / 2) 0 = 2⁻¹ * t.1 0; rw [max_eq_left (by linarith)]; ring

private lemma contMDiffOn_iccScaleRight :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) k (fun z : Icc (0 : ℝ) 1 ↦ mkHalfClamped (2 * (1 - z.1))) {z : Icc (0 : ℝ) 1 | 1 / 2 < z.1} := by
  have he := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) iccRightChart_mem_atlas
  have he' := IsManifold.subset_maximalAtlas (I := 𝓡∂ 1) (n := k) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))
  rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := fun z : Icc (0 : ℝ) 1 ↦ mkHalfClamped (2 * (1 - z.1)))
    he he' (fun z hz ↦ by have hz' : 1 / 2 < (z : ℝ) := hz; change 0 < z.1; linarith) (fun _ _ ↦ mem_univ _)]
  refine (contDiff_id.const_smul (2 : ℝ) : ContDiff ℝ k fun v : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • v).contDiffOn.congr ?_
  rintro _ ⟨z, hz, rfl⟩; have hz' : 1 / 2 < (z : ℝ) := hz
  have hgt0 : z ∈ (IccRightChart (0 : ℝ) 1).source := by change 0 < z.1; linarith
  ext i; rw [Subsingleton.elim i 0]; simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hgt0]
  change max (2 * (1 - z.1)) 0 = 2 * (1 - z.1); rw [max_eq_left (mul_nonneg zero_le_two (sub_nonneg.mpr z.2.2))]

/-- Left boundary collar `M × [0, 1) → M × [0, 1/2) ⊆ M × [0, 1]`. -/
def cylLeftCollar : BoundaryCollar I k M (M × Icc (0 : ℝ) 1) where
  targetOpen := ⟨{p : M × Icc (0 : ℝ) 1 | (p.2 : ℝ) < 1 / 2}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p ↦ have hp : p.1.2.1 0 < 1 := p.2
            ⟨(p.1.1, ⟨p.1.2.1 0 / 2, div_nonneg p.1.2.2 zero_le_two, by linarith⟩), by change p.1.2.1 0 / 2 < 1 / 2; linarith⟩
          invFun := fun q ↦ have hq : (q.1.2 : ℝ) < 1 / 2 := q.2
            ⟨(q.1.1, mkHalf (2 * q.1.2.1) (mul_nonneg zero_le_two q.1.2.2.1)), by change 2 * (q.1.2 : ℝ) < 1; linarith⟩
          left_inv := fun ⟨⟨_, t⟩, _⟩ ↦ by ext1; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; change 2 * (t.1 0 / 2) = t.1 0; ring
          right_inv := fun ⟨⟨_, ⟨r, _⟩⟩, _⟩ ↦ by ext1; refine Prod.ext rfl ?_; ext; change 2 * r / 2 = r; ring }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]; intro ⟨⟨x, t⟩, (ht : t.1 0 < 1)⟩
        have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
            (fun p : M × EuclideanHalfSpace 1 ↦ (p.1, (⟨min (p.2.1 0 / 2) 1, by simp; exact div_nonneg p.2.2 zero_le_two⟩ : Icc (0 : ℝ) 1))) (x, t) :=
          contMDiff_fst.contMDiffAt.prodMk (((contMDiffOn_halfScaleLeft k t ht).contMDiffAt
            ((isOpen_lt continuous_halfCoord continuous_const).mem_nhds ht)).comp (x, t) contMDiff_snd.contMDiffAt)
        exact ((contMDiffAt_subtype_iff (U := collarOpen M) (x := ⟨(x, t), ht⟩)).mpr h1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨⟨_, s⟩, (hs : s.1 0 < 1)⟩ ↦ Prod.ext rfl (by
            ext; change s.1 0 / 2 = min (s.1 0 / 2) 1; exact (min_eq_left (by linarith)).symm))
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]; intro ⟨⟨x, r⟩, (hr : (r : ℝ) < 1 / 2)⟩
        have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
            (fun q : M × Icc (0 : ℝ) 1 ↦ (q.1, mkHalfClamped (2 * q.2.1))) (x, r) :=
          contMDiff_fst.contMDiffAt.prodMk (((contMDiffOn_iccScaleLeft k r hr).contMDiffAt
            ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hr)).comp (x, r) contMDiff_snd.contMDiffAt)
        exact ((contMDiffAt_subtype_iff (U := ⟨{p : M × Icc (0 : ℝ) 1 | (p.2 : ℝ) < 1 / 2}, _⟩)
          (x := ⟨(x, r), hr⟩)).mpr h1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨⟨_, s⟩, _⟩ ↦ Prod.ext rfl (mkHalfClamped_eq_mkHalf (mul_nonneg zero_le_two s.2.1)).symm) }

/-- Right boundary collar `M × [0, 1) → M × (1/2, 1] ⊆ M × [0, 1]`. -/
def cylRightCollar : BoundaryCollar I k M (M × Icc (0 : ℝ) 1) where
  targetOpen := ⟨{p : M × Icc (0 : ℝ) 1 | 1 / 2 < (p.2 : ℝ)}, isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)⟩
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p ↦ have hp : p.1.2.1 0 < 1 := p.2
            ⟨(p.1.1, ⟨1 - p.1.2.1 0 / 2, by linarith, by linarith [p.1.2.2]⟩), by change 1 / 2 < 1 - p.1.2.1 0 / 2; linarith⟩
          invFun := fun q ↦ have hq : 1 / 2 < (q.1.2 : ℝ) := q.2
            ⟨(q.1.1, mkHalf (2 * (1 - q.1.2.1)) (mul_nonneg zero_le_two (sub_nonneg.mpr q.1.2.2.2))), by change 2 * (1 - (q.1.2 : ℝ)) < 1; linarith⟩
          left_inv := fun ⟨⟨_, t⟩, _⟩ ↦ by ext1; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; change 2 * (1 - (1 - t.1 0 / 2)) = t.1 0; ring
          right_inv := fun ⟨⟨_, ⟨r, _⟩⟩, _⟩ ↦ by ext1; refine Prod.ext rfl ?_; ext; change 1 - 2 * (1 - r) / 2 = r; ring }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]; intro ⟨⟨x, t⟩, (ht : t.1 0 < 1)⟩
        have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
            (fun p : M × EuclideanHalfSpace 1 ↦ (p.1, (⟨max (1 - p.2.1 0 / 2) 0, le_max_right _ _, max_le (by linarith [p.2.2]) zero_le_one⟩ : Icc (0 : ℝ) 1))) (x, t) :=
          contMDiff_fst.contMDiffAt.prodMk (((contMDiffOn_halfScaleRight k t ht).contMDiffAt
            ((isOpen_lt continuous_halfCoord continuous_const).mem_nhds ht)).comp (x, t) contMDiff_snd.contMDiffAt)
        exact ((contMDiffAt_subtype_iff (U := collarOpen M) (x := ⟨(x, t), ht⟩)).mpr h1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨⟨_, s⟩, (hs : s.1 0 < 1)⟩ ↦ Prod.ext rfl (by
            ext; change 1 - s.1 0 / 2 = max (1 - s.1 0 / 2) 0; exact (max_eq_left (by linarith)).symm))
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]; intro ⟨⟨x, r⟩, (hr : 1 / 2 < (r : ℝ))⟩
        have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
            (fun q : M × Icc (0 : ℝ) 1 ↦ (q.1, mkHalfClamped (2 * (1 - q.2.1)))) (x, r) :=
          contMDiff_fst.contMDiffAt.prodMk (((contMDiffOn_iccScaleRight k r hr).contMDiffAt
            ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hr)).comp (x, r) contMDiff_snd.contMDiffAt)
        exact ((contMDiffAt_subtype_iff (U := ⟨{p : M × Icc (0 : ℝ) 1 | 1 / 2 < (p.2 : ℝ)}, _⟩)
          (x := ⟨(x, r), hr⟩)).mpr h1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨⟨_, s⟩, _⟩ ↦ Prod.ext rfl (mkHalfClamped_eq_mkHalf (mul_nonneg zero_le_two (sub_nonneg.mpr s.2.2))).symm) }

lemma cylLeftCollar_bdy (x : M) : (cylLeftCollar I k M).bdy x = (x, (⊥ : Icc (0 : ℝ) 1)) := by
  refine Prod.ext rfl ?_; ext; change (0 : ℝ) / 2 = 0; norm_num

lemma cylRightCollar_bdy (x : M) : (cylRightCollar I k M).bdy x = (x, (⊤ : Icc (0 : ℝ) 1)) := by
  refine Prod.ext rfl ?_; ext; change 1 - (0 : ℝ) / 2 = 1; norm_num

lemma disjoint_cylCollars : Disjoint (cylLeftCollar I k M).target (cylRightCollar I k M).target :=
  Set.disjoint_left.mpr fun p h1 h2 ↦ by
    have h1' : (p.2 : ℝ) < 1 / 2 := h1; have h2' : 1 / 2 < (p.2 : ℝ) := h2; linarith

end CylinderCollars

/-! ### Hausdorff Singular Manifolds and Smooth Bordisms -/

/-- A Hausdorff singular `I`-manifold on `X`: a Mathlib `SingularManifold` whose underlying
manifold `M` is Hausdorff (`T2Space`).

The Hausdorff condition is required for unoriented bordism to be non-trivial: without `T2Space`,
for any closed smooth manifold `M` the non-Hausdorff forked cylinder
`(M × [0, 1] ⊕ M × [0, 1]) / (inl (x, t) ~ inr (x, t) for t > 0)` is a compact smooth manifold
with boundary `M ⊔ M ⊔ M`, which composed with `∅ ~ M ⊔ M` makes every manifold null-bordant. -/
structure HausdorffSingularManifold.{u} (X : Type*) [TopologicalSpace X] (k : WithTop ℕ∞)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    extends SingularManifold.{u} X k I where
  [t2Space : T2Space M]

namespace HausdorffSingularManifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : WithTop ℕ∞}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

instance {s : HausdorffSingularManifold X k I} : TopologicalSpace s.M := s.topSpaceM
instance {s : HausdorffSingularManifold X k I} : ChartedSpace H s.M := s.chartedSpace
instance {s : HausdorffSingularManifold X k I} : IsManifold I k s.M := s.isManifold
instance {s : HausdorffSingularManifold X k I} : CompactSpace s.M := s.compactSpace
instance {s : HausdorffSingularManifold X k I} : BoundarylessManifold I s.M := s.boundaryless
instance {s : HausdorffSingularManifold X k I} : T2Space s.M := s.t2Space

/-- Upgrade a Mathlib `SingularManifold` with `[T2Space s.M]` to a `HausdorffSingularManifold`. -/
abbrev ofSingular (s : SingularManifold.{u} X k I) [T2Space s.M] :
    HausdorffSingularManifold.{u} X k I := ⟨s⟩

/-- Empty Hausdorff singular manifold over `X`. -/
abbrev empty (X : Type*) [TopologicalSpace X] (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I k M] [IsEmpty M] [T2Space M] :
    HausdorffSingularManifold.{u} X k I where
  M := M; f x := (IsEmpty.false x).elim
  hf := by rw [continuous_iff_continuousAt]; exact fun x ↦ (IsEmpty.false x).elim

/-- Disjoint union of two Hausdorff singular manifolds over `X`. -/
abbrev sum (s t : HausdorffSingularManifold.{u} X k I) : HausdorffSingularManifold.{u} X k I where
  M := s.M ⊕ t.M; f := Sum.elim s.f t.f; hf := s.hf.sumElim t.hf

/-- Push forward a Hausdorff singular manifold along a continuous map `φ : X → Y`. -/
abbrev map (s : HausdorffSingularManifold.{u} X k I) {φ : X → Y} (hφ : Continuous φ) :
    HausdorffSingularManifold.{u} Y k I where
  M := s.M; f := φ ∘ s.f; hf := hφ.comp s.hf

end HausdorffSingularManifold

/-- A smooth unoriented bordism between two Hausdorff singular `I`-manifolds `s` and `t` on `X`.
Smooth boundary collars for `s.M` and `t.M` are carried directly as data so that transitivity
is constructed directly by smooth collar gluing (`W₁ ∪_N W₂`). -/
structure SmoothBordism.{u} {X : Type*} [TopologicalSpace X] {k : WithTop ℕ∞}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (s t : HausdorffSingularManifold.{u} X k I) where
  W : Type u
  [topSpaceW : TopologicalSpace W]
  [t2SpaceW : T2Space W]
  [chartedSpaceW : ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [isManifoldW : IsManifold (I.prod (𝓡∂ 1)) k W]
  [compactSpaceW : CompactSpace W]
  F : W → X
  hF : Continuous F
  leftCollar : BoundaryCollar I k s.M W
  rightCollar : BoundaryCollar I k t.M W
  disjoint_collars : Disjoint leftCollar.target rightCollar.target
  boundary_eq : (I.prod (𝓡∂ 1)).boundary W = Set.range leftCollar.bdy ∪ Set.range rightCollar.bdy
  left_compat : ∀ x : s.M, F (leftCollar.bdy x) = s.f x
  right_compat : ∀ y : t.M, F (rightCollar.bdy y) = t.f y

namespace SmoothBordism

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : WithTop ℕ∞}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

instance {s t : HausdorffSingularManifold X k I} (B : SmoothBordism s t) : TopologicalSpace B.W := B.topSpaceW
instance {s t : HausdorffSingularManifold X k I} (B : SmoothBordism s t) : T2Space B.W := B.t2SpaceW
instance {s t : HausdorffSingularManifold X k I} (B : SmoothBordism s t) :
    ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) B.W := B.chartedSpaceW
instance {s t : HausdorffSingularManifold X k I} (B : SmoothBordism s t) :
    IsManifold (I.prod (𝓡∂ 1)) k B.W := B.isManifoldW
instance {s t : HausdorffSingularManifold X k I} (B : SmoothBordism s t) : CompactSpace B.W := B.compactSpaceW

lemma isClosed_range_rightCollar_bdy (hk : k ≠ 0) {s t : HausdorffSingularManifold X k I}
    (B : SmoothBordism s t) : IsClosed (Set.range B.rightCollar.bdy) := by
  rw [← isOpen_compl_iff]
  have hcompl : (Set.range B.rightCollar.bdy)ᶜ = (I.prod (𝓡∂ 1)).interior B.W ∪ B.leftCollar.target := by
    ext w; constructor
    · intro hw
      rcases (I.prod (𝓡∂ 1)).isInteriorPoint_or_isBoundaryPoint w with hi | hb
      · exact Or.inl hi
      · have hb' : w ∈ (I.prod (𝓡∂ 1)).boundary B.W := hb
        rw [B.boundary_eq] at hb'
        rcases hb' with ⟨x, rfl⟩ | hR
        · exact Or.inr (B.leftCollar.bdy_mem_target x)
        · exact absurd hR hw
    · rintro (hi | hL) ⟨y, rfl⟩
      · exact Set.disjoint_left.mp (I.prod (𝓡∂ 1)).disjoint_interior_boundary hi (B.rightCollar.bdy_mem_boundary hk y)
      · exact Set.disjoint_left.mp B.disjoint_collars hL (B.rightCollar.bdy_mem_target y)
  rw [hcompl]; exact ((I.prod (𝓡∂ 1)).isOpen_interior hk).union B.leftCollar.isOpen_target

/-- Symmetry: swap the two boundary components of a bordism. -/
def symm {s t : HausdorffSingularManifold X k I} (B : SmoothBordism s t) : SmoothBordism t s where
  W := B.W; F := B.F; hF := B.hF
  leftCollar := B.rightCollar; rightCollar := B.leftCollar
  disjoint_collars := B.disjoint_collars.symm
  boundary_eq := B.boundary_eq.trans (union_comm _ _)
  left_compat := B.right_compat; right_compat := B.left_compat

lemma isClosed_range_leftCollar_bdy (hk : k ≠ 0) {s t : HausdorffSingularManifold X k I}
    (B : SmoothBordism s t) : IsClosed (Set.range B.leftCollar.bdy) :=
  B.symm.isClosed_range_rightCollar_bdy hk

/-- Any `C^k` diffeomorphism `φ : s.M ≃ₘ^k t.M` compatible with the reference maps induces a
cylinder bordism `s.M × [0, 1]`. -/
def ofDiffeomorph {s t : HausdorffSingularManifold.{u} X k I} (φ : Diffeomorph I I s.M t.M k)
    (hcompat : ∀ x : s.M, t.f (φ x) = s.f x) : SmoothBordism s t where
  W := s.M × Icc (0 : ℝ) 1; F := fun p ↦ s.f p.1; hF := s.hf.comp continuous_fst
  leftCollar := cylLeftCollar I k s.M; rightCollar := (cylRightCollar I k s.M).preComp φ.symm
  disjoint_collars := disjoint_cylCollars I k s.M
  boundary_eq := by
    rw [boundary_product]; ext ⟨x, r⟩; constructor
    · rintro ⟨_, rfl | rfl⟩
      exacts [Or.inl ⟨x, cylLeftCollar_bdy I k s.M x⟩,
        Or.inr ⟨φ x, by simp [BoundaryCollar.preComp_bdy, cylRightCollar_bdy]⟩]
    · rintro (⟨x', hx⟩ | ⟨y, hy⟩)
      · rw [cylLeftCollar_bdy] at hx; cases hx; exact ⟨mem_univ _, Or.inl rfl⟩
      · simp only [BoundaryCollar.preComp_bdy, cylRightCollar_bdy] at hy; cases hy; exact ⟨mem_univ _, Or.inr rfl⟩
  left_compat := fun x ↦ by rw [cylLeftCollar_bdy]
  right_compat := fun y ↦ by simp only [BoundaryCollar.preComp_bdy, cylRightCollar_bdy]; simpa using (hcompat (φ.symm y)).symm

/-- Reflexivity via the cylinder `s.M × [0, 1]`. -/
def refl (s : HausdorffSingularManifold.{u} X k I) : SmoothBordism s s :=
  ofDiffeomorph (Diffeomorph.refl I s.M k) (fun _ ↦ rfl)

/-- Transitivity by smooth collar gluing `W₁ ∪_{u.M} W₂`. -/
def trans (hk : k ≠ 0) {s u t : HausdorffSingularManifold.{u} X k I}
    (B₁ : SmoothBordism s u) (B₂ : SmoothBordism u t) : SmoothBordism s t :=
  let D : GluingData I k u.M B₁.W B₂.W :=
    { c₁ := B₁.rightCollar, c₂ := B₂.leftCollar
      hclosed₁ := B₁.isClosed_range_rightCollar_bdy hk
      hclosed₂ := B₂.isClosed_range_leftCollar_bdy hk }
  have hdisj₁ : Disjoint B₁.leftCollar.target (Set.range D.c₁.bdy) :=
    B₁.disjoint_collars.mono_right (range_subset_iff.mpr B₁.rightCollar.bdy_mem_target)
  have hdisj₂ : Disjoint B₂.rightCollar.target (Set.range D.c₂.bdy) :=
    B₂.disjoint_collars.symm.mono_right (range_subset_iff.mpr B₂.leftCollar.bdy_mem_target)
  { W := D.GluedManifold
    F := D.liftMap B₁.F B₂.F (fun x ↦ (B₁.right_compat x).trans (B₂.left_compat x).symm)
    hF := D.continuous_liftMap B₁.F B₂.F B₁.hF B₂.hF _
    leftCollar := D.pushCollarLeft B₁.leftCollar hdisj₁
    rightCollar := D.pushCollarRight B₂.rightCollar hdisj₂
    disjoint_collars := D.disjoint_U₁_U₂.mono
      (D.pushCollarLeft_target_subset_U₁ B₁.leftCollar hdisj₁)
      (D.pushCollarRight_target_subset_U₂ B₂.rightCollar hdisj₂)
    boundary_eq := by
      rw [D.boundary_gluedManifold hk, B₁.boundary_eq, B₂.boundary_eq]; ext z; constructor
      · rintro (⟨w₁, ⟨⟨x, rfl⟩ | hR, hw₁⟩, rfl⟩ | ⟨w₂, ⟨hL | ⟨y, rfl⟩, hw₂⟩, rfl⟩)
        exacts [Or.inl ⟨x, rfl⟩, absurd hR hw₁, absurd hL hw₂, Or.inr ⟨y, rfl⟩]
      · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
        exacts [Or.inl ⟨_, ⟨Or.inl ⟨x, rfl⟩, Set.disjoint_left.mp hdisj₁ (B₁.leftCollar.bdy_mem_target x)⟩, rfl⟩,
          Or.inr ⟨_, ⟨Or.inr ⟨y, rfl⟩, Set.disjoint_left.mp hdisj₂ (B₂.rightCollar.bdy_mem_target y)⟩, rfl⟩]
    left_compat := B₁.left_compat, right_compat := B₂.right_compat }

/-- Disjoint union of two bordisms. -/
def sum {s₁ s₂ t₁ t₂ : HausdorffSingularManifold.{u} X k I}
    (B₁ : SmoothBordism s₁ t₁) (B₂ : SmoothBordism s₂ t₂) :
    SmoothBordism (s₁.sum s₂) (t₁.sum t₂) where
  W := B₁.W ⊕ B₂.W; F := Sum.elim B₁.F B₂.F; hF := B₁.hF.sumElim B₂.hF
  leftCollar := B₁.leftCollar.sum B₂.leftCollar; rightCollar := B₁.rightCollar.sum B₂.rightCollar
  disjoint_collars := Set.disjoint_left.mpr fun z hzL hzR ↦ by
    rcases B₁.leftCollar.sum_target_subset B₂.leftCollar hzL with ⟨w₁, hw₁L, rfl⟩ | ⟨w₂, hw₂L, rfl⟩
    · rcases B₁.rightCollar.sum_target_subset B₂.rightCollar hzR with ⟨w₁', hw₁R, h⟩ | ⟨_, _, h⟩
      · exact Set.disjoint_left.mp B₁.disjoint_collars hw₁L (Sum.inl_injective h ▸ hw₁R)
      · exact Sum.inr_ne_inl h
    · rcases B₁.rightCollar.sum_target_subset B₂.rightCollar hzR with ⟨_, _, h⟩ | ⟨w₂', hw₂R, h⟩
      · exact Sum.inl_ne_inr h
      · exact Set.disjoint_left.mp B₂.disjoint_collars hw₂L (Sum.inr_injective h ▸ hw₂R)
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion, B₁.boundary_eq, B₂.boundary_eq]; ext z; constructor
    · rintro (⟨_, ⟨x, rfl⟩ | ⟨y, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩ | ⟨y, rfl⟩, rfl⟩)
      exacts [Or.inl ⟨.inl x, rfl⟩, Or.inr ⟨.inl y, rfl⟩, Or.inl ⟨.inr x, rfl⟩, Or.inr ⟨.inr y, rfl⟩]
    · rintro (⟨x | x, rfl⟩ | ⟨y | y, rfl⟩)
      exacts [Or.inl ⟨_, Or.inl ⟨x, rfl⟩, rfl⟩, Or.inr ⟨_, Or.inl ⟨x, rfl⟩, rfl⟩,
        Or.inl ⟨_, Or.inr ⟨y, rfl⟩, rfl⟩, Or.inr ⟨_, Or.inr ⟨y, rfl⟩, rfl⟩]
  left_compat := fun | .inl x => B₁.left_compat x | .inr x => B₂.left_compat x
  right_compat := fun | .inl y => B₁.right_compat y | .inr y => B₂.right_compat y

/-- Every Hausdorff singular manifold `s` satisfies `s + s ~ ∅` via the cylinder `s.M × [0, 1]`. -/
def sumSelfEmpty (s : HausdorffSingularManifold.{u} X k I) :
    SmoothBordism (s.sum s) (HausdorffSingularManifold.empty X PEmpty I) where
  W := s.M × Icc (0 : ℝ) 1; F := fun p ↦ s.f p.1; hF := s.hf.comp continuous_fst
  leftCollar := (cylLeftCollar I k s.M).sumDisjoint (cylRightCollar I k s.M) (disjoint_cylCollars I k s.M)
  rightCollar := BoundaryCollar.empty; disjoint_collars := disjoint_empty _
  boundary_eq := by
    rw [boundary_product]; ext ⟨x, r⟩; constructor
    · rintro ⟨_, rfl | rfl⟩
      exacts [Or.inl ⟨.inl x, cylLeftCollar_bdy I k s.M x⟩, Or.inl ⟨.inr x, cylRightCollar_bdy I k s.M x⟩]
    · rintro (⟨x' | x', hx⟩ | ⟨e, _⟩)
      · cases (cylLeftCollar_bdy I k s.M x').symm.trans hx; exact ⟨mem_univ _, Or.inl rfl⟩
      · cases (cylRightCollar_bdy I k s.M x').symm.trans hx; exact ⟨mem_univ _, Or.inr rfl⟩
      · exact e.elim
  left_compat := fun
    | .inl x => congrArg (fun p : s.M × Icc (0 : ℝ) 1 ↦ s.f p.1) (cylLeftCollar_bdy I k s.M x)
    | .inr x => congrArg (fun p : s.M × Icc (0 : ℝ) 1 ↦ s.f p.1) (cylRightCollar_bdy I k s.M x)
  right_compat := fun e ↦ e.elim

/-- Push forward a bordism along a continuous map `φ : X → Y`. -/
def map {s t : HausdorffSingularManifold.{u} X k I} (B : SmoothBordism s t) {φ : X → Y}
    (hφ : Continuous φ) : SmoothBordism (s.map hφ) (t.map hφ) where
  W := B.W; F := φ ∘ B.F; hF := hφ.comp B.hF
  leftCollar := B.leftCollar; rightCollar := B.rightCollar
  disjoint_collars := B.disjoint_collars; boundary_eq := B.boundary_eq
  left_compat := fun x ↦ congrArg φ (B.left_compat x)
  right_compat := fun y ↦ congrArg φ (B.right_compat y)

/-- A homotopy `H : φ ≃ ψ` induces a cylinder bordism `s.M × [0, 1] → Y` between `s.map φ` and `s.map ψ`. -/
def ofHomotopy (s : HausdorffSingularManifold.{u} X k I) {φ ψ : C(X, Y)}
    (H : ContinuousMap.Homotopy φ ψ) : SmoothBordism (s.map φ.continuous) (s.map ψ.continuous) where
  W := s.M × Icc (0 : ℝ) 1; F := fun p ↦ H (p.2, s.f p.1)
  hF := H.continuous.comp (continuous_snd.prodMk (s.hf.comp continuous_fst))
  leftCollar := cylLeftCollar I k s.M; rightCollar := cylRightCollar I k s.M
  disjoint_collars := disjoint_cylCollars I k s.M
  boundary_eq := by
    rw [boundary_product]; ext ⟨x, r⟩; constructor
    · rintro ⟨_, rfl | rfl⟩
      exacts [Or.inl ⟨x, cylLeftCollar_bdy I k s.M x⟩, Or.inr ⟨x, cylRightCollar_bdy I k s.M x⟩]
    · rintro (⟨x', hx⟩ | ⟨x', hx⟩)
      · cases (cylLeftCollar_bdy I k s.M x').symm.trans hx; exact ⟨mem_univ _, Or.inl rfl⟩
      · cases (cylRightCollar_bdy I k s.M x').symm.trans hx; exact ⟨mem_univ _, Or.inr rfl⟩
  left_compat := fun x ↦
    (congrArg (fun p : s.M × Icc (0 : ℝ) 1 ↦ H (p.2, s.f p.1)) (cylLeftCollar_bdy I k s.M x)).trans (H.map_zero_left (s.f x))
  right_compat := fun x ↦
    (congrArg (fun p : s.M × Icc (0 : ℝ) 1 ↦ H (p.2, s.f p.1)) (cylRightCollar_bdy I k s.M x)).trans (H.map_one_left (s.f x))

end SmoothBordism

/-! ### Unoriented Bordism Group `𝔑_n(X)` -/

/-- Two Hausdorff singular `I`-manifolds on `X` are smoothly bordant if there exists a `SmoothBordism` between them. -/
def SmoothBordant {X : Type*} [TopologicalSpace X] {k : WithTop ℕ∞}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (s t : HausdorffSingularManifold.{0} X k I) : Prop :=
  Nonempty (SmoothBordism s t)

/-- Setoid of smooth bordism on `n`-dimensional `C^k` Hausdorff singular manifolds over `X` (`k ≠ 0`). -/
def smoothBordismSetoid (k : WithTop ℕ∞) (hk : k ≠ 0) (n : ℕ)
    (X : Type*) [TopologicalSpace X] : Setoid (HausdorffSingularManifold.{0} X k (𝓡 n)) where
  r := SmoothBordant
  iseqv := ⟨fun s ↦ ⟨SmoothBordism.refl s⟩, fun ⟨B⟩ ↦ ⟨B.symm⟩, fun ⟨B₁⟩ ⟨B₂⟩ ↦ ⟨B₁.trans hk B₂⟩⟩

/-- The `n`-th `C^k` unoriented geometric bordism group of `X` (for `k ≠ 0`). -/
def UnorientedBordismGroupK (k : WithTop ℕ∞) (hk : k ≠ 0) (n : ℕ)
    (X : Type*) [TopologicalSpace X] : Type _ :=
  Quotient (smoothBordismSetoid k hk n X)

/-- Smoothness witness `(∞ : WithTop ℕ∞) ≠ 0`. -/
lemma enatTop_ne_zero : ((∞ : WithTop ℕ∞) ≠ 0) := WithTop.coe_ne_zero.mpr ENat.top_ne_zero

/-- The `n`-th smooth (`C^∞`) unoriented geometric bordism group `𝔑_n(X)` of a topological space `X`. -/
abbrev UnorientedBordismGroup (n : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  UnorientedBordismGroupK (∞ : WithTop ℕ∞) enatTop_ne_zero n X

namespace UnorientedBordismGroupK

variable {k : WithTop ℕ∞} {hk : k ≠ 0} {n : ℕ}
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Equivalence class of a Hausdorff singular manifold in `UnorientedBordismGroupK`. -/
def mk (s : HausdorffSingularManifold.{0} X k (𝓡 n)) : UnorientedBordismGroupK k hk n X :=
  Quotient.mk (smoothBordismSetoid k hk n X) s

instance : Zero (UnorientedBordismGroupK k hk n X) :=
  ⟨mk (HausdorffSingularManifold.empty X PEmpty (𝓡 n))⟩

instance : Add (UnorientedBordismGroupK k hk n X) :=
  ⟨Quotient.lift₂ (fun s t ↦ mk (s.sum t)) fun _ _ _ _ ⟨B₁⟩ ⟨B₂⟩ ↦ Quotient.sound ⟨B₁.sum B₂⟩⟩

instance : Neg (UnorientedBordismGroupK k hk n X) := ⟨id⟩

lemma mk_add_mk (s t : HausdorffSingularManifold.{0} X k (𝓡 n)) :
    (mk s : UnorientedBordismGroupK k hk n X) + mk t = mk (s.sum t) := rfl

lemma add_self_eq_zero (x : UnorientedBordismGroupK k hk n X) : x + x = 0 :=
  Quotient.inductionOn' x fun s ↦ Quotient.sound ⟨SmoothBordism.sumSelfEmpty s⟩

instance : AddCommGroup (UnorientedBordismGroupK k hk n X) where
  add := (· + ·); zero := 0; neg := id; nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := Quotient.inductionOn₃' a b c fun s t u ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      (Diffeomorph.sumAssoc (I := 𝓡 n) (M := s.M) (M' := t.M) (M'' := u.M) (n := k))
      (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)⟩
  zero_add a := Quotient.inductionOn' a fun s ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      ((Diffeomorph.sumComm (I := 𝓡 n) (M := PEmpty) (M' := s.M) (n := k)).trans
        (Diffeomorph.sumEmpty (I := 𝓡 n) (M := s.M) (M' := PEmpty) (n := k)))
      (fun | .inl e => e.elim | .inr _ => rfl)⟩
  add_zero a := Quotient.inductionOn' a fun s ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      (Diffeomorph.sumEmpty (I := 𝓡 n) (M := s.M) (M' := PEmpty) (n := k))
      (fun | .inl _ => rfl | .inr e => e.elim)⟩
  add_comm a b := Quotient.inductionOn₂' a b fun s t ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      (Diffeomorph.sumComm (I := 𝓡 n) (M := s.M) (M' := t.M) (n := k))
      (fun | .inl _ => rfl | .inr _ => rfl)⟩
  neg_add_cancel a := add_self_eq_zero a

private def zmod2Smul (r : ZMod 2) (x : UnorientedBordismGroupK k hk n X) :
    UnorientedBordismGroupK k hk n X :=
  match r with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x

/-- Every unoriented bordism group is a `ZMod 2`-vector space. -/
instance : Module (ZMod 2) (UnorientedBordismGroupK k hk n X) where
  smul := zmod2Smul; one_smul _ := rfl; zero_smul _ := rfl
  mul_smul r s x := by change zmod2Smul (r * s) x = zmod2Smul r (zmod2Smul s x); fin_cases r <;> fin_cases s <;> rfl
  smul_zero r := by change zmod2Smul r 0 = 0; fin_cases r <;> rfl
  smul_add r x y := by change zmod2Smul r (x + y) = zmod2Smul r x + zmod2Smul r y; fin_cases r; exact (zero_add 0).symm; rfl
  add_smul r s x := by
    change zmod2Smul (r + s) x = zmod2Smul r x + zmod2Smul s x
    fin_cases r <;> fin_cases s
    exacts [(zero_add 0).symm, (zero_add x).symm, (add_zero x).symm, (add_self_eq_zero x).symm]

/-- Functorial induced homomorphism `𝔑_n(X) →+ 𝔑_n(Y)` for a continuous map `φ : C(X, Y)`. -/
def map (φ : C(X, Y)) : UnorientedBordismGroupK k hk n X →+ UnorientedBordismGroupK k hk n Y where
  toFun := Quotient.lift (fun s ↦ mk (s.map φ.continuous)) fun _ _ ⟨B⟩ ↦ Quotient.sound ⟨B.map φ.continuous⟩
  map_zero' := Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) PEmpty k) (fun e ↦ e.elim)⟩
  map_add' a b := Quotient.inductionOn₂' a b fun s t ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) (s.M ⊕ t.M) k)
      (fun | .inl _ => rfl | .inr _ => rfl)⟩

lemma map_id : map (k := k) (hk := hk) (n := n) (ContinuousMap.id X) = AddMonoidHom.id _ := by
  ext a; exact Quotient.inductionOn' a fun s ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) s.M k) (fun _ ↦ rfl)⟩

lemma map_comp (ψ : C(Y, Z)) (φ : C(X, Y)) :
    map (k := k) (hk := hk) (n := n) (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext a; exact Quotient.inductionOn' a fun s ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) s.M k) (fun _ ↦ rfl)⟩

/-- Homotopic continuous maps induce identical homomorphisms on unoriented bordism groups. -/
theorem map_eq_of_homotopic {φ ψ : C(X, Y)} (h : ContinuousMap.Homotopic φ ψ) :
    map (k := k) (hk := hk) (n := n) φ = map ψ := by
  rcases h with ⟨H⟩; ext a
  exact Quotient.inductionOn' a fun s ↦ Quotient.sound ⟨SmoothBordism.ofHomotopy s H⟩

end UnorientedBordismGroupK

namespace UnorientedBordismGroup

/-- Induced group homomorphism `UnorientedBordismGroup n X →+ UnorientedBordismGroup n Y`. -/
def map (n : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y)) :
    UnorientedBordismGroup n X →+ UnorientedBordismGroup n Y := UnorientedBordismGroupK.map φ

lemma map_id (n : ℕ) (X : Type*) [TopologicalSpace X] :
    map n (ContinuousMap.id X) = AddMonoidHom.id _ := UnorientedBordismGroupK.map_id

lemma map_comp (n : ℕ) {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (ψ : C(Y, Z)) (φ : C(X, Y)) :
    map n (ψ.comp φ) = (map n ψ).comp (map n φ) := UnorientedBordismGroupK.map_comp ψ φ

lemma map_eq_of_homotopic (n : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ ψ : C(X, Y)} (h : ContinuousMap.Homotopic φ ψ) : map n φ = map n ψ :=
  UnorientedBordismGroupK.map_eq_of_homotopic h

end UnorientedBordismGroup

/-- Every element of `UnorientedBordismGroup n X` has order 2, and homotopic continuous maps
induce the same homomorphism on `UnorientedBordismGroup n`. -/
theorem unorientedBordismGroup_structure (n : ℕ) (X : Type) [TopologicalSpace X] :
    (∀ x : UnorientedBordismGroup n X, x + x = 0) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (f g : C(X, Y)),
      ContinuousMap.Homotopic f g →
      UnorientedBordismGroup.map n f = UnorientedBordismGroup.map n g) :=
  ⟨UnorientedBordismGroupK.add_self_eq_zero, fun _ _ _ _ h ↦ UnorientedBordismGroup.map_eq_of_homotopic n h⟩

/-! ### 0-Dimensional Concrete Sanity Checks -/

section SanityChecks

/-- Canonical homeomorphism `Unit ≃ₜ EuclideanSpace ℝ (Fin 0)`. -/
def unitHomeoZero : Unit ≃ₜ EuclideanSpace ℝ (Fin 0) where
  toFun := fun _ ↦ 0; invFun := fun _ ↦ ()
  left_inv := fun () ↦ rfl; right_inv := fun v ↦ by ext i; exact i.elim0
  continuous_toFun := continuous_const; continuous_invFun := continuous_const

/-- Charted space structure on `Unit` over `EuclideanSpace ℝ (Fin 0)`. -/
instance instChartedSpaceUnitZero : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit where
  atlas := {unitHomeoZero.toOpenPartialHomeomorph}
  chartAt _ := unitHomeoZero.toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _; chart_mem_atlas _ := mem_singleton _

/-- `Unit` is a smooth 0-dimensional manifold modelled on `𝓡 0`. -/
instance instIsManifoldUnitZero : IsManifold (𝓡 0) ∞ Unit := by
  apply isManifold_of_contDiffOn; intro e e' he he'
  rw [mem_singleton_iff.mp he, mem_singleton_iff.mp he']
  exact contDiffOn_id.congr fun v _ ↦ by ext i; exact i.elim0

/-- Explicit non-empty 0-dimensional Hausdorff singular manifold: a single point `Unit` over `PUnit`. -/
def pointSingularManifold : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 0) where
  M := Unit; f := fun _ ↦ PUnit.unit; hf := continuous_const

/-- The bordism class of the empty 0-manifold equals `0` in `UnorientedBordismGroup 0 PUnit`. -/
theorem empty_class_eq_zero :
    UnorientedBordismGroupK.mk (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 0)) =
      (0 : UnorientedBordismGroup 0 PUnit) := rfl

/-- Sanity check: twice the class of a single point vanishes in `UnorientedBordismGroup 0 PUnit`. -/
theorem two_nsmul_point_eq_zero :
    (2 : ℕ) • (UnorientedBordismGroupK.mk pointSingularManifold : UnorientedBordismGroup 0 PUnit) = 0 := by
  rw [two_nsmul]; exact UnorientedBordismGroupK.add_self_eq_zero _

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism
