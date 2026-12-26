/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.OrientedAtlasCohomologyBridges
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.OrientedAtlasNormalSOBridge
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedClosedDiskTwo
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.StokesWitnesses

/-!
# Unified Orientation Bridges: Smooth 1/2-Manifolds and `S¹`/`D²` Checks

Completes the unified orientation bridges from `OrientedAtlas` to all orientation structures,
re-exporting the cohomology/bundle bridges (`OrientedAtlasCohomologyBridges`) and normal `SO`
bridge (`OrientedAtlasNormalSOBridge`), and adding:

1. **1D and 2D oriented smooth manifolds:** `orientedAtlasToSmoothManifold1`
   (`OrientedAtlas (𝓡 1) M → OrientedSmoothManifold1`) and `orientedAtlasToSmoothManifold2`
   (`OrientedAtlas J2 W → OrientedSmoothManifold2`), preserving orientation reversal (`O.neg ↦ .reverse`).
2. **Concrete non-vacuous sanity checks:** applies all four bridges to `smoothSphereOneOrientedAtlas`
   on `SmoothSphere 1` (verifying `BundleOrientation`, `IntManifoldOrientation`, exact match with
   `orientedSmoothSphere1`, inward normal `-z` in `Gr̃_1(ℝ²) ≃ₜ S¹`, and strict flips under `.neg`),
   and Bridge 3 to `closedDiskTwoOrientedAtlas` on `ClosedDiskTwo`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open scoped Classical ContDiff RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Bridge 3: `OrientedAtlas` → `OrientedSmoothManifold1` and `OrientedSmoothManifold2` -/

section SmoothManifoldBridges

/-- Flip a 1D chart when `ε = -1` so its orientation becomes positive. -/
def signedChart1 {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))) (ε : ℤˣ) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1)) :=
  if ε = 1 then e else OrientedSmoothManifold1.negChart e

private lemma negChart_negChart {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))) :
    OrientedSmoothManifold1.negChart (OrientedSmoothManifold1.negChart e) = e :=
  OpenPartialHomeomorph.ext _ _ (fun _ ↦ neg_neg _) (fun y ↦ by change e.symm (-(-y)) = e.symm y; rw [neg_neg]) rfl

private lemma signedChart1_neg {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))) (ε : ℤˣ) :
    signedChart1 e (-ε) = OrientedSmoothManifold1.negChart (signedChart1 e ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signedChart1, negChart_negChart]

private lemma deriv1_eq_det (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    L (EuclideanSpace.single 0 1) 0 = L.det := by
  change _ = LinearMap.det L.toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis L.toLinearMap, Matrix.det_fin_one]
  simp [LinearMap.toMatrix_apply]

private lemma negChart_mem_maximalAtlas {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))} (he : e ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M) :
    OrientedSmoothManifold1.negChart e ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contDiff_neg.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
    ((contMDiffOn_symm_of_mem_maximalAtlas he).comp contDiff_neg.contMDiff.contMDiffOn fun _ h ↦ h)

/-- Bridge 3a: Any `O : OrientedAtlas (𝓡 1) M` on a compact Hausdorff 1-manifold induces an
`OrientedSmoothManifold1` with positively oriented charts `signedChart1 (O.chart i) (O.sign i)`. -/
def orientedAtlasToSmoothManifold1 {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] [CompactSpace M]
    (O : OrientedAtlas (𝓡 1) M) : OrientedSmoothManifold1.{u} where
  M := M
  orientAtlas := Set.range fun i : O.ι ↦ signedChart1 (O.chart i) (O.sign i)
  orientAtlas_subset := by
    rintro _ ⟨i, rfl⟩; by_cases h : O.sign i = 1
    · simpa [signedChart1, h] using IsManifold.subset_maximalAtlas (O.mem_atlas i)
    · simpa [signedChart1, h] using negChart_mem_maximalAtlas (IsManifold.subset_maximalAtlas (O.mem_atlas i))
  orientAtlas_cover x := let ⟨i, hi⟩ := O.covers x; ⟨signedChart1 (O.chart i) (O.sign i), ⟨i, rfl⟩,
    by by_cases h : O.sign i = 1 <;> simpa [signedChart1, h, OrientedSmoothManifold1.negChart] using hi⟩
  orientAtlas_pos := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ y hy
    let s (ε : ℤˣ) : ℝ := ((ε : ℤ) : ℝ)
    have hsy : s (O.sign i) • y ∈ ((𝓡 1).extendCoordChange (O.chart i) (O.chart j)).source := by
      rcases Int.units_eq_one_or (O.sign i) with hi | hi <;> rcases Int.units_eq_one_or (O.sign j) with hj | hj <;>
        simp [s, hi, hj, signedChart1, OrientedSmoothManifold1.negChart, ModelWithCorners.extendCoordChange] at hy ⊢ <;> exact hy
    have hpos := O.oriented i j (s (O.sign i) • y) hsy
    have hmd : ContMDiffOn (𝓡 1) (𝓡 1) ∞ ((O.chart i).symm.trans (O.chart j)) ((O.chart i).symm.trans (O.chart j)).source :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (O.mem_atlas j))).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (O.mem_atlas i))).mono inter_subset_left) fun _ h ↦ h.2
    have hsy' : s (O.sign i) • y ∈ ((O.chart i).symm.trans (O.chart j)).source :=
      ⟨by simpa [OpenPartialHomeomorph.extend_target] using hsy.1, by simpa [OpenPartialHomeomorph.extend_source] using hsy.2⟩
    have hdiff : HasFDerivAt ((O.chart i).symm.trans (O.chart j))
        (fderiv ℝ ((O.chart i).symm.trans (O.chart j)) (s (O.sign i) • y)) (s (O.sign i) • y) :=
      (((contMDiffOn_iff_contDiffOn.mp hmd).contDiffAt (((O.chart i).symm.trans (O.chart j)).open_source.mem_nhds hsy')).differentiableAt (by simp)).hasFDerivAt
    have hcomp := ((hasFDerivAt_id _).const_smul (s (O.sign j))).comp y (hdiff.comp y ((hasFDerivAt_id y).const_smul (s (O.sign i))))
    have hfun : ((signedChart1 (O.chart i) (O.sign i)).symm.trans (signedChart1 (O.chart j) (O.sign j)) : _ → _) =
        (s (O.sign j) • id) ∘ ((O.chart i).symm.trans (O.chart j)) ∘ (s (O.sign i) • ·) := by
      funext z; rcases Int.units_eq_one_or (O.sign i) with hi | hi <;> rcases Int.units_eq_one_or (O.sign j) with hj | hj <;>
        simp [s, hi, hj, signedChart1, OrientedSmoothManifold1.negChart]
    rw [hfun]; unfold deriv1; rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, PiLp.smul_apply, smul_eq_mul, deriv1_eq_det]
    have hfd : fderivWithin ℝ ((𝓡 1).extendCoordChange (O.chart i) (O.chart j)) (Set.range (𝓡 1)) (s (O.sign i) • y) =
        fderiv ℝ ((O.chart i).symm.trans (O.chart j)) (s (O.sign i) • y) := by
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl
    rw [hfd] at hpos; linarith

/-- Reversing `OrientedAtlas (𝓡 1) M` maps directly to `OrientedSmoothManifold1.reverse`. -/
theorem orientedAtlasToSmoothManifold1_neg {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] [CompactSpace M]
    (O : OrientedAtlas (𝓡 1) M) :
    orientedAtlasToSmoothManifold1 O.neg = (orientedAtlasToSmoothManifold1 O).reverse := by
  dsimp only [orientedAtlasToSmoothManifold1, OrientedSmoothManifold1.reverse]; congr 1
  ext e; constructor
  · rintro ⟨i, rfl⟩; exact ⟨signedChart1 (O.chart i) (O.sign i), ⟨i, rfl⟩, (signedChart1_neg _ _).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, signedChart1_neg _ _⟩

/-- Flip the first coordinate of a 2D boundary chart when `ε = -1`. -/
def signedChart2 {W : Type u} [TopologicalSpace W] (e : OpenPartialHomeomorph W H2) (ε : ℤˣ) :
    OpenPartialHomeomorph W H2 :=
  if ε = 1 then e else OrientedSmoothManifold2.negChart2 e

private lemma negChart2_negChart2 {W : Type u} [TopologicalSpace W] (e : OpenPartialHomeomorph W H2) :
    OrientedSmoothManifold2.negChart2 (OrientedSmoothManifold2.negChart2 e) = e :=
  OpenPartialHomeomorph.ext _ _ (fun _ ↦ Prod.ext (neg_neg _) rfl)
    (fun y ↦ by change e.symm (-(-y.1), y.2) = e.symm y; rw [neg_neg, Prod.mk.eta])
    (by ext w; change w ∈ (e.source ∩ e ⁻¹' univ) ∩ _ ↔ w ∈ e.source; simp)

private lemma signedChart2_neg {W : Type u} [TopologicalSpace W] (e : OpenPartialHomeomorph W H2) (ε : ℤˣ) :
    signedChart2 e (-ε) = OrientedSmoothManifold2.negChart2 (signedChart2 e ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signedChart2, negChart2_negChart2]

private lemma det2_eq_det (L : E2 →L[ℝ] E2) : det2 L = L.det := by
  let b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map e2ToR2.symm.toLinearEquiv
  change _ = LinearMap.det L.toLinearMap
  rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_fin_two]
  have hb0 : b 0 = (EuclideanSpace.single 0 1, 0) :=
    Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [b, e2ToR2]) (by ext i; rw [Subsingleton.elim i 0]; simp [b, e2ToR2])
  have hb1 : b 1 = (0, EuclideanSpace.single 0 1) :=
    Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [b, e2ToR2]) (by ext i; rw [Subsingleton.elim i 0]; simp [b, e2ToR2])
  have hrep : ∀ v : E2, b.repr v 0 = v.1 0 ∧ b.repr v 1 = v.2 0 := fun v ↦ by simp [b, e2ToR2, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, (hrep _).1, (hrep _).2, det2]

private def flipH2 : H2 ≃ₜ H2 := Homeomorph.prodCongr (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))) (Homeomorph.refl _)

private lemma flipH2_contMDiff : ContMDiff J2 J2 ∞ flipH2 := contMDiff_iff.mpr ⟨flipH2.continuous, fun _ _ ↦ by
  simp only [extChartAt, chartAt_self_eq]
  refine ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn.congr fun p hp ↦ ?_
  have hp_rg : p ∈ range J2 := by
    rcases (by simpa [OpenPartialHomeomorph.extend_target] using hp.1 : ∃ y : EuclideanHalfSpace 1, y.1 = p.2) with ⟨y, hy⟩
    exact ⟨(p.1, y), Prod.ext rfl hy⟩
  obtain ⟨h1, h2, _⟩ := J2_symm_eq_of_mem_range hp_rg
  exact Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change -(J2.symm p).1 0 = -p.1 0; rw [h1])
    (by ext i; rw [Subsingleton.elim i 0]; change (J2.symm p).2.1 0 = p.2 0; rw [h2])⟩

private lemma negChart2_mem_maximalAtlas {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W]
    [IsManifold J2 ∞ W] {e : OpenPartialHomeomorph W H2} (he : e ∈ IsManifold.maximalAtlas J2 ∞ W) :
    OrientedSmoothManifold2.negChart2 e ∈ IsManifold.maximalAtlas J2 ∞ W :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (flipH2_contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he).mono fun _ h ↦ h.1))
    (((contMDiffOn_symm_of_mem_maximalAtlas he).comp flipH2_contMDiff.contMDiffOn fun _ h ↦ h.2).congr fun _ _ ↦ rfl)

private lemma hasFDerivWithinAt_flipH2 {x : E2} (hx : x ∈ range J2) :
    HasFDerivWithinAt (J2 ∘ flipH2 ∘ J2.symm) (prodMapDiag (-1) 1) (range J2) x :=
  ((hasFDerivAt_smul_fin1 (-1) x.1).prodMap x (hasFDerivAt_smul_fin1 1 x.2)).hasFDerivWithinAt.congr
    (fun p hp ↦ by
      obtain ⟨h1, h2, _⟩ := J2_symm_eq_of_mem_range hp
      exact Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change -(J2.symm p).1 0 = (-1 : ℝ) * p.1 0; rw [h1]; ring)
        (by ext i; rw [Subsingleton.elim i 0]; change (J2.symm p).2.1 0 = 1 * p.2 0; rw [h2, one_mul]))
    (by obtain ⟨h1, h2, _⟩ := J2_symm_eq_of_mem_range hx
        exact Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change -(J2.symm x).1 0 = (-1 : ℝ) * x.1 0; rw [h1]; ring)
          (by ext i; rw [Subsingleton.elim i 0]; change (J2.symm x).2.1 0 = 1 * x.2 0; rw [h2, one_mul]))

/-- Bridge 3b: Any `O : OrientedAtlas J2 W` on a compact Hausdorff 2-manifold with boundary induces
an `OrientedSmoothManifold2` with positively oriented charts `signedChart2 (O.chart i) (O.sign i)`. -/
def orientedAtlasToSmoothManifold2 {W : Type u} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H2 W] [IsManifold J2 ∞ W] [CompactSpace W]
    (O : OrientedAtlas J2 W) : OrientedSmoothManifold2.{u} where
  W := W
  orientAtlas := Set.range fun i : O.ι ↦ signedChart2 (O.chart i) (O.sign i)
  orientAtlas_subset := by
    rintro _ ⟨i, rfl⟩
    by_cases h : O.sign i = 1
    · simpa [signedChart2, h] using IsManifold.subset_maximalAtlas (O.mem_atlas i)
    · simpa [signedChart2, h] using negChart2_mem_maximalAtlas (IsManifold.subset_maximalAtlas (O.mem_atlas i))
  orientAtlas_cover w := let ⟨i, hi⟩ := O.covers w; ⟨signedChart2 (O.chart i) (O.sign i), ⟨i, rfl⟩,
    by by_cases h : O.sign i = 1 <;> simpa [signedChart2, h, OrientedSmoothManifold2.negChart2] using hi⟩
  orientAtlas_pos := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x hx
    let f := J2 ∘ flipH2 ∘ J2.symm
    let g := J2 ∘ ((O.chart i).symm.trans (O.chart j)) ∘ J2.symm
    have hg_eq : EqOn (J2.extendCoordChange (O.chart i) (O.chart j)) g (range J2) := fun p _ ↦ rfl
    have hori_pt : ∀ y ∈ J2.symm ⁻¹' ((O.chart i).symm.trans (O.chart j)).source ∩ range J2,
        0 < ((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ) * det2 (fderivWithin ℝ g (range J2) y) := fun y hy ↦ by
      have hsrc : y ∈ (J2.extendCoordChange (O.chart i) (O.chart j)).source := by
        simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
          OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_source, mem_inter_iff, mem_preimage]
        exact ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
      have hpos := O.oriented i j y hsrc
      rw [fderivWithin_congr hg_eq (hg_eq hy.2), ← det2_eq_det] at hpos; exact hpos
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (O.sign i) with hi | hi <;> rcases Int.units_eq_one_or (O.sign j) with hj | hj
    · simp only [signedChart2, hi, hj, ↓reduceIte] at hx ⊢
      have h := hori_pt x hx; rw [hi, hj] at h; simp only [Units.val_one, Int.cast_one] at h; dsimp only [g] at h; linarith
    · simp only [signedChart2, hi, hj, hne, ↓reduceIte] at hx ⊢
      have hx' : x ∈ J2.symm ⁻¹' ((O.chart i).symm.trans (O.chart j)).source ∩ range J2 := ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩
      have hcomp : EqOn (J2 ∘ ((O.chart i).symm.trans (OrientedSmoothManifold2.negChart2 (O.chart j))) ∘ J2.symm)
          (f ∘ g) (range J2) := fun p _ ↦ by
        change J2 (flipH2 ((O.chart j) ((O.chart i).symm (J2.symm p)))) =
          J2 (flipH2 (J2.symm (J2 ((O.chart j) ((O.chart i).symm (J2.symm p))))))
        rw [J2.left_inv]
      have hfd := ((hasFDerivWithinAt_flipH2 (show g x ∈ range J2 from mem_range_self _)).comp x
        (hasFDerivWithinAt_chartTrans (IsManifold.subset_maximalAtlas (O.mem_atlas i))
          (IsManifold.subset_maximalAtlas (O.mem_atlas j)) hx') (fun _ _ ↦ mem_range_self _)).congr
        hcomp (hcomp hx.2) |>.fderivWithin (J2.uniqueDiffOn x hx.2)
      rw [hfd, det2_comp, det2_prodMapDiag]
      have h := hori_pt x hx'; rw [hi, hj] at h; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
      dsimp only [g] at h; linarith
    · simp only [signedChart2, hi, hj, hne, ↓reduceIte] at hx ⊢
      have hfx : f x ∈ J2.symm ⁻¹' ((O.chart i).symm.trans (O.chart j)).source ∩ range J2 :=
        ⟨by rw [mem_preimage]; dsimp only [f]; rw [Function.comp_apply, Function.comp_apply, J2.left_inv]; exact ⟨hx.1.1.2, hx.1.2⟩, mem_range_self _⟩
      have hcomp : EqOn (J2 ∘ ((OrientedSmoothManifold2.negChart2 (O.chart i)).symm.trans (O.chart j)) ∘ J2.symm)
          (g ∘ f) (range J2) := fun p _ ↦ by
        change J2 ((O.chart j) ((O.chart i).symm (flipH2 (J2.symm p)))) =
          J2 ((O.chart j) ((O.chart i).symm (J2.symm (J2 (flipH2 (J2.symm p))))))
        rw [J2.left_inv]
      have hfd := ((hasFDerivWithinAt_chartTrans (IsManifold.subset_maximalAtlas (O.mem_atlas i))
          (IsManifold.subset_maximalAtlas (O.mem_atlas j)) hfx).comp x (hasFDerivWithinAt_flipH2 hx.2)
          (fun _ _ ↦ mem_range_self _)).congr hcomp (hcomp hx.2) |>.fderivWithin (J2.uniqueDiffOn x hx.2)
      rw [hfd, det2_comp, det2_prodMapDiag]
      have h := hori_pt (f x) hfx; rw [hi, hj] at h; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
      dsimp only [g] at h; linarith
    · simp only [signedChart2, hi, hj, hne, ↓reduceIte] at hx ⊢
      have hfx : f x ∈ J2.symm ⁻¹' ((O.chart i).symm.trans (O.chart j)).source ∩ range J2 :=
        ⟨by rw [mem_preimage]; dsimp only [f]; rw [Function.comp_apply, Function.comp_apply, J2.left_inv]; exact ⟨hx.1.1.2, hx.1.2.1⟩, mem_range_self _⟩
      have hcomp : EqOn (J2 ∘ ((OrientedSmoothManifold2.negChart2 (O.chart i)).symm.trans
          (OrientedSmoothManifold2.negChart2 (O.chart j))) ∘ J2.symm) ((f ∘ g) ∘ f) (range J2) := fun p _ ↦ by
        change J2 (flipH2 ((O.chart j) ((O.chart i).symm (flipH2 (J2.symm p))))) =
          J2 (flipH2 (J2.symm (J2 ((O.chart j) ((O.chart i).symm (J2.symm (J2 (flipH2 (J2.symm p)))))))))
        rw [J2.left_inv, J2.left_inv]
      have hfd := (((hasFDerivWithinAt_flipH2 (show g (f x) ∈ range J2 from mem_range_self _)).comp (f x)
          (hasFDerivWithinAt_chartTrans (IsManifold.subset_maximalAtlas (O.mem_atlas i))
            (IsManifold.subset_maximalAtlas (O.mem_atlas j)) hfx) (fun _ _ ↦ mem_range_self _)).comp x
          (hasFDerivWithinAt_flipH2 hx.2) (fun _ _ ↦ mem_range_self _)).congr hcomp (hcomp hx.2) |>.fderivWithin
          (J2.uniqueDiffOn x hx.2)
      rw [hfd, det2_comp, det2_comp, det2_prodMapDiag]
      have h := hori_pt (f x) hfx; rw [hi, hj] at h; simp only [Units.val_neg, Int.cast_neg, Units.val_one, Int.cast_one] at h
      dsimp only [g] at h; linarith

/-- Reversing `OrientedAtlas J2 W` maps directly to `OrientedSmoothManifold2.reverse`. -/
theorem orientedAtlasToSmoothManifold2_neg {W : Type u} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H2 W] [IsManifold J2 ∞ W] [CompactSpace W] (O : OrientedAtlas J2 W) :
    orientedAtlasToSmoothManifold2 O.neg = (orientedAtlasToSmoothManifold2 O).reverse := by
  dsimp only [orientedAtlasToSmoothManifold2, OrientedSmoothManifold2.reverse]; congr 1
  ext e; constructor
  · rintro ⟨i, rfl⟩; exact ⟨signedChart2 (O.chart i) (O.sign i), ⟨i, rfl⟩, (signedChart2_neg _ _).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, signedChart2_neg _ _⟩

end SmoothManifoldBridges

/-! ### 2. Unified Non-Vacuous Sanity Checks on `S¹` and `D²` -/

section ConcreteSanityChecks

private lemma finrank_r2_fact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma smoothSphere1_emb_imm :
    ∀ z : SmoothSphere 1, Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) z) := by
  have := finrank_r2_fact; intro z; obtain ⟨i, hzi⟩ := smoothSphereOneOrientedAtlas.covers z
  have hmd_s : MDifferentiableAt (𝓡 1) (𝓡 1) (sphereCoverChart i).symm (sphereCoverChart i z) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (IsManifold.subset_maximalAtlas
      (smoothSphereOneOrientedAtlas.mem_atlas i))).contMDiffAt
      ((sphereCoverChart i).open_target.mem_nhds ((sphereCoverChart i).map_source hzi))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (sphereCoverChart i z)
    ((contMDiff_coe_sphere (m := ∞) ((sphereCoverChart i).symm (sphereCoverChart i z))).mdifferentiableAt (by simp)) hmd_s
  rw [mfderiv_eq_fderiv, (sphereCoverChart i).left_inv hzi] at hcomp
  have hpar : (Subtype.val ∘ (sphereCoverChart i).symm : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) =
      sphereParam (sphereBasePt i) := funext fun x ↦ sphereParam_eq_val (sphereBasePt i) x
  have hne : fderiv ℝ (sphereParam (sphereBasePt i)) (sphereCoverChart i z) (stdBasis 1 0) ≠ 0 := fun h0 ↦ by
    have hcr := cross2_sphereParam_deriv (sphereBasePt i) (sphereCoverChart i z)
    rw [h0, show cross2 (sphereParam (sphereBasePt i) (sphereCoverChart i z)) 0 = 0 by simp [cross2]] at hcr
    have hsq := cross2_collarOrthoVec_sq (sphereBasePt i); have hpos : 0 < 4 / ((sphereCoverChart i z 0) ^ 2 + 4) := by positivity
    rcases mul_eq_zero.mp hcr.symm with h1 | h1
    · linarith
    · rw [h1] at hsq; norm_num at hsq
  have hinj_f : Injective (fderiv ℝ (sphereParam (sphereBasePt i)) (sphereCoverChart i z)) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv1 : v = (v 0) • stdBasis 1 0 := by ext k; rw [Subsingleton.elim k 0]; simp [stdBasis]
    rw [hv1, map_smul, smul_eq_zero] at hv; rw [hv1, hv.resolve_right hne, zero_smul]
  have hmd_c : MDifferentiableAt (𝓡 1) (𝓡 1) (sphereCoverChart i) z :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (IsManifold.subset_maximalAtlas
      (smoothSphereOneOrientedAtlas.mem_atlas i))).contMDiffAt ((sphereCoverChart i).open_source.mem_nhds hzi)).mdifferentiableAt (by simp)
  have hcs_surj : Surjective (mfderiv (𝓡 1) (𝓡 1) (sphereCoverChart i).symm (sphereCoverChart i z)) := by
    have h1 := mfderiv_comp z hmd_s hmd_c
    have hev : ((sphereCoverChart i).symm ∘ sphereCoverChart i) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem ((sphereCoverChart i).open_source.mem_nhds hzi) fun y hy ↦ (sphereCoverChart i).left_inv hy
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    exact fun w ↦ ⟨mfderiv (𝓡 1) (𝓡 1) (sphereCoverChart i) z w, (DFunLike.congr_fun h1 w).symm⟩
  intro u v huv; obtain ⟨a, rfl⟩ := hcs_surj u; obtain ⟨b, rfl⟩ := hcs_surj v
  congr 1; apply hinj_f; rw [← hpar, hcomp]; exact huv

private lemma hasFDerivAt_s1StereoChart0_symm (p : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (Subtype.val ∘ s1StereoChart0.symm : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (coordZeroCLM.smulRight (WithLp.toLp 2 ![-4 * p 0 / (1 + (p 0) ^ 2) ^ 2,
        2 * (1 - (p 0) ^ 2) / (1 + (p 0) ^ 2) ^ 2])) p := by
  set t := p 0; have hd : 1 + t ^ 2 ≠ 0 := by positivity
  have h0 : HasDerivAt (fun r : ℝ ↦ (1 - r ^ 2) / (1 + r ^ 2)) (-4 * t / (1 + t ^ 2) ^ 2) t :=
    (((hasDerivAt_pow 2 t).const_sub 1).div ((hasDerivAt_pow 2 t).const_add 1) hd).congr_deriv (by norm_num; ring)
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r / (1 + r ^ 2)) (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t :=
    (((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_pow 2 t).const_add 1) hd).congr_deriv (by simp; ring)
  have hsum := ((h0.comp_hasFDerivAt p coordZeroCLM.hasFDerivAt).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((h1.comp_hasFDerivAt p coordZeroCLM.hasFDerivAt).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hfeq : (fun r : EuclideanSpace ℝ (Fin 1) ↦ ((1 - (r 0) ^ 2) / (1 + (r 0) ^ 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * r 0 / (1 + (r 0) ^ 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Subtype.val ∘ s1StereoChart0.symm := by
    funext r; ext j; fin_cases j
    · change ((1 - (r 0) ^ 2) / (1 + (r 0) ^ 2)) * 1 + (2 * r 0 / (1 + (r 0) ^ 2)) * 0 = (1 - (r 0) ^ 2) / (1 + (r 0) ^ 2); ring
    · change ((1 - (r 0) ^ 2) / (1 + (r 0) ^ 2)) * 0 + (2 * r 0 / (1 + (r 0) ^ 2)) * 1 = 2 * r 0 / (1 + (r 0) ^ 2); ring
  have hleq : ((-4 * t / (1 + t ^ 2) ^ 2) • coordZeroCLM).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ((2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) • coordZeroCLM).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      coordZeroCLM.smulRight (WithLp.toLp 2 ![-4 * t / (1 + t ^ 2) ^ 2, 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2]) := by
    ext w j; fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  rw [← hfeq, ← hleq]; exact hsum

private lemma smoothSphereOne_nso_val (z : SmoothSphere 1) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := finrank_r2_fact
    orientedGrassmannianOneHomeomorphSphere 1
      ((orientedAtlasToNormalSO (d := 1) (k := 1) (N := 2) le_rfl smoothSphereOneOrientedAtlas Subtype.val
        (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm).lift z) = -z := by
  have := finrank_r2_fact
  obtain ⟨i, hzi⟩ : ∃ i : Fin 2, z ∈ (sphereCoverChart i).source := smoothSphereOneOrientedAtlas.covers z
  have hu : Orthonormal ℝ (fun _ : Fin 1 ↦ -z.1) := by
    rw [orthonormal_iff_ite]; intro a b; rw [Subsingleton.elim a b, if_pos rfl]
    change ⟪-z.1, -z.1⟫ = 1; rw [inner_neg_neg, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
  let Fneg : Stiefel 1 2 := padNormalFrame (d := 1) (k := 1) (N := 2) le_rfl (fun _ ↦ -z.1) hu
  have hGr : stiefelToGr Fneg = normalGaussMap 1 (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2))
      smoothSphere1_emb_imm le_rfl z := by
    refine stiefelToGr_padNormalFrame le_rfl smoothSphere1_emb_imm (fun _ ↦ -z.1) hu fun _ v ⟨t, ht⟩ ↦ ?_
    subst ht
    have hpar : (Subtype.val ∘ (sphereCoverChart i).symm : _ → _) = sphereParam (sphereBasePt i) :=
      funext fun x ↦ sphereParam_eq_val (sphereBasePt i) x
    have hmd_s : MDifferentiableAt (𝓡 1) (𝓡 1) (sphereCoverChart i).symm (sphereCoverChart i z) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (IsManifold.subset_maximalAtlas
        (smoothSphereOneOrientedAtlas.mem_atlas i))).contMDiffAt
        ((sphereCoverChart i).open_target.mem_nhds ((sphereCoverChart i).map_source hzi))).mdifferentiableAt (by simp)
    have hmd_c : MDifferentiableAt (𝓡 1) (𝓡 1) (sphereCoverChart i) z :=
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (IsManifold.subset_maximalAtlas
        (smoothSphereOneOrientedAtlas.mem_atlas i))).contMDiffAt
        ((sphereCoverChart i).open_source.mem_nhds hzi)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (sphereCoverChart i z)
      ((contMDiff_coe_sphere (m := ∞) ((sphereCoverChart i).symm (sphereCoverChart i z))).mdifferentiableAt (by simp)) hmd_s
    rw [mfderiv_eq_fderiv, (sphereCoverChart i).left_inv hzi, hpar] at h1
    have h2 := mfderiv_comp z hmd_s hmd_c
    have hev : ((sphereCoverChart i).symm ∘ sphereCoverChart i) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem ((sphereCoverChart i).open_source.mem_nhds hzi) fun y hy ↦ (sphereCoverChart i).left_inv hy
    rw [hev.mfderiv_eq, mfderiv_id] at h2
    let u : EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 1) (𝓡 1) (sphereCoverChart i) z t
    let w : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) (𝓡 2) Subtype.val z t
    have htv : w = fderiv ℝ (sphereParam (sphereBasePt i)) (sphereCoverChart i z) u := by
      have ht : t = mfderiv (𝓡 1) (𝓡 1) (sphereCoverChart i).symm (sphereCoverChart i z) u := DFunLike.congr_fun h2 t
      change mfderiv (𝓡 1) (𝓡 2) Subtype.val z t = _
      conv_lhs => rw [ht]
      exact (DFunLike.congr_fun h1 u).symm
    change ⟪w, -z.1⟫ = 0
    rw [htv, (hasFDerivAt_sphereParam (sphereBasePt i) (sphereCoverChart i z)).fderiv]
    have hz_eq : z.1 = sphereParam (sphereBasePt i) (sphereCoverChart i z) := by
      rw [← sphereParam_eq_val]; exact congrArg Subtype.val ((sphereCoverChart i).left_inv hzi).symm
    rw [hz_eq, inner_neg_right, neg_eq_zero]
    have hbb : ⟪(sphereBasePt i).1, (sphereBasePt i).1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    have hcc : ⟪collarOrthoVec (sphereBasePt i), collarOrthoVec (sphereBasePt i)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_collarOrthoVec, one_pow]
    have hbc : ⟪(sphereBasePt i).1, collarOrthoVec (sphereBasePt i)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1 (ne_zero_of_mem_unit_sphere (sphereBasePt i))) 0).2
    have hcb : ⟪collarOrthoVec (sphereBasePt i), (sphereBasePt i).1⟫ = 0 := by rw [real_inner_comm, hbc]
    simp only [sphereParam, ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, conj_trivial, hbb, hcc, hbc, hcb]; ring
  have hpos : 0 < ((smoothSphereOneOrientedAtlas.sign i : ℤ) : ℝ) *
      (frameMatrix (chartTangentFrame Subtype.val (smoothSphereOneOrientedAtlas.chart i) z) (fun a ↦ projVec le_rfl (stiefelCol Fneg a))).det := by
    have hpar : (Subtype.val ∘ (sphereCoverChart i).symm : _ → _) = sphereParam (sphereBasePt i) := funext fun x ↦ sphereParam_eq_val (sphereBasePt i) x
    have hz_eq : z.1 = sphereParam (sphereBasePt i) (sphereCoverChart i z) := by
      rw [← sphereParam_eq_val]; exact congrArg Subtype.val ((sphereCoverChart i).left_inv hzi).symm
    have hcol : projVec (le_rfl : 1 + 1 ≤ 2) (stiefelCol Fneg 0) = -z.1 := by
      ext r; change padVec (le_rfl : 1 + 1 ≤ 2) (-z.1) ⟨r.1, r.2⟩ = -z.1 r; rw [padVec_apply_lt le_rfl _ r.2]; rfl
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl; have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
    change 0 < ((collarSign (sphereBasePt i) : ℤ) : ℝ) *
      (frameMatrix (chartTangentFrame Subtype.val (sphereCoverChart i) z) (fun a ↦ projVec le_rfl (stiefelCol Fneg a))).det
    rw [Matrix.det_fin_two]
    have hdet_eq : frameMatrix (chartTangentFrame Subtype.val (sphereCoverChart i) z) (fun a ↦ projVec le_rfl (stiefelCol Fneg a)) 0 0 *
        frameMatrix (chartTangentFrame Subtype.val (sphereCoverChart i) z) (fun a ↦ projVec le_rfl (stiefelCol Fneg a)) 1 1 -
        frameMatrix (chartTangentFrame Subtype.val (sphereCoverChart i) z) (fun a ↦ projVec le_rfl (stiefelCol Fneg a)) 0 1 *
        frameMatrix (chartTangentFrame Subtype.val (sphereCoverChart i) z) (fun a ↦ projVec le_rfl (stiefelCol Fneg a)) 1 0 =
        cross2 (sphereParam (sphereBasePt i) (sphereCoverChart i z))
          (fderiv ℝ (sphereParam (sphereBasePt i)) (sphereCoverChart i z) (stdBasis 1 0)) := by
      have hstd : stdBasis 1 0 = EuclideanSpace.single 0 1 := by ext j; rw [Subsingleton.elim j 0]; simp [stdBasis]
      simp only [frameMatrix, h0, h1, Fin.addCases_left, Fin.addCases_right, chartTangentFrame, hstd, hpar, hcol, cross2, hz_eq, PiLp.neg_apply]; ring
    rw [hdet_eq, cross2_sphereParam_deriv]
    have hcs := collarSign_mul_cross2 (sphereBasePt i); have hd : 0 < 4 / ((sphereCoverChart i z 0) ^ 2 + 4) := by positivity
    have hmul : ((collarSign (sphereBasePt i) : ℤ) : ℝ) *
        (-(4 / ((sphereCoverChart i z 0) ^ 2 + 4)) * cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))) =
        4 / ((sphereCoverChart i z 0) ^ 2 + 4) := by
      calc _ = -(4 / ((sphereCoverChart i z 0) ^ 2 + 4)) * (((collarSign (sphereBasePt i) : ℤ) : ℝ) *
              cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))) := by ring
        _ = 4 / ((sphereCoverChart i z 0) ^ 2 + 4) := by rw [hcs]; ring
    linarith
  rw [orientedAtlasToNormalSO_lift_eq le_rfl zero_lt_one smoothSphereOneOrientedAtlas Subtype.val
    (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm (isPosNormalFrame_of_one_chart le_rfl
      smoothSphereOneOrientedAtlas (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm hGr hzi hpos)]
  apply Subtype.ext; ext r; change padVec (le_rfl : 1 + 1 ≤ 2) (-z.1) r = -z.1 r; rw [padVec_apply_lt le_rfl _ r.2]; rfl

private lemma smoothSphereOne_isOrientPreserving :
    OrientedSmoothManifold1.IsOrientPreserving
      (X := orientedAtlasToSmoothManifold1 smoothSphereOneOrientedAtlas) (Y := orientedSmoothSphere1)
      (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) := by
  have := finrank_r2_fact
  rintro _ ⟨i, rfl⟩ e₂ he₂ y hy1 hy2
  let O := smoothSphereOneOrientedAtlas; let M1 := orientedAtlasToSmoothManifold1 O
  let s : ℝ := ((O.sign i : ℤ) : ℝ)
  let x : SmoothSphere 1 := (signedChart1 (O.chart i) (O.sign i)).symm y
  have hxi : x ∈ (O.chart i).source := by
    rcases Int.units_eq_one_or (O.sign i) with hi | hi <;>
      simpa [x, signedChart1, hi, OrientedSmoothManifold1.negChart] using (signedChart1 (O.chart i) (O.sign i)).map_target hy1
  have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
  change y ∈ (signedChart1 (O.chart i) (O.sign i)).target at hy1
  have hsy : O.chart i x = s • y := by
    rcases Int.units_eq_one_or (O.sign i) with hi | hi
    · simp only [signedChart1, hi, ↓reduceIte] at hy1; simp [x, s, hi, signedChart1, (O.chart i).right_inv hy1]
    · simp only [signedChart1, hi, hne1, ↓reduceIte, OrientedSmoothManifold1.negChart] at hy1
      have hy1' : -y ∈ (O.chart i).target := hy1
      simp [x, s, hi, signedChart1, OrientedSmoothManifold1.negChart, (O.chart i).right_inv hy1']
  have hpos_det : ∀ (e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
      e = s1StereoChart0 ∨ e = s1StereoChart1 → x ∈ e.source →
      0 < cross2 x.1 (fderiv ℝ (Subtype.val ∘ e.symm) (e x) (stdBasis 1 0)) := by
    have h0_pos : ∀ p : EuclideanSpace ℝ (Fin 1),
        0 < cross2 (s1StereoChart0.symm p).1 (fderiv ℝ (Subtype.val ∘ s1StereoChart0.symm) p (stdBasis 1 0)) := fun p ↦ by
      rw [(hasFDerivAt_s1StereoChart0_symm p).fderiv]; set t := p 0; have hd : 1 + t ^ 2 ≠ 0 := by positivity
      unfold cross2
      have hval : (s1StereoChart0.symm p).1 0 * (coordZeroCLM.smulRight (WithLp.toLp 2
            ![-4 * t / (1 + t ^ 2) ^ 2, 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2] : EuclideanSpace ℝ (Fin 2)) (stdBasis 1 0)) 1 -
          (s1StereoChart0.symm p).1 1 * (coordZeroCLM.smulRight (WithLp.toLp 2
            ![-4 * t / (1 + t ^ 2) ^ 2, 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2] : EuclideanSpace ℝ (Fin 2)) (stdBasis 1 0)) 0 =
          2 / (1 + t ^ 2) := by
        have hc : coordZeroCLM (stdBasis 1 0) = 1 := by simp [coordZeroCLM, stdBasis]
        simp only [ContinuousLinearMap.smulRight_apply, hc, one_smul]
        change (1 - t ^ 2) / (1 + t ^ 2) * (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) -
          (2 * t / (1 + t ^ 2)) * (-4 * t / (1 + t ^ 2) ^ 2) = 2 / (1 + t ^ 2)
        field_simp [hd]; ring
      have h2 : 0 < 2 / (1 + t ^ 2) := by positivity
      linarith
    rintro e (rfl | rfl) hxe
    · simpa [s1StereoChart0.left_inv hxe] using h0_pos (s1StereoChart0 x)
    · have hneg : (Subtype.val ∘ s1StereoChart1.symm : _ → _) = fun r ↦ -(Subtype.val (s1StereoChart0.symm r)) := rfl
      have hf1 : HasFDerivAt (Subtype.val ∘ s1StereoChart1.symm)
          (-(fderiv ℝ (Subtype.val ∘ s1StereoChart0.symm) (s1StereoChart1 x))) (s1StereoChart1 x) := by
        rw [hneg, (hasFDerivAt_s1StereoChart0_symm (s1StereoChart1 x)).fderiv]
        exact (hasFDerivAt_s1StereoChart0_symm (s1StereoChart1 x)).neg
      have hx1 : x.1 = -(s1StereoChart0.symm (s1StereoChart1 x)).1 := congrArg Subtype.val (s1StereoChart1.left_inv hxe).symm
      rw [hf1.fderiv, hx1, _root_.neg_apply]
      have hcr_neg : ∀ u v : EuclideanSpace ℝ (Fin 2), cross2 (-u) (-v) = cross2 u v := fun u v ↦ by simp only [cross2, PiLp.neg_apply]; ring
      rw [hcr_neg]; exact h0_pos (s1StereoChart1 x)
  have hce_pos := hpos_det e₂ he₂ hy2
  let φ := e₂ ∘ (signedChart1 (O.chart i) (O.sign i)).symm
  have hφ_diff : DifferentiableAt ℝ φ y := by
    have hmd : ContMDiffOn (𝓡 1) (𝓡 1) ∞ φ ((signedChart1 (O.chart i) (O.sign i)).symm.trans e₂).source :=
      (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (orientedSmoothSphere1.orientAtlas_subset he₂)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (M1.orientAtlas_subset ⟨i, rfl⟩)).mono inter_subset_left) fun _ h ↦ h.2
    exact ((contMDiffOn_iff_contDiffOn.mp hmd).contDiffAt
      (((signedChart1 (O.chart i) (O.sign i)).symm.trans e₂).open_source.mem_nhds ⟨hy1, hy2⟩)).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ (Subtype.val ∘ e₂.symm) (e₂ x) :=
    ((contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (orientedSmoothSphere1.orientAtlas_subset he₂)))).contDiffAt
      (e₂.open_target.mem_nhds (e₂.map_source hy2))).differentiableAt (by simp)
  have hcomp_ev : ((Subtype.val ∘ e₂.symm) ∘ φ) =ᶠ[𝓝 y] (fun z ↦ sphereParam (sphereBasePt i) (s • z)) := by
    filter_upwards [((signedChart1 (O.chart i) (O.sign i)).symm.trans e₂).open_source.mem_nhds ⟨hy1, hy2⟩] with z hz
    have hz2 : (signedChart1 (O.chart i) (O.sign i)).symm z ∈ e₂.source := hz.2
    change (e₂.symm (e₂ ((signedChart1 (O.chart i) (O.sign i)).symm z)) : EuclideanSpace ℝ (Fin 2)) = _
    rw [e₂.left_inv hz2, ← sphereParam_eq_val]
    rcases Int.units_eq_one_or (O.sign i) with hi | hi
    · have hs1 : s • z = z := by simp [s, hi]
      rw [signedChart1, if_pos hi, hs1]; rfl
    · have hs1 : s • z = -z := by simp [s, hi]
      rw [signedChart1, if_neg (hi ▸ hne1), hs1]; rfl
  have hsp : HasFDerivAt (sphereParam (sphereBasePt i)) (fderiv ℝ (sphereParam (sphereBasePt i)) (s • y)) (s • y) :=
    (hasFDerivAt_sphereParam (sphereBasePt i) (s • y)).differentiableAt.hasFDerivAt
  have hchain := (hψ_diff.hasFDerivAt.comp y hφ_diff.hasFDerivAt).unique
    ((hsp.comp y ((hasFDerivAt_id y).const_smul s)).congr_of_eventuallyEq hcomp_ev)
  have hL1 : fderiv ℝ φ y (stdBasis 1 0) = deriv1 φ y • stdBasis 1 0 := by ext k; rw [Subsingleton.elim k 0]; simp [deriv1, stdBasis]
  have hx_par : x.1 = sphereParam (sphereBasePt i) (s • y) := by
    rw [← hsy, ← sphereParam_eq_val]
    have hli : (sphereCoverChart i).symm (sphereCoverChart i x) = x := (sphereCoverChart i).left_inv hxi
    exact (congrArg Subtype.val hli).symm
  have hcr_eq : deriv1 φ y * cross2 x.1 (fderiv ℝ (Subtype.val ∘ e₂.symm) (e₂ x) (stdBasis 1 0)) =
      s * cross2 (sphereParam (sphereBasePt i) (s • y)) (fderiv ℝ (sphereParam (sphereBasePt i)) (s • y) (stdBasis 1 0)) := by
    have happ := DFunLike.congr_fun hchain (stdBasis 1 0)
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, hL1, map_smul] at happ
    have hcr := congrArg (cross2 x.1) happ
    simp only [cross2, PiLp.smul_apply, smul_eq_mul] at hcr
    rw [← hx_par]; unfold cross2; linarith
  rw [cross2_sphereParam_deriv] at hcr_eq
  have hcs : s * cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i)) = -1 := collarSign_mul_cross2 (sphereBasePt i)
  have hrhs : s * (-(4 / ((s • y) 0 ^ 2 + 4)) * cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))) =
      4 / ((s • y) 0 ^ 2 + 4) := by
    calc _ = -(4 / ((s • y) 0 ^ 2 + 4)) * (s * cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))) := by ring
      _ = 4 / ((s • y) 0 ^ 2 + 4) := by rw [hcs]; ring
  rw [hrhs] at hcr_eq
  exact pos_of_mul_pos_left (hcr_eq.symm ▸ by positivity : 0 < deriv1 φ y * _) hce_pos.le

/-- Unified sanity check on `S¹`: all four orientation bridges apply to `smoothSphereOneOrientedAtlas`,
match the canonical signs (`orientedSmoothSphere1`, inward normal `-z` in `Gr̃_1(ℝ²) ≃ₜ S¹`), and
are strictly flipped at every point under `smoothSphereOneOrientedAtlas.neg`. -/
theorem smoothSphereOne_all_bridges_sanity :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := finrank_r2_fact
    let O := smoothSphereOneOrientedAtlas
    let B := orientedAtlasToBundleOrientation O
    let H := orientedAtlasToIntManifoldOrientation O
    let M1 := orientedAtlasToSmoothManifold1 O
    let NSO := orientedAtlasToNormalSO (d := 1) (k := 1) (N := 2) le_rfl O Subtype.val
      (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm
    (orientedAtlasToBundleOrientation O.neg = B.neg ∧
      ∀ z : SmoothSphere 1, (orientedAtlasToBundleOrientation O.neg).ori z ≠ B.ori z) ∧
    (orientedAtlasToIntManifoldOrientation O.neg = H.reverse ∧
      ∀ z : SmoothSphere 1, (orientedAtlasToIntManifoldOrientation O.neg).localGen z ≠ H.localGen z) ∧
    (orientedAtlasToSmoothManifold1 O.neg = M1.reverse ∧
      OrientedSmoothManifold1.IsOrientPreserving (X := M1) (Y := orientedSmoothSphere1) (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) ∧
      OrientedSmoothManifold1.IsOrientReversing (X := orientedAtlasToSmoothManifold1 O.neg) (Y := orientedSmoothSphere1)
        (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞)) ∧
    ((∀ z : SmoothSphere 1, orientedGrassmannianOneHomeomorphSphere 1 (NSO.lift z) = -z) ∧
      (∀ z : SmoothSphere 1, orientedGrassmannianOneHomeomorphSphere 1
        ((orientedAtlasToNormalSO le_rfl O.neg Subtype.val (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm).lift z) = z) ∧
      (∀ z : SmoothSphere 1,
        (orientedAtlasToNormalSO le_rfl O.neg Subtype.val (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm).lift z ≠
          NSO.lift z)) := by
  have := finrank_r2_fact
  intro O B H M1 NSO
  have hNSO_val := smoothSphereOne_nso_val
  have hM1_pres := smoothSphereOne_isOrientPreserving
  refine ⟨⟨orientedAtlasToBundleOrientation_neg O, fun z hEq ↦ ?_⟩,
    ⟨orientedAtlasToIntManifoldOrientation_neg O, fun z hEq ↦ ?_⟩,
    ⟨orientedAtlasToSmoothManifold1_neg O, hM1_pres, ?_⟩,
    ⟨hNSO_val, fun z ↦ ?_, fun z hEq ↦ ?_⟩⟩
  · rw [orientedAtlasToBundleOrientation_neg] at hEq
    change -B.ori z = B.ori z at hEq
    have h1 := bundleOrientation_smul_eq_self B z (c := -1) (by rw [neg_one_zsmul]; exact hEq); omega
  · rw [orientedAtlasToIntManifoldOrientation_neg] at hEq
    change -H.localGen z = H.localGen z at hEq
    have h1 : LinearMap.toSpanSingleton ℤ _ (H.localGen z) (-1) = LinearMap.toSpanSingleton ℤ _ (H.localGen z) 1 := by
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, neg_one_smul]
      exact hEq.trans (one_smul ℤ (H.localGen z)).symm
    have := (H.generates z).1 h1; omega
  · rintro _ ⟨i, rfl⟩ e₂ he₂ y hy1 hy2
    let e₁ := signedChart1 (O.chart i) (O.sign i)
    have he₁ : e₁ ∈ M1.orientAtlas := ⟨i, rfl⟩
    have hneg_eq : signedChart1 (O.neg.chart i) (O.neg.sign i) = OrientedSmoothManifold1.negChart e₁ := signedChart1_neg _ _
    have hy1' : -y ∈ e₁.target := by
      have : y ∈ (signedChart1 (O.neg.chart i) (O.neg.sign i)).target := hy1; rwa [hneg_eq] at this
    have hy2' : e₁.symm (-y) ∈ e₂.source := by
      have : (signedChart1 (O.neg.chart i) (O.neg.sign i)).symm y ∈ e₂.source := hy2; rwa [hneg_eq] at this
    have hpos : 0 < deriv1 (e₂ ∘ e₁.symm) (-y) := hM1_pres e₁ he₁ e₂ he₂ (-y) hy1' hy2'
    have hmd : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source :=
      (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (orientedSmoothSphere1.orientAtlas_subset he₂)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) (M1.orientAtlas_subset he₁)).mono inter_subset_left) fun _ h ↦ h.2
    have hdiff := ((contMDiffOn_iff_contDiffOn.mp hmd).contDiffAt
      ((e₁.symm.trans e₂).open_source.mem_nhds ⟨hy1', hy2'⟩)).differentiableAt (by simp)
    have hcomp := hdiff.hasFDerivAt.comp y (hasFDerivAt_id y).neg
    have hfun : (e₂ ∘ ⇑(Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) ∘ (signedChart1 (O.neg.chart i) (O.neg.sign i)).symm) =
        (e₂ ∘ e₁.symm) ∘ Neg.neg := by rw [hneg_eq]; rfl
    change deriv1 (e₂ ∘ ⇑(Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) ∘ (signedChart1 (O.neg.chart i) (O.neg.sign i)).symm) y < 0
    rw [hfun]; unfold deriv1; rw [hcomp.fderiv]; simpa [deriv1] using hpos
  · rw [orientedAtlasToNormalSO_neg (d := 1) (k := 1) (N := 2) le_rfl zero_lt_one O Subtype.val
      (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm z]
    have hrev : ∀ q : OrientedGrassmannian 1 2, orientedGrassmannianOneHomeomorphSphere 1 (orientedGrReverse 1 2 zero_lt_one q) =
        -(orientedGrassmannianOneHomeomorphSphere 1 q) := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h F => apply Subtype.ext; ext r; change (∑ m : Fin 1, F.1 r m * (flipOrthoMat 1 zero_lt_one).1 0 m) = -(F.1 r 0); simp [flipOrthoMat]
    let q : OrientedGrassmannian 1 2 := NSO.lift z
    exact (hrev q).trans (by rw [hNSO_val z, neg_neg])
  · rw [orientedAtlasToNormalSO_neg (d := 1) (k := 1) (N := 2) le_rfl zero_lt_one O Subtype.val
      (contMDiff_coe_sphere (m := ∞)) smoothSphere1_emb_imm z] at hEq
    exact orientedGrReverse_ne_self zero_lt_one (NSO.lift z) hEq

/-- Non-vacuous 2D sanity check: `orientedAtlasToSmoothManifold2 closedDiskTwoOrientedAtlas` shares
`diskIntChart` with `orientedClosedDiskTwo` and matches `orientedAtlasToSmoothManifold2_neg`. -/
theorem closedDiskTwo_bridge_sanity :
    let D2 := orientedAtlasToSmoothManifold2 closedDiskTwoOrientedAtlas
    diskIntChart ∈ D2.orientAtlas ∧ diskIntChart ∈ orientedClosedDiskTwo.orientAtlas ∧
    orientedAtlasToSmoothManifold2 closedDiskTwoOrientedAtlas.neg = D2.reverse :=
  ⟨⟨(0 : Fin 3), by change signedChart2 diskIntChart 1 = diskIntChart; simp [signedChart2]⟩, Or.inl rfl,
    orientedAtlasToSmoothManifold2_neg closedDiskTwoOrientedAtlas⟩

end ConcreteSanityChecks

end SymmetryPhysics.Topology.GeometricBordism
