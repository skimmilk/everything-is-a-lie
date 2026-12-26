/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryManifold
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ClosedManifoldPoincareDuality
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LefschetzDualityCap

/-!
# Interior Manifold Charts, Collar Bridges, and Homology Finiteness

For a smooth `(d + 1)`-manifold with boundary `W` modelled on `(𝓡 d).prod (𝓡∂ 1)`, this module:

1. Constructs the canonical `ChartedSpace (EuclideanSpace ℝ (Fin (d + 1)))` instance on the open
   interior `bdyᶜ` (`instChartedSpaceInterior`) and deduces open-manifold mod-2 Poincaré duality
   `interior_dualityMap_bijective` from `ClosedManifoldPoincareDuality`.
2. Converts any full-boundary smooth `BoundaryCollar (𝓡 d) ∞ M W` (with compact `M`) into a
   `TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)` (`topologicalBoundaryCollarOfCollar`).
3. Proves unconditional finite-dimensionality `collaredManifold_homology_finite` of
   `Mod2Homology W k` for every compact Hausdorff collared smooth `(d + 1)`-manifold with boundary.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Euclidean Snoc/Init Helpers and Interior `ChartedSpace` Instance -/

section InteriorChart

/-- Append a real coordinate to `EuclideanSpace ℝ (Fin d)` to obtain `EuclideanSpace ℝ (Fin (d + 1))`. -/
def euclidSnoc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp x) t)

/-- Drop the last coordinate of `EuclideanSpace ℝ (Fin (d + 1))` to obtain `EuclideanSpace ℝ (Fin d)`. -/
def euclidInit {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init (α := fun _ ↦ ℝ) (WithLp.ofLp v))

@[simp] lemma euclidSnoc_last {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    euclidSnoc x t (Fin.last d) = t := by
  simp [euclidSnoc]

@[simp] lemma euclidInit_euclidSnoc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    euclidInit (euclidSnoc x t) = x := by
  ext i
  simp [euclidInit, euclidSnoc]

@[simp] lemma euclidSnoc_euclidInit_last {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    euclidSnoc (euclidInit v) (v (Fin.last d)) = v := by
  ext i
  change Fin.snoc (α := fun _ ↦ ℝ) (Fin.init (α := fun _ ↦ ℝ) (WithLp.ofLp v))
    (WithLp.ofLp v (Fin.last d)) i = WithLp.ofLp v i
  rw [Fin.snoc_init_self]

lemma continuous_euclidSnoc {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ euclidSnoc p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using continuous_snd
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst).congr fun p ↦ by
      simp [Fin.snoc_castSucc]

lemma continuous_euclidInit {d : ℕ} :
    Continuous (euclidInit (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i.castSucc)

lemma continuous_euclidLast {d : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) :=
  PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)

variable {d : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

lemma mem_boundaryCompl_iff_chart_snd_pos
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) {w : W} (hw : w ∈ e.source) :
    w ∈ (((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ ↔ 0 < (e w).2.1 0 := by
  change ¬ ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w ↔ 0 < (e w).2.1 0
  rw [isBoundaryPoint_iff_chart_snd_eq_zero he hw]
  constructor
  · intro hne
    exact lt_of_le_of_ne (e w).2.2 fun h0 ↦ hne (by ext i; rw [Subsingleton.elim i 0]; exact h0.symm)
  · intro hpos h0; rw [h0] at hpos; exact lt_irrefl 0 hpos

private lemma mem_boundaryCompl_of_chart_pos
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) {v : EuclideanSpace ℝ (Fin (d + 1))}
    (hpos : 0 < v (Fin.last d))
    (hv : ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target) :
    e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))) ∈
      (((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ := by
  rw [mem_boundaryCompl_iff_chart_snd_pos he (e.map_target hv), e.right_inv hv]
  change 0 < max (v (Fin.last d)) 0
  exact lt_of_lt_of_le hpos (le_max_left _ _)

/-- Restrict a chart `e` of `W` to an interior chart `bdyᶜ ⇀ ℝ^{d+1}` using a fallback interior point. -/
def interiorChartOf (p₀ : ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    (e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)))
    (he : e ∈ atlas _ W) :
    OpenPartialHomeomorph ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)
      (EuclideanSpace ℝ (Fin (d + 1))) where
  toFun q := euclidSnoc (e q.1).1 ((e q.1).2.1 0)
  invFun v :=
    if h : 0 < v (Fin.last d) ∧
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target then
      ⟨e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))),
        mem_boundaryCompl_of_chart_pos he h.1 h.2⟩
    else p₀
  source := Subtype.val ⁻¹' e.source
  target := {v : EuclideanSpace ℝ (Fin (d + 1)) | 0 < v (Fin.last d) ∧
    ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target}
  map_source' q hq := by
    refine ⟨?_, ?_⟩
    · rw [euclidSnoc_last]; exact (mem_boundaryCompl_iff_chart_snd_pos he hq).mp q.2
    · rw [euclidInit_euclidSnoc, euclidSnoc_last, mkHalfClamped_of_nonneg]
      exact e.map_source hq
  map_target' v hv := by
    have hv' : 0 < v (Fin.last d) ∧
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target := hv
    change (if h : 0 < v (Fin.last d) ∧
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target then
      (⟨e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))),
        mem_boundaryCompl_of_chart_pos he h.1 h.2⟩ : ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
      else p₀).1 ∈ e.source
    rw [dif_pos hv']; exact e.map_target hv'.2
  left_inv' q hq := by
    have hpos : 0 < (e q.1).2.1 0 := (mem_boundaryCompl_iff_chart_snd_pos he hq).mp q.2
    have hm : 0 < euclidSnoc (e q.1).1 ((e q.1).2.1 0) (Fin.last d) ∧
        ((euclidInit (euclidSnoc (e q.1).1 ((e q.1).2.1 0)),
          mkHalfClamped (euclidSnoc (e q.1).1 ((e q.1).2.1 0) (Fin.last d))) : ModelProd _ _) ∈ e.target := by
      rw [euclidSnoc_last, euclidInit_euclidSnoc, mkHalfClamped_of_nonneg]
      exact ⟨hpos, e.map_source hq⟩
    ext1
    change (if h : 0 < euclidSnoc (e q.1).1 ((e q.1).2.1 0) (Fin.last d) ∧
        ((euclidInit (euclidSnoc (e q.1).1 ((e q.1).2.1 0)),
          mkHalfClamped (euclidSnoc (e q.1).1 ((e q.1).2.1 0) (Fin.last d))) : ModelProd _ _) ∈ e.target then
      (⟨e.symm _, mem_boundaryCompl_of_chart_pos he h.1 h.2⟩ :
        ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
      else p₀).1 = q.1
    rw [dif_pos hm]
    change e.symm (euclidInit (euclidSnoc (e q.1).1 ((e q.1).2.1 0)),
      mkHalfClamped (euclidSnoc (e q.1).1 ((e q.1).2.1 0) (Fin.last d))) = q.1
    rw [euclidInit_euclidSnoc, euclidSnoc_last, mkHalfClamped_of_nonneg]
    exact e.left_inv hq
  right_inv' v hv := by
    have hv' : 0 < v (Fin.last d) ∧
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target := hv
    have h1 : (if h : 0 < v (Fin.last d) ∧
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target then
      (⟨e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))),
        mem_boundaryCompl_of_chart_pos he h.1 h.2⟩ : ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
      else p₀).1 = e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))) := by rw [dif_pos hv']
    change euclidSnoc (e _).1 ((e _).2.1 0) = v
    rw [h1, e.right_inv hv'.2]
    change euclidSnoc (euclidInit v) (max (v (Fin.last d)) 0) = v
    rw [max_eq_left hv'.1.le, euclidSnoc_euclidInit_last]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := (isOpen_lt continuous_const continuous_euclidLast).inter
    (e.open_target.preimage (continuous_euclidInit.prodMk
      (continuous_mkHalfClamped.comp continuous_euclidLast)))
  continuousOn_toFun := by
    have hcomp : ContinuousOn (fun w : W ↦ ((e w).1, (e w).2.1 0)) e.source :=
      (continuous_fst.comp_continuousOn e.continuousOn).prodMk
        (continuous_halfCoord.comp_continuousOn (continuous_snd.comp_continuousOn e.continuousOn))
    exact (continuous_euclidSnoc.comp_continuousOn hcomp).comp
      continuous_subtype_val.continuousOn (fun _ hq ↦ hq)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hmap : Continuous (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) :
          ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))) :=
      continuous_euclidInit.prodMk (continuous_mkHalfClamped.comp continuous_euclidLast)
    have hbase : ContinuousOn
        (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))))
        {v | 0 < v (Fin.last d) ∧
          ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target} :=
      e.continuousOn_invFun.comp hmap.continuousOn (fun _ hv ↦ hv.2)
    refine (continuousOn_iff_continuous_domRestrict.mp hbase).congr fun ⟨v, hv⟩ ↦ ?_
    have hv' : 0 < v (Fin.last d) ∧
        ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target := hv
    change e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))) =
      (if h : 0 < v (Fin.last d) ∧
          ((euclidInit v, mkHalfClamped (v (Fin.last d))) : ModelProd _ _) ∈ e.target then
        (⟨e.symm (euclidInit v, mkHalfClamped (v (Fin.last d))),
          mem_boundaryCompl_of_chart_pos he h.1 h.2⟩ : ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
      else p₀).1
    rw [dif_pos hv']

/-- Canonical `ChartedSpace (EuclideanSpace ℝ (Fin (d + 1)))` instance on the interior `bdyᶜ`. -/
instance instChartedSpaceInterior :
    ChartedSpace (EuclideanSpace ℝ (Fin (d + 1)))
      ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W) where
  atlas := {c | ∃ (p₀ : ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    (e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)))
    (he : e ∈ atlas _ W), c = interiorChartOf p₀ e he}
  chartAt p := interiorChartOf p (chartAt _ p.1) (chart_mem_atlas _ p.1)
  mem_chart_source p := mem_chart_source _ p.1
  chart_mem_atlas p := ⟨p, chartAt _ p.1, chart_mem_atlas _ p.1, rfl⟩

/-- Canonical mod-2 orientation system on the open interior `bdyᶜ` of a Hausdorff smooth
`(d + 1)`-manifold with boundary. -/
def interiorOrientationSystem (d : ℕ) (W : Type) [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] :
    Mod2OrientationSystem ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W) (d + 1) :=
  manifoldOrientationSystem (d + 1) ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)

/-- Unconditional mod-2 open-manifold Poincaré duality on the interior `bdyᶜ` of any Hausdorff
smooth `(d + 1)`-manifold with boundary `W`. -/
theorem interior_dualityMap_bijective (d : ℕ) (W : Type) [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] (k : ℕ) :
    Function.Bijective
      (dualityMap (interiorOrientationSystem d W) Set.univ isOpen_univ k) :=
  manifold_dualityMap_bijective ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W) isOpen_univ k

end InteriorChart

/-! ### 2. Converting a Smooth `BoundaryCollar` into a `TopologicalBoundaryCollar` -/

section CollarBridge

/-- Convert a full-boundary smooth `BoundaryCollar (𝓡 d) ∞ M W` (with compact `M`) into a
`TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)`. -/
def topologicalBoundaryCollarOfCollar {d : ℕ} {M W : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    (c : BoundaryCollar (𝓡 d) ∞ M W)
    (hbdy : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary W) :
    TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W) :=
  let hDom : (M × Set.Ico (0 : ℝ) 1) ≃ₜ collarOpen M :=
    { toFun := fun p ↦ ⟨(p.1, mkHalf p.2.1 p.2.2.1), p.2.2.2⟩
      invFun := fun q ↦ (q.1.1, ⟨q.1.2.1 0, q.1.2.2, q.2⟩)
      left_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨x, t⟩, ht⟩ ↦ by
        ext1; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
        exact (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd)).congr
          fun p ↦ mkHalfClamped_eq_mkHalf p.2.2.1
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  { B := M
    collarSet := c.target
    isOpen_collarSet := c.isOpen_target
    bdy_subset_collar := fun w hw ↦ by
      rw [← hbdy] at hw; rcases hw with ⟨x, rfl⟩; exact c.bdy_mem_target x
    collarHomeo := hDom.trans c.toDiffeomorph.toHomeomorph
    mem_bdy_iff := fun ⟨x, ⟨r, hr0, hr1⟩⟩ ↦ by
      have hk : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
      have hmem : (c.toDiffeomorph (hDom (x, ⟨r, hr0, hr1⟩)) : W) ∈ c.target :=
        (c.toDiffeomorph (hDom (x, ⟨r, hr0, hr1⟩))).2
      constructor
      · intro hbw
        have hrange : (c.toDiffeomorph (hDom (x, ⟨r, hr0, hr1⟩)) : W) ∈ Set.range c.bdy := by
          rw [← c.target_inter_boundary hk]; exact ⟨hmem, hbw⟩
        rcases hrange with ⟨y, hy⟩
        have hEq : c.toDiffeomorph (hDom (x, ⟨r, hr0, hr1⟩)) =
            c.toDiffeomorph ⟨(y, 0), mem_collarDomain_zero y⟩ := Subtype.ext hy.symm
        have hdom := congrArg (fun q : collarOpen M ↦ q.1.2.1 0) (c.toDiffeomorph.injective hEq)
        simpa [hDom] using hdom
      · intro hr
        have hEq : hDom (x, ⟨r, hr0, hr1⟩) = ⟨(x, 0), mem_collarDomain_zero x⟩ := by
          ext1; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
          change r = 0; exact hr
        change (c.toDiffeomorph (hDom (x, ⟨r, hr0, hr1⟩)) : W) ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary W
        rw [hEq]; exact c.bdy_mem_boundary hk x }

end CollarBridge

/-! ### 3. Unconditional Finite-Dimensionality of `Mod2Homology W k` for Collared Manifolds -/

section CollaredFiniteness

/-- Homeomorphism identifying the collar base `C.B` with the boundary `↥bdy`. -/
def collarBaseHomeo {W : Type} [TopologicalSpace W] {bdy : Set W}
    (C : TopologicalBoundaryCollar W bdy) : C.B ≃ₜ ↥bdy where
  toFun b := ⟨(C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩) : W), (C.mem_bdy_iff _).mpr rfl⟩
  invFun x := (C.collarHomeo.symm ⟨x.1, C.bdy_subset_collar x.2⟩).1
  left_inv b := by
    change (C.collarHomeo.symm (C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩))).1 = b
    rw [C.collarHomeo.symm_apply_apply]
  right_inv x := by
    ext1
    let q := C.collarHomeo.symm ⟨x.1, C.bdy_subset_collar x.2⟩
    have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by
      rw [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)]; exact x.2)
    have hqEq : q = (q.1, ⟨0, le_rfl, zero_lt_one⟩) := Prod.ext rfl (Subtype.ext hq0)
    change (C.collarHomeo (q.1, ⟨0, le_rfl, zero_lt_one⟩) : W) = x.1
    rw [← hqEq]; exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)
  continuous_toFun :=
    (continuous_subtype_val.comp (C.collarHomeo.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    continuous_fst.comp (C.collarHomeo.symm.continuous.comp (continuous_subtype_val.subtype_mk _))

private def collarStrip {W : Type} [TopologicalSpace W] {bdy : Set W}
    (C : TopologicalBoundaryCollar W bdy) (J : Set (Set.Ico (0 : ℝ) 1)) : Set W :=
  (fun p : C.B × Set.Ico (0 : ℝ) 1 ↦ (C.collarHomeo p : W)) '' (Set.univ ×ˢ J)

private lemma isOpen_collarStrip {W : Type} [TopologicalSpace W] {bdy : Set W}
    (C : TopologicalBoundaryCollar W bdy) {J : Set (Set.Ico (0 : ℝ) 1)} (hJ : IsOpen J) :
    IsOpen (collarStrip C J) := by
  have hEq : collarStrip C J = Subtype.val '' (C.collarHomeo '' (Set.univ ×ˢ J)) :=
    Set.image_comp Subtype.val C.collarHomeo (Set.univ ×ˢ J)
  rw [hEq]
  exact C.isOpen_collarSet.isOpenMap_subtype_val _
    (C.collarHomeo.isOpenMap _ (isOpen_univ.prod hJ))

private lemma finite_homology_collarStrip {W : Type} [TopologicalSpace W] {bdy : Set W}
    (C : TopologicalBoundaryCollar W bdy) {J : Set (Set.Ico (0 : ℝ) 1)}
    (hJconv : Convex ℝ ((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' J))
    {t₀ : Set.Ico (0 : ℝ) 1} (ht₀ : t₀ ∈ J)
    (hBfin : ∀ k, Module.Finite (ZMod 2) (Mod2Homology C.B k)) (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Homology ↥(collarStrip C J) k) := by
  let φ : (C.B × ↥J) ≃ₜ ↥(collarStrip C J) :=
    { toFun := fun p ↦ ⟨(C.collarHomeo (p.1, p.2.1) : W), ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩⟩
      invFun := fun w ↦
        have hwC : w.1 ∈ C.collarSet := by
          rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (C.collarHomeo p).2
        let q := C.collarHomeo.symm ⟨w.1, hwC⟩
        have hqJ : q.2 ∈ J := by
          rcases w.2 with ⟨p, hp, hpw⟩
          have hEq : C.collarHomeo p = ⟨w.1, hwC⟩ := Subtype.ext hpw
          have hqp : q = p := by change C.collarHomeo.symm ⟨w.1, hwC⟩ = p; rw [← hEq, C.collarHomeo.symm_apply_apply]
          rw [hqp]; exact hp.2
        (q.1, ⟨q.2, hqJ⟩)
      left_inv := fun ⟨b, ⟨t, ht⟩⟩ ↦ by
        ext
        · change (C.collarHomeo.symm (C.collarHomeo (b, t))).1 = b; rw [C.collarHomeo.symm_apply_apply]
        · change (C.collarHomeo.symm (C.collarHomeo (b, t))).2.1 = t.1; rw [C.collarHomeo.symm_apply_apply]
      right_inv := fun ⟨w, hw⟩ ↦ by
        ext1
        have hwC : w ∈ C.collarSet := by rcases hw with ⟨p, _, hp⟩; rw [← hp]; exact (C.collarHomeo p).2
        change (C.collarHomeo (C.collarHomeo.symm ⟨w, hwC⟩) : W) = w
        exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, hwC⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp (C.collarHomeo.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      continuous_invFun := by
        have hq : Continuous (fun w : ↥(collarStrip C J) ↦
            C.collarHomeo.symm ⟨w.1, by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (C.collarHomeo p).2⟩) :=
          C.collarHomeo.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
        exact (continuous_fst.comp hq).prodMk ((continuous_snd.comp hq).subtype_mk _) }
  let i : C(C.B, C.B × ↥J) := ⟨fun b ↦ (b, ⟨t₀, ht₀⟩), continuous_id.prodMk continuous_const⟩
  let p : C(C.B × ↥J, C.B) := ⟨Prod.fst, continuous_fst⟩
  have hH : ContinuousMap.Homotopy (ContinuousMap.id (C.B × ↥J)) (i.comp p) :=
    { toFun := fun q ↦
        have hval : (1 - (q.1 : ℝ)) * q.2.2.1.1 + (q.1 : ℝ) * t₀.1 ∈
            (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' J :=
          hJconv ⟨q.2.2.1, q.2.2.2, rfl⟩ ⟨t₀, ht₀, rfl⟩
            (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 (q.1 : ℝ))
        let r : Set.Ico (0 : ℝ) 1 := ⟨(1 - (q.1 : ℝ)) * q.2.2.1.1 + (q.1 : ℝ) * t₀.1, by
          rcases hval with ⟨u, _, hu⟩; rw [← hu]; exact u.2⟩
        have hrJ : r ∈ J := by rcases hval with ⟨u, huJ, hu⟩; convert huJ using 1; exact Subtype.ext hu.symm
        (q.2.1, ⟨r, hrJ⟩)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      map_zero_left := fun ⟨b, ⟨⟨t, _⟩, _⟩⟩ ↦ by ext <;> simp
      map_one_left := fun ⟨b, ⟨⟨t, _⟩, _⟩⟩ ↦ by ext <;> simp [i, p] }
  have hsurj : Function.Surjective (homologyMap ((⟨φ, φ.continuous⟩ : C(C.B × ↥J, _)).comp i) k) := fun y ↦ by
    refine ⟨homologyMap (p.comp ⟨φ.symm, φ.symm.continuous⟩) k y, ?_⟩
    rw [← LinearMap.comp_apply, ← homologyMap_comp]
    have hcomp : ((⟨φ, φ.continuous⟩ : C(C.B × ↥J, _)).comp i).comp
        (p.comp ⟨φ.symm, φ.symm.continuous⟩) =
        (⟨φ, φ.continuous⟩ : C(C.B × ↥J, _)).comp ((i.comp p).comp ⟨φ.symm, φ.symm.continuous⟩) := rfl
    rw [hcomp, homologyMap_comp, homologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ← homologyMap_eq_of_homotopy hH k, homologyMap_id, LinearMap.id_apply,
      ← LinearMap.comp_apply, ← homologyMap_comp]
    have hφid : (⟨φ, φ.continuous⟩ : C(C.B × ↥J, _)).comp ⟨φ.symm, φ.symm.continuous⟩ =
        ContinuousMap.id _ := ContinuousMap.ext fun z ↦ φ.apply_symm_apply z
    rw [hφid, homologyMap_id, LinearMap.id_apply]
  have := hBfin k
  exact Module.Finite.of_surjective _ hsurj

private lemma finRankIncl_of_finite_homology {X : Type} [TopologicalSpace X] {V U : Set X}
    (hVU : V ⊆ U) (hfin : ∀ k, Module.Finite (ZMod 2) (Mod2Homology ↥V k)) : FinRankIncl hVU :=
  fun k ↦ by
    have := hfin k
    exact Module.Finite.of_surjective (homologyMap (subsetIncl hVU) k).rangeRestrict
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- **Unconditional Finite-Dimensionality of `Mod2Homology W k`** for any compact Hausdorff smooth
`(d + 1)`-manifold with boundary `W` equipped with a `TopologicalBoundaryCollar`. -/
theorem collaredManifold_homology_finite {d : ℕ} {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [CompactSpace W]
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Homology W k) := by
  classical
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let intW := ↥(bdyᶜ : Set W)
  have hBfin : ∀ m, Module.Finite (ZMod 2) (Mod2Homology C.B m) := fun m ↦ by
    have := manifold_homology_finite d (M := ↥bdy) m
    let φ := collarBaseHomeo C
    refine Module.Finite.of_surjective (homologyMap ⟨φ.symm, φ.symm.continuous⟩ m) fun x ↦
      ⟨homologyMap ⟨φ, φ.continuous⟩ m x, ?_⟩
    rw [← LinearMap.comp_apply, ← homologyMap_comp]
    have hid : (⟨φ.symm, φ.symm.continuous⟩ : C(↥bdy, C.B)).comp ⟨φ, φ.continuous⟩ =
        ContinuousMap.id C.B := ContinuousMap.ext fun b ↦ φ.symm_apply_apply b
    rw [hid, homologyMap_id, LinearMap.id_apply]
  let J₁ : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 < 1 / 3}
  let J₂ : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 < 1 / 2}
  let Jc : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 ≤ 1 / 4}
  let Jm : Set (Set.Ico (0 : ℝ) 1) := {t | 1 / 4 < t.1 ∧ t.1 < 1 / 3}
  let V₁ : Set W := collarStrip C J₁
  let W₁ : Set W := collarStrip C J₂
  let K_cl : Set W := collarStrip C Jc
  let V₂ : Set W := K_clᶜ
  have hV₁o : IsOpen V₁ := isOpen_collarStrip C (isOpen_lt continuous_subtype_val continuous_const)
  have hW₁o : IsOpen W₁ := isOpen_collarStrip C (isOpen_lt continuous_subtype_val continuous_const)
  have hJcComp : IsCompact Jc := by
    have himg : Jc = (fun x : Set.Icc (0 : ℝ) (1 / 4) ↦
        (⟨x.1, x.2.1, lt_of_le_of_lt x.2.2 (by norm_num)⟩ : Set.Ico (0 : ℝ) 1)) '' Set.univ := by
      ext t; exact ⟨fun ht ↦ ⟨⟨t.1, t.2.1, ht⟩, trivial, rfl⟩, by rintro ⟨x, _, rfl⟩; exact x.2.2⟩
    rw [himg]; exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  have hKcl_closed : IsClosed K_cl :=
    ((isCompact_univ.prod hJcComp).image (continuous_subtype_val.comp C.collarHomeo.continuous)).isClosed
  have hV₂o : IsOpen V₂ := hKcl_closed.isOpen_compl
  let N_q : Set W := collarStrip C {t | t.1 < 1 / 4}
  have hNq_open : IsOpen N_q := isOpen_collarStrip C (isOpen_lt continuous_subtype_val continuous_const)
  have hK_int_sub : N_qᶜ ⊆ bdyᶜ := fun w hw hbw ↦ hw <| by
    let q := C.collarHomeo.symm ⟨w, C.bdy_subset_collar hbw⟩
    have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by rwa [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)])
    exact ⟨q, ⟨trivial, by change q.2.1 < 1 / 4; linarith⟩, congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)⟩
  have hK_int_comp : IsCompact (Subtype.val ⁻¹' N_qᶜ : Set intW) := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
    have hsub : N_qᶜ ⊆ Set.range (Subtype.val : intW → W) := by
      rw [Subtype.range_coe_subtype]; exact hK_int_sub
    rw [Set.image_preimage_eq_iff.mpr hsub]; exact hNq_open.isClosed_compl.isCompact
  -- Cover the compact subset `Subtype.val ⁻¹' N_qᶜ` of the `(d+1)`-manifold `intW` by finitely many chart balls
  have hr : ∀ x : intW, ∃ r > 0,
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x x) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).target := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).open_target
      (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x x)
      ((chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).map_source (mem_chart_source _ x))
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr_pos hr_sub using hr
  let Ux : intW → Set intW := fun x ↦ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).source ∩
    chartAt (EuclideanSpace ℝ (Fin (d + 1))) x ⁻¹'
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x x) (r x)
  obtain ⟨s, hsCov⟩ := hK_int_comp.elim_finite_subcover Ux
    (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).continuousOn.isOpen_inter_preimage
      (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).open_source Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hr_pos x)⟩)
  let Kx : intW → Set intW := fun x ↦ (Subtype.val ⁻¹' N_qᶜ) ∩
    (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).symm ''
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x x) (r x)
  have hcovK : (⋃ x ∈ s, Kx x) = Subtype.val ⁻¹' N_qᶜ := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left) fun y hy ↦ ?_
    obtain ⟨x, hxs, hyU, hyB⟩ := Set.mem_iUnion₂.mp (hsCov hy)
    exact Set.mem_biUnion hxs ⟨hy, chartAt (EuclideanSpace ℝ (Fin (d + 1))) x y,
      Metric.ball_subset_closedBall hyB, (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).left_inv hyU⟩
  obtain ⟨W₂_int, hW₂_univ, hW₂_int_open, hK_in_W₂, hW₂_int_fr⟩ :=
    exists_open_finRankIncl_of_finset_chart_compact s
      (fun x ↦ chartAt (EuclideanSpace ℝ (Fin (d + 1))) x) Kx
      (fun x _ ↦ hK_int_comp.inter_right ((isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).continuousOn_symm.mono (hr_sub x))).isClosed)
      (fun x _ ↦ Set.inter_subset_right.trans
        (((chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).mapsTo_symm.mono_left (hr_sub x)).image_subset))
      isOpen_univ (Set.subset_univ _)
  rw [hcovK] at hK_in_W₂
  let W₂ : Set W := Subtype.val '' W₂_int
  have hW₂o : IsOpen W₂ := C.isOpen_bdyCompl.isOpenMap_subtype_val _ hW₂_int_open
  have hW₂_sub : W₂ ⊆ bdyᶜ := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  have hV₂W₂ : V₂ ⊆ W₂ := fun w hw ↦ by
    have hwNq : w ∈ N_qᶜ := fun h ↦ hw <| by
      rcases h with ⟨p, ⟨_, hp⟩, rfl⟩
      have hp' : p.2.1 < 1 / 4 := hp
      exact ⟨p, ⟨trivial, show p.2.1 ≤ 1 / 4 from le_of_lt hp'⟩, rfl⟩
    exact ⟨⟨w, hK_int_sub hwNq⟩, hK_in_W₂ hwNq, rfl⟩
  have hW₂_fr : FinRankIncl hW₂_sub := fun m ↦ by
    have hfr := hW₂_int_fr m
    let φ₁ : ↥W₂ ≃ₜ ↥W₂_int :=
      { toFun := fun w ↦ ⟨⟨w.1, hW₂_sub w.2⟩, by rcases w.2 with ⟨y, hy, hEq⟩; convert hy using 1; exact Subtype.ext hEq.symm⟩
        invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_subtype_val.subtype_mk (fun w : ↥W₂ ↦ hW₂_sub w.2)).subtype_mk
            (fun w : ↥W₂ ↦ by rcases w.2 with ⟨y, hy, hEq⟩; convert hy using 1; exact Subtype.ext hEq.symm)
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (fun y : ↥W₂_int ↦ ⟨y.1, y.2, rfl⟩) }
    let φ₂ : ↥(Set.univ : Set intW) ≃ₜ intW := Homeomorph.Set.univ intW
    have hcomm : homologyMap (subsetIncl hW₂_sub) m =
        (homologyMap ⟨φ₂, φ₂.continuous⟩ m).comp
          ((homologyMap (subsetIncl hW₂_univ) m).comp (homologyMap ⟨φ₁, φ₁.continuous⟩ m)) := by
      rw [← homologyMap_comp, ← homologyMap_comp]; rfl
    rw [hcomm]
    let g : LinearMap.range (homologyMap (subsetIncl hW₂_univ) m) →ₗ[ZMod 2]
        LinearMap.range ((homologyMap ⟨φ₂, φ₂.continuous⟩ m).comp
          ((homologyMap (subsetIncl hW₂_univ) m).comp (homologyMap ⟨φ₁, φ₁.continuous⟩ m))) :=
      { toFun := fun z ↦ ⟨homologyMap ⟨φ₂, φ₂.continuous⟩ m z.1, by
          rcases z.2 with ⟨a, ha⟩
          refine ⟨homologyMap ⟨φ₁.symm, φ₁.symm.continuous⟩ m a, ?_⟩
          simp only [LinearMap.comp_apply, ← ha]
          congr 2; rw [← LinearMap.comp_apply, ← homologyMap_comp]
          have hid : (⟨φ₁, φ₁.continuous⟩ : C(↥W₂, ↥W₂_int)).comp ⟨φ₁.symm, φ₁.symm.continuous⟩ =
              ContinuousMap.id _ := ContinuousMap.ext fun z ↦ φ₁.apply_symm_apply z
          rw [hid, homologyMap_id, LinearMap.id_apply]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    exact Module.Finite.of_surjective g fun ⟨_, x, hx⟩ ↦
      ⟨⟨_, ⟨homologyMap ⟨φ₁, φ₁.continuous⟩ m x, rfl⟩⟩, Subtype.ext hx⟩
  have hV₁W₁ : V₁ ⊆ W₁ := by
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
    exact ⟨p, ⟨trivial, show p.2.1 < 1 / 2 from lt_trans (show p.2.1 < 1 / 3 from hp) (by norm_num)⟩, rfl⟩
  have hW₁_fin : ∀ m, Module.Finite (ZMod 2) (Mod2Homology ↥W₁ m) :=
    finite_homology_collarStrip C (by
      have hEq : (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' J₂ = Set.Ico 0 (1 / 2) := by
        ext r; exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨t.2.1, ht⟩,
          fun hr ↦ ⟨⟨r, hr.1, lt_trans hr.2 (by norm_num)⟩, hr.2, rfl⟩⟩
      rw [hEq]; exact convex_Ico 0 (1 / 2)) (t₀ := ⟨0, le_rfl, zero_lt_one⟩)
      (show (0 : ℝ) < 1 / 2 by norm_num) hBfin
  have hVinter : V₁ ∩ V₂ = collarStrip C Jm := by
    ext w; constructor
    · rintro ⟨⟨p, ⟨_, hp1⟩, rfl⟩, hw2⟩
      refine ⟨p, ⟨trivial, lt_of_not_ge fun hle ↦ hw2 ⟨p, ⟨trivial, hle⟩, rfl⟩, hp1⟩, rfl⟩
    · rintro ⟨p, ⟨_, hp1, hp2⟩, rfl⟩
      refine ⟨⟨p, ⟨trivial, hp2⟩, rfl⟩, fun ⟨q, ⟨_, hq⟩, hEq⟩ ↦ ?_⟩
      have hqp : q = p := C.collarHomeo.injective (Subtype.ext hEq)
      have hq' : q.2.1 ≤ 1 / 4 := hq
      rw [hqp] at hq'; linarith
  have hInter_fin : ∀ m, Module.Finite (ZMod 2) (Mod2Homology ↥(V₁ ∩ V₂) m) := by
    rw [hVinter]
    exact finite_homology_collarStrip C (by
      have hEq : (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' Jm = Set.Ioo (1 / 4) (1 / 3) := by
        ext r; exact ⟨by rintro ⟨t, ht, rfl⟩; exact ht,
          fun hr ↦ ⟨⟨r, by linarith [hr.1], by linarith [hr.2]⟩, hr, rfl⟩⟩
      rw [hEq]; exact convex_Ioo (1 / 4) (1 / 3))
      (t₀ := ⟨7 / 24, by norm_num, by norm_num⟩) (by constructor <;> norm_num) hBfin
  have hFR := finRankIncl_union hV₁o hV₂o hW₁o hW₂o hV₁W₁ hV₂W₂ subset_rfl hW₂_sub
    (finRankIncl_of_finite_homology subset_rfl hW₁_fin) hW₂_fr
    (finRankIncl_of_finite_homology _ hInter_fin)
  have hVuniv : V₁ ∪ V₂ = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
    by_cases hw : w ∈ K_cl
    · rcases hw with ⟨p, ⟨_, hp⟩, rfl⟩
      have hp' : p.2.1 ≤ 1 / 4 := hp
      exact Or.inl ⟨p, ⟨trivial, show p.2.1 < 1 / 3 from lt_of_le_of_lt hp' (by norm_num)⟩, rfl⟩
    · exact Or.inr hw
  have hUuniv : W₁ ∪ bdyᶜ = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
    by_cases hbw : w ∈ bdy
    · let q := C.collarHomeo.symm ⟨w, C.bdy_subset_collar hbw⟩
      have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by rwa [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)])
      exact Or.inl ⟨q, ⟨trivial, by change q.2.1 < 1 / 2; linarith⟩, congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)⟩
    · exact Or.inr hbw
  have hU_fin : Module.Finite (ZMod 2) (Mod2Homology ↥(Set.univ : Set W) k) := by
    have hfr_k := hFR k
    have htop : LinearMap.range (homologyMap (subsetIncl
        (Set.union_subset_union (hV₁W₁.trans subset_rfl) (hV₂W₂.trans hW₂_sub))) k) = ⊤ := by
      rw [Submodule.eq_top_iff']; intro y
      let g : C(↥(W₁ ∪ bdyᶜ : Set W), ↥(V₁ ∪ V₂ : Set W)) :=
        ⟨fun w ↦ ⟨w.1, by rw [hVuniv]; trivial⟩,
          continuous_subtype_val.subtype_mk (fun w ↦ by rw [hVuniv]; trivial)⟩
      refine ⟨homologyMap g k y, ?_⟩
      rw [← LinearMap.comp_apply, ← homologyMap_comp]
      change homologyMap (ContinuousMap.id _) k y = y; rw [homologyMap_id, LinearMap.id_apply]
    have hFinU : Module.Finite (ZMod 2) (Mod2Homology ↥(W₁ ∪ bdyᶜ : Set W) k) :=
      Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)
    rwa [hUuniv] at hFinU
  let e : C(W, ↥(Set.univ : Set W)) := ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  exact Module.Finite.of_surjective (homologyMap (subspaceInclusion Set.univ) k) fun x ↦
    ⟨homologyMap e k x, by
      rw [← LinearMap.comp_apply, ← homologyMap_comp]
      change homologyMap (ContinuousMap.id W) k x = x; rw [homologyMap_id]; rfl⟩

end CollaredFiniteness

end SymmetryPhysics.Topology.GeometricBordism
