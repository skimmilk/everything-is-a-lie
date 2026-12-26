/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.UncollaredBordismEquiv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Model Bridges and Smooth Corner-Rounding Helpers for Bordism Gluing

Provides foundational tools for relative bordism and cut-and-paste operations on smooth
manifolds with boundary:
1. `EmptyBdyClosed d M hbdy` and `ClosedAsHalf d M`: canonical `C^∞` model bridge between
   boundaryless `𝓡 (d + 1)` manifolds and empty-boundary `(𝓡 d).prod (𝓡∂ 1)` manifolds.
2. `smoothDecay`, `smoothDecayInv`, `smoothRise`, `smoothRiseInv`, `smoothStep`: explicit
   1D `C^∞` cutoff/step functions and inverses built from `expNegInvGlue` and `Real.smoothTransition`.
3. `gluedClosedSingularManifold`, `gluedClosedClass`, `gluedClosedClass_of_homotopy`: closed
   glued manifolds and their homotopy invariance in `UnorientedBordismGroup (d + 1) X`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Euclidean Coordinate Helpers (`snocE` / `initE`) -/

/-- Append a real coordinate to `EuclideanSpace ℝ (Fin d)` to obtain `EuclideanSpace ℝ (Fin (d + 1))`. -/
def snocE {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp x) t)

/-- Drop the last coordinate of `EuclideanSpace ℝ (Fin (d + 1))` to obtain `EuclideanSpace ℝ (Fin d)`. -/
def initE {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init (α := fun _ ↦ ℝ) (WithLp.ofLp v))

@[simp] lemma snocE_last {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : snocE x t (Fin.last d) = t := by simp [snocE]
@[simp] lemma initE_snocE {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : initE (snocE x t) = x := by ext i; simp [initE, snocE]
@[simp] lemma snocE_initE_last {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) : snocE (initE v) (v (Fin.last d)) = v := by
  ext i; change Fin.snoc (α := fun _ ↦ ℝ) (Fin.init (α := fun _ ↦ ℝ) (WithLp.ofLp v))
    (WithLp.ofLp v (Fin.last d)) i = WithLp.ofLp v i; rw [Fin.snoc_init_self]

lemma contDiff_snocE {d : ℕ} : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ snocE p.1 p.2) := by
  refine PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
  · simpa only [Fin.snoc_last] using (contDiff_snd : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2)
  · have h : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 j) :=
      (contDiff_apply ℝ ℝ j).comp (PiLp.contDiff_ofLp.comp contDiff_fst)
    simpa only [Fin.snoc_castSucc] using h

lemma contDiff_initE {d : ℕ} : ContDiff ℝ ∞ (initE (d := d)) :=
  PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ ℝ i.castSucc).comp PiLp.contDiff_ofLp)

lemma contDiff_lastE {d : ℕ} : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) :=
  (contDiff_apply ℝ ℝ (Fin.last d)).comp PiLp.contDiff_ofLp

/-- Pack `(x, t)` in `ℝ^d × ℝ` into `ℝ^d × ℝ^1`. -/
def packHalfProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) := (x, WithLp.toLp 2 (fun _ : Fin 1 ↦ t))

lemma contDiff_packHalfProd {d : ℕ} : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ packHalfProd p.1 p.2) :=
  contDiff_fst.prodMk (PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ ↦ contDiff_snd))

/-- Canonical linear-isometry map `ℝ^{d+1} → ℝ^d × ℝ^1`. -/
def euclidToProd (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) := packHalfProd (initE v) (v (Fin.last d))

/-- Canonical inverse `ℝ^d × ℝ^1 → ℝ^{d+1}`. -/
def prodToEuclid (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) := snocE p.1 (p.2 0)

lemma contDiff_euclidToProd (d : ℕ) : ContDiff ℝ ∞ (euclidToProd d) :=
  contDiff_packHalfProd.comp (contDiff_initE.prodMk contDiff_lastE)

lemma contDiff_prodToEuclid (d : ℕ) : ContDiff ℝ ∞ (prodToEuclid d) :=
  contDiff_snocE.comp (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ 0).comp (PiLp.contDiff_ofLp.comp contDiff_snd)))

/-- Smooth open partial homeomorphism `(ℝ^d × ℝ_{> 0}) ⇀ ℝ^{d+1}` via `snocE`. -/
def halfPosToEuclid (d : ℕ) :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanSpace ℝ (Fin (d + 1))) where
  toFun p := snocE p.1 (p.2.1 0); invFun v := (initE v, mkHalfClamped (v (Fin.last d)))
  source := {p | 0 < p.2.1 0}; target := {v | 0 < v (Fin.last d)}
  map_source' p hp := by simpa [snocE_last] using hp
  map_target' v hv := by
    change 0 < (mkHalfClamped (v (Fin.last d))).1 0; rw [mkHalfClamped_val_zero]; exact lt_of_lt_of_le hv (le_max_left _ _)
  left_inv' p _ := Prod.ext (initE_snocE _ _) (by rw [snocE_last, mkHalfClamped_of_nonneg])
  right_inv' v hv := by change snocE (initE v) (max (v (Fin.last d)) 0) = v; rw [max_eq_left hv.le, snocE_initE_last]
  open_source := isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd)
  open_target := isOpen_lt continuous_const contDiff_lastE.continuous
  continuousOn_toFun := (contDiff_snocE.continuous.comp (continuous_fst.prodMk (continuous_halfCoord.comp continuous_snd))).continuousOn
  continuousOn_invFun := (contDiff_initE.continuous.prodMk (continuous_mkHalfClamped.comp contDiff_lastE.continuous)).continuousOn

/-- Smooth global open partial homeomorphism `ℝ^{d+1} ⇀ (ℝ^d × ℝ_{> 0})` via `exp`/`log`. -/
def euclidToHalfExp (d : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (d + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) where
  toFun v := (initE v, mkHalf (Real.exp (v (Fin.last d))) (Real.exp_pos _).le)
  invFun p := snocE p.1 (Real.log (p.2.1 0)); source := univ; target := {p | 0 < p.2.1 0}
  map_source' _ _ := Real.exp_pos _; map_target' _ _ := mem_univ _
  left_inv' v _ := by simp [Real.log_exp]
  right_inv' p hp := Prod.ext (initE_snocE _ _) (by
    ext i; rw [Subsingleton.elim i 0]; simp only [mkHalf_val_zero, snocE_last]; exact Real.exp_log hp)
  open_source := isOpen_univ; open_target := isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd)
  continuousOn_toFun := (contDiff_initE.continuous.prodMk ((continuous_mkHalfClamped.comp
    (Real.continuous_exp.comp contDiff_lastE.continuous)).congr fun _ ↦ mkHalfClamped_eq_mkHalf (Real.exp_pos _).le)).continuousOn
  continuousOn_invFun := contDiff_snocE.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
    (Real.continuousOn_log.comp (continuous_halfCoord.comp continuous_snd).continuousOn fun _ hp ↦ ne_of_gt hp))

/-! ### 2. Empty-Boundary `(𝓡 d).prod (𝓡∂ 1)` → Closed `𝓡 (d + 1)` -/

/-- Type wrapper equipping an empty-boundary `(𝓡 d).prod (𝓡∂ 1)` manifold with its canonical `𝓡 (d + 1)` structure. -/
@[ext] structure EmptyBdyClosed (d : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] (hbdy : ((𝓡 d).prod (𝓡∂ 1)).boundary M = ∅) where
  val : M

namespace EmptyBdyClosed

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] {hbdy : ((𝓡 d).prod (𝓡∂ 1)).boundary M = ∅}

instance : TopologicalSpace (EmptyBdyClosed d M hbdy) := TopologicalSpace.induced EmptyBdyClosed.val inferInstance

/-- Canonical homeomorphism `EmptyBdyClosed d M hbdy ≃ₜ M`. -/
def toHomeomorph : EmptyBdyClosed d M hbdy ≃ₜ M where
  toFun := EmptyBdyClosed.val; invFun := EmptyBdyClosed.mk; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom; continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [T2Space M] : T2Space (EmptyBdyClosed d M hbdy) := toHomeomorph.symm.t2Space
instance [CompactSpace M] : CompactSpace (EmptyBdyClosed d M hbdy) := toHomeomorph.symm.compactSpace

private lemma chart_snd_pos (hbdy' : ((𝓡 d).prod (𝓡∂ 1)).boundary M = ∅)
    {e : OpenPartialHomeomorph M (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ M) {x : M} (hx : x ∈ e.source) : 0 < (e x).2.1 0 := by
  have hnb : ¬ ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint x := fun hb ↦ by
    have : x ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary M := hb; rw [hbdy'] at this; exact this
  rw [isBoundaryPoint_iff_chart_snd_eq_zero he hx] at hnb
  exact lt_of_le_of_ne (e x).2.2 fun h0 ↦ hnb (by ext i; rw [Subsingleton.elim i 0]; exact h0.symm)

/-- Transfer a half-space chart of `M` to an `ℝ^{d+1}` chart of `EmptyBdyClosed d M hbdy`. -/
def chartOf (e : OpenPartialHomeomorph M (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))) :
    OpenPartialHomeomorph (EmptyBdyClosed d M hbdy) (EuclideanSpace ℝ (Fin (d + 1))) :=
  toHomeomorph.toOpenPartialHomeomorph.trans (e.trans (halfPosToEuclid d))

instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (EmptyBdyClosed d M hbdy) where
  atlas := {c | ∃ e ∈ atlas _ M, c = chartOf (hbdy := hbdy) e}
  chartAt p := chartOf (chartAt _ p.val)
  mem_chart_source p := ⟨trivial, mem_chart_source _ p.val, chart_snd_pos hbdy (chart_mem_atlas _ p.val) (mem_chart_source _ p.val)⟩
  chart_mem_atlas p := ⟨chartAt _ p.val, chart_mem_atlas _ p.val, rfl⟩

instance instIsManifold : IsManifold (𝓡 (d + 1)) ∞ (EmptyBdyClosed d M hbdy) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  apply isManifold_of_contDiffOn; rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id, inter_univ, comp_id, id_comp]
  have hcoord := J.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (n := ∞) he₁) (IsManifold.subset_maximalAtlas (n := ∞) he₂)
  have hsymm : ∀ v, J.symm (euclidToProd d v) = (initE v, mkHalfClamped (v (Fin.last d))) := fun _ ↦
    Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; rfl)
  have hmaps : MapsTo (euclidToProd d) ((chartOf (hbdy := hbdy) e₁).symm.trans (chartOf (hbdy := hbdy) e₂)).source
      (J.extendCoordChange e₁ e₂).source := fun v ⟨hv₁, hv₂⟩ ↦ by
    refine ⟨⟨J.target_eq.symm ▸ (mem_halfPosSet_iff (euclidToProd d v)).mpr hv₁.1.1.le, by
      change J.symm (euclidToProd d v) ∈ e₁.target; rw [hsymm]; exact hv₁.1.2⟩, ?_⟩
    rw [e₂.extend_source]; change e₁.symm (J.symm (euclidToProd d v)) ∈ e₂.source; rw [hsymm]; exact hv₂.2.1
  refine ((contDiff_prodToEuclid d).contDiffOn.comp (hcoord.comp (contDiff_euclidToProd d).contDiffOn hmaps) (mapsTo_univ _ _)).congr fun v _ ↦ ?_
  change snocE (e₂ (e₁.symm (initE v, mkHalfClamped (v (Fin.last d))))).1 ((e₂ (e₁.symm (initE v, mkHalfClamped (v (Fin.last d))))).2.1 0) =
    snocE (J (e₂ (e₁.symm (J.symm (euclidToProd d v))))).1 ((J (e₂ (e₁.symm (J.symm (euclidToProd d v))))).2 0)
  rw [hsymm]; rfl

/-- Smoothness of `g : EmptyBdyClosed d M hbdy → N` is equivalent to smoothness of `g ∘ mk`. -/
lemma contMDiff_from_iff {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {g : EmptyBdyClosed d M hbdy → N} :
    ContMDiff (𝓡 (d + 1)) I' ∞ g ↔ ContMDiff ((𝓡 d).prod (𝓡∂ 1)) I' ∞ (fun x : M ↦ g ⟨x⟩) := by
  let J := (𝓡 d).prod (𝓡∂ 1); constructor
  · intro hg x; have hgx := hg ⟨x⟩; rw [contMDiffAt_iff] at hgx ⊢
    refine ⟨hgx.1.comp toHomeomorph.symm.continuous.continuousAt, ?_⟩
    have hcomp := (hgx.2.contDiffAt (by simp)).comp_contDiffWithinAt (extChartAt J x x) ((contDiff_prodToEuclid d).contDiffWithinAt (s := range J))
    have hEq : ∀ p, (extChartAt (𝓡 (d + 1)) (⟨x⟩ : EmptyBdyClosed d M hbdy)).symm (prodToEuclid d p) = ⟨(extChartAt J x).symm p⟩ := fun p ↦ by
      ext1; exact congrArg (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x).symm (Prod.ext (initE_snocE _ _) (by
        ext i; rw [Subsingleton.elim i 0]; change max (snocE p.1 (p.2 0) (Fin.last d)) 0 = max (p.2 0) 0; simp))
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ congrArg (extChartAt I' (g ⟨x⟩) ∘ g) (hEq p).symm)
      (congrArg (extChartAt I' (g ⟨x⟩) ∘ g) (hEq _).symm)
  · intro hg p; have hgp := hg p.val; rw [contMDiffAt_iff] at hgp ⊢
    refine ⟨hgp.1.comp toHomeomorph.continuous.continuousAt, ?_⟩
    let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.val
    have hrange_nhds : range J ∈ 𝓝 (extChartAt J p.val p.val) := mem_interior_iff_mem_nhds.mp
      ((mem_interior_halfPosSet_iff _).mpr (chart_snd_pos hbdy (chart_mem_atlas _ p.val) (mem_chart_source _ p.val)))
    have hφ_at : euclidToProd d (extChartAt (𝓡 (d + 1)) p p) = extChartAt J p.val p.val := by
      refine Prod.ext (initE_snocE _ _) ?_; ext i; rw [Subsingleton.elim i 0]
      change snocE (e p.val).1 ((e p.val).2.1 0) (Fin.last d) = (e p.val).2.1 0; simp
    have hcomp := (hφ_at ▸ hgp.2.contDiffAt hrange_nhds).comp (extChartAt (𝓡 (d + 1)) p p) (contDiff_euclidToProd d).contDiffAt
    have hEq : ∀ v, (extChartAt (𝓡 (d + 1)) p).symm v = ⟨(extChartAt J p.val).symm (euclidToProd d v)⟩ := fun _ ↦ by
      ext1; exact congrArg e.symm (Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; rfl))
    exact hcomp.contDiffWithinAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ congrArg (extChartAt I' (g p) ∘ g) (hEq v))
      (congrArg (extChartAt I' (g p) ∘ g) (hEq _))

/-- Smoothness of `g : N → EmptyBdyClosed d M hbdy` is equivalent to smoothness of `val ∘ g`. -/
lemma contMDiff_to_iff {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {g : N → EmptyBdyClosed d M hbdy} :
    ContMDiff I' (𝓡 (d + 1)) ∞ g ↔ ContMDiff I' ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun x : N ↦ (g x).val) := by
  let J := (𝓡 d).prod (𝓡∂ 1); constructor
  · intro hg x; have hgx := hg x; rw [contMDiffAt_iff] at hgx ⊢
    refine ⟨toHomeomorph.continuous.continuousAt.comp hgx.1, ?_⟩
    have hEq : ∀ q : EmptyBdyClosed d M hbdy, extChartAt J (g x).val q.val = euclidToProd d (extChartAt (𝓡 (d + 1)) (g x) q) := fun q ↦ by
      let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) (g x).val
      refine Prod.ext (initE_snocE _ _).symm ?_; ext i; rw [Subsingleton.elim i 0]
      change (e q.val).2.1 0 = snocE (e q.val).1 ((e q.val).2.1 0) (Fin.last d); simp
    exact ((contDiff_euclidToProd d).contDiffAt.comp_contDiffWithinAt _ hgx.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ hEq (g ((extChartAt I' x).symm v))) (hEq _)
  · intro hg x; have hgx := hg x; rw [contMDiffAt_iff] at hgx ⊢
    exact ⟨toHomeomorph.symm.continuous.continuousAt.comp hgx.1, (contDiff_prodToEuclid d).contDiffAt.comp_contDiffWithinAt _ hgx.2⟩

/-- Lift a `C^∞` diffeomorphism between empty-boundary `(𝓡 d).prod (𝓡∂ 1)` manifolds to `EmptyBdyClosed`. -/
def ofDiffeomorph {M₁ M₂ : Type*} [TopologicalSpace M₁]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁] {hbdy₁ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₁ = ∅}
    [TopologicalSpace M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂] {hbdy₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₂ = ∅}
    (φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) M₁ M₂ ∞) :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) (EmptyBdyClosed d M₁ hbdy₁) (EmptyBdyClosed d M₂ hbdy₂) ∞ where
  toEquiv := { toFun := fun p ↦ ⟨φ p.val⟩, invFun := fun q ↦ ⟨φ.symm q.val⟩, left_inv := fun p ↦ by simp, right_inv := fun q ↦ by simp }
  contMDiff_toFun := contMDiff_from_iff.mpr (contMDiff_to_iff.mpr φ.contMDiff)
  contMDiff_invFun := contMDiff_from_iff.mpr (contMDiff_to_iff.mpr φ.symm.contMDiff)

end EmptyBdyClosed

/-! ### 3. Closed `𝓡 (d + 1)` → Empty-Boundary `(𝓡 d).prod (𝓡∂ 1)` -/

/-- Type wrapper equipping a boundaryless `𝓡 (d + 1)` manifold with an empty-boundary `(𝓡 d).prod (𝓡∂ 1)` structure. -/
@[ext] structure ClosedAsHalf (d : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M] where
  val : M

namespace ClosedAsHalf

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]

instance : TopologicalSpace (ClosedAsHalf d M) := TopologicalSpace.induced ClosedAsHalf.val inferInstance

/-- Canonical homeomorphism `ClosedAsHalf d M ≃ₜ M`. -/
def toHomeomorph : ClosedAsHalf d M ≃ₜ M where
  toFun := ClosedAsHalf.val; invFun := ClosedAsHalf.mk; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom; continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [T2Space M] : T2Space (ClosedAsHalf d M) := toHomeomorph.symm.t2Space
instance [CompactSpace M] : CompactSpace (ClosedAsHalf d M) := toHomeomorph.symm.compactSpace

/-- Transfer an `ℝ^{d+1}` chart of `M` to a half-space chart of `ClosedAsHalf d M` via `exp`. -/
def chartOf (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (d + 1)))) :
    OpenPartialHomeomorph (ClosedAsHalf d M) (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
  toHomeomorph.toOpenPartialHomeomorph.trans (e.trans (euclidToHalfExp d))

instance instChartedSpace : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) (ClosedAsHalf d M) where
  atlas := {c | ∃ e ∈ atlas _ M, c = chartOf (d := d) e}; chartAt p := chartOf (chartAt _ p.val)
  mem_chart_source p := ⟨trivial, mem_chart_source _ p.val, trivial⟩; chart_mem_atlas p := ⟨chartAt _ p.val, chart_mem_atlas _ p.val, rfl⟩

private def logProd (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) := snocE p.1 (Real.log (p.2 0))

private def expEuclid (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) := packHalfProd (initE v) (Real.exp (v (Fin.last d)))

private lemma contDiffOn_logProd (d : ℕ) : ContDiffOn ℝ ∞ (logProd d) {p | 0 < p.2 0} :=
  contDiff_snocE.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk fun p hp ↦
    (Real.contDiffAt_log.mpr (ne_of_gt hp)).contDiffWithinAt.comp p
      ((contDiff_apply ℝ ℝ 0).comp (PiLp.contDiff_ofLp.comp contDiff_snd)).contDiffWithinAt (mapsTo_univ _ _))

private lemma contDiff_expEuclid (d : ℕ) : ContDiff ℝ ∞ (expEuclid d) :=
  contDiff_packHalfProd.comp (contDiff_initE.prodMk (Real.contDiff_exp.comp contDiff_lastE))

instance instIsManifold : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ (ClosedAsHalf d M) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  apply isManifold_of_contDiffOn; rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  have hcoord : ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 (d + 1))) he₁ he₂).1
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, preimage_id, inter_univ, comp_id, id_comp] using h
  have hdom : J.symm ⁻¹' ((chartOf (d := d) e₁).symm.trans (chartOf (d := d) e₂)).source ∩ range J ⊆ {p | 0 < p.2 0} :=
    fun p ⟨⟨hp₁, _⟩, hpR⟩ ↦ by
      have h0 : 0 < (J.symm p).2.1 0 := hp₁.1.1; have hjs : (J.symm p).2.1 0 = p.2 0 := max_eq_left ((mem_halfPosSet_iff p).mp hpR); rwa [hjs] at h0
  have hmaps : MapsTo (logProd d) (J.symm ⁻¹' ((chartOf (d := d) e₁).symm.trans (chartOf (d := d) e₂)).source ∩ range J)
      (e₁.symm.trans e₂).source := fun p ⟨⟨hp₁, hp₂⟩, hpR⟩ ↦ by
    have hjs : (J.symm p).2.1 0 = p.2 0 := max_eq_left ((mem_halfPosSet_iff p).mp hpR)
    have h1 : snocE p.1 (Real.log ((J.symm p).2.1 0)) ∈ e₁.target := hp₁.1.2
    have h2 : e₁.symm (snocE p.1 (Real.log ((J.symm p).2.1 0))) ∈ e₂.source := hp₂.2.1
    exact ⟨by rwa [hjs] at h1, by rwa [hjs] at h2⟩
  refine ((contDiff_expEuclid d).contDiffOn.comp (hcoord.comp ((contDiffOn_logProd d).mono hdom) hmaps) (mapsTo_univ _ _)).congr fun p ⟨_, hpR⟩ ↦ ?_
  have hjs : (J.symm p).2.1 0 = p.2 0 := max_eq_left ((mem_halfPosSet_iff p).mp hpR)
  refine Prod.ext (by change initE (e₂ (e₁.symm (snocE p.1 (Real.log ((J.symm p).2.1 0))))) = _; rw [hjs]; rfl) ?_
  ext i; rw [Subsingleton.elim i 0]; change Real.exp ((e₂ (e₁.symm (snocE p.1 (Real.log ((J.symm p).2.1 0))))) (Fin.last d)) = _; rw [hjs]; rfl

/-- `ClosedAsHalf d M` has empty boundary. -/
lemma boundary_eq_empty : ((𝓡 d).prod (𝓡∂ 1)).boundary (ClosedAsHalf d M) = ∅ := by
  ext p; simp only [mem_empty_iff_false, iff_false]; change ¬ ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint p
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p
  rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ p) (mem_chart_source _ p)]
  intro h0; have hpos : 0 < (e p).2.1 0 := Real.exp_pos _; change (e p).2 = 0 at h0; rw [h0] at hpos; exact lt_irrefl 0 hpos

/-- Canonical `C^∞` diffeomorphism `EmptyBdyClosed d (ClosedAsHalf d M) boundary_eq_empty ≃ₘ^∞ M`. -/
def equivSelf :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1))
      (EmptyBdyClosed d (ClosedAsHalf d M) (boundary_eq_empty (d := d) (M := M))) M ∞ where
  toEquiv := { toFun := fun p ↦ p.val.val, invFun := fun x ↦ ⟨⟨x⟩⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  contMDiff_toFun := by
    rw [EmptyBdyClosed.contMDiff_from_iff]; intro p; rw [contMDiffAt_iff]
    refine ⟨toHomeomorph.continuous.continuousAt, ?_⟩
    let J := (𝓡 d).prod (𝓡∂ 1); let e := chartAt (EuclideanSpace ℝ (Fin (d + 1))) p.val
    have hpos : 0 < (extChartAt J p p).2 0 := Real.exp_pos _
    have hpos_open : IsOpen {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) | 0 < q.2 0} :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
    have hlog_at := (contDiffOn_logProd d).contDiffAt (hpos_open.mem_nhds hpos)
    have hopen := (contDiffOn_logProd d).continuousOn.isOpen_inter_preimage hpos_open e.open_target
    have hmem : extChartAt J p p ∈ {q | 0 < q.2 0 ∧ logProd d q ∈ e.target} := ⟨hpos, by
      change snocE (initE (e p.val)) (Real.log (Real.exp ((e p.val) (Fin.last d)))) ∈ e.target
      rw [Real.log_exp, snocE_initE_last]; exact e.map_source (mem_chart_source _ p.val)⟩
    refine hlog_at.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with q hq
      have hq1 : 0 < q.2 0 := hq.1; have hjs : (J.symm q).2.1 0 = q.2 0 := max_eq_left hq1.le
      change e (e.symm (snocE q.1 (Real.log ((J.symm q).2.1 0)))) = logProd d q; rw [hjs]; exact e.right_inv hq.2
    · have hjs : (J.symm (extChartAt J p p)).2.1 0 = Real.exp ((e p.val) (Fin.last d)) := max_eq_left (Real.exp_pos _).le
      change e (e.symm (snocE (initE (e p.val)) (Real.log ((J.symm (extChartAt J p p)).2.1 0)))) =
        snocE (initE (e p.val)) (Real.log (Real.exp ((e p.val) (Fin.last d))))
      rw [hjs, Real.log_exp, snocE_initE_last, e.right_inv (e.map_source (mem_chart_source _ p.val))]
  contMDiff_invFun := by
    rw [EmptyBdyClosed.contMDiff_to_iff]; intro x; rw [contMDiffAt_iff]
    refine ⟨toHomeomorph.symm.continuous.continuousAt, ?_⟩
    let e := chartAt (EuclideanSpace ℝ (Fin (d + 1))) x
    refine (contDiff_expEuclid d).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))] with v hv
      refine Prod.ext (by change initE (e (e.symm v)) = initE v; rw [e.right_inv hv]) ?_
      ext i; rw [Subsingleton.elim i 0]; change Real.exp ((e (e.symm v)) (Fin.last d)) = Real.exp (v (Fin.last d)); rw [e.right_inv hv]
    · refine Prod.ext (by change initE (e (e.symm (e x))) = initE (e x); rw [e.left_inv (mem_chart_source _ x)]) ?_
      ext i; rw [Subsingleton.elim i 0]; change Real.exp ((e (e.symm (e x))) (Fin.last d)) = Real.exp ((e x) (Fin.last d))
      rw [e.left_inv (mem_chart_source _ x)]

end ClosedAsHalf

/-! ### 4. Smooth 1D Decay, Rise, Step, and Exact Inverses -/

/-- Smooth decay function: `1` at `0`, `0` for `s ≥ 1/2`, strictly decreasing on `(-∞, 1/2)`. -/
def smoothDecay (s : ℝ) : ℝ := expNegInvGlue (1 - 2 * s) / expNegInvGlue 1
/-- Explicit `C^∞` inverse of `smoothDecay` on `(0, exp 1)`. -/
def smoothDecayInv (y : ℝ) : ℝ := (1 - 1 / (1 - Real.log y)) / 2
/-- Smooth rise function: `0` on `(-∞, 1/2]`, `1` at `1`, strictly increasing on `(1/2, ∞)`. -/
def smoothRise (u : ℝ) : ℝ := smoothDecay (1 - u)
/-- Explicit `C^∞` inverse of `smoothRise` on `(0, exp 1)`. -/
def smoothRiseInv (y : ℝ) : ℝ := 1 - smoothDecayInv y
/-- Rescaled smooth transition function from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
def smoothStep (a b : ℝ) (u : ℝ) : ℝ := Real.smoothTransition ((u - a) / (b - a))

lemma expNegInvGlue_one_eq : expNegInvGlue 1 = Real.exp (-1) := by simp [expNegInvGlue]
lemma expNegInvGlue_one_pos : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos zero_lt_one
lemma contDiff_smoothDecay : ContDiff ℝ ∞ smoothDecay :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).div_const _
lemma smoothDecay_zero : smoothDecay 0 = 1 := by simp [smoothDecay]
lemma smoothDecay_eq_zero_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : smoothDecay s = 0 := by
  unfold smoothDecay; rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_div]
lemma smoothDecay_nonneg (s : ℝ) : 0 ≤ smoothDecay s := div_nonneg (expNegInvGlue.nonneg _) expNegInvGlue_one_pos.le
lemma smoothDecay_pos_of_lt {s : ℝ} (hs : s < 1 / 2) : 0 < smoothDecay s :=
  div_pos (expNegInvGlue.pos_of_pos (by linarith)) expNegInvGlue_one_pos

lemma smoothDecay_eq_exp_of_lt {s : ℝ} (hs : s < 1 / 2) : smoothDecay s = Real.exp (1 - 1 / (1 - 2 * s)) := by
  unfold smoothDecay; rw [expNegInvGlue_one_eq, expNegInvGlue, if_neg (not_le.mpr (by linarith)), ← Real.exp_sub]; congr 1; ring

lemma smoothDecay_strictAntiOn : StrictAntiOn smoothDecay (Iio (1 / 2)) := fun a ha b hb hab ↦ by
  rw [smoothDecay_eq_exp_of_lt ha, smoothDecay_eq_exp_of_lt hb, Real.exp_lt_exp]
  have hinv : 1 / (1 - 2 * a) < 1 / (1 - 2 * b) := one_div_lt_one_div_of_lt (by linarith [mem_Iio.mp hb]) (by linarith)
  linarith

lemma smoothDecay_le_one_of_nonneg {s : ℝ} (hs : 0 ≤ s) : smoothDecay s ≤ 1 := by
  by_cases hlt : s < 1 / 2
  · rw [← smoothDecay_zero]; rcases eq_or_lt_of_le hs with rfl | hpos
    exacts [le_rfl, (smoothDecay_strictAntiOn (by norm_num : (0 : ℝ) < 1 / 2) hlt hpos).le]
  · rw [smoothDecay_eq_zero_of_ge (not_lt.mp hlt)]; exact zero_le_one

lemma smoothDecay_lt_exp_one (s : ℝ) : smoothDecay s < Real.exp 1 := by
  by_cases hlt : s < 1 / 2
  · rw [smoothDecay_eq_exp_of_lt hlt, Real.exp_lt_exp]
    have hpos : 0 < 1 / (1 - 2 * s) := one_div_pos.mpr (by linarith); linarith
  · rw [smoothDecay_eq_zero_of_ge (not_lt.mp hlt)]; exact Real.exp_pos 1

lemma contDiffOn_smoothDecayInv : ContDiffOn ℝ ∞ smoothDecayInv (Ioo 0 (Real.exp 1)) := fun y hy ↦ by
  have hlog : Real.log y < 1 := by have := Real.log_lt_log hy.1 hy.2; rwa [Real.log_exp] at this
  exact ((contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_const.sub (Real.contDiffAt_log.mpr (ne_of_gt hy.1)))
    (by linarith))).div_const 2).contDiffWithinAt

lemma smoothDecayInv_lt_half {y : ℝ} (hy : y ∈ Ioo 0 (Real.exp 1)) : smoothDecayInv y < 1 / 2 := by
  have hlog : Real.log y < 1 := by have := Real.log_lt_log hy.1 hy.2; rwa [Real.log_exp] at this
  have hpos : 0 < 1 / (1 - Real.log y) := one_div_pos.mpr (by linarith); unfold smoothDecayInv; linarith

lemma smoothDecay_smoothDecayInv {y : ℝ} (hy : y ∈ Ioo 0 (Real.exp 1)) : smoothDecay (smoothDecayInv y) = y := by
  rw [smoothDecay_eq_exp_of_lt (smoothDecayInv_lt_half hy)]
  have harg : 1 - 1 / (1 - 2 * smoothDecayInv y) = Real.log y := by
    unfold smoothDecayInv; have h1 : 1 - 2 * ((1 - 1 / (1 - Real.log y)) / 2) = 1 / (1 - Real.log y) := by ring
    rw [h1, one_div_one_div]; ring
  rw [harg, Real.exp_log hy.1]

lemma smoothDecayInv_smoothDecay {s : ℝ} (hs : s < 1 / 2) : smoothDecayInv (smoothDecay s) = s := by
  rw [smoothDecay_eq_exp_of_lt hs]; unfold smoothDecayInv; rw [Real.log_exp]
  have h1 : 1 - (1 - 1 / (1 - 2 * s)) = 1 / (1 - 2 * s) := by ring
  rw [h1, one_div_one_div]; ring

lemma contDiff_smoothRise : ContDiff ℝ ∞ smoothRise := contDiff_smoothDecay.comp (contDiff_const.sub contDiff_id)
lemma smoothRise_one : smoothRise 1 = 1 := by simp [smoothRise, smoothDecay_zero]
lemma smoothRise_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 2) : smoothRise u = 0 := smoothDecay_eq_zero_of_ge (by linarith)
lemma smoothRise_nonneg (u : ℝ) : 0 ≤ smoothRise u := smoothDecay_nonneg _
lemma smoothRise_le_one_of_le {u : ℝ} (hu : u ≤ 1) : smoothRise u ≤ 1 := smoothDecay_le_one_of_nonneg (by linarith)
lemma smoothRise_pos_of_gt {u : ℝ} (hu : 1 / 2 < u) : 0 < smoothRise u := smoothDecay_pos_of_lt (by linarith)
lemma smoothRise_strictMonoOn : StrictMonoOn smoothRise (Ioi (1 / 2)) := fun a ha b hb hab ↦ by
  have ha' : (1 : ℝ) / 2 < a := ha; have hb' : (1 : ℝ) / 2 < b := hb
  exact smoothDecay_strictAntiOn (by linarith : 1 - b < 1 / 2) (by linarith : 1 - a < 1 / 2) (by linarith)
lemma contDiffOn_smoothRiseInv : ContDiffOn ℝ ∞ smoothRiseInv (Ioo 0 (Real.exp 1)) := contDiffOn_const.sub contDiffOn_smoothDecayInv
lemma smoothRise_smoothRiseInv {y : ℝ} (hy : y ∈ Ioo 0 (Real.exp 1)) : smoothRise (smoothRiseInv y) = y := by
  simp only [smoothRise, smoothRiseInv, sub_sub_cancel]; exact smoothDecay_smoothDecayInv hy
lemma smoothRiseInv_smoothRise {u : ℝ} (hu : 1 / 2 < u) : smoothRiseInv (smoothRise u) = u := by
  simp only [smoothRise, smoothRiseInv, smoothDecayInv_smoothDecay (by linarith : 1 - u < 1 / 2)]; ring

lemma contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma smoothStep_eq_zero {a b u : ℝ} (hab : a < b) (hu : u ≤ a) : smoothStep a b u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
lemma smoothStep_eq_one {a b u : ℝ} (hab : a < b) (hu : b ≤ u) : smoothStep a b u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
lemma monotone_smoothStep {a b : ℝ} (hab : a < b) : Monotone (smoothStep a b) := fun _ _ hxy ↦
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
lemma smoothStep_midpoint {a b : ℝ} (hab : a < b) : smoothStep a b ((a + b) / 2) = 1 / 2 := by
  have hne : b - a ≠ 0 := by linarith
  have harg : ((a + b) / 2 - a) / (b - a) = 1 / 2 := by field_simp [hne]; ring
  rw [smoothStep, harg, Real.smoothTransition]
  have hpos := (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]; field_simp [hpos]; ring

/-! ### 5. Closed Glued Manifolds and Homotopy Invariance -/

section GluedClosed

variable {X : Type*} [TopologicalSpace X] {d : ℕ}
  {N P Q : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
  [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
  [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]

omit [CompactSpace N] [T2Space P] [CompactSpace P] [T2Space Q] [CompactSpace Q] in
/-- `GluingData` for two manifolds with boundary along full-boundary collars. -/
def fullGluingData (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q) : GluingData (𝓡 d) ∞ N P Q where
  c₁ := cP; c₂ := cQ
  hclosed₁ := hP ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  hclosed₂ := hQ ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero

omit [CompactSpace N] [T2Space P] [CompactSpace P] [T2Space Q] [CompactSpace Q] in
lemma boundary_fullGluingData (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q) :
    ((𝓡 d).prod (𝓡∂ 1)).boundary (fullGluingData cP cQ hP hQ).GluedManifold = ∅ := by
  rw [(fullGluingData cP cQ hP hQ).boundary_gluedManifold enatTop_ne_zero, ← hP, ← hQ]
  change (fullGluingData cP cQ hP hQ).ι₁ '' (Set.range cP.bdy \ Set.range cP.bdy) ∪
    (fullGluingData cP cQ hP hQ).ι₂ '' (Set.range cQ.bdy \ Set.range cQ.bdy) = ∅
  rw [Set.sdiff_self, Set.sdiff_self]; simp

/-- Closed `HausdorffSingularManifold` obtained by gluing `P` and `Q` along full-boundary collars. -/
def gluedClosedSingularManifold (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (fP : P → X) (fQ : Q → X) (hfP : Continuous fP) (hfQ : Continuous fQ)
    (hagree : ∀ x : N, fP (cP.bdy x) = fQ (cQ.bdy x)) : HausdorffSingularManifold.{0} X ∞ (𝓡 (d + 1)) where
  M := EmptyBdyClosed d (fullGluingData cP cQ hP hQ).GluedManifold (boundary_fullGluingData cP cQ hP hQ)
  f := fun p ↦ (fullGluingData cP cQ hP hQ).liftMap fP fQ hagree p.val
  hf := ((fullGluingData cP cQ hP hQ).continuous_liftMap fP fQ hfP hfQ hagree).comp EmptyBdyClosed.toHomeomorph.continuous

/-- Bordism class `[P ∪_N Q]` in `UnorientedBordismGroup (d + 1) X`. -/
def gluedClosedClass (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (fP : P → X) (fQ : Q → X) (hfP : Continuous fP) (hfQ : Continuous fQ)
    (hagree : ∀ x : N, fP (cP.bdy x) = fQ (cQ.bdy x)) : UnorientedBordismGroup (d + 1) X :=
  UnorientedBordismGroupK.mk (gluedClosedSingularManifold cP cQ hP hQ fP fQ hfP hfQ hagree)

/-- Homotopic pairs of continuous maps on `P` and `Q` agreeing on `N` throughout the homotopy
define the same bordism class `[P ∪_N Q]`. -/
theorem gluedClosedClass_of_homotopy (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    {fP fP' : P → X} {fQ fQ' : Q → X}
    (hfP : Continuous fP) (hfP' : Continuous fP') (hfQ : Continuous fQ) (hfQ' : Continuous fQ')
    (hagree : ∀ x : N, fP (cP.bdy x) = fQ (cQ.bdy x)) (hagree' : ∀ x : N, fP' (cP.bdy x) = fQ' (cQ.bdy x))
    (HP : Icc (0 : ℝ) 1 × P → X) (HQ : Icc (0 : ℝ) 1 × Q → X) (hHP : Continuous HP) (hHQ : Continuous HQ)
    (hHP0 : ∀ p, HP (⊥, p) = fP p) (hHP1 : ∀ p, HP (⊤, p) = fP' p)
    (hHQ0 : ∀ q, HQ (⊥, q) = fQ q) (hHQ1 : ∀ q, HQ (⊤, q) = fQ' q)
    (hHagree : ∀ (t : Icc (0 : ℝ) 1) (x : N), HP (t, cP.bdy x) = HQ (t, cQ.bdy x)) :
    gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hagree =
      gluedClosedClass cP cQ hP hQ fP' fQ' hfP' hfQ' hagree' := by
  let D := fullGluingData cP cQ hP hQ
  let Z := EmptyBdyClosed d D.GluedManifold (boundary_fullGluingData cP cQ hP hQ)
  let F : Z × Icc (0 : ℝ) 1 → X := fun ⟨z, t⟩ ↦ D.liftMap (fun p ↦ HP (t, p)) (fun q ↦ HQ (t, q)) (hHagree t) z.val
  have hF : Continuous F := by
    let qmap : (P ⊕ Q) × Icc (0 : ℝ) 1 → D.GluedManifold × Icc (0 : ℝ) 1 := Prod.map (Quotient.mk D.setoid) id
    have hq_cont : Continuous qmap := continuous_quotient_mk'.prodMap continuous_id
    have hq : IsQuotientMap qmap := hq_cont.isClosedMap.isQuotientMap hq_cont fun ⟨z, t⟩ ↦
      let ⟨a, ha⟩ := Quotient.exists_rep z; ⟨(a, t), Prod.ext ha rfl⟩
    have hbase : Continuous (fun p : D.GluedManifold × Icc (0 : ℝ) 1 ↦
        D.liftMap (fun x ↦ HP (p.2, x)) (fun y ↦ HQ (p.2, y)) (hHagree p.2) p.1) := by
      rw [hq.continuous_iff]; refine continuous_iff_continuousAt.mpr fun ⟨a, t⟩ ↦ ?_
      cases a with
      | inl x =>
        refine (hHP.comp (continuous_snd.prodMk ((continuous_id.sumElim (continuous_const (y := x))).comp continuous_fst))).continuousAt.congr ?_
        filter_upwards [(isOpen_range_inl.prod isOpen_univ).mem_nhds ⟨⟨x, rfl⟩, trivial⟩] with ⟨b, s⟩ ⟨⟨x', hx'⟩, _⟩; cases hx'; rfl
      | inr y =>
        refine (hHQ.comp (continuous_snd.prodMk (((continuous_const (y := y)).sumElim continuous_id).comp continuous_fst))).continuousAt.congr ?_
        filter_upwards [(isOpen_range_inr.prod isOpen_univ).mem_nhds ⟨⟨y, rfl⟩, trivial⟩] with ⟨b, s⟩ ⟨⟨y', hy'⟩, _⟩; cases hy'; rfl
    exact hbase.comp (EmptyBdyClosed.toHomeomorph.continuous.prodMap continuous_id)
  refine Quotient.sound ⟨{
    W := Z × Icc (0 : ℝ) 1, F := F, hF := hF
    leftCollar := cylLeftCollar (𝓡 (d + 1)) ∞ Z, rightCollar := cylRightCollar (𝓡 (d + 1)) ∞ Z
    disjoint_collars := disjoint_cylCollars (𝓡 (d + 1)) ∞ Z
    boundary_eq := by
      rw [boundary_product]; ext ⟨z, r⟩; constructor
      · rintro ⟨_, rfl | rfl⟩
        exacts [Or.inl ⟨z, cylLeftCollar_bdy (𝓡 (d + 1)) ∞ Z z⟩, Or.inr ⟨z, cylRightCollar_bdy (𝓡 (d + 1)) ∞ Z z⟩]
      · rintro (⟨z', hz⟩ | ⟨z', hz⟩)
        · cases (cylLeftCollar_bdy (𝓡 (d + 1)) ∞ Z z').symm.trans hz; exact ⟨mem_univ _, Or.inl rfl⟩
        · cases (cylRightCollar_bdy (𝓡 (d + 1)) ∞ Z z').symm.trans hz; exact ⟨mem_univ _, Or.inr rfl⟩
    left_compat := fun z ↦ by
      have hL := cylLeftCollar_bdy (𝓡 (d + 1)) ∞ Z z
      change F ((cylLeftCollar (𝓡 (d + 1)) ∞ Z).bdy z) = D.liftMap fP fQ hagree z.val
      rw [hL]; rcases z with ⟨z⟩; exact Quotient.inductionOn' z fun | .inl p => hHP0 p | .inr q => hHQ0 q
    right_compat := fun z ↦ by
      have hR := cylRightCollar_bdy (𝓡 (d + 1)) ∞ Z z
      change F ((cylRightCollar (𝓡 (d + 1)) ∞ Z).bdy z) = D.liftMap fP' fQ' hagree' z.val
      rw [hR]; rcases z with ⟨z⟩; exact Quotient.inductionOn' z fun | .inl p => hHP1 p | .inr q => hHQ1 q }⟩

end GluedClosed
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
