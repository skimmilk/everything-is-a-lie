/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Normal Bundle of a Smooth Immersed Submanifold in Euclidean Space

Given a `C^∞` immersion `e : M → EuclideanSpace ℝ (Fin N)` of a boundaryless `n`-manifold `M`
(`n ≤ N`), this file constructs:
1. `tangentSubspace n e x = range (mfderiv e x)` and `normalSubspace n e x = (T_x M)ᗮ`.
2. `normalProj n e x = (normalSubspace n e x).starProjection`, its Grassmannian properties
   (idempotent, self-adjoint, rank `N - n`), and `contMDiff_normalProj` via `I - J (J* J)⁻¹ J*`.
3. `NormalBundle n e` with explicit smooth `N`-manifold atlas (`ChartedSpace`,
   `IsManifold (𝓡 N) ∞`, `BoundarylessManifold`), smooth `normalBundleProj`, `normalZeroSection`,
   `normalExp`, and open `ε`-disk bundle `NormalOpenDiskBundle n e ε`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff RealInnerProductSpace Classical

namespace SymmetryPhysics.Topology.GeometricBordism.Tubular

/-! ### 1. Operator-inversion and linear-algebra helpers -/

section LinearHelpers

/-- Canonical continuous linear equivalence `(ℝ^n × ℝ^{N - n}) ≃L[ℝ] ℝ^N` for `n ≤ N`. -/
def splitEquiv (n N : ℕ) (hnN : n ≤ N) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (N - n))) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (LinearEquiv.ofFinrankEq _ _ (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin]; omega)).toContinuousLinearEquiv

def unitOfBijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hbij : Bijective A) : (E →L[ℝ] E)ˣ :=
  let e := (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
  { val := A, inv := e.symm.toContinuousLinearMap
    val_inv := ContinuousLinearMap.ext e.apply_symm_apply
    inv_val := ContinuousLinearMap.ext e.symm_apply_apply }

lemma bijective_of_det_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : A.det ≠ 0) : Bijective A := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  have hL : u.inv.comp A.toLinearMap = LinearMap.id := by rw [← hu]; exact u.inv_val
  have hR : A.toLinearMap.comp u.inv = LinearMap.id := by rw [← hu]; exact u.val_inv
  refine ⟨fun x y hxy => ?_, fun y => ⟨u.inv y, by simpa using LinearMap.congr_fun hR y⟩⟩
  have hx := LinearMap.congr_fun hL x; have hy := LinearMap.congr_fun hL y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy; rw [← hx, ← hy]; exact congrArg u.inv hxy

lemma ringInverse_comp_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hbij : Bijective A) :
    (Ring.inverse A).comp A = ContinuousLinearMap.id ℝ E := by
  have hu : (unitOfBijective A hbij : E →L[ℝ] E) = A := rfl
  rw [← hu, Ring.inverse_unit]; exact (unitOfBijective A hbij).inv_val

lemma contDiffOn_ringInverse_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    {G : E → (F →L[ℝ] F)} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hbij : ∀ x ∈ U, Bijective (G x)) : ContDiffOn ℝ ∞ (fun x => Ring.inverse (G x)) U := fun x hx => by
  have hinvAt : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) (G x) := by
    have hu : (unitOfBijective (G x) (hbij x hx) : F →L[ℝ] F) = G x := rfl
    rw [← hu]; exact (contDiffAt_ringInverse ℝ (unitOfBijective (G x) (hbij x hx))).of_le le_top
  exact (hinvAt.comp x (hG.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

lemma gram_bijective {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E →L[ℝ] F) (hinj : Injective J) : Bijective (J.adjoint.comp J) := by
  have hinjG : Injective (J.adjoint.comp J) := by
    intro u v huv
    suffices ∀ w, J.adjoint (J w) = 0 → w = 0 from
      sub_eq_zero.mp (this _ (by rw [map_sub, map_sub]; exact sub_eq_zero.mpr huv))
    intro w hw
    have h0 : ⟪J w, J w⟫ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_left, hw, inner_zero_left]
    exact hinj (by rw [map_zero]; exact inner_self_eq_zero.mp h0)
  exact ⟨hinjG, LinearMap.injective_iff_surjective.mp hinjG⟩

lemma starProjection_range_eq_gram {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E →L[ℝ] F) (hinj : Injective J) :
    (LinearMap.range J.toLinearMap).starProjection =
      J.comp ((Ring.inverse (J.adjoint.comp J)).comp J.adjoint) := by
  let K : Submodule ℝ F := LinearMap.range J.toLinearMap
  have hbij := gram_bijective J hinj
  refine ContinuousLinearMap.ext fun y => ?_
  have hsplit := K.starProjection_add_starProjection_orthogonal y
  have h1 : (J.comp ((Ring.inverse (J.adjoint.comp J)).comp J.adjoint)) (K.starProjection y) =
      K.starProjection y := by
    obtain ⟨v, hv⟩ := Submodule.starProjection_apply_mem K y
    change J (Ring.inverse (J.adjoint.comp J) (J.adjoint (K.starProjection y))) = _
    rw [← hv]
    have hinv := DFunLike.congr_fun (ringInverse_comp_self hbij) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    change J ((Ring.inverse (J.adjoint.comp J)) (J.adjoint (J v))) = J v; rw [hinv]
  have h2 : (J.comp ((Ring.inverse (J.adjoint.comp J)).comp J.adjoint)) (Kᗮ.starProjection y) = 0 := by
    have hadj0 : J.adjoint (Kᗮ.starProjection y) = 0 := by
      apply ext_inner_right ℝ; intro v; rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact Submodule.inner_left_of_mem_orthogonal (show J v ∈ K from ⟨v, rfl⟩)
        (Submodule.starProjection_apply_mem Kᗮ y)
    change J (Ring.inverse (J.adjoint.comp J) (J.adjoint (Kᗮ.starProjection y))) = 0
    rw [hadj0, map_zero, map_zero]
  conv_rhs => rw [← hsplit]
  rw [map_add, h1, h2, add_zero]

end LinearHelpers

/-! ### 2. Tangent/normal subspaces and smooth normal projection -/

section NormalProjection

/-- Embedded tangent subspace `T_x M = range (mfderiv e x) ⊆ ℝ^N`. -/
def tangentSubspace (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range (mfderiv (𝓡 n) (𝓡 N) e x).toLinearMap
/-- Orthogonal normal subspace `N_x M = (T_x M)ᗮ ⊆ ℝ^N`. -/
def normalSubspace (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (tangentSubspace n e x)ᗮ
/-- Orthogonal projection `ℝ^N →L[ℝ] ℝ^N` onto the normal space `N_x M`. -/
def normalProj (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := (normalSubspace n e x).starProjection
theorem normalProj_mem {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M)
    (v : EuclideanSpace ℝ (Fin N)) : normalProj n e x v ∈ normalSubspace n e x :=
  Submodule.starProjection_apply_mem (normalSubspace n e x) v
theorem normalProj_eq_self {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {e : M → EuclideanSpace ℝ (Fin N)} {x : M}
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ normalSubspace n e x) : normalProj n e x v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv
/-- Grassmannian idempotence `P(x)² = P(x)`. -/
theorem normalProj_idem {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    (normalProj n e x).comp (normalProj n e x) = normalProj n e x :=
  ContinuousLinearMap.ext fun v => normalProj_eq_self (normalProj_mem e x v)
/-- Grassmannian self-adjointness `P(x)* = P(x)`. -/
theorem normalProj_adjoint {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    (normalProj n e x).adjoint = normalProj n e x := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact ((normalSubspace n e x).inner_starProjection_left_eq_right v w).symm
theorem normalProj_eq_id_sub {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    normalProj n e x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - (tangentSubspace n e x).starProjection := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [normalProj, normalSubspace, sub_apply, ContinuousLinearMap.id_apply]
  exact eq_sub_of_add_eq' ((tangentSubspace n e x).starProjection_add_starProjection_orthogonal v)

theorem finrank_normalSubspace {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {e : M → EuclideanSpace ℝ (Fin N)} {x : M}
    (himm : Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    Module.finrank ℝ (normalSubspace n e x) = N - n := by
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have h1 : Module.finrank ℝ (tangentSubspace n e x) = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv (𝓡 n) (𝓡 N) e x).toLinearMap
    rw [LinearMap.ker_eq_bot.mpr himm, finrank_bot, add_zero] at hrn
    change Module.finrank ℝ (tangentSubspace n e x) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at hrn
    rw [hrn, finrank_euclideanSpace_fin]
  have h2 := Submodule.finrank_add_finrank_orthogonal (tangentSubspace n e x)
  rw [h1, finrank_euclideanSpace_fin] at h2
  change n + Module.finrank ℝ (normalSubspace n e x) = N at h2
  omega

private lemma mfderiv_chart_symm_bijective {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (x₀ : M) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target) :
    Bijective (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm u) := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) u) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) (c.symm u)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm u :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x₀)).contMDiffAt
      (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have hmd_c : MDifferentiableAt (𝓡 n) (𝓡 n) c (c.symm u) :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x₀)).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hu))).mdifferentiableAt (by simp)
  have heq : c ∘ c.symm =ᶠ[𝓝 u] id :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hu) fun w hw => c.right_inv hw
  have hcomp := mfderiv_comp u hmd_c hmd_s
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  have hinj : Injective (mfderiv (𝓡 n) (𝓡 n) c.symm u) := fun v₁ v₂ hv => by
    have h1 := DFunLike.congr_fun hcomp v₁; have h2 := DFunLike.congr_fun hcomp v₂
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    change v₁ = _ at h1; change v₂ = _ at h2; rw [h1, h2, hv]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) u) =
      Module.finrank ℝ (TangentSpace (𝓡 n) (c.symm u)) := rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Smoothness of `normalProj n e : M → (ℝ^N →L[ℝ] ℝ^N)` for any `C^∞` immersion `e : M → ℝ^N`. -/
theorem contMDiff_normalProj {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞
      (normalProj n e) := by
  intro x₀
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ x₀
  have hloc : ContDiffOn ℝ ∞ (e ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x₀)))
  let J := fderiv ℝ (e ∘ c.symm)
  have hJ_smooth : ContDiffOn ℝ ∞ J c.target :=
    hloc.fderiv_of_isOpen (m := ∞) c.open_target (by simp)
  have hJ_apply : ∀ u ∈ c.target, ∀ v : EuclideanSpace ℝ (Fin n),
      J u v = mfderiv (𝓡 n) (𝓡 N) e (c.symm u) (mfderiv (𝓡 n) (𝓡 n) c.symm u v) := fun u hu v => by
    have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm u :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x₀)).contMDiffAt
        (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp u ((he (c.symm u)).mdifferentiableAt (by simp)) hmd_s
    rw [mfderiv_eq_fderiv] at hcomp
    exact DFunLike.congr_fun hcomp v
  have hJ_inj : ∀ u ∈ c.target, Injective (J u) := fun u hu v₁ v₂ hv => by
    rw [hJ_apply u hu v₁, hJ_apply u hu v₂] at hv
    exact (mfderiv_chart_symm_bijective x₀ hu).1 (himm (c.symm u) hv)
  have hJ_range : ∀ x ∈ c.source,
      LinearMap.range (J (c x)).toLinearMap = tangentSubspace n e x := fun x hx => by
    have hu := c.map_source hx; have hbij := mfderiv_chart_symm_bijective x₀ hu; have hcx := c.left_inv hx
    ext y; simp only [tangentSubspace, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨v, rfl⟩; rw [hJ_apply (c x) hu v]
      have hsub : ∀ {x₁ : M}, x₁ = x → ∀ w : EuclideanSpace ℝ (Fin n),
          ∃ v', mfderiv (𝓡 n) (𝓡 N) e x v' = mfderiv (𝓡 n) (𝓡 N) e x₁ w := by rintro _ rfl w; exact ⟨w, rfl⟩
      exact hsub hcx _
    · rintro ⟨v, rfl⟩
      have hsub : ∀ {x₁ : M}, x₁ = x →
          ∃ w : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 N) e x₁ w = mfderiv (𝓡 n) (𝓡 N) e x v := by
        rintro _ rfl; exact ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hsub hcx; obtain ⟨u', hu'⟩ := hbij.2 w
      exact ⟨u', by rw [hJ_apply (c x) hu u', hu', hw]; rfl⟩
  let adjCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hJadj : ContDiffOn ℝ ∞ (fun u => (J u).adjoint) c.target := adjCLM.contDiff.comp_contDiffOn hJ_smooth
  let G := fun u => (J u).adjoint.comp (J u)
  have hGinv := contDiffOn_ringInverse_comp c.open_target (hJadj.clm_comp hJ_smooth) fun u hu =>
    gram_bijective (J u) (hJ_inj u hu)
  let P_loc := fun u => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
    (J u).comp ((Ring.inverse (G u)).comp (J u).adjoint)
  have hPloc_smooth : ContDiffOn ℝ ∞ P_loc c.target :=
    contDiffOn_const.sub (hJ_smooth.clm_comp (hGinv.clm_comp hJadj))
  have hc_smooth : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c x₀ :=
    (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x₀)).contMDiffAt (c.open_source.mem_nhds hx₀)
  refine ((hPloc_smooth.contMDiffOn.contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx₀))).comp x₀ hc_smooth).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx₀] with x hx
  change normalProj n e x = P_loc (c x)
  rw [normalProj_eq_id_sub, ← hJ_range x hx,
    starProjection_range_eq_gram (J (c x)) (hJ_inj (c x) (c.map_source hx))]

end NormalProjection

/-! ### 3. Smooth manifold structure on `NormalBundle n e` and `NormalOpenDiskBundle n e ε` -/

section NormalBundleManifold

/-- Total space of the normal bundle of `e : M → ℝ^N`: pairs `(x, v)` with `v ∈ (T_x M)ᗮ`. -/
abbrev NormalBundle (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) : Type _ :=
  {p : M × EuclideanSpace ℝ (Fin N) // p.2 ∈ normalSubspace n e p.1}

/-- Bundle projection `NormalBundle n e → M`, `(x, v) ↦ x`. -/
def normalBundleProj (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N))
    (p : NormalBundle n e) : M := p.1.1

/-- Zero section `M → NormalBundle n e`, `x ↦ (x, 0)`. -/
def normalZeroSection (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    NormalBundle n e := ⟨(x, 0), Submodule.zero_mem _⟩

/-- Normal exponential map `NormalBundle n e → ℝ^N`, `(x, v) ↦ e x + v`. -/
def normalExp (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N))
    (p : NormalBundle n e) : EuclideanSpace ℝ (Fin N) := e p.1.1 + p.1.2

/-- Local trivialization data for `NormalBundle n e` around `x₀ : M`. -/
structure NormalTrivData (n N : ℕ) (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (x₀ : M) where
  cM : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
  hcM : cM ∈ atlas (EuclideanSpace ℝ (Fin n)) M
  hx₀ : x₀ ∈ cM.source
  B : EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin N)
  σ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - n))
  hB_mem : ∀ w, B w ∈ normalSubspace n e x₀
  hB_inj : Injective B
  hσB : σ.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (N - n)))
  W : Set M
  hW_open : IsOpen W
  hx₀W : x₀ ∈ W
  hW_sub : W ⊆ cM.source
  hA_bij : ∀ x ∈ W, Bijective (σ.comp ((normalProj n e x).comp B))

theorem exists_normalTrivData {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) (x₀ : M) :
    Nonempty (NormalTrivData n N hnN e x₀) := by
  let cM := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have hx₀ : x₀ ∈ cM.source := mem_chart_source _ x₀
  let β : EuclideanSpace ℝ (Fin (N - n)) ≃ₗ[ℝ] normalSubspace n e x₀ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, finrank_normalSubspace (himm x₀)])
  let B : EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (normalSubspace n e x₀).subtypeL.comp β.toContinuousLinearMap
  let σ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - n)) :=
    β.symm.toContinuousLinearMap.comp (normalSubspace n e x₀).orthogonalProjectionOnto
  have hB_mem : ∀ w, B w ∈ normalSubspace n e x₀ := fun w => (β w).2
  have hσB : σ.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (N - n))) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, σ, B,
      Submodule.subtypeL_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact β.symm_apply_apply w
  let A : M → (EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n))) :=
    fun x => σ.comp ((normalProj n e x).comp B)
  have hA_cont : Continuous (fun x => (A x).det) :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.clm_comp ((contMDiff_normalProj he himm).continuous.clm_comp continuous_const))
  have hx₀_det : (A x₀).det ≠ 0 := by
    have hAx₀ : A x₀ = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun w => by
      simp only [A, ContinuousLinearMap.comp_apply, normalProj_eq_self (hB_mem w)]
      exact DFunLike.congr_fun hσB w
    rw [hAx₀]; simp [ContinuousLinearMap.det]
  exact ⟨⟨cM, chart_mem_atlas _ x₀, hx₀, B, σ, hB_mem, Subtype.val_injective.comp β.injective, hσB,
    cM.source ∩ {x | (A x).det ≠ 0}, cM.open_source.inter (isOpen_ne.preimage hA_cont),
    ⟨hx₀, hx₀_det⟩, inter_subset_left, fun x hx => bijective_of_det_ne_zero hx.2⟩⟩

private lemma normalTriv_fiber_recover {n N : ℕ} {hnN : n ≤ N} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {e : M → EuclideanSpace ℝ (Fin N)}
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) {x₀ : M}
    (D : NormalTrivData n N hnN e x₀) {x : M} (hx : x ∈ D.W) {v : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ normalSubspace n e x) :
    normalProj n e x (D.B (Ring.inverse (D.σ.comp ((normalProj n e x).comp D.B)) (D.σ v))) = v := by
  let τ : EuclideanSpace ℝ (Fin (N - n)) →ₗ[ℝ] normalSubspace n e x :=
    { toFun := fun w => ⟨normalProj n e x (D.B w), normalProj_mem e x (D.B w)⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hτ_inj : Injective τ := fun a b hab => (D.hA_bij x hx).1 (congrArg D.σ (congrArg Subtype.val hab))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - n))) =
      Module.finrank ℝ (normalSubspace n e x) := by
    rw [finrank_euclideanSpace_fin, finrank_normalSubspace (himm x)]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hτ_inj ⟨v, hv⟩
  have hv_eq : v = normalProj n e x (D.B w) := (congrArg Subtype.val hw).symm
  rw [hv_eq]
  have hinv := DFunLike.congr_fun (ringInverse_comp_self (D.hA_bij x hx)) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
  change normalProj n e x (D.B (Ring.inverse (D.σ.comp ((normalProj n e x).comp D.B))
    (D.σ (normalProj n e x (D.B w))))) = _
  rw [hinv]

/-- Explicit smooth chart on `NormalBundle n e` over `D.W`. -/
def normalBundleChart {n N : ℕ} {hnN : n ≤ N} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) {x₀ : M}
    (D : NormalTrivData n N hnN e x₀) :
    OpenPartialHomeomorph (NormalBundle n e) (EuclideanSpace ℝ (Fin N)) where
  toFun p := splitEquiv n N hnN
    (D.cM p.1.1, Ring.inverse (D.σ.comp ((normalProj n e p.1.1).comp D.B)) (D.σ p.1.2))
  invFun y :=
    let uw := (splitEquiv n N hnN).symm y
    let x := D.cM.symm uw.1
    ⟨(x, normalProj n e x (D.B uw.2)), normalProj_mem e x (D.B uw.2)⟩
  source := {p : NormalBundle n e | p.1.1 ∈ D.W}
  target := (splitEquiv n N hnN).symm ⁻¹' ((D.cM.target ∩ D.cM.symm ⁻¹' D.W) ×ˢ Set.univ)
  map_source' p hp := by
    have hsrc : p.1.1 ∈ D.cM.source := D.hW_sub hp
    simp only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_prod, mem_inter_iff,
      mem_univ, and_true, D.cM.map_source hsrc, D.cM.left_inv hsrc, true_and]
    exact hp
  map_target' _ hy := hy.1.2
  left_inv' p hp := by
    have hsrc : p.1.1 ∈ D.cM.source := D.hW_sub hp
    apply Subtype.ext; apply Prod.ext
    · simpa using D.cM.left_inv hsrc
    · simp only [ContinuousLinearEquiv.symm_apply_apply, D.cM.left_inv hsrc]
      exact normalTriv_fiber_recover himm D hp p.2
  right_inv' y hy := by
    have hu : ((splitEquiv n N hnN).symm y).1 ∈ D.cM.target := hy.1.1
    have hinv := DFunLike.congr_fun
      (ringInverse_comp_self (D.hA_bij _ hy.1.2)) ((splitEquiv n N hnN).symm y).2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    dsimp only; rw [D.cM.right_inv hu, hinv, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  open_source := D.hW_open.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := ((D.cM.continuousOn_invFun.isOpen_inter_preimage D.cM.open_target D.hW_open).prod
    isOpen_univ).preimage (splitEquiv n N hnN).symm.continuous
  continuousOn_toFun := by
    have hP := (contMDiff_normalProj he himm).continuous
    let A : M → (EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n))) :=
      fun x => D.σ.comp ((normalProj n e x).comp D.B)
    have hA_cont : Continuous A := continuous_const.clm_comp (hP.clm_comp continuous_const)
    have hAinv_cont : ContinuousOn (fun x => Ring.inverse (A x)) D.W := fun x hx => by
      have h1 : ContinuousAt (Ring.inverse : (_ →L[ℝ] _) → _) (A x) := by
        have hu : (unitOfBijective (A x) (D.hA_bij x hx) : _ →L[ℝ] _) = A x := rfl
        rw [← hu]; exact (contDiffAt_ringInverse ℝ (n := ∞) (unitOfBijective (A x) (D.hA_bij x hx))).continuousAt
      exact (h1.comp hA_cont.continuousAt).continuousWithinAt
    refine (splitEquiv n N hnN).continuous.comp_continuousOn
      ((D.cM.continuousOn_toFun.comp (continuous_fst.comp continuous_subtype_val).continuousOn
        fun _ hp => D.hW_sub hp).prodMk
      ((hAinv_cont.comp (continuous_fst.comp continuous_subtype_val).continuousOn fun _ hp => hp).clm_apply
        (D.σ.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn))
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    have h1 := D.cM.continuousOn_invFun.comp_continuous
      (continuous_fst.comp ((splitEquiv n N hnN).symm.continuous.comp continuous_subtype_val))
      fun y : {y // y ∈ (splitEquiv n N hnN).symm ⁻¹' ((D.cM.target ∩ D.cM.symm ⁻¹' D.W) ×ˢ Set.univ)} => y.2.1.1
    exact h1.prodMk (((contMDiff_normalProj he himm).continuous.comp h1).clm_apply (D.B.continuous.comp
      (continuous_snd.comp ((splitEquiv n N hnN).symm.continuous.comp continuous_subtype_val))))

@[simp] lemma normalBundleChart_apply {n N : ℕ} {hnN : n ≤ N} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) {x₀ : M}
    (D : NormalTrivData n N hnN e x₀) (p : NormalBundle n e) :
    normalBundleChart he himm D p = splitEquiv n N hnN
      (D.cM p.1.1, Ring.inverse (D.σ.comp ((normalProj n e p.1.1).comp D.B)) (D.σ p.1.2)) := rfl

@[simp] lemma normalBundleChart_symm_apply {n N : ℕ} {hnN : n ≤ N} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) {x₀ : M}
    (D : NormalTrivData n N hnN e x₀) (y : EuclideanSpace ℝ (Fin N)) :
    (normalBundleChart he himm D).symm y =
      ⟨(D.cM.symm ((splitEquiv n N hnN).symm y).1,
        normalProj n e (D.cM.symm ((splitEquiv n N hnN).symm y).1)
          (D.B ((splitEquiv n N hnN).symm y).2)), normalProj_mem e _ _⟩ := rfl

/-- Charted space structure on `NormalBundle n e` modelled on `EuclideanSpace ℝ (Fin N)`. -/
@[instance_reducible]
def chartedSpaceNormalBundle {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    ChartedSpace (EuclideanSpace ℝ (Fin N)) (NormalBundle n e) where
  atlas := {c | ∃ (x₀ : M) (D : NormalTrivData n N hnN e x₀), c = normalBundleChart he himm D}
  chartAt p := normalBundleChart he himm (Classical.choice (exists_normalTrivData hnN he himm p.1.1))
  mem_chart_source p := (Classical.choice (exists_normalTrivData hnN he himm p.1.1)).hx₀W
  chart_mem_atlas p := ⟨p.1.1, _, rfl⟩

/-- `NormalBundle n e` is a `C^∞` boundaryless `N`-manifold. -/
theorem isManifold_normalBundle {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    letI := chartedSpaceNormalBundle hnN he himm
    IsManifold (𝓡 N) ∞ (NormalBundle n e) := by
  let _ := chartedSpaceNormalBundle hnN he himm
  refine isManifold_of_contDiffOn (𝓡 N) ∞ (NormalBundle n e) ?_
  rintro _ _ ⟨x₁, D₁, rfl⟩ ⟨x₂, D₂, rfl⟩
  let S := ((normalBundleChart he himm D₁).symm.trans (normalBundleChart he himm D₂)).source
  have hS_open : IsOpen S := ((normalBundleChart he himm D₁).symm.trans
    (normalBundleChart he himm D₂)).open_source
  have htrans : ContDiffOn ℝ ∞ (D₁.cM.symm.trans D₂.cM) (D₁.cM.symm.trans D₂.cM).source := by
    have hcomp := (IsManifold.compatible_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D₁.hcM)
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D₂.hcM)).1
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hcomp
  let fstL := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap
  let sndL := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap
  have h1_smooth : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) => D₂.cM (D₁.cM.symm (fstL y))) S :=
    htrans.comp fstL.contDiff.contDiffOn fun _ hy => ⟨hy.1.1.1, D₂.hW_sub hy.2⟩
  have hP1 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) => normalProj n e (D₁.cM.symm (fstL y))) S :=
    contMDiffOn_iff_contDiffOn.mp (((contMDiff_normalProj he himm).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D₁.hcM))).comp
      fstL.contDiff.contMDiff.contMDiffOn fun _ hy => hy.1.1.1)
  have hA2_inv : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) =>
      Ring.inverse (D₂.σ.comp ((normalProj n e (D₁.cM.symm (fstL y))).comp D₂.B))) S :=
    contDiffOn_ringInverse_comp hS_open (contDiffOn_const.clm_comp (hP1.clm_comp contDiffOn_const))
      fun _ hy => D₂.hA_bij _ hy.2
  have h2_smooth := hA2_inv.clm_apply (D₂.σ.contDiff.comp_contDiffOn
    (hP1.clm_apply (D₁.B.contDiff.comp_contDiffOn sndL.contDiff.contDiffOn)))
  exact ((splitEquiv n N hnN).contDiff.comp_contDiffOn (h1_smooth.prodMk h2_smooth)).congr_mono
    (fun _ _ => rfl) fun y hy => by simpa [S, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hy

/-- The bundle projection `NormalBundle n e → M` is `C^∞` smooth. -/
theorem contMDiff_normalBundleProj {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    letI := chartedSpaceNormalBundle hnN he himm
    ContMDiff (𝓡 N) (𝓡 n) ∞ (normalBundleProj n e) := by
  let _ := chartedSpaceNormalBundle hnN he himm; have _ := isManifold_normalBundle hnN he himm
  intro p; let D := Classical.choice (exists_normalTrivData hnN he himm p.1.1)
  have hmem : normalBundleChart he himm D ∈ atlas (EuclideanSpace ℝ (Fin N)) (NormalBundle n e) := ⟨p.1.1, D, rfl⟩
  have hchart := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 N) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 N) (n := ∞) hmem)).contMDiffAt
    ((normalBundleChart he himm D).open_source.mem_nhds D.hx₀W)
  let fstL := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap
  have hcomp : ContMDiffAt (𝓡 N) (𝓡 n) ∞ (D.cM.symm ∘ fstL) ((normalBundleChart he himm D) p) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)).comp
      fstL.contDiff.contMDiff.contMDiffOn fun _ hy => hy).contMDiffAt
      ((D.cM.open_target.preimage fstL.continuous).mem_nhds (by
        change ((splitEquiv n N hnN).symm ((normalBundleChart he himm D) p)).1 ∈ D.cM.target
        simp [D.cM.map_source D.hx₀]))
  refine (hcomp.comp p hchart).congr_of_eventuallyEq ?_
  filter_upwards [(normalBundleChart he himm D).open_source.mem_nhds D.hx₀W] with q hq
  change q.1.1 = D.cM.symm ((splitEquiv n N hnN).symm ((normalBundleChart he himm D) q)).1
  simp [D.cM.left_inv (D.hW_sub hq)]

/-- The zero section `M → NormalBundle n e` is `C^∞` smooth. -/
theorem contMDiff_normalZeroSection {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    letI := chartedSpaceNormalBundle hnN he himm
    ContMDiff (𝓡 n) (𝓡 N) ∞ (normalZeroSection n e) := by
  let _ := chartedSpaceNormalBundle hnN he himm; have _ := isManifold_normalBundle hnN he himm
  intro x₀; let D := Classical.choice (exists_normalTrivData hnN he himm x₀)
  have hmem : normalBundleChart he himm D ∈ atlas (EuclideanSpace ℝ (Fin N)) (NormalBundle n e) := ⟨x₀, D, rfl⟩
  have hsymm := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 N) (n := ∞) hmem)
  have hcM := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)).contMDiffAt (D.cM.open_source.mem_nhds D.hx₀)
  have hmap : ContMDiff (𝓡 n) (𝓡 N) ∞ (fun u : EuclideanSpace ℝ (Fin n) => splitEquiv n N hnN (u, 0)) :=
    ((splitEquiv n N hnN).contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have htgt : splitEquiv n N hnN (D.cM x₀, 0) ∈ (normalBundleChart he himm D).target := by
    simp only [normalBundleChart, mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_prod,
      mem_inter_iff, mem_univ, and_true, D.cM.map_source D.hx₀, D.cM.left_inv D.hx₀, true_and]
    exact D.hx₀W
  refine ((hsymm.contMDiffAt ((normalBundleChart he himm D).open_target.mem_nhds htgt)).comp x₀
    ((hmap (D.cM x₀)).comp x₀ hcM)).congr_of_eventuallyEq ?_
  filter_upwards [D.hW_open.mem_nhds D.hx₀W] with x hx
  apply Subtype.ext; apply Prod.ext
  · simp [normalZeroSection, D.cM.left_inv (D.hW_sub hx)]
  · simp [normalZeroSection]

/-- The normal exponential map `NormalBundle n e → ℝ^N`, `(x, v) ↦ e x + v`, is `C^∞` smooth. -/
theorem contMDiff_normalExp {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) :
    letI := chartedSpaceNormalBundle hnN he himm
    ContMDiff (𝓡 N) (𝓡 N) ∞ (normalExp n e) := by
  let _ := chartedSpaceNormalBundle hnN he himm; have _ := isManifold_normalBundle hnN he himm
  intro p; let D := Classical.choice (exists_normalTrivData hnN he himm p.1.1)
  have hmem : normalBundleChart he himm D ∈ atlas (EuclideanSpace ℝ (Fin N)) (NormalBundle n e) := ⟨p.1.1, D, rfl⟩
  have hchart := (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 N) (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 N) (n := ∞) hmem)).contMDiffAt
    ((normalBundleChart he himm D).open_source.mem_nhds D.hx₀W)
  let fstL := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap
  let sndL := D.B.comp ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap)
  have hmem_fst : (normalBundleChart he himm D) p ∈ fstL ⁻¹' D.cM.target := by
    change ((splitEquiv n N hnN).symm ((normalBundleChart he himm D) p)).1 ∈ D.cM.target
    simp [D.cM.map_source D.hx₀]
  have hxmap : ContMDiffAt (𝓡 N) (𝓡 n) ∞ (D.cM.symm ∘ fstL) ((normalBundleChart he himm D) p) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)).comp
      fstL.contDiff.contMDiff.contMDiffOn fun _ hy => hy).contMDiffAt
      ((D.cM.open_target.preimage fstL.continuous).mem_nhds hmem_fst)
  have hloc : ContMDiffAt (𝓡 N) (𝓡 N) ∞ (fun y : EuclideanSpace ℝ (Fin N) =>
      e (D.cM.symm (fstL y)) + normalProj n e (D.cM.symm (fstL y)) (sndL y))
      ((normalBundleChart he himm D) p) :=
    ((contMDiffAt_iff_contDiffAt.mp ((he _).comp _ hxmap)).add
      ((contMDiffAt_iff_contDiffAt.mp (((contMDiff_normalProj he himm) _).comp _ hxmap)).clm_apply
        sndL.contDiff.contDiffAt)).contMDiffAt
  refine (hloc.comp p hchart).congr_of_eventuallyEq ?_
  filter_upwards [(normalBundleChart he himm D).open_source.mem_nhds D.hx₀W] with q hq
  have hleft := (normalBundleChart he himm D).left_inv hq
  change e q.1.1 + q.1.2 = e ((normalBundleChart he himm D).symm ((normalBundleChart he himm D) q)).1.1 +
    ((normalBundleChart he himm D).symm ((normalBundleChart he himm D) q)).1.2
  rw [hleft]

/-- Open `ε`-disk bundle `{(x, v) ∈ NormalBundle n e | ‖v‖ < ε}` as an open subset of
`NormalBundle n e`. -/
def normalOpenDiskSet (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    TopologicalSpace.Opens (NormalBundle n e) :=
  ⟨{p : NormalBundle n e | ‖p.1.2‖ < ε},
    isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)) continuous_const⟩

/-- Type of points in the open `ε`-disk bundle of `e : M → ℝ^N`. -/
abbrev NormalOpenDiskBundle (n : ℕ) {N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (e : M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    Type _ :=
  normalOpenDiskSet n e ε

end NormalBundleManifold

end SymmetryPhysics.Topology.GeometricBordism.Tubular
