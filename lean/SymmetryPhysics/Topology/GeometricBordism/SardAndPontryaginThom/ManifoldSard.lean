/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.RegularValueSubmanifold
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardTheorem

/-!
# Sard's Theorem on Smooth Manifolds

This file lifts finite-dimensional Sard's theorem (`SardTheorem.lean`) to `C^∞` maps between
boundaryless Mathlib manifolds and combines it with the manifold regular-value submanifold
theorem (`RegularValueSubmanifold.lean`):
1. `HasMeasureZeroInManifold k S`: chart-wise `k`-dimensional Lebesgue measure zero in a manifold.
2. `manifoldCriticalSet m k f`: critical points where `mfderiv (𝓡 m) (𝓡 k) f x` fails to be
   surjective.
3. `manifold_sard_criticalValues_measure_zero`: for any `C^∞` map `f : M → N` with
   `[SecondCountableTopology M]`, the critical values of `f` have measure zero in `N`.
4. `dense_setOf_isManifoldRegularValue`: regular values of `f : M → N` are dense in `N`.
5. `exists_regularValue_submanifold`: combining Manifold Sard and the regular-value submanifold
   theorem for `k ≤ m` and `[Nonempty N]`, plus concrete sanity checks on `S^n` and `ℝℙ^n`.
-/

noncomputable section

open Set Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism.Transversality

section ManifoldSard

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A subset `S ⊆ N` of a smooth `k`-manifold has measure zero if its image in every chart
`e ∈ atlas (EuclideanSpace ℝ (Fin k)) N` has `k`-dimensional Lebesgue measure zero. -/
def HasMeasureZeroInManifold (k : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    (S : Set N) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin k)) N, volume (e '' (S ∩ e.source)) = 0

/-- The set of critical points of `f : M → N`, where `mfderiv (𝓡 m) (𝓡 k) f x` fails to be
surjective. -/
def manifoldCriticalSet (m k : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    (f : M → N) : Set M :=
  {x : M | ¬ Surjective (mfderiv (𝓡 m) (𝓡 k) f x)}

theorem isManifoldRegularValue_iff_not_mem_image (m k : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    (f : M → N) (y : N) :
    IsManifoldRegularValue m k f y ↔ y ∉ f '' manifoldCriticalSet m k f := by
  refine ⟨fun h ⟨x, hc, hfx⟩ => hc (h x hfx), fun hy x hfx => ?_⟩
  by_contra hns; exact hy ⟨x, hns, hfx⟩

/-- A subset of measure zero in a manifold has dense complement. -/
theorem HasMeasureZeroInManifold.dense_compl {k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {S : Set N}
    (hS : HasMeasureZeroInManifold k S) : Dense Sᶜ := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨y, hyW⟩ := hWne
  let e := chartAt (EuclideanSpace ℝ (Fin k)) y
  have hye : y ∈ e.source := mem_chart_source _ y
  let U : Set (EuclideanSpace ℝ (Fin k)) := e.target ∩ e.symm ⁻¹' (W ∩ e.source)
  have hU_open : IsOpen U :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hW.inter e.open_source)
  have hU_ne : U.Nonempty :=
    ⟨e y, e.map_source hye, by simp only [mem_preimage, e.left_inv hye]; exact ⟨hyW, hye⟩⟩
  have hU_eq : U = e '' (W ∩ e.source) := by
    ext v; constructor
    · rintro ⟨hv_tgt, hvW, _⟩
      exact ⟨e.symm v, ⟨hvW, e.map_target hv_tgt⟩, e.right_inv hv_tgt⟩
    · rintro ⟨z, ⟨hzW, hze⟩, rfl⟩
      exact ⟨e.map_source hze, by simp only [mem_preimage, e.left_inv hze]; exact ⟨hzW, hze⟩⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hW_sub : W ⊆ S := fun z hzW => by
    by_contra hzS
    have : z ∈ W ∩ Sᶜ := ⟨hzW, hzS⟩
    rw [hemp] at this; exact this
  have hpos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hzero : volume U = 0 := by
    rw [hU_eq]
    exact measure_mono_null (image_mono (inter_subset_inter_left _ hW_sub))
      (hS e (chart_mem_atlas _ y))
  exact hpos.ne' hzero

/-- **Manifold Sard's theorem**: for any `C^∞` map `f : M → N` between boundaryless manifolds with
`[SecondCountableTopology M]`, the set of critical values of `f` has measure zero in `N`. -/
theorem manifold_sard_criticalValues_measure_zero {m k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) :
    HasMeasureZeroInManifold k (f '' manifoldCriticalSet m k f) := by
  intro eN heN
  let Dom : Set M := f ⁻¹' eN.source
  let V : Dom → Set M := fun x => (chartAt (EuclideanSpace ℝ (Fin m)) x.1).source ∩ Dom
  have hV_open : ∀ x : Dom, IsOpen (V x) := fun x =>
    (chartAt (EuclideanSpace ℝ (Fin m)) x.1).open_source.inter
      (eN.open_source.preimage hf.continuous)
  obtain ⟨t, ht_count, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hcover : eN '' ((f '' manifoldCriticalSet m k f) ∩ eN.source) ⊆
      ⋃ x ∈ t, eN '' (f '' (manifoldCriticalSet m k f ∩ V x)) := by
    rintro _ ⟨_, ⟨⟨z, hzc, rfl⟩, hzeN⟩, rfl⟩
    have hzU : z ∈ ⋃ x : Dom, V x :=
      mem_iUnion.mpr ⟨⟨z, hzeN⟩, mem_chart_source _ z, hzeN⟩
    rw [← ht_eq] at hzU
    rcases mem_iUnion₂.mp hzU with ⟨x, hxt, hzVx⟩
    exact mem_biUnion hxt ⟨f z, ⟨z, ⟨hzc, hzVx⟩, rfl⟩, rfl⟩
  refine measure_mono_null hcover ?_
  refine (measure_biUnion_null_iff ht_count).mpr fun x _ => ?_
  let cM := chartAt (EuclideanSpace ℝ (Fin m)) x.1
  let U : Set (EuclideanSpace ℝ (Fin m)) := cM.target ∩ cM.symm ⁻¹' V x
  have hU_open : IsOpen U :=
    cM.continuousOn_invFun.isOpen_inter_preimage cM.open_target (hV_open x)
  let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) := eN ∘ f ∘ cM.symm
  have hg_smooth : ContDiffOn ℝ ∞ g U := by
    have hcm_symm : ContMDiffOn (𝓡 m) (𝓡 m) ∞ cM.symm cM.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x.1)
    have hen_to : ContMDiffOn (𝓡 k) (𝓡 k) ∞ eN eN.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 k) (n := ∞) heN)
    exact contMDiffOn_iff_contDiffOn.mp
      (hen_to.comp (hf.comp_contMDiffOn (hcm_symm.mono inter_subset_left)) fun _ hz => hz.2.2)
  have hsub : eN '' (f '' (manifoldCriticalSet m k f ∩ V x)) ⊆ g '' criticalSetOn g U := by
    rintro _ ⟨_, ⟨z, ⟨hzcrit, hzVx⟩, rfl⟩, rfl⟩
    have hzcM : z ∈ cM.source := hzVx.1
    have hzeN : f z ∈ eN.source := hzVx.2
    have hczU : cM z ∈ U := ⟨cM.map_source hzcM, by simp only [mem_preimage, cM.left_inv hzcM]; exact hzVx⟩
    refine ⟨cM z, ⟨hczU, fun hsurj_g => hzcrit ?_⟩, by simp [g, cM.left_inv hzcM]⟩
    have hmd_f : MDifferentiableAt (𝓡 m) (𝓡 k) f z := (hf z).mdifferentiableAt (by simp)
    have hmd_eN : MDifferentiableAt (𝓡 k) (𝓡 k) eN (f z) :=
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 k) (n := ∞)
        (IsManifold.subset_maximalAtlas (I := 𝓡 k) (n := ∞) heN)).contMDiffAt
        (eN.open_source.mem_nhds hzeN)).mdifferentiableAt (by simp)
    have hmd_eN_symm : MDifferentiableAt (𝓡 k) (𝓡 k) eN.symm (eN (f z)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 k) (n := ∞)
        (IsManifold.subset_maximalAtlas (I := 𝓡 k) (n := ∞) heN)).contMDiffAt
        (eN.open_target.mem_nhds (eN.map_source hzeN))).mdifferentiableAt (by simp)
    have hmd_cM_symm : MDifferentiableAt (𝓡 m) (𝓡 m) cM.symm (cM z) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) (n := ∞) x.1)).contMDiffAt
        (cM.open_target.mem_nhds (cM.map_source hzcM))).mdifferentiableAt (by simp)
    have hcomp_g : ∀ v : EuclideanSpace ℝ (Fin m),
        fderiv ℝ g (cM z) v =
          mfderiv (𝓡 k) (𝓡 k) eN (f z)
            (mfderiv (𝓡 m) (𝓡 k) f z (mfderiv (𝓡 m) (𝓡 m) cM.symm (cM z) v)) := by
      have h1 : MDifferentiableAt (𝓡 m) (𝓡 k) (f ∘ cM.symm) (cM z) := by
        rw [show z = cM.symm (cM z) from (cM.left_inv hzcM).symm] at hmd_f
        exact hmd_f.comp (cM z) hmd_cM_symm
      have h2 := mfderiv_comp (cM z) (by simpa [cM.left_inv hzcM] using hmd_eN) h1
      have h3 := mfderiv_comp (cM z) (by simpa [cM.left_inv hzcM] using hmd_f) hmd_cM_symm
      have hsub_z : ∀ {z₁ : M} (h : z₁ = z) (w : EuclideanSpace ℝ (Fin m)),
          mfderiv (𝓡 k) (𝓡 k) eN (f z₁) (mfderiv (𝓡 m) (𝓡 k) f z₁ w) =
          mfderiv (𝓡 k) (𝓡 k) eN (f z) (mfderiv (𝓡 m) (𝓡 k) f z w) := by
        rintro _ rfl _; rfl
      intro v
      rw [← mfderiv_eq_fderiv (𝕜 := ℝ)]
      have hval := DFunLike.congr_fun h2 v
      have hval3 := DFunLike.congr_fun h3 v
      refine (hval.trans ?_).trans (hsub_z (cM.left_inv hzcM) _)
      exact congrArg (mfderiv (𝓡 k) (𝓡 k) eN (f (cM.symm (cM z)))) hval3
    have heN_inv : (mfderiv (𝓡 k) (𝓡 k) eN.symm (eN (f z))).comp (mfderiv (𝓡 k) (𝓡 k) eN (f z)) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 k) (f z)) := by
      have heq : eN.symm ∘ eN =ᶠ[𝓝 (f z)] id :=
        Filter.eventuallyEq_of_mem (eN.open_source.mem_nhds hzeN) fun w hw => eN.left_inv hw
      have h1 := mfderiv_comp (f z) hmd_eN_symm hmd_eN
      rw [heq.mfderiv_eq, mfderiv_id] at h1
      exact h1.symm
    have heN_inj : Injective (mfderiv (𝓡 k) (𝓡 k) eN (f z)) := fun v₁ v₂ hv => by
      have := congrArg (mfderiv (𝓡 k) (𝓡 k) eN.symm (eN (f z))) hv
      have h1 := congrArg (fun L : TangentSpace (𝓡 k) (f z) →L[ℝ] TangentSpace (𝓡 k) (f z) =>
        L v₁) heN_inv
      have h2 := congrArg (fun L : TangentSpace (𝓡 k) (f z) →L[ℝ] TangentSpace (𝓡 k) (f z) =>
        L v₂) heN_inv
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (this.trans h2)
    intro w
    obtain ⟨v, hv⟩ := hsurj_g (mfderiv (𝓡 k) (𝓡 k) eN (f z) w)
    rw [hcomp_g v] at hv
    exact ⟨mfderiv (𝓡 m) (𝓡 m) cM.symm (cM z) v, heN_inj hv⟩
  exact measure_mono_null hsub (sard_criticalValues_measure_zero hU_open hg_smooth)

/-- **Density of regular values on manifolds**: for any `C^∞` map `f : M → N` between boundaryless
manifolds with `[SecondCountableTopology M]`, the set of regular values of `f` is dense in `N`. -/
theorem dense_setOf_isManifoldRegularValue {m k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) :
    Dense {y : N | IsManifoldRegularValue m k f y} := by
  have heq : {y : N | IsManifoldRegularValue m k f y} = (f '' manifoldCriticalSet m k f)ᶜ := by
    ext y; exact isManifoldRegularValue_iff_not_mem_image m k f y
  rw [heq]
  exact (manifold_sard_criticalValues_measure_zero hf).dense_compl

/-- Combining Manifold Sard and the regular-value submanifold theorem: any `C^∞` map `f : M → N`
with `k ≤ m`, `[SecondCountableTopology M]`, and `[Nonempty N]` admits a regular value `y : N`
whose preimage is a smooth boundaryless `(m - k)`-manifold. -/
theorem exists_regularValue_submanifold {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N] [Nonempty N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) :
    ∃ (y : N) (hreg : IsManifoldRegularValue m k f y),
      letI := chartedSpaceManifoldRegularLevelSet hkm hf hreg
      IsManifold (𝓡 (m - k)) ∞ (ManifoldRegularLevelSet f y) := by
  obtain ⟨y, hy⟩ := (dense_setOf_isManifoldRegularValue hf).nonempty
  exact ⟨y, hy, isManifold_manifoldRegularLevelSet hkm hf hy⟩

/-! ### Concrete sanity check -/

open Generators

/-- Sanity check: `rpProj n : S^n → ℝℙ^n` satisfies Manifold Sard, so its regular values are dense
in `ℝℙ^n`. -/
theorem rpProj_dense_regularValues (n : ℕ) :
    Dense {y : RealProjManifold n | IsManifoldRegularValue n n (rpProj n) y} :=
  dense_setOf_isManifoldRegularValue (contMDiff_rpProj n)

end ManifoldSard

end SymmetryPhysics.Topology.GeometricBordism.Transversality
