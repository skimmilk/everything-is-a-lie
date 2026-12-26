/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Homotopy.Basic
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.WhitneyTubular

/-!
# Diagonal Tubular Neighborhood Map `U_δ ≃ₜ W ⊆ TM`

For any compact Hausdorff `C^∞` `d`-manifold `M`, this module constructs a tubular neighborhood
homeomorphism between an open neighborhood `U ⊆ M × M` of the diagonal `Δ(M)` and an open
neighborhood `W ⊆ TM` of the zero section of the tangent bundle `TangentSpace (𝓡 d)`:

1. Using `WhitneyTubular.exists_whitney_tubularNeighborhood`, embed `M` smoothly as a closed
   submanifold `e : M → ℝ^N` (`d ≤ N`) with smooth tubular neighborhood `T`.
2. Define the global map `diagTangMap : M × M → TM` sending `(x, y)` to the unique tangent vector
   `v ∈ T_x M` whose pushforward `de_x(v)` equals the orthogonal projection of `e(y) - e(x)` onto
   `T_x M ⊆ ℝ^N`.
3. Verify that in any manifold chart `c` around `x₀`, `diagTangMap` is `C^∞` with invertible
   differential `(h₁, h₂) ↦ (h₁, h₂ - h₁)` at `(c x₀, c x₀)`, hence a local homeomorphism near
   every diagonal point `(x₀, x₀)`.
4. By compactness of `M`, obtain a uniform radius `δ > 0` such that on
   `U = {(x, y) | ‖e y - e x‖ < δ}`, `diagTangMap` restricts to a homeomorphism `↥U ≃ₜ ↥W` onto an
   open neighborhood `W ⊆ TM` of the zero section, preserving the base projection `π ∘ G = p₁`,
   sending `U \ Δ(M)` to `W \ Z₀`, and admitting a straight-line tubular retraction homotopy
   `p₁|_{U} ≃ p₂|_{U}` (`DiagTubularData`).
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace Classical

namespace SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular

open SymmetryPhysics.Topology.GeometricBordism.Tubular

/-- Packaged diagonal tubular neighborhood data for a compact smooth `d`-manifold `M`: an open
neighborhood `U ⊆ M × M` of `Δ(M)`, an open neighborhood `W ⊆ TM` of the zero section, a
homeomorphism `homeo : ↥U ≃ₜ ↥W` commuting with the first projection and preserving non-zero
vectors, and a homotopy between `p₁|_{U}` and `p₂|_{U}`. -/
structure DiagTubularData (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] where
  U : Set (M × M)
  isOpen_U : IsOpen U
  diag_subset_U : ∀ x : M, (x, x) ∈ U
  W : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M)))
  isOpen_W : IsOpen W
  zeroSection_subset_W : ∀ x : M, Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x 0 ∈ W
  homeo : ↥U ≃ₜ ↥W
  homeo_proj : ∀ p : ↥U, (homeo p).1.1 = p.1.1
  homeo_nonzero : ∀ p : ↥U, p.1.1 ≠ p.1.2 ↔ (homeo p).1.2 ≠ 0
  projHomotopy : ContinuousMap.Homotopy
    (⟨fun p : ↥U => p.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(↥U, M))
    (⟨fun p : ↥U => p.1.2, continuous_snd.comp continuous_subtype_val⟩ : C(↥U, M))

section Construction

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

omit [T2Space M] [CompactSpace M] in
private lemma exists_diagTangVec (D : EmbeddedTubularData d M) (x y : M) :
    ∃! v : TangentSpace (𝓡 d) x,
      mfderiv (𝓡 d) (𝓡 D.ambientDim) D.emb x v =
        (tangentSubspace d D.emb x).starProjection (D.emb y - D.emb x) := by
  obtain ⟨v, hv⟩ := Submodule.starProjection_apply_mem (tangentSubspace d D.emb x) (D.emb y - D.emb x)
  exact ⟨v, hv, fun w hw => D.immersion_emb x (hw.trans hv.symm)⟩

/-- Global tangent-projection map `(x, y) ↦ v ∈ T_x M` with `de_x(v) = proj_{T_x M}(e y - e x)`. -/
def diagTangVec (D : EmbeddedTubularData d M) (x y : M) : TangentSpace (𝓡 d) x :=
  Classical.choose (exists_diagTangVec D x y)

omit [T2Space M] [CompactSpace M] in
lemma mfderiv_diagTangVec (D : EmbeddedTubularData d M) (x y : M) :
    mfderiv (𝓡 d) (𝓡 D.ambientDim) D.emb x (diagTangVec D x y) =
      (tangentSubspace d D.emb x).starProjection (D.emb y - D.emb x) :=
  (Classical.choose_spec (exists_diagTangVec D x y)).1

/-- Global map `M × M → TM`, `(x, y) ↦ (x, diagTangVec D x y)`. -/
def diagTangMap (D : EmbeddedTubularData d M) (p : M × M) :
    Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M)) :=
  Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) p.1 (diagTangVec D p.1 p.2)

omit [T2Space M] [CompactSpace M] in
lemma diagTangVec_self (D : EmbeddedTubularData d M) (x : M) : diagTangVec D x x = 0 :=
  D.immersion_emb x (by rw [mfderiv_diagTangVec, sub_self, map_zero, map_zero]; rfl)

omit [T2Space M] [CompactSpace M] in
lemma diagTangVec_eq_zero_iff_of_dist_lt (D : EmbeddedTubularData d M) {x y : M}
    (hlt : ‖D.emb y - D.emb x‖ < D.tubular.radius) :
    diagTangVec D x y = 0 ↔ x = y := by
  constructor
  · intro hv
    have htan : (tangentSubspace d D.emb x).starProjection (D.emb y - D.emb x) = 0 := by
      rw [← mfderiv_diagTangVec, hv, map_zero]; rfl
    have hnorm : D.emb y - D.emb x ∈ normalSubspace d D.emb x := by
      have hsplit := (tangentSubspace d D.emb x).starProjection_add_starProjection_orthogonal (D.emb y - D.emb x)
      rw [htan, zero_add] at hsplit
      rw [← hsplit]; exact Submodule.starProjection_apply_mem _ _
    let p₁ : NormalOpenDiskBundle d D.emb D.tubular.radius := ⟨⟨(x, D.emb y - D.emb x), hnorm⟩, hlt⟩
    let p₂ : NormalOpenDiskBundle d D.emb D.tubular.radius :=
      ⟨normalZeroSection d D.emb y, by change ‖(0 : EuclideanSpace ℝ (Fin D.ambientDim))‖ < D.tubular.radius; simp [D.tubular.radius_pos]⟩
    have hEq : D.tubular.diffeo p₁ = D.tubular.diffeo p₂ := Subtype.ext <| by
      rw [D.tubular.diffeo_val p₁, D.tubular.diffeo_val p₂]
      change D.emb x + (D.emb y - D.emb x) = D.emb y + 0; abel
    have hp := D.tubular.diffeo.injective hEq
    exact congrArg (fun p : NormalOpenDiskBundle d D.emb D.tubular.radius => p.1.1.1) hp
  · rintro rfl; exact diagTangVec_self D x

omit [T2Space M] [CompactSpace M] in
private lemma chart_mfderiv_eq_fderiv_triv (D : EmbeddedTubularData d M) (x₀ : M)
    {x : M} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).source) (v : TangentSpace (𝓡 d) x) :
    mfderiv (𝓡 d) (𝓡 D.ambientDim) D.emb x v =
      fderiv ℝ (D.emb ∘ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).symm)
        (chartAt (EuclideanSpace ℝ (Fin d)) x₀ x)
        ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M)) x₀
          (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x v)).2) := by
  let F := EuclideanSpace ℝ (Fin d)
  let c₀ := chartAt F x₀; let cx := chartAt F x
  have hφ : ContDiffOn ℝ ∞ (D.emb ∘ c₀.symm) c₀.target :=
    contMDiffOn_iff_contDiffOn.mp (D.contMDiff_emb.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 d) x₀)))
  have hφ_diff : DifferentiableAt ℝ (D.emb ∘ c₀.symm) (c₀ x) :=
    (hφ.contDiffAt (c₀.open_target.mem_nhds (c₀.map_source hx))).differentiableAt (by simp)
  have htr_eq : (trivializationAt F (TangentSpace (𝓡 d) (M := M)) x₀
      (Bundle.TotalSpace.mk' F x v)).2 = fderiv ℝ (c₀ ∘ cx.symm) (cx x) v := by
    rw [TangentBundle.trivializationAt_apply]
    have hfun : (⇑(c₀.extend (𝓡 d)) ∘ ⇑(cx.extend (𝓡 d)).symm) = (⇑c₀ ∘ ⇑cx.symm) := by
      funext u; simp [OpenPartialHomeomorph.extend]; rfl
    have hpt : (cx.extend (𝓡 d)) x = cx x := by simp [OpenPartialHomeomorph.extend]
    have hrg : range (𝓡 d) = Set.univ := by simp
    change fderivWithin ℝ (⇑(c₀.extend (𝓡 d)) ∘ ⇑(cx.extend (𝓡 d)).symm) (range (𝓡 d)) ((cx.extend (𝓡 d)) x) v = _
    rw [hfun, hpt, hrg, fderivWithin_univ]
  have hopen : IsOpen (cx.target ∩ cx.symm ⁻¹' c₀.source) :=
    cx.continuousOn_symm.isOpen_inter_preimage cx.open_target c₀.open_source
  have hmem : cx x ∈ cx.target ∩ cx.symm ⁻¹' c₀.source :=
    ⟨mem_chart_target F x, by rw [mem_preimage, cx.left_inv (mem_chart_source F x)]; exact hx⟩
  have htr_diff : DifferentiableAt ℝ (c₀ ∘ cx.symm) (cx x) := by
    have hch : ContDiffOn ℝ ∞ (c₀ ∘ cx.symm) (cx.target ∩ cx.symm ⁻¹' c₀.source) := by
      have hcomp : ContDiffOn ℝ ∞ ((𝓡 d) ∘ (cx.symm.trans c₀) ∘ (𝓡 d).symm)
          ((𝓡 d).symm ⁻¹' (cx.symm.trans c₀).source ∩ range (𝓡 d)) :=
        (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 d))
          (chart_mem_atlas F x) (chart_mem_atlas F x₀)).1
      have hcomp' : ContDiffOn ℝ ∞ (cx.symm.trans c₀) (cx.target ∩ cx.symm ⁻¹' c₀.source) := by
        simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
          preimage_id, Function.comp_id, Function.id_comp, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source] using hcomp
      exact hcomp'.congr fun _ _ => rfl
    exact (hch.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp_eq : D.emb ∘ cx.symm =ᶠ[𝓝 (cx x)] (D.emb ∘ c₀.symm) ∘ (c₀ ∘ cx.symm) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    simp only [Function.comp_apply, c₀.left_inv hu.2]
  have hmf : mfderiv (𝓡 d) (𝓡 D.ambientDim) D.emb x v = fderiv ℝ (D.emb ∘ cx.symm) (cx x) v := by
    have hmd : MDifferentiableAt (𝓡 d) (𝓡 D.ambientDim) D.emb x := (D.contMDiff_emb x).mdifferentiableAt (by simp)
    change (if MDifferentiableAt (𝓡 d) (𝓡 D.ambientDim) D.emb x then
      fderivWithin ℝ (writtenInExtChartAt (𝓡 d) (𝓡 D.ambientDim) x D.emb) (range (𝓡 d)) (extChartAt (𝓡 d) x x) else 0) v = _
    rw [if_pos hmd]
    have hfun : writtenInExtChartAt (𝓡 d) (𝓡 D.ambientDim) x D.emb = D.emb ∘ cx.symm := by
      funext u; simp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, cx]
    have hpt : extChartAt (𝓡 d) x x = cx x := by simp [extChartAt, OpenPartialHomeomorph.extend, cx]
    have hrg : range (𝓡 d) = Set.univ := by simp
    rw [hfun, hpt, hrg, fderivWithin_univ]
  rw [htr_eq, hmf, hcomp_eq.fderiv_eq, fderiv_comp (cx x)
    (by simpa [cx.left_inv (mem_chart_source F x)] using hφ_diff) htr_diff]
  simp only [Function.comp_apply, cx.left_inv (mem_chart_source F x)]; rfl

private def chartTangOp (D : EmbeddedTubularData d M) (x₀ : M)
    (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin D.ambientDim) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let K := fderiv ℝ (D.emb ∘ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).symm) u
  (Ring.inverse (K.adjoint.comp K)).comp K.adjoint

omit [T2Space M] [CompactSpace M] in
private lemma triv_diagTangMap_eq (D : EmbeddedTubularData d M) (x₀ : M)
    {x : M} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).source) (y : M) :
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M)) x₀ (diagTangMap D (x, y))).2 =
      chartTangOp D x₀ (chartAt (EuclideanSpace ℝ (Fin d)) x₀ x) (D.emb y - D.emb x) := by
  let c₀ := chartAt (EuclideanSpace ℝ (Fin d)) x₀
  let K := fderiv ℝ (D.emb ∘ c₀.symm)
  let F := EuclideanSpace ℝ (Fin d)
  let t := trivializationAt F (TangentSpace (𝓡 d) (M := M)) x₀
  have hxb : x ∈ t.baseSet := hx
  have hlin_bij : Function.Bijective (t.linearMapAt ℝ x) := by
    let hcle := t.continuousLinearEquivAt ℝ x hxb
    have hEq : (t.linearMapAt ℝ x : TangentSpace (𝓡 d) x → F) = hcle := by
      funext v; rw [Bundle.Trivialization.linearMapAt_apply, if_pos hxb]
      exact (congrFun (t.continuousLinearEquivAt_apply ℝ x hxb) v).symm
    rw [hEq]; exact hcle.bijective
  have hK_eq : ∀ v : TangentSpace (𝓡 d) x,
      (mfderiv (𝓡 d) (𝓡 D.ambientDim) D.emb x v : EuclideanSpace ℝ (Fin D.ambientDim)) =
      K (c₀ x) (t.linearMapAt ℝ x v) := fun v => by
    rw [Bundle.Trivialization.linearMapAt_apply, if_pos hxb]; exact chart_mfderiv_eq_fderiv_triv D x₀ hx v
  have hK_inj : Injective (K (c₀ x)) := fun w₁ w₂ hw => by
    obtain ⟨v₁, rfl⟩ := hlin_bij.2 w₁; obtain ⟨v₂, rfl⟩ := hlin_bij.2 w₂
    rw [← hK_eq v₁, ← hK_eq v₂] at hw; rw [D.immersion_emb x hw]
  have hK_range : LinearMap.range (K (c₀ x)).toLinearMap = tangentSubspace d D.emb x := by
    ext z; simp only [tangentSubspace, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨w, hw⟩ => let ⟨v, hv⟩ := hlin_bij.2 w; ⟨v, (hK_eq v).trans (hv ▸ hw)⟩,
      fun ⟨v, hv⟩ => ⟨t.linearMapAt ℝ x v, (hK_eq v).symm.trans hv⟩⟩
  have hproj_eq : (tangentSubspace d D.emb x).starProjection (D.emb y - D.emb x) =
      (LinearMap.range (K (c₀ x)).toLinearMap).starProjection (D.emb y - D.emb x) := by
    have aux : ∀ {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin D.ambientDim))} (h : S₁ = S₂)
        (z : EuclideanSpace ℝ (Fin D.ambientDim)), S₂.starProjection z = S₁.starProjection z := by
      rintro _ _ rfl _; rfl
    exact aux hK_range (D.emb y - D.emb x)
  apply hK_inj
  have hL : K (c₀ x) (t (diagTangMap D (x, y))).2 = (tangentSubspace d D.emb x).starProjection (D.emb y - D.emb x) := by
    dsimp only [diagTangMap, t, K, c₀]
    rw [← chart_mfderiv_eq_fderiv_triv D x₀ hx (diagTangVec D x y), mfderiv_diagTangVec]
  rw [hL, hproj_eq, starProjection_range_eq_gram (K (c₀ x)) hK_inj]; rfl

omit [T2Space M] [CompactSpace M] in
private lemma fderiv_chart_inj (D : EmbeddedTubularData d M) (x₀ : M) :
    ∀ u ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).target,
      Injective (fderiv ℝ (D.emb ∘ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).symm) u) := fun u hu => by
  let F := EuclideanSpace ℝ (Fin d); let c₀ := chartAt F x₀
  let x := c₀.symm u; have hx : x ∈ c₀.source := c₀.map_target hu; have hcx : c₀ x = u := c₀.right_inv hu
  let t := trivializationAt F (TangentSpace (𝓡 d) (M := M)) x₀
  have hxb : x ∈ t.baseSet := hx
  have hlin_bij : Function.Bijective (t.linearMapAt ℝ x) := by
    let hcle := t.continuousLinearEquivAt ℝ x hxb
    have hEq : (t.linearMapAt ℝ x : TangentSpace (𝓡 d) x → F) = hcle := by
      funext v; rw [Bundle.Trivialization.linearMapAt_apply, if_pos hxb]; exact (congrFun (t.continuousLinearEquivAt_apply ℝ x hxb) v).symm
    rw [hEq]; exact hcle.bijective
  intro w₁ w₂ hw
  obtain ⟨v₁, rfl⟩ := hlin_bij.2 w₁; obtain ⟨v₂, rfl⟩ := hlin_bij.2 w₂
  have h1 := chart_mfderiv_eq_fderiv_triv D x₀ hx v₁; have h2 := chart_mfderiv_eq_fderiv_triv D x₀ hx v₂
  rw [hcx] at h1 h2
  have hv1 : (t (Bundle.TotalSpace.mk' F x v₁)).2 = t.linearMapAt ℝ x v₁ := by rw [Bundle.Trivialization.linearMapAt_apply, if_pos hxb]
  have hv2 : (t (Bundle.TotalSpace.mk' F x v₂)).2 = t.linearMapAt ℝ x v₂ := by rw [Bundle.Trivialization.linearMapAt_apply, if_pos hxb]
  rw [hv1] at h1; rw [hv2] at h2; rw [D.immersion_emb x (h1.trans (hw.trans h2.symm))]

omit [T2Space M] [CompactSpace M] in
private lemma contDiffOn_chartTangOp (D : EmbeddedTubularData d M) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartTangOp D x₀) (chartAt (EuclideanSpace ℝ (Fin d)) x₀).target := by
  let F := EuclideanSpace ℝ (Fin d); let c₀ := chartAt F x₀
  have hφ : ContDiffOn ℝ ∞ (D.emb ∘ c₀.symm) c₀.target :=
    contMDiffOn_iff_contDiffOn.mp (D.contMDiff_emb.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 d) x₀)))
  let K := fderiv ℝ (D.emb ∘ c₀.symm)
  have hK_smooth : ContDiffOn ℝ ∞ K c₀.target := hφ.fderiv_of_isOpen (m := ∞) c₀.open_target (by simp)
  let adjCLM : (F →L[ℝ] EuclideanSpace ℝ (Fin D.ambientDim)) →L[ℝ]
      (EuclideanSpace ℝ (Fin D.ambientDim) →L[ℝ] F) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hKadj : ContDiffOn ℝ ∞ (fun u => (K u).adjoint) c₀.target := adjCLM.contDiff.comp_contDiffOn hK_smooth
  have hGinv : ContDiffOn ℝ ∞ (fun u => Ring.inverse ((K u).adjoint.comp (K u))) c₀.target :=
    contDiffOn_ringInverse_comp c₀.open_target (hKadj.clm_comp hK_smooth) fun u hu => gram_bijective (K u) (fderiv_chart_inj D x₀ u hu)
  exact hGinv.clm_comp hKadj

omit [T2Space M] [CompactSpace M] in
private lemma continuous_diagTangMap (D : EmbeddedTubularData d M) : Continuous (diagTangMap D) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, y₀⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst, ?_⟩
  let c₀ := chartAt (EuclideanSpace ℝ (Fin d)) x₀
  have hx₀ : x₀ ∈ c₀.source := mem_chart_source (EuclideanSpace ℝ (Fin d)) x₀
  have hOp_cont : ContinuousAt (chartTangOp D x₀) (c₀ x₀) :=
    ((contDiffOn_chartTangOp D x₀).contDiffAt (c₀.open_target.mem_nhds (c₀.map_source hx₀))).continuousAt
  have hc₀_cont : ContinuousAt (fun p : M × M => c₀ p.1) (x₀, y₀) :=
    (c₀.continuousAt hx₀).comp continuousAt_fst
  have hdiff_cont : ContinuousAt (fun p : M × M => D.emb p.2 - D.emb p.1) (x₀, y₀) :=
    (D.contMDiff_emb.continuous.continuousAt.comp continuousAt_snd).sub
      (D.contMDiff_emb.continuous.continuousAt.comp continuousAt_fst)
  have hOp1 : ContinuousAt (fun p : M × M => chartTangOp D x₀ (c₀ p.1)) (x₀, y₀) :=
    ContinuousAt.comp (f := fun p : M × M => c₀ p.1) (g := chartTangOp D x₀) hOp_cont hc₀_cont
  have hcont : ContinuousAt (fun p : M × M => chartTangOp D x₀ (c₀ p.1) (D.emb p.2 - D.emb p.1)) (x₀, y₀) :=
    ContinuousAt.clm_apply hOp1 hdiff_cont
  refine hcont.congr ?_
  filter_upwards [(c₀.open_source.preimage continuous_fst).mem_nhds hx₀] with ⟨x, y⟩ hx
  exact (triv_diagTangMap_eq D x₀ hx y).symm

set_option maxHeartbeats 400000 in
omit [T2Space M] [CompactSpace M] in
/-- Near every diagonal point `(x₀, x₀)`, `diagTangMap D` restricts to an injective open map on a
product neighborhood `V × V`. -/
private lemma exists_local_open_inj_diagTangMap (D : EmbeddedTubularData d M) (x₀ : M) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧
      InjOn (diagTangMap D) (V ×ˢ V) ∧
      ∀ S : Set (M × M), IsOpen S → S ⊆ V ×ˢ V → IsOpen (diagTangMap D '' S) := by
  let F := EuclideanSpace ℝ (Fin d)
  let c₀ := chartAt F x₀
  have hx₀ : x₀ ∈ c₀.source := mem_chart_source F x₀
  let u₀ : F := c₀ x₀
  let φ := D.emb ∘ c₀.symm
  have hφ : ContDiffOn ℝ ∞ φ c₀.target :=
    contMDiffOn_iff_contDiffOn.mp (D.contMDiff_emb.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 d) x₀)))
  let K := fderiv ℝ φ
  let Op := chartTangOp D x₀
  have hOp_smooth : ContDiffOn ℝ ∞ Op c₀.target := contDiffOn_chartTangOp D x₀
  let Φ : F × F → F × F := fun p => (p.1, Op p.1 (φ p.2 - φ p.1))
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ (c₀.target ×ˢ c₀.target) :=
    contDiffOn_fst.prodMk ((hOp_smooth.comp contDiffOn_fst fun _ h => h.1).clm_apply
      ((hφ.comp contDiffOn_snd fun _ h => h.2).sub (hφ.comp contDiffOn_fst fun _ h => h.1)))
  have hu₀ : u₀ ∈ c₀.target := c₀.map_source hx₀
  have hΦAt : ContDiffAt ℝ ∞ Φ (u₀, u₀) := hΦ_smooth.contDiffAt ((c₀.open_target.prod c₀.open_target).mem_nhds ⟨hu₀, hu₀⟩)
  let A : (F × F) ≃L[ℝ] (F × F) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (p.1, p.2 - p.1), invFun := fun q => (q.1, q.1 + q.2)
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Prod.ext rfl (by change (b₁ + b₂) - (a₁ + a₂) = (b₁ - a₁) + (b₂ - a₂); abel)
        map_smul' := fun _ _ => Prod.ext rfl (by simp [smul_sub])
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by simp)
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by simp) }
  have hA : HasFDerivAt Φ (A : (F × F) →L[ℝ] (F × F)) (u₀, u₀) := by
    have hOp_diff : DifferentiableAt ℝ (fun p : F × F => Op p.1) (u₀, u₀) :=
      DifferentiableAt.comp (f := Prod.fst) (g := Op) (u₀, u₀)
        ((hOp_smooth.contDiffAt (c₀.open_target.mem_nhds hu₀)).differentiableAt (by simp)) differentiableAt_fst
    have hφ_fd : HasFDerivAt φ (K u₀) u₀ := ((hφ.contDiffAt (c₀.open_target.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
    have hsub_fd : HasFDerivAt (fun p : F × F => φ p.2 - φ p.1)
        ((K u₀).comp (ContinuousLinearMap.snd ℝ F F) - (K u₀).comp (ContinuousLinearMap.fst ℝ F F)) (u₀, u₀) :=
      (HasFDerivAt.comp (f := Prod.snd) (g := φ) (u₀, u₀) hφ_fd hasFDerivAt_snd).sub
        (HasFDerivAt.comp (f := Prod.fst) (g := φ) (u₀, u₀) hφ_fd hasFDerivAt_fst)
    have h2 := hOp_diff.hasFDerivAt.clm_apply hsub_fd
    have hderiv_eq : (Op u₀).comp ((K u₀).comp (ContinuousLinearMap.snd ℝ F F) - (K u₀).comp (ContinuousLinearMap.fst ℝ F F)) +
        (fderiv ℝ (fun p : F × F => Op p.1) (u₀, u₀)).flip (φ u₀ - φ u₀) =
        ContinuousLinearMap.snd ℝ F F - ContinuousLinearMap.fst ℝ F F := by
      refine ContinuousLinearMap.ext fun ⟨h₁, h₂⟩ => ?_
      have hinv := DFunLike.congr_fun (ringInverse_comp_self (gram_bijective (K u₀) (fderiv_chart_inj D x₀ u₀ hu₀))) (h₂ - h₁)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
      change Op u₀ (K u₀ h₂ - K u₀ h₁) +
        (fderiv ℝ (fun p : F × F => Op p.1) (u₀, u₀) (h₁, h₂)) (φ u₀ - φ u₀) = h₂ - h₁
      rw [sub_self, map_zero, add_zero]
      change Ring.inverse ((K u₀).adjoint.comp (K u₀)) ((K u₀).adjoint (K u₀ h₂ - K u₀ h₁)) = h₂ - h₁
      rw [← map_sub, hinv]
    have h2' : HasFDerivAt (fun p : F × F => Op p.1 (φ p.2 - φ p.1))
        (ContinuousLinearMap.snd ℝ F F - ContinuousLinearMap.fst ℝ F F) (u₀, u₀) := by
      rw [← hderiv_eq]; exact h2
    exact (hasFDerivAt_fst).prodMk h2'
  let ψ := hΦAt.toOpenPartialHomeomorph Φ hA (by simp)
  have hmemψ : (u₀, u₀) ∈ ψ.source := hΦAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hsub_open : IsOpen (ψ.source ∩ (c₀.target ×ˢ c₀.target)) := ψ.open_source.inter (c₀.open_target.prod c₀.open_target)
  obtain ⟨W₁, W₂, hW₁, hW₂, hu₁, hu₂, hWsub⟩ := isOpen_prod_iff.mp hsub_open u₀ u₀ ⟨hmemψ, hu₀, hu₀⟩
  let W : Set F := W₁ ∩ W₂
  have hW_open : IsOpen W := hW₁.inter hW₂
  have hW_sub : W ×ˢ W ⊆ ψ.source ∩ (c₀.target ×ˢ c₀.target) := fun ⟨a, b⟩ ⟨ha, hb⟩ => hWsub ⟨ha.1, hb.2⟩
  let V : Set M := c₀.source ∩ c₀ ⁻¹' W
  have hV_open : IsOpen V := c₀.continuousOn.isOpen_inter_preimage c₀.open_source hW_open
  have hx₀V : x₀ ∈ V := ⟨hx₀, hu₁, hu₂⟩
  let cTM := chartAt (ModelProd F F) (diagTangMap D (x₀, x₀))
  have hcTM_apply : ∀ p ∈ V ×ˢ V, cTM (diagTangMap D p) = Φ (c₀ p.1, c₀ p.2) := fun ⟨x, y⟩ ⟨hx, hy⟩ => by
    change (c₀ x, (trivializationAt F (TangentSpace (𝓡 d) (M := M)) x₀ (diagTangMap D (x, y))).2) = _
    rw [triv_diagTangMap_eq D x₀ hx.1 y]
    refine Prod.ext rfl ?_
    change chartTangOp D x₀ (c₀ x) (D.emb y - D.emb x) = Op (c₀ x) (D.emb (c₀.symm (c₀ y)) - D.emb (c₀.symm (c₀ x)))
    rw [c₀.left_inv hx.1, c₀.left_inv hy.1]
  have hcTM_src : ∀ p ∈ V ×ˢ V, diagTangMap D p ∈ cTM.source := fun p hp => by
    rw [TangentBundle.mem_chart_source_iff]; exact hp.1.1
  refine ⟨V, hV_open, hx₀V, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hψ1 : (c₀ p₁.1, c₀ p₁.2) ∈ ψ.source := (hW_sub (show (c₀ p₁.1, c₀ p₁.2) ∈ W ×ˢ W from ⟨hp₁.1.2, hp₁.2.2⟩)).1
    have hψ2 : (c₀ p₂.1, c₀ p₂.2) ∈ ψ.source := (hW_sub (show (c₀ p₂.1, c₀ p₂.2) ∈ W ×ˢ W from ⟨hp₂.1.2, hp₂.2.2⟩)).1
    have hΦeq : Φ (c₀ p₁.1, c₀ p₁.2) = Φ (c₀ p₂.1, c₀ p₂.2) := by
      rw [← hcTM_apply p₁ hp₁, ← hcTM_apply p₂ hp₂, hEq]
    have hpair : (c₀ p₁.1, c₀ p₁.2) = (c₀ p₂.1, c₀ p₂.2) :=
      ψ.injOn hψ1 hψ2 (by simpa [ψ, ContDiffAt.toOpenPartialHomeomorph_coe] using hΦeq)
    exact Prod.ext (c₀.injOn hp₁.1.1 hp₂.1.1 (congrArg Prod.fst hpair))
      (c₀.injOn hp₁.2.1 hp₂.2.1 (congrArg Prod.snd hpair))
  · intro S hS hSV
    let S' : Set (F × F) := (c₀.prod c₀) '' S
    have hS'_open : IsOpen S' := (c₀.prod c₀).isOpen_image_of_subset_source hS fun p hp => ⟨(hSV hp).1.1, (hSV hp).2.1⟩
    have hS'_sub : S' ⊆ ψ.source := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hW_sub (show (c₀ p.1, c₀ p.2) ∈ W ×ˢ W from ⟨(hSV hp).1.2, (hSV hp).2.2⟩)).1
    have hψS'_open : IsOpen (ψ '' S') := ψ.isOpen_image_of_subset_source hS'_open hS'_sub
    have hψS'_sub : ψ '' S' ⊆ cTM.target := by
      rintro _ ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      have hEq' : ψ ((c₀.prod c₀) p) = cTM (diagTangMap D p) := by
        change Φ (c₀ p.1, c₀ p.2) = cTM (diagTangMap D p); exact (hcTM_apply p (hSV hp)).symm
      rw [hEq']; exact cTM.map_source (hcTM_src p (hSV hp))
    have hEq_im : diagTangMap D '' S = cTM.symm '' (ψ '' S') := by
      ext z; simp only [Set.mem_image]; constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨cTM (diagTangMap D p), ⟨(c₀ p.1, c₀ p.2), ⟨p, hp, rfl⟩, by rw [hcTM_apply p (hSV hp)]; rfl⟩,
          cTM.left_inv (hcTM_src p (hSV hp))⟩
      · rintro ⟨w, ⟨q, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        exact ⟨p, hp, by
          have hEq' : ψ ((c₀.prod c₀) p) = cTM (diagTangMap D p) := (hcTM_apply p (hSV hp)).symm
          rw [hEq', cTM.left_inv (hcTM_src p (hSV hp))]⟩
    rw [hEq_im]; exact cTM.symm.isOpen_image_of_subset_source hψS'_open hψS'_sub

/-- **Diagonal Tubular Neighborhood Theorem:** every compact Hausdorff `C^∞` `d`-manifold `M`
admits a diagonal tubular neighborhood `U ⊆ M × M` homeomorphic to an open neighborhood `W ⊆ TM`
of the zero section via `diagTangMap`, with a homotopy `p₁|_{U} ≃ p₂|_{U}`. -/
theorem exists_diagTubularData (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] :
    Nonempty (DiagTubularData d M) := by
  by_cases hne : Nonempty M
  · let D := Classical.choice (exists_whitney_tubularNeighborhood (n := d) (M := M))
    choose V hV_open hxV hV_inj hV_openMap using fun x : M => exists_local_open_inj_diagTangMap D x
    have hr : ∀ x : M, ∃ r > 0, (D.emb ⁻¹' Metric.ball (D.emb x) (2 * r) ⊆ V x) ∧
        Metric.ball (D.emb x) (2 * r) ⊆ (D.tubular.nbhd : Set (EuclideanSpace ℝ (Fin D.ambientDim))) := fun x => by
      obtain ⟨O, hO_open, hO_eq⟩ := D.isClosedEmbedding_emb.isInducing.isOpen_iff.mp (hV_open x)
      have hxO : D.emb x ∈ O ∩ (D.tubular.nbhd : Set _) :=
        ⟨by rw [← Set.mem_preimage, hO_eq]; exact hxV x, D.tubular.mem_nbhd_of_mem_range x⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO_open.inter D.tubular.nbhd.isOpen) (D.emb x) hxO
      refine ⟨ε / 2, half_pos hε, fun y hy => ?_, fun z hz => (hball (by simpa [two_mul] using hz)).2⟩
      rw [← hO_eq]; exact (hball (by simpa [two_mul] using hy)).1
    choose r hr_pos hr_V hr_nbhd using hr
    obtain ⟨s, hsCov⟩ := isCompact_univ.elim_finite_subcover (fun x : M => D.emb ⁻¹' Metric.ball (D.emb x) (r x))
      (fun x => Metric.isOpen_ball.preimage D.contMDiff_emb.continuous)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀⟩ := hne; obtain ⟨x, hxs, _⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ x₀)); exact ⟨x, hxs⟩
    let δ : ℝ := min D.tubular.radius (s.inf' hs_ne r)
    have hδ_pos : 0 < δ := lt_min D.tubular.radius_pos ((Finset.lt_inf'_iff hs_ne).mpr fun x _ => hr_pos x)
    let U : Set (M × M) := {p | ‖D.emb p.2 - D.emb p.1‖ < δ}
    have hU_open : IsOpen U := isOpen_lt
      ((D.contMDiff_emb.continuous.comp continuous_snd).sub (D.contMDiff_emb.continuous.comp continuous_fst)).norm continuous_const
    have hU_pair : ∀ p ∈ U, ∃ x ∈ s, p ∈ V x ×ˢ V x := fun ⟨a, b⟩ hab => by
      obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ a))
      have hax' : D.emb a ∈ Metric.ball (D.emb x) (r x) := hax
      have hδr : δ ≤ r x := (min_le_right _ _).trans (Finset.inf'_le r hxs)
      have ha_ball : D.emb a ∈ Metric.ball (D.emb x) (2 * r x) :=
        Metric.ball_subset_ball (by linarith [hr_pos x]) hax'
      have hb_ball : D.emb b ∈ Metric.ball (D.emb x) (2 * r x) := by
        rw [Metric.mem_ball, dist_eq_norm] at hax' ⊢
        calc ‖D.emb b - D.emb x‖ = ‖(D.emb b - D.emb a) + (D.emb a - D.emb x)‖ := by abel_nf
          _ ≤ ‖D.emb b - D.emb a‖ + ‖D.emb a - D.emb x‖ := norm_add_le _ _
          _ < δ + r x := add_lt_add hab hax'
          _ ≤ 2 * r x := by linarith
      exact ⟨x, hxs, hr_V x ha_ball, hr_V x hb_ball⟩
    have hU_inj : InjOn (diagTangMap D) U := fun p₁ hp₁ p₂ hp₂ hEq => by
      have hx : p₁.1 = p₂.1 := congrArg Bundle.TotalSpace.proj hEq
      obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ p₁.1))
      have hax' : D.emb p₁.1 ∈ Metric.ball (D.emb x) (r x) := hax
      have hδr : δ ≤ r x := (min_le_right _ _).trans (Finset.inf'_le r hxs)
      have hmem : ∀ q ∈ U, q.1 = p₁.1 → q ∈ V x ×ˢ V x := fun q hq hq1 => by
        have hq1' : D.emb q.1 ∈ Metric.ball (D.emb x) (r x) := hq1 ▸ hax'
        have hq2' : D.emb q.2 ∈ Metric.ball (D.emb x) (2 * r x) := by
          rw [Metric.mem_ball, dist_eq_norm] at hq1' ⊢
          calc ‖D.emb q.2 - D.emb x‖ = ‖(D.emb q.2 - D.emb q.1) + (D.emb q.1 - D.emb x)‖ := by abel_nf
            _ ≤ ‖D.emb q.2 - D.emb q.1‖ + ‖D.emb q.1 - D.emb x‖ := norm_add_le _ _
            _ < δ + r x := add_lt_add hq hq1'
            _ ≤ 2 * r x := by linarith
        exact ⟨hr_V x (Metric.ball_subset_ball (by linarith [hr_pos x]) hq1'), hr_V x hq2'⟩
      exact hV_inj x (hmem p₁ hp₁ rfl) (hmem p₂ hp₂ hx.symm) hEq
    have hU_openMap : ∀ S : Set (M × M), IsOpen S → S ⊆ U → IsOpen (diagTangMap D '' S) := fun S hS hSU => by
      have hEq : diagTangMap D '' S = ⋃ x ∈ s, diagTangMap D '' (S ∩ (V x ×ˢ V x)) := by
        ext z; simp only [Set.mem_image, Set.mem_iUnion]; constructor
        · rintro ⟨p, hp, rfl⟩; obtain ⟨x, hxs, hpV⟩ := hU_pair p (hSU hp); exact ⟨x, hxs, p, ⟨hp, hpV⟩, rfl⟩
        · rintro ⟨x, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      rw [hEq]
      exact isOpen_biUnion fun x _ => hV_openMap x _ (hS.inter ((hV_open x).prod (hV_open x))) Set.inter_subset_right
    let W := diagTangMap D '' U
    have hW_open : IsOpen W := hU_openMap U hU_open Subset.rfl
    let toF : ↥U → ↥W := fun p => ⟨diagTangMap D p.1, ⟨p.1, p.2, rfl⟩⟩
    have htoF_bij : Bijective toF :=
      ⟨fun p₁ p₂ h => Subtype.ext (hU_inj p₁.2 p₂.2 (congrArg Subtype.val h)),
       fun ⟨_, p, hp, rfl⟩ => ⟨⟨p, hp⟩, rfl⟩⟩
    have htoF_cont : Continuous toF := ((continuous_diagTangMap D).comp continuous_subtype_val).subtype_mk _
    have htoF_open : IsOpenMap toF := fun O hO => by
      obtain ⟨S, hS_open, rfl⟩ := isOpen_induced_iff.mp hO
      rw [isOpen_induced_iff]; refine ⟨diagTangMap D '' (S ∩ U), hU_openMap _ (hS_open.inter hU_open) Set.inter_subset_right, ?_⟩
      ext w; simp only [Set.mem_preimage, Set.mem_image]; constructor
      · rintro ⟨p, ⟨hpS, hpU⟩, hpz⟩; exact ⟨⟨p, hpU⟩, hpS, Subtype.ext hpz⟩
      · rintro ⟨p, hpS, rfl⟩; exact ⟨p.1, ⟨hpS, p.2⟩, rfl⟩
    let homeo : ↥U ≃ₜ ↥W := (Equiv.ofBijective toF htoF_bij).toHomeomorphOfIsInducing
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap htoF_cont htoF_bij.1 htoF_open).isInducing
    have hseg : ∀ (t : unitInterval) (p : ↥U),
        (1 - (t : ℝ)) • D.emb p.1.1 + (t : ℝ) • D.emb p.1.2 ∈ D.tubular.nbhd := fun t p => by
      obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ p.1.1))
      have hax' : D.emb p.1.1 ∈ Metric.ball (D.emb x) (r x) := hax
      have hδr : δ ≤ r x := (min_le_right _ _).trans (Finset.inf'_le r hxs)
      refine hr_nbhd x ?_; rw [Metric.mem_ball, dist_eq_norm] at hax' ⊢
      have hlin : (1 - (t : ℝ)) • D.emb p.1.1 + (t : ℝ) • D.emb p.1.2 - D.emb x =
          (D.emb p.1.1 - D.emb x) + (t : ℝ) • (D.emb p.1.2 - D.emb p.1.1) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hlin]
      calc ‖(D.emb p.1.1 - D.emb x) + (t : ℝ) • (D.emb p.1.2 - D.emb p.1.1)‖
          ≤ ‖D.emb p.1.1 - D.emb x‖ + ‖(t : ℝ) • (D.emb p.1.2 - D.emb p.1.1)‖ := norm_add_le _ _
        _ = ‖D.emb p.1.1 - D.emb x‖ + (t : ℝ) * ‖D.emb p.1.2 - D.emb p.1.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg t.2.1]
        _ ≤ ‖D.emb p.1.1 - D.emb x‖ + 1 * ‖D.emb p.1.2 - D.emb p.1.1‖ := by
            gcongr; exact t.2.2
        _ < r x + δ := by rw [one_mul]; exact add_lt_add hax' p.2
        _ ≤ 2 * r x := by linarith
    let H : ContinuousMap.Homotopy
        (⟨fun p : ↥U => p.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(↥U, M))
        (⟨fun p : ↥U => p.1.2, continuous_snd.comp continuous_subtype_val⟩ : C(↥U, M)) :=
      { toFun := fun q => D.tubular.retract ⟨(1 - (q.1 : ℝ)) • D.emb q.2.1.1 + (q.1 : ℝ) • D.emb q.2.1.2, hseg q.1 q.2⟩
        continuous_toFun := D.tubular.contMDiff_retract.continuous.comp <| Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (D.contMDiff_emb.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (D.contMDiff_emb.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _
        map_zero_left := fun p => by simp
        map_one_left := fun p => by simp }
    exact ⟨⟨U, hU_open, fun x => by simp [U, hδ_pos], W, hW_open,
      fun x => ⟨(x, x), by simp [U, hδ_pos], Bundle.TotalSpace.ext rfl (heq_of_eq (diagTangVec_self D x))⟩,
      homeo, fun _ => rfl,
      fun p => not_congr (diagTangVec_eq_zero_iff_of_dist_lt D (lt_of_lt_of_le p.2 (min_le_left _ _))).symm, H⟩⟩
  · have : IsEmpty M := not_nonempty_iff.mp hne
    exact ⟨⟨∅, isOpen_empty, fun x => isEmptyElim x, ∅, isOpen_empty, fun x => isEmptyElim x,
      ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩,
      fun p => isEmptyElim p.1.1, fun p => isEmptyElim p.1.1,
      { toFun := fun q => isEmptyElim q.2.1.1, continuous_toFun := continuous_of_discreteTopology
        map_zero_left := fun p => isEmptyElim p.1.1, map_one_left := fun p => isEmptyElim p.1.1 }⟩⟩

/-- Non-vacuous sanity check: `SmoothSphere 1` admits diagonal tubular neighborhood data. -/
theorem smoothSphere1_diagTubularData :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    Nonempty (DiagTubularData 1 (Generators.SmoothSphere 1)) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  exists_diagTubularData 1 (Generators.SmoothSphere 1)

end Construction

end SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular
