/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.NormalBundle

/-!
# Tubular Neighbourhood Theorem

This file proves the tubular neighbourhood theorem for compact smooth submanifolds of Euclidean
space `EuclideanSpace ℝ (Fin N)`:
1. Local diffeomorphism of the normal exponential map `normalExp n e` at every point of the zero
   section (`exists_normalExp_localDiffeo_at_zero`), using the orthogonal decomposition
   `T_x M ⊕ (T_x M)ᗮ = ℝ^N` and the `C^∞` inverse function theorem.
2. Uniform tubular radius `ε > 0` for any compact Hausdorff smooth manifold `M` with an injective
   `C^∞` immersion `e : M → ℝ^N` (`exists_tubular_radius`), by compactness of `M × M`.
3. `TubularNeighborhood`: packages `ε > 0`, the open tubular neighbourhood `nbhd : Opens (ℝ^N)`,
   and the `C^∞` diffeomorphism `Diffeomorph (𝓡 N) (𝓡 N) (NormalOpenDiskBundle n e ε) nbhd ∞`
   extending `normalExp n e`, together with the smooth retraction `retract : nbhd → M`, smooth
   fiber vector `fiberVec`, smooth fiber norm-squared `fiberNormSq`, and smooth fiber contraction
   `fiberScale`.
4. `compactSubmanifold_tubularNeighborhood`: existence of a tubular neighbourhood for every
   compact Hausdorff smooth manifold smoothly and injectively immersed into `ℝ^N`.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Classical

namespace SymmetryPhysics.Topology.GeometricBordism.Tubular

/-! ### 1. Local inverse-function-theorem helper in Euclidean space -/

section LocalInverse

private lemma det_ne_zero_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hbij : Bijective A) : A.det ≠ 0 := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective A.toLinearMap hbij
  exact ((LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mp
    ⟨⟨A.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩, rfl⟩).ne_zero

private theorem exists_smooth_localDiffeo_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {a : E} (ha : a ∈ U)
    (A : E ≃L[ℝ] F) (hA : HasFDerivAt Φ (A : E →L[ℝ] F) a) :
    ∃ ψ : OpenPartialHomeomorph E F,
      a ∈ ψ.source ∧ ψ.source ⊆ U ∧ (∀ z ∈ ψ.source, ψ z = Φ z) ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  have hΦAt := hΦ.contDiffAt (hU.mem_nhds ha)
  let ψ₀ := hΦAt.toOpenPartialHomeomorph Φ hA (by simp)
  have hcomp_cont : ContinuousOn (fun z => (A.symm.toContinuousLinearMap.comp (fderiv ℝ Φ z)).det)
      U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ E F E A.symm.toContinuousLinearMap).continuous.comp_continuousOn
        (hΦ.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn)
  let V : Set E := ψ₀.source ∩ (U ∩ {z | (A.symm.toContinuousLinearMap.comp (fderiv ℝ Φ z)).det ≠ 0})
  have hV_open : IsOpen V := ψ₀.open_source.inter (hcomp_cont.isOpen_inter_preimage hU isOpen_ne)
  have ha_det : (A.symm.toContinuousLinearMap.comp (fderiv ℝ Φ a)).det ≠ 0 := by
    rw [hA.fderiv]
    exact det_ne_zero_of_bijective ⟨fun u v h => by simpa using h, fun u => ⟨u, by simp⟩⟩
  have haψ₀ := hΦAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  let ψ := ψ₀.restrOpen V hV_open
  refine ⟨ψ, ⟨haψ₀, haψ₀, ha, ha_det⟩, fun z hz => hz.2.2.1, fun _ _ => rfl, fun w hw => ?_⟩
  have hzV : ψ₀.symm w ∈ V := hw.2
  have hbij_comp := bijective_of_det_ne_zero hzV.2.2
  have hbij_fd : Bijective (fderiv ℝ Φ (ψ₀.symm w)) :=
    ⟨fun u v huv => hbij_comp.1 (by simp [huv]),
      fun y => let ⟨u, hu⟩ := hbij_comp.2 (A.symm y); ⟨u, A.symm.injective hu⟩⟩
  let Az : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ (ψ₀.symm w)).toLinearMap hbij_fd).toContinuousLinearEquiv
  have hΦz : ContDiffAt ℝ ∞ ψ₀ (ψ₀.symm w) := hΦ.contDiffAt (hU.mem_nhds hzV.2.1)
  have hfd_z : HasFDerivAt (ψ₀ : E → F) (Az : E →L[ℝ] F) (ψ₀.symm w) :=
    (hΦz.differentiableAt (by simp)).hasFDerivAt
  exact (ψ₀.contDiffAt_symm hw.1 hfd_z hΦz).contDiffWithinAt

end LocalInverse

/-! ### 2. Local diffeomorphism of `normalExp` along the zero section -/

section LocalDiffeoZeroSection

private lemma mfderiv_atlas_symm_injective {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ c.target) :
    Injective (mfderiv (𝓡 n) (𝓡 n) c.symm u) := by
  have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm u :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) hc)).contMDiffAt
      (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have hmd_c : MDifferentiableAt (𝓡 n) (𝓡 n) c (c.symm u) :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) hc)).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hu))).mdifferentiableAt (by simp)
  have heq : c ∘ c.symm =ᶠ[𝓝 u] id :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hu) fun w hw => c.right_inv hw
  have hcomp := mfderiv_comp u hmd_c hmd_s
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := DFunLike.congr_fun hcomp v₁; have h2 := DFunLike.congr_fun hcomp v₂
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  change v₁ = _ at h1; change v₂ = _ at h2; rw [h1, h2, hv]

/-- At every point `normalZeroSection n e x₀` of the zero section, `normalExp n e` agrees on an
open neighbourhood `φ.source` with an `OpenPartialHomeomorph` `φ : NormalBundle n e ⇀ ℝ^N` whose
inverse is `C^∞` on `φ.target`. -/
theorem exists_normalExp_localDiffeo_at_zero {n N : ℕ} (hnN : n ≤ N) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) (x₀ : M) :
    letI := chartedSpaceNormalBundle hnN he himm
    ∃ φ : OpenPartialHomeomorph (NormalBundle n e) (EuclideanSpace ℝ (Fin N)),
      normalZeroSection n e x₀ ∈ φ.source ∧
      (∀ q ∈ φ.source, φ q = normalExp n e q) ∧
      ContMDiffOn (𝓡 N) (𝓡 N) ∞ φ.symm φ.target := by
  let _ := chartedSpaceNormalBundle hnN he himm
  have _ := isManifold_normalBundle hnN he himm
  let D := Classical.choice (exists_normalTrivData hnN he himm x₀)
  let c := normalBundleChart he himm D
  have hc_mem : c ∈ atlas (EuclideanSpace ℝ (Fin N)) (NormalBundle n e) := ⟨x₀, D, rfl⟩
  let fstL : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap
  let sndL : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - n)) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (N - n)))).comp (splitEquiv n N hnN).symm.toContinuousLinearMap
  let Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun y => e (D.cM.symm (fstL y)) + normalProj n e (D.cM.symm (fstL y)) (D.B (sndL y))
  let y₀ : EuclideanSpace ℝ (Fin N) := splitEquiv n N hnN (D.cM x₀, 0)
  have hy₀_mem : y₀ ∈ c.target := by
    simp only [c, normalBundleChart, y₀, mem_preimage, ContinuousLinearEquiv.symm_apply_apply,
      mem_prod, mem_inter_iff, mem_univ, and_true, D.cM.map_source D.hx₀, D.cM.left_inv D.hx₀,
      true_and]
    exact D.hx₀W
  have hy₀_fst : fstL y₀ = D.cM x₀ := by simp [fstL, y₀]
  have hy₀_snd : sndL y₀ = 0 := by simp [sndL, y₀]
  have hxmap : ContMDiffOn (𝓡 N) (𝓡 n) ∞ (D.cM.symm ∘ fstL) c.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)).comp
      fstL.contDiff.contMDiff.contMDiffOn fun _ hy => hy.1.1
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ c.target := by
    have h1 : ContDiffOn ℝ ∞ (fun y => e (D.cM.symm (fstL y))) c.target :=
      contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn hxmap)
    have h2 : ContDiffOn ℝ ∞ (fun y => normalProj n e (D.cM.symm (fstL y))) c.target :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiff_normalProj he himm).comp_contMDiffOn hxmap)
    exact h1.add (h2.clm_apply (D.B.comp sndL).contDiff.contDiffOn)
  have hg_smooth : ContDiffAt ℝ ∞ (e ∘ D.cM.symm) (D.cM x₀) :=
    (contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)))).contDiffAt
      (D.cM.open_target.mem_nhds (D.cM.map_source D.hx₀))
  let J₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) := fderiv ℝ (e ∘ D.cM.symm) (D.cM x₀)
  have hfd1 : HasFDerivAt (fun y => e (D.cM.symm (fstL y))) (J₀.comp fstL) y₀ := by
    have hfd_g : HasFDerivAt (e ∘ D.cM.symm) J₀ (fstL y₀) := by
      rw [hy₀_fst]
      exact (hg_smooth.differentiableAt (by simp)).hasFDerivAt
    exact hfd_g.comp y₀ fstL.hasFDerivAt
  have hP_diff : DifferentiableAt ℝ (fun y => normalProj n e (D.cM.symm (fstL y))) y₀ :=
    ((contMDiffOn_iff_contDiffOn.mp ((contMDiff_normalProj he himm).comp_contMDiffOn hxmap)).contDiffAt
      (c.open_target.mem_nhds hy₀_mem)).differentiableAt (by simp)
  have hfd2 : HasFDerivAt (fun y => normalProj n e (D.cM.symm (fstL y)) (D.B (sndL y)))
      ((normalProj n e x₀).comp (D.B.comp sndL)) y₀ := by
    have hclm := hP_diff.hasFDerivAt.clm_apply (D.B.comp sndL).hasFDerivAt
    have hzero : (fderiv ℝ (fun y => normalProj n e (D.cM.symm (fstL y))) y₀).flip
        (D.B (sndL y₀)) = 0 := by
      simp [hy₀_snd]
    have hx₀_eq : D.cM.symm (fstL y₀) = x₀ := by rw [hy₀_fst, D.cM.left_inv D.hx₀]
    simpa [hzero, hx₀_eq] using hclm
  let DF : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    J₀.comp fstL + (normalProj n e x₀).comp (D.B.comp sndL)
  have hDF : HasFDerivAt Φ DF y₀ := hfd1.add hfd2
  have hJ₀_apply : ∀ w : EuclideanSpace ℝ (Fin n),
      J₀ w = mfderiv (𝓡 n) (𝓡 N) e (D.cM.symm (D.cM x₀))
        (mfderiv (𝓡 n) (𝓡 n) D.cM.symm (D.cM x₀) w) := fun w => by
    have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) D.cM.symm (D.cM x₀) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
        (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)).contMDiffAt
        (D.cM.open_target.mem_nhds (D.cM.map_source D.hx₀))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (D.cM x₀) ((he _).mdifferentiableAt (by simp)) hmd_s
    rw [mfderiv_eq_fderiv] at hcomp
    exact DFunLike.congr_fun hcomp w
  have hJ₀_mem : ∀ w : EuclideanSpace ℝ (Fin n), J₀ w ∈ tangentSubspace n e x₀ := fun w => by
    rw [hJ₀_apply w]
    have hsub : ∀ {x₁ : M}, x₁ = x₀ → ∀ z : EuclideanSpace ℝ (Fin n),
        mfderiv (𝓡 n) (𝓡 N) e x₁ z ∈ tangentSubspace n e x₀ := by
      rintro _ rfl z; exact ⟨z, rfl⟩
    exact hsub (D.cM.left_inv D.hx₀) _
  have hJ₀_inj : Injective J₀ := fun w₁ w₂ hw => by
    rw [hJ₀_apply w₁, hJ₀_apply w₂] at hw
    exact mfderiv_atlas_symm_injective D.hcM (D.cM.map_source D.hx₀) (himm _ hw)
  have hDF_inj : Injective DF := fun v₁ v₂ hv => by
    have h0 : DF (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    set t := J₀ (fstL (v₁ - v₂)); set ν := normalProj n e x₀ (D.B (sndL (v₁ - v₂)))
    have hsum : t + ν = 0 := h0
    have horth : inner ℝ t ν = 0 := Submodule.inner_right_of_mem_orthogonal (hJ₀_mem _) (normalProj_mem e x₀ _)
    have ht_zero : t = 0 := inner_self_eq_zero.mp (by
      have := congrArg (fun z => inner ℝ t z) hsum
      simp only [inner_add_right, inner_zero_right, horth, add_zero] at this
      exact this)
    have hν_zero : ν = 0 := by simpa [ht_zero] using hsum
    have hfst : fstL (v₁ - v₂) = 0 := hJ₀_inj (by simpa [t] using ht_zero)
    have hsnd : sndL (v₁ - v₂) = 0 :=
      (D.hA_bij x₀ D.hx₀W).1 (by simpa [ν] using congrArg D.σ hν_zero)
    have hpair : (splitEquiv n N hnN).symm (v₁ - v₂) = 0 := Prod.ext hfst hsnd
    exact sub_eq_zero.mp (by simpa using congrArg (splitEquiv n N hnN) hpair)
  let A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearEquiv.ofBijective DF.toLinearMap
      ⟨hDF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hDF_inj⟩).toContinuousLinearEquiv
  obtain ⟨ψ, hy₀ψ, hψ_sub, hψ_eq, hψ_symm⟩ :=
    exists_smooth_localDiffeo_equiv c.open_target hΦ_smooth hy₀_mem A hDF
  refine ⟨c.trans ψ, ⟨D.hx₀W, ?_⟩, fun q hq => ?_, ?_⟩
  · change c (normalZeroSection n e x₀) ∈ ψ.source
    simpa [c, normalZeroSection, y₀] using hy₀ψ
  · change ψ (c q) = normalExp n e q; rw [hψ_eq (c q) hq.2]
    have hleft := c.left_inv hq.1
    change e (c.symm (c q)).1.1 + (c.symm (c q)).1.2 = e q.1.1 + q.1.2; rw [hleft]
  · exact ((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 N) (n := ∞) hc_mem)).comp hψ_symm.contMDiffOn
        fun z hz => hψ_sub (ψ.map_target hz)).mono fun _ hz => hz.1

end LocalDiffeoZeroSection

/-! ### 3. Compactness argument for a uniform tubular radius -/

section UniformTubularRadius

private lemma open_nbhd_zeroSection_product {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {e : M → EuclideanSpace ℝ (Fin N)}
    {V : Set (NormalBundle n e)} (hV : IsOpen V) {x : M} (hx : normalZeroSection n e x ∈ V) :
    ∃ (U : Set M) (δ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < δ ∧
      ∀ q : NormalBundle n e, q.1.1 ∈ U → ‖q.1.2‖ < δ → q ∈ V := by
  rw [isOpen_induced_iff] at hV
  obtain ⟨W, hW_open, rfl⟩ := hV
  obtain ⟨U, B, hU_open, hB_open, hxU, h0B, hUB⟩ := isOpen_prod_iff.mp hW_open x 0 hx
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_open 0 h0B
  refine ⟨U, δ, hU_open, hxU, hδ_pos, fun q hqU hqδ => hUB ⟨hqU, hball ?_⟩⟩
  simpa [Metric.mem_ball, dist_zero_right] using hqδ

/-- For a compact Hausdorff `C^∞` manifold `M` with an injective `C^∞` immersion `e : M → ℝ^N`,
there exists a uniform radius `ε > 0` such that `normalExp n e` is globally injective on the open
`ε`-disk bundle and agrees locally near every point with a `C^∞` local diffeomorphism. -/
theorem exists_tubular_radius {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] [T2Space M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) (he_inj : Injective e) :
    letI := chartedSpaceNormalBundle hnN he himm
    ∃ ε : ℝ, 0 < ε ∧
      Set.InjOn (normalExp n e) (normalOpenDiskSet n e ε : Set (NormalBundle n e)) ∧
      ∀ p : NormalOpenDiskBundle n e ε,
        ∃ φ : OpenPartialHomeomorph (NormalBundle n e) (EuclideanSpace ℝ (Fin N)),
          p.1 ∈ φ.source ∧ (∀ q ∈ φ.source, φ q = normalExp n e q) ∧
          ContMDiffOn (𝓡 N) (𝓡 N) ∞ φ.symm φ.target := by
  let _ := chartedSpaceNormalBundle hnN he himm
  have _ := isManifold_normalBundle hnN he himm
  choose φ hφ_mem hφ_eq hφ_symm using exists_normalExp_localDiffeo_at_zero hnN he himm
  choose U δ hU_open hxU hδ_pos hUδ_sub using fun x : M =>
    open_nbhd_zeroSection_product (φ x).open_source (hφ_mem x)
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ =>
    mem_iUnion.mpr ⟨x, hxU x⟩
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro p _
      have : p.1.1 ∈ (∅ : Set M) := by simpa using hs_cov (mem_univ p.1.1)
      exact this.elim
    · intro p
      have : p.1.1.1 ∈ (∅ : Set M) := by simpa using hs_cov (mem_univ p.1.1.1)
      exact this.elim
  · let ε₁ : ℝ := s.inf' hs_ne δ
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => hδ_pos x
    have hloc₁ : ∀ p : NormalBundle n e, ‖p.1.2‖ < ε₁ →
        ∃ x : M, p ∈ (φ x).source := fun p hp => by
      have hmem : p.1.1 ∈ ⋃ x ∈ s, U x := hs_cov (mem_univ p.1.1)
      simp only [mem_iUnion] at hmem
      obtain ⟨x, hxs, hpx⟩ := hmem
      exact ⟨x, hUδ_sub x p hpx (lt_of_lt_of_le hp (Finset.inf'_le δ hxs))⟩
    suffices h_inj : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧
        Set.InjOn (normalExp n e) (normalOpenDiskSet n e ε : Set (NormalBundle n e)) by
      obtain ⟨ε, hε_pos, hε_le, hinj⟩ := h_inj
      refine ⟨ε, hε_pos, hinj, fun p => ?_⟩
      obtain ⟨x, hpx⟩ := hloc₁ p.1 (lt_of_lt_of_le p.2 hε_le)
      exact ⟨φ x, hpx, hφ_eq x, hφ_symm x⟩
    by_contra h_no
    push Not at h_no
    have h_pair : ∀ k : ℕ, ∃ p q : NormalBundle n e,
        ‖p.1.2‖ < min ε₁ (1 / ((k : ℝ) + 1)) ∧ ‖q.1.2‖ < min ε₁ (1 / ((k : ℝ) + 1)) ∧
        normalExp n e p = normalExp n e q ∧ p ≠ q := fun k => by
      have hr_pos : 0 < min ε₁ (1 / ((k : ℝ) + 1)) := lt_min hε₁_pos (by positivity)
      have hnot := h_no (min ε₁ (1 / ((k : ℝ) + 1))) hr_pos (min_le_left _ _)
      unfold Set.InjOn at hnot; push Not at hnot
      obtain ⟨p, hp, q, hq, heq, hne⟩ := hnot
      exact ⟨p, q, hp, hq, heq, hne⟩
    choose p q hp_lt hq_lt hpq_eq hpq_ne using h_pair
    let F : Filter (M × M) := Filter.map (fun k : ℕ => ((p k).1.1, (q k).1.1)) atTop
    have hF_neBot : F.NeBot := Filter.map_neBot
    obtain ⟨⟨x, y⟩, _, hcl⟩ := isCompact_univ.exists_clusterPt (f := F) (by simp)
    have hfreq : ∀ {W : Set (M × M)}, W ∈ 𝓝 (x, y) → ∀ K : ℕ,
        ∃ k : ℕ, K ≤ k ∧ ((p k).1.1, (q k).1.1) ∈ W := fun {W} hW K => by
      have h1 : ∃ᶠ z in F, z ∈ W := hcl.frequently hW
      have h2 : ∃ᶠ k : ℕ in atTop, ((p k).1.1, (q k).1.1) ∈ W := by
        simpa [F, Filter.frequently_map] using h1
      exact (Filter.frequently_atTop.mp h2) K
    have hex_eq : e x = e y := by
      by_contra hne
      set d : ℝ := ‖e x - e y‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hWx : {x' : M | ‖e x' - e x‖ < d / 4} ∈ 𝓝 x := by
        have hopen : IsOpen {x' : M | ‖e x' - e x‖ < d / 4} :=
          isOpen_lt ((he.continuous.sub continuous_const).norm) continuous_const
        exact hopen.mem_nhds (by simp [hd_pos])
      have hWy : {y' : M | ‖e y' - e y‖ < d / 4} ∈ 𝓝 y := by
        have hopen : IsOpen {y' : M | ‖e y' - e y‖ < d / 4} :=
          isOpen_lt ((he.continuous.sub continuous_const).norm) continuous_const
        exact hopen.mem_nhds (by simp [hd_pos])
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show (0 : ℝ) < d / 4 by linarith)
      obtain ⟨k, hkK, hkx, hky⟩ := hfreq (prod_mem_nhds hWx hWy) K
      have h1k : 1 / ((k : ℝ) + 1) < d / 4 := by
        have hk_le : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkK
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk_le) hK
      have hpv : ‖(p k).1.2‖ < d / 4 := lt_of_lt_of_le (hp_lt k) (min_le_right _ _) |>.trans h1k
      have hqv : ‖(q k).1.2‖ < d / 4 := lt_of_lt_of_le (hq_lt k) (min_le_right _ _) |>.trans h1k
      have hdiff : e x - e y = (e x - e (p k).1.1) - (p k).1.2 + (q k).1.2 + (e (q k).1.1 - e y) := by
        have h_exp : e (p k).1.1 + (p k).1.2 = e (q k).1.1 + (q k).1.2 := hpq_eq k
        have h_sub : e (p k).1.1 - e (q k).1.1 = (q k).1.2 - (p k).1.2 := by
          rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using h_exp
        calc e x - e y = (e x - e (p k).1.1) + (e (p k).1.1 - e (q k).1.1) + (e (q k).1.1 - e y) := by abel
          _ = (e x - e (p k).1.1) + ((q k).1.2 - (p k).1.2) + (e (q k).1.1 - e y) := by rw [h_sub]
          _ = (e x - e (p k).1.1) - (p k).1.2 + (q k).1.2 + (e (q k).1.1 - e y) := by abel
      have hbound : d ≤ ‖e x - e (p k).1.1‖ + ‖(p k).1.2‖ + ‖(q k).1.2‖ + ‖e (q k).1.1 - e y‖ := by
        have h1 := norm_add_le ((e x - e (p k).1.1) - (p k).1.2 + (q k).1.2) (e (q k).1.1 - e y)
        have h2 := norm_add_le ((e x - e (p k).1.1) - (p k).1.2) (q k).1.2
        have h3 := norm_sub_le (e x - e (p k).1.1) (p k).1.2
        have hd_eq : d = ‖(e x - e (p k).1.1) - (p k).1.2 + (q k).1.2 + (e (q k).1.1 - e y)‖ := by
          rw [← hdiff]
        linarith
      have hkx' : ‖e x - e (p k).1.1‖ < d / 4 := by
        rw [norm_sub_rev]; exact hkx
      have hky' : ‖e (q k).1.1 - e y‖ < d / 4 := hky
      linarith
    have hxy : x = y := he_inj hex_eq
    subst hxy
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (hδ_pos x)
    obtain ⟨k, hkK, hkx, hky⟩ := hfreq (prod_mem_nhds ((hU_open x).mem_nhds (hxU x))
      ((hU_open x).mem_nhds (hxU x))) K
    have h1k : 1 / ((k : ℝ) + 1) < δ x := by
      have hk_le : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkK
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk_le) hK
    have hp_src : p k ∈ (φ x).source :=
      hUδ_sub x (p k) hkx ((lt_of_lt_of_le (hp_lt k) (min_le_right _ _)).trans h1k)
    have hq_src : q k ∈ (φ x).source :=
      hUδ_sub x (q k) hky ((lt_of_lt_of_le (hq_lt k) (min_le_right _ _)).trans h1k)
    have hφ_eq_pq : (φ x) (p k) = (φ x) (q k) := by
      rw [hφ_eq x (p k) hp_src, hφ_eq x (q k) hq_src, hpq_eq k]
    exact hpq_ne k ((φ x).injOn hp_src hq_src hφ_eq_pq)

end UniformTubularRadius

/-! ### 4. Tubular neighbourhood data, smooth retraction, and fiber contraction -/

section TubularNeighborhoodAPI

/-- A smooth tubular neighbourhood of a `C^∞` immersion `e : M → ℝ^N` (`n ≤ N`): an open
neighbourhood `nbhd ⊆ ℝ^N` of `Set.range e` diffeomorphic via `normalExp n e` to the open
`radius`-disk bundle `NormalOpenDiskBundle n e radius`. -/
structure TubularNeighborhood {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) where
  radius : ℝ
  radius_pos : 0 < radius
  nbhd : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))
  diffeo :
    letI := chartedSpaceNormalBundle hnN he himm
    Diffeomorph (𝓡 N) (𝓡 N) (NormalOpenDiskBundle n e radius) nbhd ∞
  diffeo_val :
    ∀ p : NormalOpenDiskBundle n e radius,
      (diffeo p : EuclideanSpace ℝ (Fin N)) = normalExp n e p.1

namespace TubularNeighborhood

variable {n N : ℕ} {hnN : n ≤ N} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin N)} {he : ContMDiff (𝓡 n) (𝓡 N) ∞ e}
  {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)}

/-- Every image point `e x` lies in the tubular neighbourhood `T.nbhd`. -/
theorem mem_nbhd_of_mem_range (T : TubularNeighborhood hnN he himm) (x : M) : e x ∈ T.nbhd := by
  let _ := chartedSpaceNormalBundle hnN he himm
  let p₀ : NormalOpenDiskBundle n e T.radius :=
    ⟨normalZeroSection n e x, by change ‖(0 : EuclideanSpace ℝ (Fin N))‖ < T.radius; simp [T.radius_pos]⟩
  have hval : (T.diffeo p₀ : EuclideanSpace ℝ (Fin N)) = e x := by
    simpa [p₀, normalExp, normalZeroSection] using T.diffeo_val p₀
  exact hval ▸ (T.diffeo p₀).2

/-- The tubular neighbourhood contains `Set.range e`. -/
theorem range_subset_nbhd (T : TubularNeighborhood hnN he himm) :
    Set.range e ⊆ (T.nbhd : Set (EuclideanSpace ℝ (Fin N))) := by
  rintro _ ⟨x, rfl⟩; exact T.mem_nbhd_of_mem_range x

/-- `T.diffeo` sends the zero section `(x, 0)` to `e x`. -/
theorem diffeo_zeroSection (T : TubularNeighborhood hnN he himm) (x : M) :
    T.diffeo ⟨normalZeroSection n e x,
      by change ‖(0 : EuclideanSpace ℝ (Fin N))‖ < T.radius; simp [T.radius_pos]⟩ =
      ⟨e x, T.mem_nbhd_of_mem_range x⟩ := by
  let _ := chartedSpaceNormalBundle hnN he himm
  exact Subtype.ext (by
    simpa [normalExp, normalZeroSection] using T.diffeo_val ⟨normalZeroSection n e x,
      by change ‖(0 : EuclideanSpace ℝ (Fin N))‖ < T.radius; simp [T.radius_pos]⟩)

/-- Smooth retraction `r : T.nbhd → M` projecting `e x + v` back to `x`. -/
def retract (T : TubularNeighborhood hnN he himm) : T.nbhd → M :=
  letI := chartedSpaceNormalBundle hnN he himm
  fun y => normalBundleProj n e (T.diffeo.symm y).1

/-- The tubular retraction `T.retract : T.nbhd → M` is `C^∞` smooth. -/
theorem contMDiff_retract (T : TubularNeighborhood hnN he himm) :
    ContMDiff (𝓡 N) (𝓡 n) ∞ T.retract := by
  let _ := chartedSpaceNormalBundle hnN he himm
  exact ((contMDiff_normalBundleProj hnN he himm).comp contMDiff_subtype_val).comp
    T.diffeo.symm.contMDiff

@[simp] theorem retract_apply_emb (T : TubularNeighborhood hnN he himm) (x : M) :
    T.retract ⟨e x, T.mem_nbhd_of_mem_range x⟩ = x := by
  let _ := chartedSpaceNormalBundle hnN he himm
  unfold retract; rw [← T.diffeo_zeroSection x, T.diffeo.symm_apply_apply]; rfl

theorem retract_apply_normalExp (T : TubularNeighborhood hnN he himm)
    (p : NormalOpenDiskBundle n e T.radius) : T.retract (T.diffeo p) = p.1.1.1 := by
  let _ := chartedSpaceNormalBundle hnN he himm
  unfold retract; rw [T.diffeo.symm_apply_apply]; rfl

/-- The normal fiber vector `v ∈ (T_{r(y)} M)ᗮ` of `y ∈ T.nbhd`. -/
def fiberVec (T : TubularNeighborhood hnN he himm) (y : T.nbhd) : EuclideanSpace ℝ (Fin N) :=
  letI := chartedSpaceNormalBundle hnN he himm
  (T.diffeo.symm y).1.1.2

theorem fiberVec_mem_normal (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    T.fiberVec y ∈ normalSubspace n e (T.retract y) := by
  let _ := chartedSpaceNormalBundle hnN he himm; exact (T.diffeo.symm y).1.2

theorem fiberVec_norm_lt (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    ‖T.fiberVec y‖ < T.radius := by
  let _ := chartedSpaceNormalBundle hnN he himm; exact (T.diffeo.symm y).2

theorem val_eq_emb_add_fiberVec (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    (y : EuclideanSpace ℝ (Fin N)) = e (T.retract y) + T.fiberVec y := by
  let _ := chartedSpaceNormalBundle hnN he himm
  simpa [retract, fiberVec, normalExp, normalBundleProj] using T.diffeo_val (T.diffeo.symm y)

theorem fiberVec_eq_sub (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    T.fiberVec y = (y : EuclideanSpace ℝ (Fin N)) - e (T.retract y) :=
  eq_sub_of_add_eq' (T.val_eq_emb_add_fiberVec y).symm

/-- The normal fiber vector map `T.fiberVec : T.nbhd → ℝ^N` is `C^∞` smooth. -/
theorem contMDiff_fiberVec (T : TubularNeighborhood hnN he himm) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ T.fiberVec := by
  rw [show T.fiberVec = fun y : T.nbhd => (y : EuclideanSpace ℝ (Fin N)) - e (T.retract y) from
    funext T.fiberVec_eq_sub]
  exact (contDiff_fst.sub contDiff_snd).contMDiff.comp
    (contMDiff_subtype_val.prodMk_space (he.comp T.contMDiff_retract))

/-- Squared normal distance `y ↦ ‖T.fiberVec y‖²` on the tubular neighbourhood `T.nbhd`. -/
def fiberNormSq (T : TubularNeighborhood hnN he himm) (y : T.nbhd) : ℝ := ‖T.fiberVec y‖ ^ 2

theorem contMDiff_fiberNormSq (T : TubularNeighborhood hnN he himm) :
    ContMDiff (𝓡 N) (𝓘(ℝ, ℝ)) ∞ T.fiberNormSq := by
  have hsq : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin N) => ‖v‖ ^ 2) := by
    rw [show (fun v : EuclideanSpace ℝ (Fin N) => ‖v‖ ^ 2) = fun v => (innerSL ℝ) v v from
      funext fun v => (real_inner_self_eq_norm_sq v).symm]
    exact (innerSL ℝ).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  exact hsq.contMDiff.comp T.contMDiff_fiberVec

theorem fiberNormSq_lt (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    T.fiberNormSq y < T.radius ^ 2 := by
  unfold fiberNormSq; nlinarith [T.fiberVec_norm_lt y, norm_nonneg (T.fiberVec y), T.radius_pos]

theorem fiberNormSq_eq_zero_iff (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    T.fiberNormSq y = 0 ↔ (y : EuclideanSpace ℝ (Fin N)) ∈ Set.range e := by
  let _ := chartedSpaceNormalBundle hnN he himm
  constructor
  · intro h
    have hv : T.fiberVec y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    exact ⟨T.retract y, by rw [T.val_eq_emb_add_fiberVec y, hv, add_zero]⟩
  · rintro ⟨x, hx⟩
    rw [show y = ⟨e x, T.mem_nbhd_of_mem_range x⟩ from Subtype.ext hx.symm, fiberNormSq, fiberVec,
      ← T.diffeo_zeroSection x, T.diffeo.symm_apply_apply]
    simp [normalZeroSection]

/-- Smooth fiber contraction `e x + v ↦ e x + t • v` on `T.nbhd` for `|t| ≤ 1`. -/
def fiberScale (T : TubularNeighborhood hnN he himm) (t : ℝ) (ht : |t| ≤ 1) (y : T.nbhd) :
    T.nbhd :=
  letI := chartedSpaceNormalBundle hnN he himm
  let p := T.diffeo.symm y
  T.diffeo ⟨⟨(p.1.1.1, t • p.1.1.2), Submodule.smul_mem _ t p.1.2⟩, by
    change ‖t • p.1.1.2‖ < T.radius; rw [norm_smul, Real.norm_eq_abs]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg p.1.1.2)) p.2⟩

theorem fiberScale_val (T : TubularNeighborhood hnN he himm) (t : ℝ) (ht : |t| ≤ 1) (y : T.nbhd) :
    (T.fiberScale t ht y : EuclideanSpace ℝ (Fin N)) = e (T.retract y) + t • T.fiberVec y := by
  let _ := chartedSpaceNormalBundle hnN he himm
  simpa [fiberScale, retract, fiberVec, normalExp, normalBundleProj] using
    T.diffeo_val ⟨⟨((T.diffeo.symm y).1.1.1, t • (T.diffeo.symm y).1.1.2),
      Submodule.smul_mem _ t (T.diffeo.symm y).1.2⟩, _⟩

theorem contMDiff_fiberScale (T : TubularNeighborhood hnN he himm) (t : ℝ) (ht : |t| ≤ 1) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ (T.fiberScale t ht) := by
  rw [← ContMDiff.subtypeVal_comp_iff,
    show (Subtype.val ∘ T.fiberScale t ht) = fun y : T.nbhd => e (T.retract y) + t • T.fiberVec y
      from funext (T.fiberScale_val t ht)]
  exact ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) +
      t • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).contDiff).contMDiff.comp
    ((he.comp T.contMDiff_retract).prodMk_space T.contMDiff_fiberVec)

theorem fiberScale_one (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    T.fiberScale 1 (by norm_num) y = y :=
  Subtype.ext (by rw [T.fiberScale_val, one_smul, ← T.val_eq_emb_add_fiberVec y])

theorem fiberScale_zero_val (T : TubularNeighborhood hnN he himm) (y : T.nbhd) :
    (T.fiberScale 0 (by norm_num) y : EuclideanSpace ℝ (Fin N)) = e (T.retract y) := by
  rw [T.fiberScale_val, zero_smul, add_zero]

end TubularNeighborhood

/-! ### 5. Tubular Neighbourhood Theorem for compact smooth submanifolds -/

/-- **Tubular Neighbourhood Theorem:** Every compact Hausdorff `C^∞` `n`-manifold `M` with an
injective `C^∞` immersion `e : M → EuclideanSpace ℝ (Fin N)` (`n ≤ N`) admits a smooth tubular
neighbourhood diffeomorphic via `normalExp n e` to an open `ε`-disk normal bundle. -/
theorem compactSubmanifold_tubularNeighborhood {n N : ℕ} (hnN : n ≤ N) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] [T2Space M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) (he_inj : Injective e) :
    Nonempty (TubularNeighborhood hnN he himm) := by
  let _ := chartedSpaceNormalBundle hnN he himm
  have _ := isManifold_normalBundle hnN he himm
  obtain ⟨ε, hε_pos, hinj, hloc⟩ := exists_tubular_radius hnN he himm he_inj
  let f : NormalOpenDiskBundle n e ε → EuclideanSpace ℝ (Fin N) := fun p => normalExp n e p.1
  have hf_open : IsOpen (Set.range f) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨p, rfl⟩
    obtain ⟨φ, hp_src, hφ_eq, _⟩ := hloc p
    let W := φ.source ∩ (normalOpenDiskSet n e ε : Set (NormalBundle n e))
    have hV_open : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
      φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target
        (φ.open_source.inter (normalOpenDiskSet n e ε).isOpen)
    have hfp : f p = φ p.1 := (hφ_eq p.1 hp_src).symm
    refine mem_of_superset (hV_open.mem_nhds ⟨hfp ▸ φ.map_source hp_src,
      by rw [mem_preimage, hfp, φ.left_inv hp_src]; exact ⟨hp_src, p.2⟩⟩) ?_
    rintro y ⟨hy_tgt, hy_W⟩
    exact ⟨⟨φ.symm y, hy_W.2⟩, by change normalExp n e (φ.symm y) = y; rw [← hφ_eq _ hy_W.1, φ.right_inv hy_tgt]⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) := ⟨Set.range f, hf_open⟩
  let eEquiv : NormalOpenDiskBundle n e ε ≃ U :=
    Equiv.ofBijective (fun p => ⟨f p, ⟨p, rfl⟩⟩)
      ⟨fun p₁ p₂ h => Subtype.ext (hinj p₁.2 p₂.2 (congrArg Subtype.val h)),
        fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have h_to : ContMDiff (𝓡 N) (𝓡 N) ∞ eEquiv :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp ((contMDiff_normalExp hnN he himm).comp contMDiff_subtype_val)
  have h_inv : ContMDiff (𝓡 N) (𝓡 N) ∞ eEquiv.symm := fun y => by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    let p := eEquiv.symm y
    obtain ⟨φ, hp_src, hφ_eq, hφ_symm⟩ := hloc p
    let W := φ.source ∩ (normalOpenDiskSet n e ε : Set (NormalBundle n e))
    have hV_open : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
      φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target
        (φ.open_source.inter (normalOpenDiskSet n e ε).isOpen)
    have hy_eq : (y : EuclideanSpace ℝ (Fin N)) = φ p.1 := by
      have hpy : (eEquiv p : EuclideanSpace ℝ (Fin N)) = normalExp n e p.1 := rfl
      rw [Equiv.apply_symm_apply] at hpy; rw [hpy, ← hφ_eq p.1 hp_src]
    have hy_V : (y : EuclideanSpace ℝ (Fin N)) ∈ φ.target ∩ φ.symm ⁻¹' W :=
      ⟨hy_eq ▸ φ.map_source hp_src, by rw [mem_preimage, hy_eq, φ.left_inv hp_src]; exact ⟨hp_src, p.2⟩⟩
    refine ((hφ_symm.contMDiffAt (φ.open_target.mem_nhds hy_V.1)).comp y
      (contMDiff_subtype_val y)).congr_of_eventuallyEq ?_
    filter_upwards [(hV_open.preimage continuous_subtype_val).mem_nhds hy_V] with z hz
    have hq_exp : normalExp n e (φ.symm z.1) = z.1 := by rw [← hφ_eq _ hz.2.1, φ.right_inv hz.1]
    have hz_exp : normalExp n e (eEquiv.symm z).1 = z.1 := by
      have h : (eEquiv (eEquiv.symm z) : EuclideanSpace ℝ (Fin N)) = normalExp n e (eEquiv.symm z).1 := rfl
      simpa using h.symm
    exact hinj (eEquiv.symm z).2 hz.2.2 (hz_exp.trans hq_exp.symm)
  exact ⟨⟨ε, hε_pos, U, ⟨eEquiv, h_to, h_inv⟩, fun _ => rfl⟩⟩

end TubularNeighborhoodAPI

end SymmetryPhysics.Topology.GeometricBordism.Tubular
