/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.WuTheoremTangentBundle
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.GrassmannianFullCohomology

/-!
# Normal-Bundle Whitney Inverse and Dual Stiefel–Whitney Polynomials

For a smooth immersion `e : M → ℝ^{n+k}` (`n + k ≤ N`) of a closed smooth `n`-manifold `M`,
this module constructs the tangent-plus-normal bundle trivialization `TM ⊕ g^* γ_k ≅ M × ℝ^{n+k}`
and reduces normal-bundle Stiefel–Whitney polynomials to tangent Stiefel–Whitney numbers:

1. **Normal Gauss pullback (`normalGaussCont`, `NormalPullback`, `normalPullback_vec_mem_normal`):**
   continuous normal Gauss map `g : M → Gr_k(ℝ^N)` and pullback bundle `g^* γ_k`.
2. **Whitney inverse (`normalGauss_sw_whitney_inv`):** proves
   `∑_{i+j=r} w_i(TM) ⌣ g^*(w_j(γ_k)) = (if r = 0 then 1 else 0)` in `H^r(M; 𝔽₂)`.
3. **Dual Stiefel–Whitney polynomials (`dualSWPoly`, `normalToTangentPoly`,
   `swPoly_normalGauss_eval_eq_sum_swNumber`):** combines `wu_theorem_tangentBundle` with the
   universal recursive dual polynomials `w̄_r ∈ 𝔽₂[w₁, …, w_n]` to express
   `⟨g^*(P(w(γ_k))), [M]⟩` for any `P ∈ 𝔽₂[w₁, …, w_k]_n` as an explicit `𝔽₂`-linear combination
   of `SmoothWuAndStiefelWhitney.swNumber n M I`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function Matrix
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

namespace SymmetryPhysics.Topology.GeometricBordism.NormalBundleWhitney

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SWModelBridge
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.WuTheorem

/-! ### 1. Normal Gauss Map and Pullback Tautological Bundle -/

section Whitney

variable {n k N : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))}

/-- Continuous normal Gauss map `g : M → Gr_k(ℝ^N)` attached to a smooth immersion `e : M → ℝ^{n+k}`. -/
def normalGaussCont (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) :
    C(M, Grassmannian k N) :=
  ⟨normalGaussMap n e himm hN, continuous_normalGaussMap he himm hN⟩

/-- Pullback of `TautFiber k N` along the normal Gauss map `g : M → Gr_k(ℝ^N)`. -/
abbrev NormalPullback (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) : M → Type :=
  Bundle.Pullback (normalGaussCont he himm hN) (TautFiber k N)

instance instAddCommGroupNormalPullback (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) (x : M) :
    AddCommGroup (NormalPullback he himm hN x) :=
  { (inferInstanceAs (AddCommGroup (TautFiber k N _)) :
      AddCommGroup (NormalPullback he himm hN x)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautFiber k N) (normalGaussCont he himm hN) x }

instance instModuleNormalPullback (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) (x : M) :
    Module ℝ (NormalPullback he himm hN x) :=
  inferInstanceAs (Module ℝ (TautFiber k N _))

lemma normalPullback_vec_mem_normal (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) (x : M)
    (w : NormalPullback he himm hN x) :
    projVec hN (w : TautFiber k N _).1 ∈ normalSubspace n e x ∧
    padVec hN (projVec hN (w : TautFiber k N _).1) = (w : TautFiber k N _).1 := by
  have hw : normalProjMatrix n e hN x *ᵥ (w : TautFiber k N _).1 = ((w : TautFiber k N _).1 : Fin N → ℝ) := w.2
  rw [normalProjMatrix_mulVec] at hw
  have hpad : padVec hN (normalProj n e x (projVec hN (w : TautFiber k N _).1)) = (w : TautFiber k N _).1 :=
    PiLp.ext fun i => congrFun hw i
  have hproj : normalProj n e x (projVec hN (w : TautFiber k N _).1) = projVec hN (w : TautFiber k N _).1 := by
    have := congrArg (projVec hN) hpad; rwa [projVec_padVec] at this
  exact ⟨(Submodule.starProjection_eq_self_iff (K := normalSubspace n e x)).mp hproj, hproj ▸ hpad⟩

private lemma chart_mfderiv_eq_fderiv_triv_imm (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e) (x₀ : M)
    {x : M} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 (n + k)) e x v =
      fderiv ℝ (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x)
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M)) x₀
          (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x v)).2) := by
  let F := EuclideanSpace ℝ (Fin n)
  let c₀ := chartAt F x₀; let cx := chartAt F x
  have hφ : ContDiffOn ℝ ∞ (e ∘ c₀.symm) c₀.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x₀)))
  have hφ_diff : DifferentiableAt ℝ (e ∘ c₀.symm) (c₀ x) :=
    (hφ.contDiffAt (c₀.open_target.mem_nhds (c₀.map_source hx))).differentiableAt (by simp)
  have htr_eq : (trivializationAt F (TangentSpace (𝓡 n) (M := M)) x₀
      (Bundle.TotalSpace.mk' F x v)).2 = fderiv ℝ (c₀ ∘ cx.symm) (cx x) v := by
    rw [TangentBundle.trivializationAt_apply]
    have hfun : (⇑(c₀.extend (𝓡 n)) ∘ ⇑(cx.extend (𝓡 n)).symm) = (⇑c₀ ∘ ⇑cx.symm) := by
      funext u; simp [OpenPartialHomeomorph.extend]; rfl
    have hpt : (cx.extend (𝓡 n)) x = cx x := by simp [OpenPartialHomeomorph.extend]
    have hrg : range (𝓡 n) = Set.univ := by simp
    change fderivWithin ℝ (⇑(c₀.extend (𝓡 n)) ∘ ⇑(cx.extend (𝓡 n)).symm) (range (𝓡 n)) ((cx.extend (𝓡 n)) x) v = _
    rw [hfun, hpt, hrg, fderivWithin_univ]
  have hopen : IsOpen (cx.target ∩ cx.symm ⁻¹' c₀.source) :=
    cx.continuousOn_symm.isOpen_inter_preimage cx.open_target c₀.open_source
  have hmem : cx x ∈ cx.target ∩ cx.symm ⁻¹' c₀.source :=
    ⟨mem_chart_target F x, by rw [mem_preimage, cx.left_inv (mem_chart_source F x)]; exact hx⟩
  have htr_diff : DifferentiableAt ℝ (c₀ ∘ cx.symm) (cx x) := by
    have hch : ContDiffOn ℝ ∞ (c₀ ∘ cx.symm) (cx.target ∩ cx.symm ⁻¹' c₀.source) := by
      have hcomp : ContDiffOn ℝ ∞ ((𝓡 n) ∘ (cx.symm.trans c₀) ∘ (𝓡 n).symm)
          ((𝓡 n).symm ⁻¹' (cx.symm.trans c₀).source ∩ range (𝓡 n)) :=
        (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 n))
          (chart_mem_atlas F x) (chart_mem_atlas F x₀)).1
      have hcomp' : ContDiffOn ℝ ∞ (cx.symm.trans c₀) (cx.target ∩ cx.symm ⁻¹' c₀.source) := by
        simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
          preimage_id, Function.comp_id, Function.id_comp, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source] using hcomp
      exact hcomp'.congr fun _ _ => rfl
    exact (hch.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp_eq : e ∘ cx.symm =ᶠ[𝓝 (cx x)] (e ∘ c₀.symm) ∘ (c₀ ∘ cx.symm) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    simp only [Function.comp_apply, c₀.left_inv hu.2]
  have hmf : mfderiv (𝓡 n) (𝓡 (n + k)) e x v = fderiv ℝ (e ∘ cx.symm) (cx x) v := by
    have hmd : MDifferentiableAt (𝓡 n) (𝓡 (n + k)) e x := (he x).mdifferentiableAt (by simp)
    change (if MDifferentiableAt (𝓡 n) (𝓡 (n + k)) e x then
      fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x e) (range (𝓡 n)) (extChartAt (𝓡 n) x x) else 0) v = _
    rw [if_pos hmd]
    have hfun : writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x e = e ∘ cx.symm := by
      funext u; simp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, cx]
    have hpt : extChartAt (𝓡 n) x x = cx x := by simp [extChartAt, OpenPartialHomeomorph.extend, cx]
    have hrg : range (𝓡 n) = Set.univ := by simp
    rw [hfun, hpt, hrg, fderivWithin_univ]
  rw [htr_eq, hmf, hcomp_eq.fderiv_eq, fderiv_comp (cx x)
    (by simpa [cx.left_inv (mem_chart_source F x)] using hφ_diff) htr_diff]
  simp only [Function.comp_apply, cx.left_inv (mem_chart_source F x)]; rfl

private lemma continuous_tangLeftInv (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) :
    let F_n := EuclideanSpace ℝ (Fin n)
    let F_nk := EuclideanSpace ℝ (Fin (n + k))
    Continuous (fun p : Bundle.TotalSpace F_nk (Bundle.Trivial M F_nk) =>
      let J : F_n →L[ℝ] F_nk := mfderiv (𝓡 n) (𝓡 (n + k)) e p.1
      (Bundle.TotalSpace.mk p.1 ((Ring.inverse (J.adjoint.comp J)).comp J.adjoint p.2) :
        Bundle.TotalSpace F_n (TangentSpace (𝓡 n) (M := M)))) := by
  dsimp only
  let F_n := EuclideanSpace ℝ (Fin n); let F_nk := EuclideanSpace ℝ (Fin (n + k))
  let Jmap (x : M) : F_n →L[ℝ] F_nk := mfderiv (𝓡 n) (𝓡 (n + k)) e x
  let tangLeftInv (x : M) : F_nk →L[ℝ] F_n :=
    (Ring.inverse ((Jmap x).adjoint.comp (Jmap x))).comp (Jmap x).adjoint
  have htang_proj : ∀ (x : M) (w : F_nk), Jmap x (tangLeftInv x w) + normalProj n e x w = w := fun x w => by
    have h1 : Jmap x (tangLeftInv x w) = (tangentSubspace n e x).starProjection w := by
      have hrg : tangentSubspace n e x = LinearMap.range (Jmap x).toLinearMap := rfl
      rw [hrg, starProjection_range_eq_gram (Jmap x) (himm x)]; rfl
    rw [h1]; exact (tangentSubspace n e x).starProjection_add_starProjection_orthogonal w
  rw [continuous_iff_continuousAt]; intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  have hproj_cont : Continuous (fun p : Bundle.TotalSpace F_nk (Bundle.Trivial M F_nk) => p.1) :=
    FiberBundle.continuous_proj F_nk (Bundle.Trivial M F_nk)
  have hvec_cont : Continuous (fun p : Bundle.TotalSpace F_nk (Bundle.Trivial M F_nk) => (p.2 : F_nk)) :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd M F_nk).continuous
  refine ⟨hproj_cont.continuousAt, ?_⟩
  let c := chartAt F_n p₀.1
  have hloc : ContDiffOn ℝ ∞ (e ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) p₀.1)))
  let Jc : F_n → (F_n →L[ℝ] F_nk) := fderiv ℝ (e ∘ c.symm)
  have hJc_smooth : ContDiffOn ℝ ∞ Jc c.target := hloc.fderiv_of_isOpen (m := ∞) c.open_target (by simp)
  have hJc_inj : ∀ u ∈ c.target, Injective (Jc u) := fun u hu => by
    have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm u :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) p₀.1)).contMDiffAt
        (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp u ((he (c.symm u)).mdifferentiableAt (by simp)) hmd_s
    rw [mfderiv_eq_fderiv] at hcomp
    change Injective (fderiv ℝ (e ∘ c.symm) u); rw [hcomp]
    refine (himm (c.symm u)).comp fun v₁ v₂ hv => ?_
    have hmd_c : MDifferentiableAt (𝓡 n) (𝓡 n) c (c.symm u) :=
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) p₀.1)).contMDiffAt
        (c.open_source.mem_nhds (c.map_target hu))).mdifferentiableAt (by simp)
    have heq : c ∘ c.symm =ᶠ[𝓝 u] id := Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hu) fun w hw => c.right_inv hw
    have hid := mfderiv_comp u hmd_c hmd_s
    rw [heq.mfderiv_eq, mfderiv_id] at hid
    exact (DFunLike.congr_fun hid v₁).trans
      ((congrArg (mfderiv (𝓡 n) (𝓡 n) c (c.symm u)) hv).trans (DFunLike.congr_fun hid v₂).symm)
  let adjCLM : (F_n →L[ℝ] F_nk) →L[ℝ] (F_nk →L[ℝ] F_n) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hJadj : ContDiffOn ℝ ∞ (fun u => (Jc u).adjoint) c.target := adjCLM.contDiff.comp_contDiffOn hJc_smooth
  let Lc : F_n → (F_nk →L[ℝ] F_n) := fun u => (Ring.inverse ((Jc u).adjoint.comp (Jc u))).comp (Jc u).adjoint
  have hLc_cont : ContinuousOn Lc c.target :=
    ((contDiffOn_ringInverse_comp c.open_target (hJadj.clm_comp hJc_smooth) fun u hu =>
      gram_bijective (Jc u) (hJc_inj u hu)).clm_comp hJadj).continuousOn
  have hcont_loc : ContinuousAt (fun p : Bundle.TotalSpace F_nk (Bundle.Trivial M F_nk) => Lc (c p.1) p.2) p₀ := by
    have hcAt : ContinuousAt (fun p : Bundle.TotalSpace F_nk (Bundle.Trivial M F_nk) => c p.1) p₀ :=
      ContinuousAt.comp (g := (c : M → F_n))
        (c.continuousOn.continuousAt (c.open_source.mem_nhds (mem_chart_source _ p₀.1)))
        hproj_cont.continuousAt
    have hLcAt : ContinuousAt (fun p : Bundle.TotalSpace F_nk (Bundle.Trivial M F_nk) => Lc (c p.1)) p₀ :=
      ContinuousAt.comp (g := Lc)
        (hLc_cont.continuousAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ p₀.1))))
        hcAt
    exact hLcAt.clm_apply hvec_cont.continuousAt
  refine hcont_loc.congr ?_
  filter_upwards [(c.open_source.preimage hproj_cont).mem_nhds (mem_chart_source _ p₀.1)] with p hp
  have hbij := gram_bijective (Jc (c p.1)) (hJc_inj (c p.1) (c.map_source hp))
  have h1 : Lc (c p.1) (Jmap p.1 (tangLeftInv p.1 p.2)) =
      (trivializationAt F_n (TangentSpace (𝓡 n) (M := M)) p₀.1 (Bundle.TotalSpace.mk p.1 (tangLeftInv p.1 p.2))).2 := by
    change Lc (c p.1) (mfderiv (𝓡 n) (𝓡 (n + k)) e p.1 (tangLeftInv p.1 p.2)) = _
    rw [chart_mfderiv_eq_fderiv_triv_imm he p₀.1 hp (tangLeftInv p.1 p.2)]
    exact DFunLike.congr_fun (ringInverse_comp_self hbij) _
  have h2 : Lc (c p.1) (normalProj n e p.1 p.2) = 0 := by
    have hadj0 : (Jc (c p.1)).adjoint (normalProj n e p.1 p.2) = 0 := by
      apply ext_inner_right ℝ; intro v; rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      have hmemT : Jc (c p.1) v ∈ tangentSubspace n e p.1 := by
        have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (c p.1) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) p₀.1)).contMDiffAt
            (c.open_target.mem_nhds (c.map_source hp))).mdifferentiableAt (by simp)
        have hcmp := mfderiv_comp (c p.1) (by rw [c.left_inv hp]; exact (he p.1).mdifferentiableAt (by simp)) hmd_s
        rw [mfderiv_eq_fderiv] at hcmp
        change fderiv ℝ (e ∘ c.symm) (c p.1) v ∈ tangentSubspace n e p.1; rw [hcmp]
        have hsub : ∀ {x₁ : M}, x₁ = p.1 → ∀ w : EuclideanSpace ℝ (Fin n),
            ∃ v', mfderiv (𝓡 n) (𝓡 (n + k)) e p.1 v' = mfderiv (𝓡 n) (𝓡 (n + k)) e x₁ w := by
          rintro _ rfl w; exact ⟨w, rfl⟩
        obtain ⟨v', hv'⟩ := hsub (c.left_inv hp) (mfderiv (𝓡 n) (𝓡 n) c.symm (c p.1) v)
        exact ⟨v', hv'⟩
      exact Submodule.inner_left_of_mem_orthogonal hmemT
        (Submodule.starProjection_apply_mem (normalSubspace n e p.1) p.2)
    change (Ring.inverse ((Jc (c p.1)).adjoint.comp (Jc (c p.1)))) ((Jc (c p.1)).adjoint (normalProj n e p.1 p.2)) = 0
    rw [hadj0, map_zero]
  conv_lhs => rw [← htang_proj p.1 p.2, map_add, h1, h2, add_zero]

/-- **Whitney Inverse Formula for the Normal Gauss Map:**
for a smooth immersion `e : M → ℝ^{n+k}` (`n + k ≤ N`),
`∑_{i+j=r} w_i(TM) ⌣ g^*(w_j(γ_k)) = (if h : r = 0 then h ▸ 1 else 0)`. -/
theorem normalGauss_sw_whitney_inv [CompactSpace M] (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) (r : ℕ) :
    ∑ i : Fin (r + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (r - i.val) = r)
      (Mod2CapProduct.cup (topSSet M) (bundleSWClass n (TangentSpace (𝓡 n) (M := M)) i.val)
        (Mod2CapProduct.cohomologyMap (topSSetMap (normalGaussCont he himm hN)) (r - i.val)
          (bundleSWClass k (TautFiber k N) (r - i.val)))) =
      if h : r = 0 then h ▸ cohomologyOne (topSSet M) else 0 := by
  let g := normalGaussCont he himm hN
  let F_n := EuclideanSpace ℝ (Fin n); let F_k := EuclideanSpace ℝ (Fin k); let F_nk := EuclideanSpace ℝ (Fin (n + k))
  let Jmap (x : M) : F_n →L[ℝ] F_nk := mfderiv (𝓡 n) (𝓡 (n + k)) e x
  let tangLeftInv (x : M) : F_nk →L[ℝ] F_n :=
    (Ring.inverse ((Jmap x).adjoint.comp (Jmap x))).comp (Jmap x).adjoint
  have htang_left : ∀ (x : M) (v : F_n), tangLeftInv x (Jmap x v) = v := fun x v =>
    DFunLike.congr_fun (ringInverse_comp_self (gram_bijective (Jmap x) (himm x))) v
  have htang_normal : ∀ (x : M) (w : F_nk), tangLeftInv x (normalProj n e x w) = 0 := fun x w => by
    have hadj0 : (Jmap x).adjoint (normalProj n e x w) = 0 := by
      apply ext_inner_right ℝ; intro v; rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact Submodule.inner_left_of_mem_orthogonal (show Jmap x v ∈ tangentSubspace n e x from ⟨v, rfl⟩)
        (Submodule.starProjection_apply_mem (normalSubspace n e x) w)
    change (Ring.inverse ((Jmap x).adjoint.comp (Jmap x))) ((Jmap x).adjoint (normalProj n e x w)) = 0
    rw [hadj0, map_zero]
  have htang_proj : ∀ (x : M) (w : F_nk), Jmap x (tangLeftInv x w) + normalProj n e x w = w := fun x w => by
    have h1 : Jmap x (tangLeftInv x w) = (tangentSubspace n e x).starProjection w := by
      have hrg : tangentSubspace n e x = LinearMap.range (Jmap x).toLinearMap := rfl
      rw [hrg, starProjection_range_eq_gram (Jmap x) (himm x)]; rfl
    rw [h1]; exact (tangentSubspace n e x).starProjection_add_starProjection_orthogonal w
  let fibFwd (x : M) (w : F_nk) : TangentSpace (𝓡 n) x × NormalPullback he himm hN x :=
    (tangLeftInv x w, ⟨padVec hN (normalProj n e x w),
      normalGaussMap_mulVec_padVec himm hN (Submodule.starProjection_apply_mem (normalSubspace n e x) w)⟩)
  let fibBwd (x : M) (p : TangentSpace (𝓡 n) x × NormalPullback he himm hN x) : F_nk :=
    Jmap x p.1 + projVec hN (p.2 : TautFiber k N (g x)).1
  have hfib_left : ∀ (x : M) (w : F_nk), fibBwd x (fibFwd x w) = w := fun x w => by
    dsimp only [fibFwd, fibBwd]; rw [projVec_padVec]; exact htang_proj x w
  have hfib_right : ∀ (x : M) (p : TangentSpace (𝓡 n) x × NormalPullback he himm hN x), fibFwd x (fibBwd x p) = p := fun x ⟨vT, vN⟩ => by
    have hvN := normalPullback_vec_mem_normal he himm hN x vN
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only [fibFwd, fibBwd]; rw [map_add]
      have hL : tangLeftInv x (Jmap x vT) = vT := htang_left x vT
      have h0 : tangLeftInv x (projVec hN (vN : TautFiber k N (g x)).1) = 0 := by
        rw [← normalProj_eq_self hvN.1]; exact htang_normal x _
      rw [hL, h0]; exact add_zero (vT : F_n)
    · change padVec hN (normalProj n e x (Jmap x vT + projVec hN (vN : TautFiber k N (g x)).1)) =
        (vN : TautFiber k N (g x)).1
      have hT0 : normalProj n e x (Jmap x vT) = 0 := by
        rw [normalProj_eq_id_sub]; simp [Submodule.starProjection_eq_self_iff.mpr (show Jmap x vT ∈ tangentSubspace n e x from ⟨vT, rfl⟩)]
      rw [map_add, hT0, zero_add, normalProj_eq_self hvN.1, hvN.2]
  let _ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
      (fun x => TangentSpace (𝓡 n) x × NormalPullback he himm hN x)) :=
    FiberBundle.Prod.topologicalSpace (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M))
      (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN)
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin (n + k))) (Bundle.Trivial M (EuclideanSpace ℝ (Fin (n + k)))),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
        (fun x => TangentSpace (𝓡 n) x × NormalPullback he himm hN x)) :=
    ⟨fun p => Bundle.TotalSpace.mk p.1 (fibFwd p.1 p.2), by
      rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M))
        (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN)).continuous_iff]
      refine (continuous_tangLeftInv he himm).prodMk ?_
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) g).continuous_iff]
      refine (FiberBundle.continuous_proj F_nk (Bundle.Trivial M F_nk)).prodMk ?_
      rw [(isInducing_tautEmbed k N).continuous_iff]
      exact (g.continuous.comp (FiberBundle.continuous_proj F_nk (Bundle.Trivial M F_nk))).prodMk
        ((padVec hN).continuous.comp (((contMDiff_normalProj he himm).continuous.comp
          (FiberBundle.continuous_proj F_nk (Bundle.Trivial M F_nk))).clm_apply
            (continuous_snd.comp (Bundle.Trivial.homeomorphProd M F_nk).continuous)))⟩
  have hfib : ∀ x : M, ∃ e_x : Bundle.Trivial M (EuclideanSpace ℝ (Fin (n + k))) x ≃ₜ
        TangentSpace (𝓡 n) x × NormalPullback he himm hN x,
      (∀ v, φ (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + k))) x v) =
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) x (e_x v)) ∧
      (∀ v, v ≠ 0 ↔ e_x v ≠ 0) := fun x => by
    let e_lin : F_nk ≃ₗ[ℝ] TangentSpace (𝓡 n) x × NormalPullback he himm hN x :=
      { toFun := fibFwd x, invFun := fibBwd x
        left_inv := hfib_left x, right_inv := hfib_right x
        map_add' := fun u v => Prod.ext (map_add _ u v)
          (Subtype.ext (by
            change padVec hN (normalProj n e x (u + v)) =
              padVec hN (normalProj n e x u) + padVec hN (normalProj n e x v)
            rw [map_add, map_add]))
        map_smul' := fun c u => Prod.ext (map_smul _ c u)
          (Subtype.ext (by
            change padVec hN (normalProj n e x (c • u)) =
              c • padVec hN (normalProj n e x u)
            rw [map_smul, map_smul])) }
    let e_x : Bundle.Trivial M F_nk x ≃ₜ TangentSpace (𝓡 n) x × NormalPullback he himm hN x :=
      { toEquiv := e_lin.toEquiv
        continuous_toFun := (tangLeftInv x).continuous.prodMk
          (continuous_induced_rng.mpr ((padVec hN).continuous.comp (normalProj n e x).continuous))
        continuous_invFun := ((mfderiv (𝓡 n) (𝓡 (n + k)) e x).continuous.comp continuous_fst).add
          ((projVec hN).continuous.comp (continuous_subtype_val.comp continuous_snd)) }
    exact ⟨e_x, fun _ => rfl, fun v => by rw [ne_eq, ne_eq, not_iff_not]; exact e_lin.map_eq_zero_iff.symm⟩
  have hE_sw : ∀ j, bundleSWClass k (NormalPullback he himm hN) j =
      Mod2CapProduct.cohomologyMap (topSSetMap g) j (bundleSWClass k (TautFiber k N) j) := fun j =>
    bundleSWClassGen_pullback (E₁ := NormalPullback he himm hN) (E₂ := TautFiber k N) (eucEquivFin k) (eucEquivFin_nonzero k)
      (eucEquivFin k) (eucEquivFin_nonzero k) g ⟨Bundle.Pullback.lift g, Pullback.continuous_lift F_k (TautFiber k N) g⟩
      (fun _ => rfl) (fun x => ⟨⟨Equiv.refl _, continuous_def.mpr fun _ h => h, continuous_def.mpr fun _ h => h⟩,
        fun _ => rfl, fun _ => Iff.rfl⟩) j
  have htriv : bundleSWClass (n + k) (Bundle.Trivial M F_nk) r =
      if h : r = 0 then h ▸ cohomologyOne (topSSet M) else 0 := by
    cases r with
    | zero => rw [dif_pos rfl, bundleSWClass_zero]
    | succ r' =>
      rw [dif_neg (Nat.succ_ne_zero r')]
      have hpb := bundleSWClassGen_pullback (E₁ := Bundle.Trivial M F_nk) (E₂ := Bundle.Trivial PUnit.{1} F_nk)
        (eucEquivFin (n + k)) (eucEquivFin_nonzero _) (eucEquivFin (n + k)) (eucEquivFin_nonzero _)
        ⟨fun _ => PUnit.unit, continuous_const⟩
        ⟨fun p => Bundle.TotalSpace.mk PUnit.unit p.2,
          (Bundle.Trivial.homeomorphProd PUnit.{1} F_nk).symm.continuous.comp
            (continuous_const.prodMk (continuous_snd.comp (Bundle.Trivial.homeomorphProd M F_nk).continuous))⟩
        (fun _ => rfl) (fun _ => ⟨Homeomorph.refl F_nk, fun _ => rfl, fun _ => Iff.rfl⟩) (r' + 1)
      have h0 : bundleSWClass (n + k) (Bundle.Trivial PUnit.{1} F_nk) (r' + 1) = 0 := by
        have hsub : Subsingleton (topCohomology PUnit.{1} (r' + 1)) :=
          (topCohomologyEquivSingular PUnit.{1} (r' + 1)).toEquiv.subsingleton_congr.mpr
            (manifold_cohomology_vanish_gt 0 PUnit.{1} (r' + 1) (Nat.succ_pos r'))
        exact @Subsingleton.elim _ hsub _ 0
      change bundleSWClassGen (E := Bundle.Trivial M F_nk) (eucEquivFin (n + k)) (eucEquivFin_nonzero _) (r' + 1) = 0
      rw [hpb, show bundleSWClassGen (E := Bundle.Trivial PUnit.{1} F_nk) _ _ (r' + 1) = 0 from h0, map_zero]
  rw [← htriv, bundleSWClass_whitney_product (TangentSpace (𝓡 n) (M := M)) (NormalPullback he himm hN)
    (Bundle.Trivial M (EuclideanSpace ℝ (Fin (n + k)))) φ (fun _ => rfl) hfib r]
  exact Finset.sum_congr rfl fun i _ => by rw [hE_sw (r - i.val)]

end Whitney

/-! ### 2. Universal Dual Stiefel–Whitney Polynomials and Evaluation -/

/-- Universal dual Stiefel–Whitney polynomial `w̄_r ∈ 𝔽₂[w₁, …, w_n]` defined recursively by
`w̄_0 = 1` and `w̄_{r+1} = ∑_{i=0}^r w_{i+1} · w̄_{r - i}` (truncating `w_j = 0` for `j > n`). -/
def dualSWPoly (n : ℕ) (r : ℕ) : MvPolynomial (Fin n) (ZMod 2) :=
  match r with
  | 0 => 1
  | r' + 1 =>
    ∑ i : Fin (r' + 1),
      (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 0) * dualSWPoly n (r' - i.val)
termination_by r

lemma dualSWPoly_zero (n : ℕ) : dualSWPoly n 0 = 1 := by
  rw [dualSWPoly]

lemma dualSWPoly_succ (n r : ℕ) :
    dualSWPoly n (r + 1) =
      ∑ i : Fin (r + 1),
        (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 0) * dualSWPoly n (r - i.val) := by
  rw [dualSWPoly]

lemma dualSWPoly_weightedHomog (n : ℕ) :
    ∀ r d, d ∈ (dualSWPoly n r).support → ∑ j : Fin n, (j.1 + 1) * d j = r := by
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro d hd; rw [dualSWPoly_zero, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
    | succ r' =>
      intro d hd; rw [dualSWPoly_succ] at hd
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨i, _, hdi⟩
      split_ifs at hdi with hi
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hdi) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hd₁; subst hd₁
        simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have h2 := ih (r' - i.val) (by omega) d₂ hd₂
        have := i.isLt; omega
      · rw [zero_mul, MvPolynomial.support_zero] at hdi; simp at hdi

/-- Universal substitution sending `w_j(ν)` (`1 ≤ j ≤ k`) to the dual Stiefel–Whitney polynomial
`dualSWPoly n j ∈ 𝔽₂[w₁, …, w_n]`. -/
def normalToTangentPoly (n k : ℕ) :
    MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.aeval fun j : Fin k => dualSWPoly n (j.1 + 1)

lemma normalToTangentPoly_weightedHomog {n k m : ℕ} (P : swPolyDeg k m) :
    ∀ f ∈ (normalToTangentPoly n k P.1).support, ∑ j : Fin n, (j.1 + 1) * f j = m := by
  have hmul : ∀ {p q : MvPolynomial (Fin n) (ZMod 2)} {a b : ℕ},
      (∀ d ∈ p.support, ∑ j : Fin n, (j.1 + 1) * d j = a) →
      (∀ d ∈ q.support, ∑ j : Fin n, (j.1 + 1) * d j = b) →
      ∀ d ∈ (p * q).support, ∑ j : Fin n, (j.1 + 1) * d j = a + b := fun hp hq d hd => by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hp d₁ hd₁, hq d₂ hd₂]
  have hpow : ∀ {p : MvPolynomial (Fin n) (ZMod 2)} {a e : ℕ},
      (∀ d ∈ p.support, ∑ j : Fin n, (j.1 + 1) * d j = a) →
      ∀ d ∈ (p ^ e).support, ∑ j : Fin n, (j.1 + 1) * d j = a * e := by
    intro p a e hp; induction e with
    | zero => intro d hd; rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
    | succ e ih => intro d hd; rw [pow_succ] at hd; rw [Nat.mul_succ]; exact hmul ih hp d hd
  intro f hf; rw [P.1.as_sum, map_sum] at hf
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hf) with ⟨d, hd, hfd⟩
  rw [normalToTangentPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)] at hfd
  have hC : ∀ u ∈ (MvPolynomial.C (MvPolynomial.coeff d P.1) : MvPolynomial (Fin n) (ZMod 2)).support,
      ∑ j : Fin n, (j.1 + 1) * u j = 0 := fun u hu => by
    by_cases h0 : u = 0; · subst h0; simp
    · exact absurd (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm h0)]) (MvPolynomial.mem_support_iff.mp hu)
  have hpr : ∀ (s : Finset (Fin k)), ∀ u ∈ (∏ j ∈ s, dualSWPoly n (j.1 + 1) ^ d j).support,
      ∑ i : Fin n, (i.1 + 1) * u i = ∑ j ∈ s, (j.1 + 1) * d j := by
    intro s; induction s using Finset.induction_on with
    | empty => intro u hu; rw [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hu; subst hu; simp
    | @insert a s ha ih =>
      intro u hu; rw [Finset.prod_insert ha] at hu; rw [Finset.sum_insert ha]
      exact hmul (hpow (dualSWPoly_weightedHomog n (a.1 + 1))) ih u hu
  exact (hmul hC (hpr Finset.univ) f hfd).trans (by rw [zero_add]; exact P.2 d hd)

/-- Partition list of an exponent vector `f : Fin n →₀ ℕ`. -/
def swPartitionOfExp {n : ℕ} (f : Fin n →₀ ℕ) : List ℕ :=
  (List.finRange n).flatMap fun i => List.replicate (f i) (i.val + 1)

lemma swPartitionOfExp_sum {n : ℕ} (f : Fin n →₀ ℕ) :
    (swPartitionOfExp f).sum = ∑ j : Fin n, (j.1 + 1) * f j := by
  have hflat : ∀ (L : List (Fin n)),
      (L.flatMap fun i => List.replicate (f i) (i.val + 1)).sum = (L.map fun i => (i.val + 1) * f i).sum := fun L => by
    induction L with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih, mul_comm]
  rw [swPartitionOfExp, hflat, Fin.sum_univ_def]

/-- **Normal-Bundle Stiefel–Whitney Polynomial Evaluation via Tangent Stiefel–Whitney Numbers:**
for every weighted-degree-`n` polynomial `P ∈ swPolyDeg k n`, evaluating `g^*(swPolyMapDeg k N n P)`
on `[M]` equals the exact `𝔽₂`-linear combination of Wu-formula Stiefel–Whitney numbers
`∑ f ∈ (normalToTangentPoly n k P.1).support, swNumber n M (swPartitionOfExp f)`. -/
theorem swPoly_normalGauss_eval_eq_sum_swNumber {n k N : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [BoundarylessManifold (𝓡 n) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) (P : swPolyDeg k n) :
    evalM n M (Mod2CapProduct.cohomologyMap (topSSetMap (normalGaussCont he himm hN)) n
        (swPolyMapDeg k N n P)) =
      ∑ f ∈ (normalToTangentPoly n k P.1).support, swNumber n M (swPartitionOfExp f) := by
  let g := normalGaussCont he himm hN
  let swR : ℕ → Mod2CohomologyRing (TopCat.of M) := fun r =>
    DirectSum.of (fun m => (mod2SingularCohomology m).obj (op (TopCat.of M))) r (swClass n M r)
  have hwu : ∀ r, topToRing M r (bundleSWClass n (TangentSpace (𝓡 n) (M := M)) r) = swR r := fun r => by
    rw [topToRing_apply, wu_theorem_tangentBundle n M r]
  have hdual : ∀ r, MvPolynomial.aeval (fun j : Fin n => swR (j.1 + 1)) (dualSWPoly n r) =
      pullbackAlgHom (TopCat.ofHom g) (topToRing (Grassmannian k N) r (bundleSWClass k (TautFiber k N) r)) := by
    intro r; induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero => rw [dualSWPoly_zero, map_one, bundleSWClass_zero, topToRing_one, map_one]
      | succ r' =>
        have hwhit := congrArg (topToRing M (r' + 1)) (normalGauss_sw_whitney_inv he himm hN (r' + 1))
        rw [dif_neg (Nat.succ_ne_zero r'), map_zero, map_sum, Fin.sum_univ_succ] at hwhit
        simp only [topToRing_cast, ← topToRing_mul, ← topToRing_pullback] at hwhit
        have hterm0 : topToRing M (0 : Fin (r' + 2)).val
            (bundleSWClass n (TangentSpace (𝓡 n) (M := M)) (0 : Fin (r' + 2)).val) = 1 := by
          change topToRing M 0 (bundleSWClass n (TangentSpace (𝓡 n) (M := M)) 0) = 1
          rw [bundleSWClass_zero, topToRing_one]
        rw [hterm0, one_mul] at hwhit
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at hwhit
        have hsum_eq : pullbackAlgHom (TopCat.ofHom g) (topToRing (Grassmannian k N) (r' + 1) (bundleSWClass k (TautFiber k N) (r' + 1))) =
            ∑ i : Fin (r' + 1), swR (i.val + 1) *
              pullbackAlgHom (TopCat.ofHom g) (topToRing (Grassmannian k N) (r' - i.val) (bundleSWClass k (TautFiber k N) (r' - i.val))) := by
          have hadd : ∀ a b : Mod2CohomologyRing (TopCat.of M), a + b = 0 → a = b := fun a b h => by
            have h2 : b + b = 0 := by
              have : ((1 : ZMod 2) + 1) • b = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
              rwa [add_smul, one_smul] at this
            have h1 := congrArg (· + b) h; rwa [add_assoc, h2, add_zero, zero_add] at h1
          apply hadd
          have hsum_congr :
              ∑ i : Fin (r' + 1), swR (i.val + 1) *
                pullbackAlgHom (TopCat.ofHom g) (topToRing (Grassmannian k N) (r' - i.val) (bundleSWClass k (TautFiber k N) (r' - i.val))) =
              ∑ i : Fin (r' + 1), topToRing M (i.val + 1) (bundleSWClass n (TangentSpace (𝓡 n) (M := M)) (i.val + 1)) *
                pullbackAlgHom (TopCat.ofHom g) (topToRing (Grassmannian k N) (r' + 1 - (i.val + 1))
                  (bundleSWClass k (TautFiber k N) (r' + 1 - (i.val + 1)))) :=
            Finset.sum_congr rfl fun i _ => by rw [hwu (i.val + 1), show r' + 1 - (i.val + 1) = r' - i.val by omega]
          rw [hsum_congr]; exact hwhit
        rw [hsum_eq, dualSWPoly_succ, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ih (r' - i.val) (by omega)]
        congr 1; split_ifs with hi
        · simp
        · rw [map_zero, show swR (i.val + 1) = 0 from by
            have hsub := manifold_cohomology_vanish_gt n M (i.val + 1) (by omega)
            dsimp only [swR]
            rw [@Subsingleton.elim _ hsub (swClass n M (i.val + 1)) 0, map_zero]]
  have hring : pullbackAlgHom (TopCat.ofHom g) (swRingMap k N P.1) =
      MvPolynomial.aeval (fun j : Fin n => swR (j.1 + 1)) (normalToTangentPoly n k P.1) := by
    have hcomp : (MvPolynomial.aeval (fun j : Fin n => swR (j.1 + 1))).comp (normalToTangentPoly n k) =
        (pullbackAlgHom (TopCat.ofHom g)).comp (swRingMap k N) :=
      MvPolynomial.algHom_ext fun j => by
        simp only [AlgHom.comp_apply, normalToTangentPoly, swRingMap, MvPolynomial.aeval_X]
        exact hdual (j.1 + 1)
    exact (AlgHom.congr_fun hcomp P.1).symm
  rw [evalM_eq_manifoldEval, show manifoldEval n M (topCohomologyEquivSingular M n _) =
      evalDegree (TopCat.of M) n (manifoldEval n M) (topToRing M n _) from (evalDegree_of_self _ _ _ _).symm,
    ← topToRing_pullback, topToRing_swPolyMapDeg, hring]
  conv_lhs => rw [(normalToTangentPoly n k P.1).as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hc1 : MvPolynomial.coeff f (normalToTangentPoly n k P.1) = 1 := by
    have h0 := MvPolynomial.mem_support_iff.mp hf
    generalize MvPolynomial.coeff f (normalToTangentPoly n k P.1) = c at h0 ⊢; revert c h0; decide
  rw [MvPolynomial.aeval_monomial, hc1, map_one, one_mul]
  have hprod : f.prod (fun j e => swR (j.val + 1) ^ e) = ((swPartitionOfExp f).map swR).prod := by
    have hflat : ∀ (L : List (Fin n)),
        ((L.flatMap fun i => List.replicate (f i) (i.val + 1)).map swR).prod = (L.map fun i => swR (i.val + 1) ^ f i).prod := fun L => by
      induction L with | nil => rfl | cons a t ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]
    rw [swPartitionOfExp, hflat, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_def]
  rw [hprod]; rfl

/-- Concrete low-degree check: `dualSWPoly 2 0 = 1`, `dualSWPoly 2 1 = w₁`, and
`dualSWPoly 2 2 = w₁² + w₂`. -/
theorem dualSWPoly_sanity :
    dualSWPoly 2 0 = (1 : MvPolynomial (Fin 2) (ZMod 2)) ∧
    dualSWPoly 2 1 = (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ∧
    dualSWPoly 2 2 = (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + MvPolynomial.X 1 := by
  refine ⟨dualSWPoly_zero 2, ?_, ?_⟩
  · simp [dualSWPoly_succ, dualSWPoly_zero]
  · simp [dualSWPoly_succ, dualSWPoly_zero, Fin.sum_univ_two, pow_two]

end SymmetryPhysics.Topology.GeometricBordism.NormalBundleWhitney
