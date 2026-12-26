/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.RealRelativeCohomology
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.OrientedAtlasCohomologyBridges

/-!
# Fundamental-Class Integration Pairing on Compact Oriented Smooth Manifolds

Proves that differential-form integration against an oriented atlas agrees with Kronecker
evaluation of the de Rham class against the integral fundamental class:

1. **Single-chart Kuhn cube pairing (`integralForm_eq_realKronecker_single_cube`):**
   for a top-degree form `η` supported inside a chart cube `e⁻¹(y₀ + r • (-1, 1)^d)`, pushing the
   Kuhn triangulation `kuhnChain d` into `(M, K'ᶜ)` identifies `intHomQuot [M]_O` with
   `(O.sign i : ℤ) • [ψ_* kuhnChain d]` and reduces the Kronecker pairing to `chartIntegral`.
2. **Global pairing (`integralForm_eq_realKronecker_fundamentalClass`):**
   via a smooth partition of unity subordinate to small chart cubes, for every compact Hausdorff
   oriented smooth boundaryless `d`-manifold `(M, O)` and `η : DiffForm (𝓡 d) M d`,
   `integralForm (𝓡 d) (stdBasis d) O η = realKronecker (topSSet M) d (deRhamIntegrationHom d M d [η]) [M]_O`.
3. **Concrete witness (`circle_integralForm_eq_realKronecker_pos`):** on `S¹` with `angleFormSphere`,
   both sides agree and are strictly positive.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

open PoincareDuality Mod2CapProduct IntegralCohomology LocalEuclideanHomology Generators

private lemma intChain_mem_range_subcomplex_of_support {S : SSet.{0}} (A : S.Subcomplex) (m : ℕ)
    (z : IntChain S m) (hsupp : ∀ σ ∈ z.support, σ ∈ A.obj (op ⦋m⦌)) :
    z ∈ LinearMap.range (intChainMap A.ι m) := by
  let lift : {σ // σ ∈ z.support} → A.toSSet _⦋m⦌ := fun b => ⟨b.1, hsupp b.1 b.2⟩
  refine ⟨∑ b ∈ z.support.attach, Finsupp.single (lift b) (z b.1), ?_⟩
  rw [map_sum]; ext τ; rw [Finsupp.finsetSum_apply]
  have hterm : ∀ b : {σ // σ ∈ z.support},
      (intChainMap A.ι m (Finsupp.single (lift b) (z b.1))) τ = if b.1 = τ then z b.1 else 0 := fun b => by
    rw [intChainMap_single, Finsupp.single_apply]; rfl
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  by_cases hτ : τ ∈ z.support
  · rw [Finset.sum_eq_single ⟨τ, hτ⟩ (fun b _ hb => if_neg fun h : b.1 = τ => hb (Subtype.ext h))
      (fun h => absurd (Finset.mem_attach _ _) h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h : b.1 = τ => hτ (h ▸ b.2), Finsupp.notMem_support_iff.mp hτ]

/-! ### 1. Single-Chart Pairing via the Kuhn Fundamental Cycle -/

private def cubeOpenBox (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨(fun v => (4 / 3 : ℝ) • v) '' openUnitCube d, by
    rw [show (fun v => (4 / 3 : ℝ) • v) '' openUnitCube d = (fun v : EuclideanSpace ℝ (Fin d) => (3 / 4 : ℝ) • v) ⁻¹' openUnitCube d by
      ext v; constructor
      · rintro ⟨w, hw, rfl⟩; change (3 / 4 : ℝ) • ((4 / 3 : ℝ) • w) ∈ openUnitCube d; rw [smul_smul]; norm_num; exact hw
      · intro hv; refine ⟨(3 / 4 : ℝ) • v, hv, ?_⟩; change (4 / 3 : ℝ) • ((3 / 4 : ℝ) • v) = v; rw [smul_smul]; norm_num]
    exact (isOpen_openUnitCube d).preimage (by fun_prop)⟩

private lemma closedUnitCube_subset_cubeOpenBox (d : ℕ) : closedUnitCube d ⊆ (cubeOpenBox d : Set _) := fun v hv =>
  ⟨(3 / 4 : ℝ) • v, fun j => by change (3 / 4 : ℝ) * v j ∈ Set.Ioo (-1 : ℝ) 1; constructor <;> linarith [(hv j).1, (hv j).2],
    by change (4 / 3 : ℝ) • ((3 / 4 : ℝ) • v) = v; rw [smul_smul]; norm_num⟩

private lemma exists_scaledChartForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hCube : (fun v => y₀ + (2 * r) • v) '' closedUnitCube d ⊆ e.target)
    (η : DiffForm (𝓡 d) M d)
    (hsupp : formTsupport (𝓡 d) η ⊆ e.source ∩ e ⁻¹' ((fun v => y₀ + r • v) '' openUnitCube d)) :
    ∃ η_cube : DiffForm (𝓡 d) (EuclideanSpace ℝ (Fin d)) d,
      (∀ v ∈ (cubeOpenBox d : Set _),
        η_cube v = ((3 / 2) * r) ^ d • formInChart (𝓡 d) η e (y₀ + ((3 / 2) * r) • v)) ∧
      formTsupport (𝓡 d) η_cube ⊆ openUnitCube d ∧
      (∫ y in (e.extend (𝓡 d)).target, (formInChart (𝓡 d) η e y) (stdBasis d)) =
        ∫ v : EuclideanSpace ℝ (Fin d), η_cube v (stdBasis d) := by
  let cscale : ℝ := (3 / 2) * r
  have hcscale_pos : 0 < cscale := by positivity
  have hscale_tgt : ∀ v ∈ (cubeOpenBox d : Set _), y₀ + cscale • v ∈ e.target := fun v ⟨w, hw, h⟩ => by
    rw [← h]; refine hCube ⟨w, openUnitCube_subset_closedUnitCube d hw, ?_⟩
    change y₀ + (2 * r) • w = y₀ + cscale • ((4 / 3 : ℝ) • w); rw [smul_smul]; congr 2; dsimp only [cscale]; ring
  have haff_cd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin d) => y₀ + cscale • w) := by fun_prop
  have hvanish_out : ∀ u, u ∉ (fun w : EuclideanSpace ℝ (Fin d) => (2 / 3 : ℝ) • w) '' closedUnitCube d →
      (if u ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (y₀ + cscale • u) else 0) = 0 := fun u hu => by
    by_cases huW : u ∈ (cubeOpenBox d : Set _)
    · rw [if_pos huW]
      have hnot : e.symm (y₀ + cscale • u) ∉ formTsupport (𝓡 d) η := fun hm => hu (by
        rcases (hsupp hm).2 with ⟨w, hw, hxw⟩; dsimp only at hxw
        have h1 : y₀ + r • w = y₀ + cscale • u := hxw.trans (e.right_inv (hscale_tgt u huW))
        refine ⟨w, openUnitCube_subset_closedUnitCube d hw, PiLp.ext fun j => ?_⟩
        have hj : y₀ j + r * w j = y₀ j + cscale * u j := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) h1
        change (2 / 3 : ℝ) * w j = u j; dsimp only [cscale] at hj; nlinarith)
      ext w; change cscale ^ d * ((η (e.symm (y₀ + cscale • u))).compContinuousLinearMap _ w) = 0
      rw [eq_zero_of_notMem_formTsupport (𝓡 d) hnot]; exact mul_zero _
    · rw [if_neg huW]
  let η_cube : DiffForm (𝓡 d) (EuclideanSpace ℝ (Fin d)) d :=
    { toFun := fun v => if v ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (y₀ + cscale • v) else 0
      smooth_in_chart := fun e' he' => by
        rcases Set.mem_singleton_iff.mp he' with rfl
        have hloc : ∀ v : EuclideanSpace ℝ (Fin d), ContDiffAt ℝ ∞
            (fun u => if u ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (y₀ + cscale • u) else 0) v := fun v => by
          by_cases hv : v ∈ (cubeOpenBox d : Set _)
          · exact ((((η.smooth_in_chart e he).contDiffAt (IsOpen.mem_nhds
                (by simpa [OpenPartialHomeomorph.extend_target] using e.open_target)
                (by simpa [OpenPartialHomeomorph.extend_target] using hscale_tgt v hv))).comp v
                haff_cd.contDiffAt).const_smul (cscale ^ d)).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((cubeOpenBox d).isOpen.mem_nhds hv) fun u hu => by dsimp only; rw [if_pos hu]; rfl)
          · have hopen_out : IsOpen ((fun u : EuclideanSpace ℝ (Fin d) => (2 / 3 : ℝ) • u) '' closedUnitCube d)ᶜ :=
              ((isCompact_closedUnitCube d).image (by fun_prop : Continuous (fun u : EuclideanSpace ℝ (Fin d) => (2 / 3 : ℝ) • u))).isClosed.isOpen_compl
            have hv_out : v ∈ ((fun u : EuclideanSpace ℝ (Fin d) => (2 / 3 : ℝ) • u) '' closedUnitCube d)ᶜ := fun ⟨w, hw, hwv⟩ =>
              hv (hwv ▸ closedUnitCube_subset_cubeOpenBox d fun j => by
                change (2 / 3 : ℝ) * w j ∈ Set.Icc (-1 : ℝ) 1; constructor <;> linarith [(hw j).1, (hw j).2])
            exact (contDiffAt_const (c := (0 : ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin d)) ℝ (Fin d)))).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hopen_out.mem_nhds hv_out) fun u hu => hvanish_out u hu)
        refine (contDiff_iff_contDiffAt.mpr hloc).contDiffOn.congr fun y _ => ?_
        have hctd : chartTangentDeriv (𝓡 d) (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) y = ContinuousLinearMap.id ℝ _ := by
          unfold chartTangentDeriv
          have hfun : ((𝓡 d).extendCoordChange (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d)))
              (chartAt (EuclideanSpace ℝ (Fin d)) (((OpenPartialHomeomorph.refl _).extend (𝓡 d)).symm y)) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := rfl
          rw [hfun, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, fderiv_id]; rfl
        ext w; change (if y ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (y₀ + cscale • y) else 0)
          (fun j => chartTangentDeriv (𝓡 d) (OpenPartialHomeomorph.refl _) y (w j)) = _; rw [hctd]; rfl }
  refine ⟨η_cube, fun v hv => by
      change (if v ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (y₀ + cscale • v) else 0) = _
      rw [if_pos hv], ?_, ?_⟩
  · have hsub : formSupport (𝓡 d) η_cube ⊆ (fun u : EuclideanSpace ℝ (Fin d) => (2 / 3 : ℝ) • u) '' closedUnitCube d :=
      fun u hu => by by_contra hnot; exact hu (hvanish_out u hnot)
    exact (closure_minimal hsub ((isCompact_closedUnitCube d).image
      (by fun_prop : Continuous (fun u : EuclideanSpace ℝ (Fin d) => (2 / 3 : ℝ) • u))).isClosed).trans
      fun _ ⟨w, hw, h⟩ => h ▸ fun j => by change (2 / 3 : ℝ) * w j ∈ Set.Ioo (-1 : ℝ) 1; constructor <;> linarith [(hw j).1, (hw j).2]
  · let aff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v => y₀ + cscale • v
    have haff_inj : Set.InjOn aff (cubeOpenBox d : Set _) := fun _ _ _ _ h => smul_right_injective _ hcscale_pos.ne' (add_left_cancel h)
    have haff_fd : ∀ v ∈ (cubeOpenBox d : Set _),
        HasFDerivWithinAt aff (cscale • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (cubeOpenBox d : Set _) v := fun v _ => by
      have h : HasFDerivAt aff (0 + cscale • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) v :=
        (hasFDerivAt_const y₀ v).add ((hasFDerivAt_id v).const_smul cscale)
      rw [zero_add] at h; exact h.hasFDerivWithinAt
    have hdet_c : |(cscale • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).det| = cscale ^ d := by
      change |LinearMap.det (cscale • LinearMap.id)| = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hcscale_pos d)]
    have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume (cubeOpenBox d).isOpen.measurableSet haff_fd haff_inj
      (fun y => (formInChart (𝓡 d) η e y) (stdBasis d))
    simp_rw [hdet_c, smul_eq_mul] at hchg
    have hW_eq : ∫ v : EuclideanSpace ℝ (Fin d), η_cube v (stdBasis d) =
        ∫ v in (cubeOpenBox d : Set _), cscale ^ d * (formInChart (𝓡 d) η e (aff v)) (stdBasis d) := by
      rw [← setIntegral_univ, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (Set.subset_univ (cubeOpenBox d : Set _)) (Filter.Eventually.of_forall fun v hv => by
          change (if v ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (aff v) else 0) (stdBasis d) = 0
          rw [if_neg hv.2]; rfl)]
      exact setIntegral_congr_fun (cubeOpenBox d).isOpen.measurableSet fun v hv => by
        change (if v ∈ (cubeOpenBox d : Set _) then cscale ^ d • formInChart (𝓡 d) η e (aff v) else 0) (stdBasis d) = _
        rw [if_pos hv]; rfl
    rw [hW_eq, ← hchg]
    have himg_sub : aff '' (cubeOpenBox d : Set _) ⊆ (e.extend (𝓡 d)).target := fun _ ⟨v, hv, h⟩ => by
      rw [← h]; simpa [OpenPartialHomeomorph.extend_target] using hscale_tgt v hv
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_extend_target (𝓡 d) (by rw [ModelWithCorners.Boundaryless.range_eq_univ]; exact isClosed_univ) e).nullMeasurableSet
      himg_sub (Filter.Eventually.of_forall fun y ⟨hy_tgt, hy_not⟩ => ?_)
    have hnot_η : (e.extend (𝓡 d)).symm y ∉ formTsupport (𝓡 d) η := fun hm => hy_not (by
      rcases (hsupp hm).2 with ⟨w, hw, hxw⟩; dsimp only at hxw
      have hy_eq : y₀ + r • w = y := hxw.trans (e.right_inv (by simpa [OpenPartialHomeomorph.extend_target] using hy_tgt))
      refine ⟨(2 / 3 : ℝ) • w, closedUnitCube_subset_cubeOpenBox d (fun j => by
        change (2 / 3 : ℝ) * w j ∈ Set.Icc (-1 : ℝ) 1; constructor <;> linarith [(hw j).1, (hw j).2]), ?_⟩
      change y₀ + cscale • ((2 / 3 : ℝ) • w) = y; rw [smul_smul, show cscale * (2 / 3) = r by dsimp only [cscale]; ring]; exact hy_eq)
    change ((η ((e.extend (𝓡 d)).symm y)).compContinuousLinearMap _ (stdBasis d)) = 0
    rw [eq_zero_of_notMem_formTsupport (𝓡 d) hnot_η]; rfl

private lemma integralForm_eq_realKronecker_single_cube {d : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (O : OrientedAtlas (𝓡 d) M) (i : O.ι)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hCube : (fun v => y₀ + (2 * r) • v) '' closedUnitCube d ⊆ (O.chart i).target)
    (η : DiffForm (𝓡 d) M d)
    (hsupp : formTsupport (𝓡 d) η ⊆ (O.chart i).source ∩ (O.chart i) ⁻¹' ((fun v => y₀ + r • v) '' openUnitCube d)) :
    integralForm (𝓡 d) (stdBasis d) O η =
      realKronecker (topSSet M) d
        (deRhamIntegrationHom d M d (deRhamMk (𝓡 d) M η (extDeriv_top_eq_zero η)))
        (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O)) := by
  let e := O.chart i; have he := O.mem_atlas i
  let K' : Set M := chartClosedCube e y₀ r
  have hK'c : IsClosed K' := isClosed_chartClosedCube e y₀ r hCube
  let U₀ : Opens M := ⟨K'ᶜ, hK'c.isOpen_compl⟩
  let A_top := subspaceSubcomplex M (U₀ : Set M); let A_sm := smoothSubcomplex d M (U₀ : Set M)
  have hRelBij : Bijective (realRelCohomologyMap (S₁ := smoothSSet d M) (S₂ := topSSet M)
      (A₁ := A_sm) (A₂ := A_top) (smoothSSet d M).ι le_rfl d) :=
    realToSmoothSingRel_bijective_of_open_compl_cube e he y₀ hr hCube d
  have hη_zero_U₀ : ∀ x ∈ (U₀ : Set M), η x = 0 := fun x hx =>
    eq_zero_of_notMem_formTsupport (𝓡 d) fun hm => hx ⟨(hsupp hm).1, by
      rcases (hsupp hm).2 with ⟨v, hv, hxv⟩; exact ⟨v, openUnitCube_subset_closedUnitCube d hv, hxv⟩⟩
  let s_rel : RealRelCohomology (smoothSSet d M) A_sm d :=
    realRelCohomologyMk (smoothSSet d M) A_sm d
      ⟨deRhamToSmoothCochain d M d η,
       ⟨fun σ => by
          rcases σ.1.2 with ⟨V, g, hV, hsub, hg, heq⟩
          change integrateOverSimplex η σ.1 = 0
          rw [integrateOverSimplex_eq_of_ext η σ.1 heq]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
          unfold simplexIntegrand; rw [hη_zero_U₀ (g x) (by rw [heq x hx]; exact σ.2 ⟨_, rfl⟩)]; rfl,
        by change realCoboundary _ d (deRhamToSmoothCochain d M d η) = 0
           rw [← deRhamToSmoothCochain_extDeriv, extDeriv_top_eq_zero, map_zero]⟩⟩
  obtain ⟨c_rel, hc_rel⟩ := hRelBij.2 s_rel
  have hc_abs : realRelToAbs (topSSet M) A_top d c_rel =
      deRhamIntegrationHom d M d (deRhamMk (𝓡 d) M η (extDeriv_top_eq_zero η)) := by
    apply (realToSmoothSing_bijective_compact d M d).1
    rw [realToSmoothSing_deRhamIntegrationHom]
    have hnat : realToSmoothSing d M d (realRelToAbs (topSSet M) A_top d c_rel) =
        realRelToAbs (smoothSSet d M) A_sm d (realRelCohomologyMap (smoothSSet d M).ι (le_refl A_sm) d c_rel) :=
      Quotient.inductionOn' c_rel fun _ => rfl
    rw [hnat, hc_rel]; rfl
  rw [← hc_abs, ← realRelKronecker_intHomQuot (topSSet M) A_top d c_rel]
  let W : Opens (EuclideanSpace ℝ (Fin d)) := cubeOpenBox d
  have hclosed_W : closedUnitCube d ⊆ (W : Set _) := closedUnitCube_subset_cubeOpenBox d
  let cscale : ℝ := (3 / 2) * r
  have hcscale_pos : 0 < cscale := by positivity
  have hscale_tgt : ∀ v ∈ (W : Set _), y₀ + cscale • v ∈ e.target := fun v ⟨w, hw, h⟩ => by
    rw [← h]; refine hCube ⟨w, openUnitCube_subset_closedUnitCube d hw, ?_⟩
    change y₀ + (2 * r) • w = y₀ + cscale • ((4 / 3 : ℝ) • w)
    rw [smul_smul]; congr 2; dsimp only [cscale]; ring
  let ψW : ↥W → M := fun v => e.symm (y₀ + cscale • v.1)
  have haff_cd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin d) => y₀ + cscale • w) := by fun_prop
  have hψW_sm : ContMDiff (𝓡 d) (𝓡 d) ∞ ψW := fun v =>
    (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) (hscale_tgt v.1 v.2)).comp v
      (haff_cd.contMDiff.comp (contMDiff_opens_val W) v)
  have hψW_maps : Set.MapsTo ψW (Subtype.val ⁻¹' (openUnitCube d)ᶜ) (U₀ : Set M) := fun v hv hK => hv (by
    have h1 : y₀ + cscale • v.1 ∈ (fun w => y₀ + r • w) '' closedUnitCube d := by
      have hk : e (e.symm (y₀ + cscale • v.1)) ∈ (fun w => y₀ + r • w) '' closedUnitCube d := hK.2
      rwa [e.right_inv (hscale_tgt v.1 v.2)] at hk
    rcases h1 with ⟨w, hw, hvw⟩
    intro j; have hj := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) hvw
    change y₀ j + r * w j = y₀ j + cscale * v.1 j at hj
    have hvj : v.1 j = (2 / 3) * w j := by dsimp only [cscale] at hj; nlinarith
    rw [hvj]; constructor <;> linarith [(hw j).1, (hw j).2])
  have hkuhn_in_W : ∀ π : Equiv.Perm (Fin d), ∀ t : stdSimplex ℝ (Fin (d + 1)),
      ((TopCat.of (EuclideanSpace ℝ (Fin d))).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)) t ∈ (W : Set _) := fun π t =>
    hclosed_W fun j => by
      change ∑ k : Fin (d + 1), t.1 k * kuhnVertex d π k j ∈ Set.Icc (-1 : ℝ) 1
      have hlo : ∑ k : Fin (d + 1), (-1 : ℝ) * t.1 k ≤ ∑ k : Fin (d + 1), t.1 k * kuhnVertex d π k j :=
        Finset.sum_le_sum fun k _ => by
          have : (-1 : ℝ) ≤ kuhnVertex d π k j := by unfold kuhnVertex; split_ifs <;> norm_num
          nlinarith [t.2.1 k]
      have hhi : ∑ k : Fin (d + 1), t.1 k * kuhnVertex d π k j ≤ ∑ k : Fin (d + 1), (1 : ℝ) * t.1 k :=
        Finset.sum_le_sum fun k _ => by
          have : kuhnVertex d π k j ≤ 1 := by unfold kuhnVertex; split_ifs <;> norm_num
          nlinarith [t.2.1 k]
      rw [← Finset.mul_sum, t.2.2, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩
  let kuhnWSimplex (π : Equiv.Perm (Fin d)) : (topSSet ↥W) _⦋d⦌ :=
    ((TopCat.of ↥W).toSSetObjEquiv (op ⦋d⦌)).symm
      ⟨fun t => ⟨((TopCat.of _).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)) t, hkuhn_in_W π t⟩,
        ((TopCat.of _).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)).continuous.subtype_mk _⟩
  let kuhnWSmoothSimplex (π : Equiv.Perm (Fin d)) : (smoothSSet d ↥W : SSet.{0}) _⦋d⦌ :=
    ⟨kuhnWSimplex π, by
      let V : Set (EuclideanSpace ℝ (Fin d)) := kuhnMap d π ⁻¹' (W : Set _)
      have hkuhn_cd : ContDiff ℝ ∞ (kuhnMap d π) := contDiff_const.add (kuhnLinear d π).contDiff
      have hV : IsOpen V := W.isOpen.preimage hkuhn_cd.continuous
      let gK : EuclideanSpace ℝ (Fin d) → ↥W := fun x =>
        if hx : kuhnMap d π x ∈ (W : Set _) then ⟨kuhnMap d π x, hx⟩ else ⟨0, hclosed_W (fun _ => by simp)⟩
      refine ⟨V, gK, hV,
        fun x hx => by
          change kuhnMap d π x ∈ (W : Set _)
          rw [show kuhnMap d π x = ((TopCat.of _).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)) (euclidToStdSimp d ⟨x, hx⟩) from
            PiLp.ext (kuhnMap_eq_barySum d π x)]
          exact hkuhn_in_W π (euclidToStdSimp d ⟨x, hx⟩),
        fun x hx => by
          rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
          exact (hkuhn_cd.contMDiff x).contMDiffWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx)) fun z hz => by
              change (gK z).1 = kuhnMap d π z; dsimp only [gK]; rw [dif_pos (show kuhnMap d π z ∈ (W : Set _) from hz)])
            (by change (gK x).1 = kuhnMap d π x; dsimp only [gK]; rw [dif_pos (show kuhnMap d π x ∈ (W : Set _) from hx)]),
        fun x hx => by
          have hm : kuhnMap d π x ∈ (W : Set _) := by
            rw [show kuhnMap d π x = ((TopCat.of _).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)) (euclidToStdSimp d ⟨x, hx⟩) from
              PiLp.ext (kuhnMap_eq_barySum d π x)]
            exact hkuhn_in_W π (euclidToStdSimp d ⟨x, hx⟩)
          apply Subtype.ext
          change (gK x).1 = ((TopCat.of _).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)) (euclidToStdSimp d ⟨x, hx⟩)
          dsimp only [gK]; rw [dif_pos hm]; exact PiLp.ext (kuhnMap_eq_barySum d π x)⟩⟩
  let kuhnWChain : IntChain (topSSet ↥W) d :=
    ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℤ) • intSimplexChain (topSSet ↥W) (kuhnWSimplex π)
  let kuhnWSmChain : IntChain (smoothSSet d ↥W : SSet.{0}) d :=
    ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℤ) • intSimplexChain (smoothSSet d ↥W : SSet.{0}) (kuhnWSmoothSimplex π)
  have hval_kuhnW : intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) d kuhnWChain = kuhnChain d := by
    simp only [kuhnWChain, kuhnChain, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun π _ => by rw [intSimplexChain, intChainMap_single]; rfl
  have hkuhnW_cyc : kuhnWChain ∈ intRelCycles (topSSet ↥W) (subspaceSubcomplex ↥W (Subtype.val ⁻¹' (openUnitCube d)ᶜ)) d := by
    cases d with
    | zero => trivial
    | succ m =>
      have hbd : intBoundary (topSSet (EuclideanSpace ℝ (Fin (m + 1)))) m (kuhnChain (m + 1)) ∈
          LinearMap.range (intChainMap (subspaceSubcomplex _ (openUnitCube (m + 1))ᶜ).ι m) :=
        kuhnChain_mem_relCycles_cube (m + 1)
      rw [← hval_kuhnW, ← intChainMap_boundary] at hbd
      have hsupp_sub : ∀ σ ∈ (intBoundary (topSSet ↥W) m kuhnWChain).support,
          σ ∈ (subspaceSubcomplex ↥W (Subtype.val ⁻¹' (openUnitCube (m + 1))ᶜ)).obj (op ⦋m⦌) := fun σ hσ => by
        let jW := topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, EuclideanSpace ℝ (Fin (m + 1))))
        have hjW_inj : Injective (jW.app (op ⦋m⦌)) := fun a b hab =>
          ((TopCat.of ↥W).toSSetObjEquiv (op ⦋m⦌)).injective (ContinuousMap.ext fun t =>
            Subtype.ext (congrArg (fun f => f t) (((TopCat.of _).toSSetObjEquiv (op ⦋m⦌)).congr_arg hab)))
        have hcoeff : (intChainMap jW m (intBoundary (topSSet ↥W) m kuhnWChain)) (jW.app (op ⦋m⦌) σ) ≠ 0 := by
          change (Finsupp.mapDomain (jW.app (op ⦋m⦌)) _) _ ≠ 0
          rw [Finsupp.mapDomain_apply hjW_inj]; exact Finsupp.mem_support_iff.mp hσ
        rcases hbd with ⟨a, ha⟩; rw [← ha] at hcoeff
        have hmem_img : jW.app (op ⦋m⦌) σ ∈ (subspaceSubcomplex _ (openUnitCube (m + 1))ᶜ).obj (op ⦋m⦌) := by
          by_contra hnot; apply hcoeff
          exact Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by rw [map_add, Finsupp.add_apply, h1, h2, add_zero]) fun τ c => by
            rw [intChainMap_single, Finsupp.single_apply, if_neg fun heq => hnot (by rw [← heq]; exact τ.2)]
        rintro _ ⟨t, rfl⟩; exact hmem_img ⟨t, rfl⟩
      exact intChain_mem_range_subcomplex_of_support _ m _ hsupp_sub
  have hkuhnWSm_cyc : kuhnWSmChain ∈ intRelCycles (smoothSSet d ↥W : SSet.{0}) (smoothSubcomplex d ↥W (Subtype.val ⁻¹' (openUnitCube d)ᶜ)) d := by
    cases d with
    | zero => trivial
    | succ m =>
      have hvalSm : intChainMap (smoothSSet (m + 1) ↥W).ι (m + 1) kuhnWSmChain = kuhnWChain := by
        simp only [kuhnWSmChain, kuhnWChain, map_sum, map_zsmul]
        exact Finset.sum_congr rfl fun π _ => by rw [intSimplexChain, intChainMap_single]; rfl
      have hbd : intBoundary (topSSet ↥W) m kuhnWChain ∈
          LinearMap.range (intChainMap (subspaceSubcomplex ↥W (Subtype.val ⁻¹' (openUnitCube (m + 1))ᶜ)).ι m) :=
        hkuhnW_cyc
      rw [← hvalSm, ← intChainMap_boundary] at hbd
      have hsupp_sub : ∀ σ ∈ (intBoundary (smoothSSet (m + 1) ↥W : SSet.{0}) m kuhnWSmChain).support,
          σ ∈ (smoothSubcomplex (m + 1) ↥W (Subtype.val ⁻¹' (openUnitCube (m + 1))ᶜ)).obj (op ⦋m⦌) := fun σ hσ => by
        have hinj : Injective ((smoothSSet (m + 1) ↥W).ι.app (op ⦋m⦌)) := fun _ _ h => Subtype.ext h
        have hcoeff : (intChainMap (smoothSSet (m + 1) ↥W).ι m (intBoundary _ m kuhnWSmChain)) ((smoothSSet (m + 1) ↥W).ι.app (op ⦋m⦌) σ) ≠ 0 := by
          change (Finsupp.mapDomain ((smoothSSet (m + 1) ↥W).ι.app (op ⦋m⦌)) _) _ ≠ 0
          rw [Finsupp.mapDomain_apply hinj]; exact Finsupp.mem_support_iff.mp hσ
        rcases hbd with ⟨a, ha⟩; rw [← ha] at hcoeff
        by_contra hnot; apply hcoeff
        exact Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by rw [map_add, Finsupp.add_apply, h1, h2, add_zero]) fun τ c => by
          rw [intChainMap_single, Finsupp.single_apply, if_neg fun heq => hnot (by
            change ((smoothSSet (m + 1) ↥W).ι.app (op ⦋m⦌) σ) ∈ (subspaceSubcomplex ↥W (Subtype.val ⁻¹' (openUnitCube (m + 1))ᶜ)).obj (op ⦋m⦌)
            rw [← heq]; exact τ.2)]
      exact intChain_mem_range_subcomplex_of_support _ m _ hsupp_sub
  let ψWC : C(↥W, M) := ⟨ψW, hψW_sm.continuous⟩
  let z_ψ : IntTopRelHomology M (U₀ : Set M) d :=
    intTopRelHomologyMap ψWC hψW_maps d (intRelHomologyMk _ _ d ⟨kuhnWChain, hkuhnW_cyc⟩)
  have hψSm_sub : ∀ m σ, σ ∈ (smoothSubcomplex d ↥W (Subtype.val ⁻¹' (openUnitCube d)ᶜ)).obj m →
      (smoothSSetMap ψW hψW_sm).app m σ ∈ A_sm.obj m :=
    fun _ σ hσ _ ⟨t, ht⟩ => ht ▸ hψW_maps (hσ ⟨t, rfl⟩)
  let z_ψ_sm : IntRelHomology (smoothSSet d M : SSet.{0}) A_sm d :=
    intRelHomologyMap (smoothSSetMap ψW hψW_sm) hψSm_sub d (intRelHomologyMk _ _ d ⟨kuhnWSmChain, hkuhnWSm_cyc⟩)
  have hz_sm_eq : intRelHomologyMap (smoothSSet d M).ι (fun _ _ h => h) d z_ψ_sm = z_ψ := by
    refine congrArg (intRelHomologyMk (topSSet M) A_top d) (Subtype.ext ?_)
    change intChainMap (smoothSSet d M).ι d (intChainMap (smoothSSetMap ψW hψW_sm) d kuhnWSmChain) =
      intChainMap (topSSetMap ψWC) d kuhnWChain
    simp only [kuhnWSmChain, kuhnWChain, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun π _ => by rw [intSimplexChain, intSimplexChain, intChainMap_single, intChainMap_single, intChainMap_single]; rfl
  have hfund_eq : intHomQuot (topSSet M) A_top d (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O)) =
      (O.sign i : ℤ) • z_ψ := by
    have hy₀_tgt : y₀ ∈ e.target := hCube ⟨0, fun _ => by simp, by simp⟩
    let x₀ : M := e.symm y₀
    have hx₀K : x₀ ∈ K' := ⟨e.map_target hy₀_tgt, 0, fun _ => by simp, by simp [x₀, e.right_inv hy₀_tgt]⟩
    have hK'sub : K' ⊆ e.source := fun _ h => h.1
    have hK'conv : Convex ℝ (e '' K') := by
      have heK : e '' K' = (fun v => y₀ + r • v) '' closedUnitCube d := by
        ext y; constructor
        · rintro ⟨x, ⟨hx, v, hv, hxv⟩, rfl⟩; exact ⟨v, hv, hxv⟩
        · rintro ⟨v, hv, rfl⟩
          have hmem : y₀ + r • v ∈ e.target := hCube ⟨(1 / 2 : ℝ) • v, fun j => by
            change (1 / 2 : ℝ) * v j ∈ Set.Icc (-1 : ℝ) 1; constructor <;> linarith [(hv j).1, (hv j).2],
            by change y₀ + (2 * r) • ((1 / 2 : ℝ) • v) = y₀ + r • v; rw [smul_smul]; congr 2; ring⟩
          exact ⟨e.symm (y₀ + r • v), ⟨e.map_target hmem, v, hv, (e.right_inv hmem).symm⟩, e.right_inv hmem⟩
      rw [heK]; rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
      exact ⟨a • v₁ + b • v₂, convex_closedUnitCube d hv₁ hv₂ ha hb hab, by
        ext j; change y₀ j + r * (a * v₁ j + b * v₂ j) = a * (y₀ j + r * v₁ j) + b * (y₀ j + r * v₂ j); linear_combination -y₀ j * hab⟩
    apply (intRelHomology_chart_convex_iso_point e hK'c.isCompact hK'sub hK'conv hx₀K d).1
    apply (intChartLocalHomologyEquiv e hx₀K.1 d).injective
    have hL : intLocalRestrictMap x₀ hx₀K d (intHomQuot (topSSet M) A_top d
        (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O))) =
        (O.sign i : ℤ) • (intChartLocalHomologyEquiv e hx₀K.1 d).symm (intEuclidStdGen d) := by
      have h1 : intLocalRestrictMap x₀ hx₀K d (intHomQuot (topSSet M) A_top d
          (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O))) =
          intLocalHomologyMap M x₀ d (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O)) :=
        Quotient.inductionOn' (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O)) fun c =>
          congrArg (intRelHomologyMk _ _ d) (Subtype.ext (by
            change intChainMap (topSSetMap (ContinuousMap.id M)) d c.1 = c.1
            exact Finsupp.induction_linear c.1 (by simp)
              (fun _ _ ha hb => by rw [map_add, ha, hb]) fun _ _ => by rw [intChainMap_single]; rfl))
      rw [h1, intLocalHomologyMap_fundamentalClass, orientedAtlasToIntManifoldOrientation_localGen_eq_chart O i hx₀K.1]; rfl
    rw [hL, map_zsmul, map_zsmul, map_zsmul, LinearEquiv.apply_symm_apply]; congr 1
    let ψLift : C(↥W, ↥e.source) := ⟨fun v => ⟨ψW v, e.map_target (hscale_tgt v.1 v.2)⟩, hψW_sm.continuous.subtype_mk _⟩
    have hψ_maps_x₀ : Set.MapsTo ψWC (Subtype.val ⁻¹' (openUnitCube d)ᶜ) ({x₀}ᶜ : Set M) := fun v hv h0 => by
      have h0' : ψW v = x₀ := Set.mem_singleton_iff.mp h0
      exact hψW_maps hv (h0'.symm ▸ hx₀K)
    have hψ_loc : intLocalRestrictMap x₀ hx₀K d z_ψ =
        intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := ({x₀}ᶜ : Set M))
          ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d
          (intTopRelHomologyMap (A := Subtype.val ⁻¹' (openUnitCube d)ᶜ) (B := Subtype.val ⁻¹' ({x₀}ᶜ : Set M))
            ψLift hψ_maps_x₀ d (intRelHomologyMk _ _ d ⟨kuhnWChain, hkuhnW_cyc⟩)) := by
      refine (intTopRelHomologyMap_comp_apply (h := ψWC) (hh := hψ_maps_x₀) (fun _ => rfl) d _).trans ?_
      exact (intTopRelHomologyMap_comp_apply (h := ψWC) (hh := hψ_maps_x₀) (fun _ => rfl) d _).symm
    let chartShift : C(↥e.source, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun u => e u.1 - e x₀, (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩
    have hchartShift_maps : Set.MapsTo chartShift (Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (puncturedEuclid d) :=
      fun u hu h0 => hu (Set.mem_singleton_iff.mpr (e.injOn u.2 hx₀K.1 (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))
    have hExc : ∀ w : IntTopRelHomology ↥e.source (Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) d,
        intChartLocalHomologyEquiv e hx₀K.1 d (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M))
          (B := ({x₀}ᶜ : Set M)) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d w) =
        intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := puncturedEuclid d)
          chartShift hchartShift_maps d w := by
      intro w; have hExcM : (e.source)ᶜ ⊆ interior ({x₀}ᶜ : Set M) := by
        rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx₀K.1)
      unfold intChartLocalHomologyEquiv; dsimp only [LinearEquiv.trans_apply]
      let eExcM := intTopRelHomology_excision_open e.open_source hExcM d
      rw [show eExcM.symm (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := ({x₀}ᶜ : Set M))
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d w) = w from eExcM.symm_apply_apply w]
      exact Quotient.inductionOn' w fun c => congrArg (intRelHomologyMk (topSSet (EuclideanSpace ℝ (Fin d)))
        (subspaceSubcomplex _ (puncturedEuclid d)) d) (Subtype.ext (by
          change intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) d (intChainMap (topSSetMap _) d c.1) = intChainMap (topSSetMap _) d c.1
          exact Finsupp.induction_linear c.1 (by rw [map_zero, map_zero, map_zero])
            (fun _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb])
            fun _ _ => by rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))
    rw [hψ_loc, hExc]
    let scC : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) := ⟨fun v => cscale • v, by fun_prop⟩
    have hsc_nz : Set.MapsTo scC (puncturedEuclid d) (puncturedEuclid d) := fun v hv h0 => hv (by
      exact Set.mem_singleton_iff.mpr ((smul_eq_zero.mp (Set.mem_singleton_iff.mp h0)).resolve_left hcscale_pos.ne'))
    have hfac_sc : intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := puncturedEuclid d)
        chartShift hchartShift_maps d (intTopRelHomologyMap (A := Subtype.val ⁻¹' (openUnitCube d)ᶜ) (B := Subtype.val ⁻¹' ({x₀}ᶜ : Set M))
          ψLift hψ_maps_x₀ d (intRelHomologyMk _ _ d ⟨kuhnWChain, hkuhnW_cyc⟩)) =
        intTopRelHomologyMap scC hsc_nz d (intTopRelHomologyMap (A := (openUnitCube d)ᶜ) (B := puncturedEuclid d)
          (ContinuousMap.id _) (fun x hx h0 => hx (by rw [show x = 0 from Set.mem_singleton_iff.mp h0]; exact zero_mem_openUnitCube d)) d
          (kuhnCubeRelClass d)) := by
      have hW_punc : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, EuclideanSpace ℝ (Fin d)))
          (Subtype.val ⁻¹' (openUnitCube d)ᶜ) (puncturedEuclid d) :=
        fun v hv h0 => hv (by rw [show v.1 = 0 from Set.mem_singleton_iff.mp h0]; exact zero_mem_openUnitCube d)
      have hscW_punc : Set.MapsTo (scC.comp ⟨Subtype.val, continuous_subtype_val⟩)
          (Subtype.val ⁻¹' (openUnitCube d)ᶜ) (puncturedEuclid d) := fun v hv => hsc_nz (hW_punc hv)
      refine (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' (openUnitCube d)ᶜ)
        (B := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (C := puncturedEuclid d)
        (f := ψLift) (g := chartShift) (h := scC.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := hψ_maps_x₀) (hg := hchartShift_maps) (hh := hscW_punc)
        (fun v => by change e (e.symm (y₀ + cscale • v.1)) - e (e.symm y₀) = cscale • v.1
                     rw [e.right_inv (hscale_tgt v.1 v.2), e.right_inv hy₀_tgt, add_sub_cancel_left]) d _).trans ?_
      refine (intTopRelHomologyMap_comp_apply (X := ↥W) (Y := EuclideanSpace ℝ (Fin d)) (Z := EuclideanSpace ℝ (Fin d))
        (A := Subtype.val ⁻¹' (openUnitCube d)ᶜ) (B := puncturedEuclid d) (C := puncturedEuclid d)
        (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := scC)
        (h := scC.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := hW_punc) (hg := hsc_nz) (hh := hscW_punc) (fun _ => rfl) d _).symm.trans ?_
      congr 1; apply congrArg (intRelHomologyMk (topSSet (EuclideanSpace ℝ (Fin d))) (subspaceSubcomplex _ (puncturedEuclid d)) d)
      apply Subtype.ext
      change intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) d kuhnWChain =
        intChainMap (topSSetMap (ContinuousMap.id (EuclideanSpace ℝ (Fin d)))) d (kuhnChain d)
      rw [hval_kuhnW]
      have hid_kuhn : intChainMap (topSSetMap (ContinuousMap.id (EuclideanSpace ℝ (Fin d)))) d (kuhnChain d) = kuhnChain d :=
        Finsupp.induction_linear (kuhnChain d) (by simp) (fun _ _ ha hb => by rw [map_add, ha, hb])
          fun _ _ => by rw [intChainMap_single]; rfl
      exact hid_kuhn.symm
    rw [hfac_sc, kuhnCubeRelClass_to_punctured_eq_intEuclidStdGen d]
    have hhom : intTopRelHomologyMap scC hsc_nz d = intTopRelHomologyMap (A := puncturedEuclid d) (B := puncturedEuclid d)
        (ContinuousMap.id (EuclideanSpace ℝ (Fin d))) (fun _ h => h) d :=
      intTopRelHomologyMap_eq_of_pairHomotopy (A := puncturedEuclid d) (B := puncturedEuclid d)
        (hf := hsc_nz) (hg := fun _ h => h)
        ⟨{ toFun := fun ⟨t, v⟩ => ((1 - (t : ℝ)) * cscale + (t : ℝ)) • v
           continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
             (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
           map_zero_left := fun _ => by simp [scC]
           map_one_left := fun _ => by simp },
         fun t v hv h0 => hv (Set.mem_singleton_iff.mpr ((smul_eq_zero.mp (Set.mem_singleton_iff.mp h0)).resolve_left (by
           rcases eq_or_lt_of_le t.2.1 with ht | ht
           · rw [← ht]; linarith
           · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) hcscale_pos.le])))⟩ d
    rw [hhom]; exact Quotient.inductionOn' (intEuclidStdGen d) fun c =>
      congrArg (intRelHomologyMk (topSSet (EuclideanSpace ℝ (Fin d))) (subspaceSubcomplex _ (puncturedEuclid d)) d) (Subtype.ext (by
        change c.1 = intChainMap (topSSetMap (ContinuousMap.id (EuclideanSpace ℝ (Fin d)))) d c.1
        have hid_c : intChainMap (topSSetMap (ContinuousMap.id (EuclideanSpace ℝ (Fin d)))) d c.1 = c.1 :=
          Finsupp.induction_linear c.1 (by simp) (fun _ _ ha hb => by rw [map_add, ha, hb]) fun _ _ => by rw [intChainMap_single]; rfl
        exact hid_c.symm))
  rw [hfund_eq, map_zsmul, ← hz_sm_eq, ← realRelKronecker_pairMap (smoothSSet d M).ι (le_refl A_sm) d c_rel z_ψ_sm, hc_rel]
  obtain ⟨η_cube, hη_cube_eq, hsupp_cube, hint_cube⟩ := exists_scaledChartForm e he y₀ hr hCube η hsupp
  have hpair_eval : realRelKronecker (smoothSSet d M : SSet.{0}) A_sm d s_rel z_ψ_sm =
      ∑ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤ) : ℝ) * integrateOverSimplex η_cube (kuhnSmoothSimplex d π) := by
    change realKroneckerChain (smoothSSet d M : SSet.{0}) d (deRhamToSmoothCochain d M d η)
      (intChainMap (smoothSSetMap ψW hψW_sm) d kuhnWSmChain) = _
    simp only [kuhnWSmChain, map_sum, map_zsmul, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun π _ => ?_; congr 1
    rw [intSimplexChain, intChainMap_single, realKroneckerChain_single, Int.cast_one, one_mul]
    change integrateOverSimplex η ((smoothSSetMap ψW hψW_sm).app (op ⦋d⦌) (kuhnWSmoothSimplex π)) =
      integrateOverSimplex η_cube (kuhnSmoothSimplex d π)
    let g₁ : EuclideanSpace ℝ (Fin d) → M := fun x => e.symm (y₀ + cscale • kuhnMap d π x)
    have hg₁ : ∀ x (hx : x ∈ euclidSimplex d), g₁ x = ((TopCat.of M).toSSetObjEquiv (op ⦋d⦌)
        (((smoothSSetMap ψW hψW_sm).app (op ⦋d⦌) (kuhnWSmoothSimplex π)).1)) (euclidToStdSimp d ⟨x, hx⟩) := fun x hx => by
      change e.symm (y₀ + cscale • kuhnMap d π x) = e.symm (y₀ + cscale • _)
      congr 3; exact PiLp.ext (kuhnMap_eq_barySum d π x)
    rw [integrateOverSimplex_eq_of_ext η _ hg₁,
      integrateOverSimplex_eq_of_ext η_cube (kuhnSmoothSimplex d π) (g := kuhnMap d π) (fun x _ => PiLp.ext (kuhnMap_eq_barySum d π x))]
    refine setIntegral_congr_fun (isClosed_euclidSimplex d).measurableSet fun x hx => ?_
    have hkW : kuhnMap d π x ∈ (W : Set _) := by
      rw [show kuhnMap d π x = ((TopCat.of _).toSSetObjEquiv (op ⦋d⦌) (kuhnSimplex d π)) (euclidToStdSimp d ⟨x, hx⟩) from
        PiLp.ext (kuhnMap_eq_barySum d π x)]
      exact hkuhn_in_W π (euclidToStdSimp d ⟨x, hx⟩)
    unfold simplexIntegrand
    have hmf_g₁ : mfderiv (𝓡 d) (𝓡 d) g₁ x =
        (chartTangentDeriv (𝓡 d) e (y₀ + cscale • kuhnMap d π x)).comp (cscale • kuhnLinear d π) := by
      have hcomp_g₁ : g₁ = e.symm ∘ (fun z => y₀ + cscale • kuhnMap d π z) := rfl
      have hfd : HasFDerivAt (fun z => y₀ + cscale • kuhnMap d π z) (cscale • kuhnLinear d π) x := by
        have h := (hasFDerivAt_const y₀ x).add ((hasFDerivAt_kuhnMap d π x).const_smul cscale)
        rw [zero_add] at h; exact h
      have hmd1 : MDifferentiableAt (𝓡 d) (𝓡 d) (fun z => y₀ + cscale • kuhnMap d π z) x := hfd.differentiableAt.mdifferentiableAt
      have hmd2 : MDifferentiableAt (𝓡 d) (𝓡 d) e.symm (y₀ + cscale • kuhnMap d π x) :=
        (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) (hscale_tgt _ hkW) :
          ContMDiffAt (𝓡 d) (𝓡 d) ∞ e.symm _).mdifferentiableAt (by simp)
      rw [hcomp_g₁, mfderiv_comp x hmd2 hmd1, mfderiv_eq_fderiv, hfd.fderiv]
      congr 1; simp only [mfderiv, hmd2, ↓reduceIte]; rfl
    have hmf_k : mfderiv (𝓡 d) (𝓡 d) (kuhnMap d π) x = kuhnLinear d π := by
      rw [mfderiv_eq_fderiv]; exact (hasFDerivAt_kuhnMap d π x).fderiv
    rw [hmf_g₁, hmf_k, hη_cube_eq _ hkW]
    change (formInChart (𝓡 d) η e (y₀ + cscale • kuhnMap d π x)).toMultilinearMap
      (fun j => (fun _ : Fin d => cscale) j • kuhnLinear d π (stdBasis d j)) = _
    rw [MultilinearMap.map_smul_univ]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  rw [hpair_eval, kuhnCycle_integrate_eq_integral η_cube hsupp_cube, zsmul_eq_mul,
    integralForm_of_tsupport_subset_chart (𝓡 d) (stdBasis d) (by rw [ModelWithCorners.Boundaryless.range_eq_univ]; exact isClosed_univ)
      O i η (fun _ h => (hsupp h).1), chartIntegral, hint_cube]

/-! ### 2. Global Fundamental-Class Integration Pairing and `S¹` Witness -/

/-- **Fundamental-Class Integration Pairing:** for every compact Hausdorff oriented smooth
boundaryless `d`-manifold `(M, O)` and top-degree form `η : DiffForm (𝓡 d) M d`,
`∫_M η = ⟨deRhamIntegrationHom [η], [M]_O⟩`. -/
theorem integralForm_eq_realKronecker_fundamentalClass
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (O : OrientedAtlas (𝓡 d) M) (η : DiffForm (𝓡 d) M d) :
    integralForm (𝓡 d) (stdBasis d) O η =
      realKronecker (topSSet M) d
        (deRhamIntegrationHom d M d (deRhamMk (𝓡 d) M η (extDeriv_top_eq_zero η)))
        (intManifoldFundamentalClass d M (orientedAtlasToIntManifoldOrientation O)) := by
  have hsmall : ∀ x : M, ∃ (i : O.ι) (r : ℝ), 0 < r ∧ x ∈ (O.chart i).source ∧
      (fun v => O.chart i x + (2 * r) • v) '' closedUnitCube d ⊆ (O.chart i).target := fun x => by
    obtain ⟨i, hxi⟩ := O.covers x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (O.chart i).open_target (O.chart i x) ((O.chart i).map_source hxi)
    let r : ℝ := ε / (2 * (Real.sqrt d + 1))
    refine ⟨i, r, by positivity, hxi, fun y ⟨v, hv, hy⟩ => hball ?_⟩
    rw [← hy, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hvn : ‖v‖ ≤ Real.sqrt d := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (le_trans (Finset.sum_le_sum (g := fun _ : Fin d => (1 : ℝ)) fun j _ => ?_) (by simp))
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hv j).1, (hv j).2]
    have hden : 0 < Real.sqrt d + 1 := by positivity
    calc 2 * r * ‖v‖ ≤ 2 * r * Real.sqrt d := mul_le_mul_of_nonneg_left hvn (by positivity)
      _ < 2 * r * (Real.sqrt d + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by dsimp [r]; field_simp [hden.ne']
  choose iOf rOf hrOf hsrcOf hcubeOf using hsmall
  let U : M → Set M := fun x => (O.chart (iOf x)).source ∩
    (O.chart (iOf x)) ⁻¹' ((fun v => O.chart (iOf x) x + rOf x • v) '' openUnitCube d)
  have hU_open : ∀ x : M, IsOpen (U x) := fun x => (O.chart (iOf x)).continuousOn.isOpen_inter_preimage
    (O.chart (iOf x)).open_source (by
      rw [show (fun v => O.chart (iOf x) x + rOf x • v) '' openUnitCube d =
          (fun y : EuclideanSpace ℝ (Fin d) => (rOf x)⁻¹ • (y - O.chart (iOf x) x)) ⁻¹' openUnitCube d by
        ext y; constructor
        · rintro ⟨v, hv, rfl⟩; change (rOf x)⁻¹ • ((O.chart (iOf x) x + rOf x • v) - O.chart (iOf x) x) ∈ openUnitCube d
          rw [add_sub_cancel_left, inv_smul_smul₀ (hrOf x).ne']; exact hv
        · intro hy; refine ⟨(rOf x)⁻¹ • (y - O.chart (iOf x) x), hy, ?_⟩
          change O.chart (iOf x) x + rOf x • ((rOf x)⁻¹ • (y - O.chart (iOf x) x)) = y
          rw [smul_inv_smul₀ (hrOf x).ne', add_sub_cancel]]
      exact (isOpen_openUnitCube d).preimage (by fun_prop)
  )
  have hU_cov : Set.univ ⊆ ⋃ x : M, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, hsrcOf x, 0, zero_mem_openUnitCube d, by simp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 d) isClosed_univ U hU_open hU_cov
  have hfin : (Set.ofPred fun x : M => (Function.support (ρ x)).Nonempty).Finite := by
    simpa [inter_univ] using ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  let S := hfin.toFinset
  have hdecomp : η = ∑ x ∈ S, DiffForm.smulFun (ρ x) η := by
    ext p v
    have hsum1 : ∑ x ∈ S, ρ x p = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ fun x hx => by rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨p, hx⟩]
      exact ρ.sum_eq_one (Set.mem_univ p)
    have hpt : (∑ x ∈ S, DiffForm.smulFun (ρ x) η) p v = (∑ x ∈ S, ρ x p) * η p v := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DiffForm.add_apply, ContinuousAlternatingMap.add_apply, ih]; change ρ a p * η p v + _ = _; ring
    rw [hpt, hsum1, one_mul]
  have hmk_sum : deRhamMk (𝓡 d) M η (extDeriv_top_eq_zero η) =
      ∑ x ∈ S, deRhamMk (𝓡 d) M (DiffForm.smulFun (ρ x) η) (extDeriv_top_eq_zero _) := by
    have : ∀ s : Finset M, deRhamMk (𝓡 d) M (∑ x ∈ s, DiffForm.smulFun (ρ x) η) (extDeriv_top_eq_zero _) =
        ∑ x ∈ s, deRhamMk (𝓡 d) M (DiffForm.smulFun (ρ x) η) (extDeriv_top_eq_zero _) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)
    exact (congrArg (fun α : DiffForm (𝓡 d) M d => deRhamMk (𝓡 d) M α (extDeriv_top_eq_zero α)) hdecomp).trans (this S)
  rw [hmk_sum, map_sum, map_sum, LinearMap.sum_apply]
  conv_lhs => rw [hdecomp]
  rw [integralForm_finset_sum (𝓡 d) (stdBasis d) (by rw [ModelWithCorners.Boundaryless.range_eq_univ]; exact isClosed_univ)]
  exact Finset.sum_congr rfl fun x _ => integralForm_eq_realKronecker_single_cube O (iOf x) (O.chart (iOf x) x)
    (hrOf x) (hcubeOf x) (DiffForm.smulFun (ρ x) η) ((formTsupport_smulFun_subset_tsupport (𝓡 d) (ρ x) η).trans (hρ x))

/-- **Concrete Witness on `S¹`:** `∫_{S¹} dθ = ⟨deRhamIntegrationHom [dθ], [S¹]_ℤ⟩ > 0`. -/
theorem circle_integralForm_eq_realKronecker_pos :
    integralForm (𝓡 1) (stdBasis 1) smoothSphereOneOrientedAtlas angleFormSphere =
      realKronecker (topSSet (SmoothSphere 1)) 1
        (deRhamIntegrationHom 1 (SmoothSphere 1) 1 (deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere))
        (intManifoldFundamentalClass 1 (SmoothSphere 1) (orientedAtlasToIntManifoldOrientation smoothSphereOneOrientedAtlas)) ∧
    0 < realKronecker (topSSet (SmoothSphere 1)) 1
        (deRhamIntegrationHom 1 (SmoothSphere 1) 1 (deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere))
        (intManifoldFundamentalClass 1 (SmoothSphere 1) (orientedAtlasToIntManifoldOrientation smoothSphereOneOrientedAtlas)) := by
  have heq := integralForm_eq_realKronecker_fundamentalClass 1 (SmoothSphere 1) smoothSphereOneOrientedAtlas angleFormSphere
  exact ⟨heq, heq ▸ smoothSphereOne_integralForm_angleForm_pos⟩

end SymmetryPhysics.Topology.GeometricBordism
