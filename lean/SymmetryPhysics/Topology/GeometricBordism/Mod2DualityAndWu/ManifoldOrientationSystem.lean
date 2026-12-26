/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.MayerVietorisDualityData
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ManifoldFundamentalClass

/-!
# Mod-2 Orientation System on Topological Manifolds and Directed-Union Duality

Building unconditionally on `MayerVietorisDualityData` and `ManifoldFundamentalClass`, this module
provides:

1. **Local compactness and local fundamental classes for all compact subsets**
   (`manifoldLocallyCompactSpace`, `hasLocalFundClass_of_isCompact`): every Hausdorff `d`-manifold
   `M` (`ChartedSpace (EuclideanSpace ℝ (Fin d)) M`) is locally compact and satisfies
   `HasLocalFundClass d M K` for every compact `K ⊆ M`.
2. **Canonical mod-2 orientation system (`manifoldOrientationSystem d M`):** for every Hausdorff
   `d`-manifold `M` (compact or noncompact), constructs `Mod2OrientationSystem M d` (with
   non-vanishing singleton classes `fundClass_singleton_ne_zero`) and proves that on compact `M`
   its global fundamental class matches `manifoldFundamentalClass d M` under
   `topHomologyEquivMod2` (`topHomologyEquivMod2_globalFundClass`).
3. **Directed-union and monotone-union duality (`dualityMap_directedUnion_bijective`,
   `dualityMap_iUnion_bijective`):** if `dualityMap O (U i)` is bijective along a directed family
   (in particular an increasing `ℕ`-indexed chain) of open sets, then it is bijective on `⋃ i, U i`.
4. **Homeomorphism invariance of `dualityMap` (`dualityMap_bijective_of_openHomeomorph`):**
   a homeomorphism `φ : ↥U ≃ₜ ↥V` between open subsets of Hausdorff `d`-manifolds transports
   bijectivity of `dualityMap` for their canonical orientation systems.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

private def homeoC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : X ≃ₜ Y) :
    C(X, Y) :=
  ⟨φ, φ.continuous⟩

/-! ### 1. Local Compactness and `HasLocalFundClass` for Arbitrary Compact Subsets -/

/-- Any topological `d`-manifold (`ChartedSpace (EuclideanSpace ℝ (Fin d)) M`) is locally compact. -/
theorem manifoldLocallyCompactSpace {d : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : LocallyCompactSpace M := by
  refine ⟨fun x N hN ↦ ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x; have hxS : x ∈ e.source := mem_chart_source _ x
  have hN' : e.symm ⁻¹' (N ∩ e.source) ∈ nhds (e x) :=
    (e.continuousAt_symm (e.map_source hxS)).preimage_mem_nhds
      (by rw [e.left_inv hxS]; exact Filter.inter_mem hN (e.open_source.mem_nhds hxS))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds (e.map_source hxS)) hN')
  have hcb : Metric.closedBall (e x) (ε / 2) ⊆ e.target ∩ e.symm ⁻¹' (N ∩ e.source) :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨e.symm '' Metric.closedBall (e x) (ε / 2), ?_, fun _ ⟨z, hz, hzEq⟩ ↦ hzEq ▸ (hcb hz).2.1,
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb.trans Set.inter_subset_left))⟩
  have hopen := e.continuousOn.isOpen_inter_preimage e.open_source (Metric.isOpen_ball (x := e x) (ε := ε / 2))
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hxS, Metric.mem_ball_self (half_pos hε)⟩)
    fun y ⟨hyS, hyB⟩ ↦ ⟨e y, Metric.ball_subset_closedBall hyB, e.left_inv hyS⟩

/-- Every compact subset `K` of a Hausdorff `d`-manifold `M` satisfies `HasLocalFundClass d M K`. -/
theorem hasLocalFundClass_of_isCompact {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {K : Set M} (hK : IsCompact K) :
    HasLocalFundClass d M K := by
  classical
  have hr : ∀ x : M, ∃ r > 0,
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin d)) x).target := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (chartAt (EuclideanSpace ℝ (Fin d)) x).open_target
      (chartAt (EuclideanSpace ℝ (Fin d)) x x)
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).map_source (mem_chart_source _ x))
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr_pos hr_sub using hr
  let U : M → Set M := fun x ↦ (chartAt (EuclideanSpace ℝ (Fin d)) x).source ∩
    chartAt (EuclideanSpace ℝ (Fin d)) x ⁻¹'
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin d)) x x) (r x)
  obtain ⟨s, hsCov⟩ := hK.elim_finite_subcover U
    (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn.isOpen_inter_preimage
      (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hr_pos x)⟩)
  let C : M → Set M := fun x ↦ K ∩ (chartAt (EuclideanSpace ℝ (Fin d)) x).symm ''
    Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) (r x)
  have hcov : (⋃ x ∈ s, C x) = K := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left) fun y hy ↦ ?_
    obtain ⟨x, hxs, hyU, hyB⟩ := Set.mem_iUnion₂.mp (hsCov hy)
    exact Set.mem_biUnion hxs ⟨hy, chartAt (EuclideanSpace ℝ (Fin d)) x y,
      Metric.ball_subset_closedBall hyB, (chartAt (EuclideanSpace ℝ (Fin d)) x).left_inv hyU⟩
  rw [← hcov]
  refine hasLocalFundClass_finset_chart_compact s (fun x ↦ chartAt (EuclideanSpace ℝ (Fin d)) x) C
    (fun x _ ↦ hK.inter_right ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn_symm.mono (hr_sub x))).isClosed)
    (fun x _ ↦ Set.inter_subset_right.trans
      (((chartAt (EuclideanSpace ℝ (Fin d)) x).mapsTo_symm.mono_left (hr_sub x)).image_subset))

/-- Induced `ChartedSpace` instance on any open subset `U` of a charted space. -/
@[instance_reducible]
def openChartedSpace {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {U : Set M} (hU : IsOpen U) : ChartedSpace H ↥U :=
  show ChartedSpace H (⟨U, hU⟩ : TopologicalSpace.Opens M) from inferInstance

/-! ### 2. Canonical Mod-2 Orientation System `manifoldOrientationSystem` -/

lemma compactIn_preimage_isCompact {M : Type} [TopologicalSpace M] {U : Set M}
    (K : CompactIn U) : IsCompact (Subtype.val ⁻¹' K.1 : Set ↥U) := by
  refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
  have hsub : K.1 ⊆ Set.range (Subtype.val : ↥U → M) := by
    rw [Subtype.range_coe_subtype]; exact K.2.2
  rw [Set.image_preimage_eq_iff.mpr hsub]; exact K.2.1

/-- Restriction from `H_k(U, uCompl U K; 𝔽₂)` to local homology `H_k(U, U \ {x}; 𝔽₂)`. -/
def localRestrictFromUCompl {M : Type} [TopologicalSpace M] {U : Set M} (K : CompactIn U)
    (x : ↥U) (hx : x.1 ∈ K.1) (k : ℕ) :
    Mod2RelHomology ↥U (uCompl U K) k →ₗ[ZMod 2] Mod2RelHomology ↥U ({x}ᶜ : Set ↥U) k :=
  relHomologyMap (relInclPairMap (A := uCompl U K) (B := ({x}ᶜ : Set ↥U))
    fun _ hy hEq ↦ hy (Set.mem_singleton_iff.mp hEq ▸ hx)) k

/-- Local fundamental class in `Mod2RelHomology ↥U (uCompl U K) d` for open `U ⊆ M` and
compact `K ⊆ U`. -/
def manifoldLocalFundMod2 {d : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (U : Set M) (hU : IsOpen U) (K : CompactIn U) :
    Mod2RelHomology ↥U (uCompl U K) d := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := openChartedSpace hU
  exact Classical.choose (hasLocalFundClass_of_isCompact (d := d) (M := ↥U)
    (compactIn_preimage_isCompact K)).2

lemma manifoldLocalFundMod2_ne_zero {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {U : Set M} (hU : IsOpen U) (K : CompactIn U)
    (x : ↥U) (hx : x.1 ∈ K.1) :
    localRestrictFromUCompl K x hx d (manifoldLocalFundMod2 M U hU K) ≠ 0 := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := openChartedSpace hU
  exact (Classical.choose_spec (hasLocalFundClass_of_isCompact (d := d) (M := ↥U)
    (compactIn_preimage_isCompact K)).2).1 x hx

lemma manifoldLocalFundMod2_unique {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {U : Set M} (hU : IsOpen U) (K : CompactIn U)
    {α : Mod2RelHomology ↥U (uCompl U K) d}
    (hα : ∀ (x : ↥U) (hx : x.1 ∈ K.1), localRestrictFromUCompl K x hx d α ≠ 0) :
    α = manifoldLocalFundMod2 M U hU K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := openChartedSpace hU
  exact (Classical.choose_spec (hasLocalFundClass_of_isCompact (d := d) (M := ↥U)
    (compactIn_preimage_isCompact K)).2).2 α hα

private lemma openIncl_localHomology_bijective {M : Type} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) {x : ↥U} (k : ℕ) :
    Function.Bijective (relHomologyMap
      (⟨openIncl hUV, fun _ hy hEq ↦ hy (Set.mem_singleton_iff.mpr
        (Subtype.ext (congrArg (Subtype.val : ↥V → M) (Set.mem_singleton_iff.mp hEq))))⟩ :
        PairMap ↥U ({x}ᶜ : Set ↥U) ↥V ({openIncl hUV x}ᶜ : Set ↥V)) k) := by
  let S : Set ↥V := Subtype.val ⁻¹' U
  have hS : IsOpen S := hU.preimage continuous_subtype_val
  have hExc : Sᶜ ⊆ interior ({openIncl hUV x}ᶜ : Set ↥V) := by
    rw [isOpen_compl_singleton.interior_eq]
    intro _ hy hEq; exact hy (by rw [Set.mem_singleton_iff.mp hEq]; exact x.2)
  let eExc := mod2RelHomology_excision_open hS hExc k
  let φ : ↥U ≃ₜ ↥S :=
    { toFun := fun u ↦ ⟨openIncl hUV u, u.2⟩, invFun := fun s ↦ ⟨s.1.1, s.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (openIncl hUV).continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let fH : PairMap ↥U ({x}ᶜ : Set ↥U) ↥S (Subtype.val ⁻¹' ({openIncl hUV x}ᶜ : Set ↥V)) :=
    ⟨homeoC φ, fun _ hu hEq ↦ hu (Set.mem_singleton_iff.mpr
      (Subtype.ext (congrArg (Subtype.val : ↥V → M) (Set.mem_singleton_iff.mp hEq))))⟩
  let fE : PairMap ↥S (Subtype.val ⁻¹' ({openIncl hUV x}ᶜ : Set ↥V)) ↥V ({openIncl hUV x}ᶜ : Set ↥V) :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ hs ↦ hs⟩
  let eHomeo := relHomologyEquivOfPairHomeomorph (A := ({x}ᶜ : Set ↥U))
    (B := Subtype.val ⁻¹' ({openIncl hUV x}ᶜ : Set ↥V)) φ (fun u ↦ by
      change u ≠ x ↔ openIncl hUV u ≠ openIncl hUV x
      exact not_congr ⟨fun h ↦ congrArg _ h, fun h ↦ Subtype.ext (congrArg (Subtype.val : ↥V → M) h)⟩) k
  have hfun : (relHomologyMap (fE.comp fH) k : _ → _) = (eHomeo.trans eExc) :=
    funext fun z ↦ by
      rw [relHomologyMap_comp]
      dsimp only [eExc, eHomeo, mod2RelHomology_excision_open, mod2RelHomology_excision,
        relHomologyEquivOfPairHomeomorph, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap,
        LinearEquiv.ofBijective_apply, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relHomologyMap_comp,
        ← relHomologyMap_comp, ← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl
  exact hfun ▸ (eHomeo.trans eExc).bijective

/-- The canonical mod-2 orientation system on any Hausdorff topological `d`-manifold `M`. -/
def manifoldOrientationSystem (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : Mod2OrientationSystem M d where
  fundClass U hU K :=
    (topRelHomologyEquivMod2 ↥U (uCompl U K) d).symm (manifoldLocalFundMod2 M U hU K)
  compat_compact U hU K₁ K₂ h := by
    apply (topRelHomologyEquivMod2 ↥U (uCompl U K₁) d).injective
    rw [topRelHomologyEquivMod2_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine manifoldLocalFundMod2_unique hU K₁ fun x hx ↦ ?_
    have hfac : localRestrictFromUCompl K₁ x hx d (relHomologyMap
        (⟨ContinuousMap.id ↥U, uCompl_mapsTo U h⟩ : PairMap ↥U (uCompl U K₂) ↥U (uCompl U K₁)) d
        (manifoldLocalFundMod2 M U hU K₂)) =
        localRestrictFromUCompl K₂ x (h hx) d (manifoldLocalFundMod2 M U hU K₂) := by
      dsimp only [localRestrictFromUCompl]; rw [← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl
    rw [hfac]; exact manifoldLocalFundMod2_ne_zero hU K₂ x (h hx)
  compat_open U V hU hV hUV K := by
    let KV : CompactIn V := ⟨K.1, K.2.1, K.2.2.trans hUV⟩
    apply (topRelHomologyEquivMod2 ↥V (uCompl V KV) d).injective
    rw [topRelHomologyEquivMod2_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine manifoldLocalFundMod2_unique hV KV fun y hy ↦ ?_
    let x : ↥U := ⟨y.1, K.2.2 hy⟩
    have hxy : openIncl hUV x = y := Subtype.ext rfl
    let fLoc : PairMap ↥U ({x}ᶜ : Set ↥U) ↥V ({openIncl hUV x}ᶜ : Set ↥V) :=
      ⟨openIncl hUV, fun _ hu hEq ↦ hu (Set.mem_singleton_iff.mpr
        (Subtype.ext (congrArg (Subtype.val : ↥V → M) (Set.mem_singleton_iff.mp hEq))))⟩
    have hsq : localRestrictFromUCompl KV y hy d (relHomologyMap
        (⟨openIncl hUV, uCompl_openIncl_mapsTo hUV K⟩ : PairMap ↥U (uCompl U K) ↥V (uCompl V KV)) d
        (manifoldLocalFundMod2 M U hU K)) =
        relHomologyMap (relInclPairMap (le_of_eq (by rw [hxy]))) d
          (relHomologyMap fLoc d (localRestrictFromUCompl K x hy d (manifoldLocalFundMod2 M U hU K))) := by
      dsimp only [localRestrictFromUCompl]
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← relHomologyMap_comp, ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
    rw [hsq]
    have hne1 : relHomologyMap fLoc d (localRestrictFromUCompl K x hy d (manifoldLocalFundMod2 M U hU K)) ≠ 0 := by
      intro h0; rw [← map_zero (relHomologyMap fLoc d)] at h0
      exact manifoldLocalFundMod2_ne_zero hU K x hy
        ((openIncl_localHomology_bijective hU hUV (x := x) d).1 h0)
    intro h0
    have hinv : relHomologyMap (relInclPairMap (A := ({y}ᶜ : Set ↥V)) (B := ({openIncl hUV x}ᶜ : Set ↥V))
        (le_of_eq (by rw [hxy]))) d
        (relHomologyMap (relInclPairMap (le_of_eq (by rw [hxy]))) d
          (relHomologyMap fLoc d (localRestrictFromUCompl K x hy d (manifoldLocalFundMod2 M U hU K)))) =
        relHomologyMap fLoc d (localRestrictFromUCompl K x hy d (manifoldLocalFundMod2 M U hU K)) := by
      rw [← LinearMap.comp_apply, ← relHomologyMap_comp]
      change relHomologyMap (PairMap.id _ _) d _ = _; rw [relHomologyMap_id, LinearMap.id_apply]
    rw [h0, map_zero] at hinv; exact hne1 hinv.symm
  fundClass_singleton_ne_zero U hU x hx h0 :=
    manifoldLocalFundMod2_ne_zero hU
      ⟨{x}, isCompact_singleton, Set.singleton_subset_iff.mpr hx⟩ ⟨x, hx⟩ (Set.mem_singleton x)
      (by
        have h1 := congrArg (topRelHomologyEquivMod2 ↥U
          (uCompl U ⟨{x}, isCompact_singleton, Set.singleton_subset_iff.mpr hx⟩) d) h0
        rw [LinearEquiv.apply_symm_apply, map_zero] at h1
        rw [h1, map_zero])

private lemma localHomologyMap_univEmpty_comm {M : Type} [TopologicalSpace M] (x : M) (d : ℕ)
    (w : topRelHomology ↥(Set.univ : Set M) ∅ d) :
    localHomologyMap M x d (topHomologyEquivMod2 M d
      (topHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) d
        (topRelHomologyEmptyEquiv ↥(Set.univ : Set M) d w))) =
    relHomologyEquivOfPairHomeomorph (A := ({⟨x, Set.mem_univ x⟩}ᶜ : Set ↥(Set.univ : Set M)))
      (B := ({x}ᶜ : Set M)) (Homeomorph.Set.univ M) (fun y ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩) d
      (relHomologyMap (relInclPairMap (Set.empty_subset _)) d
        (topRelHomologyEquivMod2 ↥(Set.univ : Set M) ∅ d w)) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hzcyc : z.1 ∈ Mod2CapProduct.cycles (topSSet ↥(Set.univ : Set M)) d := by
    cases d with
    | zero => trivial
    | succ m =>
      obtain ⟨a, ha⟩ := z.2
      have h0 : a = 0 := Finsupp.ext fun ⟨_, hσ⟩ ↦ (hσ ⟨stdSimplexZeroVertex m, rfl⟩).elim
      rw [h0, map_zero] at ha; exact ha.symm
  have hempty : topRelHomologyEmptyEquiv ↥(Set.univ : Set M) d
      (Mod2CapProduct.relHomologyMk _ _ d z) = Mod2CapProduct.homologyMk _ d ⟨z.1, hzcyc⟩ := rfl
  change localHomologyMap M x d (topHomologyEquivMod2 M d
    (Mod2CapProduct.homologyMap (topSSetMap (homeoC (Homeomorph.Set.univ M))) d
      (topRelHomologyEmptyEquiv _ d (Mod2CapProduct.relHomologyMk _ _ d z)))) =
    relHomologyEquivOfPairHomeomorph (Homeomorph.Set.univ M) _ d
      (relHomologyMap _ d (topRelHomologyEquivMod2 _ ∅ d (Mod2CapProduct.relHomologyMk _ _ d z)))
  rw [hempty, topHomologyEquivMod2_natural, topHomologyEquivMod2_mk, topRelHomologyEquivMod2_mk]
  change relHomologyMk M ({x}ᶜ : Set M) d _ = relHomologyMk M ({x}ᶜ : Set M) d _
  congr 1; apply Subtype.ext
  change relChainMk M ({x}ᶜ : Set M) d
      (Mod2RelativeHomology.chainMap (homeoC (Homeomorph.Set.univ M)) d
        ((mod2ChainToTop _ d).symm z.1)) =
    relChainMap _ d (relChainMap _ d (relChainMk _ ∅ d ((mod2ChainToTop _ d).symm z.1)))
  rw [relChainMap_mk, relChainMap_mk]
  dsimp only [relInclPairMap]
  rw [Mod2RelativeHomology.chainMap_id, LinearMap.id_apply]; rfl

/-- On any compact Hausdorff `d`-manifold `M`, `globalFundClass (manifoldOrientationSystem d M)`
agrees with `manifoldFundamentalClass d M` under `topHomologyEquivMod2`. -/
theorem topHomologyEquivMod2_globalFundClass {d : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    topHomologyEquivMod2 M d (globalFundClass (manifoldOrientationSystem d M)) =
      manifoldFundamentalClass d M := by
  refine manifoldFundamentalClass_unique fun x ↦ ?_
  have huEmpty : uCompl (Set.univ : Set M) (univCompact M) = ∅ := by
    ext y; simp [uCompl, univCompact]
  let hPair := relHomologyEquivOfPairHomeomorph (A := ({⟨x, Set.mem_univ x⟩}ᶜ : Set ↥(Set.univ : Set M)))
    (B := ({x}ᶜ : Set M)) (Homeomorph.Set.univ M) (fun y ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩) d
  have hcomm : localHomologyMap M x d
      (topHomologyEquivMod2 M d (globalFundClass (manifoldOrientationSystem d M))) =
      hPair (localRestrictFromUCompl (univCompact M) ⟨x, Set.mem_univ x⟩ (Set.mem_univ x) d
        (manifoldLocalFundMod2 M Set.univ isOpen_univ (univCompact M))) := by
    dsimp only [globalFundClass, manifoldOrientationSystem]
    rw [localHomologyMap_univEmpty_comm x d]
    congr 1
    have haux : ∀ (A : Set ↥(Set.univ : Set M)) (hA : A = ∅)
        (hsub : A ⊆ ({⟨x, Set.mem_univ x⟩}ᶜ : Set ↥(Set.univ : Set M)))
        (μ : Mod2RelHomology ↥(Set.univ : Set M) A d),
        relHomologyMap (relInclPairMap (Set.empty_subset _)) d
          (topRelHomologyEquivMod2 ↥(Set.univ : Set M) ∅ d
            (hA ▸ (topRelHomologyEquivMod2 ↥(Set.univ : Set M) A d).symm μ)) =
        relHomologyMap (relInclPairMap hsub) d μ := by
      rintro _ rfl _ μ; rw [LinearEquiv.apply_symm_apply]
    exact haux (uCompl (Set.univ : Set M) (univCompact M)) huEmpty _
      (manifoldLocalFundMod2 M Set.univ isOpen_univ (univCompact M))
  rw [hcomm]; intro h0
  exact manifoldLocalFundMod2_ne_zero isOpen_univ (univCompact M) ⟨x, Set.mem_univ x⟩ (Set.mem_univ x)
    (hPair.injective (h0.trans (map_zero hPair).symm))

/-! ### 3. Directed-Union and Increasing-Union Duality Lemmas -/

private lemma zHomologySubEquiv_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {d k : ℕ} (hk : k ≤ d) (y : ZHomology X ((d : ℤ) - k)) :
    zHomologySubEquiv Y hk (zHomologyMap f ((d : ℤ) - k) y) =
      Mod2CapProduct.homologyMap (topSSetMap f) (d - k) (zHomologySubEquiv X hk y) := by
  have haux : ∀ (m : ℤ) (hm : m = ((d - k : ℕ) : ℤ)) (y : ZHomology X m),
      (hm.symm ▸ zHomologyOfNatEquiv Y (d - k)) (zHomologyMap f m y) =
        Mod2CapProduct.homologyMap (topSSetMap f) (d - k) ((hm.symm ▸ zHomologyOfNatEquiv X (d - k)) y) := by
    rintro _ rfl _; rfl
  exact haux ((d : ℤ) - k) (by omega) y

private lemma isCompact_stdSimplex_fin (n : ℕ) : IsCompact (stdSimplex ℝ (Fin (n + 1))) := by
  refine (isCompact_univ_pi fun _ : Fin (n + 1) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have hEq : stdSimplex ℝ (Fin (n + 1)) =
        (⋂ i : Fin (n + 1), (fun f : Fin (n + 1) → ℝ ↦ f i) ⁻¹' Set.Ici 0) ∩
        ((fun f : Fin (n + 1) → ℝ ↦ ∑ i, f i) ⁻¹' {1}) := by ext f; simp [stdSimplex]
    rw [hEq]
    exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
      (isClosed_singleton.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply i))
  · intro f hf i _
    exact ⟨hf.1 i, by linarith [Finset.single_le_sum (fun j _ ↦ hf.1 j) (Finset.mem_univ i), hf.2]⟩

private lemma exists_directed_index_of_compact {M : Type} [TopologicalSpace M]
    {ι : Type*} [Nonempty ι] {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ ⋃ i, U i) :
    ∃ i : ι, K ⊆ U i := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hKU
  have hfin : ∀ (t : Finset ι), ∃ j : ι, ∀ i ∈ t, U i ⊆ U j := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a t _ ih =>
      obtain ⟨j, hj⟩ := ih; obtain ⟨k, hak, hjk⟩ := hdir a j
      exact ⟨k, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hak) fun h ↦ (hj i h).trans hjk⟩
  obtain ⟨j, hj⟩ := hfin s; exact ⟨j, hs.trans (Set.iUnion₂_subset hj)⟩

private lemma exists_chain_preimage_directed {M : Type} [TopologicalSpace M]
    {ι : Type*} [Nonempty ι] {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hdir : Directed (· ⊆ ·) U)
    (n : ℕ) (c : Mod2CapProduct.Mod2Chain (topSSet ↥(⋃ i, U i)) n) :
    ∃ (i : ι) (c' : Mod2CapProduct.Mod2Chain (topSSet ↥(U i)) n),
      Mod2CapProduct.chainMap (topSSetMap (openIncl (Set.subset_iUnion U i))) n c' = c := by
  let K : Set M := ⋃ σ ∈ c.support, (Subtype.val ∘ ((TopCat.of ↥(⋃ i, U i)).toSSetObjEquiv (.op ⦋n⦌) σ)) '' Set.univ
  have hKc : IsCompact K := c.support.isCompact_biUnion fun σ _ ↦
    (isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex_fin n)).image
      (continuous_subtype_val.comp (((TopCat.of ↥(⋃ i, U i)).toSSetObjEquiv (.op ⦋n⦌) σ).continuous))
  have hKU : K ⊆ ⋃ i, U i := Set.iUnion₂_subset fun σ _ _ ⟨t, _, ht⟩ ↦
    ht ▸ (((TopCat.of ↥(⋃ i, U i)).toSSetObjEquiv (.op ⦋n⦌) σ) t).2
  obtain ⟨i, hi⟩ := exists_directed_index_of_compact hU hdir hKc hKU
  obtain ⟨c', hc'⟩ := exists_chain_preimage_openIncl (Set.subset_iUnion U i) n c fun σ hσ _ ⟨t, ht⟩ ↦
    hi (Set.mem_biUnion hσ ⟨t, Set.mem_univ t, congrArg Subtype.val ht⟩)
  exact ⟨i, c', hc'⟩

/-- **Directed-Union Duality Lemma:** If `dualityMap O (U i)` is bijective for every member of a
nonempty directed family `{U i}` of open sets, then `dualityMap O (⋃ i, U i)` is bijective. -/
theorem dualityMap_directedUnion_bijective {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {d : ℕ} (O : Mod2OrientationSystem M d) {ι : Type*} [Nonempty ι]
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hdir : Directed (· ⊆ ·) U) (k : ℕ)
    (hbij : ∀ i, Function.Bijective (dualityMap O (U i) (hU i) k)) :
    Function.Bijective (dualityMap O (⋃ i, U i) (isOpen_iUnion hU) k) := by
  let W := ⋃ i, U i
  constructor
  · suffices hzero : ∀ x : CompactCohomology W k, dualityMap O W (isOpen_iUnion hU) k x = 0 → x = 0 by
      intro x y hxy
      have h0 : x + y = 0 := hzero (x + y) (by rw [map_add, hxy, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul])
      calc x = x + (y + y) := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
        _ = (x + y) + y := (add_assoc x y y).symm
        _ = y := by rw [h0, zero_add]
    intro x hx
    obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of W k x
    obtain ⟨i₀, hi₀⟩ := exists_directed_index_of_compact hU hdir K.2.1 K.2.2
    let K₀ : CompactIn (U i₀) := ⟨K.1, K.2.1, hi₀⟩
    let x₀ := compactCohomologyOf (U i₀) k K₀ (openInclRelCohomologyEquiv (hU i₀) (Set.subset_iUnion U i₀) K₀ k α)
    have hpush₀ : compactCohomologyPush (hU i₀) (Set.subset_iUnion U i₀) k x₀ = compactCohomologyOf W k K α := by
      rw [compactCohomologyPush_of]; exact congrArg (compactCohomologyOf W k K)
        ((openInclRelCohomologyEquiv (hU i₀) (Set.subset_iUnion U i₀) K₀ k).symm_apply_apply α)
    rw [← hpush₀] at hx ⊢
    by_cases hk : k ≤ d
    · have hy0' : Mod2CapProduct.homologyMap (topSSetMap (openIncl (Set.subset_iUnion U i₀))) (d - k)
          (zHomologySubEquiv ↥(U i₀) hk (dualityMap O (U i₀) (hU i₀) k x₀)) = 0 := by
        rw [← zHomologySubEquiv_map, ← dualityMap_compactCohomologyPush O (hU i₀) (isOpen_iUnion hU), hx, map_zero]
      obtain ⟨c₀, hc₀⟩ := Submodule.Quotient.mk_surjective _ (zHomologySubEquiv ↥(U i₀) hk (dualityMap O (U i₀) (hU i₀) k x₀))
      rw [← hc₀] at hy0'
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy0'
      obtain ⟨j, b', hb'⟩ := exists_chain_preimage_directed hU hdir (d - k + 1) b
      obtain ⟨i₁, hi₀₁, hji₁⟩ := hdir i₀ j
      let b₁ := Mod2CapProduct.chainMap (topSSetMap (openIncl hji₁)) (d - k + 1) b'
      have hb₁_eq : Mod2CapProduct.boundary (topSSet ↥(U i₁)) (d - k) b₁ =
          Mod2CapProduct.chainMap (topSSetMap (openIncl hi₀₁)) (d - k) c₀.1 := by
        apply chainMap_openIncl_injective (Set.subset_iUnion U i₁) (d - k)
        rw [Mod2CapProduct.chainMap_boundary, ← ssetChainMap_comp, ← ssetChainMap_comp]
        change Mod2CapProduct.boundary (topSSet ↥W) (d - k) (Mod2CapProduct.chainMap (topSSetMap (openIncl (Set.subset_iUnion U j))) (d - k + 1) b') =
          Mod2CapProduct.chainMap (topSSetMap (openIncl (Set.subset_iUnion U i₀))) (d - k) c₀.1
        rw [hb']; exact congrArg Subtype.val hb
      have hpush1 : dualityMap O (U i₁) (hU i₁) k (compactCohomologyPush (hU i₀) hi₀₁ k x₀) = 0 := by
        rw [dualityMap_compactCohomologyPush]; apply (zHomologySubEquiv ↥(U i₁) hk).injective
        rw [map_zero, zHomologySubEquiv_map, ← hc₀]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b₁, Subtype.ext hb₁_eq⟩
      have hx₁ : compactCohomologyPush (hU i₀) hi₀₁ k x₀ = 0 := (hbij i₁).1 (hpush1.trans (map_zero _).symm)
      rw [← compactCohomologyPush_comp (hU i₀) (hU i₁) hi₀₁ (Set.subset_iUnion U i₁) k x₀, hx₁, map_zero]
    · have hS := zHomology_subsingleton_of_neg ↥(U i₀) (m := (d : ℤ) - k) (by omega)
      have hx₀ : x₀ = 0 := (hbij i₀).1 (@Subsingleton.elim _ hS _ _); rw [hx₀, map_zero]
  · intro z
    by_cases hk : k ≤ d
    · obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (zHomologySubEquiv ↥W hk z)
      obtain ⟨i, c', hc'⟩ := exists_chain_preimage_directed hU hdir (d - k) c.1
      have hc'_cyc : c' ∈ Mod2CapProduct.cycles (topSSet ↥(U i)) (d - k) := by
        have haux : ∀ (m : ℕ) (w : Mod2CapProduct.Mod2Chain (topSSet ↥(U i)) m) (wW : Mod2CapProduct.cycles (topSSet ↥W) m),
            Mod2CapProduct.chainMap (topSSetMap (openIncl (Set.subset_iUnion U i))) m w = wW.1 →
            w ∈ Mod2CapProduct.cycles (topSSet ↥(U i)) m := fun m w wW hw ↦ by
          cases m with
          | zero => trivial
          | succ m' =>
            change Mod2CapProduct.boundary _ m' w = 0
            apply chainMap_openIncl_injective (Set.subset_iUnion U i) m'
            rw [map_zero, Mod2CapProduct.chainMap_boundary, hw]; exact wW.2
        exact haux (d - k) c' c hc'
      let z_i := (zHomologySubEquiv ↥(U i) hk).symm (Mod2CapProduct.homologyMk (topSSet ↥(U i)) (d - k) ⟨c', hc'_cyc⟩)
      obtain ⟨x_i, hx_i⟩ := (hbij i).2 z_i
      refine ⟨compactCohomologyPush (hU i) (Set.subset_iUnion U i) k x_i, ?_⟩
      rw [dualityMap_compactCohomologyPush, hx_i]; apply (zHomologySubEquiv ↥W hk).injective
      rw [zHomologySubEquiv_map, LinearEquiv.apply_symm_apply, ← hc]
      change Mod2CapProduct.homologyMk (topSSet ↥W) (d - k) _ = Mod2CapProduct.homologyMk _ _ c
      congr 1; exact Subtype.ext hc'
    · exact ⟨0, @Subsingleton.elim _ (zHomology_subsingleton_of_neg ↥W (m := (d : ℤ) - k) (by omega)) _ _⟩

/-- **Increasing-Union Duality Lemma:** If `U : ℕ → Set M` is an increasing sequence of open sets
and `dualityMap O (U n)` is bijective for every `n : ℕ`, then `dualityMap O (⋃ n, U n)` is
bijective. -/
theorem dualityMap_iUnion_bijective {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {d : ℕ} (O : Mod2OrientationSystem M d) {U : ℕ → Set M}
    (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) (k : ℕ)
    (hbij : ∀ n, Function.Bijective (dualityMap O (U n) (hU n) k)) :
    Function.Bijective (dualityMap O (⋃ n, U n) (isOpen_iUnion hU) k) :=
  dualityMap_directedUnion_bijective O hU
    (fun m n ↦ ⟨max m n, hmono (le_max_left m n), hmono (le_max_right m n)⟩) k hbij

/-! ### 4. Homeomorphism Transport of `dualityMap` for `manifoldOrientationSystem` -/

private def compactInPreimageHomeo {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {U : Set M} {V : Set N} (φ : ↥U ≃ₜ ↥V) (L : CompactIn V) : CompactIn U :=
  ⟨Subtype.val '' (φ.symm '' (Subtype.val ⁻¹' L.1)),
    ((compactIn_preimage_isCompact L).image φ.symm.continuous).image continuous_subtype_val,
    by rintro _ ⟨u, _, rfl⟩; exact u.2⟩

private lemma uCompl_homeo_mapsTo {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {U : Set M} {V : Set N} (φ : ↥U ≃ₜ ↥V) (L : CompactIn V) :
    Set.MapsTo (homeoC φ) (uCompl U (compactInPreimageHomeo φ L)) (uCompl V L) :=
  fun u hu hφL ↦ hu ⟨φ.symm (φ u), ⟨φ u, hφL, rfl⟩, congrArg Subtype.val (φ.symm_apply_apply u)⟩

/-- Pullback of compactly supported cohomology along a homeomorphism `φ : ↥U ≃ₜ ↥V`. -/
def compactCohomologyHomeoPull {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {U : Set M} {V : Set N} (φ : ↥U ≃ₜ ↥V) (k : ℕ) :
    CompactCohomology V k →ₗ[ZMod 2] CompactCohomology U k :=
  Module.DirectLimit.lift (ZMod 2) (CompactIn V) (fun L ↦ topRelCohomology ↥V (uCompl V L) k) (compactRes V k)
    (fun L ↦ (Module.DirectLimit.of (ZMod 2) (CompactIn U) (fun K ↦ topRelCohomology ↥U (uCompl U K) k)
      (compactRes U k) (compactInPreimageHomeo φ L)).comp (topRelCohomologyMap (homeoC φ) (uCompl_homeo_mapsTo φ L) k))
    (fun L₁ L₂ hL α ↦ by
      have hle : compactInPreimageHomeo φ L₁ ≤ compactInPreimageHomeo φ L₂ := by
        rintro _ ⟨u, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨φ.symm v, ⟨v, hL hv, rfl⟩, rfl⟩
      change compactCohomologyOf U k (compactInPreimageHomeo φ L₂) _ = compactCohomologyOf U k (compactInPreimageHomeo φ L₁) _
      rw [← compactCohomologyOf_res hle]
      apply congrArg (compactCohomologyOf U k (compactInPreimageHomeo φ L₂))
      dsimp only [compactRes]; rw [← topRelCohomologyMap_comp, ← topRelCohomologyMap_comp]; rfl)

private lemma compactCohomologyHomeoPull_of {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {U : Set M} {V : Set N} (φ : ↥U ≃ₜ ↥V) (k : ℕ) (L : CompactIn V)
    (β : topRelCohomology ↥V (uCompl V L) k) :
    compactCohomologyHomeoPull φ k (compactCohomologyOf V k L β) =
      compactCohomologyOf U k (compactInPreimageHomeo φ L)
        (topRelCohomologyMap (homeoC φ) (uCompl_homeo_mapsTo φ L) k β) := by
  unfold compactCohomologyHomeoPull compactCohomologyOf; rw [Module.DirectLimit.lift_of]; rfl

private lemma compactCohomologyHomeoPull_comp_symm {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {U : Set M} {V : Set N} (φ : ↥U ≃ₜ ↥V) (k : ℕ)
    (x : CompactCohomology U k) :
    compactCohomologyHomeoPull φ k (compactCohomologyHomeoPull φ.symm k x) = x := by
  obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U k x
  rw [compactCohomologyHomeoPull_of, compactCohomologyHomeoPull_of]
  have hKeq : compactInPreimageHomeo φ (compactInPreimageHomeo φ.symm K) = K := by
    apply Subtype.ext; ext m; constructor
    · rintro ⟨u, ⟨v, ⟨u', ⟨u'', hu'', rfl⟩, hvu'⟩, rfl⟩, rfl⟩
      have h1 : v = φ u'' := Subtype.ext hvu'.symm; simpa [h1] using hu''
    · intro hm; exact ⟨⟨m, K.2.2 hm⟩, ⟨φ ⟨m, K.2.2 hm⟩, ⟨φ ⟨m, K.2.2 hm⟩, ⟨⟨m, K.2.2 hm⟩, hm, rfl⟩, rfl⟩, φ.symm_apply_apply _⟩, rfl⟩
  have hle : K ≤ compactInPreimageHomeo φ (compactInPreimageHomeo φ.symm K) := by rw [hKeq]
  rw [← compactCohomologyOf_res hle]; apply congrArg (compactCohomologyOf U k _)
  dsimp only [compactRes]; rw [← topRelCohomologyMap_comp]
  have hid : ∀ (K' : CompactIn U) (h : K ≤ K') (f : C(↥U, ↥U)) (hf : f = ContinuousMap.id ↥U)
      (hM : Set.MapsTo f (uCompl U K') (uCompl U K)) (β : topRelCohomology ↥U (uCompl U K) k),
      topRelCohomologyMap f hM k β = topRelCohomologyMap (ContinuousMap.id ↥U) (uCompl_mapsTo U h) k β := by
    rintro _ _ _ rfl _ _; rfl
  exact hid _ hle _ (ContinuousMap.ext fun u ↦ φ.symm_apply_apply u) _ α

private def zHomologyHomeoEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (m : ℤ) : ZHomology X m ≃ₗ[ZMod 2] ZHomology Y m :=
  match m with
  | Int.ofNat n => (zHomologyOfNatEquiv X n).trans ((topHomologyEquivOfHomeomorph φ n).trans (zHomologyOfNatEquiv Y n).symm)
  | Int.negSucc n => LinearEquiv.ofLinearMap 0 0
      (LinearMap.ext fun _ ↦ @Subsingleton.elim _ (zHomologyNeg_subsingleton Y n) _ _)
      (LinearMap.ext fun _ ↦ @Subsingleton.elim _ (zHomologyNeg_subsingleton X n) _ _)

/-- A homeomorphism `φ : ↥U ≃ₜ ↥V` between open subsets of Hausdorff `d`-manifolds transports
bijectivity of `dualityMap` for their canonical orientation systems. -/
theorem dualityMap_bijective_of_openHomeomorph {d : ℕ} {M N : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    {U : Set M} {V : Set N} (hU : IsOpen U) (hV : IsOpen V) (φ : ↥U ≃ₜ ↥V) (k : ℕ)
    (hbij : Function.Bijective (dualityMap (manifoldOrientationSystem d N) V hV k)) :
    Function.Bijective (dualityMap (manifoldOrientationSystem d M) U hU k) := by
  let eC : CompactCohomology V k ≃ₗ[ZMod 2] CompactCohomology U k :=
    LinearEquiv.ofLinearMap (compactCohomologyHomeoPull φ k) (compactCohomologyHomeoPull φ.symm k)
      (LinearMap.ext (compactCohomologyHomeoPull_comp_symm φ k))
      (LinearMap.ext (compactCohomologyHomeoPull_comp_symm φ.symm k))
  let eH := zHomologyHomeoEquiv φ ((d : ℤ) - k)
  have hcomm : ∀ y : CompactCohomology V k,
      eH (dualityMap (manifoldOrientationSystem d M) U hU k (eC y)) =
        dualityMap (manifoldOrientationSystem d N) V hV k y := fun y ↦ by
    by_cases hk : k ≤ d
    · obtain ⟨L, β, rfl⟩ := compactCohomology_exists_of V k y
      let K := compactInPreimageHomeo φ L; have hmaps := uCompl_homeo_mapsTo φ L
      have hfund : topRelHomologyMap (homeoC φ) hmaps d ((manifoldOrientationSystem d M).fundClass U hU K) =
          (manifoldOrientationSystem d N).fundClass V hV L := by
        dsimp only [manifoldOrientationSystem]
        apply (topRelHomologyEquivMod2 ↥V (uCompl V L) d).injective
        rw [topRelHomologyEquivMod2_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        refine manifoldLocalFundMod2_unique hV L fun v hv ↦ ?_
        let u : ↥U := φ.symm v; have hu : u.1 ∈ K.1 := ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        let eLoc := relHomologyEquivOfPairHomeomorph (A := ({u}ᶜ : Set ↥U)) (B := ({v}ᶜ : Set ↥V))
          φ (fun u' ↦ by
            change u' ≠ φ.symm v ↔ φ u' ≠ v
            exact not_congr ⟨fun h ↦ by rw [h, φ.apply_symm_apply], fun h ↦ by rw [← h, φ.symm_apply_apply]⟩) d
        have hsq : localRestrictFromUCompl L v hv d (relHomologyMap
            (⟨homeoC φ, hmaps⟩ : PairMap ↥U (uCompl U K) ↥V (uCompl V L)) d (manifoldLocalFundMod2 M U hU K)) =
            eLoc (localRestrictFromUCompl K u hu d (manifoldLocalFundMod2 M U hU K)) := by
          dsimp only [localRestrictFromUCompl, eLoc, relHomologyEquivOfPairHomeomorph]
          change relHomologyMap _ d (relHomologyMap _ d _) = relHomologyMap _ d (relHomologyMap _ d _)
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
        rw [hsq]; intro h0
        exact manifoldLocalFundMod2_ne_zero hU K u hu (eLoc.injective (h0.trans (map_zero eLoc).symm))
      apply (zHomologySubEquiv ↥V hk).injective
      have hnat : ∀ (w : ZHomology ↥U ((d : ℤ) - k)),
          zHomologySubEquiv ↥V hk (eH w) =
            Mod2CapProduct.homologyMap (topSSetMap (homeoC φ)) (d - k) (zHomologySubEquiv ↥U hk w) := by
        have haux : ∀ (m : ℤ) (hm : m = ((d - k : ℕ) : ℤ)) (w : ZHomology ↥U m),
            (hm.symm ▸ zHomologyOfNatEquiv ↥V (d - k)) (zHomologyHomeoEquiv φ m w) =
              Mod2CapProduct.homologyMap (topSSetMap (homeoC φ)) (d - k) ((hm.symm ▸ zHomologyOfNatEquiv ↥U (d - k)) w) := by
          rintro _ rfl w
          change zHomologyOfNatEquiv ↥V (d - k) ((zHomologyOfNatEquiv ↥V (d - k)).symm
              (topHomologyEquivOfHomeomorph φ (d - k) (zHomologyOfNatEquiv ↥U (d - k) w))) = _
          rw [LinearEquiv.apply_symm_apply]; rfl
        exact haux _ (by omega)
      rw [hnat]
      have hEvalU : zHomologySubEquiv ↥U hk (dualityMap (manifoldOrientationSystem d M) U hU k (eC (compactCohomologyOf V k L β))) =
          Mod2CapProduct.relCapRel (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K))
            (Mod2CapProduct.relHomologyCast _ _ (Nat.sub_add_cancel hk).symm ((manifoldOrientationSystem d M).fundClass U hU K))
            (topRelCohomologyMap (homeoC φ) hmaps k β) := by
        change zHomologySubEquiv ↥U hk (dualityMap _ U hU k (compactCohomologyHomeoPull φ k (compactCohomologyOf V k L β))) = _
        rw [compactCohomologyHomeoPull_of]
        simp only [dualityMap, hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift, compactCohomologyOf, Module.DirectLimit.lift_of]
        exact (zHomologySubEquiv ↥U hk).apply_symm_apply _
      have hEvalV : zHomologySubEquiv ↥V hk (dualityMap (manifoldOrientationSystem d N) V hV k (compactCohomologyOf V k L β)) =
          Mod2CapProduct.relCapRel (topSSet ↥V) (subspaceSubcomplex ↥V (uCompl V L))
            (Mod2CapProduct.relHomologyCast _ _ (Nat.sub_add_cancel hk).symm ((manifoldOrientationSystem d N).fundClass V hV L)) β := by
        simp only [dualityMap, hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift, compactCohomologyOf, Module.DirectLimit.lift_of]
        exact (zHomologySubEquiv ↥V hk).apply_symm_apply _
      rw [hEvalU, hEvalV, topRelCapRel_natural]; congr 1
      have hcast : ∀ (m : ℕ) (heq : d = m) (w : topRelHomology ↥U (uCompl U K) d),
          topRelHomologyMap (homeoC φ) hmaps m (Mod2CapProduct.relHomologyCast _ _ heq w) =
            Mod2CapProduct.relHomologyCast _ _ heq (topRelHomologyMap (homeoC φ) hmaps d w) := by rintro _ rfl _; rfl
      rw [hcast, hfund]
    · exact @Subsingleton.elim _ (zHomology_subsingleton_of_neg ↥V (m := (d : ℤ) - k) (by omega)) _ _
  have hEq : (dualityMap (manifoldOrientationSystem d M) U hU k : CompactCohomology U k → ZHomology ↥U ((d : ℤ) - k)) =
      eH.symm ∘ dualityMap (manifoldOrientationSystem d N) V hV k ∘ eC.symm := funext fun x ↦ by
    apply eH.injective; simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    have := hcomm (eC.symm x); rwa [LinearEquiv.apply_symm_apply] at this
  rw [hEq]; exact eH.symm.bijective.comp (hbij.comp eC.symm.bijective)

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
