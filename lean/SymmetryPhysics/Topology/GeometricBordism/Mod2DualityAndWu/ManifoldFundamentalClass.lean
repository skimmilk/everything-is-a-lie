/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ManifoldHatcherLemma
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Mod-2 Fundamental Class `[M]` and Finite-Dimensionality for Closed Manifolds

Building unconditionally on `ManifoldHatcherLemma` and `Mod2AbsoluteMayerVietoris`, this module
proves Hatcher's Theorem 3.26 and finite-dimensionality of mod-2 homology and cohomology for
every compact Hausdorff topological `d`-manifold `M` (`ChartedSpace (EuclideanSpace ℝ (Fin d)) M`),
including every closed smooth `d`-manifold:

1. **Global mod-2 fundamental class (`manifold_existsUnique_fundamentalClass`,
   `manifoldFundamentalClass`):** There is a unique class `[M] ∈ Mod2Homology M d` whose image
   in `H_d(M, M \ {x}; 𝔽₂) ≃ 𝔽₂` is nonzero at every point `x : M`.
2. **Top-degree vanishing (`manifold_homology_subsingleton_of_gt`,
   `manifold_cohomology_subsingleton_of_gt`):** `Mod2Homology M k = 0` and `Mod2Cohomology M k = 0`
   for all `k > d`.
3. **Unconditional finite-dimensionality (`manifold_homology_finite`,
   `manifold_cohomology_finite`):** `Module.Finite (ZMod 2) (Mod2Homology M k)` and
   `Module.Finite (ZMod 2) (Mod2Cohomology M k)` for every `k : ℕ`, proved via a three-step
   Mayer–Vietoris finite-rank gluing induction on finite chart covers.
4. **Concrete sanity checks:** Instantiated on `SmoothSphere n` and `RealProjManifold 2`
   (and `RealProjManifold n`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Hatcher's Theorem 3.26: Global Mod-2 Fundamental Class `[M]` -/

/-- Local restriction map `H_k(M; 𝔽₂) →ₗ H_k(M, M \ {x}; 𝔽₂)`. -/
def localHomologyMap (M : Type) [TopologicalSpace M] (x : M) (k : ℕ) :
    Mod2Homology M k →ₗ[ZMod 2] Mod2RelHomology M ({x}ᶜ : Set M) k :=
  quotHomologyMap M ({x}ᶜ : Set M) k

section FundamentalClass

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- Step D (finite union): any finite union of compact sets each lying in a chart domain
satisfies `HasLocalFundClass`. -/
theorem hasLocalFundClass_finset_chart_compact {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (K : ι → Set M)
    (hKc : ∀ i ∈ s, IsCompact (K i)) (hKU : ∀ i ∈ s, K i ⊆ (e i).source) :
    HasLocalFundClass d M (⋃ i ∈ s, K i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasLocalFundClass_empty
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, K i) = K a ∪ (⋃ i ∈ s, K i) := by ext x; simp
    rw [hEq]
    have hKa : IsCompact (K a) := hKc a (Finset.mem_insert_self a s)
    have hKs : IsCompact (⋃ i ∈ s, K i) :=
      s.isCompact_biUnion fun i hi ↦ hKc i (Finset.mem_insert_of_mem hi)
    exact hasLocalFundClass_union hKa.isClosed hKs.isClosed
      (hasLocalFundClass_compact_in_chart (e a) hKa (hKU a (Finset.mem_insert_self a s)))
      (ih (fun i hi ↦ hKc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hKU i (Finset.mem_insert_of_mem hi)))
      (hasLocalFundClass_compact_in_chart (e a) (hKa.inter hKs)
        (Set.inter_subset_left.trans (hKU a (Finset.mem_insert_self a s))))

omit [T2Space M] in
private lemma exists_finset_chart_compact_cover [CompactSpace M] :
    ∃ (s : Finset M) (K : M → Set M),
      (∀ x ∈ s, IsCompact (K x) ∧ K x ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source) ∧
      (⋃ x ∈ s, K x) = Set.univ := by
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
  obtain ⟨s, hsCov⟩ := isCompact_univ.elim_finite_subcover U
    (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn.isOpen_inter_preimage
      (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hr_pos x)⟩)
  let K : M → Set M := fun x ↦ (chartAt (EuclideanSpace ℝ (Fin d)) x).symm ''
    Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) (r x)
  refine ⟨s, K, fun x _ ↦ ⟨(isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn_symm.mono (hr_sub x)),
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).mapsTo_symm.mono_left (hr_sub x)).image_subset⟩, ?_⟩
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  obtain ⟨x, hxs, hyU, hyB⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ y))
  exact Set.mem_biUnion hxs ⟨chartAt (EuclideanSpace ℝ (Fin d)) x y,
    Metric.ball_subset_closedBall hyB, (chartAt (EuclideanSpace ℝ (Fin d)) x).left_inv hyU⟩

/-- Step D: Every compact Hausdorff `d`-manifold satisfies `HasLocalFundClass d M Set.univ`. -/
theorem hasLocalFundClass_univ [CompactSpace M] : HasLocalFundClass d M Set.univ := by
  classical
  obtain ⟨s, K, hK, hcov⟩ := exists_finset_chart_compact_cover (d := d) (M := M)
  rw [← hcov]
  exact hasLocalFundClass_finset_chart_compact s (fun x ↦ chartAt (EuclideanSpace ℝ (Fin d)) x) K
    (fun x hx ↦ (hK x hx).1) (fun x hx ↦ (hK x hx).2)

private def globalToUnivRelEquiv (M : Type) [TopologicalSpace M] (k : ℕ) :
    Mod2Homology M k ≃ₗ[ZMod 2] Mod2RelHomology M (Set.univ : Set M)ᶜ k := by
  let eEq : Mod2RelHomology M ∅ k ≃ₗ[ZMod 2] Mod2RelHomology M (Set.univ : Set M)ᶜ k :=
    LinearEquiv.ofLinearMap
      (relHomologyMap (relInclPairMap (le_of_eq Set.compl_univ.symm)) k)
      (relHomologyMap (relInclPairMap (le_of_eq Set.compl_univ)) k)
      (by rw [← relHomologyMap_comp]; exact relHomologyMap_id M (Set.univ : Set M)ᶜ k)
      (by rw [← relHomologyMap_comp]; exact relHomologyMap_id M ∅ k)
  exact (mod2RelHomologyEmptyEquiv M k).symm.trans eEq

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma localRestrictMap_globalToUnivRelEquiv (x : M) (k : ℕ) (μ : Mod2Homology M k) :
    localRestrictMap x (Set.mem_univ x) k (globalToUnivRelEquiv M k μ) =
      localHomologyMap M x k μ := by
  obtain ⟨z, rfl⟩ := homologyMk_surjective M k μ
  change relHomologyMap _ k (relHomologyMap _ k (quotHomologyMap M ∅ k (homologyMk M k z))) =
    quotHomologyMap M ({x}ᶜ : Set M) k (homologyMk M k z)
  rw [← LinearMap.comp_apply, ← relHomologyMap_comp]
  change relHomologyMk M ({x}ᶜ : Set M) k ⟨relChainMap _ k (relChainMk M ∅ k z.1), _⟩ =
    relHomologyMk M ({x}ᶜ : Set M) k ⟨relChainMk M ({x}ᶜ : Set M) k z.1, _⟩
  congr 1; apply Subtype.ext
  change relChainMap _ k (relChainMk M ∅ k z.1) = relChainMk M ({x}ᶜ : Set M) k z.1
  rw [relChainMap_mk]
  change relChainMk M ({x}ᶜ : Set M) k (chainMap (ContinuousMap.id M) k z.1) = _
  rw [chainMap_id, LinearMap.id_apply]

/-- **Top-Degree Vanishing (Homology):** For any compact Hausdorff `d`-manifold `M` and `k > d`,
`Mod2Homology M k = 0`. -/
theorem manifold_homology_subsingleton_of_gt [CompactSpace M] {k : ℕ} (hk : d < k) :
    Subsingleton (Mod2Homology M k) :=
  (globalToUnivRelEquiv M k).toEquiv.subsingleton_congr.mpr
    ((hasLocalFundClass_univ (d := d) (M := M)).1 k hk)

/-- **Top-Degree Vanishing (Cohomology):** For any compact Hausdorff `d`-manifold `M` and `k > d`,
`Mod2Cohomology M k = 0`. -/
theorem manifold_cohomology_subsingleton_of_gt [CompactSpace M] {k : ℕ} (hk : d < k) :
    Subsingleton (Mod2Cohomology M k) := by
  have := manifold_homology_subsingleton_of_gt (d := d) (M := M) hk
  refine (universalCoeffEquiv M k).toEquiv.subsingleton_congr.mpr ⟨fun f g ↦ ?_⟩
  exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- **Hatcher's Theorem 3.26 (Existence & Uniqueness of the Mod-2 Fundamental Class `[M]`):**
For any compact Hausdorff `d`-manifold `M`, there exists a unique class `μ : Mod2Homology M d`
restricting to the nonzero generator of `H_d(M, M \ {x}; 𝔽₂) ≃ 𝔽₂` at every `x : M`. -/
theorem manifold_existsUnique_fundamentalClass [CompactSpace M] :
    ∃! μ : Mod2Homology M d, ∀ x : M, localHomologyMap M x d μ ≠ 0 := by
  obtain ⟨α, hα, hαu⟩ := (hasLocalFundClass_univ (d := d) (M := M)).2
  let e := globalToUnivRelEquiv M d
  refine ⟨e.symm α, fun x ↦ ?_, fun μ hμ ↦
    e.injective ((hαu (e μ) fun x _ ↦ by rw [localRestrictMap_globalToUnivRelEquiv]; exact hμ x).trans
      (e.apply_symm_apply α).symm)⟩
  rw [← localRestrictMap_globalToUnivRelEquiv, LinearEquiv.apply_symm_apply]
  exact hα x (Set.mem_univ x)

/-- The canonical mod-2 fundamental class `[M] ∈ Mod2Homology M d` of a compact Hausdorff
`d`-manifold `M`. -/
def manifoldFundamentalClass (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] : Mod2Homology M d :=
  Classical.choose (manifold_existsUnique_fundamentalClass (d := d) (M := M))

theorem localHomologyMap_manifoldFundamentalClass_ne_zero [CompactSpace M] (x : M) :
    localHomologyMap M x d (manifoldFundamentalClass d M) ≠ 0 :=
  (Classical.choose_spec (manifold_existsUnique_fundamentalClass (d := d) (M := M))).1 x

theorem manifoldFundamentalClass_unique [CompactSpace M] {μ : Mod2Homology M d}
    (hμ : ∀ x : M, localHomologyMap M x d μ ≠ 0) :
    μ = manifoldFundamentalClass d M :=
  (Classical.choose_spec (manifold_existsUnique_fundamentalClass (d := d) (M := M))).2 μ hμ

theorem manifoldFundamentalClass_ne_zero [CompactSpace M] [Nonempty M] :
    manifoldFundamentalClass d M ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  intro h0
  have := localHomologyMap_manifoldFundamentalClass_ne_zero (d := d) (M := M) x
  rw [h0, map_zero] at this; exact this rfl

end FundamentalClass

/-! ### 2. Unconditional Finite-Dimensionality of `Mod2Homology` and `Mod2Cohomology` -/

private lemma module_finite_of_subsingleton {N : Type*} [AddCommGroup N] [Module (ZMod 2) N]
    [Subsingleton N] : Module.Finite (ZMod 2) N :=
  ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩

private lemma module_finite_range_of_ker_finite {V W U : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Module (ZMod 2) U]
    (ψ : V →ₗ[ZMod 2] W) (f : V →ₗ[ZMod 2] U)
    (hψ : Module.Finite (ZMod 2) (LinearMap.range ψ))
    (hker : Module.Finite (ZMod 2) (LinearMap.range (f.domRestrict (LinearMap.ker ψ)))) :
    Module.Finite (ZMod 2) (LinearMap.range f) := by
  let N : Submodule (ZMod 2) (LinearMap.range f) :=
    (LinearMap.range (f.domRestrict (LinearMap.ker ψ))).comap (LinearMap.range f).subtype
  have hN_fin : Module.Finite (ZMod 2) N :=
    Module.Finite.of_injective
      ({ toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        N →ₗ[ZMod 2] LinearMap.range (f.domRestrict (LinearMap.ker ψ)))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.range (f.domRestrict (LinearMap.ker ψ)) ↦ z.1) h)))
  have hQ_fin : Module.Finite (ZMod 2) (LinearMap.range f ⧸ N) := by
    let π : V →ₗ[ZMod 2] (LinearMap.range f ⧸ N) := N.mkQ.comp f.rangeRestrict
    let lift : (V ⧸ LinearMap.ker ψ) →ₗ[ZMod 2] (LinearMap.range f ⧸ N) :=
      Submodule.liftQ (LinearMap.ker ψ) π fun v hv ↦
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero N).mpr ⟨⟨v, hv⟩, rfl⟩)
    have : Module.Finite (ZMod 2) (V ⧸ LinearMap.ker ψ) :=
      Module.Finite.equiv ψ.quotKerEquivRange.symm
    exact Module.Finite.of_surjective lift fun q ↦ by
      obtain ⟨⟨_, v, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective N q
      exact ⟨(LinearMap.ker ψ).mkQ v, rfl⟩
  exact Module.Finite.of_submodule_quotient N

/-- Finite-rank inclusion property: `V ⊆ U` induces finite-dimensional image in `H_k(U; 𝔽₂)`
for every degree `k`. -/
def FinRankIncl {X : Type} [TopologicalSpace X] {V U : Set X} (hVU : V ⊆ U) : Prop :=
  ∀ k : ℕ, Module.Finite (ZMod 2) (LinearMap.range (homologyMap (subsetIncl hVU) k))

/-- **Three-Step Mayer–Vietoris Finite-Rank Gluing Lemma:** If `V₁ ⊆ W₁ ⊆ U₁` and `V₂ ⊆ W₂ ⊆ U₂`
are open with `FinRankIncl (W₁ ⊆ U₁)`, `FinRankIncl (W₂ ⊆ U₂)`, and
`FinRankIncl (V₁ ∩ V₂ ⊆ W₁ ∩ W₂)`, then `FinRankIncl (V₁ ∪ V₂ ⊆ U₁ ∪ U₂)`. -/
theorem finRankIncl_union {X : Type} [TopologicalSpace X] {V₁ V₂ W₁ W₂ U₁ U₂ : Set X}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hVW₁ : V₁ ⊆ W₁) (hVW₂ : V₂ ⊆ W₂) (hWU₁ : W₁ ⊆ U₁) (hWU₂ : W₂ ⊆ U₂)
    (h1 : FinRankIncl hWU₁) (h2 : FinRankIncl hWU₂)
    (h12 : FinRankIncl (Set.inter_subset_inter hVW₁ hVW₂)) :
    FinRankIncl (Set.union_subset_union (hVW₁.trans hWU₁) (hVW₂.trans hWU₂)) := by
  intro k
  let R₁ := LinearMap.range (homologyMap (subsetIncl hWU₁) k)
  let R₂ := LinearMap.range (homologyMap (subsetIncl hWU₂) k)
  let T : Submodule (ZMod 2) (Mod2Homology ↥(U₁ ∪ U₂ : Set X) k) :=
    (R₁.prod R₂).map (absMVSum U₁ U₂ k)
  have : Module.Finite (ZMod 2) R₁ := h1 k
  have : Module.Finite (ZMod 2) R₂ := h2 k
  have hTfin : Module.Finite (ZMod 2) T := by
    let pT : (R₁ × R₂) →ₗ[ZMod 2] T :=
      { toFun := fun p ↦ ⟨absMVSum U₁ U₂ k (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
        map_add' := fun p q ↦ Subtype.ext (map_add (absMVSum U₁ U₂ k) (p.1.1, p.2.1) (q.1.1, q.2.1))
        map_smul' := fun r p ↦ Subtype.ext (map_smul (absMVSum U₁ U₂ k) r (p.1.1, p.2.1)) }
    exact Module.Finite.of_surjective pT fun ⟨_, ⟨a, b⟩, ⟨ha, hb⟩, hy⟩ ↦
      ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hy⟩
  have hnat_sum : ∀ (w₁ : Mod2Homology ↥W₁ k) (w₂ : Mod2Homology ↥W₂ k),
      homologyMap (subsetIncl (Set.union_subset_union hWU₁ hWU₂)) k (absMVSum W₁ W₂ k (w₁, w₂)) ∈ T := by
    intro w₁ w₂
    refine ⟨(homologyMap (subsetIncl hWU₁) k w₁, homologyMap (subsetIncl hWU₂) k w₂),
      ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩, ?_⟩
    change homologyMap (subsetIncl Set.subset_union_left) k (homologyMap (subsetIncl hWU₁) k w₁) +
        homologyMap (subsetIncl Set.subset_union_right) k (homologyMap (subsetIncl hWU₂) k w₂) =
      homologyMap (subsetIncl (Set.union_subset_union hWU₁ hWU₂)) k
        (homologyMap (subsetIncl Set.subset_union_left) k w₁ +
         homologyMap (subsetIncl Set.subset_union_right) k w₂)
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_comp,
      ← homologyMap_comp]; rfl
  have hfac_VU : homologyMap (subsetIncl (Set.union_subset_union (hVW₁.trans hWU₁) (hVW₂.trans hWU₂))) k =
      (homologyMap (subsetIncl (Set.union_subset_union hWU₁ hWU₂)) k).comp
        (homologyMap (subsetIncl (Set.union_subset_union hVW₁ hVW₂)) k) :=
    homologyMap_comp (subsetIncl (Set.union_subset_union hWU₁ hWU₂))
      (subsetIncl (Set.union_subset_union hVW₁ hVW₂)) k
  cases k with
  | zero =>
    have hle : LinearMap.range (homologyMap (subsetIncl
        (Set.union_subset_union (hVW₁.trans hWU₁) (hVW₂.trans hWU₂))) 0) ≤ T := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := absMVSum_zero_surjective hV₁ hV₂ x
      have hvw : homologyMap (subsetIncl (Set.union_subset_union hVW₁ hVW₂)) 0 (absMVSum V₁ V₂ 0 (v₁, v₂)) =
          absMVSum W₁ W₂ 0 (homologyMap (subsetIncl hVW₁) 0 v₁, homologyMap (subsetIncl hVW₂) 0 v₂) := by
        change homologyMap _ 0 (homologyMap _ 0 v₁ + homologyMap _ 0 v₂) =
          homologyMap _ 0 (homologyMap _ 0 v₁) + homologyMap _ 0 (homologyMap _ 0 v₂)
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← LinearMap.comp_apply, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_comp,
          ← homologyMap_comp]; rfl
      rw [hfac_VU, LinearMap.comp_apply, hvw]; exact hnat_sum _ _
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  | succ m =>
    let ψ := (homologyMap (subsetIncl (Set.inter_subset_inter hVW₁ hVW₂)) m).comp
      (absMVConnecting hV₁ hV₂ m)
    have hψ_fin : Module.Finite (ZMod 2) (LinearMap.range ψ) := by
      have hle : LinearMap.range ψ ≤ LinearMap.range (homologyMap (subsetIncl (Set.inter_subset_inter hVW₁ hVW₂)) m) := by
        rintro _ ⟨x, rfl⟩; exact ⟨absMVConnecting hV₁ hV₂ m x, rfl⟩
      have := h12 m
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hker_le : LinearMap.range ((homologyMap (subsetIncl
        (Set.union_subset_union (hVW₁.trans hWU₁) (hVW₂.trans hWU₂))) (m + 1)).domRestrict
        (LinearMap.ker ψ)) ≤ T := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      have hδ0 : absMVConnecting hW₁ hW₂ m
          (homologyMap (subsetIncl (Set.union_subset_union hVW₁ hVW₂)) (m + 1) x) = 0 := by
        rw [← absMVConnecting_natural hV₁ hV₂ hW₁ hW₂ hVW₁ hVW₂ m x]; exact hx
      obtain ⟨⟨w₁, w₂⟩, hw⟩ := (absMV_exact_at_union hW₁ hW₂ m).symm ▸ LinearMap.mem_ker.mpr hδ0
      change homologyMap (subsetIncl (Set.union_subset_union (hVW₁.trans hWU₁) (hVW₂.trans hWU₂))) (m + 1) x ∈ T
      rw [hfac_VU, LinearMap.comp_apply, ← hw]; exact hnat_sum w₁ w₂
    exact module_finite_range_of_ker_finite ψ _ hψ_fin
      (Module.Finite.of_injective (Submodule.inclusion hker_le) (Submodule.inclusion_injective hker_le))

section FiniteDim

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma finite_homology_of_empty (S : Set M) (hS : S = ∅) (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Homology ↥S k) := by
  subst hS
  have : Subsingleton (Mod2Homology (∅ : Set M) k) := ⟨fun x y ↦ by
    obtain ⟨z₁, rfl⟩ := homologyMk_surjective (∅ : Set M) k x
    obtain ⟨z₂, rfl⟩ := homologyMk_surjective (∅ : Set M) k y
    congr 1; apply Subtype.ext; apply (mod2ChainEquivFinsupp (∅ : Set M) k).injective
    ext σ; exact ((TopCat.of (∅ : Set M)).toSSetObjEquiv (.op (SimplexCategory.mk k)) σ
      (stdSimplex.vertex 0)).2.elim⟩
  exact module_finite_of_subsingleton

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma finite_homology_convex_open_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {B : Set M}
    (hBU : B ⊆ e.source) (hBconv : Convex ℝ (e '' B)) (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Homology ↥B k) := by
  by_cases hne : B.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c₀ : C(↥B, ↥B) := ContinuousMap.const ↥B ⟨x₀, hx₀⟩
    have hH : ContinuousMap.Homotopy (ContinuousMap.id ↥B) c₀ :=
      { toFun := fun p ↦ ⟨e.symm ((1 - (p.1 : ℝ)) • e p.2.1 + (p.1 : ℝ) • e x₀), by
          obtain ⟨z, hzB, hzEq⟩ := hBconv (Set.mem_image_of_mem e p.2.2) (Set.mem_image_of_mem e hx₀)
            (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))
          rw [← hzEq, e.left_inv (hBU hzB)]; exact hzB⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (e.continuousOn_symm.comp_continuous ?_ fun p : unitInterval × ↥B ↦
            (e.mapsTo.mono_left hBU).image_subset (hBconv (Set.mem_image_of_mem e p.2.2)
              (Set.mem_image_of_mem e hx₀) (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ)))) _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            ((e.continuousOn.mono hBU).comp_continuous (continuous_subtype_val.comp continuous_snd)
              fun p ↦ p.2.2)).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        map_zero_left := fun x ↦ Subtype.ext (by simp [e.left_inv (hBU x.2)])
        map_one_left := fun x ↦ Subtype.ext (by simp [c₀, e.left_inv (hBU hx₀)]) }
    let toPt : C(↥B, PUnit) := ContinuousMap.const ↥B PUnit.unit
    let fromPt : C(PUnit, ↥B) := ContinuousMap.const PUnit ⟨x₀, hx₀⟩
    have hsurj : Function.Surjective (homologyMap fromPt k) := fun x ↦
      ⟨homologyMap toPt k x, by
        rw [← LinearMap.comp_apply, ← homologyMap_comp]
        have := homologyMap_eq_of_homotopy hH k; rw [homologyMap_id] at this
        exact (LinearMap.congr_fun this x).symm⟩
    have : Module.Finite (ZMod 2) (Mod2Homology PUnit k) := by
      let e0 : PUnit ≃ₜ EuclideanSpace ℝ (Fin 0) :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl, right_inv := fun x ↦ Subsingleton.elim 0 x }
      let eP : Mod2Homology PUnit k ≃ₗ[ZMod 2] Mod2Homology (EuclideanSpace ℝ (Fin 0)) k :=
        LinearEquiv.ofLinearMap (homologyMap ⟨e0, e0.continuous⟩ k)
          (homologyMap ⟨e0.symm, e0.symm.continuous⟩ k)
          (by
            rw [← homologyMap_comp]
            have h1 : (⟨e0, e0.continuous⟩ : C(PUnit, _)).comp ⟨e0.symm, e0.symm.continuous⟩ =
                ContinuousMap.id _ := ContinuousMap.ext fun x ↦ Subsingleton.elim _ _
            rw [h1, homologyMap_id])
          (by
            rw [← homologyMap_comp]
            have h2 : (⟨e0.symm, e0.symm.continuous⟩ : C(_, PUnit)).comp ⟨e0, e0.continuous⟩ =
                ContinuousMap.id _ := ContinuousMap.ext fun _ ↦ rfl
            rw [h2, homologyMap_id])
      let eH := eP.trans (mod2HomologyEquivHMod2 (EuclideanSpace ℝ (Fin 0)) k)
      cases k with
      | zero => exact Module.Finite.equiv (eH.trans (sanity_HMod2_zero_euclidean 0)).symm
      | succ m =>
        have := eH.toEquiv.subsingleton_congr.mpr (sanity_HMod2_pos_euclidean 0 (Nat.succ_ne_zero m))
        exact module_finite_of_subsingleton
    exact Module.Finite.of_surjective (homologyMap fromPt k) hsurj
  · exact finite_homology_of_empty B (Set.not_nonempty_iff_eq_empty.mp hne) k

private lemma finRankIncl_of_finite_dom {X : Type} [TopologicalSpace X] {V U : Set X} (hVU : V ⊆ U)
    (hfin : ∀ k, Module.Finite (ZMod 2) (Mod2Homology ↥V k)) : FinRankIncl hVU := fun k ↦ by
  have := hfin k
  exact Module.Finite.of_surjective (homologyMap (subsetIncl hVU) k).rangeRestrict
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

private lemma finite_of_finRankIncl_self {X : Type} [TopologicalSpace X] (U : Set X)
    (h : FinRankIncl (subset_rfl : U ⊆ U)) (k : ℕ) : Module.Finite (ZMod 2) (Mod2Homology ↥U k) := by
  have := h k
  have htop : LinearMap.range (homologyMap (subsetIncl (subset_rfl : U ⊆ U)) k) = ⊤ := by
    have hid : subsetIncl (subset_rfl : U ⊆ U) = ContinuousMap.id ↥U := rfl
    rw [hid, homologyMap_id]; exact LinearMap.range_id
  exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma finite_homology_finset_convex_open_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Set M)
    (hBo : ∀ i ∈ s, IsOpen (B i)) (hBU : ∀ i ∈ s, B i ⊆ e.source)
    (hBconv : ∀ i ∈ s, Convex ℝ (e '' B i)) :
    ∀ k, Module.Finite (ZMod 2) (Mod2Homology ↥(⋃ i ∈ s, B i) k) := by
  induction s using Finset.induction_on generalizing B with
  | empty => intro k; exact finite_homology_of_empty _ (by simp) k
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, B i) = B a ∪ (⋃ i ∈ s, B i) := by ext x; simp
    rw [hEq]
    have h1 := finite_homology_convex_open_in_chart e (hBU a (Finset.mem_insert_self a s))
      (hBconv a (Finset.mem_insert_self a s))
    have h2 := ih B (fun i hi ↦ hBo i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hBU i (Finset.mem_insert_of_mem hi)) (fun i hi ↦ hBconv i (Finset.mem_insert_of_mem hi))
    have hInterEq : B a ∩ (⋃ i ∈ s, B i) = ⋃ i ∈ s, (B a ∩ B i) := Set.inter_iUnion₂ _ _
    have h12 : ∀ k, Module.Finite (ZMod 2) (Mod2Homology ↥(B a ∩ (⋃ i ∈ s, B i)) k) := by
      rw [hInterEq]
      refine ih (fun i ↦ B a ∩ B i)
        (fun i hi ↦ (hBo a (Finset.mem_insert_self a s)).inter (hBo i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ Set.inter_subset_left.trans (hBU a (Finset.mem_insert_self a s))) fun i hi ↦ ?_
      have himg : e '' (B a ∩ B i) = (e '' B a) ∩ (e '' B i) := by
        ext y; constructor
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩; exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
        · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩
          exact ⟨x₁, ⟨hx₁, e.injOn (hBU a (Finset.mem_insert_self a s) hx₁)
            (hBU i (Finset.mem_insert_of_mem hi) hx₂) hEq.symm ▸ hx₂⟩, rfl⟩
      rw [himg]; exact (hBconv a (Finset.mem_insert_self a s)).inter (hBconv i (Finset.mem_insert_of_mem hi))
    exact finite_of_finRankIncl_self _ (finRankIncl_union (hBo a (Finset.mem_insert_self a s))
      (isOpen_biUnion fun i hi ↦ hBo i (Finset.mem_insert_of_mem hi))
      (hBo a (Finset.mem_insert_self a s))
      (isOpen_biUnion fun i hi ↦ hBo i (Finset.mem_insert_of_mem hi))
      subset_rfl subset_rfl subset_rfl subset_rfl
      (finRankIncl_of_finite_dom subset_rfl h1) (finRankIncl_of_finite_dom subset_rfl h2)
      (finRankIncl_of_finite_dom subset_rfl h12))

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma exists_open_finite_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K U : Set M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hKe : K ⊆ e.source) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∀ k, Module.Finite (ZMod 2) (Mod2Homology ↥W k) := by
  classical
  have hWopen : IsOpen (e '' (U ∩ e.source)) :=
    (e.isOpen_image_iff_of_subset_source Set.inter_subset_right).mpr (hU.inter e.open_source)
  have hr : ∀ x : M, ∃ r > 0, x ∈ K →
      Metric.ball (e x) r ⊆ e.target ∧ e.symm '' Metric.ball (e x) r ⊆ U ∩ e.source := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWopen.inter e.open_target) (e x)
        ⟨⟨x, ⟨hKU hx, hKe hx⟩, rfl⟩, e.map_source (hKe hx)⟩
      refine ⟨ε, hε, fun _ ↦ ⟨hball.trans Set.inter_subset_right, ?_⟩⟩
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨z, hz, rfl⟩ := (hball hy).1; rwa [e.left_inv hz.2]
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_spec using hr
  let B : M → Set M := fun x ↦ e.source ∩ e ⁻¹' Metric.ball (e x) (r x)
  have hBo : ∀ x, IsOpen (B x) := fun x ↦ e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  obtain ⟨s, hsK, hsFin, hsCov⟩ := hKc.elim_finite_subcover_image (fun x _ ↦ hBo x)
    (fun x hx ↦ Set.mem_biUnion hx ⟨hKe hx, Metric.mem_ball_self (hr_pos x)⟩)
  let t := hsFin.toFinset
  refine ⟨⋃ x ∈ t, B x, isOpen_biUnion fun x _ ↦ hBo x,
    fun y hy ↦ by obtain ⟨x, hxs, hyB⟩ := Set.mem_iUnion₂.mp (hsCov hy); exact Set.mem_biUnion (hsFin.mem_toFinset.mpr hxs) hyB,
    Set.iUnion₂_subset fun x hx y ⟨hyU, hyB⟩ ↦ ((hr_spec x (hsK (hsFin.mem_toFinset.mp hx))).2 ⟨e y, hyB, e.left_inv hyU⟩).1,
    finite_homology_finset_convex_open_in_chart e t B (fun x _ ↦ hBo x) (fun _ _ ↦ Set.inter_subset_left) fun x hx ↦ ?_⟩
  have hrt := (hr_spec x (hsK (hsFin.mem_toFinset.mp hx))).1
  have himg : e '' B x = Metric.ball (e x) (r x) := by
    ext y; constructor
    · rintro ⟨z, ⟨_, hzB⟩, rfl⟩; exact hzB
    · intro hy; exact ⟨e.symm y, ⟨e.map_target (hrt hy), Set.mem_preimage.mpr (by rwa [e.right_inv (hrt hy)])⟩,
        e.right_inv (hrt hy)⟩
  rw [himg]; exact convex_ball (e x) (r x)

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
lemma exists_open_finRankIncl_of_finset_chart_compact {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (K : ι → Set M)
    (hKc : ∀ i ∈ s, IsCompact (K i)) (hKe : ∀ i ∈ s, K i ⊆ (e i).source) :
    ∀ {U : Set M}, IsOpen U → (⋃ i ∈ s, K i) ⊆ U →
      ∃ (V : Set M) (hVU : V ⊆ U), IsOpen V ∧ (⋃ i ∈ s, K i) ⊆ V ∧ FinRankIncl hVU := by
  induction s using Finset.induction_on with
  | empty =>
    intro U _ _
    exact ⟨∅, Set.empty_subset U, isOpen_empty, by simp,
      finRankIncl_of_finite_dom _ (finite_homology_of_empty ∅ rfl)⟩
  | @insert a s ha ih =>
    intro U hU hsub
    have hEq : (⋃ i ∈ insert a s, K i) = K a ∪ (⋃ i ∈ s, K i) := by ext x; simp
    rw [hEq] at hsub ⊢
    have hKa : IsCompact (K a) := hKc a (Finset.mem_insert_self a s)
    have hKs : IsCompact (⋃ i ∈ s, K i) :=
      s.isCompact_biUnion fun i hi ↦ hKc i (Finset.mem_insert_of_mem hi)
    obtain ⟨W₁, hW₁o, hK₁W₁, hW₁U, hW₁fin⟩ := exists_open_finite_in_chart (e a) hKa hU
      (Set.subset_union_left.trans hsub) (hKe a (Finset.mem_insert_self a s))
    obtain ⟨W₂, hW₂U, hW₂o, hK₂W₂, hW₂fr⟩ := ih (fun i hi ↦ hKc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hKe i (Finset.mem_insert_of_mem hi)) hU (Set.subset_union_right.trans hsub)
    obtain ⟨O, hOo, hInterO, hOW, hOfin⟩ := exists_open_finite_in_chart (e a) (hKa.inter hKs)
      (hW₁o.inter hW₂o) (Set.inter_subset_inter hK₁W₁ hK₂W₂)
      (Set.inter_subset_left.trans (hKe a (Finset.mem_insert_self a s)))
    have hdisj : Disjoint (K a \ O) ((⋃ i ∈ s, K i) \ O) := Set.disjoint_left.mpr fun x h1 h2 ↦
      h1.2 (hInterO ⟨h1.1, h2.1⟩)
    obtain ⟨N₁, N₂, hN₁o, hN₂o, hK₁N₁, hK₂N₂, hNdisj⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hKa.diff hOo) (hKs.diff hOo) hdisj
    let V₁ := W₁ ∩ (N₁ ∪ O); let V₂ := W₂ ∩ (N₂ ∪ O)
    have hV₁W₁ : V₁ ⊆ W₁ := Set.inter_subset_left
    have hV₂W₂ : V₂ ⊆ W₂ := Set.inter_subset_left
    have hVinter : V₁ ∩ V₂ = O := by
      ext x; constructor
      · rintro ⟨⟨_, hx1 | hxO⟩, ⟨_, hx2 | hxO'⟩⟩
        · exact (Set.disjoint_left.mp hNdisj hx1 hx2).elim
        · exact hxO'
        · exact hxO
        · exact hxO
      · intro hxO; exact ⟨⟨(hOW hxO).1, Or.inr hxO⟩, ⟨(hOW hxO).2, Or.inr hxO⟩⟩
    have hUunion : V₁ ∪ V₂ ⊆ U := Set.union_subset (hV₁W₁.trans hW₁U) (hV₂W₂.trans hW₂U)
    have hVUU : V₁ ∪ V₂ ⊆ U ∪ U := Set.union_subset_union (hV₁W₁.trans hW₁U) (hV₂W₂.trans hW₂U)
    have hUU : U ∪ U ⊆ U := Set.union_subset subset_rfl subset_rfl
    have hFR_raw := finRankIncl_union (hW₁o.inter (hN₁o.union hOo)) (hW₂o.inter (hN₂o.union hOo))
      hW₁o hW₂o hV₁W₁ hV₂W₂ hW₁U hW₂U
      (finRankIncl_of_finite_dom hW₁U hW₁fin) hW₂fr
      (finRankIncl_of_finite_dom _ fun k ↦ by rw [hVinter]; exact hOfin k)
    refine ⟨V₁ ∪ V₂, hUunion, (hW₁o.inter (hN₁o.union hOo)).union (hW₂o.inter (hN₂o.union hOo)),
      fun x hx ↦ hx.elim (fun hx₁ ↦ Or.inl ⟨hK₁W₁ hx₁, (em (x ∈ O)).elim Or.inr fun h ↦ Or.inl (hK₁N₁ ⟨hx₁, h⟩)⟩)
        (fun hx₂ ↦ Or.inr ⟨hK₂W₂ hx₂, (em (x ∈ O)).elim Or.inr fun h ↦ Or.inl (hK₂N₂ ⟨hx₂, h⟩)⟩),
      fun k ↦ ?_⟩
    have := hFR_raw k
    have hfac : homologyMap (subsetIncl hUunion) k =
        (homologyMap (subsetIncl hUU) k).comp (homologyMap (subsetIncl hVUU) k) :=
      homologyMap_comp (subsetIncl hUU) (subsetIncl hVUU) k
    rw [hfac]
    let g : LinearMap.range (homologyMap (subsetIncl hVUU) k) →ₗ[ZMod 2]
        LinearMap.range ((homologyMap (subsetIncl hUU) k).comp (homologyMap (subsetIncl hVUU) k)) :=
      { toFun := fun y ↦ ⟨homologyMap (subsetIncl hUU) k y.1,
          by obtain ⟨x, hx⟩ := y.2; exact ⟨x, by simp [hx]⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    exact Module.Finite.of_surjective g fun ⟨y, x, hx⟩ ↦ ⟨⟨_, ⟨x, rfl⟩⟩, Subtype.ext hx⟩

/-- **Unconditional Finite-Dimensionality of Mod-2 Homology:** For any compact Hausdorff
`d`-manifold `M` and every `k : ℕ`, `Mod2Homology M k` is finite-dimensional over `ZMod 2`. -/
theorem manifold_homology_finite (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Homology M k) := by
  classical
  obtain ⟨s, K, hK, hcov⟩ := exists_finset_chart_compact_cover (d := d) (M := M)
  obtain ⟨V, hVU, _, hcovV, hfr⟩ := exists_open_finRankIncl_of_finset_chart_compact s
    (fun x ↦ chartAt (EuclideanSpace ℝ (Fin d)) x) K
    (fun x hx ↦ (hK x hx).1) (fun x hx ↦ (hK x hx).2) isOpen_univ (by rw [hcov])
  have hVuniv : V = Set.univ := Set.eq_univ_of_univ_subset (hcov ▸ hcovV)
  have : Module.Finite (ZMod 2) (Mod2Homology ↥(Set.univ : Set M) k) := by
    subst hVuniv; exact finite_of_finRankIncl_self Set.univ hfr k
  let e : C(M, ↥(Set.univ : Set M)) := ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  exact Module.Finite.of_surjective (homologyMap (subspaceInclusion Set.univ) k) fun x ↦
    ⟨homologyMap e k x, by
      rw [← LinearMap.comp_apply, ← homologyMap_comp]
      change homologyMap (ContinuousMap.id M) k x = x; rw [homologyMap_id]; rfl⟩

/-- **Unconditional Finite-Dimensionality of Mod-2 Cohomology:** For any compact Hausdorff
`d`-manifold `M` and every `k : ℕ`, `Mod2Cohomology M k` is finite-dimensional over `ZMod 2`. -/
theorem manifold_cohomology_finite (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Cohomology M k) := by
  have := manifold_homology_finite d (M := M) k
  exact Module.Finite.equiv (universalCoeffEquiv M k).symm

end FiniteDim

/-! ### 3. Concrete Sanity Checks: `SmoothSphere n` and `RealProjManifold 2` -/

theorem sanity_smoothSphere_fundamentalClass (n : ℕ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    manifoldFundamentalClass n (SmoothSphere n) ≠ 0 :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  manifoldFundamentalClass_ne_zero

theorem sanity_smoothSphere_homology_vanish (n k : ℕ) (hk : n < k) :
    Subsingleton (Mod2Homology (SmoothSphere n) k) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  manifold_homology_subsingleton_of_gt (d := n) hk

theorem sanity_smoothSphere_homology_finite (n k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Homology (SmoothSphere n) k) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  manifold_homology_finite n k

theorem sanity_realProj2_fundamentalClass : manifoldFundamentalClass 2 (RealProjManifold 2) ≠ 0 :=
  manifoldFundamentalClass_ne_zero

theorem sanity_realProj2_homology_vanish (k : ℕ) (hk : 2 < k) :
    Subsingleton (Mod2Homology (RealProjManifold 2) k) :=
  manifold_homology_subsingleton_of_gt (d := 2) hk

theorem sanity_realProj2_cohomology_finite (k : ℕ) :
    Module.Finite (ZMod 2) (Mod2Cohomology (RealProjManifold 2) k) :=
  manifold_cohomology_finite 2 k

theorem sanity_realProj_fundamentalClass (n : ℕ) :
    manifoldFundamentalClass n (RealProjManifold n) ≠ 0 :=
  manifoldFundamentalClass_ne_zero

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
