/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralManifoldFiniteness
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralFundamentalClass
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralMVDualityData

/-!
# Unconditional Integral Poincaré Duality on Oriented Manifolds

Building on `IntegralManifoldFiniteness`, `IntegralFundamentalClass`, and `IntegralMVDualityData`,
proves Hatcher's Theorem 3.26 and Poincaré duality with `ℤ` coefficients unconditionally for every
oriented compact Hausdorff `d`-manifold `(M, O)`:

1. **Chart-convex open base case (`intDualityMap_chartConvexOpen_bijective`):** compact convex
   cofinality (`exists_compactConvex_superset`) and `intRelKronecker_bijective_of_prev_free`
   establish bijectivity of `intDualityMap` on every chart-convex open subset of `M`.
2. **All open subsets (`intManifold_dualityMap_bijective`):** directed-union duality
   (`intDualityMap_directedUnion_bijective`) and finite-union Mayer–Vietoris
   (`intDualityMap_biUnion_bijective`) extend bijectivity to every open `U ⊆ M`.
3. **Closed-manifold integral Poincaré duality (`orientedManifold_integral_poincare_duality`,
   `intPoincareDualityEquiv`, `intManifold_cohomology_finite`, `intPoincareDuality_cup_unimodular`):**
   bijectivity of `intPoincareDualityMap d M O k hk` (`x ↦ x ⌢ [M]_ℤ`), vanishing above degree `d`,
   finite generation of cohomology, and unimodularity of the torsion-free cup-product pairing.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

/-! ### 1. Chart-Convex Open Base Case -/

private lemma intTopHomology_contractible_zero_eq_kronecker (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (z : IntTopHomology X 0) :
    intTopHomology_contractible_zero_equiv X z = intHomologyKronecker (topSSet X) 0 (intCohomologyOne (topSSet X)) z :=
  Quotient.inductionOn' z fun c => by
    change intKronecker (topSSet PUnit.{1}) 0 (intCochainOne (topSSet PUnit.{1}))
      (intChainMap (topSSetMap ⟨fun _ => PUnit.unit, continuous_const⟩) 0 c.1) = intKronecker (topSSet X) 0 (intCochainOne (topSSet X)) c.1
    rw [intKronecker_chainMap]; rfl

/-- Base case: `intDualityMap` is bijective on every chart-convex open subset `W ⊆ e.source`. -/
theorem intDualityMap_chartConvexOpen_bijective {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (O : IntOrientationSystem M d) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    {W : Set M} (hW : IsOpen W) (hWe : W ⊆ e.source) (hconv : Convex ℝ (e '' W)) (k : ℕ) :
    Function.Bijective (intDualityMap O W hW k) := by
  by_cases hne : W.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let K₀ : CompactIn W := ⟨{x₀}, isCompact_singleton, Set.singleton_subset_iff.mpr hx₀⟩
    have heW_open : IsOpen (e '' W) := by
      have hEq : e '' W = e.target ∩ e.symm ⁻¹' W := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨x, hxW, hxy⟩ => ⟨hxy ▸ e.map_source (hWe hxW), hxy ▸ (e.left_inv (hWe hxW)).symm ▸ hxW⟩,
          fun ⟨hyT, hyW⟩ => ⟨e.symm y, hyW, e.right_inv hyT⟩⟩
      rw [hEq]; exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
    let φ : ↥W ≃ₜ ↥(e '' W) :=
      { toFun := fun u => ⟨e u.1, u.1, u.2, rfl⟩
        invFun := fun v => ⟨e.symm v.1, by rcases v.2 with ⟨x, hxW, hxv⟩; rw [← hxv, e.left_inv (hWe hxW)]; exact hxW⟩
        left_inv := fun u => Subtype.ext (e.left_inv (hWe u.2))
        right_inv := fun v => Subtype.ext (by change e (e.symm v.1) = v.1; rcases v.2 with ⟨x, hxW, hxv⟩; rw [← hxv, e.right_inv (e.map_source (hWe hxW))])
        continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val fun u => hWe u.2).subtype_mk _
        continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val fun v => by
          rcases v.2 with ⟨x, hxW, hxv⟩; rw [← hxv]; exact e.map_source (hWe hxW)).subtype_mk fun v => by
          rcases v.2 with ⟨x, hxW, hxv⟩; change e.symm v.1 ∈ W; rw [← hxv, e.left_inv (hWe hxW)]; exact hxW }
    have : ContractibleSpace ↥(e '' W) := hconv.contractibleSpace ⟨e x₀, x₀, hx₀, rfl⟩
    have hK0_sub : ∀ m, m ≠ d → Subsingleton (IntTopRelHomology ↥W (uCompl W K₀) m) := fun m hm => by
      have hExc : Wᶜ ⊆ interior ({x₀}ᶜ : Set M) := by
        rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx₀)
      have hsub : Subtype.val ⁻¹' ({x₀}ᶜ : Set M) = uCompl W K₀ := by ext u; simp [uCompl, K₀]
      exact ((intTopRelHomologyEquivOfEq hsub.symm m).trans ((intTopRelHomology_excision_open hW hExc m).trans
        (intChartLocalHomologyEquiv e (hWe hx₀) m))).toEquiv.subsingleton_congr.mpr (intEuclidLocalHomology_subsingleton_of_ne d hm)
    have hK0_free : ∀ m, Module.Free ℤ (IntTopRelHomology ↥W (uCompl W K₀) m) := fun m => by
      by_cases hm : m = d
      · subst hm; exact Module.Free.of_equiv (LinearEquiv.ofBijective _ (O.fundClass_singleton_generates W hW x₀ hx₀))
      · have := hK0_sub m hm; exact Module.Free.of_subsingleton ℤ _
    have hCofinal : ∀ K : CompactIn W, ∃ L : CompactIn W, Convex ℝ (e '' L.1) ∧ x₀ ∈ L.1 ∧ K ≤ L := fun K => by
      let K' : CompactIn (e '' W) := ⟨e '' K.1, K.2.1.image_of_continuousOn (e.continuousOn.mono (K.2.2.trans hWe)), Set.image_mono K.2.2⟩
      obtain ⟨L', hL'conv, hx₀L', hKL'⟩ := exists_compactConvex_superset heW_open hconv ⟨x₀, hx₀, rfl⟩ K'
      have hL'T : L'.1 ⊆ e.target := L'.2.2.trans (e.mapsTo.mono_left hWe).image_subset
      have hLsub : e.symm '' L'.1 ⊆ W := by
        rintro _ ⟨y, hyL', rfl⟩; rcases L'.2.2 hyL' with ⟨w, hwW, rfl⟩; rwa [e.left_inv (hWe hwW)]
      have heL : e '' (e.symm '' L'.1) = L'.1 := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨_, ⟨z, hzL', rfl⟩, hy⟩ => hy ▸ (e.right_inv (hL'T hzL')).symm ▸ hzL',
          fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hL'T hy)⟩⟩
      refine ⟨⟨e.symm '' L'.1, L'.2.1.image_of_continuousOn (e.continuousOn_symm.mono hL'T), hLsub⟩, heL.symm ▸ hL'conv,
        ⟨e x₀, hx₀L', e.left_inv (hWe hx₀)⟩, fun z hzK => ⟨e z, hKL' ⟨z, hzK, rfl⟩, e.left_inv (hWe (K.2.2 hzK))⟩⟩
    have hResBij : ∀ (L : CompactIn W) (hLconv : Convex ℝ (e '' L.1)) (hx₀L : x₀ ∈ L.1) (m : ℕ),
        Function.Bijective (intCompactRes W m K₀ L (Set.singleton_subset_iff.mpr hx₀L)) := fun L hLconv hx₀L m => by
      have hK0L : K₀ ≤ L := Set.singleton_subset_iff.mpr hx₀L
      have hHomBij : ∀ r, Function.Bijective (intTopRelHomologyMap (ContinuousMap.id ↥W) (uCompl_mapsTo W hK0L) r) := fun r => by
        have hExcL : Wᶜ ⊆ interior (L.1ᶜ : Set M) := by rw [L.2.1.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr L.2.2
        have hExc0 : Wᶜ ⊆ interior ({x₀}ᶜ : Set M) := by rw [isOpen_compl_singleton.interior_eq]; exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx₀)
        have hsubL : Subtype.val ⁻¹' (L.1ᶜ : Set M) = uCompl W L := rfl
        have hsub0 : Subtype.val ⁻¹' ({x₀}ᶜ : Set M) = uCompl W K₀ := by ext u; simp [uCompl, K₀]
        let eL := (intTopRelHomologyEquivOfEq hsubL.symm r).trans (intTopRelHomology_excision_open hW hExcL r)
        let e0 := (intTopRelHomologyEquivOfEq hsub0.symm r).trans (intTopRelHomology_excision_open hW hExc0 r)
        have hsq : ∀ z, e0 (intTopRelHomologyMap (ContinuousMap.id ↥W) (uCompl_mapsTo W hK0L) r z) = intLocalRestrictMap x₀ hx₀L r (eL z) := fun z => by
          have haux : ∀ (S : Set ↥W) (hS : S = uCompl W K₀) (hMS : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, M)) S ({x₀}ᶜ : Set M))
              (hLS : Set.MapsTo (ContinuousMap.id ↥W) (uCompl W L) S),
              intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMS r (intTopRelHomologyEquivOfEq hS.symm r
                (intTopRelHomologyMap (ContinuousMap.id ↥W) (uCompl_mapsTo W hK0L) r z)) =
                intLocalRestrictMap x₀ hx₀L r (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) r z) := by
            rintro _ rfl hMS hLS; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
            exact (intTopRelHomologyMap_comp_apply (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun u hu => hMS (hLS hu)) (fun _ => rfl) r z).trans
              (intTopRelHomologyMap_comp_apply (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun u hu => hMS (hLS hu)) (fun _ => rfl) r z).symm
          exact haux (Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) hsub0 (fun _ h => h) (uCompl_mapsTo W hK0L)
        have hfun : (intTopRelHomologyMap (ContinuousMap.id ↥W) (uCompl_mapsTo W hK0L) r : _ → _) = e0.symm ∘ intLocalRestrictMap x₀ hx₀L r ∘ eL :=
          funext fun z => (e0.symm_apply_apply _).symm.trans (congrArg e0.symm (hsq z))
        rw [hfun]; exact e0.symm.bijective.comp ((intRelHomology_chart_convex_iso_point e L.2.1 (L.2.2.trans hWe) hLconv hx₀L r).comp eL.bijective)
      have hL_free : ∀ r, Module.Free ℤ (IntTopRelHomology ↥W (uCompl W L) r) := fun r =>
        Module.Free.of_equiv (LinearEquiv.ofBijective _ (hHomBij r)).symm
      let eK := LinearEquiv.ofBijective _ (intRelKronecker_bijective_of_prev_free (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) m (Or.inr (hK0_free (m - 1))))
      let eL := LinearEquiv.ofBijective _ (intRelKronecker_bijective_of_prev_free (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W L)) m (Or.inr (hL_free (m - 1))))
      let eH := LinearEquiv.ofBijective _ (hHomBij m)
      have hsq : ∀ α, eL (intCompactRes W m K₀ L hK0L α) = (eK α).comp eH.toLinearMap := fun α =>
        LinearMap.ext fun z => Quotient.inductionOn₂' α z fun α z => by
          change intKronecker (topSSet ↥W) m (intCochainMap (topSSetMap (ContinuousMap.id ↥W)) m α.1) z.1 =
            intKronecker (topSSet ↥W) m α.1 (intChainMap (topSSetMap (ContinuousMap.id ↥W)) m z.1)
          rw [intKronecker_chainMap]
      let dualE : (IntTopRelHomology ↥W (uCompl W K₀) m →ₗ[ℤ] ℤ) ≃ₗ[ℤ] (IntTopRelHomology ↥W (uCompl W L) m →ₗ[ℤ] ℤ) :=
        LinearEquiv.ofLinearMap (LinearMap.lcomp ℤ ℤ eH.toLinearMap) (LinearMap.lcomp ℤ ℤ eH.symm.toLinearMap)
          (LinearMap.ext fun f => LinearMap.ext fun z => congrArg f (eH.symm_apply_apply z))
          (LinearMap.ext fun f => LinearMap.ext fun z => congrArg f (eH.apply_symm_apply z))
      have hfun : (intCompactRes W m K₀ L hK0L : _ → _) = eL.symm ∘ dualE ∘ eK :=
        funext fun α => (eL.symm_apply_apply _).symm.trans (congrArg eL.symm (hsq α))
      rw [hfun]; exact eL.symm.bijective.comp (dualE.bijective.comp eK.bijective)
    have hOfBij : Function.Bijective (intCompactCohomologyOf W k K₀) := by
      refine ⟨fun α β hαβ => ?_, fun x => ?_⟩
      · have h0 : intCompactCohomologyOf W k K₀ (α - β) = 0 := by rw [map_sub, hαβ, sub_self]
        obtain ⟨K, hK0K, hres⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0
        obtain ⟨L, hLconv, hx₀L, hKL⟩ := hCofinal K
        have hcomp : intCompactRes W k K₀ L (hK0K.trans hKL) (α - β) = 0 := by
          rw [← intCompactRes_comp hK0K hKL, hres, map_zero]
        exact sub_eq_zero.mp ((hResBij L hLconv hx₀L k).1 (hcomp.trans (map_zero _).symm))
      · obtain ⟨K, α, rfl⟩ := intCompactCohomology_exists_of W k x
        obtain ⟨L, hLconv, hx₀L, hKL⟩ := hCofinal K
        obtain ⟨β, hβ⟩ := (hResBij L hLconv hx₀L k).2 (intCompactRes W k K L hKL α)
        exact ⟨β, by rw [← intCompactCohomologyOf_res (Set.singleton_subset_iff.mpr hx₀L), hβ, intCompactCohomologyOf_res hKL]⟩
    by_cases hkd : k = d
    · subst hkd
      let eZ : IntZHomology ↥W ((k : ℤ) - k) ≃ₗ[ℤ] ℤ :=
        (intZHomologySubEquiv ↥W le_rfl).trans ((intTopHomologyEquivOfHomeomorph φ (k - k)).trans
          (Nat.sub_self k ▸ intTopHomology_contractible_zero_equiv ↥(e '' W)))
      have hcomp_bij : Function.Bijective (fun α => eZ (intDualityMap O W hW k (intCompactCohomologyOf W k K₀ α))) := by
        let eK := LinearEquiv.ofBijective _ (intRelKronecker_bijective_of_prev_free (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) k (Or.inr (hK0_free (k - 1))))
        let eG := LinearEquiv.ofBijective _ (O.fundClass_singleton_generates W hW x₀ hx₀)
        let ev : (IntTopRelHomology ↥W (uCompl W K₀) k →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ :=
          LinearEquiv.ofLinearMap (LinearMap.applyₗ (O.fundClass W hW K₀))
            { toFun := fun c => c • eG.symm.toLinearMap, map_add' := fun _ _ => add_smul _ _ _, map_smul' := fun _ _ => mul_smul _ _ _ }
            (LinearMap.ext fun c => by
              change (c • eG.symm.toLinearMap) (O.fundClass W hW K₀) = c
              have h1 : eG.symm (O.fundClass W hW K₀) = 1 := eG.injective (by rw [eG.apply_symm_apply]; exact (one_zsmul _).symm)
              simp [h1])
            (LinearMap.ext fun ψ => LinearMap.ext fun z => by
              obtain ⟨m, rfl⟩ := eG.surjective z
              change (ψ (O.fundClass W hW K₀) • eG.symm.toLinearMap) (eG m) = ψ (eG m)
              rw [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, eG.symm_apply_apply, show eG m = m • O.fundClass W hW K₀ from rfl, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm])
        have hEq : (fun α => eZ (intDualityMap O W hW k (intCompactCohomologyOf W k K₀ α))) = ev ∘ eK := funext fun α => by
          have hD : intZHomologySubEquiv ↥W le_rfl (intDualityMap O W hW k (intCompactCohomologyOf W k K₀ α)) =
              intRelCapRel (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀))
                (intRelHomologyCast _ _ (Nat.sub_add_cancel le_rfl).symm (O.fundClass W hW K₀)) α := by
            dsimp only [intDualityMap]; rw [dif_pos le_rfl]; change intZHomologySubEquiv _ le_rfl ((intZHomologySubEquiv _ le_rfl).symm _) = _
            rw [LinearEquiv.apply_symm_apply, intCompactCohomologyLift_of]
          have h0 : ∀ (n : ℕ) (hn : n = 0) (w : IntTopHomology ↥W n),
              (hn ▸ intTopHomology_contractible_zero_equiv ↥(e '' W)) (intTopHomologyEquivOfHomeomorph φ n w) =
                intHomologyKronecker (topSSet ↥W) 0 (intCohomologyOne (topSSet ↥W)) (hn ▸ w) := by
            rintro _ rfl w; rw [intTopHomology_contractible_zero_eq_kronecker]
            exact Quotient.inductionOn' w fun c => by
              change intKronecker (topSSet ↥(e '' W)) 0 (intCochainOne _) (intChainMap (topSSetMap ⟨φ, φ.continuous⟩) 0 c.1) = _
              rw [intKronecker_chainMap]; rfl
          have hcast : ∀ (n : ℕ) (hn : n = 0) (heq : k = n + k) (z : IntTopRelHomology ↥W (uCompl W K₀) k),
              intHomologyKronecker (topSSet ↥W) 0 (intCohomologyOne (topSSet ↥W))
                (hn ▸ intRelCapRel (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) (intRelHomologyCast _ _ heq z) α) =
              intRelKronecker (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) k α z := by
            rintro _ rfl heq z
            rw [intKronecker_intRelCapRel (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) (p := 0) (q := k)]
            refine Quotient.inductionOn₂' α z fun α z => ?_
            have h0k : k = 0 + k := (Nat.zero_add k).symm
            have hcup1 : intCochainCup (topSSet ↥W) (p := 0) (q := k) (intCochainOne (topSSet ↥W)) α.1 =
                (h0k ▸ α.1 : IntCochain (topSSet ↥W) (0 + k)) := by
              funext σ; change intCochainOne (topSSet ↥W) _ * α.1 ((topSSet ↥W).map (backFace 0 k).op σ) = _
              simp only [intCochainOne, one_mul]
              have haux : ∀ (m : ℕ) (hm : k = m) (f : ⦋k⦌ ⟶ ⦋m⦌) (hf : ∀ i : Fin (k + 1), (f.toOrderHom i).1 = i.1) (τ : (topSSet ↥W) _⦋m⦌),
                  α.1 ((topSSet ↥W).map f.op τ) = (hm ▸ α.1 : IntCochain (topSSet ↥W) m) τ := by
                rintro _ rfl f hf τ; have : f = 𝟙 ⦋k⦌ := by ext i; exact hf i
                rw [this, op_id]; exact congrArg α.1 (Functor.map_id_apply (topSSet ↥W) (op ⦋k⦌) τ)
              exact haux (0 + k) h0k (backFace 0 k) (fun i => by simp [backFace]) σ
            have haux2 : ∀ (m : ℕ) (hm : k = m) (β : intRelCocycles (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) m)
                (_ : β.1 = (hm ▸ α.1 : IntCochain (topSSet ↥W) m)),
                intRelKronecker (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) m (intRelCohomologyMk _ _ m β)
                  (intRelHomologyCast _ _ hm (intRelHomologyMk _ _ k z)) =
                intRelKronecker (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) k (intRelCohomologyMk _ _ k α) (intRelHomologyMk _ _ k z) := by
              rintro _ rfl β hβ; change intKronecker (topSSet ↥W) k β.1 z.1 = intKronecker (topSSet ↥W) k α.1 z.1; rw [hβ]
            change intRelKronecker (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) (0 + k)
                (intCupRelRight (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) (intCohomologyMk (topSSet ↥W) 0
                  ⟨intCochainOne (topSSet ↥W), by funext σ; simp [intCoboundary, intCochainOne, Fin.sum_univ_two]⟩)
                  (intRelCohomologyMk _ _ k α)) (intRelHomologyCast _ _ heq (intRelHomologyMk _ _ k z)) =
              intRelKronecker (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) k (intRelCohomologyMk _ _ k α) (intRelHomologyMk _ _ k z)
            rw [intCupRelRight_mk]
            exact haux2 (0 + k) heq _ hcup1
          show (Nat.sub_self k ▸ intTopHomology_contractible_zero_equiv ↥(e '' W))
            (intTopHomologyEquivOfHomeomorph φ (k - k) (intZHomologySubEquiv ↥W le_rfl (intDualityMap O W hW k (intCompactCohomologyOf W k K₀ α)))) = _
          rw [hD, h0 (k - k) (Nat.sub_self k), hcast (k - k) (Nat.sub_self k) (Nat.sub_add_cancel le_rfl).symm]; rfl
        rw [hEq]; exact ev.bijective.comp eK.bijective
      exact (Function.Bijective.of_comp_iff' eZ.bijective _).mp ((Function.Bijective.of_comp_iff _ hOfBij).mp hcomp_bij)
    · have hdom : Subsingleton (IntCompactCohomology W k) := by
        let eK := LinearEquiv.ofBijective _ (intRelKronecker_bijective_of_prev_free (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W K₀)) k (Or.inr (hK0_free (k - 1))))
        have := hK0_sub k hkd
        have hhom : Subsingleton (IntTopRelHomology ↥W (uCompl W K₀) k →ₗ[ℤ] ℤ) := ⟨fun f g => LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
        exact (LinearEquiv.ofBijective _ hOfBij).symm.toEquiv.subsingleton_congr.mpr (eK.toEquiv.subsingleton_congr.mpr hhom)
      have hcod : Subsingleton (IntZHomology ↥W ((d : ℤ) - k)) := by
        by_cases hle : k ≤ d
        · exact ((intZHomologySubEquiv ↥W hle).trans (intTopHomologyEquivOfHomeomorph φ (d - k))).toEquiv.subsingleton_congr.mpr
            (intTopHomology_contractible_pos_subsingleton ↥(e '' W) (d - k) (by omega))
        · exact intZHomology_subsingleton_of_neg ↥W (by omega)
      exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  · exact intDualityMap_bijective_of_eq O isOpen_empty hW (Set.not_nonempty_iff_eq_empty.mp hne).symm k (intDualityMap_empty_bijective O k)

/-! ### 2. Directed-Union Duality and Arbitrary Open Subsets of Manifolds -/

private lemma exists_mem_directed_of_isCompact {M ι : Type} [TopologicalSpace M] {U : ι → Set M}
    (hUo : ∀ i, IsOpen (U i)) (hdir : ∀ i j, ∃ k, U i ⊆ U k ∧ U j ⊆ U k) [Nonempty ι]
    {K : Set M} (hKc : IsCompact K) (hKU : K ⊆ ⋃ i, U i) : ∃ i, K ⊆ U i := by
  classical
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hUo hKU
  have hfin : ∀ t : Finset ι, ∃ i, (⋃ j ∈ t, U j) ⊆ U i := fun t => by
    induction t using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert a t' _ ih =>
      obtain ⟨i, hi⟩ := ih; obtain ⟨k, hki, hka⟩ := hdir i a
      refine ⟨k, fun x hx => ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_insert] at hx
      rcases hx with ⟨j, rfl | hjt', hxj⟩
      · exact hka hxj
      · exact hki (hi (Set.mem_iUnion₂.mpr ⟨j, hjt', hxj⟩))
  obtain ⟨i, hi⟩ := hfin s; exact ⟨i, hs.trans hi⟩

private lemma exists_chain_in_directed_union {M ι : Type} [TopologicalSpace M] {U : ι → Set M}
    (hUo : ∀ i, IsOpen (U i)) (hdir : ∀ i j, ∃ k, U i ⊆ U k ∧ U j ⊆ U k) [Nonempty ι]
    {n : ℕ} (c : IntChain (topSSet ↥(⋃ i, U i : Set M)) n) :
    ∃ (i : ι) (c' : IntChain (topSSet ↥(U i)) n), intChainMap (topSSetMap (openIncl (Set.subset_iUnion U i))) n c' = c := by
  classical
  let W : Set M := ⋃ i, U i
  let K : Set M := ⋃ σ ∈ c.support, Set.range (fun t : stdSimplex ℝ (Fin (n + 1)) => (((TopCat.of ↥W).toSSetObjEquiv (op ⦋n⦌) σ) t).1)
  have hKc : IsCompact K := c.support.isCompact_biUnion fun σ _ => by
    rw [← Set.image_univ]
    exact (isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex_fin (Fin (n + 1)))).image
      (continuous_subtype_val.comp ((TopCat.of ↥W).toSSetObjEquiv (op ⦋n⦌) σ).continuous)
  have hKW : K ⊆ W := by
    intro y hy; simp only [K, Set.mem_iUnion, Set.mem_range] at hy
    rcases hy with ⟨σ, _, t, rfl⟩; exact (((TopCat.of ↥W).toSSetObjEquiv (op ⦋n⦌) σ) t).2
  obtain ⟨i, hi⟩ := exists_mem_directed_of_isCompact hUo hdir hKc hKW
  let lift : ∀ σ ∈ c.support, (topSSet ↥(U i)) _⦋n⦌ := fun σ hσ =>
    ((TopCat.of ↥(U i)).toSSetObjEquiv (op ⦋n⦌)).symm
      ⟨fun t => ⟨(((TopCat.of ↥W).toSSetObjEquiv (op ⦋n⦌) σ) t).1, hi (Set.mem_iUnion₂.mpr ⟨σ, hσ, t, rfl⟩)⟩,
       (continuous_subtype_val.comp ((TopCat.of ↥W).toSSetObjEquiv (op ⦋n⦌) σ).continuous).subtype_mk _⟩
  refine ⟨i, c.sum fun σ r => if hσ : σ ∈ c.support then Finsupp.single (lift σ hσ) r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single c]
  refine Finsupp.sum_congr fun σ hσ => ?_
  rw [dif_pos hσ, intChainMap_single]
  exact congrArg (fun τ => Finsupp.single τ (c σ)) (((TopCat.of ↥W).toSSetObjEquiv (op ⦋n⦌)).injective (by ext _; rfl))

private lemma intZHomologySubEquiv_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {d k : ℕ} (hk : k ≤ d) (z : IntZHomology X ((d : ℤ) - k)) :
    intZHomologySubEquiv Y hk (intZHomologyMap f ((d : ℤ) - k) z) =
      intTopHomologyMap f (d - k) (intZHomologySubEquiv X hk z) := by
  have h1 := intZHomEquivNat_map f (show ((d - k : ℕ) : ℤ) = (d : ℤ) - k by omega) z
  rw [intZHomEquivNat_eq_subEquiv _ hk rfl, intZHomEquivNat_eq_subEquiv _ hk rfl] at h1
  exact h1

/-- **Directed-Union Integral Duality:** if `intDualityMap` is bijective on every member of a
directed open cover `U i`, it is bijective on `⋃ i, U i`. -/
theorem intDualityMap_directedUnion_bijective {M ι : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    (O : IntOrientationSystem M d) {U : ι → Set M} (hUo : ∀ i, IsOpen (U i))
    (hdir : ∀ i j, ∃ k, U i ⊆ U k ∧ U j ⊆ U k) [Nonempty ι]
    (hBi : ∀ i k, Function.Bijective (intDualityMap O (U i) (hUo i) k)) (k : ℕ) :
    Function.Bijective (intDualityMap O (⋃ i, U i) (isOpen_iUnion hUo) k) := by
  let W : Set M := ⋃ i, U i; have hW : IsOpen W := isOpen_iUnion hUo
  constructor
  · intro x y hxy; rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy; generalize x - y = u at hxy ⊢
    obtain ⟨K, α, rfl⟩ := intCompactCohomology_exists_of W k u
    obtain ⟨i₁, hi₁⟩ := exists_mem_directed_of_isCompact hUo hdir K.2.1 K.2.2
    let K₁ : CompactIn (U i₁) := ⟨K.1, K.2.1, hi₁⟩
    let u₁ : IntCompactCohomology (U i₁) k := intCompactCohomologyOf (U i₁) k K₁ (intOpenInclRelCohomologyEquiv (hUo i₁) (Set.subset_iUnion U i₁) K₁ k α)
    have hu₁ : intCompactCohomologyPush (hUo i₁) (Set.subset_iUnion U i₁) k u₁ = intCompactCohomologyOf W k K α := by
      rw [intCompactCohomologyPush_of, LinearEquiv.symm_apply_apply]
    rw [← hu₁, intDualityMap_compactCohomologyPush O (hUo i₁) hW (Set.subset_iUnion U i₁) k u₁] at hxy
    by_cases hk : k ≤ d
    · have h0 : intTopHomologyMap (openIncl (Set.subset_iUnion U i₁)) (d - k) (intZHomologySubEquiv ↥(U i₁) hk (intDualityMap O (U i₁) (hUo i₁) k u₁)) = 0 := by
        rw [← intZHomologySubEquiv_map, hxy, map_zero]
      obtain ⟨z₁, hz₁⟩ := Submodule.Quotient.mk_surjective _ (intZHomologySubEquiv ↥(U i₁) hk (intDualityMap O (U i₁) (hUo i₁) k u₁))
      rw [← hz₁] at h0
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
      obtain ⟨i₂, w₂, hw₂⟩ := exists_chain_in_directed_union hUo hdir w
      obtain ⟨i₃, h13, h23⟩ := hdir i₁ i₂
      let w₃ := intChainMap (topSSetMap (openIncl h23)) (d - k + 1) w₂
      have hw₃ : intBoundary (topSSet ↥(U i₃)) (d - k) w₃ = intChainMap (topSSetMap (openIncl h13)) (d - k) z₁.1 := by
        apply intChainMap_openIncl_inj (Set.subset_iUnion U i₃) (d - k)
        rw [intChainMap_boundary, ← intChainMap_comp, ← intChainMap_comp]
        change intBoundary (topSSet ↥W) (d - k) (intChainMap (topSSetMap (openIncl (Set.subset_iUnion U i₂))) (d - k + 1) w₂) = _
        rw [hw₂]; exact congrArg Subtype.val hw
      have hpush0 : intDualityMap O (U i₃) (hUo i₃) k (intCompactCohomologyPush (hUo i₁) h13 k u₁) = 0 := by
        rw [intDualityMap_compactCohomologyPush O (hUo i₁) (hUo i₃) h13 k u₁]
        apply (intZHomologySubEquiv ↥(U i₃) hk).injective; rw [map_zero, intZHomologySubEquiv_map, ← hz₁]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w₃, Subtype.ext hw₃⟩
      have hu₃ : intCompactCohomologyPush (hUo i₁) h13 k u₁ = 0 := (hBi i₃ k).1 (hpush0.trans (map_zero _).symm)
      rw [← hu₁, ← intCompactCohomologyPush_comp (hUo i₁) (hUo i₃) h13 (Set.subset_iUnion U i₃) k u₁, hu₃, map_zero]
    · have := intZHomology_subsingleton_of_neg ↥(U i₁) (m := (d : ℤ) - k) (by omega)
      have hu₁0 : u₁ = 0 := (hBi i₁ k).1 (Subsingleton.elim _ _)
      rw [← hu₁, hu₁0, map_zero]
  · intro y
    by_cases hk : k ≤ d
    · obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (intZHomologySubEquiv ↥W hk y)
      obtain ⟨i, c, hc⟩ := exists_chain_in_directed_union hUo hdir z.1
      have hc_cyc : c ∈ intCycles (topSSet ↥(U i)) (d - k) := by
        have haux : ∀ (n : ℕ) (c' : IntChain (topSSet ↥(U i)) n) (z' : intCycles (topSSet ↥W) n),
            intChainMap (topSSetMap (openIncl (Set.subset_iUnion U i))) n c' = z'.1 → c' ∈ intCycles (topSSet ↥(U i)) n := by
          intro n c' z' hc'; cases n with
          | zero => trivial
          | succ m =>
            change intBoundary _ m c' = 0; apply intChainMap_openIncl_inj (Set.subset_iUnion U i) m
            rw [map_zero, intChainMap_boundary, hc']; exact z'.2
        exact haux (d - k) c z hc
      obtain ⟨x, hx⟩ := (hBi i k).2 ((intZHomologySubEquiv ↥(U i) hk).symm (intHomologyMk _ (d - k) ⟨c, hc_cyc⟩))
      refine ⟨intCompactCohomologyPush (hUo i) (Set.subset_iUnion U i) k x, ?_⟩
      rw [intDualityMap_compactCohomologyPush O (hUo i) hW (Set.subset_iUnion U i) k x, hx]
      apply (intZHomologySubEquiv ↥W hk).injective
      rw [intZHomologySubEquiv_map, LinearEquiv.apply_symm_apply, ← hz]; exact congrArg (intHomologyMk _ (d - k)) (Subtype.ext hc)
    · have := intZHomology_subsingleton_of_neg ↥W (m := (d : ℤ) - k) (by omega)
      exact ⟨0, Subsingleton.elim _ y⟩

/-- `intDualityMap` is bijective on every open subset `U₀ ⊆ e.source` of a single chart. -/
theorem intDualityMap_chartOpen_bijective {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntOrientationSystem M d)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {U₀ : Set M} (hU₀ : IsOpen U₀) (hU₀e : U₀ ⊆ e.source) (k : ℕ) :
    Function.Bijective (intDualityMap O U₀ hU₀ k) := by
  have : LocallyCompactSpace M := intManifoldLocallyCompactSpace (d := d) M
  let ι := { W : Set M // IsOpen W ∧ W ⊆ U₀ ∧ Convex ℝ (e '' W) }
  let U : Finset ι → Set M := fun s => ⋃ W ∈ s, W.1
  have hUo : ∀ s : Finset ι, IsOpen (U s) := fun s => isOpen_biUnion fun W _ => W.2.1
  have hBi : ∀ (s : Finset ι) m, Function.Bijective (intDualityMap O (U s) (hUo s) m) := fun s =>
    intDualityMap_biUnion_bijective O (fun A B hA hB => intMVDualityDataOfLocallyCompact O A B hA hB) s (fun W => W.1) (fun W _ => W.2.1)
      fun t ht _ m => by
        obtain ⟨W₀, hW₀⟩ := ht
        have hsub : (⋂ W ∈ t, W.1) ⊆ e.source := fun x hx => hU₀e (W₀.2.2.1 (Set.mem_iInter₂.mp hx W₀ hW₀))
        have hconv : Convex ℝ (e '' (⋂ W ∈ t, W.1)) := by
          have hEq : e '' (⋂ W ∈ t, W.1) = ⋂ W ∈ t, e '' W.1 := by
            ext y; simp only [Set.mem_image, Set.mem_iInter]
            refine ⟨fun ⟨x, hx, hxy⟩ W hWt => ⟨x, hx W hWt, hxy⟩, fun hy => ?_⟩
            obtain ⟨x₀, hx₀, hy₀⟩ := hy W₀ hW₀
            refine ⟨x₀, fun W hWt => ?_, hy₀⟩
            obtain ⟨x, hxW, hyx⟩ := hy W hWt
            rwa [e.injOn (hU₀e (W₀.2.2.1 hx₀)) (hU₀e (W.2.2.1 hxW)) (hy₀.trans hyx.symm)]
          rw [hEq]; exact convex_iInter fun W => convex_iInter fun _ => W.2.2.2
        exact intDualityMap_chartConvexOpen_bijective O e _ hsub hconv m
  have hEq : (⋃ s : Finset ι, U s) = U₀ := by
    ext x; simp only [U, Set.mem_iUnion]; constructor
    · rintro ⟨_, W, _, hxW⟩; exact W.2.2.1 hxW
    · intro hx
      have heU₀ : IsOpen (e '' U₀) := by
        have h1 : e '' U₀ = e.target ∩ e.symm ⁻¹' U₀ := by
          ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨z, hz, hzy⟩ => ⟨hzy ▸ e.map_source (hU₀e hz), hzy ▸ (e.left_inv (hU₀e hz)).symm ▸ hz⟩,
            fun ⟨hyT, hyU⟩ => ⟨e.symm y, hyU, e.right_inv hyT⟩⟩
        rw [h1]; exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hU₀
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp heU₀ (e x) ⟨x, hx, rfl⟩
      have hbt : Metric.ball (e x) r ⊆ e.target := hball.trans (e.mapsTo.mono_left hU₀e).image_subset
      let B : Set M := e.symm '' Metric.ball (e x) r
      have hBsub : B ⊆ U₀ := by rintro _ ⟨y, hy, rfl⟩; rcases hball hy with ⟨z, hz, rfl⟩; rwa [e.left_inv (hU₀e hz)]
      have hBopen : IsOpen B := by
        have h1 : B = e.source ∩ e ⁻¹' Metric.ball (e x) r := by
          ext z; simp only [B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨y, hy, hyz⟩ => ⟨hyz ▸ e.map_target (hbt hy), hyz ▸ (e.right_inv (hbt hy)).symm ▸ hy⟩,
            fun ⟨hzs, hzb⟩ => ⟨e z, hzb, e.left_inv hzs⟩⟩
        rw [h1]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have heB : e '' B = Metric.ball (e x) r := by
        ext y; simp only [B, Set.mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => hy ▸ (e.right_inv (hbt hz)).symm ▸ hz,
          fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hbt hy)⟩⟩
      exact ⟨{⟨B, hBopen, hBsub, heB.symm ▸ convex_ball (e x) r⟩}, ⟨B, hBopen, hBsub, heB.symm ▸ convex_ball (e x) r⟩,
        Finset.mem_singleton_self _, ⟨e x, Metric.mem_ball_self hr, e.left_inv (hU₀e hx)⟩⟩
  exact intDualityMap_bijective_of_eq O (isOpen_iUnion hUo) hU₀ hEq k
    (intDualityMap_directedUnion_bijective O hUo (fun s₁ s₂ => ⟨s₁ ∪ s₂, fun _ hx => by
      simp only [U, Set.mem_iUnion] at hx ⊢; rcases hx with ⟨W, hW, hxW⟩; exact ⟨W, Finset.mem_union_left s₂ hW, hxW⟩,
      fun _ hx => by simp only [U, Set.mem_iUnion] at hx ⊢; rcases hx with ⟨W, hW, hxW⟩; exact ⟨W, Finset.mem_union_right s₁ hW, hxW⟩⟩) hBi k)

/-- **Unconditional Open-Manifold Integral Poincaré Duality:** on every open subset `U ⊆ M` of a
Hausdorff `d`-manifold equipped with `O : IntOrientationSystem M d`, `intDualityMap O U hU k` is bijective. -/
theorem intManifold_dualityMap_bijective {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntOrientationSystem M d)
    (U : Set M) (hU : IsOpen U) (k : ℕ) :
    Function.Bijective (intDualityMap O U hU k) := by
  have : LocallyCompactSpace M := intManifoldLocallyCompactSpace (d := d) M
  let ι := { W : Set M // IsOpen W ∧ W ⊆ U ∧ ∃ x : M, W ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source }
  let F : Finset ι → Set M := fun s => ⋃ W ∈ s, W.1
  have hFo : ∀ s : Finset ι, IsOpen (F s) := fun s => isOpen_biUnion fun W _ => W.2.1
  have hBi : ∀ (s : Finset ι) m, Function.Bijective (intDualityMap O (F s) (hFo s) m) := fun s =>
    intDualityMap_biUnion_bijective O (fun A B hA hB => intMVDualityDataOfLocallyCompact O A B hA hB) s (fun W => W.1) (fun W _ => W.2.1)
      fun t ht _ m => by
        obtain ⟨W₀, hW₀⟩ := ht; obtain ⟨x₀, hx₀⟩ := W₀.2.2.2
        exact intDualityMap_chartOpen_bijective O (chartAt (EuclideanSpace ℝ (Fin d)) x₀) _
          (fun z hz => hx₀ (Set.mem_iInter₂.mp hz W₀ hW₀)) m
  have hEq : (⋃ s : Finset ι, F s) = U := by
    ext x; simp only [F, Set.mem_iUnion]; constructor
    · rintro ⟨_, W, _, hxW⟩; exact W.2.2.1 hxW
    · intro hx
      let Wx : ι := ⟨U ∩ (chartAt (EuclideanSpace ℝ (Fin d)) x).source, hU.inter (chartAt _ x).open_source,
        Set.inter_subset_left, ⟨x, Set.inter_subset_right⟩⟩
      exact ⟨{Wx}, Wx, Finset.mem_singleton_self _, ⟨hx, mem_chart_source _ x⟩⟩
  exact intDualityMap_bijective_of_eq O (isOpen_iUnion hFo) hU hEq k
    (intDualityMap_directedUnion_bijective O hFo (fun s₁ s₂ => ⟨s₁ ∪ s₂, fun _ hx => by
      simp only [F, Set.mem_iUnion] at hx ⊢; rcases hx with ⟨W, hW, hxW⟩; exact ⟨W, Finset.mem_union_left s₂ hW, hxW⟩,
      fun _ hx => by simp only [F, Set.mem_iUnion] at hx ⊢; rcases hx with ⟨W, hW, hxW⟩; exact ⟨W, Finset.mem_union_right s₁ hW, hxW⟩⟩) hBi k)

/-! ### 3. Closed-Manifold Integral Poincaré Duality and Unimodularity -/

/-- The integral Poincaré duality cap-product map `H^k(M; ℤ) →ₗ[ℤ] H_{d - k}(M; ℤ)` (`x ↦ x ⌢ [M]_ℤ`). -/
def intPoincareDualityMap (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) (k : ℕ) (hk : k ≤ d) :
    IntTopCohomology M k →ₗ[ℤ] IntTopHomology M (d - k) :=
  intCap (topSSet M) (intHomologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (intManifoldFundamentalClass d M O))

/-- **Unconditional Integral Poincaré Duality:** for every oriented compact Hausdorff `d`-manifold
`(M, O)`, `intPoincareDualityMap d M O k hk` (`x ↦ x ⌢ [M]_ℤ`) is bijective for `k ≤ d`, and
`H^k(M; ℤ) = 0` for `k > d`. -/
theorem orientedManifold_integral_poincare_duality
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) :
    (∀ (k : ℕ) (hk : k ≤ d), Function.Bijective (intPoincareDualityMap d M O k hk)) ∧
    (∀ k : ℕ, d < k → Subsingleton (IntTopCohomology M k)) := by
  let Os := intManifoldOrientationSystem O
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hbij := intManifold_dualityMap_bijective Os Set.univ isOpen_univ k
    have hfun : (intPoincareDualityMap d M O k hk : _ → _) =
        (intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) (d - k)) ∘
        (intZHomologySubEquiv ↥(Set.univ : Set M) hk) ∘ (intDualityMap Os Set.univ isOpen_univ k) ∘
        (intCompactCohomologyUnivEquiv M k).symm := funext fun x => by
      have h := intDualityMap_univ_eq_cap Os hk ((intCompactCohomologyUnivEquiv M k).symm x)
      rw [LinearEquiv.apply_symm_apply, intGlobalFundClass_manifoldOrientationSystem O] at h; exact h.symm
    rw [hfun]; exact (intTopHomologyEquivOfHomeomorph _ _).bijective.comp
      ((intZHomologySubEquiv _ hk).bijective.comp (hbij.comp (intCompactCohomologyUnivEquiv M k).symm.bijective))
  · have := intZHomology_subsingleton_of_neg ↥(Set.univ : Set M) (m := (d : ℤ) - k) (by omega)
    exact ((intCompactCohomologyUnivEquiv M k).symm.trans (LinearEquiv.ofBijective _ (intManifold_dualityMap_bijective Os Set.univ isOpen_univ k))).toEquiv.subsingleton_congr.mpr inferInstance

/-- Integral Poincaré duality linear equivalence `H^k(M; ℤ) ≃ₗ[ℤ] H_{d - k}(M; ℤ)` for `k ≤ d`. -/
def intPoincareDualityEquiv (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) (k : ℕ) (hk : k ≤ d) :
    IntTopCohomology M k ≃ₗ[ℤ] IntTopHomology M (d - k) :=
  LinearEquiv.ofBijective (intPoincareDualityMap d M O k hk) ((orientedManifold_integral_poincare_duality d M O).1 k hk)

/-- Every integral cohomology group `H^k(M; ℤ)` of a compact oriented `d`-manifold is finitely generated. -/
theorem intManifold_cohomology_finite (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) (k : ℕ) :
    Module.Finite ℤ (IntTopCohomology M k) := by
  by_cases hk : k ≤ d
  · have := intManifold_homology_finite d M (d - k)
    exact Module.Finite.of_surjective (intPoincareDualityEquiv d M O k hk).symm.toLinearMap (intPoincareDualityEquiv d M O k hk).symm.surjective
  · have := (orientedManifold_integral_poincare_duality d M O).2 k (Nat.lt_of_not_ge hk)
    exact Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩

/-- Torsion-free quotient `H^k(M; ℤ) / tors`. -/
abbrev IntCohomologyFree (M : Type) [TopologicalSpace M] (k : ℕ) : Type :=
  IntTopCohomology M k ⧸ Submodule.torsion ℤ (IntTopCohomology M k)

/-- **Unimodularity of the Cup-Product Pairing:** on an oriented compact `d`-manifold `(M, O)`,
the cup product `(y, x) ↦ ⟨y ⌣ x, [M]_ℤ⟩` induces a `ℤ`-linear isomorphism
`H^{d - k}(M; ℤ) / tors ≃ₗ[ℤ] Hom_ℤ(H^k(M; ℤ) / tors, ℤ)`. -/
def intPoincareDuality_cup_unimodular (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) (k : ℕ) (hk : k ≤ d) :
    IntCohomologyFree M (d - k) ≃ₗ[ℤ] (IntCohomologyFree M k →ₗ[ℤ] ℤ) := by
  let pd := intPoincareDualityEquiv d M O k hk
  let T := Submodule.torsion ℤ (IntTopCohomology M k)
  let Φ : IntTopCohomology M (d - k) →ₗ[ℤ] IntCohomologyFree M k →ₗ[ℤ] ℤ :=
    { toFun := fun y => Submodule.liftQ T ((intHomologyKronecker (topSSet M) (d - k) y).comp pd.toLinearMap) (fun x hx => by
        rcases hx with ⟨⟨m, hm⟩, hmx⟩; change m • x = 0 at hmx
        have h0 : m * intHomologyKronecker (topSSet M) (d - k) y (pd x) = 0 := by
          have := congrArg (fun u => intHomologyKronecker (topSSet M) (d - k) y (pd u)) hmx
          simpa only [map_zsmul, smul_eq_mul, map_zero] using this
        exact (mul_eq_zero.mp h0).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hm))
      map_add' := fun y₁ y₂ => LinearMap.ext fun q => Quotient.inductionOn' q fun x => by
        change intHomologyKronecker (topSSet M) (d - k) (y₁ + y₂) (pd x) =
          intHomologyKronecker (topSSet M) (d - k) y₁ (pd x) + intHomologyKronecker (topSSet M) (d - k) y₂ (pd x)
        simp
      map_smul' := fun c y => LinearMap.ext fun q => Quotient.inductionOn' q fun x => by
        change intHomologyKronecker (topSSet M) (d - k) (c • y) (pd x) = c * intHomologyKronecker (topSSet M) (d - k) y (pd x)
        simp }
  have hker : LinearMap.ker Φ = Submodule.torsion ℤ (IntTopCohomology M (d - k)) := by
    rw [← intHomologyKronecker_ker_eq_torsion (topSSet M) (d - k) (Or.inr (intManifold_homology_finite d M (d - k - 1)))]
    ext y; simp only [LinearMap.mem_ker]; constructor
    · intro hy; ext z; obtain ⟨x, rfl⟩ := pd.surjective z; exact LinearMap.congr_fun hy (T.mkQ x)
    · intro hy; refine LinearMap.ext fun q => ?_; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T q; exact LinearMap.congr_fun hy (pd x)
  have hsurj : Function.Surjective Φ := fun ψ => by
    obtain ⟨y, hy⟩ := intHomologyKronecker_surjective (topSSet M) (d - k) ((ψ.comp T.mkQ).comp pd.symm.toLinearMap)
    refine ⟨y, LinearMap.ext fun q => Quotient.inductionOn' q fun x => ?_⟩
    change intHomologyKronecker (topSSet M) (d - k) y (pd x) = ψ (T.mkQ x)
    rw [LinearMap.congr_fun hy (pd x)]; simp
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearEquiv.ofBijective (Submodule.liftQ _ Φ le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), fun ψ => let ⟨y, hy⟩ := hsurj ψ; ⟨Submodule.Quotient.mk y, hy⟩⟩)

/-- Evaluation formula for `intPoincareDuality_cup_unimodular`: `Φ([y])([x]) = ⟨y ⌣ x, [M]_ℤ⟩`. -/
lemma intPoincareDuality_cup_unimodular_apply {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) {k : ℕ} (hk : k ≤ d)
    (y : IntTopCohomology M (d - k)) (x : IntTopCohomology M k) :
    intPoincareDuality_cup_unimodular d M O k hk (Submodule.Quotient.mk y) (Submodule.Quotient.mk x) =
      intHomologyKronecker (topSSet M) (d - k + k) (intCup (topSSet M) y x)
        (intHomologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (intManifoldFundamentalClass d M O)) :=
  intKronecker_intCap (topSSet M) y (intHomologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (intManifoldFundamentalClass d M O)) x

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
