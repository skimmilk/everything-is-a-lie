/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CollaredFundamentalClass
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothCollarTheorem
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PontryaginBordismCore
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SWModelBridge

/-!
# Unconditional Mod-2 Lefschetz Duality for Collared Compact Smooth Manifolds with Boundary

Building unconditionally on `CollaredFundamentalClass`, `SmoothBordismCore`,
`PontryaginBordismCore`, and `SWModelBridge`, this module proves:

1. **Boundary fundamental class under `SWModelBridge.subspaceSubcomplexIso`**
   (`collaredFundRel_boundaryConnect_subspaceIso`).
2. **Unconditional mod-2 Lefschetz duality** (`collaredManifold_lefschetzDualityEquiv`,
   `collaredManifold_relCohomology_subsingleton_of_gt`, `collaredManifold_lefschetz_nondeg_left`,
   `collaredManifold_lefschetz_nondeg_right`, `collaredManifold_cohomology_finite`,
   `collaredManifold_relCohomology_finite`): linear equivalence
   `H^k(W, ∂W; 𝔽₂) ≃ₗ H_{d+1-k}(W; 𝔽₂)`, left and right cup-product nondegeneracy
   (`PontryaginBordism.LefschetzRightNondeg`), and finite-dimensionality of `H^k(W; 𝔽₂)` and
   `H^k(W, ∂W; 𝔽₂)` for every compact Hausdorff collared smooth `(d + 1)`-manifold with boundary.
3. **Specialization to `SmoothBordism`** (`topologicalBoundaryCollarOfSmoothBordism`,
   `smoothBordismFundRel`, `smoothBordism_lefschetz_duality`): every smooth bordism `B` carries
   unconditional mod-2 Lefschetz duality and `∂_* μW = [∂W]`, witnessed non-vacuously on
   `Unit × [0, 1]` (`unitIntervalBordism_lefschetz_sanity`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory Opposite
open scoped Classical
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Unconditional Mod-2 Lefschetz Duality and Finite-Dimensionality -/

section UnconditionalLefschetzDuality

variable {d : ℕ} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- Equivalent form of `collaredFundRel_boundaryConnect` using `SWModelBridge.subspaceSubcomplexIso`. -/
theorem collaredFundRel_boundaryConnect_subspaceIso
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) :
    Mod2CapProduct.homologyMap
        (SWModelBridge.subspaceSubcomplexIso W (((𝓡 d).prod (𝓡∂ 1)).boundary W)).hom d
        ((topHomologyEquivMod2 ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) d).symm
          (manifoldFundamentalClass d ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W))) =
      Mod2CapProduct.boundaryConnect (topSSet W)
        (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) d (collaredFundRel C) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  have h1 := congrArg (topHomologyEquivMod2 ↥bdy d).symm (collaredFundRel_boundaryConnect C)
  rw [LinearEquiv.symm_apply_apply] at h1
  rw [← h1]
  have heqIso : (SWModelBridge.subspaceSubcomplexIso W bdy).hom = (subspaceSSetIso W bdy).hom := by
    ext m σ; rfl
  rw [heqIso]
  refine Quotient.inductionOn'
    (Mod2CapProduct.boundaryConnect (topSSet W) (subspaceSubcomplex W bdy) d (collaredFundRel C))
    fun z ↦ ?_
  change Mod2CapProduct.homologyMk _ d _ = Mod2CapProduct.homologyMk _ d z
  congr 1; apply Subtype.ext
  change Mod2CapProduct.chainMap (subspaceSSetIso W bdy).hom d
      (Mod2CapProduct.chainMap (subspaceSSetIso W bdy).inv d z.1) = z.1
  rw [← PoincareDuality.chainMap_comp, Iso.inv_hom_id, PoincareDuality.chainMap_id]

/-- **Cap-Product Compatibility for Collared Manifolds with Boundary:**
the interior open-manifold duality map `dualityMap (interiorOrientationSystem d W)` transported
along `collarCompactCohomologyEquiv` and `collarInteriorHomologyEquiv` equals capping with
`collaredFundRel C`. -/
theorem collaredFundRel_cap_compat
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {k : ℕ} (hk : k ≤ d + 1)
    (α : topRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k) :
    collarInteriorHomologyEquiv C (d + 1 - k)
      (topHomologyEquivOfHomeomorph
        (Homeomorph.Set.univ ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) (d + 1 - k)
        (zHomologySubEquiv (Set.univ : Set ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) hk
          (dualityMap (interiorOrientationSystem d W) Set.univ isOpen_univ k
            ((collarCompactCohomologyEquiv C k).symm α)))) =
      relCapRel (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm (collaredFundRel C)) α := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let intW := ↥(bdyᶜ : Set W)
  let K₀ := collarCompact C half_pos_real
  let μ₀ := (interiorOrientationSystem d W).fundClass Set.univ isOpen_univ K₀
  let β := (collarRetractCohomologyEquiv C half_pos_real half_le_one_real k).symm α
  have hEval : zHomologySubEquiv (Set.univ : Set intW) hk
      (dualityMap (interiorOrientationSystem d W) Set.univ isOpen_univ k
        ((collarCompactCohomologyEquiv C k).symm α)) =
      relCapRel (topSSet ↥(Set.univ : Set intW))
        (subspaceSubcomplex ↥(Set.univ : Set intW) (uCompl Set.univ K₀))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm μ₀)
        (collarUnivCohomologyEquiv C half_pos_real k
          (collarExcisionCohomologyEquiv C half_pos_real k β)) := by
    rw [collarCompactCohomologyEquiv_symm_apply]
    simp only [dualityMap, hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift,
      compactCohomologyOf, Module.DirectLimit.lift_of]
    exact (zHomologySubEquiv (Set.univ : Set intW) hk).apply_symm_apply _
  rw [hEval]
  have hcastMap : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
      (f : C(X, Y)) (hAB : Set.MapsTo f A B) {m n : ℕ} (heq : m = n) (z : topRelHomology X A m),
      topRelHomologyMap f hAB n (relHomologyCast _ _ heq z) =
        relHomologyCast _ _ heq (topRelHomologyMap f hAB m z) := by
    intro X Y _ _ A B f hAB m n heq z; subst heq; rfl
  have hStep1 : topHomologyEquivOfHomeomorph (Homeomorph.Set.univ intW) (d + 1 - k)
      (relCapRel (topSSet ↥(Set.univ : Set intW))
        (subspaceSubcomplex ↥(Set.univ : Set intW) (uCompl Set.univ K₀))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm μ₀)
        (collarUnivCohomologyEquiv C half_pos_real k
          (collarExcisionCohomologyEquiv C half_pos_real k β))) =
      relCapRel (topSSet intW) (subspaceSubcomplex intW (Subtype.val ⁻¹' collarNbhd C (1 / 2)))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm
          (collarUnivHomologyEquiv C half_pos_real (d + 1) μ₀))
        (collarExcisionCohomologyEquiv C half_pos_real k β) := by
    change Mod2CapProduct.homologyMap (topSSetMap (univValC (bdy := bdy))) (d + 1 - k)
        (relCapRel _ _ (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm μ₀)
          (topRelCohomologyMap (univValC (bdy := bdy)) (univVal_mapsTo C half_pos_real) k
            (collarExcisionCohomologyEquiv C half_pos_real k β))) = _
    rw [topRelCapRel_natural, hcastMap]; rfl
  rw [hStep1]
  have hStep2 : collarInteriorHomologyEquiv C (d + 1 - k)
      (relCapRel (topSSet intW) (subspaceSubcomplex intW (Subtype.val ⁻¹' collarNbhd C (1 / 2)))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm
          (collarUnivHomologyEquiv C half_pos_real (d + 1) μ₀))
        (collarExcisionCohomologyEquiv C half_pos_real k β)) =
      relCapRel (topSSet W) (subspaceSubcomplex W (collarNbhd C (1 / 2)))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm
          (collarExcisionHomologyEquiv C half_pos_real (d + 1)
            (collarUnivHomologyEquiv C half_pos_real (d + 1) μ₀))) β := by
    rw [collarInteriorHomologyEquiv_apply]
    have hnat := topRelCapRel_natural (collarIncl bdy)
      (A := Subtype.val ⁻¹' collarNbhd C (1 / 2)) (B := collarNbhd C (1 / 2)) (fun _ h ↦ h)
      (relHomologyCast (topSSet intW)
        (subspaceSubcomplex intW (Subtype.val ⁻¹' collarNbhd C (1 / 2)))
        (Nat.sub_add_cancel hk).symm (collarUnivHomologyEquiv C half_pos_real (d + 1) μ₀)) β
    have hcm := hcastMap (collarIncl bdy)
      (A := Subtype.val ⁻¹' collarNbhd C (1 / 2)) (B := collarNbhd C (1 / 2)) (fun _ h ↦ h)
      (Nat.sub_add_cancel hk).symm (collarUnivHomologyEquiv C half_pos_real (d + 1) μ₀)
    exact hnat.trans (congrArg (fun z ↦ relCapRel (topSSet W)
      (subspaceSubcomplex W (collarNbhd C (1 / 2))) z β) hcm)
  rw [hStep2]
  have hFundPush : topRelHomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C half_pos_real)
      (d + 1) (collaredFundRel C) =
      collarExcisionHomologyEquiv C half_pos_real (d + 1)
        (collarUnivHomologyEquiv C half_pos_real (d + 1) μ₀) :=
    (collarRetractHomologyEquiv C half_pos_real half_le_one_real (d + 1)).apply_symm_apply _
  have hBetaPull : topRelCohomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C half_pos_real)
      k β = α :=
    (collarRetractCohomologyEquiv C half_pos_real half_le_one_real k).apply_symm_apply α
  have hStep3 := topRelCapRel_natural (ContinuousMap.id W) (bdy_subset_collarNbhd C half_pos_real)
    (relHomologyCast (topSSet W) (subspaceSubcomplex W bdy)
      (Nat.sub_add_cancel hk).symm (collaredFundRel C)) β
  have hid : Mod2CapProduct.homologyMap (topSSetMap (ContinuousMap.id W)) (d + 1 - k) = LinearMap.id :=
    LinearMap.ext fun z ↦ Quotient.inductionOn' z fun z ↦ by
      change Mod2CapProduct.homologyMk _ _ _ = Mod2CapProduct.homologyMk _ _ z
      congr 1; apply Subtype.ext
      have hid' : topSSetMap (ContinuousMap.id W) = 𝟙 (topSSet W) :=
        TopCat.toSSet.map_id (TopCat.of W)
      change Mod2CapProduct.chainMap (topSSetMap (ContinuousMap.id W)) (d + 1 - k) z.1 = z.1
      rw [hid', PoincareDuality.chainMap_id]
  rw [hid, LinearMap.id_apply, hBetaPull,
    hcastMap (ContinuousMap.id W) (bdy_subset_collarNbhd C half_pos_real), hFundPush] at hStep3
  exact hStep3.symm

/-- **Unconditional Mod-2 Lefschetz Duality Isomorphism (`H^k(W, ∂W; 𝔽₂) ≃ₗ H_{d+1-k}(W; 𝔽₂)`):**
cap product with `collaredFundRel C` is a linear equivalence for every `k ≤ d + 1`. -/
def collaredManifold_lefschetzDualityEquiv
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {k : ℕ} (hk : k ≤ d + 1) :
    topRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k ≃ₗ[ZMod 2]
      topHomology W (d + 1 - k) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let f : topRelCohomology W bdy k →ₗ[ZMod 2] topHomology W (d + 1 - k) :=
    relCapRel (topSSet W) (subspaceSubcomplex W bdy)
      (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm (collaredFundRel C))
  have hbij : Function.Bijective f := by
    let eH := collarInteriorHomologyEquiv C (d + 1 - k)
    let eU := topHomologyEquivOfHomeomorph (Homeomorph.Set.univ ↥(bdyᶜ : Set W)) (d + 1 - k)
    let eDeg := zHomologySubEquiv (Set.univ : Set ↥(bdyᶜ : Set W)) hk
    have hcomp : (f : topRelCohomology W bdy k → topHomology W (d + 1 - k)) =
        eH ∘ eU ∘ eDeg ∘ dualityMap (interiorOrientationSystem d W) Set.univ isOpen_univ k ∘
          (collarCompactCohomologyEquiv C k).symm :=
      funext fun α ↦ (collaredFundRel_cap_compat C hk α).symm
    rw [hcomp]
    exact eH.bijective.comp (eU.bijective.comp (eDeg.bijective.comp
      ((interior_dualityMap_bijective d W k).comp (collarCompactCohomologyEquiv C k).symm.bijective)))
  exact LinearEquiv.ofBijective f hbij

@[simp] lemma collaredManifold_lefschetzDualityEquiv_apply
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {k : ℕ} (hk : k ≤ d + 1) (α : topRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k) :
    collaredManifold_lefschetzDualityEquiv C hk α =
      relCapRel (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm (collaredFundRel C)) α := rfl

/-- Above dimension `d + 1`, `H^k(W, ∂W; 𝔽₂) = 0`. -/
theorem collaredManifold_relCohomology_subsingleton_of_gt
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {k : ℕ} (hk : d + 1 < k) :
    Subsingleton (topRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k) := by
  have hInt : (((d + 1 : ℕ) : ℤ) - k) = Int.negSucc (k - (d + 1) - 1) := by omega
  have hsub : Subsingleton (ZHomology ↥(Set.univ : Set ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
      (((d + 1 : ℕ) : ℤ) - k)) := by
    rw [hInt]; exact zHomologyNeg_subsingleton _ _
  exact ((interior_dualityMap_bijective d W k).1.comp
    (collarCompactCohomologyEquiv C k).symm.injective).subsingleton

/-- **Unconditional Mod-2 Lefschetz Duality (Left Cup-Product Nondegeneracy):**
if `⟨x ⌣ z, [W, ∂W]⟩ = 0` for all `z ∈ H^{d+1-k}(W, ∂W; 𝔽₂)`, then `x = 0` in `H^k(W; 𝔽₂)`. -/
theorem collaredManifold_lefschetz_nondeg_left
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {k : ℕ} (hk : k ≤ d + 1) (x : topCohomology W k)
    (hzero : ∀ z : topRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) (d + 1 - k),
      relKronecker (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
        (k + (d + 1 - k))
        (cupRelRight (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) x z)
        (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm (collaredFundRel C)) = 0) :
    x = 0 := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  apply kronecker_injective (topSSet W) k
  rw [map_zero]; refine LinearMap.ext fun w ↦ ?_
  have hsub : d + 1 - k ≤ d + 1 := Nat.sub_le (d + 1) k
  have hnk : d + 1 - (d + 1 - k) = k := Nat.sub_sub_self hk
  obtain ⟨z, hz⟩ := (collaredManifold_lefschetzDualityEquiv C hsub).surjective
    (homologyCast (topSSet W) hnk.symm w)
  have hw : relCapRel (topSSet W) (subspaceSubcomplex W bdy)
      (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm (collaredFundRel C)) z = w := by
    have h1 := congrArg (homologyCast (topSSet W) hnk) hz
    simp only [collaredManifold_lefschetzDualityEquiv_apply] at h1
    have hcast : ∀ (m : ℕ) (heq : m = k) (u : topRelHomology W bdy (m + (d + 1 - k))),
        homologyCast (topSSet W) heq (relCapRel (topSSet W) (subspaceSubcomplex W bdy) u z) =
        relCapRel (topSSet W) (subspaceSubcomplex W bdy)
          (relHomologyCast _ _ (congrArg (· + (d + 1 - k)) heq) u) z := by rintro _ rfl _; rfl
    have hcomp : ∀ (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) (u : topRelHomology W bdy a),
        relHomologyCast (topSSet W) (subspaceSubcomplex W bdy) h₂ (relHomologyCast _ _ h₁ u) =
        relHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (h₁.trans h₂) u := by rintro _ _ _ rfl rfl _; rfl
    have hid : ∀ (m : ℕ) (heq : m = k),
        homologyCast (topSSet W) heq (homologyCast (topSSet W) heq.symm w) = w := by rintro _ rfl; rfl
    rw [hcast _ hnk, hcomp _ _ _ _ _ _, hid _ hnk] at h1; exact h1
  rw [← hw, kronecker_relCapRel, hzero z]; rfl

private lemma relKronecker_relCohomologyCast {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ}
    (h : m = n) (α : RelCohomology S A m) (z : RelHomology S A n) :
    relKronecker S A n (SteenrodCupI.relCohomologyCast S A h α) z =
      relKronecker S A m α (relHomologyCast S A h.symm z) := by subst h; rfl

/-- **Unconditional Mod-2 Lefschetz Duality (Right Cup-Product Nondegeneracy):**
`PontryaginBordism.LefschetzRightNondeg` holds unconditionally for `(W, ∂W, collaredFundRel C)`. -/
theorem collaredManifold_lefschetz_nondeg_right
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) :
    PontryaginBordism.LefschetzRightNondeg (topSSet W)
      (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) d (collaredFundRel C) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  intro j hj z hzero
  apply (collaredManifold_lefschetzDualityEquiv C hj).injective
  rw [map_zero]
  by_contra hne
  obtain ⟨a, ha⟩ := SWModelBridge.homologyKronecker_ne_zero_of_ne_zero (topSSet W) (d + 1 - j) hne
  apply ha
  simp only [collaredManifold_lefschetzDualityEquiv_apply]
  rw [kronecker_relCapRel, ← relKronecker_relCohomologyCast (Nat.sub_add_cancel hj)]
  exact hzero a

/-- Unconditional finite-dimensionality of `topCohomology W k` and `mod2SingularCohomology k`. -/
theorem collaredManifold_cohomology_finite
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) (k : ℕ) :
    Module.Finite (ZMod 2) (topCohomology W k) ∧
      Module.Finite (ZMod 2)
        ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of W))) := by
  have hH : Module.Finite (ZMod 2) (Mod2Homology W k) := collaredManifold_homology_finite C k
  have hMod : Module.Finite (ZMod 2) (Mod2Cohomology W k) :=
    Module.Finite.equiv (universalCoeffEquiv W k).symm
  let eTop : topCohomology W k ≃ₗ[ZMod 2] Mod2Cohomology W k :=
    (topRelCohomologyEmptyEquiv W k).symm.trans <|
      (topRelCohomologyEquivMod2 W ∅ k).trans <|
        (relUniversalCoeffEquiv W ∅ k).trans <|
          ((mod2RelHomologyEmptyEquiv W k).symm.dualMap).trans (universalCoeffEquiv W k).symm
  have hTop : Module.Finite (ZMod 2) (topCohomology W k) := Module.Finite.equiv eTop.symm
  exact ⟨hTop, Module.Finite.equiv (PoincareDuality.topCohomologyEquivSingular W k)⟩

/-- Unconditional finite-dimensionality of `topRelCohomology W ∂W k`. -/
theorem collaredManifold_relCohomology_finite
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) (k : ℕ) :
    Module.Finite (ZMod 2) (topRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k) := by
  by_cases hk : k ≤ d + 1
  · have hH : Module.Finite (ZMod 2) (Mod2Homology W (d + 1 - k)) :=
      collaredManifold_homology_finite C (d + 1 - k)
    have hTopH : Module.Finite (ZMod 2) (topHomology W (d + 1 - k)) :=
      Module.Finite.equiv (topHomologyEquivMod2 W (d + 1 - k)).symm
    exact Module.Finite.equiv (collaredManifold_lefschetzDualityEquiv C hk).symm
  · have hsub := collaredManifold_relCohomology_subsingleton_of_gt C (Nat.lt_of_not_ge hk)
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ by rw [hsub.elim x 0]; exact Submodule.zero_mem _⟩⟩

end UnconditionalLefschetzDuality

/-! ### 2. Uncollared Mod-2 Lefschetz Duality via `SmoothCollarTheorem` -/

section UncollaredLefschetzDuality

/-- The boundary set `((𝓡 d).prod (𝓡∂ 1)).boundary W` of a smooth `(d + 1)`-manifold with boundary. -/
abbrev boundarySet (d : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W] : Set W :=
  ((𝓡 d).prod (𝓡∂ 1)).boundary W

/-- The canonical mod-2 fundamental class `[∂W]` viewed inside `Homology (subspaceSubcomplex W ∂W) d`. -/
def boundaryFundamentalClass (d : ℕ) (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] :
    Mod2CapProduct.Homology
      ((subspaceSubcomplex W (boundarySet d W) : (topSSet W).Subcomplex) : SSet.{0}) d :=
  Mod2CapProduct.homologyMap (SWModelBridge.subspaceSubcomplexIso W (boundarySet d W)).hom d
    ((topHomologyEquivMod2 ↥(boundarySet d W) d).symm (manifoldFundamentalClass d ↥(boundarySet d W)))

/-- Canonical `TopologicalBoundaryCollar` on any compact Hausdorff smooth manifold with boundary,
obtained from `exists_boundaryCollar_of_compact`. -/
def topologicalBoundaryCollarOfCompact (d : ℕ) (W : Type) [TopologicalSpace W] [T2Space W]
    [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] :
    TopologicalBoundaryCollar W (boundarySet d W) :=
  let h := exists_boundaryCollar_of_compact (d := d) (W := W)
  topologicalBoundaryCollarOfCollar h.choose (by
    ext w; constructor
    · rintro ⟨q, rfl⟩; rw [h.choose_spec q]; exact q.2
    · intro hw; exact ⟨⟨w, hw⟩, h.choose_spec ⟨w, hw⟩⟩)

/-- **Unconditional Mod-2 Lefschetz Duality for Compact Smooth Manifolds with Boundary:**
for every compact Hausdorff `C^∞` `(d + 1)`-manifold with boundary `W` modelled on
`(𝓡 d).prod (𝓡∂ 1)`, there exists `μW ∈ H_{d+1}(W, ∂W; 𝔽₂)` satisfying:
1. `∂_* μW = boundaryFundamentalClass d W`;
2. `H^k(W; 𝔽₂)` and `H^k(W, ∂W; 𝔽₂)` are finite-dimensional in every degree `k`;
3. Left cup-product nondegeneracy;
4. Right cup-product nondegeneracy (`PontryaginBordism.LefschetzRightNondeg`). -/
theorem manifoldWithBoundary_lefschetz_duality_mod2
    (d : ℕ) (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) (∞ : WithTop ℕ∞) W] :
    ∃ μW : topRelHomology W (boundarySet d W) (d + 1),
      Mod2CapProduct.boundaryConnect (topSSet W) (subspaceSubcomplex W (boundarySet d W)) d μW =
        boundaryFundamentalClass d W ∧
      (∀ k, Module.Finite (ZMod 2)
        ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of W)))) ∧
      (∀ k, Module.Finite (ZMod 2) (topRelCohomology W (boundarySet d W) k)) ∧
      (∀ (k : ℕ) (hk : k ≤ d + 1) (x : topCohomology W k),
        (∀ z : topRelCohomology W (boundarySet d W) (d + 1 - k),
          relKronecker (topSSet W) (subspaceSubcomplex W (boundarySet d W)) (d + 1)
            (SteenrodCupI.relCohomologyCast (topSSet W) (subspaceSubcomplex W (boundarySet d W))
              (Nat.add_sub_of_le hk)
              (cupRelRight (topSSet W) (subspaceSubcomplex W (boundarySet d W)) x z)) μW = 0) →
          x = 0) ∧
      PontryaginBordism.LefschetzRightNondeg (topSSet W)
        (subspaceSubcomplex W (boundarySet d W)) d μW := by
  let C := topologicalBoundaryCollarOfCompact d W
  refine ⟨collaredFundRel C, (collaredFundRel_boundaryConnect_subspaceIso C).symm,
    fun k ↦ (collaredManifold_cohomology_finite C k).2,
    fun k ↦ collaredManifold_relCohomology_finite C k,
    fun k hk x hzero ↦ collaredManifold_lefschetz_nondeg_left C hk x fun z ↦ ?_,
    collaredManifold_lefschetz_nondeg_right C⟩
  rw [← relKronecker_relCohomologyCast (Nat.add_sub_of_le hk)]
  exact hzero z

end UncollaredLefschetzDuality

/-! ### 3. Specialization to `SmoothBordism` and Non-Vacuous Sanity Check -/

section SmoothBordismLefschetz

/-- Canonical `TopologicalBoundaryCollar` on any `SmoothBordism s t` obtained by combining its
disjoint `leftCollar` and `rightCollar`. -/
def topologicalBoundaryCollarOfSmoothBordism {d : ℕ} {X : Type*} [TopologicalSpace X]
    {s t : HausdorffSingularManifold.{0} X ∞ (𝓡 d)} (B : SmoothBordism s t) :
    TopologicalBoundaryCollar B.W (((𝓡 d).prod (𝓡∂ 1)).boundary B.W) :=
  topologicalBoundaryCollarOfCollar (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars)
    (by
      rw [B.boundary_eq]; ext w; constructor
      · rintro ⟨x | y, rfl⟩
        exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
      · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
        exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩])

/-- Canonical relative mod-2 fundamental class `[B.W, ∂B.W] ∈ H_{d+1}(B.W, ∂B.W; 𝔽₂)` of any
`SmoothBordism s t`. -/
def smoothBordismFundRel {d : ℕ} {X : Type*} [TopologicalSpace X]
    {s t : HausdorffSingularManifold.{0} X ∞ (𝓡 d)} (B : SmoothBordism s t) :
    topRelHomology B.W (((𝓡 d).prod (𝓡∂ 1)).boundary B.W) (d + 1) :=
  collaredFundRel (topologicalBoundaryCollarOfSmoothBordism B)

/-- **Unconditional Mod-2 Lefschetz Duality for Every `SmoothBordism`:**
for any smooth bordism `B : SmoothBordism s t` between closed `d`-manifolds,
`μW := smoothBordismFundRel B` satisfies:
1. `∂_* μW = [∂B.W]` (under `SWModelBridge.subspaceSubcomplexIso`);
2. `PontryaginBordism.LefschetzRightNondeg` on `(topSSet B.W, subspaceSubcomplex B.W ∂B.W, μW)`;
3. Left cup-product nondegeneracy;
4. Finite-dimensionality of `H^k(B.W; 𝔽₂)` and `H^k(B.W, ∂B.W; 𝔽₂)` in every degree `k`. -/
theorem smoothBordism_lefschetz_duality {d : ℕ} {X : Type*} [TopologicalSpace X]
    {s t : HausdorffSingularManifold.{0} X ∞ (𝓡 d)} (B : SmoothBordism s t) :
    let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary B.W
    let μW := smoothBordismFundRel B
    Mod2CapProduct.homologyMap (SWModelBridge.subspaceSubcomplexIso B.W bdy).hom d
        ((topHomologyEquivMod2 ↥bdy d).symm (manifoldFundamentalClass d ↥bdy)) =
      Mod2CapProduct.boundaryConnect (topSSet B.W) (subspaceSubcomplex B.W bdy) d μW ∧
    PontryaginBordism.LefschetzRightNondeg (topSSet B.W) (subspaceSubcomplex B.W bdy) d μW ∧
    (∀ (k : ℕ) (hk : k ≤ d + 1) (x : topCohomology B.W k),
      (∀ z : topRelCohomology B.W bdy (d + 1 - k),
        relKronecker (topSSet B.W) (subspaceSubcomplex B.W bdy) (k + (d + 1 - k))
          (cupRelRight (topSSet B.W) (subspaceSubcomplex B.W bdy) x z)
          (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm μW) = 0) → x = 0) ∧
    (∀ k : ℕ, Module.Finite (ZMod 2) (topCohomology B.W k) ∧
      Module.Finite (ZMod 2) (topRelCohomology B.W bdy k)) := by
  let C := topologicalBoundaryCollarOfSmoothBordism B
  exact ⟨collaredFundRel_boundaryConnect_subspaceIso C,
    collaredManifold_lefschetz_nondeg_right C,
    fun _ hk x hzero ↦ collaredManifold_lefschetz_nondeg_left C hk x hzero,
    fun k ↦ ⟨(collaredManifold_cohomology_finite C k).1,
      collaredManifold_relCohomology_finite C k⟩⟩

/-- Concrete non-vacuous sanity check on the cylinder bordism `Unit × [0, 1]` (`d = 0`,
`∂W = Unit × {0, 1}`): `smoothBordismFundRel ≠ 0`, `∂_* (smoothBordismFundRel) ≠ 0`, and
`PontryaginBordism.LefschetzRightNondeg` holds unconditionally. -/
theorem unitIntervalBordism_lefschetz_sanity :
    let B := SmoothBordism.refl pointSingularManifold
    let bdy := ((𝓡 0).prod (𝓡∂ 1)).boundary B.W
    let μW := smoothBordismFundRel B
    μW ≠ 0 ∧
      Mod2CapProduct.boundaryConnect (topSSet B.W) (subspaceSubcomplex B.W bdy) 0 μW ≠ 0 ∧
      PontryaginBordism.LefschetzRightNondeg (topSSet B.W) (subspaceSubcomplex B.W bdy) 0 μW := by
  intro B bdy μW
  have hLD := smoothBordism_lefschetz_duality B
  have hneBdy : Nonempty ↥bdy :=
    ⟨⟨B.leftCollar.bdy (), B.leftCollar.bdy_mem_boundary enatTop_ne_zero ()⟩⟩
  have hfund_ne : manifoldFundamentalClass 0 ↥bdy ≠ 0 := manifoldFundamentalClass_ne_zero
  have hbd_ne : Mod2CapProduct.boundaryConnect (topSSet B.W) (subspaceSubcomplex B.W bdy) 0 μW ≠ 0 := by
    intro h0
    have h1 := hLD.1
    rw [h0] at h1
    have h2 : (topHomologyEquivMod2 ↥bdy 0).symm (manifoldFundamentalClass 0 ↥bdy) = 0 := by
      let eIso := SWModelBridge.subspaceSubcomplexIso B.W bdy
      have hinv := congrArg (Mod2CapProduct.homologyMap eIso.inv 0) h1
      rw [map_zero] at hinv
      have hcomp : Mod2CapProduct.homologyMap eIso.inv 0
          (Mod2CapProduct.homologyMap eIso.hom 0
            ((topHomologyEquivMod2 ↥bdy 0).symm (manifoldFundamentalClass 0 ↥bdy))) =
          (topHomologyEquivMod2 ↥bdy 0).symm (manifoldFundamentalClass 0 ↥bdy) := by
        refine Quotient.inductionOn'
          ((topHomologyEquivMod2 ↥bdy 0).symm (manifoldFundamentalClass 0 ↥bdy)) fun z ↦ ?_
        change Mod2CapProduct.homologyMk _ 0 _ = Mod2CapProduct.homologyMk _ 0 z
        congr 1; apply Subtype.ext
        change Mod2CapProduct.chainMap eIso.inv 0 (Mod2CapProduct.chainMap eIso.hom 0 z.1) = z.1
        rw [← PoincareDuality.chainMap_comp, Iso.hom_inv_id, PoincareDuality.chainMap_id]
      exact hcomp.symm.trans hinv
    exact hfund_ne ((topHomologyEquivMod2 ↥bdy 0).symm.injective
      (h2.trans (map_zero (topHomologyEquivMod2 ↥bdy 0).symm).symm))
  exact ⟨fun h0 ↦ hbd_ne (by rw [h0, map_zero]), hbd_ne, hLD.2.1⟩

end SmoothBordismLefschetz

end SymmetryPhysics.Topology.GeometricBordism
