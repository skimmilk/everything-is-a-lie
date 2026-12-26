/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.HasGroupoid
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralLocalHomology
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCompactCohomology

/-!
# Local Manifold Homology and Integral Manifold Orientations

1. **Local homology on topological manifolds:** `intLocalRestrictMap`, `intLocalHomologyMap`,
   `intManifoldLocallyCompactSpace`, `intOpenIncl_localHomology_bijective`,
   `intChartLocalHomologyEquiv`, `intLocalHomology_subsingleton_of_ne`, and
   `intRelHomology_chart_convex_iso_point`.
2. **Integral manifold orientations (`IntManifoldOrientation d M`):** compatible family of local
   generators `localGen x ∈ H_d(M, M \ {x}; ℤ)`, equipped with orientation reversal `O.reverse`,
   open restriction `O.restrictOpen`, and disjoint-sum orientation `O₁.sum O₂`.
-/

noncomputable section

open Topology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

/-! ### 1. Local Homology on Charted Spaces -/

/-- Local restriction `H_k(M, M \ K; ℤ) →ₗ[ℤ] H_k(M, M \ {x}; ℤ)` for `x ∈ K`. -/
def intLocalRestrictMap {M : Type} [TopologicalSpace M] {K : Set M} (x : M) (hx : x ∈ K) (k : ℕ) :
    IntTopRelHomology M Kᶜ k →ₗ[ℤ] IntTopRelHomology M ({x}ᶜ : Set M) k :=
  intTopRelHomologyMap (ContinuousMap.id M)
    (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) k

/-- Local homology map `H_k(M; ℤ) →ₗ[ℤ] H_k(M, M \ {x}; ℤ)`. -/
def intLocalHomologyMap (M : Type) [TopologicalSpace M] (x : M) (k : ℕ) :
    IntTopHomology M k →ₗ[ℤ] IntTopRelHomology M ({x}ᶜ : Set M) k :=
  intHomQuot (topSSet M) (subspaceSubcomplex M ({x}ᶜ : Set M)) k

/-- Induced `ChartedSpace` on an open subset `U` of a charted space. -/
@[instance_reducible]
def intOpenChartedSpace {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {U : Set M} (hU : IsOpen U) : ChartedSpace H ↥U :=
  show ChartedSpace H (⟨U, hU⟩ : TopologicalSpace.Opens M) from inferInstance

/-- Any topological `d`-manifold is locally compact. -/
theorem intManifoldLocallyCompactSpace {d : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : LocallyCompactSpace M := by
  refine ⟨fun x N hN => ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x; have hxS : x ∈ e.source := mem_chart_source _ x
  have hN' : e.symm ⁻¹' (N ∩ e.source) ∈ nhds (e x) :=
    (e.continuousAt_symm (e.map_source hxS)).preimage_mem_nhds
      (by rw [e.left_inv hxS]; exact Filter.inter_mem hN (e.open_source.mem_nhds hxS))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds (e.map_source hxS)) hN')
  have hcb : Metric.closedBall (e x) (ε / 2) ⊆ e.target ∩ e.symm ⁻¹' (N ∩ e.source) :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨e.symm '' Metric.closedBall (e x) (ε / 2), ?_, fun _ ⟨z, hz, hzEq⟩ => hzEq ▸ (hcb hz).2.1,
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb.trans Set.inter_subset_left))⟩
  have hopen := e.continuousOn.isOpen_inter_preimage e.open_source (Metric.isOpen_ball (x := e x) (ε := ε / 2))
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hxS, Metric.mem_ball_self (half_pos hε)⟩)
    fun y ⟨hyS, hyB⟩ => ⟨e y, Metric.ball_subset_closedBall hyB, e.left_inv hyS⟩

lemma intCompactIn_preimage_isCompact {M : Type} [TopologicalSpace M] {U : Set M} (K : CompactIn U) :
    IsCompact (Subtype.val ⁻¹' K.1 : Set ↥U) := by
  refine _root_.Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
  have hsub : K.1 ⊆ Set.range (Subtype.val : ↥U → M) := by rw [Subtype.range_coe_subtype]; exact K.2.2
  rw [Set.image_preimage_eq_iff.mpr hsub]; exact K.2.1

/-- Linear equivalence on `IntTopRelHomology` induced by an equality of subspaces `A = B`. -/
def intTopRelHomologyEquivOfEq {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A = B) (k : ℕ) :
    IntTopRelHomology X A k ≃ₗ[ℤ] IntTopRelHomology X B k :=
  hAB ▸ LinearEquiv.refl ℤ _

lemma intTopRelHomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (z : IntTopRelHomology X A k) :
    intTopRelHomologyMap g hg k (intTopRelHomologyMap f hf k z) = intTopRelHomologyMap h hh k z :=
  Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ k) (Subtype.ext (by
    change intChainMap (topSSetMap g) k (intChainMap (topSSetMap f) k c.1) = intChainMap (topSSetMap h) k c.1
    rw [← intChainMap_comp]
    have hss : topSSetMap f ≫ topSSetMap g = topSSetMap h := by
      ext m σ; apply ((TopCat.of Z).toSSetObjEquiv m).injective; ext t; exact hfg _
    rw [hss]))

lemma intTopRelHomologyMap_id_apply {X : Type} [TopologicalSpace X] {A : Set X}
    (k : ℕ) (z : IntTopRelHomology X A k) :
    intTopRelHomologyMap (ContinuousMap.id X) (fun _ h => h) k z = z :=
  Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ k) (Subtype.ext (by
    change intChainMap (topSSetMap (ContinuousMap.id X)) k c.1 = c.1
    rw [show topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) from TopCat.toSSet.map_id _, intChainMap_id]))

private lemma intTopRelHomology_excision_open_apply {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : IsOpen U) (hExc : Uᶜ ⊆ interior A) (k : ℕ) (w : IntTopRelHomology ↥U (Subtype.val ⁻¹' A) k) :
    intTopRelHomology_excision_open hU hExc k w =
      intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k w := rfl

private lemma intTopRelHomologyEquivOfPairHomeomorph_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (φ : X ≃ₜ Y) (hφ : ∀ x, x ∈ A ↔ φ x ∈ B) (k : ℕ) (w : IntTopRelHomology X A k) :
    intTopRelHomologyEquivOfPairHomeomorph φ hφ k w =
      intTopRelHomologyMap ⟨φ, φ.continuous⟩ (fun x hx => (hφ x).mp hx) k w := rfl

/-- Open inclusion `U ⊆ V` induces an isomorphism on local homology `H_k(U, U \ {x}) ≃ H_k(V, V \ {x})`. -/
lemma intOpenIncl_localHomology_bijective {M : Type} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) {x : ↥U} (k : ℕ) :
    Function.Bijective (intTopRelHomologyMap (openIncl hUV)
      (A := ({x}ᶜ : Set ↥U)) (B := ({openIncl hUV x}ᶜ : Set ↥V))
      (fun _ hy hEq => hy (Set.mem_singleton_iff.mpr
        (Subtype.ext (congrArg (Subtype.val : ↥V → M) (Set.mem_singleton_iff.mp hEq))))) k) := by
  let S : Set ↥V := Subtype.val ⁻¹' U
  have hS : IsOpen S := hU.preimage continuous_subtype_val
  have hExc : Sᶜ ⊆ interior ({openIncl hUV x}ᶜ : Set ↥V) := by
    rw [isOpen_compl_singleton.interior_eq]
    intro _ hy hEq; exact hy (by rw [Set.mem_singleton_iff.mp hEq]; exact x.2)
  let φ : ↥U ≃ₜ ↥S :=
    { toFun := fun u => ⟨openIncl hUV u, u.2⟩, invFun := fun s => ⟨s.1.1, s.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (openIncl hUV).continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hφ : ∀ u : ↥U, u ∈ ({x}ᶜ : Set ↥U) ↔ φ u ∈ Subtype.val ⁻¹' ({openIncl hUV x}ᶜ : Set ↥V) := fun u => by
    change u ≠ x ↔ openIncl hUV u ≠ openIncl hUV x
    exact not_congr ⟨fun h => congrArg _ h, fun h => Subtype.ext (congrArg (Subtype.val : ↥V → M) h)⟩
  let e1 := intTopRelHomologyEquivOfPairHomeomorph φ hφ k
  let e2 := intTopRelHomology_excision_open hS hExc k
  have hfun : (intTopRelHomologyMap (openIncl hUV) (A := ({x}ᶜ : Set ↥U)) (B := ({openIncl hUV x}ᶜ : Set ↥V))
      (fun _ hy hEq => hy (Set.mem_singleton_iff.mpr (Subtype.ext (congrArg (Subtype.val : ↥V → M) (Set.mem_singleton_iff.mp hEq))))) k : _ → _) =
      e2 ∘ e1 := funext fun z =>
    (intTopRelHomologyMap_comp_apply (A := ({x}ᶜ : Set ↥U)) (B := Subtype.val ⁻¹' ({openIncl hUV x}ᶜ : Set ↥V))
      (C := ({openIncl hUV x}ᶜ : Set ↥V)) (f := ⟨φ, φ.continuous⟩) (g := ⟨Subtype.val, continuous_subtype_val⟩)
      (h := openIncl hUV) (hf := fun u hu => (hφ u).mp hu) (hg := fun _ h => h)
      (hh := fun _ hy hEq => hy (Set.mem_singleton_iff.mpr (Subtype.ext (congrArg (Subtype.val : ↥V → M) (Set.mem_singleton_iff.mp hEq)))))
      (fun _ => rfl) k z).symm
  rw [hfun]; exact e2.bijective.comp e1.bijective

/-- Chart-induced local homology equivalence `H_k(M, M \ {x}; ℤ) ≃ₗ[ℤ] H_k(ℝ^d, ℝ^d \ {0}; ℤ)`. -/
def intChartLocalHomologyEquiv {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source) (k : ℕ) :
    IntTopRelHomology M ({x}ᶜ : Set M) k ≃ₗ[ℤ] IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) k := by
  have hExcM : (e.source)ᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx)
  let eExcM := intTopRelHomology_excision_open e.open_source hExcM k
  let τ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.subRight (e x)
  let V : Set (EuclideanSpace ℝ (Fin d)) := τ '' e.target
  have hV : IsOpen V := τ.isOpenMap _ e.open_target
  have hExcE : Vᶜ ⊆ interior (puncturedEuclid d) := by
    change Vᶜ ⊆ interior ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    rw [isOpen_compl_singleton.interior_eq]; intro y hy h0
    have hy0 : y = 0 := Set.mem_singleton_iff.mp h0
    exact hy ⟨e x, e.map_source hx, by simp [τ, hy0]⟩
  let eExcE := intTopRelHomology_excision_open hV hExcE k
  have hV_mem : ∀ v : ↥V, τ.symm v.1 ∈ e.target := fun v => by
    rcases v.2 with ⟨w, hw, hvw⟩; rwa [← hvw, τ.symm_apply_apply]
  let φ : ↥e.source ≃ₜ ↥V :=
    { toFun := fun u => ⟨τ (e u.1), ⟨e u.1, e.map_source u.2, rfl⟩⟩
      invFun := fun v => ⟨e.symm (τ.symm v.1), e.map_target (hV_mem v)⟩
      left_inv := fun u => Subtype.ext (by simp [τ, e.left_inv u.2])
      right_inv := fun v => Subtype.ext (by
        change τ (e (e.symm (τ.symm v.1))) = v.1
        rw [e.right_inv (hV_mem v), τ.apply_symm_apply])
      continuous_toFun := (τ.continuous.comp (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2)).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous (τ.symm.continuous.comp continuous_subtype_val) hV_mem).subtype_mk _ }
  have hφ : ∀ u : ↥e.source, u ∈ Subtype.val ⁻¹' ({x}ᶜ : Set M) ↔ φ u ∈ Subtype.val ⁻¹' puncturedEuclid d := fun u => by
    change u.1 ≠ x ↔ e u.1 - e x ≠ 0
    rw [sub_ne_zero]; exact not_congr ⟨fun h => h ▸ rfl, fun h => e.injOn u.2 hx h⟩
  exact eExcM.symm.trans ((intTopRelHomologyEquivOfPairHomeomorph φ hφ k).trans eExcE)

lemma intLocalHomology_subsingleton_of_ne {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) {k : ℕ} (hk : k ≠ d) :
    Subsingleton (IntTopRelHomology M ({x}ᶜ : Set M) k) :=
  (intChartLocalHomologyEquiv (chartAt (EuclideanSpace ℝ (Fin d)) x) (mem_chart_source _ x) k).toEquiv.subsingleton_congr.mpr
    (intEuclidLocalHomology_subsingleton_of_ne d hk)

/-- For any compact `K ⊆ e.source` with `e '' K` convex and `x₀ ∈ K`, `H_k(M, M \ K; ℤ) → H_k(M, M \ {x₀}; ℤ)` is bijective. -/
theorem intRelHomology_chart_convex_iso_point {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) (hKconv : Convex ℝ (e '' K))
    {x₀ : M} (hx₀ : x₀ ∈ K) (k : ℕ) :
    Function.Bijective (intLocalRestrictMap x₀ hx₀ k) := by
  have hExcK : (e.source)ᶜ ⊆ interior (Kᶜ : Set M) := by
    rw [hKc.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr hKU
  have hExc0 : (e.source)ᶜ ⊆ interior ({x₀}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (hKU hx₀))
  let L : Set (EuclideanSpace ℝ (Fin d)) := e '' K
  have hLc : IsCompact L := hKc.image_of_continuousOn (e.continuousOn.mono hKU)
  have hLU : L ⊆ e.target := (e.mapsTo.mono_left hKU).image_subset
  have hExcEL : (e.target)ᶜ ⊆ interior (Lᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hLc.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr hLU
  have hExcE0 : (e.target)ᶜ ⊆ interior ({e x₀}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isOpen_compl_singleton.interior_eq]; exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (e.map_source (hKU hx₀)))
  let φ : ↥e.source ≃ₜ ↥e.target := e.toHomeomorphSourceTarget
  have hφK : ∀ u : ↥e.source, u ∈ Subtype.val ⁻¹' Kᶜ ↔ φ u ∈ Subtype.val ⁻¹' Lᶜ := fun u =>
    not_congr ⟨fun hu => ⟨u.1, hu, rfl⟩, fun ⟨z, hzK, hzEq⟩ => (e.injOn (hKU hzK) u.2 hzEq) ▸ hzK⟩
  have hφ0 : ∀ u : ↥e.source, u ∈ Subtype.val ⁻¹' ({x₀}ᶜ : Set M) ↔ φ u ∈ Subtype.val ⁻¹' ({e x₀}ᶜ : Set _) := fun u =>
    not_congr ⟨fun hu => congrArg e hu, fun hu => e.injOn u.2 (hKU hx₀) hu⟩
  let isoK := (intTopRelHomology_excision_open e.open_source hExcK k).symm.trans
    ((intTopRelHomologyEquivOfPairHomeomorph φ hφK k).trans (intTopRelHomology_excision_open e.open_target hExcEL k))
  let iso0 := (intTopRelHomology_excision_open e.open_source hExc0 k).symm.trans
    ((intTopRelHomologyEquivOfPairHomeomorph φ hφ0 k).trans (intTopRelHomology_excision_open e.open_target hExcE0 k))
  have hsq : ∀ z, iso0 (intLocalRestrictMap x₀ hx₀ k z) =
      intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (show e x₀ ∈ L from ⟨x₀, hx₀, rfl⟩))) k (isoK z) := fun z => by
    obtain ⟨w, rfl⟩ := (intTopRelHomology_excision_open e.open_source hExcK k).surjective z
    have hSub : Set.MapsTo (ContinuousMap.id ↥e.source) (Subtype.val ⁻¹' (Kᶜ : Set M)) (Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) :=
      fun _ h hEq => h (Set.mem_singleton_iff.mp hEq ▸ hx₀)
    have hVal : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.source, M)) (Subtype.val ⁻¹' (Kᶜ : Set M)) ({x₀}ᶜ : Set M) :=
      fun u hu => hSub hu
    have hcomm1 : intLocalRestrictMap x₀ hx₀ k (intTopRelHomology_excision_open e.open_source hExcK k w) =
        intTopRelHomology_excision_open e.open_source hExc0 k (intTopRelHomologyMap (ContinuousMap.id ↥e.source) hSub k w) := by
      rw [intTopRelHomology_excision_open_apply, intTopRelHomology_excision_open_apply]
      dsimp only [intLocalRestrictMap]
      have h1 : intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx₀)) k
          (intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.source, M)) (A := Subtype.val ⁻¹' Kᶜ) (B := Kᶜ) (fun _ h => h) k w) =
          intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.source, M)) hVal k w :=
        intTopRelHomologyMap_comp_apply (fun _ => rfl) k w
      have h2 : intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.source, M)) (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := ({x₀}ᶜ : Set M)) (fun _ h => h) k
          (intTopRelHomologyMap (ContinuousMap.id ↥e.source) hSub k w) =
          intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.source, M)) hVal k w :=
        intTopRelHomologyMap_comp_apply (fun _ => rfl) k w
      rw [h1, h2]
    rw [hcomm1]
    simp only [isoK, iso0, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    simp only [intTopRelHomology_excision_open_apply, intTopRelHomologyEquivOfPairHomeomorph_apply]
    let eC : C(↥e.source, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun u => e u.1, e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2⟩
    have hφ0Sub : Set.MapsTo (⟨φ, φ.continuous⟩ : C(↥e.source, ↥e.target)) (Subtype.val ⁻¹' (Kᶜ : Set M)) (Subtype.val ⁻¹' ({e x₀}ᶜ : Set _)) :=
      fun u hu => (hφ0 u).mp (hSub hu)
    have heC0 : Set.MapsTo eC (Subtype.val ⁻¹' (Kᶜ : Set M)) ({e x₀}ᶜ : Set _) := fun u hu => (hφ0 u).mp (hSub hu)
    have heCK : Set.MapsTo eC (Subtype.val ⁻¹' (Kᶜ : Set M)) Lᶜ := fun u hu => (hφK u).mp hu
    have hL1 : intTopRelHomologyMap (⟨φ, φ.continuous⟩ : C(↥e.source, ↥e.target)) (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := Subtype.val ⁻¹' ({e x₀}ᶜ : Set _)) (fun u hu => (hφ0 u).mp hu) k
        (intTopRelHomologyMap (ContinuousMap.id ↥e.source) hSub k w) =
        intTopRelHomologyMap (⟨φ, φ.continuous⟩ : C(↥e.source, ↥e.target)) hφ0Sub k w :=
      intTopRelHomologyMap_comp_apply (fun _ => rfl) k w
    have hL2 : intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.target, _)) (A := Subtype.val ⁻¹' ({e x₀}ᶜ : Set _)) (B := ({e x₀}ᶜ : Set _)) (fun _ h => h) k
        (intTopRelHomologyMap (⟨φ, φ.continuous⟩ : C(↥e.source, ↥e.target)) hφ0Sub k w) =
        intTopRelHomologyMap eC heC0 k w :=
      intTopRelHomologyMap_comp_apply (fun _ => rfl) k w
    have hR1 : intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.target, _)) (A := Subtype.val ⁻¹' Lᶜ) (B := Lᶜ) (fun _ h => h) k
        (intTopRelHomologyMap (⟨φ, φ.continuous⟩ : C(↥e.source, ↥e.target)) (A := Subtype.val ⁻¹' Kᶜ) (B := Subtype.val ⁻¹' Lᶜ) (fun u hu => (hφK u).mp hu) k w) =
        intTopRelHomologyMap eC heCK k w :=
      intTopRelHomologyMap_comp_apply (fun _ => rfl) k w
    have hR2 : intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (show e x₀ ∈ L from ⟨x₀, hx₀, rfl⟩))) k
        (intTopRelHomologyMap eC heCK k w) =
        intTopRelHomologyMap eC heC0 k w :=
      intTopRelHomologyMap_comp_apply (fun _ => rfl) k w
    rw [hL1, hL2, hR1, hR2]
  have hbij := intRelHomology_convex_iso_point hLc hKconv ⟨x₀, hx₀, rfl⟩ k
  refine ⟨fun x y h => isoK.injective (hbij.1 (by rw [← hsq, ← hsq, h])), fun y => ?_⟩
  obtain ⟨u, hu⟩ := hbij.2 (iso0 y)
  exact ⟨isoK.symm u, iso0.injective (by rw [hsq, isoK.apply_symm_apply, hu])⟩

/-! ### 2. `IntManifoldOrientation`, Reversal, Open Restriction, and Disjoint Sum -/

/-- An integral orientation of a Hausdorff topological `d`-manifold `M`: a locally consistent
choice of generator `localGen x ∈ H_d(M, M \ {x}; ℤ)` at every point `x : M`. -/
structure IntManifoldOrientation (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] where
  localGen : ∀ x : M, IntTopRelHomology M ({x}ᶜ : Set M) d
  generates : ∀ x : M, Function.Bijective (LinearMap.toSpanSingleton ℤ (IntTopRelHomology M ({x}ᶜ : Set M) d) (localGen x))
  local_compat : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ α : IntTopRelHomology M Uᶜ d, ∀ y (hy : y ∈ U), intLocalRestrictMap y hy d α = localGen y

/-- Orientation reversal `O.reverse` negating every local generator `localGen x`. -/
def IntManifoldOrientation.reverse {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) :
    IntManifoldOrientation d M where
  localGen x := -O.localGen x
  generates x := by
    have hfac : (LinearMap.toSpanSingleton ℤ _ (-O.localGen x) : ℤ → _) =
        (LinearMap.toSpanSingleton ℤ _ (O.localGen x)) ∘ (fun c : ℤ => -c) := funext fun c => by simp
    rw [hfac]; exact (O.generates x).comp neg_involutive.bijective
  local_compat x := by
    obtain ⟨U, hU, hxU, α, hα⟩ := O.local_compat x
    exact ⟨U, hU, hxU, -α, fun y hy => by rw [map_neg, hα y hy]⟩

@[simp] lemma IntManifoldOrientation.reverse_reverse {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) :
    O.reverse.reverse = O := by
  cases O; simp [IntManifoldOrientation.reverse]

/-- Restriction of an integral manifold orientation to an open subset `U ⊆ M`. -/
def IntManifoldOrientation.restrictOpen {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M)
    {U : Set M} (hU : IsOpen U) : @IntManifoldOrientation d ↥U _ _ (intOpenChartedSpace hU) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := intOpenChartedSpace hU
  have _ : LocallyCompactSpace M := intManifoldLocallyCompactSpace (d := d) M
  let iLoc (x : ↥U) : IntTopRelHomology ↥U ({x}ᶜ : Set ↥U) d ≃ₗ[ℤ] IntTopRelHomology M ({x.1}ᶜ : Set M) d := by
    have hExc : Uᶜ ⊆ interior ({x.1}ᶜ : Set M) := by
      rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ x.2)
    have hsub : Subtype.val ⁻¹' ({x.1}ᶜ : Set M) = ({x}ᶜ : Set ↥U) := by ext y; simp [Subtype.ext_iff]
    exact (intTopRelHomologyEquivOfEq hsub.symm d).trans (intTopRelHomology_excision_open hU hExc d)
  refine ⟨fun x => (iLoc x).symm (O.localGen x.1), fun x => ?_, fun x => ?_⟩
  · have hfac : (LinearMap.toSpanSingleton ℤ _ ((iLoc x).symm (O.localGen x.1)) : ℤ → _) =
        (iLoc x).symm ∘ (LinearMap.toSpanSingleton ℤ _ (O.localGen x.1)) := funext fun c => by
      change c • (iLoc x).symm (O.localGen x.1) = (iLoc x).symm (c • O.localGen x.1); rw [map_zsmul]
    rw [hfac]; exact (iLoc x).symm.bijective.comp (O.generates x.1)
  · obtain ⟨W, hW, hxW, α, hα⟩ := O.local_compat x.1
    obtain ⟨K, hKc, hxK, hKUW⟩ := exists_compact_subset (hU.inter hW) ⟨x.2, hxW⟩
    let W₀ : Set ↥U := Subtype.val ⁻¹' interior K
    have hW₀ : IsOpen W₀ := isOpen_interior.preimage continuous_subtype_val
    have hExc : Uᶜ ⊆ interior (Kᶜ : Set M) := by
      rw [hKc.isClosed.isOpen_compl.interior_eq]
      exact Set.compl_subset_compl.mpr (hKUW.trans Set.inter_subset_left)
    let eK := intTopRelHomology_excision_open hU hExc d
    let αK := intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr (hKUW.trans Set.inter_subset_right)) d α
    have hsubKW : Subtype.val ⁻¹' (Kᶜ : Set M) ⊆ (W₀ᶜ : Set ↥U) := fun y hy hInt => hy (interior_subset hInt)
    let α₀ : IntTopRelHomology ↥U (W₀ᶜ : Set ↥U) d :=
      intTopRelHomologyMap (ContinuousMap.id ↥U) hsubKW d (eK.symm αK)
    refine ⟨W₀, hW₀, hxK, α₀, fun y hy => (iLoc y).injective ?_⟩
    rw [(iLoc y).apply_symm_apply]
    have hsq : ∀ β : IntTopRelHomology ↥U (Subtype.val ⁻¹' (Kᶜ : Set M)) d,
        iLoc y (intLocalRestrictMap y hy d (intTopRelHomologyMap (ContinuousMap.id ↥U) hsubKW d β)) =
        intLocalRestrictMap y.1 (interior_subset hy) d (eK β) := fun β => by
      have haux : ∀ (S : Set ↥U) (hS : S = ({y}ᶜ : Set ↥U))
          (hMS : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)) S ({y.1}ᶜ : Set M)),
          intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMS d
            (intTopRelHomologyEquivOfEq hS.symm d (intLocalRestrictMap y hy d (intTopRelHomologyMap (ContinuousMap.id ↥U) hsubKW d β))) =
          intLocalRestrictMap y.1 (interior_subset hy) d (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d β) := by
        rintro _ rfl hMS
        have hSubKy : Set.MapsTo (ContinuousMap.id ↥U) (Subtype.val ⁻¹' (Kᶜ : Set M)) ({y}ᶜ : Set ↥U) :=
          fun _ h hEq => h (congrArg Subtype.val (Set.mem_singleton_iff.mp hEq) ▸ interior_subset hy)
        have h1 : intLocalRestrictMap y hy d (intTopRelHomologyMap (ContinuousMap.id ↥U) hsubKW d β) =
            intTopRelHomologyMap (ContinuousMap.id ↥U) hSubKy d β :=
          intTopRelHomologyMap_comp_apply (fun _ => rfl) d β
        have h2 : intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMS d
            (intTopRelHomologyMap (ContinuousMap.id ↥U) hSubKy d β) =
            intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun u hu => hMS (hSubKy hu)) d β :=
          intTopRelHomologyMap_comp_apply (fun _ => rfl) d β
        have h3 : intLocalRestrictMap y.1 (interior_subset hy) d
            (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d β) =
            intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun u hu => hMS (hSubKy hu)) d β :=
          intTopRelHomologyMap_comp_apply (fun _ => rfl) d β
        simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]; rw [h1, h2, h3]
      exact haux (Subtype.val ⁻¹' ({y.1}ᶜ : Set M)) (by ext z; simp [Subtype.ext_iff]) (fun _ h => h)
    rw [hsq, eK.apply_symm_apply]
    exact (intTopRelHomologyMap_comp_apply (fun _ => rfl) d α).trans (hα y.1 (hKUW (interior_subset hy)).2)

/-- Disjoint-sum integral orientation on `M₁ ⊕ M₂`. -/
def IntManifoldOrientation.sum {d : ℕ} {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂]
    (O₁ : IntManifoldOrientation d M₁) (O₂ : IntManifoldOrientation d M₂) :
    IntManifoldOrientation d (M₁ ⊕ M₂) := by
  let inlC : C(M₁, M₁ ⊕ M₂) := ⟨Sum.inl, continuous_inl⟩
  let inrC : C(M₂, M₁ ⊕ M₂) := ⟨Sum.inr, continuous_inr⟩
  have hMapL : ∀ x₁ : M₁, Set.MapsTo inlC ({x₁}ᶜ : Set M₁) ({Sum.inl x₁}ᶜ : Set (M₁ ⊕ M₂)) :=
    fun x₁ _ h hEq => h (Set.mem_singleton_iff.mpr (Sum.inl.inj (Set.mem_singleton_iff.mp hEq)))
  have hMapR : ∀ x₂ : M₂, Set.MapsTo inrC ({x₂}ᶜ : Set M₂) ({Sum.inr x₂}ᶜ : Set (M₁ ⊕ M₂)) :=
    fun x₂ _ h hEq => h (Set.mem_singleton_iff.mpr (Sum.inr.inj (Set.mem_singleton_iff.mp hEq)))
  have hExcL : ∀ x₁ : M₁, (Set.range (Sum.inl : M₁ → M₁ ⊕ M₂))ᶜ ⊆ interior ({Sum.inl x₁}ᶜ : Set (M₁ ⊕ M₂)) := fun x₁ => by
    rw [isOpen_compl_singleton.interior_eq]; rintro _ hy hEq; exact hy ⟨x₁, (Set.mem_singleton_iff.mp hEq).symm⟩
  have hExcR : ∀ x₂ : M₂, (Set.range (Sum.inr : M₂ → M₁ ⊕ M₂))ᶜ ⊆ interior ({Sum.inr x₂}ᶜ : Set (M₁ ⊕ M₂)) := fun x₂ => by
    rw [isOpen_compl_singleton.interior_eq]; rintro _ hy hEq; exact hy ⟨x₂, (Set.mem_singleton_iff.mp hEq).symm⟩
  let φL : M₁ ≃ₜ ↥(Set.range (Sum.inl : M₁ → M₁ ⊕ M₂)) :=
    { toFun := fun x => ⟨Sum.inl x, x, rfl⟩, invFun := fun y => y.2.choose
      left_inv := fun x => Sum.inl.inj (Classical.choose_spec (show ∃ a, Sum.inl a = Sum.inl x from ⟨x, rfl⟩))
      right_inv := fun y => Subtype.ext y.2.choose_spec
      continuous_toFun := continuous_inl.subtype_mk _
      continuous_invFun := _root_.Topology.IsEmbedding.inl.continuous_iff.mpr (by
        convert continuous_subtype_val using 1; ext y; exact y.2.choose_spec) }
  let φR : M₂ ≃ₜ ↥(Set.range (Sum.inr : M₂ → M₁ ⊕ M₂)) :=
    { toFun := fun x => ⟨Sum.inr x, x, rfl⟩, invFun := fun y => y.2.choose
      left_inv := fun x => Sum.inr.inj (Classical.choose_spec (show ∃ a, Sum.inr a = Sum.inr x from ⟨x, rfl⟩))
      right_inv := fun y => Subtype.ext y.2.choose_spec
      continuous_toFun := continuous_inr.subtype_mk _
      continuous_invFun := _root_.Topology.IsEmbedding.inr.continuous_iff.mpr (by
        convert continuous_subtype_val using 1; ext y; exact y.2.choose_spec) }
  have hLbij : ∀ x₁ : M₁, Function.Bijective (intTopRelHomologyMap inlC (hMapL x₁) d) := fun x₁ => by
    have hφ : ∀ u : M₁, u ∈ ({x₁}ᶜ : Set M₁) ↔ φL u ∈ Subtype.val ⁻¹' ({Sum.inl x₁}ᶜ : Set (M₁ ⊕ M₂)) :=
      fun _ => not_congr ⟨fun h => congrArg Sum.inl h, Sum.inl.inj⟩
    let e := (intTopRelHomologyEquivOfPairHomeomorph φL hφ d).trans (intTopRelHomology_excision_open isOpen_range_inl (hExcL x₁) d)
    have hfun : (intTopRelHomologyMap inlC (hMapL x₁) d : _ → _) = e := funext fun z =>
      (intTopRelHomologyMap_comp_apply (f := ⟨φL, φL.continuous⟩) (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (h := inlC) (hf := fun u hu => (hφ u).mp hu) (hg := fun _ h => h) (hh := hMapL x₁) (fun _ => rfl) d z).symm
    exact hfun ▸ e.bijective
  have hRbij : ∀ x₂ : M₂, Function.Bijective (intTopRelHomologyMap inrC (hMapR x₂) d) := fun x₂ => by
    have hφ : ∀ u : M₂, u ∈ ({x₂}ᶜ : Set M₂) ↔ φR u ∈ Subtype.val ⁻¹' ({Sum.inr x₂}ᶜ : Set (M₁ ⊕ M₂)) :=
      fun _ => not_congr ⟨fun h => congrArg Sum.inr h, Sum.inr.inj⟩
    let e := (intTopRelHomologyEquivOfPairHomeomorph φR hφ d).trans (intTopRelHomology_excision_open isOpen_range_inr (hExcR x₂) d)
    have hfun : (intTopRelHomologyMap inrC (hMapR x₂) d : _ → _) = e := funext fun z =>
      (intTopRelHomologyMap_comp_apply (f := ⟨φR, φR.continuous⟩) (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (h := inrC) (hf := fun u hu => (hφ u).mp hu) (hg := fun _ h => h) (hh := hMapR x₂) (fun _ => rfl) d z).symm
    exact hfun ▸ e.bijective
  refine ⟨fun p => Sum.casesOn p
      (fun x₁ => intTopRelHomologyMap inlC (hMapL x₁) d (O₁.localGen x₁))
      (fun x₂ => intTopRelHomologyMap inrC (hMapR x₂) d (O₂.localGen x₂)),
    fun p => ?_, fun p => ?_⟩
  · cases p with
    | inl x₁ =>
      have hfac : (LinearMap.toSpanSingleton ℤ _ (intTopRelHomologyMap inlC (hMapL x₁) d (O₁.localGen x₁)) : ℤ → _) =
          (intTopRelHomologyMap inlC (hMapL x₁) d) ∘ (LinearMap.toSpanSingleton ℤ _ (O₁.localGen x₁)) := funext fun c => by
        change c • intTopRelHomologyMap inlC (hMapL x₁) d (O₁.localGen x₁) = intTopRelHomologyMap inlC (hMapL x₁) d (c • O₁.localGen x₁)
        rw [map_zsmul]
      rw [hfac]; exact (hLbij x₁).comp (O₁.generates x₁)
    | inr x₂ =>
      have hfac : (LinearMap.toSpanSingleton ℤ _ (intTopRelHomologyMap inrC (hMapR x₂) d (O₂.localGen x₂)) : ℤ → _) =
          (intTopRelHomologyMap inrC (hMapR x₂) d) ∘ (LinearMap.toSpanSingleton ℤ _ (O₂.localGen x₂)) := funext fun c => by
        change c • intTopRelHomologyMap inrC (hMapR x₂) d (O₂.localGen x₂) = intTopRelHomologyMap inrC (hMapR x₂) d (c • O₂.localGen x₂)
        rw [map_zsmul]
      rw [hfac]; exact (hRbij x₂).comp (O₂.generates x₂)
  · cases p with
    | inl x₁ =>
      obtain ⟨U, hU, hxU, α, hα⟩ := O₁.local_compat x₁
      refine ⟨Sum.inl '' U, _root_.Topology.IsOpenEmbedding.inl.isOpenMap U hU, ⟨x₁, hxU, rfl⟩,
        intTopRelHomologyMap inlC (A := Uᶜ) (B := (Sum.inl '' U)ᶜ) (fun _ h ⟨_, ha, hEq⟩ => h (Sum.inl.inj hEq ▸ ha)) d α, ?_⟩
      rintro _ ⟨y₁, hy₁, rfl⟩
      have hhh : Set.MapsTo inlC Uᶜ ({Sum.inl y₁}ᶜ : Set (M₁ ⊕ M₂)) :=
        fun _ h hEq => h (Sum.inl.inj (Set.mem_singleton_iff.mp hEq) ▸ hy₁)
      exact (intTopRelHomologyMap_comp_apply (h := inlC) (hh := hhh) (fun _ => rfl) d α).trans
        ((intTopRelHomologyMap_comp_apply (h := inlC) (hh := hhh) (fun _ => rfl) d α).symm.trans (congrArg _ (hα y₁ hy₁)))
    | inr x₂ =>
      obtain ⟨U, hU, hxU, α, hα⟩ := O₂.local_compat x₂
      refine ⟨Sum.inr '' U, _root_.Topology.IsOpenEmbedding.inr.isOpenMap U hU, ⟨x₂, hxU, rfl⟩,
        intTopRelHomologyMap inrC (A := Uᶜ) (B := (Sum.inr '' U)ᶜ) (fun _ h ⟨_, ha, hEq⟩ => h (Sum.inr.inj hEq ▸ ha)) d α, ?_⟩
      rintro _ ⟨y₂, hy₂, rfl⟩
      have hhh : Set.MapsTo inrC Uᶜ ({Sum.inr y₂}ᶜ : Set (M₁ ⊕ M₂)) :=
        fun _ h hEq => h (Sum.inr.inj (Set.mem_singleton_iff.mp hEq) ▸ hy₂)
      exact (intTopRelHomologyMap_comp_apply (h := inrC) (hh := hhh) (fun _ => rfl) d α).trans
        ((intTopRelHomologyMap_comp_apply (h := inrC) (hh := hhh) (fun _ => rfl) d α).symm.trans (congrArg _ (hα y₂ hy₂)))

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
