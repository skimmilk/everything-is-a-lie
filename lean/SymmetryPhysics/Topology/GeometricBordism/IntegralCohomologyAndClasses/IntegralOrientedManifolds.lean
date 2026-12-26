/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralFundamentalClass
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralGLSign
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Concrete Integral Manifold Orientations and Local Diffeomorphism Preservation

Constructs concrete `IntManifoldOrientation` witnesses on Euclidean spaces, `PUnit.{1}`, and
smooth spheres `S^n`, and proves orientation preservation for local diffeomorphisms with positive
Jacobian determinant:

1. **Euclidean spaces and `PUnit`:** `intEuclidStdGen d`, `euclideanIntOrientation d`,
   `instChartedSpacePUnit`, `punitIntOrientation`, and
   `intTopHomologyPUnitZeroEquiv_fundamentalClass`.
2. **Smooth spheres `S^n`:** `smoothSphereHomeomorphSphere`,
   `intTopCohomology_smoothSphere_ne_subsingleton`, `instChartedSpaceSmoothSphere`, and
   `smoothSphereIntOrientation n`.
3. **Local diffeomorphism preservation (`localDiffeo_posDet_fixes_localGen`):** any local map
   `f : U → ℝ^d` fixing `0` with invertible Fréchet derivative `A` of positive real determinant
   preserves the normalized local homology generator at `0` via straight-line homotopy on a small
   ball.
-/

noncomputable section

open Topology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open scoped BigOperators

/-! ### 1. Standard Euclidean and `PUnit` Integral Orientations -/

/-- Normalized local homology generator in `H_d(ℝ^d, ℝ^d \ {0}; ℤ)`. -/
def intEuclidStdGen (d : ℕ) : IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d :=
  intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo d) (finEuclidPairHomeo_nz d) d (intEuclidLocalGen d)

lemma intEuclidStdGen_generates (d : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ (intEuclidStdGen d)) := by
  let e := intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo d) (finEuclidPairHomeo_nz d) d
  have hfac : (LinearMap.toSpanSingleton ℤ _ (intEuclidStdGen d) : ℤ → _) =
      e ∘ LinearMap.toSpanSingleton ℤ _ (intEuclidLocalGen d) := funext fun c => by
    change c • e (intEuclidLocalGen d) = e (c • intEuclidLocalGen d); rw [map_zsmul]
  rw [hfac]; exact e.bijective.comp (intEuclidLocalGen_generates d)

/-- Standard integral orientation on `ℝ^d`. -/
def euclideanIntOrientation (d : ℕ) : IntManifoldOrientation d (EuclideanSpace ℝ (Fin d)) := by
  let τ (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.subRight x
  have hτ (x : EuclideanSpace ℝ (Fin d)) : ∀ z, z ∈ ({x}ᶜ : Set _) ↔ τ x z ∈ puncturedEuclid d := fun z => by
    change z ≠ x ↔ z - x ≠ 0; exact sub_ne_zero.symm
  let gen (x : EuclideanSpace ℝ (Fin d)) : IntTopRelHomology (EuclideanSpace ℝ (Fin d)) ({x}ᶜ : Set _) d :=
    (intTopRelHomologyEquivOfPairHomeomorph (τ x) (hτ x) d).symm (intEuclidStdGen d)
  refine ⟨gen, fun x => ?_, fun x => ?_⟩
  · let e := (intTopRelHomologyEquivOfPairHomeomorph (τ x) (hτ x) d).symm
    have hfac : (LinearMap.toSpanSingleton ℤ _ (gen x) : ℤ → _) = e ∘ LinearMap.toSpanSingleton ℤ _ (intEuclidStdGen d) :=
      funext fun c => by change c • e (intEuclidStdGen d) = e (c • intEuclidStdGen d); rw [map_zsmul]
    rw [hfac]; exact e.bijective.comp (intEuclidStdGen_generates d)
  · let U := Metric.ball x 1; let K := Metric.closedBall x 1
    have hUK : U ⊆ K := Metric.ball_subset_closedBall
    have hxK : x ∈ K := Metric.mem_closedBall_self zero_le_one
    let eK := LinearEquiv.ofBijective _ (intRelHomology_convex_iso_point (isCompact_closedBall x 1) (convex_closedBall x 1) hxK d)
    let αK := eK.symm (gen x)
    refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr hUK) d αK, fun y hyU => ?_⟩
    have hyK : y ∈ K := hUK hyU
    have hKy : Set.MapsTo (⟨τ y, (τ y).continuous⟩ : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) (Kᶜ) (puncturedEuclid d) :=
      fun z hz h0 => hz ((sub_eq_zero.mp h0).symm ▸ hyK)
    have hKx : Set.MapsTo (⟨τ x, (τ x).continuous⟩ : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) (Kᶜ) (puncturedEuclid d) :=
      fun z hz h0 => hz ((sub_eq_zero.mp h0).symm ▸ hxK)
    apply (intTopRelHomologyEquivOfPairHomeomorph (τ y) (hτ y) d).injective
    rw [LinearEquiv.apply_symm_apply]
    have hcomp1 : intTopRelHomologyEquivOfPairHomeomorph (τ y) (hτ y) d
        (intLocalRestrictMap y hyU d (intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr hUK) d αK)) =
        intTopRelHomologyMap ⟨τ y, (τ y).continuous⟩ hKy d αK := by
      have h1 : intLocalRestrictMap y hyU d (intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr hUK) d αK) =
          intLocalRestrictMap y hyK d αK :=
        intTopRelHomologyMap_comp_apply (A := Kᶜ) (B := Uᶜ) (C := ({y}ᶜ : Set _))
          (f := ContinuousMap.id _) (g := ContinuousMap.id _) (h := ContinuousMap.id _) (fun _ => rfl) d αK
      rw [h1]; exact intTopRelHomologyMap_comp_apply (A := Kᶜ) (B := ({y}ᶜ : Set _)) (C := puncturedEuclid d)
        (f := ContinuousMap.id _) (g := ⟨τ y, (τ y).continuous⟩) (hg := fun z hz => (hτ y z).mp hz)
        (h := ⟨τ y, (τ y).continuous⟩) (fun _ => rfl) d αK
    have hcomp2 : intTopRelHomologyMap ⟨τ x, (τ x).continuous⟩ hKx d αK = intEuclidStdGen d := by
      have h1 := (intTopRelHomologyMap_comp_apply (A := Kᶜ) (B := ({x}ᶜ : Set _)) (C := puncturedEuclid d)
        (f := ContinuousMap.id _) (hf := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hxK))
        (g := ⟨τ x, (τ x).continuous⟩) (hg := fun z hz => (hτ x z).mp hz) (h := ⟨τ x, (τ x).continuous⟩) (hh := hKx)
        (fun _ => rfl) d αK).symm
      rw [h1]; change intTopRelHomologyEquivOfPairHomeomorph (τ x) (hτ x) d (eK αK) = _
      rw [eK.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [hcomp1, ← hcomp2]
    let H : ContinuousMap.Homotopy ⟨τ y, (τ y).continuous⟩ ⟨τ x, (τ x).continuous⟩ :=
      { toFun := fun p => p.2 - ((1 - (p.1 : ℝ)) • y + (p.1 : ℝ) • x)
        continuous_toFun := continuous_snd.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        map_zero_left := fun z => by simp [τ]
        map_one_left := fun z => by simp [τ] }
    have hH : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin d)), z ∈ Kᶜ → H (t, z) ∈ puncturedEuclid d := fun t z hz h0 => by
      have hzeq : z = (1 - (t : ℝ)) • y + (t : ℝ) • x := sub_eq_zero.mp h0
      exact hz (hzeq ▸ (convex_closedBall x 1) hyK hxK (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)))
    exact congrArg (fun φ => φ αK) (intTopRelHomologyMap_eq_of_pairHomotopy (hf := hKy) (hg := hKx) ⟨H, hH⟩ d)

private def globalToUnivRel {M : Type} [TopologicalSpace M] (k : ℕ) :
    IntTopHomology M k ≃ₗ[ℤ] IntTopRelHomology M (Set.univ : Set M)ᶜ k :=
  (intTopRelHomologyEmptyEquiv M k).symm.trans (intTopRelHomologyEquivOfEq Set.compl_univ.symm k)

private lemma localRestrict_globalToUnivRel {M : Type} [TopologicalSpace M] (x : M) (k : ℕ)
    (μ : IntTopHomology M k) :
    intLocalRestrictMap x (Set.mem_univ x) k (globalToUnivRel k μ) = intLocalHomologyMap M x k μ := by
  have haux : ∀ (S : Set M) (hS : ∅ = S) (hsub : Set.MapsTo (ContinuousMap.id M) S ({x}ᶜ : Set M)) (w : IntTopHomology M k),
      intTopRelHomologyMap (ContinuousMap.id M) hsub k (intTopRelHomologyEquivOfEq hS k ((intTopRelHomologyEmptyEquiv M k).symm w)) =
        intLocalHomologyMap M x k w := by
    rintro _ rfl _ w
    refine Quotient.inductionOn' w fun z => congrArg (intRelHomologyMk _ _ k) (Subtype.ext ?_)
    change intChainMap (topSSetMap (ContinuousMap.id M)) k z.1 = z.1
    rw [show topSSetMap (ContinuousMap.id M) = 𝟙 (topSSet M) from TopCat.toSSet.map_id _, intChainMap_id]
  exact haux (Set.univ : Set M)ᶜ Set.compl_univ.symm _ μ

/-- Canonical `0`-manifold homeomorphism `PUnit.{1} ≃ₜ ℝ^0`. -/
def punitZeroHomeomorph : PUnit.{1} ≃ₜ EuclideanSpace ℝ (Fin 0) where
  toFun _ := 0; invFun _ := PUnit.unit
  left_inv _ := rfl; right_inv x := Subsingleton.elim 0 x
  continuous_toFun := continuous_const; continuous_invFun := continuous_const

instance instChartedSpacePUnit : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PUnit.{1} :=
  punitZeroHomeomorph.symm.chartedSpace

/-- Positive integral orientation on the `0`-manifold `PUnit.{1}`. -/
def punitIntOrientation : IntManifoldOrientation 0 PUnit.{1} := by
  have hemp : ∀ x : PUnit.{1}, ({x}ᶜ : Set PUnit.{1}) = ∅ := fun _ => by ext y; simp
  let e (x : PUnit.{1}) : IntTopRelHomology PUnit.{1} ({x}ᶜ : Set PUnit.{1}) 0 ≃ₗ[ℤ] ℤ :=
    (intTopRelHomologyEquivOfEq (hemp x) 0).trans ((intTopRelHomologyEmptyEquiv PUnit.{1} 0).trans intTopHomologyPUnitZeroEquiv)
  refine ⟨fun x => (e x).symm 1, fun x => ?_, fun x => ?_⟩
  · have hfac : (LinearMap.toSpanSingleton ℤ _ ((e x).symm 1) : ℤ → _) = (e x).symm := funext fun c => by
      change c • (e x).symm 1 = (e x).symm c; rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [hfac]; exact (e x).symm.bijective
  · refine ⟨Set.univ, isOpen_univ, trivial, globalToUnivRel 0 (intTopHomologyPUnitZeroEquiv.symm 1), fun y _ => ?_⟩
    rw [localRestrict_globalToUnivRel]; apply (e y).injective; rw [(e y).apply_symm_apply]
    have haux : ∀ (S : Set PUnit.{1}) (hS : S = ∅) (w : IntTopHomology PUnit.{1} 0),
        intTopRelHomologyEmptyEquiv PUnit.{1} 0 (intTopRelHomologyEquivOfEq hS 0 (intHomQuot (topSSet PUnit.{1}) (subspaceSubcomplex PUnit.{1} S) 0 w)) = w := by
      rintro _ rfl w; exact Quotient.inductionOn' w fun _ => rfl
    change intTopHomologyPUnitZeroEquiv (intTopRelHomologyEmptyEquiv PUnit.{1} 0 (intTopRelHomologyEquivOfEq (hemp y) 0 (intHomQuot _ _ 0 _))) = 1
    rw [haux _ (hemp y), intTopHomologyPUnitZeroEquiv.apply_symm_apply]

lemma intTopHomologyPUnitZeroEquiv_fundamentalClass :
    intTopHomologyPUnitZeroEquiv (intManifoldFundamentalClass 0 PUnit.{1} punitIntOrientation) = 1 := by
  have h1 := intLocalHomologyMap_fundamentalClass punitIntOrientation PUnit.unit
  have hemp : ({PUnit.unit}ᶜ : Set PUnit.{1}) = ∅ := by ext y; simp
  let e : IntTopRelHomology PUnit.{1} ({PUnit.unit}ᶜ : Set PUnit.{1}) 0 ≃ₗ[ℤ] ℤ :=
    (intTopRelHomologyEquivOfEq hemp 0).trans ((intTopRelHomologyEmptyEquiv PUnit.{1} 0).trans intTopHomologyPUnitZeroEquiv)
  have h2 := congrArg e h1
  have haux : ∀ (S : Set PUnit.{1}) (hS : S = ∅) (w : IntTopHomology PUnit.{1} 0),
      intTopRelHomologyEmptyEquiv PUnit.{1} 0 (intTopRelHomologyEquivOfEq hS 0 (intHomQuot (topSSet PUnit.{1}) (subspaceSubcomplex PUnit.{1} S) 0 w)) = w := by
    rintro _ rfl w; exact Quotient.inductionOn' w fun _ => rfl
  have hL : e (intLocalHomologyMap PUnit.{1} PUnit.unit 0 (intManifoldFundamentalClass 0 PUnit.{1} punitIntOrientation)) =
      intTopHomologyPUnitZeroEquiv (intManifoldFundamentalClass 0 PUnit.{1} punitIntOrientation) := by
    change intTopHomologyPUnitZeroEquiv (intTopRelHomologyEmptyEquiv PUnit.{1} 0 (intTopRelHomologyEquivOfEq hemp 0 (intHomQuot _ _ 0 _))) = _
    rw [haux _ hemp]
  rw [hL] at h2; exact h2.trans (e.apply_symm_apply 1)

/-! ### 2. Smooth Spheres `S^n` -/

/-- Homeomorphism identifying `SmoothSphere n` with `Sphere n`. -/
def smoothSphereHomeomorphSphere (n : ℕ) : SmoothSphere n ≃ₜ Sphere n where
  toFun x := ⟨x.1, by simp [unitSphere]⟩
  invFun x := ⟨x.1, by simpa [unitSphere] using x.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

lemma intTopCohomology_smoothSphere_ne_subsingleton (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk0 : k ≠ 0) (hkm : k ≠ m) :
    Subsingleton (IntTopCohomology (SmoothSphere m) k) :=
  (intTopCohomologyEquivOfHomeomorph (smoothSphereHomeomorphSphere m) k).toEquiv.subsingleton_congr.mpr
    (intTopCohomology_sphere_ne_subsingleton m hm hk0 hkm)

/-- Canonical `ChartedSpace` instance on `SmoothSphere n` using `finrank_euclideanSpace_fin`. -/
instance instChartedSpaceSmoothSphere (n : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin n)) (SmoothSphere n) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  inferInstance

/-- Standard integral orientation on every smooth sphere `S^n`. -/
def smoothSphereIntOrientation (n : ℕ) : IntManifoldOrientation n (SmoothSphere n) := by
  cases n with
  | zero =>
    have hopen : ∀ x : SmoothSphere 0, IsOpen ({x} : Set (SmoothSphere 0)) := fun x => by
      have hne : ∀ y : SmoothSphere 0, y ≠ x → ‖y.1 - x.1‖ = 2 := fun y hy => by
        have hx : |x.1 0| = 1 := by
          have := norm_eq_of_mem_sphere x; rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)] at this; exact this
        have hy1 : |y.1 0| = 1 := by
          have := norm_eq_of_mem_sphere y; rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)] at this; exact this
        have hne0 : y.1 0 ≠ x.1 0 := fun h => hy (Subtype.ext (PiLp.ext fun i => by fin_cases i; exact h))
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
        change |y.1 0 - x.1 0| = 2
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx with h1 | h1 <;>
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy1 with h2 | h2 <;> simp_all <;> norm_num
      have hEq : ({x} : Set (SmoothSphere 0)) = Metric.ball x 1 := by
        ext y; simp only [Set.mem_singleton_iff, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        exact ⟨fun h => by rw [h, sub_self, norm_zero]; norm_num, fun h => by by_contra hne'; linarith [hne y hne']⟩
      rw [hEq]; exact Metric.isOpen_ball
    let gen (x : SmoothSphere 0) : IntTopRelHomology (SmoothSphere 0) ({x}ᶜ : Set (SmoothSphere 0)) 0 :=
      (intChartLocalHomologyEquiv (chartAt (EuclideanSpace ℝ (Fin 0)) x) (mem_chart_source _ x) 0).symm (intEuclidStdGen 0)
    refine ⟨gen, fun x => ?_, fun x => ⟨{x}, hopen x, rfl, gen x, fun y hy => by subst hy; exact intTopRelHomologyMap_id_apply 0 _⟩⟩
    let e := (intChartLocalHomologyEquiv (chartAt (EuclideanSpace ℝ (Fin 0)) x) (mem_chart_source _ x) 0).symm
    have hfac : (LinearMap.toSpanSingleton ℤ _ (gen x) : ℤ → _) = e ∘ LinearMap.toSpanSingleton ℤ _ (intEuclidStdGen 0) :=
      funext fun c => by change c • e (intEuclidStdGen 0) = e (c • intEuclidStdGen 0); rw [map_zsmul]
    rw [hfac]; exact e.bijective.comp (intEuclidStdGen_generates 0)
  | succ m =>
    have eTop : IntTopHomology (SmoothSphere (m + 1)) (m + 1) ≃ₗ[ℤ] ℤ :=
      (intTopHomologyEquivOfHomeomorph (smoothSphereHomeomorphSphere (m + 1)) (m + 1)).trans
        ((intTopHomology_sphere (m + 1)).2 (Nat.succ_pos m)).2.1.some
    let μ := eTop.symm 1
    have hlocBij : ∀ x : SmoothSphere (m + 1), Function.Bijective (intLocalHomologyMap (SmoothSphere (m + 1)) x (m + 1)) := fun x => by
      let A : Set (SmoothSphere (m + 1)) := {x}ᶜ
      let st := stereographic (norm_eq_of_mem_sphere x)
      let φ : ↥A ≃ₜ (ℝ ∙ x.1)ᗮ :=
        { toFun := fun u => st u.1, invFun := fun v => ⟨st.symm v, by
            have hmem : st.symm v ∈ st.source := st.map_target (Set.mem_univ v)
            simpa [st, stereographic, A] using hmem⟩
          left_inv := fun u => Subtype.ext (st.left_inv (by simp [st, stereographic, A, u.2]))
          right_inv := fun v => st.right_inv (Set.mem_univ v)
          continuous_toFun := st.continuousOn.comp_continuous continuous_subtype_val fun u => by simp [st, stereographic, A, u.2]
          continuous_invFun := (st.continuousOn_symm.comp_continuous continuous_id fun _ => Set.mem_univ _).subtype_mk fun v => by
            have hmem : st.symm v ∈ st.source := st.map_target (Set.mem_univ v)
            simpa [st, stereographic, A] using hmem }
      let toA (j : SimplexCategoryᵒᵖ) (σ : (subspaceSubcomplex (SmoothSphere (m + 1)) A : SSet.{0}).obj j) : (topSSet ↥A).obj j :=
        ((TopCat.of ↥A).toSSetObjEquiv j).symm ⟨fun t => ⟨((TopCat.of _).toSSetObjEquiv j σ.1) t, σ.2 ⟨t, rfl⟩⟩,
          ((TopCat.of _).toSSetObjEquiv j σ.1).continuous.subtype_mk _⟩
      let fromA (j : SimplexCategoryᵒᵖ) (τ : (topSSet ↥A).obj j) : (subspaceSubcomplex (SmoothSphere (m + 1)) A : SSet.{0}).obj j :=
        ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app j τ, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv j τ) t).2⟩
      let iso : ((subspaceSubcomplex (SmoothSphere (m + 1)) A : (topSSet _).Subcomplex) : SSet.{0}) ≅ topSSet ↥A :=
        { hom := { app := fun j => TypeCat.ofHom (toA j), naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
          inv := { app := fun j => TypeCat.ofHom (fromA j), naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; ext _; rfl }
          hom_inv_id := by ext _ σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; ext _; rfl
          inv_hom_id := by ext _ τ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
      have hSubA : ∀ r > 0, Subsingleton (IntHomology (subspaceSubcomplex (SmoothSphere (m + 1)) A : SSet.{0}) r) := fun r hr =>
        ((LinearEquiv.ofBijective _ (intHomologyMap_bijective_of_iso iso r)).trans (intTopHomologyEquivOfHomeomorph φ r)).toEquiv.subsingleton_congr.mpr
          (intTopHomology_contractible_pos_subsingleton ↥(ℝ ∙ x.1)ᗮ r hr)
      have hinj : Function.Injective (intLocalHomologyMap (SmoothSphere (m + 1)) x (m + 1)) := LinearMap.ker_eq_bot.mp (by
        change LinearMap.ker (intHomQuot (topSSet (SmoothSphere (m + 1))) (subspaceSubcomplex _ A) (m + 1)) = ⊥
        rw [intHomPairLES_exact_abs _ _ (m + 1), eq_bot_iff]; rintro _ ⟨a, rfl⟩
        have := hSubA (m + 1) (Nat.succ_pos m); rw [Subsingleton.elim a 0, map_zero]; rfl)
      have hsurj : Function.Surjective (intLocalHomologyMap (SmoothSphere (m + 1)) x (m + 1)) := fun y => by
        have hker : y ∈ LinearMap.ker (intHomBoundaryConnect (topSSet (SmoothSphere (m + 1))) (subspaceSubcomplex _ A) m) := by
          cases m with
          | zero =>
            rw [LinearMap.mem_ker]
            have h0 : intHomIncl (topSSet (SmoothSphere 1)) (subspaceSubcomplex _ A) 0
                (intHomBoundaryConnect (topSSet (SmoothSphere 1)) (subspaceSubcomplex _ A) 0 y) = 0 :=
              LinearMap.mem_ker.mp ((intHomPairLES_exact_sub _ _ 0).symm ▸ ⟨y, rfl⟩)
            let eA0 := ((LinearEquiv.ofBijective _ (intHomologyMap_bijective_of_iso iso 0)).trans (intTopHomologyEquivOfHomeomorph φ 0)).trans
              (intTopHomology_contractible_zero_equiv ↥(ℝ ∙ x.1)ᗮ)
            apply eA0.injective; rw [map_zero]
            have haug : ∀ z, eA0 z = intHomologyKronecker (topSSet (SmoothSphere 1)) 0 (intCohomologyOne _) (intHomIncl _ _ 0 z) := fun z =>
              Quotient.inductionOn' z fun c => by
                change intKronecker (topSSet PUnit.{1}) 0 (intCochainOne _) (intChainMap _ 0 (intChainMap _ 0 (intChainMap iso.hom 0 c.1))) =
                  intKronecker _ 0 (intCochainOne _) (intChainMap (subspaceSubcomplex _ A).ι 0 c.1)
                rw [intKronecker_chainMap, intKronecker_chainMap, intKronecker_chainMap, intKronecker_chainMap]; rfl
            rw [haug, h0, map_zero]
          | succ m' => have := hSubA (m' + 1) (Nat.succ_pos m'); exact Subsingleton.elim _ _
        rw [intHomPairLES_exact_rel _ _ m] at hker; exact hker
      exact ⟨hinj, hsurj⟩
    refine ⟨fun x => intLocalHomologyMap (SmoothSphere (m + 1)) x (m + 1) μ, fun x => ?_,
      fun x => ⟨Set.univ, isOpen_univ, trivial, globalToUnivRel (m + 1) μ,
        fun y _ => localRestrict_globalToUnivRel y (m + 1) μ⟩⟩
    have hfac : (LinearMap.toSpanSingleton ℤ _ (intLocalHomologyMap _ x (m + 1) μ) : ℤ → _) =
        intLocalHomologyMap _ x (m + 1) ∘ eTop.symm := funext fun c => by
      change c • intLocalHomologyMap _ x (m + 1) (eTop.symm 1) = intLocalHomologyMap _ x (m + 1) (eTop.symm c)
      rw [← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
    rw [hfac]; exact (hlocBij x).comp eTop.symm.bijective

/-! ### 3. Local Diffeomorphism Orientation Preservation -/

lemma puncturedEuclid_excision {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U) : Uᶜ ⊆ interior (puncturedEuclid d) := by
  change Uᶜ ⊆ interior ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
  rw [isOpen_compl_singleton.interior_eq]; intro y hy h0; exact hy (Set.mem_singleton_iff.mp h0 ▸ h0U)

private lemma linearEquiv_posDet_fixes_localGen {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : 0 < (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap.comp
      (A.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap))).det) :
    intTopRelHomologyMap (A := puncturedEuclid d) (B := puncturedEuclid d) ⟨A, A.continuous⟩
      (fun _ hv h => hv (A.injective (h.trans (map_zero A).symm))) d (intEuclidStdGen d) = intEuclidStdGen d := by
  let M := LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap.comp
    (A.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap))
  have hM_ne : M.det ≠ 0 := ne_of_gt hdet
  have hconj : ∀ v : Fin d → ℝ, A (finEuclidPairHomeo d v) = finEuclidPairHomeo d (matMulVecCont M v) := fun v => by
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    have hlin := congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix'
      ((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap.comp (A.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap)))) v
    exact hlin.symm
  have hMfix : intTopRelHomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hM_ne) d (intEuclidLocalGen d) = intEuclidLocalGen d := by
    apply (intFinLocalHomologyEquivInt d).injective
    change intRelKronecker (topSSet (Fin d → ℝ)) _ d (intStdThomClass d) _ = intRelKronecker (topSSet (Fin d → ℝ)) _ d (intStdThomClass d) _
    have hnat : ∀ (α : IntTopRelCohomology (Fin d → ℝ) (finNonzero d) d) (z : IntTopRelHomology (Fin d → ℝ) (finNonzero d) d),
        intRelKronecker (topSSet (Fin d → ℝ)) _ d α (intTopRelHomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hM_ne) d z) =
        intRelKronecker (topSSet (Fin d → ℝ)) _ d (intTopRelCohomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hM_ne) d α) z :=
      fun α z => Quotient.inductionOn₂' α z fun α z => intKronecker_chainMap _ _ _ _
    have hMpos : 0 < M.det := hdet
    rw [hnat, gl_action_intStdThomClass M hM_ne]; simp [intMatSign, hMpos]
  let φE : C(Fin d → ℝ, EuclideanSpace ℝ (Fin d)) := ⟨finEuclidPairHomeo d, (finEuclidPairHomeo d).continuous⟩
  have hstep1 := intTopRelHomologyMap_comp_apply (A := finNonzero d) (B := puncturedEuclid d) (C := puncturedEuclid d)
    (f := φE) (hf := fun v hv => (finEuclidPairHomeo_nz d v).mp hv)
    (g := ⟨A, A.continuous⟩) (hg := fun v hv h => hv (A.injective (h.trans (map_zero A).symm)))
    (h := φE.comp (matMulVecCont M))
    (hh := fun v hv => (finEuclidPairHomeo_nz d _).mp (matMulVec_mapsTo_finNonzero hM_ne hv)) hconj d (intEuclidLocalGen d)
  have hstep2 := (intTopRelHomologyMap_comp_apply (A := finNonzero d) (B := finNonzero d) (C := puncturedEuclid d)
    (f := matMulVecCont M) (hf := matMulVec_mapsTo_finNonzero hM_ne)
    (g := φE) (hg := fun v hv => (finEuclidPairHomeo_nz d v).mp hv)
    (h := φE.comp (matMulVecCont M))
    (hh := fun v hv => (finEuclidPairHomeo_nz d _).mp (matMulVec_mapsTo_finNonzero hM_ne hv)) (fun _ => rfl) d (intEuclidLocalGen d)).symm
  exact hstep1.trans (hstep2.trans (congrArg _ hMfix))

private lemma intExcision_open_bijective {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hExc : Uᶜ ⊆ interior A) (n : ℕ) :
    Function.Bijective (intTopRelHomologyMap (A := Subtype.val ⁻¹' A) (B := A)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) (fun _ h => h) n) :=
  (intTopRelHomology_excision_open hU hExc n).bijective

private lemma localDiffeo_exists_homotopy_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hf0 : f 0 = 0)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hfDeriv : HasFDerivAt f A.toContinuousLinearMap 0) :
    ∃ B : Set (EuclideanSpace ℝ (Fin d)), IsOpen B ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ B ∧ B ⊆ U ∧
      ∀ (t : unitInterval) (v : EuclideanSpace ℝ (Fin d)), v ∈ B → v ≠ 0 →
        (1 - (t : ℝ)) • A v + (t : ℝ) • f v ≠ 0 := by
  let c : ℝ := (1 / 2 : ℝ) * (‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hlo := hfDeriv.isLittleO.bound hc_pos; rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨ε₁, hε₁, hbound⟩ := hlo; obtain ⟨ε₂, hε₂, hballU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  refine ⟨Metric.ball 0 (min ε₁ ε₂), Metric.isOpen_ball, Metric.mem_ball_self (lt_min hε₁ hε₂),
    (Metric.ball_subset_ball (min_le_right _ _)).trans hballU, fun t v hvB hv_ne h0 => ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hA_low : (‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1)⁻¹ * ‖v‖ ≤ ‖A v‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ‖v‖ = ‖A.symm (A v)‖ := by rw [A.symm_apply_apply]
      _ ≤ ‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖A v‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1) * ‖A v‖ := by nlinarith [norm_nonneg (A v)]
  have hdiff : ‖f v - A v‖ ≤ c * ‖v‖ := by
    simpa [hf0, sub_zero] using hbound (lt_of_lt_of_le (Metric.mem_ball.mp hvB) (min_le_left _ _))
  have hEq : (1 - (t : ℝ)) • A v + (t : ℝ) • f v = A v + (t : ℝ) • (f v - A v) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hnorm : ‖(t : ℝ) • (f v - A v)‖ < ‖A v‖ := by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    have h1 : (t : ℝ) * ‖f v - A v‖ ≤ c * ‖v‖ := by nlinarith [t.2.2, norm_nonneg (f v - A v)]
    have h2 : c * ‖v‖ < (‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1)⁻¹ * ‖v‖ := by
      dsimp only [c]; nlinarith [inv_pos.mpr (show (0 : ℝ) < ‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1 by positivity)]
    linarith
  have hAeq : A v = -((t : ℝ) • (f v - A v)) := eq_neg_of_add_eq_zero_left (hEq.symm.trans h0)
  have hAnorm : ‖A v‖ = ‖(t : ℝ) • (f v - A v)‖ := (congrArg norm hAeq).trans (norm_neg _)
  linarith

/-- Any local homeomorphism `f : U → ℝ^d` fixing `0` whose Fréchet derivative `A` at `0` has
strictly positive real determinant preserves the normalized local homology generator at `0`. -/
theorem localDiffeo_posDet_fixes_localGen {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfCont : ContinuousOn f U) (hf0 : f 0 = 0) (hfnz : ∀ x ∈ U, x ≠ 0 → f x ≠ 0)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hfDeriv : HasFDerivAt f A.toContinuousLinearMap 0)
    (hdet : 0 < (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap.comp
      (A.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap))).det)
    (zU : IntTopRelHomology ↥U (Subtype.val ⁻¹' puncturedEuclid d) d)
    (hzU : intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (A := Subtype.val ⁻¹' puncturedEuclid d)
      (B := puncturedEuclid d) (fun _ h => h) d zU = intEuclidStdGen d) :
    intTopRelHomologyMap (⟨fun u : ↥U => f u.1, hfCont.comp_continuous continuous_subtype_val fun u => u.2⟩ : C(↥U, EuclideanSpace ℝ (Fin d)))
      (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d) (fun u hu => hfnz u.1 u.2 hu) d zU =
      intEuclidStdGen d := by
  obtain ⟨B, hB, h0B, hBU, hHnz⟩ := localDiffeo_exists_homotopy_open hU h0U f hf0 A hfDeriv
  let iBU : C(↥B, ↥U) := openIncl hBU
  let fU : C(↥U, EuclideanSpace ℝ (Fin d)) := ⟨fun u => f u.1, hfCont.comp_continuous continuous_subtype_val fun u => u.2⟩
  let fB : C(↥B, EuclideanSpace ℝ (Fin d)) := fU.comp iBU
  let AB : C(↥B, EuclideanSpace ℝ (Fin d)) := ⟨fun u => A u.1, A.continuous.comp continuous_subtype_val⟩
  obtain ⟨zB, hzB'⟩ := (intExcision_open_bijective hB (puncturedEuclid_excision h0B) d).2 (intEuclidStdGen d)
  have hExcComp : zU = intTopRelHomologyMap (A := Subtype.val ⁻¹' puncturedEuclid d) (B := Subtype.val ⁻¹' puncturedEuclid d)
      iBU (fun _ h => h) d zB :=
    (intExcision_open_bijective hU (puncturedEuclid_excision h0U) d).1 <| by
      rw [hzU, intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid d) (B := Subtype.val ⁻¹' puncturedEuclid d)
          (C := puncturedEuclid d) (f := iBU) (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := ⟨Subtype.val, continuous_subtype_val⟩)
          (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) d zB, hzB']
  have hstep1 : intTopRelHomologyMap fU (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
      (fun u hu => hfnz u.1 u.2 hu) d zU =
      intTopRelHomologyMap fB (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
        (fun u hu => hfnz u.1 (hBU u.2) hu) d zB :=
    (congrArg _ hExcComp).trans (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid d)
      (B := Subtype.val ⁻¹' puncturedEuclid d) (C := puncturedEuclid d) (f := iBU) (g := fU) (h := fB)
      (hf := fun _ h => h) (hg := fun u hu => hfnz u.1 u.2 hu) (hh := fun u hu => hfnz u.1 (hBU u.2) hu) (fun _ => rfl) d zB)
  let H : ContinuousMap.Homotopy AB fB :=
    { toFun := fun p => (1 - (p.1 : ℝ)) • A p.2.1 + (p.1 : ℝ) • f p.2.1
      continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (A.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul (fB.continuous.comp continuous_snd))
      map_zero_left := fun u => by simp [AB]
      map_one_left := fun u => by simp [fB, fU, iBU, openIncl] }
  have hstep2 : intTopRelHomologyMap fB (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
      (fun u hu => hfnz u.1 (hBU u.2) hu) d zB =
      intTopRelHomologyMap AB (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
        (fun u hu h => hu (A.injective (h.trans (map_zero A).symm))) d zB :=
    (congrArg (fun φ => φ zB) (intTopRelHomologyMap_eq_of_pairHomotopy (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
        (hf := fun u hu h => hu (A.injective (h.trans (map_zero A).symm)))
        (hg := fun u hu => hfnz u.1 (hBU u.2) hu) ⟨H, fun t u hu => hHnz t u.1 u.2 hu⟩ d)).symm
  have hstep3 : intTopRelHomologyMap AB (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
      (fun u hu h => hu (A.injective (h.trans (map_zero A).symm))) d zB =
      intTopRelHomologyMap ⟨A, A.continuous⟩ (A := puncturedEuclid d) (B := puncturedEuclid d)
        (fun v hv h => hv (A.injective (h.trans (map_zero A).symm))) d (intEuclidStdGen d) :=
    (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d) (C := puncturedEuclid d)
      (f := ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h)
      (g := ⟨A, A.continuous⟩) (hg := fun v hv h => hv (A.injective (h.trans (map_zero A).symm))) (h := AB)
      (hh := fun u hu h => hu (A.injective (h.trans (map_zero A).symm))) (fun _ => rfl) d zB).symm.trans (congrArg _ hzB')
  change intTopRelHomologyMap fU (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
      (fun u hu => hfnz u.1 u.2 hu) d zU = intEuclidStdGen d
  exact hstep1.trans (hstep2.trans (hstep3.trans (linearEquiv_posDet_fixes_localGen A hdet)))

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
