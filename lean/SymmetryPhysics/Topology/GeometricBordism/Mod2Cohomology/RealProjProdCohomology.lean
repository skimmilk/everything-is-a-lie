/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.HomologyModelBridge
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CohomologyRing
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjCohomology

/-!
# Mod-2 Cohomology Ring Bridge and Projective-Product Leray–Hirsch Injectivity

This module provides:
1. **Ring bridge (`topToRing`):** embeds `topCohomology X k` into `Mod2CohomologyRing (TopCat.of X)`
   compatibly with units, cup products, degree casts, and continuous-map pullbacks.
2. **Thom-shift cancellation (`rpProd_mul_gen_eq_zero_imp`):** on `ℝℙ^{M+1} × Y` for any compact
   space `Y`, if `α * pr₁^*(x_{M+1}) = 0`, then `(zeroIncl_M × id_Y)^*(α) = 0`.
3. **Leray–Hirsch linear independence (`rpProd_ring_linearIndependent`) and polynomial injectivity
   (`rpPi_mvPoly_eval_injective`):** the evaluation `MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2] H^*((ℝℙ^M)^k; 𝔽₂)`
   sending `X a ↦ pr_a^*(x_M)` is injective on all polynomials of individual variable degree `≤ M`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Set Function
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Embedding `topCohomology` into `Mod2CohomologyRing` -/

/-- Canonical embedding of `topCohomology X k` into degree `k` of `Mod2CohomologyRing (TopCat.of X)`. -/
def topToRing (X : Type) [TopologicalSpace X] (k : ℕ) :
    topCohomology X k →ₗ[ZMod 2] Mod2CohomologyRing (TopCat.of X) :=
  (DirectSum.lof (ZMod 2) ℕ (fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) k).comp
    (topCohomologyEquivSingular X k).toLinearMap

lemma topToRing_apply (X : Type) [TopologicalSpace X] (k : ℕ) (x : topCohomology X k) :
    topToRing X k x = DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) k
      (topCohomologyEquivSingular X k x) := rfl

lemma topToRing_injective (X : Type) [TopologicalSpace X] (k : ℕ) : Function.Injective (topToRing X k) :=
  fun _ _ h => (topCohomologyEquivSingular X k).injective
    (DirectSum.of_injective (β := fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) k h)

lemma topToRing_one (X : Type) [TopologicalSpace X] :
    topToRing X 0 (Mod2CapProduct.cohomologyOne (topSSet X)) = 1 := rfl

lemma topToRing_mul (X : Type) [TopologicalSpace X] {p q : ℕ}
    (x : topCohomology X p) (y : topCohomology X q) :
    topToRing X p x * topToRing X q y = topToRing X (p + q) (Mod2CapProduct.cup (topSSet X) x y) := by
  rw [topToRing_apply, topToRing_apply, topToRing_apply, of_mul_of, topCohomologyEquivSingular_cup]

lemma topToRing_cast (X : Type) [TopologicalSpace X] {m n : ℕ} (h : m = n) (x : topCohomology X m) :
    topToRing X n (topCohomologyCast h x) = topToRing X m x := by subst h; rfl

private lemma topCohomologyEquivSingular_eq_ssetBridge (X : Type) [TopologicalSpace X] (k : ℕ) :
    topCohomologyEquivSingular X k =
      (ssetCohomologyEquiv (topSSet X) k).trans (singularCohomologyEquiv (TopCat.of X) k) := by
  ext x; exact Quotient.inductionOn' x fun _ => rfl

lemma topToRing_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (y : topCohomology Y k) :
    pullbackAlgHom (TopCat.ofHom f) (topToRing Y k y) =
      topToRing X k (Mod2CapProduct.cohomologyMap (topSSetMap f) k y) := by
  rw [topToRing_apply, topToRing_apply, pullbackAlgHom_of]; congr 1
  rw [topCohomologyEquivSingular_eq_ssetBridge, topCohomologyEquivSingular_eq_ssetBridge,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, singularCohomologyEquiv_map]
  congr 1; exact Quotient.inductionOn' y fun _ => rfl

/-! ### 2. Thom-Shift Cancellation and Leray–Hirsch Injectivity on `ℝℙ^M × Y` -/

/-- Degree-1 ring generator `x_M ∈ Mod2CohomologyRing (TopCat.of (RealProjManifold M))`. -/
def rpRingGen (M : ℕ) : Mod2CohomologyRing (TopCat.of (RealProjManifold M)) :=
  topToRing (RealProjManifold M) 1 (rpGen M)

private lemma rpGen_succ_disk (M : ℕ) :
    let e := thomTautLineHomeomorphRealProj M
    let pInf := e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M))
    let uRel := (relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).symm (rpGen (M + 1))
    thomQuotRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1
      (topPairHomeomorphEquiv e (fun x => by simp only [Set.mem_singleton_iff, pInf]; exact e.injective.eq_iff.symm) 1 uRel) =
      diskSphereRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1
        (diskBundleRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1 (thomClass 1 (TautLineFiber M))) := by
  intro e pInf uRel
  have huRel_eq : uRel = (topPairHomeomorphEquiv e (fun x => by simp only [Set.mem_singleton_iff, pInf]; exact e.injective.eq_iff.symm) 1).symm
      ((thomSpaceRelCohomologyEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1).symm
        (thomCupEquiv 1 (TautLineFiber M) 0 (Mod2CapProduct.cohomologyOne (topSSet (RealProjManifold M))))) := by
    apply (relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).injective
    rw [LinearEquiv.apply_symm_apply, ← rpGenPow_one (M + 1), rpGenPow_succ_eq_shift M 0, rpGenPow_zero]; rfl
  rw [huRel_eq, LinearEquiv.apply_symm_apply]
  have hcup : thomCupEquiv 1 (TautLineFiber M) 0 (Mod2CapProduct.cohomologyOne (topSSet (RealProjManifold M))) =
      thomClass 1 (TautLineFiber M) := by
    change cupRelRight _ _ (Mod2CapProduct.cohomologyOne _) _ = _; rw [cupRelRight_one]; rfl
  rw [hcup]; exact (thomQuotRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1).apply_symm_apply _

private lemma rpZeroIncl_pullback_gen (M : ℕ) :
    Mod2CapProduct.cohomologyMap
      (topSSetMap (thomLineZeroIncl (TautLineFiber M) (thomTautLineHomeomorphRealProj M))) 1 (rpGen (M + 1)) =
      rpGen M := by
  let e := thomTautLineHomeomorphRealProj M
  let pInf := e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M))
  let uRel := (relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).symm (rpGen (M + 1))
  have habs := congrArg (relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M)))
    (subspaceSubcomplex _ (diskSphereSet _ (TautLineFiber M))) 1) (rpGen_succ_disk M)
  have hlhs : relToAbs _ _ 1 (thomQuotRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1
      (topPairHomeomorphEquiv e (fun x => by simp only [Set.mem_singleton_iff, pInf]; exact e.injective.eq_iff.symm) 1 uRel)) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨thomMk, continuous_thomMk⟩) 1
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) 1 (relToAbs _ _ 1 uRel)) := by
    rw [thomQuotRelEquiv_apply]
    refine (relToAbs_natural (topSSetMap ⟨thomMk, continuous_thomMk⟩)
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact thomMk_eq_basepoint_of_norm_eq_one _ (hσ ⟨t, rfl⟩)) 1 _).trans ?_
    congr 1; exact relToAbs_natural (topSSetMap ⟨e, e.continuous⟩)
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact congrArg e (Set.mem_singleton_iff.mp (hσ ⟨t, rfl⟩))) 1 uRel
  have hrhs : relToAbs _ _ 1 (diskSphereRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1
      (diskBundleRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1 (thomClass 1 (TautLineFiber M)))) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1
        (relToAbs _ _ 1 (thomClass 1 (TautLineFiber M))) := by
    rw [diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
    refine (relToAbs_natural (topSSetMap (ContinuousMap.id _))
      (fun n σ hσ => by
        rintro _ ⟨t, rfl⟩; intro hv
        have hp : ‖(((TopCat.of (DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M))).toSSetObjEquiv n σ) t).1.2‖ = 1 :=
          hσ ⟨t, rfl⟩
        have hv' : (((TopCat.of (DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M))).toSSetObjEquiv n σ) t).1.2 = 0 := hv
        rw [hv', norm_zero] at hp; exact zero_ne_one hp) 1 _).trans ?_
    rw [topCohomologyMap_id_t (fun _ => rfl)]
    exact relToAbs_natural (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩)
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩) 1 (thomClass 1 (TautLineFiber M))
  rw [hlhs, hrhs] at habs
  let dZero : C(RealProjManifold M, DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M)) :=
    ⟨fun b => ⟨zeroSection (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M) b, by show ‖(0 : TautLineFiber M b)‖ ≤ 1; simp⟩,
      (zeroSection _ _).continuous.subtype_mk (fun b => by show ‖(0 : TautLineFiber M b)‖ ≤ 1; simp)⟩
  have hpull := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap dZero) 1) habs
  rw [topCohomologyMap_comp_eq_t (h := ⟨fun b => thomMk (dZero b), continuous_thomMk.comp dZero.continuous⟩) (fun _ => rfl),
    topCohomologyMap_comp_eq_t (h := thomLineZeroIncl (TautLineFiber M) e) (fun _ => rfl),
    topCohomologyMap_comp_eq_t (h := zeroSection _ (TautLineFiber M)) (fun _ => rfl),
    ← bundleSWClass_top_eq_euler 1 (TautLineFiber M)] at hpull
  have hu_abs : relToAbs (topSSet (RealProjManifold (M + 1))) (subspaceSubcomplex _ {pInf}) 1 uRel = rpGen (M + 1) :=
    (relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).apply_symm_apply _
  rwa [hu_abs] at hpull

private lemma thomClass_pullback_eq {B₁ B₂ F : Type} [TopologicalSpace B₁] [CompactSpace B₁]
    [TopologicalSpace B₂] [CompactSpace B₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E₁ : B₁ → Type} [TopologicalSpace (Bundle.TotalSpace F E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F E₁] [VectorBundle ℝ F E₁]
    {E₂ : B₂ → Type} [TopologicalSpace (Bundle.TotalSpace F E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F E₂] [VectorBundle ℝ F E₂]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0)
    (f : C(B₁, B₂)) (φ : C(Bundle.TotalSpace F E₁, Bundle.TotalSpace F E₂))
    (hφ_nz : Set.MapsTo φ (nonzeroSet F E₁) (nonzeroSet F E₂))
    (hfib : ∀ b : B₁, ∃ e : E₁ b ≃ₜ E₂ (f b),
      (∀ v, φ (Bundle.TotalSpace.mk' F b v) = Bundle.TotalSpace.mk' F (f b) (e v)) ∧ (∀ v, v ≠ 0 ↔ e v ≠ 0)) :
    topRelCohomologyMap φ hφ_nz r (thomClassGen (E := E₂) eF h0) = thomClassGen (E := E₁) eF h0 := by
  refine thomClassGen_unique eF h0 _ fun b => ?_
  rcases hfib b with ⟨e, he, h0e⟩
  have hcomp : fiberRestrict E₁ b (topRelCohomologyMap φ hφ_nz r (thomClassGen (E := E₂) eF h0)) =
      topPairHomeomorphEquiv e h0e r (fiberRestrict E₂ (f b) (thomClassGen (E := E₂) eF h0)) :=
    (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (h := (fiberIncl F E₂ (f b)).comp ⟨e, e.continuous⟩)
        (hh := fun v hv => (h0e v).mp hv) (fun v => he v) r _).trans
      (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (hf := fun v hv => (h0e v).mp hv) (fun _ => rfl) r _).symm
  rw [hcomp]; intro h0'
  exact thomClassGen_fiber_ne_zero eF h0 (f b) ((topPairHomeomorphEquiv e h0e r).injective (h0'.trans (map_zero _).symm))

private lemma diskBundleSphere_natural {B₁ B₂ F : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E₁ : B₁ → Type} [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedSpace ℝ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace F E₁)] [FiberBundle F E₁] [VectorBundle ℝ F E₁]
    {E₂ : B₂ → Type} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace F E₂)] [FiberBundle F E₂] [VectorBundle ℝ F E₂]
    (hnorm₁ : Continuous (fun p : Bundle.TotalSpace F E₁ => ‖p.2‖))
    (hnorm₂ : Continuous (fun p : Bundle.TotalSpace F E₂ => ‖p.2‖))
    (φ : C(Bundle.TotalSpace F E₁, Bundle.TotalSpace F E₂))
    (hφ_nz : Set.MapsTo φ (nonzeroSet F E₁) (nonzeroSet F E₂))
    (φD : C(DiskBundle F E₁, DiskBundle F E₂)) (hφD : ∀ d, (φD d).1 = φ d.1)
    (hφD_sph : Set.MapsTo φD (diskSphereSet F E₁) (diskSphereSet F E₂))
    (m : ℕ) (u : topRelCohomology (Bundle.TotalSpace F E₂) (nonzeroSet F E₂) m) :
    topRelCohomologyMap φD hφD_sph m (diskSphereRelEquiv E₂ hnorm₂ m (diskBundleRelEquiv E₂ hnorm₂ m u)) =
      diskSphereRelEquiv E₁ hnorm₁ m (diskBundleRelEquiv E₁ hnorm₁ m (topRelCohomologyMap φ hφ_nz m u)) := by
  have h1 : ∀ d : DiskBundle F E₁, d ∈ diskSphereSet F E₁ → d.1.2 ≠ 0 := fun d hd hv => by
    change ‖d.1.2‖ = 1 at hd; rw [hv, norm_zero] at hd; exact zero_ne_one hd
  have hm_id1 : Set.MapsTo (ContinuousMap.id (DiskBundle F E₁)) (diskSphereSet F E₁) (diskNonzeroSet F E₁) := h1
  have hm_val1 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(DiskBundle F E₁, _)) (diskSphereSet F E₁) (nonzeroSet F E₁) := h1
  have hm_comp : Set.MapsTo (φ.comp ⟨Subtype.val, continuous_subtype_val⟩) (diskSphereSet F E₁) (nonzeroSet F E₂) := fun d hd => hφ_nz (h1 d hd)
  have hm_φD_nz : Set.MapsTo φD (diskSphereSet F E₁) (diskNonzeroSet F E₂) := fun d hd => by
    change (φD d).1.2 ≠ 0; rw [hφD d]; exact hφ_nz (h1 d hd)
  rw [diskSphereRelEquiv_apply, diskBundleRelEquiv_apply, diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
  refine (topRelCohomologyMap_comp_eq_t (h := φD) (hh := hm_φD_nz) (fun _ => rfl) m _).trans
    ((topRelCohomologyMap_comp_eq_t (h := φ.comp ⟨Subtype.val, continuous_subtype_val⟩) (hh := hm_comp) (fun d => hφD d) m u).trans
      ((topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id _) (g := ⟨Subtype.val, continuous_subtype_val⟩)
          (h := ⟨Subtype.val, continuous_subtype_val⟩) (hf := hm_id1) (hg := fun _ h => h) (hh := hm_val1) (fun _ => rfl) m _).trans
        (topRelCohomologyMap_comp_eq_t (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := φ)
          (h := φ.comp ⟨Subtype.val, continuous_subtype_val⟩) (hf := hm_val1) (hg := hφ_nz) (hh := hm_comp) (fun _ => rfl) m u)).symm)

private lemma diskBundleSphere_cupRelRight {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (k r : ℕ) (a : topCohomology B k) (u : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r) :
    diskSphereRelEquiv E hnorm (k + r) (diskBundleRelEquiv E hnorm (k + r)
      (cupRelRight (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) k a) u)) =
    cupRelRight (topSSet (DiskBundle F E)) (subspaceSubcomplex _ (diskSphereSet F E))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun d : DiskBundle F E => d.1.1,
        (FiberBundle.continuous_proj F E).comp continuous_subtype_val⟩) k a)
      (diskSphereRelEquiv E hnorm r (diskBundleRelEquiv E hnorm r u)) := by
  have h1 : ∀ d : DiskBundle F E, d ∈ diskSphereSet F E → d.1.2 ≠ 0 := fun d hd hv => by
    change ‖d.1.2‖ = 1 at hd; rw [hv, norm_zero] at hd; exact zero_ne_one hd
  rw [diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
  have hsub := topRelCohomologyMap_cupRelRight
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(DiskBundle F E, Bundle.TotalSpace F E)))
    (hAB := fun _ (hp : _ ∈ diskNonzeroSet F E) => hp)
    (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) k a) u
  have hid := topRelCohomologyMap_cupRelRight (f := ContinuousMap.id (DiskBundle F E))
    (hAB := fun d (hd : d ∈ diskSphereSet F E) => h1 d hd)
    (Mod2CapProduct.cohomologyMap (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(DiskBundle F E, _))) k
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) k a))
    (topRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(DiskBundle F E, _)) (fun _ hp => hp) r u)
  refine (congrArg (topRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) (fun d hd => h1 d hd) (k + r)) hsub).trans (hid.trans ?_)
  rw [topCohomologyMap_id_t (fun _ => rfl),
    topCohomologyMap_comp_eq_t (h := ⟨fun d : DiskBundle F E => d.1.1,
      (FiberBundle.continuous_proj F E).comp continuous_subtype_val⟩) (fun _ => rfl)]
  rfl

private def prodFstGrMap (Y : Type) [TopologicalSpace Y] (M : ℕ) :
    C(RealProjManifold M × Y, Grassmannian 1 (M + 1)) :=
  ⟨fun p => realProjHomeomorphGrassmannian M p.1,
    (realProjHomeomorphGrassmannian M).continuous.comp continuous_fst⟩

private abbrev rpProdE (Y : Type) [TopologicalSpace Y] (M : ℕ) : RealProjManifold M × Y → Type :=
  Bundle.Pullback (prodFstGrMap Y M) (TautFiber 1 (M + 1))

local instance instNormedAddCommGroupRpProdE {Y : Type} [TopologicalSpace Y] (M : ℕ)
    (p : RealProjManifold M × Y) : NormedAddCommGroup (rpProdE Y M p) :=
  inferInstanceAs (NormedAddCommGroup (TautFiber 1 (M + 1) (prodFstGrMap Y M p)))

local instance instNormedSpaceRpProdE {Y : Type} [TopologicalSpace Y] (M : ℕ)
    (p : RealProjManifold M × Y) : NormedSpace ℝ (rpProdE Y M p) :=
  inferInstanceAs (NormedSpace ℝ (TautFiber 1 (M + 1) (prodFstGrMap Y M p)))

private lemma relToAbs_prod_point_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p₀ : X) (k : ℕ) :
    Function.Injective (relToAbs (topSSet (X × Y)) (subspaceSubcomplex (X × Y) ({p₀} ×ˢ Set.univ)) (k + 1)) := by
  let A : Set (X × Y) := {p₀} ×ˢ Set.univ
  let rA : C(X × Y, X × Y) := ⟨fun q => (p₀, q.2), continuous_const.prodMk continuous_snd⟩
  let rSub : topSSet (X × Y) ⟶ ((subspaceSubcomplex _ A : (topSSet _).Subcomplex) : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun σ => ⟨(topSSetMap rA).app m σ, by rintro _ ⟨_, rfl⟩; exact ⟨rfl, trivial⟩⟩
      naturality := fun _ _ g => by ext σ; apply Subtype.ext; exact ConcreteCategory.congr_hom ((topSSetMap rA).naturality g) σ }
  have hsurj : Function.Surjective (Mod2CapProduct.cohomologyMap (subspaceSubcomplex _ A).ι k) := fun y => by
    refine ⟨Mod2CapProduct.cohomologyMap rSub k y, Quotient.inductionOn' y fun β => ?_⟩
    refine congrArg (cohomologyMk _ k) (Subtype.ext (funext fun ⟨σ, hσ⟩ => congrArg β.1 (Subtype.ext ?_)))
    apply ((TopCat.of (X × Y)).toSSetObjEquiv _).injective
    refine ContinuousMap.ext fun t => Prod.ext (Set.mem_singleton_iff.mp (hσ ⟨t, rfl⟩).1).symm rfl
  rw [← LinearMap.ker_eq_bot, ← pairLES_exact_at_rel, LinearMap.range_eq_bot]
  exact LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := hsurj y
    exact LinearMap.mem_ker.mp ((pairLES_exact_at_sub (topSSet _) (subspaceSubcomplex _ A) k) ▸ ⟨x, rfl⟩)

private lemma rpProd_ring_mul_eq_zero_cup {Y : Type} [TopologicalSpace Y] (M k : ℕ)
    (α : Mod2CohomologyRing (TopCat.of (RealProjManifold (M + 1) × Y)))
    (hα : α * pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen (M + 1)) = 0) :
    Mod2CapProduct.cup (topSSet (RealProjManifold (M + 1) × Y))
      ((topCohomologyEquivSingular _ k).symm (α k))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 1 (rpGen (M + 1))) = 0 := by
  let pr1 : C(RealProjManifold (M + 1) × Y, RealProjManifold (M + 1)) := ⟨Prod.fst, continuous_fst⟩
  have hmul_k : ∀ z : Mod2CohomologyRing (TopCat.of (RealProjManifold (M + 1) × Y)),
      (z * pullbackAlgHom (TopCat.ofHom pr1) (rpRingGen (M + 1)) :
        Mod2CohomologyRing (TopCat.of (RealProjManifold (M + 1) × Y))) (k + 1) =
        SingularCohomology.cup (z k) (((mod2SingularCohomology 1).map (TopCat.ofHom pr1).op)
          (topCohomologyEquivSingular _ 1 (rpGen (M + 1)))) := by
    intro z; refine DirectSum.induction_on z
      (by simp [SingularCohomology.cup]) (fun n x => ?_) (fun u v hu hv => by
        rw [add_mul, DirectSum.add_apply, DirectSum.add_apply, hu, hv]
        simp only [SingularCohomology.cup, map_add, LinearMap.add_apply])
    rw [rpRingGen, topToRing_apply, pullbackAlgHom_of, of_mul_of]; by_cases hnk : n = k
    · subst hnk; simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk),
        DirectSum.of_eq_of_ne _ _ _ (show k + 1 ≠ n + 1 by omega), SingularCohomology.cup]
  have hk1 := congrArg (fun r => r (k + 1)) hα
  rw [hmul_k α, DirectSum.zero_apply] at hk1
  apply (topCohomologyEquivSingular _ (k + 1)).injective
  rw [map_zero, topCohomologyEquivSingular_cup, LinearEquiv.apply_symm_apply]
  have hp := congrArg (fun r => r 1) (topToRing_pullback pr1 1 (rpGen (M + 1)))
  rw [topToRing_apply, topToRing_apply, pullbackAlgHom_of, DirectSum.of_eq_same, DirectSum.of_eq_same] at hp
  rw [← hp]; exact hk1

private def rpProdLiftTot (Y : Type) [TopologicalSpace Y] (M : ℕ) :
    C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M)) :=
  ⟨fun p => Bundle.TotalSpace.mk p.1.1 p.2, by
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (M + 1))
      (realProjHomeomorphGrassmannian M)).continuous_iff]
    exact (continuous_fst.comp (Pullback.continuous_proj _ _ _)).prodMk (Pullback.continuous_lift _ _ _)⟩

private def rpProdLiftD (Y : Type) [TopologicalSpace Y] (M : ℕ) :
    C(DiskBundle (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M),
      DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M)) :=
  ⟨fun d => ⟨rpProdLiftTot Y M d.1, d.2⟩,
    ((rpProdLiftTot Y M).continuous.comp continuous_subtype_val).subtype_mk (fun d => d.2)⟩

private def rpProdQY (Y : Type) [TopologicalSpace Y] (M : ℕ) :
    C(DiskBundle (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M), RealProjManifold (M + 1) × Y) :=
  ⟨fun d => (thomTautLineHomeomorphRealProj M (thomMk (rpProdLiftD Y M d)), d.1.1.2),
    ((thomTautLineHomeomorphRealProj M).continuous.comp (continuous_thomMk.comp (rpProdLiftD Y M).continuous)).prodMk
      (continuous_snd.comp ((FiberBundle.continuous_proj _ (rpProdE Y M)).comp continuous_subtype_val))⟩

private lemma rpProd_uRel_pull {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (M : ℕ) :
    let e := thomTautLineHomeomorphRealProj M
    let pInf := e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M))
    let A : Set (RealProjManifold (M + 1) × Y) := {pInf} ×ˢ Set.univ
    let uRelY : topRelCohomology (RealProjManifold (M + 1) × Y) A 1 :=
      topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) 1
        ((relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).symm (rpGen (M + 1)))
    let hqY : Set.MapsTo (rpProdQY Y M) (diskSphereSet (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M)) A :=
      fun d hd => ⟨congrArg e (thomMk_eq_basepoint_of_norm_eq_one (rpProdLiftD Y M d) hd), trivial⟩
    let hnormE : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M) => ‖p.2‖) :=
      continuous_pullback_norm (prodFstGrMap Y M) (continuous_tautFiber_norm 1 (M + 1))
    topRelCohomologyMap (rpProdQY Y M) hqY 1 uRelY =
      diskSphereRelEquiv (rpProdE Y M) hnormE 1 (diskBundleRelEquiv (rpProdE Y M) hnormE 1 (thomClass 1 (rpProdE Y M))) := by
  intro e pInf A uRelY hqY hnormE
  let uRel0 := (relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).symm (rpGen (M + 1))
  have hU_pull : topRelCohomologyMap (rpProdLiftTot Y M) (fun _ hp => hp) 1 (thomClass 1 (TautLineFiber M)) =
      thomClass 1 (rpProdE Y M) :=
    thomClass_pullback_eq (eucEquivFin 1) (eucEquivFin_nonzero 1) ⟨Prod.fst, continuous_fst⟩
      (rpProdLiftTot Y M) (fun _ hp => hp) (fun _ => ⟨Homeomorph.refl _, fun _ => rfl, fun _ => Iff.rfl⟩)
  have hm1 : Set.MapsTo ((ContinuousMap.mk e e.continuous).comp ((ContinuousMap.mk thomMk continuous_thomMk).comp (rpProdLiftD Y M)))
      (diskSphereSet _ (rpProdE Y M)) {pInf} := fun d hd => congrArg e (thomMk_eq_basepoint_of_norm_eq_one (rpProdLiftD Y M d) hd)
  have hm2 : Set.MapsTo ((ContinuousMap.mk thomMk continuous_thomMk).comp (rpProdLiftD Y M))
      (diskSphereSet _ (rpProdE Y M)) {thomBasepoint _ _} := fun d hd => thomMk_eq_basepoint_of_norm_eq_one (rpProdLiftD Y M d) hd
  have hm3 : Set.MapsTo (⟨e, e.continuous⟩ : C(ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M), RealProjManifold (M + 1)))
      {thomBasepoint _ _} {pInf} := fun x hx => congrArg e (Set.mem_singleton_iff.mp hx)
  have h1 : topRelCohomologyMap (rpProdQY Y M) hqY 1 uRelY =
      topRelCohomologyMap (rpProdLiftD Y M) (fun _ hd => hd) 1
        (thomQuotRelEquiv (TautLineFiber M) (continuous_tautLineFiber_norm M) 1
          (topPairHomeomorphEquiv e (fun x => by simp only [Set.mem_singleton_iff, pInf]; exact e.injective.eq_iff.symm) 1 uRel0)) := by
    have he_eq : topPairHomeomorphEquiv e
          (fun x => by simp only [Set.mem_singleton_iff, pInf]; exact e.injective.eq_iff.symm) 1 uRel0 =
        topRelCohomologyMap ⟨e, e.continuous⟩ hm3 1 uRel0 := rfl
    rw [thomQuotRelEquiv_apply, he_eq]
    refine (topRelCohomologyMap_comp_eq_t (hh := hm1) (fun _ => rfl) 1 uRel0).trans ?_
    rw [← topRelCohomologyMap_comp_eq_t (f := (ContinuousMap.mk thomMk continuous_thomMk).comp (rpProdLiftD Y M))
        (g := ⟨e, e.continuous⟩) (hf := hm2) (hg := hm3) (hh := hm1) (fun _ => rfl) 1 uRel0]
    exact (topRelCohomologyMap_comp_eq_t (f := rpProdLiftD Y M) (g := ⟨thomMk, continuous_thomMk⟩)
      (hf := fun _ hd => hd) (hg := fun p hp => thomMk_eq_basepoint_of_norm_eq_one p hp) (hh := hm2)
      (fun _ => rfl) 1 (topRelCohomologyMap ⟨e, e.continuous⟩ hm3 1 uRel0)).symm
  rw [h1, rpGen_succ_disk M]
  exact (diskBundleSphere_natural hnormE (continuous_tautLineFiber_norm M) (rpProdLiftTot Y M)
    (fun _ hp => hp) (rpProdLiftD Y M) (fun _ => rfl) (fun _ hd => hd) 1 (thomClass 1 (TautLineFiber M))).trans
    (congrArg (fun x => diskSphereRelEquiv (rpProdE Y M) hnormE 1 (diskBundleRelEquiv (rpProdE Y M) hnormE 1 x)) hU_pull)

/-- Key Thom-shift cancellation lemma on `ℝℙ^{M+1} × Y`: if `α * pr₁^*(x_{M+1}) = 0`, then
`(zeroIncl_M × id_Y)^*(α) = 0`. -/
private lemma rpProd_mul_gen_eq_zero_imp {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (M : ℕ)
    (α : Mod2CohomologyRing (TopCat.of (RealProjManifold (M + 1) × Y)))
    (hα : α * pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen (M + 1)) = 0) :
    pullbackAlgHom (TopCat.ofHom ⟨fun q : RealProjManifold M × Y =>
      (thomLineZeroIncl (TautLineFiber M) (thomTautLineHomeomorphRealProj M) q.1, q.2),
      ((thomLineZeroIncl _ _).continuous.comp continuous_fst).prodMk continuous_snd⟩) α = 0 := by
  let e := thomTautLineHomeomorphRealProj M
  let pInf := e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M))
  let ιM : C(RealProjManifold M × Y, RealProjManifold (M + 1) × Y) :=
    ⟨fun q => (thomLineZeroIncl (TautLineFiber M) e q.1, q.2),
      ((thomLineZeroIncl _ _).continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hnormE : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M) => ‖p.2‖) :=
    continuous_pullback_norm (prodFstGrMap Y M) (continuous_tautFiber_norm 1 (M + 1))
  ext k; change (pullbackAlgHom (TopCat.ofHom ιM) α) k = 0
  let a : topCohomology (RealProjManifold (M + 1) × Y) k := (topCohomologyEquivSingular _ k).symm (α k)
  have hcomp_eq : (pullbackAlgHom (TopCat.ofHom ιM) α) k =
      topCohomologyEquivSingular _ k (Mod2CapProduct.cohomologyMap (topSSetMap ιM) k a) := by
    have h1 : ∀ z : Mod2CohomologyRing (TopCat.of (RealProjManifold (M + 1) × Y)),
        (pullbackAlgHom (TopCat.ofHom ιM) z) k = ((mod2SingularCohomology k).map (TopCat.ofHom ιM).op) (z k) := fun z =>
      DirectSum.induction_on z (by simp) (fun n x => by
        rw [pullbackAlgHom_of]; by_cases hnk : n = k
        · subst hnk; simp [DirectSum.of_eq_same]
        · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)]) (fun u v hu hv => by simp [map_add, hu, hv])
    rw [h1 α]
    have h2 := congrArg (fun r => r k) (topToRing_pullback ιM k a)
    rw [topToRing_apply, topToRing_apply, pullbackAlgHom_of, DirectSum.of_eq_same, DirectSum.of_eq_same,
      LinearEquiv.apply_symm_apply] at h2; exact h2
  rw [hcomp_eq]; suffices ha0 : Mod2CapProduct.cohomologyMap (topSSetMap ιM) k a = 0 by rw [ha0, map_zero]
  let A : Set (RealProjManifold (M + 1) × Y) := {pInf} ×ˢ Set.univ
  let uRel0 := (relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).symm (rpGen (M + 1))
  let uRelY : topRelCohomology (RealProjManifold (M + 1) × Y) A 1 :=
    topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) 1 uRel0
  have hz0 : cupRelRight (topSSet (RealProjManifold (M + 1) × Y)) (subspaceSubcomplex _ A) a uRelY = 0 :=
    relToAbs_prod_point_injective pInf k <| by
      rw [map_zero, relToAbs_cupRelRight]
      have huY : relToAbs (topSSet (RealProjManifold (M + 1) × Y)) (subspaceSubcomplex _ A) 1 uRelY =
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 1 (rpGen (M + 1)) :=
        (relToAbs_natural (topSSetMap ⟨Prod.fst, continuous_fst⟩)
          (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact (hσ ⟨t, rfl⟩).1) 1 uRel0).trans
          (congrArg _ ((relToAbsPointEquiv (RealProjManifold (M + 1)) pInf 0).apply_symm_apply _))
      rw [huY]; exact rpProd_ring_mul_eq_zero_cup M k α hα
  have hqY : Set.MapsTo (rpProdQY Y M) (diskSphereSet (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M)) A := fun d hd =>
    ⟨congrArg e (thomMk_eq_basepoint_of_norm_eq_one (rpProdLiftD Y M d) hd), trivial⟩
  have hpull0 : topRelCohomologyMap (rpProdQY Y M) hqY (k + 1)
      (cupRelRight (topSSet _) (subspaceSubcomplex _ A) a uRelY) = 0 := by rw [hz0, map_zero]
  rw [topRelCohomologyMap_cupRelRight] at hpull0
  let pD : C(DiskBundle (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M), RealProjManifold M × Y) :=
    ⟨fun d => d.1.1, (FiberBundle.continuous_proj _ (rpProdE Y M)).comp continuous_subtype_val⟩
  have hbound : ∀ sd : unitInterval × DiskBundle (EuclideanSpace ℝ (Fin 1)) (rpProdE Y M),
      ‖(Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2)).2‖ ≤ 1 := fun sd => by
    change ‖(1 - (sd.1 : ℝ)) • sd.2.1.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr sd.1.2.2)]
    nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2, norm_nonneg sd.2.1.2]
  have hH : ContinuousMap.Homotopy (rpProdQY Y M) (ιM.comp pD) :=
    { toFun := fun sd => rpProdQY Y M ⟨Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2), hbound sd⟩
      continuous_toFun := (rpProdQY Y M).continuous.comp ((continuous_bundle_smul (rpProdE Y M)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk hbound)
      map_zero_left := fun ⟨⟨_, _⟩, _⟩ => congrArg (rpProdQY Y M) (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
      map_one_left := fun ⟨⟨b, v⟩, _⟩ => by
        have h0 : (1 - (1 : ℝ)) • v = (0 : rpProdE Y M b) := by rw [sub_self, zero_smul]
        exact Prod.ext (congrArg (fun d => e (thomMk d)) (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq h0)))) rfl }
  rw [rpProd_uRel_pull M, topCohomologyMap_eq_of_homotopy hH k] at hpull0
  have hdcup : diskSphereRelEquiv (rpProdE Y M) hnormE (k + 1) (diskBundleRelEquiv (rpProdE Y M) hnormE (k + 1)
        (thomCupEquiv 1 (rpProdE Y M) k (Mod2CapProduct.cohomologyMap (topSSetMap ιM) k a))) = 0 :=
    (diskBundleSphere_cupRelRight (rpProdE Y M) hnormE k 1
      (Mod2CapProduct.cohomologyMap (topSSetMap ιM) k a) (thomClass 1 (rpProdE Y M))).trans
      ((congrArg (fun x => cupRelRight (topSSet _) (subspaceSubcomplex _ (diskSphereSet _ (rpProdE Y M))) x
        (diskSphereRelEquiv (rpProdE Y M) hnormE 1 (diskBundleRelEquiv (rpProdE Y M) hnormE 1 (thomClass 1 (rpProdE Y M)))))
        (topCohomologyMap_comp_eq_t (f := pD) (g := ιM) (h := ιM.comp pD) (fun _ => rfl) k a)).trans hpull0)
  exact (thomCupEquiv 1 (rpProdE Y M) k).injective ((diskBundleRelEquiv (rpProdE Y M) hnormE (k + 1)).injective
    ((diskSphereRelEquiv (rpProdE Y M) hnormE (k + 1)).injective
      (hdcup.trans (by rw [map_zero, map_zero, map_zero]))))

/-- **Leray–Hirsch linear independence on `ℝℙ^M × Y`:** powers `1, x_M, …, x_M^M` pulled back from
`ℝℙ^M` are linearly independent over `H^*(Y; 𝔽₂)` for every compact space `Y`. -/
theorem rpProd_ring_linearIndependent {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (M : ℕ)
    (c : Fin (M + 1) → Mod2CohomologyRing (TopCat.of Y))
    (h : ∑ j : Fin (M + 1),
      pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen M) ^ j.val *
      pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (c j) = 0) :
    ∀ j : Fin (M + 1), c j = 0 := by
  induction M with
  | zero =>
    intro j; fin_cases j
    let s : C(Y, RealProjManifold 0 × Y) := ⟨fun y => (rpBasepoint 0, y), continuous_const.prodMk continuous_id⟩
    have h0 := congrArg (pullbackAlgHom (TopCat.ofHom s)) h
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, map_zero, ← AlgHom.comp_apply, ← pullbackAlgHom_comp] at h0
    have hcomp : TopCat.ofHom s ≫ TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ = 𝟙 (TopCat.of Y) := rfl
    rwa [hcomp, pullbackAlgHom_id, AlgHom.id_apply] at h0
  | succ M ih =>
    let s : C(Y, RealProjManifold (M + 1) × Y) := ⟨fun y => (rpBasepoint (M + 1), y), continuous_const.prodMk continuous_id⟩
    have hs_gen : pullbackAlgHom (TopCat.ofHom s)
        (pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen (M + 1))) = 0 := by
      rw [← AlgHom.comp_apply, ← pullbackAlgHom_comp]
      let p1 : C(Y, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
      let p2 : C(PUnit.{1}, RealProjManifold (M + 1)) := ⟨fun _ => rpBasepoint (M + 1), continuous_const⟩
      have hfac : TopCat.ofHom s ≫ TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ = TopCat.ofHom p1 ≫ TopCat.ofHom p2 := rfl
      rw [hfac, pullbackAlgHom_comp, AlgHom.comp_apply, rpRingGen, topToRing_pullback]
      have hsub := punit_cohomology_pos_subsingleton 0
      rw [@Subsingleton.elim _ hsub (Mod2CapProduct.cohomologyMap (topSSetMap p2) 1 (rpGen (M + 1))) 0, map_zero, map_zero]
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (pullbackAlgHom (TopCat.ofHom s)) h
      rw [Fin.sum_univ_succ, map_add, map_sum, map_zero, Fin.val_zero, pow_zero, one_mul, ← AlgHom.comp_apply, ← pullbackAlgHom_comp,
        show TopCat.ofHom s ≫ TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ = 𝟙 (TopCat.of Y) from rfl,
        pullbackAlgHom_id, AlgHom.id_apply, Finset.sum_eq_zero fun i _ => by
          rw [map_mul, map_pow, hs_gen, Fin.val_succ, zero_pow (Nat.succ_ne_zero _), zero_mul], add_zero] at h0
      exact h0
    let α := ∑ i : Fin (M + 1),
      pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen (M + 1)) ^ i.val *
      pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (c i.succ)
    have hα : α * pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen (M + 1)) = 0 := by
      rw [Fin.sum_univ_succ, hc0, map_zero, mul_zero, zero_add] at h
      rw [← h, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [show i.succ.val = i.val + 1 from rfl, pow_succ]; ring
    have hι := rpProd_mul_gen_eq_zero_imp M α hα
    let ιM : C(RealProjManifold M × Y, RealProjManifold (M + 1) × Y) :=
      ⟨fun q => (thomLineZeroIncl (TautLineFiber M) (thomTautLineHomeomorphRealProj M) q.1, q.2),
        ((thomLineZeroIncl _ _).continuous.comp continuous_fst).prodMk continuous_snd⟩
    have hι_gen : pullbackAlgHom (TopCat.ofHom ιM)
        (pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen (M + 1))) =
        pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen M) := by
      rw [← AlgHom.comp_apply, ← pullbackAlgHom_comp,
        show TopCat.ofHom ιM ≫ TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ =
          TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ ≫ TopCat.ofHom (thomLineZeroIncl (TautLineFiber M) (thomTautLineHomeomorphRealProj M)) from rfl,
        pullbackAlgHom_comp, AlgHom.comp_apply, rpRingGen, topToRing_pullback, rpZeroIncl_pullback_gen]; rfl
    have hι_snd : ∀ y, pullbackAlgHom (TopCat.ofHom ιM) (pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) y) =
        pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) y := fun _ => by rw [← AlgHom.comp_apply, ← pullbackAlgHom_comp]; rfl
    have hM : ∑ i : Fin (M + 1),
        pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen M) ^ i.val *
        pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (c i.succ) = 0 := by
      rw [map_sum] at hι; exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, hι_gen, hι_snd]).symm.trans hι
    intro j; exact Fin.cases hc0 (fun i => ih (fun i => c i.succ) hM i) j

/-! ### 3. Polynomial Evaluation Injectivity on `(ℝℙ^M)^k` -/

/-- Polynomial evaluation `MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2] H^*((ℝℙ^M)^k; 𝔽₂)` sending
`X a ↦ pr_a^*(x_M)`. -/
def evalRP (k M : ℕ) :
    MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of (Fin k → RealProjManifold M)) :=
  MvPolynomial.aeval fun a : Fin k =>
    pullbackAlgHom (TopCat.ofHom ⟨fun p : Fin k → RealProjManifold M => p a, continuous_apply a⟩) (rpRingGen M)

/-- **Injectivity on bounded-degree polynomials over `(ℝℙ^M)^k`:** if every monomial in `Q` has
degree `≤ M` in each variable and `evalRP k M Q = 0`, then `Q = 0`. -/
theorem rpPi_mvPoly_eval_injective (k M : ℕ) (Q : MvPolynomial (Fin k) (ZMod 2))
    (hdeg : ∀ m ∈ Q.support, ∀ a : Fin k, m a ≤ M) (hQ : evalRP k M Q = 0) : Q = 0 := by
  induction k with
  | zero =>
    have hQeq : Q = MvPolynomial.C (MvPolynomial.coeff 0 Q) := by
      ext m; rw [MvPolynomial.coeff_C, show m = 0 from Finsupp.ext fun a => Fin.elim0 a, if_pos rfl]
    rw [hQeq, evalRP, MvPolynomial.aeval_C] at hQ
    have h1 : (1 : Mod2CohomologyRing (TopCat.of (Fin 0 → RealProjManifold M))) ≠ 0 := fun h10 => by
      have h0 := congrArg (fun r => (topCohomologyEquivSingular _ 0).symm (r 0)) h10
      rw [← topToRing_one, topToRing_apply, DirectSum.of_eq_same, DirectSum.zero_apply, map_zero,
        LinearEquiv.symm_apply_apply] at h0
      exact one_ne_zero (congrFun (congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0))
        (((TopCat.of (Fin 0 → RealProjManifold M)).toSSetObjEquiv (op ⦋0⦌)).symm
          ⟨fun _ => fun a => Fin.elim0 a, continuous_const⟩))
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (MvPolynomial.coeff 0 Q) with h0 | h1'
    · rw [hQeq, h0, map_zero]
    · rw [h1', map_one] at hQ; exact absurd hQ h1
  | succ k ih =>
    let consExp (j : ℕ) (d : Fin k →₀ ℕ) : Fin (k + 1) →₀ ℕ := Finsupp.single 0 j + d.mapDomain Fin.succ
    have hcons_zero : ∀ j d, consExp j d 0 = j := fun j d => by simp [consExp, Finsupp.mapDomain_of_notMem_range]
    have hcons_succ : ∀ j d (i : Fin k), consExp j d i.succ = d i := fun j d i => by
      simp [consExp, Finsupp.mapDomain_apply (Fin.succ_injective k)]
    let tailExp (m : Fin (k + 1) →₀ ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.succ
    have hcons_tail : ∀ m, consExp (m 0) (tailExp m) = m := fun m => Finsupp.ext fun i =>
      Fin.cases (hcons_zero _ _) (fun a => hcons_succ _ _ a) i
    let Qj (j : Fin (M + 1)) : MvPolynomial (Fin k) (ZMod 2) :=
      ∑ d ∈ Q.support.image tailExp, MvPolynomial.monomial d (MvPolynomial.coeff (consExp j.val d) Q)
    have hQj_coeff : ∀ j d, MvPolynomial.coeff d (Qj j) = MvPolynomial.coeff (consExp j.val d) Q := fun j d => by
      simp only [Qj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hd : d ∈ Q.support.image tailExp
      · rw [Finset.sum_eq_single d (fun _ _ hbd => if_neg hbd) (fun h => absurd hd h)]; simp
      · rw [Finset.sum_eq_zero (fun b hb => if_neg (by rintro rfl; exact hd hb))]
        symm; by_contra hc
        exact hd (Finset.mem_image.mpr ⟨consExp j.val d, MvPolynomial.mem_support_iff.mpr hc,
          Finsupp.ext fun i => hcons_succ _ _ i⟩)
    have hQ_decomp : Q = ∑ j : Fin (M + 1), MvPolynomial.X (0 : Fin (k + 1)) ^ j.val * MvPolynomial.rename Fin.succ (Qj j) := by
      ext m; rw [MvPolynomial.coeff_sum]
      have hterm : ∀ j : Fin (M + 1),
          MvPolynomial.coeff m (MvPolynomial.X (0 : Fin (k + 1)) ^ j.val * MvPolynomial.rename Fin.succ (Qj j)) =
            if m 0 = j.val then MvPolynomial.coeff (tailExp m) (Qj j) else 0 := fun j => by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
        split_ifs with hle h0 h0
        · have hsub : m - Finsupp.single 0 j.val = (tailExp m).mapDomain Fin.succ := Finsupp.ext fun i =>
            Fin.cases (by simp [Finsupp.mapDomain_of_notMem_range, h0])
              (fun a => by simp [Finsupp.mapDomain_apply (Fin.succ_injective k), tailExp]) i
          rw [hsub, MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective k), one_mul]
        · have hne : ∀ d : Fin k →₀ ℕ, d.mapDomain Fin.succ ≠ m - Finsupp.single 0 j.val := fun d hd => by
            have := congrArg (fun f : Fin (k + 1) →₀ ℕ => f 0) hd
            simp [Finsupp.mapDomain_of_notMem_range] at this
            have hle0 : j.val ≤ m 0 := by simpa using hle 0
            omega
          rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun d hd => absurd hd (hne d)), mul_zero]
        · exfalso; exact hle fun i => Fin.cases (by simp [h0]) (fun _ => by simp) i
        · rfl
      simp_rw [hterm]
      by_cases hm0 : m 0 ≤ M
      · rw [Finset.sum_eq_single ⟨m 0, Nat.lt_succ_of_le hm0⟩ (fun _ _ hne => if_neg fun h => hne (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hQj_coeff, hcons_tail]
      · have hzero : MvPolynomial.coeff m Q = 0 := by
          by_contra hc; exact hm0 (hdeg m (MvPolynomial.mem_support_iff.mpr hc) 0)
        rw [hzero, Finset.sum_eq_zero]; intro j _; rw [if_neg (by omega)]
    let ePi : C(RealProjManifold M × (Fin k → RealProjManifold M), Fin (k + 1) → RealProjManifold M) :=
      ⟨fun q => Fin.cons q.1 q.2, continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i⟩
    have hePi_rename : ∀ P : MvPolynomial (Fin k) (ZMod 2),
        pullbackAlgHom (TopCat.ofHom ePi) (evalRP (k + 1) M (MvPolynomial.rename Fin.succ P)) =
          pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (evalRP k M P) := by
      intro P; induction P using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p a hp =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, map_mul, map_mul, map_mul, hp]; congr 1
        simp only [evalRP, MvPolynomial.aeval_X, ← AlgHom.comp_apply, ← pullbackAlgHom_comp]; rfl
    have hePi_X0 : pullbackAlgHom (TopCat.ofHom ePi) (evalRP (k + 1) M (MvPolynomial.X 0)) =
        pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen M) := by
      simp only [evalRP, MvPolynomial.aeval_X, ← AlgHom.comp_apply, ← pullbackAlgHom_comp]; rfl
    have hprod : ∑ j : Fin (M + 1),
        pullbackAlgHom (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (rpRingGen M) ^ j.val *
        pullbackAlgHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (evalRP k M (Qj j)) = 0 := by
      have h0 := congrArg (pullbackAlgHom (TopCat.ofHom ePi)) hQ
      rw [hQ_decomp, map_sum, map_sum, map_zero] at h0
      exact (Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, map_mul, map_pow, hePi_X0, hePi_rename]).symm.trans h0
    have hQj0 : ∀ j : Fin (M + 1), Qj j = 0 := fun j => ih (Qj j) (fun d hd a => by
      have hmem : consExp j.val d ∈ Q.support := MvPolynomial.mem_support_iff.mpr (by
        rw [← hQj_coeff j d]; exact MvPolynomial.mem_support_iff.mp hd)
      simpa [hcons_succ] using hdeg (consExp j.val d) hmem a.succ)
      (rpProd_ring_linearIndependent M (fun j => evalRP k M (Qj j)) hprod j)
    rw [hQ_decomp, Finset.sum_eq_zero]; intro j _; rw [hQj0 j, map_zero, mul_zero]

end SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
