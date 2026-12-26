/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RelativeMayerVietoris
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TrivialBundleThom

/-!
# Finite-Cover Mayer–Vietoris Induction for the Mod-2 Thom Isomorphism

Establishes the bundle nonzero locus `nonzeroSet`, fiber inclusion `fiberIncl`, Thom cup map
`thomCupMap`, and the finite-cover Mayer–Vietoris induction `thomIsomorphism_exists_gen` proving
existence, uniqueness, and bijectivity of the mod-2 Thom class over any compact base space.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares

/-! ### 1. Bundle Nonzero Locus, Fiber Inclusions, and Thom Cup Map -/

lemma topCohomologyMap_comp_eq_t {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : topCohomology Z k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k (Mod2CapProduct.cohomologyMap (topSSetMap g) k x) =
      Mod2CapProduct.cohomologyMap (topSSetMap h) k x :=
  Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext t; exact hfg _))))
lemma topRelCohomologyMap_comp_eq_t {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : topRelCohomology Z C k) :
    topRelCohomologyMap f hf k (topRelCohomologyMap g hg k x) = topRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (relCohomologyMk _ _ k) (Subtype.ext (funext fun σ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext t; exact hfg _))))
lemma topCohomologyMap_id_t {X : Type} [TopologicalSpace X] {f : C(X, X)} (hid : ∀ x, f x = x) (k : ℕ) (x : topCohomology X k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k x = x :=
  Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ =>
    congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext t; exact hid _))))
lemma topCohomologyMap_cup_t {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {p q : ℕ} (x : topCohomology Y p) (y : topCohomology Y q) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) (p + q) (cup (topSSet Y) x y) =
      cup (topSSet X) (Mod2CapProduct.cohomologyMap (topSSetMap f) p x) (Mod2CapProduct.cohomologyMap (topSSetMap f) q y) :=
  Quotient.inductionOn₂' x y fun _ _ => congrArg (cohomologyMk _ (p + q)) (Subtype.ext rfl)
lemma topCohomologyCast_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {m n : ℕ} (h : m = n) (x : topCohomology Y m) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) n (topCohomologyCast h x) = topCohomologyCast h (Mod2CapProduct.cohomologyMap (topSSetMap f) m x) := by subst h; rfl
lemma relCohomologyCast_cancel {S : SSet.{0}} {A : S.Subcomplex} {k l : ℕ} (h : k = l) (z : RelCohomology S A k) :
    relCohomologyCast S A h.symm (relCohomologyCast S A h z) = z := by subst h; rfl
lemma topPairHomeomorphEquiv_cupRelRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (e : X ≃ₜ Y) (he : ∀ x, x ∈ A ↔ e x ∈ B) {p q : ℕ} (a : topCohomology Y p) (x : topRelCohomology Y B q) :
    topPairHomeomorphEquiv e he (p + q) (cupRelRight (topSSet Y) (subspaceSubcomplex Y B) a x) =
      cupRelRight (topSSet X) (subspaceSubcomplex X A) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) p a) (topPairHomeomorphEquiv e he q x) :=
  topRelCohomologyMap_cupRelRight (f := ⟨e, e.continuous⟩) (hAB := fun x hx => (he x).mp hx) a x

/-- The complement of the zero section inside `Bundle.TotalSpace F E`. -/
def nonzeroSet {B : Type} (F : Type) (E : B → Type) [∀ b, Zero (E b)] : Set (Bundle.TotalSpace F E) := {p | p.2 ≠ 0}

/-- The complement of the zero section in a real vector bundle is open. -/
lemma isOpen_nonzeroSet {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] : IsOpen (nonzeroSet F E) := by
  rw [isOpen_iff_mem_nhds]; intro p₀ hp₀; set t := trivializationAt F E p₀.1
  have hb₀ : p₀.1 ∈ t.baseSet := mem_baseSet_trivializationAt F E p₀.1
  have ht_snd : ContinuousAt (fun p : Bundle.TotalSpace F E => (t p).2) p₀ :=
    ((FiberBundle.continuousAt_totalSpace (F := F) (E := E) id).mp continuousAt_id).2
  have hne₀ : (t p₀).2 ≠ 0 := fun h0 => hp₀ ((t.linearEquivAt ℝ p₀.1 hb₀).map_eq_zero_iff.mp
    ((t.linearEquivAt_apply p₀.1 hb₀ p₀.2).trans h0))
  filter_upwards [Filter.inter_mem (t.open_source.mem_nhds (by rwa [t.mem_source]))
    (ht_snd.preimage_mem_nhds (isOpen_ne.mem_nhds hne₀))] with p ⟨hps, hne⟩ hv0
  have hlin : (t.linearMapAt ℝ p.1) p.2 = (t p).2 := by rw [Bundle.Trivialization.linearMapAt_apply, if_pos (t.mem_source.mp hps)]
  exact hne (by show (t p).2 = 0; rw [← hlin, hv0, map_zero])

/-- Continuous inclusion of a single fiber `E b` into `Bundle.TotalSpace F E`. -/
def fiberIncl {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] (b : B) :
    C(E b, Bundle.TotalSpace F E) := ⟨Bundle.TotalSpace.mk' F b, FiberBundle.continuous_totalSpaceMk F E b⟩

/-- The Thom cup-product map `Φ_m(u)(x) = π^* x ⌣ u`. -/
def thomCupMap {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [∀ b, Zero (E b)] [FiberBundle F E]
    {r : ℕ} (m : ℕ) (u : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r) :
    topCohomology B m →ₗ[ZMod 2] topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) (m + r) where
  toFun x := cupRelRight (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E))
    (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) m x) u
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

/-- Canonical homeomorphism `EuclideanSpace ℝ (Fin r) ≃ₜ (Fin r → ℝ)`. -/
def eucEquivFin (r : ℕ) : EuclideanSpace ℝ (Fin r) ≃ₜ (Fin r → ℝ) := (EuclideanSpace.equiv (Fin r) ℝ).toHomeomorph

lemma eucEquivFin_nonzero (r : ℕ) (v : EuclideanSpace ℝ (Fin r)) : v ≠ 0 ↔ eucEquivFin r v ≠ 0 := by
  change v ≠ 0 ↔ EuclideanSpace.equiv (Fin r) ℝ v ≠ 0; simp

/-! ### 2. Finite-Cover Mayer–Vietoris Induction -/

section BundleInduction

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

private abbrev bundleSub (F : Type) (E : B → Type) (U : Set B) : Type := ↥(Bundle.TotalSpace.proj ⁻¹' U : Set (Bundle.TotalSpace F E))
private abbrev bundleSubNZ (F : Type) (E : B → Type) [∀ b, Zero (E b)] (U : Set B) : Set (bundleSub F E U) := Subtype.val ⁻¹' nonzeroSet F E
private def projSub (U : Set B) : C(bundleSub F E U, ↥U) := ⟨fun p => ⟨p.1.1, p.2⟩, ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk _⟩
private def fiberInclSub (U : Set B) (b : ↥U) : C(E b.1, bundleSub F E U) := ⟨fun v => ⟨Bundle.TotalSpace.mk' F b.1 v, b.2⟩, (FiberBundle.continuous_totalSpaceMk F E b.1).subtype_mk _⟩
private def fiberRestrictSub (U : Set B) (b : ↥U) (r : ℕ) :
    topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) r →ₗ[ZMod 2] topRelCohomology (E b.1) {v | v ≠ 0} r :=
  topRelCohomologyMap (A := {v | v ≠ 0}) (B := bundleSubNZ F E U) (fiberInclSub (F := F) (E := E) U b) (fun _ h => h) r
private def cupSub (U : Set B) {r : ℕ} (m : ℕ) (u : topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) r) :
    topCohomology ↥U m →ₗ[ZMod 2] topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) (m + r) where
  toFun x := cupRelRight (topSSet (bundleSub F E U)) (subspaceSubcomplex (bundleSub F E U) (bundleSubNZ F E U))
    (Mod2CapProduct.cohomologyMap (topSSetMap (projSub (F := F) (E := E) U)) m x) u
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
private def HasThomProp (r : ℕ) (U : Set B) : Prop :=
  (∀ k, k < r → Subsingleton (topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) k)) ∧
  (∃ u : topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) r,
    (∀ b : ↥U, fiberRestrictSub (F := F) (E := E) U b r u ≠ 0) ∧ (∀ m, Function.Bijective (cupSub (F := F) (E := E) U m u)))

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
private lemma thomClass_unique_of_surj {U : Set B} {r : ℕ}
    (u u' : topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) r)
    (hsurj : Function.Surjective (cupSub (F := F) (E := E) U 0 u))
    (hu' : ∀ b : ↥U, fiberRestrictSub (F := F) (E := E) U b r u' ≠ 0) :
    u' = u := by
  obtain ⟨x, hx⟩ := hsurj (relCohomologyCast _ _ (Nat.zero_add r).symm u')
  have hx1 : x = cohomologyOne (topSSet ↥U) := by
    refine Quotient.inductionOn' x (fun α hα => congrArg (cohomologyMk _ 0) (Subtype.ext (funext fun σ => ?_))) hx
    let b : ↥U := ((TopCat.of ↥U).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0)
    have hconst : Mod2CapProduct.cohomologyMap (topSSetMap (fiberInclSub (F := F) (E := E) U b)) 0
        (Mod2CapProduct.cohomologyMap (topSSetMap (projSub (F := F) (E := E) U)) 0 (cohomologyMk _ 0 α)) =
        α.1 σ • cohomologyOne (topSSet (E b.1)) := by
      refine congrArg (cohomologyMk _ 0) (Subtype.ext (funext fun τ => ?_))
      change α.1 _ = α.1 σ * 1; rw [mul_one]
      exact congrArg α.1 (((TopCat.of ↥U).toSSetObjEquiv (op ⦋0⦌)).injective (by
        ext t
        have ht : t = stdSimplexVertex (k := 0) 0 := Subtype.ext (funext fun i => by
          fin_cases i; have h1 := t.2.2; have h2 := (stdSimplexVertex (k := 0) 0).2.2
          rw [Fin.sum_univ_one] at h1 h2; exact h1.trans h2.symm)
        rw [ht]; rfl))
    have hfb := congrArg (fiberRestrictSub (F := F) (E := E) U b (0 + r)) hα
    have hcr := topRelCohomologyMap_cupRelRight (f := fiberInclSub (F := F) (E := E) U b)
      (A := {v | v ≠ 0}) (B := bundleSubNZ F E U) (hAB := fun _ h => h)
      (Mod2CapProduct.cohomologyMap (topSSetMap (projSub (F := F) (E := E) U)) 0 (cohomologyMk _ 0 α)) u
    have hfb' := hcr.symm.trans hfb
    rw [hconst, map_smul, LinearMap.smul_apply, cupRelRight_one] at hfb'
    have hcast : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) k),
        fiberRestrictSub (F := F) (E := E) U b l (relCohomologyCast _ _ hk z) =
          relCohomologyCast (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0}) hk (fiberRestrictSub (F := F) (E := E) U b k z) := by
      rintro _ _ rfl _; rfl
    change _ = fiberRestrictSub (F := F) (E := E) U b (0 + r) (relCohomologyCast _ _ (Nat.zero_add r).symm u') at hfb'
    rw [hcast] at hfb'
    have hne : α.1 σ ≠ 0 := fun h0 => hu' b (by
      have h1 := congrArg (relCohomologyCast (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0}) (Nat.zero_add r)) hfb'
      rw [h0, zero_smul, map_zero, relCohomologyCast_cancel (Nat.zero_add r).symm] at h1; exact h1.symm)
    generalize α.1 σ = c at hne ⊢; fin_cases c; exact absurd rfl hne; rfl
  rw [hx1] at hx
  have h1 : cupSub (F := F) (E := E) U 0 u (cohomologyOne (topSSet ↥U)) = relCohomologyCast _ _ (Nat.zero_add r).symm u := by
    change cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap (projSub U)) 0 (cohomologyOne _)) u = _
    rw [show Mod2CapProduct.cohomologyMap (topSSetMap (projSub (F := F) (E := E) U)) 0 (cohomologyOne (topSSet ↥U)) = cohomologyOne (topSSet (bundleSub F E U)) from rfl, cupRelRight_one]
  have h2 := congrArg (relCohomologyCast _ _ (Nat.zero_add r)) (h1.symm.trans hx)
  rw [relCohomologyCast_cancel (Nat.zero_add r).symm, relCohomologyCast_cancel (Nat.zero_add r).symm] at h2; exact h2.symm

private lemma isEmpty_topCohomology_subsingleton {X : Type} [TopologicalSpace X] [IsEmpty X] (k : ℕ) : Subsingleton (topCohomology X k) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ => isEmptyElim (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexVertex 0))))⟩
private lemma isEmpty_topRelCohomology_subsingleton {X : Type} [TopologicalSpace X] [IsEmpty X] (A : Set X) (k : ℕ) : Subsingleton (topRelCohomology X A k) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => congrArg (relCohomologyMk _ _ k) (Subtype.ext (funext fun σ => isEmptyElim (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexVertex 0))))⟩

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
private lemma hasThomProp_empty (r : ℕ) : HasThomProp (F := F) (E := E) r ∅ := by
  have : IsEmpty ↥(∅ : Set B) := ⟨fun b => b.2⟩; have : IsEmpty (bundleSub F E ∅) := ⟨fun p => p.2⟩
  have := isEmpty_topCohomology_subsingleton (X := ↥(∅ : Set B)); have := isEmpty_topRelCohomology_subsingleton (X := bundleSub F E ∅) (bundleSubNZ F E ∅)
  exact ⟨fun k _ => isEmpty_topRelCohomology_subsingleton _ k, 0, fun b => False.elim b.2, fun m => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

omit [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
private def trivBundleSubHomeo {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    {V : Set B} (hV : V ⊆ t.baseSet) : bundleSub F E V ≃ₜ ↥V × (Fin r → ℝ) where
  toFun p := (⟨p.1.1, p.2⟩, eF (t p.1).2)
  invFun q := ⟨t.invFun (q.1.1, eF.symm q.2), by
    have hproj : (t.invFun (q.1.1, eF.symm q.2)).1 = q.1.1 := t.proj_symm_apply' (hV q.1.2)
    change (t.invFun (q.1.1, eF.symm q.2)).1 ∈ V; rw [hproj]; exact q.1.2⟩
  left_inv p := Subtype.ext (by
    have hps : p.1 ∈ t.source := by rw [t.mem_source]; exact hV p.2
    have h1 : (p.1.1, eF.symm (eF (t p.1).2)) = t p.1 := by
      rw [eF.symm_apply_apply]; exact Prod.ext (t.proj_toFun p.1 hps).symm rfl
    change t.invFun (p.1.1, eF.symm (eF (t p.1).2)) = p.1; rw [h1]; exact t.left_inv hps)
  right_inv := fun ⟨⟨b, hb⟩, w⟩ => by
    have hbt : b ∈ t.baseSet := hV hb
    have hinv : t (t.invFun (b, eF.symm w)) = (b, eF.symm w) := t.right_inv (by rw [t.mem_target]; exact hbt)
    exact Prod.ext (Subtype.ext (t.proj_symm_apply' hbt))
      (by change eF (t (t.invFun (b, eF.symm w))).2 = w; rw [hinv]; exact eF.apply_symm_apply w)
  continuous_toFun := (((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk (fun p => p.2)).prodMk
    (eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous continuous_subtype_val
      (fun p => by rw [t.mem_source]; exact hV p.2)))
  continuous_invFun := (t.continuousOn_invFun.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (eF.symm.continuous.comp continuous_snd))
      (fun q => by rw [t.mem_target]; exact hV q.1.2)).subtype_mk
    (fun q => by
      have hproj : (t.invFun (q.1.1, eF.symm q.2)).1 = q.1.1 := t.proj_symm_apply' (hV q.1.2)
      show (t.invFun (q.1.1, eF.symm q.2)).1 ∈ V; rw [hproj]; exact q.1.2)

omit [VectorBundle ℝ F E] in
private lemma hasThomProp_of_subset_triv {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0)
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [t.IsLinear ℝ] {V : Set B} (hV : V ⊆ t.baseSet) :
    HasThomProp (F := F) (E := E) r V := by
  let e := trivBundleSubHomeo (F := F) (E := E) eF t hV
  have he : ∀ p : bundleSub F E V, p ∈ bundleSubNZ F E V ↔ e p ∈ Set.univ ×ˢ finNonzero r := fun p => by
    have hbp : p.1.1 ∈ t.baseSet := hV p.2
    have hlin : (t.linearEquivAt ℝ p.1.1 hbp) p.1.2 = (t p.1).2 := by
      rw [Bundle.Trivialization.linearEquivAt_apply]
    change p.1.2 ≠ 0 ↔ ((⟨p.1.1, p.2⟩ : ↥V), eF (t p.1).2) ∈ Set.univ ×ˢ finNonzero r
    simp only [Set.mem_prod, Set.mem_univ, true_and, finNonzero, Set.mem_ofPred_eq]
    rw [← h0, ← hlin, ne_eq, ne_eq, (t.linearEquivAt ℝ p.1.1 hbp).map_eq_zero_iff]
  refine ⟨fun k hk => (topPairHomeomorphEquiv e he k).toEquiv.subsingleton_congr.mp
    (trivialBundle_relCohomology_lt_subsingleton ↥V r k hk), ?_⟩
  let u : topRelCohomology (bundleSub F E V) (bundleSubNZ F E V) r :=
    topPairHomeomorphEquiv e he r
      (topRelCohomologyMap (A := Set.univ ×ˢ finNonzero r) (B := finNonzero r)
        ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r))
  refine ⟨u, fun b => ?_, fun m => ?_⟩
  · let eb : E b.1 ≃ₜ (Fin r → ℝ) := (t.continuousLinearEquivAt ℝ b.1 (hV b.2)).toHomeomorph.trans eF
    have heb : ∀ v : E b.1, v ∈ ({v | v ≠ 0} : Set (E b.1)) ↔ eb v ∈ finNonzero r := fun v => by
      simp only [Set.mem_ofPred_eq, finNonzero, eb, Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
        ← h0, ne_eq, (t.continuousLinearEquivAt ℝ b.1 (hV b.2)).map_eq_zero_iff]
    have hcomp : fiberRestrictSub (F := F) (E := E) V b r u = topPairHomeomorphEquiv eb heb r (finRealThomClass r) := by
      dsimp only [u]
      refine Quotient.inductionOn' (finRealThomClass r) fun α =>
        congrArg (relCohomologyMk (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0}) r)
          (Subtype.ext (funext fun σ => congrArg α.1 (((TopCat.of (Fin r → ℝ)).toSSetObjEquiv _).injective
            (ContinuousMap.ext fun s => by
              change eF (t (Bundle.TotalSpace.mk' F b.1 _)).2 = eF ((t.linearEquivAt ℝ b.1 (hV b.2)) _)
              rw [t.linearEquivAt_apply]))))
    rw [hcomp]; intro hzero
    exact finRealThomClass_ne_zero r ((topPairHomeomorphEquiv eb heb r).injective (hzero.trans (map_zero _).symm))
  · have hfac : (cupSub (F := F) (E := E) V m u : topCohomology ↥V m → _) =
        topPairHomeomorphEquiv e he (m + r) ∘ trivialBundleThomIso ↥V r m := by
      funext x; simp only [Function.comp_apply, cupSub, LinearMap.coe_mk, AddHom.coe_mk, trivialBundleThomIso_apply]
      rw [topPairHomeomorphEquiv_cupRelRight]
      exact congrArg (fun a => cupRelRight (topSSet (bundleSub F E V)) (subspaceSubcomplex (bundleSub F E V) (bundleSubNZ F E V)) a u)
        (topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := ⟨Prod.fst, continuous_fst⟩) (h := projSub (F := F) (E := E) V) (fun _ => rfl) m x).symm
    rw [hfac]; exact (topPairHomeomorphEquiv e he (m + r)).bijective.comp (trivialBundleThomIso ↥V r m).bijective

private def subHomeo {X : Type} [TopologicalSpace X] {U : Set X} (S : Set ↥U) (T : Set X)
    (hST : ∀ x : ↥U, x ∈ S ↔ x.1 ∈ T) (hTU : T ⊆ U) : ↥S ≃ₜ ↥T where
  toFun y := ⟨y.1.1, (hST y.1).mp y.2⟩; invFun y := ⟨⟨y.1, hTU y.2⟩, (hST ⟨y.1, hTU y.2⟩).mpr y.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def topCohomologyHomeoEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (m : ℕ) :
    topCohomology Y m ≃ₗ[ZMod 2] topCohomology X m where
  toFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) m
  invFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e.symm, e.symm.continuous⟩) m
  map_add' := map_add _; map_smul' := map_smul _
  left_inv z := (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (fun _ => e.apply_symm_apply _) m z).trans (topCohomologyMap_id_t (fun _ => rfl) m z)
  right_inv z := (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (fun _ => e.symm_apply_apply _) m z).trans (topCohomologyMap_id_t (fun _ => rfl) m z)

private def mvCupLM {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (π : C(EY, Y)) (A : Set EY) {r : ℕ}
    (u : topRelCohomology EY A r) (k : ℕ) : topRelCohomology Y ∅ k →ₗ[ZMod 2] topRelCohomology EY A (k + r) where
  toFun x := cupRelRight (topSSet EY) (subspaceSubcomplex EY A) (Mod2CapProduct.cohomologyMap (topSSetMap π) k (topRelCohomologyEmptyEquiv Y k x)) u
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

private abbrev mvSubProj {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (π : C(EY, Y)) (S : Set Y) : C(↥(π ⁻¹' S), ↥S) :=
  ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩

private lemma mvCup_sq1 {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] {P Q : Set Y}
    (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : topRelCohomology EY A r) (k : ℕ) (x : topRelCohomology Y ∅ k) :
    mvRestr (P := π ⁻¹' P) (Q := π ⁻¹' Q) A (k + r) (mvCupLM π A u k x) =
      LinearMap.prodMap (mvCupLM (mvSubProj π P) (Subtype.val ⁻¹' A) (topRelCohomologyMap (A := Subtype.val ⁻¹' A) (mvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) r u) k)
        (mvCupLM (mvSubProj π Q) (Subtype.val ⁻¹' A) (topRelCohomologyMap (A := Subtype.val ⁻¹' A) (mvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) r u) k)
        (mvRestr (P := P) (Q := Q) ∅ k x) := Prod.ext
  (by change topRelCohomologyMap (mvInclP (P := π ⁻¹' P)) _ (k + r) (cupRelRight _ _ _ u) = _; rw [topRelCohomologyMap_cupRelRight]; congr 2
      exact Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ => congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))))
  (by change topRelCohomologyMap (mvInclQ (Q := π ⁻¹' Q)) _ (k + r) (cupRelRight _ _ _ u) = _; rw [topRelCohomologyMap_cupRelRight]; congr 2
      exact Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ => congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))))

private lemma mvCup_sq2 {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] {P Q : Set Y}
    (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : topRelCohomology EY A r) (k : ℕ)
    (xy : topRelCohomology ↥P (Subtype.val ⁻¹' (∅ : Set Y)) k × topRelCohomology ↥Q (Subtype.val ⁻¹' (∅ : Set Y)) k) :
    mvDiff (P := π ⁻¹' P) (Q := π ⁻¹' Q) A (k + r)
      (LinearMap.prodMap (mvCupLM (mvSubProj π P) (Subtype.val ⁻¹' A) (topRelCohomologyMap (A := Subtype.val ⁻¹' A) (mvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) r u) k)
        (mvCupLM (mvSubProj π Q) (Subtype.val ⁻¹' A) (topRelCohomologyMap (A := Subtype.val ⁻¹' A) (mvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) r u) k) xy) =
      mvCupLM (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
        (Subtype.val ⁻¹' A) (topRelCohomologyMap (A := Subtype.val ⁻¹' A) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), EY)) (fun _ h => Set.mem_preimage.mp h) r u) k
        (mvDiff (P := P) (Q := Q) ∅ k xy) := by
  rcases xy with ⟨x, y⟩; let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hp_m : Set.MapsTo (mvInterP (P := PE) (Q := QE)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
  have hq_m : Set.MapsTo (mvInterQ (P := PE) (Q := QE)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
  let uP : topRelCohomology ↥PE (Subtype.val ⁻¹' A) r := topRelCohomologyMap (A := Subtype.val ⁻¹' A) (mvInclP (P := PE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uQ : topRelCohomology ↥QE (Subtype.val ⁻¹' A) r := topRelCohomologyMap (A := Subtype.val ⁻¹' A) (mvInclQ (Q := QE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uI : topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) r := topRelCohomologyMap (A := Subtype.val ⁻¹' A) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u
  change topRelCohomologyMap (mvInterP (P := PE) (Q := QE)) hp_m (k + r) (cupRelRight _ _ _ uP) +
    topRelCohomologyMap (mvInterQ (P := PE) (Q := QE)) hq_m (k + r) (cupRelRight _ _ _ uQ) =
    mvCupLM _ _ uI k (topRelCohomologyMap (mvInterP (P := P) (Q := Q)) _ k x + topRelCohomologyMap (mvInterQ (P := P) (Q := Q)) _ k y)
  rw [topRelCohomologyMap_cupRelRight, topRelCohomologyMap_cupRelRight, map_add,
    show topRelCohomologyMap (mvInterP (P := PE) (Q := QE)) hp_m r uP = uI from topRelCohomologyMap_comp_eq_t (fun _ => rfl) r u,
    show topRelCohomologyMap (mvInterQ (P := PE) (Q := QE)) hq_m r uQ = uI from topRelCohomologyMap_comp_eq_t (fun _ => rfl) r u]
  refine congrArg₂ (· + ·) (congrArg (fun a => cupRelRight _ _ a uI) (Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ =>
      congrArg α.1 (((TopCat.of ↥P).toSSetObjEquiv _).injective (by ext t; rfl))))))
    (congrArg (fun a => cupRelRight _ _ a uI) (Quotient.inductionOn' y fun β => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ =>
      congrArg β.1 (((TopCat.of ↥Q).toSSetObjEquiv _).injective (by ext t; rfl))))))

/-- Pure-topology Mayer–Vietoris Five Lemma for `cupRelRight` along a continuous projection `π : EY → Y`. -/
private lemma mvCupBijective {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] {P Q : Set Y}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : topRelCohomology EY A r)
    (hvanI : ∀ k < r, Subsingleton (topRelCohomology ↥(π ⁻¹' P ∩ π ⁻¹' Q) (Subtype.val ⁻¹' A) k))
    (hP_bij : ∀ m, Function.Bijective (mvCupLM (mvSubProj π P) (Subtype.val ⁻¹' A) (topRelCohomologyMap (mvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) r u) m))
    (hQ_bij : ∀ m, Function.Bijective (mvCupLM (mvSubProj π Q) (Subtype.val ⁻¹' A) (topRelCohomologyMap (mvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) r u) m))
    (hI_bij : ∀ m, Function.Bijective (mvCupLM (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
      (Subtype.val ⁻¹' A) (topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) r u) m)) (m : ℕ) :
    Function.Bijective (mvCupLM π A u m) := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let uP : topRelCohomology ↥PE (Subtype.val ⁻¹' A) r := topRelCohomologyMap (mvInclP (P := PE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uQ : topRelCohomology ↥QE (Subtype.val ⁻¹' A) r := topRelCohomologyMap (mvInclQ (Q := QE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uI : topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) r := topRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u
  let ΦY (k : ℕ) := mvCupLM π A u k; let ΦP (k : ℕ) := mvCupLM (mvSubProj π P) (Subtype.val ⁻¹' A) uP k
  let ΦQ (k : ℕ) := mvCupLM (mvSubProj π Q) (Subtype.val ⁻¹' A) uQ k; let ΦPQ (k : ℕ) := LinearMap.prodMap (ΦP k) (ΦQ k)
  let ΦI (k : ℕ) := mvCupLM πI (Subtype.val ⁻¹' A) uI k
  have hΦPQ_bij : ∀ k, Function.Bijective (ΦPQ k) := fun k =>
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext ((hP_bij k).1 (congrArg Prod.fst h)) ((hQ_bij k).1 (congrArg Prod.snd h)),
     fun ⟨a, b⟩ => let ⟨x, hx⟩ := (hP_bij k).2 a; let ⟨y, hy⟩ := (hQ_bij k).2 b; ⟨(x, y), Prod.ext hx hy⟩⟩
  have hsq1 : ∀ k x, mvRestr (P := PE) (Q := QE) A (k + r) (ΦY k x) = ΦPQ k (mvRestr (P := P) (Q := Q) ∅ k x) := mvCup_sq1 π A u
  have hsq2 : ∀ k xy, mvDiff (P := PE) (Q := QE) A (k + r) (ΦPQ k xy) = ΦI k (mvDiff (P := P) (Q := Q) ∅ k xy) := mvCup_sq2 π A u
  cases m with
  | zero =>
    have hRestr_inj : Function.Injective (mvRestr (P := PE) (Q := QE) A (0 + r)) := by
      cases r with
      | zero => exact mvRestr_zero_inj hPE hQE hPQE A
      | succ r' =>
        rw [Nat.zero_add]; have := hvanI r' (Nat.lt_succ_self r'); intro a b hab
        have hker : a - b ∈ LinearMap.ker (mvRestr (P := PE) (Q := QE) A (r' + 1)) := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
        rw [mv_exact_at_union hPE hQE hPQE A r'] at hker; rcases hker with ⟨z, hz⟩
        rw [Subsingleton.elim z 0, map_zero] at hz; exact sub_eq_zero.mp hz.symm
    refine ⟨fun x₁ x₂ hx => mvRestr_zero_inj hP hQ hPQ ∅ ((hΦPQ_bij 0).1 (by rw [← hsq1, ← hsq1, hx])), fun z => ?_⟩
    obtain ⟨xy, hxy⟩ := (hΦPQ_bij 0).2 (mvRestr (P := PE) (Q := QE) A (0 + r) z)
    have hker : xy ∈ LinearMap.ker (mvDiff (P := P) (Q := Q) ∅ 0) := by
      rw [LinearMap.mem_ker]; apply (hI_bij 0).1; rw [← hsq2, hxy, map_zero]
      have h0 : mvRestr (P := PE) (Q := QE) A (0 + r) z ∈ LinearMap.ker (mvDiff (P := PE) (Q := QE) A (0 + r)) := by
        rw [mv_exact_at_prod hPE hQE hPQE A (0 + r)]; exact ⟨z, rfl⟩
      exact h0
    rw [mv_exact_at_prod hP hQ hPQ ∅ 0] at hker; rcases hker with ⟨x, hx⟩
    exact ⟨x, hRestr_inj ((hsq1 0 x).trans (by rw [hx, hxy]))⟩
  | succ m' =>
    have hm_eq : (m' + r) + 1 = (m' + 1) + r := by omega
    let δE : topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) (m' + r) →ₗ[ZMod 2] topRelCohomology EY A ((m' + 1) + r) :=
      (relCohomologyCast (topSSet EY) (subspaceSubcomplex EY A) hm_eq).comp (mvDelta hPE hQE hPQE A (m' + r))
    have hδE_ker : LinearMap.ker δE = LinearMap.range (mvDiff (P := PE) (Q := QE) A (m' + r)) := by
      ext z; rw [LinearMap.mem_ker, ← mv_exact_at_inter hPE hQE hPQE A (m' + r), LinearMap.mem_ker]
      exact ⟨fun h => by
          dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
          have := congrArg (relCohomologyCast _ _ hm_eq.symm) h; rw [map_zero, relCohomologyCast_cancel] at this; exact this,
        fun h => by dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [h, map_zero]⟩
    have hcomm : ∀ {k l : ℕ} (hk : k = l) (w : topRelCohomology EY A k),
        mvRestr (P := PE) (Q := QE) A l (relCohomologyCast _ _ hk w) =
          (relCohomologyCast _ _ hk (mvRestr (P := PE) (Q := QE) A k w).1, relCohomologyCast _ _ hk (mvRestr (P := PE) (Q := QE) A k w).2) := by
      rintro _ _ rfl _; rfl
    have hδE_rng : LinearMap.ker (mvRestr (P := PE) (Q := QE) A ((m' + 1) + r)) = LinearMap.range δE := by
      ext z; constructor
      · intro hz
        have hz' : relCohomologyCast (topSSet EY) (subspaceSubcomplex EY A) hm_eq.symm z ∈
            LinearMap.ker (mvRestr (P := PE) (Q := QE) A ((m' + r) + 1)) := by
          rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hz, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl
        rw [mv_exact_at_union hPE hQE hPQE A (m' + r)] at hz'; rcases hz' with ⟨w, hw⟩
        exact ⟨w, by dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [hw, relCohomologyCast_cancel]⟩
      · rintro ⟨w, rfl⟩
        have h0 : mvRestr (P := PE) (Q := QE) A ((m' + r) + 1) (mvDelta hPE hQE hPQE A (m' + r) w) = 0 := by
          rw [← LinearMap.mem_ker, mv_exact_at_union hPE hQE hPQE A (m' + r)]; exact ⟨w, rfl⟩
        rw [LinearMap.mem_ker]; dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        generalize mvDelta hPE hQE hPQE A (m' + r) w = y at h0 ⊢
        rw [hcomm, h0, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl
    have hsq_delta : ∀ x : topRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' (∅ : Set Y)) m',
        ΦY (m' + 1) (mvDelta hP hQ hPQ ∅ m' x) = δE (ΦI m' x) := fun x => by
      dsimp only [δE, ΦY, ΦI, mvCupLM, uI, πI, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact (mvDelta_cupRelRight hP hQ hPQ π A u x).symm
    exact PoincareDuality.fiveLemma
      (mvDiff (P := P) (Q := Q) ∅ m') (mvDelta hP hQ hPQ ∅ m') (mvRestr (P := P) (Q := Q) ∅ (m' + 1)) (mvDiff (P := P) (Q := Q) ∅ (m' + 1))
      (mvDiff (P := PE) (Q := QE) A (m' + r)) δE (mvRestr (P := PE) (Q := QE) A ((m' + 1) + r)) (mvDiff (P := PE) (Q := QE) A ((m' + 1) + r))
      (ΦPQ m') (ΦI m') (ΦY (m' + 1)) (ΦPQ (m' + 1)) (ΦI (m' + 1))
      (fun xy => (hsq2 m' xy).symm) hsq_delta (fun x => (hsq1 (m' + 1) x).symm) (fun xy => (hsq2 (m' + 1) xy).symm)
      (mv_exact_at_inter hP hQ hPQ ∅ m') (mv_exact_at_union hP hQ hPQ ∅ m') (mv_exact_at_prod hP hQ hPQ ∅ (m' + 1))
      hδE_ker hδE_rng (mv_exact_at_prod hPE hQE hPQE A ((m' + 1) + r)) (hΦPQ_bij m') (hI_bij m') (hΦPQ_bij (m' + 1)) (hI_bij (m' + 1))

private lemma cupRel_bij_transport {X₁ X₂ E₁ E₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace E₁] [TopologicalSpace E₂] {A₁ : Set E₁} {A₂ : Set E₂} {r m : ℕ}
    (eX : X₁ ≃ₜ X₂) (eE : E₁ ≃ₜ E₂) (heE : ∀ p, p ∈ A₁ ↔ eE p ∈ A₂)
    (π₁ : C(E₁, X₁)) (π₂ : C(E₂, X₂)) (hπ : ∀ p, eX (π₁ p) = π₂ (eE p))
    (u₂ : topRelCohomology E₂ A₂ r) (u₁ : topRelCohomology E₁ A₁ r)
    (hu : u₁ = topPairHomeomorphEquiv eE heE r u₂)
    (hbij : Function.Bijective (fun x : topCohomology X₂ m =>
      cupRelRight (topSSet E₂) (subspaceSubcomplex E₂ A₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) m x) u₂)) :
    Function.Bijective (mvCupLM π₁ A₁ u₁ m) := by
  have hfac : (mvCupLM π₁ A₁ u₁ m : _ → _) =
      topPairHomeomorphEquiv eE heE (m + r) ∘
        (fun y : topCohomology X₂ m => cupRelRight (topSSet E₂) (subspaceSubcomplex E₂ A₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) m y) u₂) ∘
        (topCohomologyHomeoEquiv eX m).symm ∘ topRelCohomologyEmptyEquiv X₁ m := by
    funext x; simp only [Function.comp_apply, mvCupLM, LinearMap.coe_mk, AddHom.coe_mk, hu]
    rw [topPairHomeomorphEquiv_cupRelRight]; congr 2
    have h1 : Mod2CapProduct.cohomologyMap (topSSetMap ⟨eE, eE.continuous⟩) m
        (Mod2CapProduct.cohomologyMap (topSSetMap π₂) m (Mod2CapProduct.cohomologyMap (topSSetMap ⟨eX.symm, eX.symm.continuous⟩) m (topRelCohomologyEmptyEquiv X₁ m x))) =
        Mod2CapProduct.cohomologyMap (topSSetMap π₁) m (topRelCohomologyEmptyEquiv X₁ m x) := by
      rw [topCohomologyMap_comp_eq_t (h := π₂.comp ⟨eE, eE.continuous⟩) (fun _ => rfl),
        topCohomologyMap_comp_eq_t (h := π₁) (fun p => by change eX.symm (π₂ (eE p)) = π₁ p; rw [← hπ p, eX.symm_apply_apply])]
    exact h1.symm
  rw [hfac]; exact (topPairHomeomorphEquiv eE heE (m + r)).bijective.comp
    (hbij.comp ((topCohomologyHomeoEquiv eX m).symm.bijective.comp (topRelCohomologyEmptyEquiv X₁ m).bijective))

private lemma mvVanish {EY : Type} [TopologicalSpace EY] {PE QE : Set EY}
    (hPE : IsOpen PE) (hQE : IsOpen QE) (hPQE : PE ∪ QE = Set.univ) (A : Set EY) {r : ℕ}
    (hP : ∀ k < r, Subsingleton (topRelCohomology ↥PE (Subtype.val ⁻¹' A) k))
    (hQ : ∀ k < r, Subsingleton (topRelCohomology ↥QE (Subtype.val ⁻¹' A) k))
    (hI : ∀ k < r, Subsingleton (topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) k)) :
    ∀ k < r, Subsingleton (topRelCohomology EY A k) := fun k hk => by
  cases k with
  | zero => have := hP 0 hk; have := hQ 0 hk; exact ⟨fun _ _ => mvRestr_zero_inj hPE hQE hPQE A (Subsingleton.elim _ _)⟩
  | succ k' =>
    have := hP (k' + 1) hk; have := hQ (k' + 1) hk; have := hI k' (Nat.lt_of_succ_lt hk)
    refine ⟨fun a b => ?_⟩
    have h0 : a - b ∈ LinearMap.ker (mvRestr (P := PE) (Q := QE) A (k' + 1)) := Subsingleton.elim _ _
    rw [mv_exact_at_union hPE hQE hPQE A k'] at h0; rcases h0 with ⟨z, hz⟩
    rw [Subsingleton.elim z 0, map_zero] at hz; exact sub_eq_zero.mp hz.symm

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
private lemma union_inter_agree {r : ℕ} {V W U : Set B} {SP SI : Set (bundleSub F E W)} (hUV : U ⊆ V)
    (eP : ↥SP ≃ₜ bundleSub F E V) (eI : ↥SI ≃ₜ bundleSub F E U)
    (hvalP : ∀ p, (eP p).1 = p.1.1) (hvalI : ∀ p, (eI p).1 = p.1.1)
    (j : C(↥SI, ↥SP)) (hj : ∀ p, (j p).1 = p.1)
    (heP : ∀ p : ↥SP, p ∈ Subtype.val ⁻¹' bundleSubNZ F E W ↔ eP p ∈ bundleSubNZ F E V)
    (heI : ∀ p : ↥SI, p ∈ Subtype.val ⁻¹' bundleSubNZ F E W ↔ eI p ∈ bundleSubNZ F E U)
    (hj_m : Set.MapsTo j (Subtype.val ⁻¹' bundleSubNZ F E W) (Subtype.val ⁻¹' bundleSubNZ F E W))
    (uV : topRelCohomology (bundleSub F E V) (bundleSubNZ F E V) r)
    (uU : topRelCohomology (bundleSub F E U) (bundleSubNZ F E U) r)
    (huV : ∀ b : ↥V, fiberRestrictSub (F := F) (E := E) V b r uV ≠ 0)
    (hsurj : Function.Surjective (cupSub (F := F) (E := E) U 0 uU)) :
    (topPairHomeomorphEquiv eI heI r).symm (topRelCohomologyMap j hj_m r (topPairHomeomorphEquiv eP heP r uV)) = uU := by
  refine thomClass_unique_of_surj uU _ hsurj fun b => ?_
  let g1 : C(↥SI, bundleSub F E V) := ⟨fun p => eP (j p), eP.continuous.comp j.continuous⟩
  let g2 : C(bundleSub F E U, bundleSub F E V) := ⟨fun p => ⟨p.1, hUV p.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hg1 : Set.MapsTo g1 (Subtype.val ⁻¹' bundleSubNZ F E W) (bundleSubNZ F E V) := fun p hp => (heP (j p)).mp (hj_m hp)
  have h1 : topRelCohomologyMap j hj_m r (topPairHomeomorphEquiv eP heP r uV) = topRelCohomologyMap g1 hg1 r uV :=
    topRelCohomologyMap_comp_eq_t (f := j) (g := ⟨eP, eP.continuous⟩) (h := g1) (hf := hj_m) (hg := fun p hp => (heP p).mp hp) (hh := hg1) (fun _ => rfl) r uV
  have h2 : (topPairHomeomorphEquiv eI heI r).symm (topRelCohomologyMap g1 hg1 r uV) =
      topRelCohomologyMap (A := bundleSubNZ F E U) (B := bundleSubNZ F E V) g2 (fun _ h => h) r uV :=
    topRelCohomologyMap_comp_eq_t (A := bundleSubNZ F E U) (B := Subtype.val ⁻¹' bundleSubNZ F E W) (C := bundleSubNZ F E V)
      (f := ⟨eI.symm, eI.symm.continuous⟩) (g := g1) (h := g2)
      (hf := fun p hp => (heI _).mpr (by simpa [eI.apply_symm_apply] using hp)) (hg := hg1) (hh := fun _ h => h)
      (fun p => Subtype.ext (by change (eP (j (eI.symm p))).1 = p.1; rw [hvalP, hj, ← hvalI]; exact congrArg Subtype.val (eI.apply_symm_apply p))) r uV
  have h3 : fiberRestrictSub (F := F) (E := E) U b r (topRelCohomologyMap (A := bundleSubNZ F E U) (B := bundleSubNZ F E V) g2 (fun _ h => h) r uV) =
      fiberRestrictSub (F := F) (E := E) V ⟨b.1, hUV b.2⟩ r uV :=
    topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (B := bundleSubNZ F E U) (C := bundleSubNZ F E V)
      (f := fiberInclSub (F := F) (E := E) U b) (g := g2) (h := fiberInclSub (F := F) (E := E) V ⟨b.1, hUV b.2⟩)
      (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) r uV
  rw [h1, h2, h3]; exact huV ⟨b.1, hUV b.2⟩

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
private lemma hasThomProp_union {r : ℕ} {V W : Set B} (hV : IsOpen V) (hW : IsOpen W)
    (hTV : HasThomProp (F := F) (E := E) r V) (hTW : HasThomProp (F := F) (E := E) r W)
    (hTI : HasThomProp (F := F) (E := E) r (V ∩ W)) :
    HasThomProp (F := F) (E := E) r (V ∪ W) := by
  let Y := ↥(V ∪ W); let P : Set Y := {y | y.1 ∈ V}; let Q : Set Y := {y | y.1 ∈ W}
  have hP : IsOpen P := hV.preimage continuous_subtype_val; have hQ : IsOpen Q := hW.preimage continuous_subtype_val
  have hPQ : P ∪ Q = Set.univ := by ext ⟨b, hb⟩; simpa [P, Q] using hb
  let EY := bundleSub F E (V ∪ W); let π : C(EY, Y) := projSub (V ∪ W)
  let PE : Set EY := π ⁻¹' P; let QE : Set EY := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let A := bundleSubNZ F E (V ∪ W)
  let eP : ↥P ≃ₜ ↥V := subHomeo P V (fun _ => Iff.rfl) Set.subset_union_left
  let eQ : ↥Q ≃ₜ ↥W := subHomeo Q W (fun _ => Iff.rfl) Set.subset_union_right
  let eI : ↥(P ∩ Q) ≃ₜ ↥(V ∩ W) := subHomeo (P ∩ Q) (V ∩ W) (fun _ => Iff.rfl) (Set.inter_subset_left.trans Set.subset_union_left)
  let ePE : ↥PE ≃ₜ bundleSub F E V := subHomeo PE (Bundle.TotalSpace.proj ⁻¹' V) (fun _ => Iff.rfl) (Set.preimage_mono Set.subset_union_left)
  let eQE : ↥QE ≃ₜ bundleSub F E W := subHomeo QE (Bundle.TotalSpace.proj ⁻¹' W) (fun _ => Iff.rfl) (Set.preimage_mono Set.subset_union_right)
  let eIE : ↥(PE ∩ QE) ≃ₜ bundleSub F E (V ∩ W) := subHomeo (PE ∩ QE) (Bundle.TotalSpace.proj ⁻¹' (V ∩ W)) (fun _ => Iff.rfl) (Set.preimage_mono (Set.inter_subset_left.trans Set.subset_union_left))
  have hePE : ∀ p : ↥PE, p ∈ Subtype.val ⁻¹' A ↔ ePE p ∈ bundleSubNZ F E V := fun _ => Iff.rfl
  have heQE : ∀ p : ↥QE, p ∈ Subtype.val ⁻¹' A ↔ eQE p ∈ bundleSubNZ F E W := fun _ => Iff.rfl
  have heIE : ∀ p : ↥(PE ∩ QE), p ∈ Subtype.val ⁻¹' A ↔ eIE p ∈ bundleSubNZ F E (V ∩ W) := fun _ => Iff.rfl
  have hsubI : ∀ k < r, Subsingleton (topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) k) := fun k hk =>
    (topPairHomeomorphEquiv eIE heIE k).toEquiv.subsingleton_congr.mp (hTI.1 k hk)
  have hvan : ∀ k < r, Subsingleton (topRelCohomology EY A k) :=
    mvVanish hPE hQE hPQE A (fun k hk => (topPairHomeomorphEquiv ePE hePE k).toEquiv.subsingleton_congr.mp (hTV.1 k hk))
      (fun k hk => (topPairHomeomorphEquiv eQE heQE k).toEquiv.subsingleton_congr.mp (hTW.1 k hk)) hsubI
  rcases hTV.2 with ⟨uV, huV_nz, huV_bij⟩; rcases hTW.2 with ⟨uW, huW_nz, huW_bij⟩; rcases hTI.2 with ⟨uI, _, huI_bij⟩
  let uP := topPairHomeomorphEquiv ePE hePE r uV; let uQ := topPairHomeomorphEquiv eQE heQE r uW
  have hp_m : Set.MapsTo (mvInterP (P := PE) (Q := QE)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
  have hq_m : Set.MapsTo (mvInterQ (P := PE) (Q := QE)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
  have hP_eq := union_inter_agree Set.inter_subset_left ePE eIE (fun _ => rfl) (fun _ => rfl) (mvInterP (P := PE) (Q := QE)) (fun _ => rfl) hePE heIE hp_m uV uI huV_nz (huI_bij 0).2
  have hQ_eq := union_inter_agree Set.inter_subset_right eQE eIE (fun _ => rfl) (fun _ => rfl) (mvInterQ (P := PE) (Q := QE)) (fun _ => rfl) heQE heIE hq_m uW uI huW_nz (huI_bij 0).2
  have hdiff0 : mvDiff (P := PE) (Q := QE) A r (uP, uQ) = 0 := by
    change topRelCohomologyMap (mvInterP (P := PE) (Q := QE)) hp_m r uP + topRelCohomologyMap (mvInterQ (P := PE) (Q := QE)) hq_m r uQ = 0
    rw [(topPairHomeomorphEquiv eIE heIE r).symm.injective (hP_eq.trans hQ_eq.symm)]; exact zmod2_add_self_mod _
  rcases (by rw [← mv_exact_at_prod hPE hQE hPQE A r]; exact hdiff0 : (uP, uQ) ∈ LinearMap.range (mvRestr (P := PE) (Q := QE) A r)) with ⟨u, hu_restr⟩
  have huP : topRelCohomologyMap (mvInclP (P := PE)) (fun _ h => Set.mem_preimage.mp h) r u = uP := congrArg Prod.fst hu_restr
  have huQ : topRelCohomologyMap (mvInclQ (Q := QE)) (fun _ h => Set.mem_preimage.mp h) r u = uQ := congrArg Prod.snd hu_restr
  have huI : topRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u = topPairHomeomorphEquiv eIE heIE r uI := by
    rw [show topRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u =
      topRelCohomologyMap (mvInterP (P := PE) (Q := QE)) hp_m r uP from by rw [← huP]; exact (topRelCohomologyMap_comp_eq_t (fun _ => rfl) r u).symm]
    exact (topPairHomeomorphEquiv eIE heIE r).symm.injective (by rw [(topPairHomeomorphEquiv eIE heIE r).symm_apply_apply]; exact hP_eq)
  have hu_nz : ∀ b : Y, fiberRestrictSub (F := F) (E := E) (V ∪ W) b r u ≠ 0 := fun b => by
    rcases b.2 with hbV | hbW
    · let iVb : C(E b.1, ↥PE) := ⟨fun v => ⟨⟨Bundle.TotalSpace.mk' F b.1 v, Or.inl hbV⟩, hbV⟩, ((FiberBundle.continuous_totalSpaceMk F E b.1).subtype_mk _).subtype_mk _⟩
      rw [show fiberRestrictSub (F := F) (E := E) (V ∪ W) b r u = fiberRestrictSub (F := F) (E := E) V ⟨b.1, hbV⟩ r uV from
        ((topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := A) (f := iVb) (g := mvInclP (P := PE))
          (h := fiberInclSub (F := F) (E := E) (V ∪ W) b) (hf := fun _ h => h) (hg := fun _ h => Set.mem_preimage.mp h) (hh := fun _ h => h) (fun _ => rfl) r u).symm.trans
        (congrArg (topRelCohomologyMap (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) iVb (fun _ h => h) r) huP)).trans
        (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := bundleSubNZ F E V) (f := iVb) (g := ⟨ePE, ePE.continuous⟩)
          (h := fiberInclSub (F := F) (E := E) V ⟨b.1, hbV⟩) (hf := fun _ h => h) (hg := fun p hp => (hePE p).mp hp) (hh := fun _ h => h) (fun _ => rfl) r uV)]
      exact huV_nz ⟨b.1, hbV⟩
    · let iWb : C(E b.1, ↥QE) := ⟨fun v => ⟨⟨Bundle.TotalSpace.mk' F b.1 v, Or.inr hbW⟩, hbW⟩, ((FiberBundle.continuous_totalSpaceMk F E b.1).subtype_mk _).subtype_mk _⟩
      rw [show fiberRestrictSub (F := F) (E := E) (V ∪ W) b r u = fiberRestrictSub (F := F) (E := E) W ⟨b.1, hbW⟩ r uW from
        ((topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := A) (f := iWb) (g := mvInclQ (Q := QE))
          (h := fiberInclSub (F := F) (E := E) (V ∪ W) b) (hf := fun _ h => h) (hg := fun _ h => Set.mem_preimage.mp h) (hh := fun _ h => h) (fun _ => rfl) r u).symm.trans
        (congrArg (topRelCohomologyMap (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) iWb (fun _ h => h) r) huQ)).trans
        (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := bundleSubNZ F E W) (f := iWb) (g := ⟨eQE, eQE.continuous⟩)
          (h := fiberInclSub (F := F) (E := E) W ⟨b.1, hbW⟩) (hf := fun _ h => h) (hg := fun p hp => (heQE p).mp hp) (hh := fun _ h => h) (fun _ => rfl) r uW)]
      exact huW_nz ⟨b.1, hbW⟩
  refine ⟨hvan, u, hu_nz, fun m => ?_⟩
  have hbij := mvCupBijective hP hQ hPQ π A u hsubI
    (fun k => cupRel_bij_transport eP ePE hePE _ (projSub V) (fun _ => rfl) uV _ huP (huV_bij k))
    (fun k => cupRel_bij_transport eQ eQE heQE _ (projSub W) (fun _ => rfl) uW _ huQ (huW_bij k))
    (fun k => cupRel_bij_transport eI eIE heIE _ (projSub (V ∩ W)) (fun _ => rfl) uI _ huI (huI_bij k)) m
  have hcomp : (cupSub (F := F) (E := E) (V ∪ W) m u : _ → _) =
      (mvCupLM π A u m : _ → _) ∘ (topRelCohomologyEmptyEquiv Y m).symm := by funext x; simp [cupSub, mvCupLM]; rfl
  rw [hcomp]; exact hbij.comp (topRelCohomologyEmptyEquiv Y m).symm.bijective

/-- **General Mod-2 Thom Isomorphism Theorem** for a compact base `B` and rank-`r` real vector bundle. -/
theorem thomIsomorphism_exists_gen [CompactSpace B] {r : ℕ}
    (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) :
    (∀ k < r, Subsingleton (topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) k)) ∧
    ∃ u : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r,
      (∀ b : B, topRelCohomologyMap (A := {v | v ≠ 0}) (fiberIncl F E b) (fun _ h => h) r u ≠ 0) ∧
      (∀ u' : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r,
        (∀ b : B, topRelCohomologyMap (A := {v | v ≠ 0}) (fiberIncl F E b) (fun _ h => h) r u' ≠ 0) → u' = u) ∧
      (∀ m, Function.Bijective (thomCupMap F E m u)) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : B => (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet) (fun b _ => Set.mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩)
  have hlist : ∀ L : List B, IsOpen (⋃ b ∈ L, (trivializationAt F E b).baseSet) ∧
      HasThomProp (F := F) (E := E) r (⋃ b ∈ L, (trivializationAt F E b).baseSet) := fun L => by
    induction L with
    | nil => simp only [List.not_mem_nil, Set.iUnion_false, Set.iUnion_empty]; exact ⟨isOpen_empty, hasThomProp_empty (F := F) (E := E) r⟩
    | cons b L ih =>
      rw [show (⋃ x ∈ b :: L, (trivializationAt F E x).baseSet) = (trivializationAt F E b).baseSet ∪ (⋃ x ∈ L, (trivializationAt F E x).baseSet) by ext y; simp]
      exact ⟨(trivializationAt F E b).open_baseSet.union ih.1, hasThomProp_union (trivializationAt F E b).open_baseSet ih.1
        (hasThomProp_of_subset_triv eF h0 (trivializationAt F E b) Set.Subset.rfl) ih.2
        (hasThomProp_of_subset_triv eF h0 (trivializationAt F E b) Set.inter_subset_left)⟩
  have huniv : (⋃ b ∈ s.toList, (trivializationAt F E b).baseSet) = Set.univ := by
    ext b; simp only [Set.mem_iUnion, Finset.mem_toList, Set.mem_univ, iff_true]; have := hs (Set.mem_univ b); simpa using this
  rcases (huniv ▸ (hlist s.toList).2 : HasThomProp (F := F) (E := E) r Set.univ) with ⟨hvanU, uU, huU_nz, huU_bij⟩
  let eB : ↥(Set.univ : Set B) ≃ₜ B := ⟨⟨Subtype.val, fun b => ⟨b, trivial⟩, fun _ => rfl, fun _ => rfl⟩, continuous_subtype_val, continuous_id.subtype_mk _⟩
  let eE : Bundle.TotalSpace F E ≃ₜ bundleSub F E Set.univ := ⟨⟨fun p => ⟨p, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, continuous_id.subtype_mk _, continuous_subtype_val⟩
  have heE : ∀ p, p ∈ nonzeroSet F E ↔ eE p ∈ bundleSubNZ F E Set.univ := fun _ => Iff.rfl
  let u : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r := topPairHomeomorphEquiv eE heE r uU
  have hfib : ∀ (b : B) (w : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r),
      topRelCohomologyMap (A := {v | v ≠ 0}) (fiberIncl F E b) (fun _ h => h) r w =
        fiberRestrictSub (F := F) (E := E) Set.univ ⟨b, trivial⟩ r ((topPairHomeomorphEquiv eE heE r).symm w) := fun b w =>
    (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (f := fiberInclSub (F := F) (E := E) Set.univ ⟨b, trivial⟩)
      (g := ⟨eE.symm, eE.symm.continuous⟩) (h := fiberIncl F E b) (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) r w).symm
  have hbij : ∀ m, Function.Bijective (thomCupMap F E m u) := fun m => by
    have hfac : (thomCupMap F E m u : _ → _) =
        topPairHomeomorphEquiv eE heE (m + r) ∘ cupSub (F := F) (E := E) Set.univ m uU ∘ topCohomologyHomeoEquiv eB m := by
      funext x; simp only [Function.comp_apply, thomCupMap, cupSub, LinearMap.coe_mk, AddHom.coe_mk]
      rw [topPairHomeomorphEquiv_cupRelRight]; congr 2
      have h1 : Mod2CapProduct.cohomologyMap (topSSetMap ⟨eE, eE.continuous⟩) m
          (Mod2CapProduct.cohomologyMap (topSSetMap (projSub (F := F) (E := E) Set.univ)) m
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨eB, eB.continuous⟩) m x)) =
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) m x := by
        rw [topCohomologyMap_comp_eq_t (h := (projSub (F := F) (E := E) Set.univ).comp ⟨eE, eE.continuous⟩) (fun _ => rfl),
          topCohomologyMap_comp_eq_t (h := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) (fun _ => rfl)]
      exact h1.symm
    rw [hfac]; exact (topPairHomeomorphEquiv eE heE (m + r)).bijective.comp ((huU_bij m).comp (topCohomologyHomeoEquiv eB m).bijective)
  refine ⟨fun k hk => (topPairHomeomorphEquiv eE heE k).toEquiv.subsingleton_congr.mp (hvanU k hk), u,
    fun b => by rw [hfib, (topPairHomeomorphEquiv eE heE r).symm_apply_apply]; exact huU_nz ⟨b, trivial⟩,
    fun u' hu' => (topPairHomeomorphEquiv eE heE r).symm.injective (by
      rw [(topPairHomeomorphEquiv eE heE r).symm_apply_apply]
      exact thomClass_unique_of_surj uU _ (huU_bij 0).2 fun b => by rw [← hfib b.1 u']; exact hu' b.1),
    hbij⟩

end BundleInduction

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
