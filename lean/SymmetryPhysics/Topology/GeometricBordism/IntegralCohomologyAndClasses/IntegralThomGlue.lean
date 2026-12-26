/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralMayerVietoris
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralGLSign
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomGlueInduction

/-!
# Oriented Vector Bundles and Finite-Cover Mayer–Vietoris Induction over `ℤ`

Defines a continuous local orientation `BundleOrientation` on a rank-`r` real vector bundle
(a fiberwise choice of generator `ori b ∈ H^r(E_b, E_b \ {0}; ℤ)` matching constant `±1` signs
on local linear trivializations), together with the integral Thom cup map `intThomCupMap` and
the finite-cover Mayer–Vietoris gluing induction `intThomIsomorphism_exists_gen` over any compact
base space `B`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Continuous Bundle Orientations and Integral Thom Cup Map -/

private lemma intTopCohomologyMap_comp_eq_g {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))
private lemma intTopRelCohomologyMap_comp_eq_g {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))
private lemma intTopCohomologyMap_id_g {X : Type} [TopologicalSpace X] {f : C(X, X)} (hid : ∀ x, f x = x) (k : ℕ) (x : IntTopCohomology X k) :
    intTopCohomologyMap f k x = x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; exact hid _))))
private lemma intRelCohomologyCast_cancel_g {S : SSet.{0}} {A : S.Subcomplex} {k l : ℕ} (h : k = l) (z : IntRelCohomology S A k) :
    intRelCohomologyCast S A h.symm (intRelCohomologyCast S A h z) = z := by subst h; rfl
private lemma intTopRelCohomologyMap_cupRelRight_g {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) {p q : ℕ} (a : IntTopCohomology Y p) (x : IntTopRelCohomology Y B q) :
    intTopRelCohomologyMap f hf (p + q) (intCupRelRight (topSSet Y) (subspaceSubcomplex Y B) a x) =
      intCupRelRight (topSSet X) (subspaceSubcomplex X A) (intTopCohomologyMap f p a) (intTopRelCohomologyMap f hf q x) :=
  intRelCohomologyMap_intCupRelRight _ _ a x
lemma intTopPairHomeomorphEquiv_cupRelRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (e : X ≃ₜ Y) (he : ∀ x, x ∈ A ↔ e x ∈ B) {p q : ℕ} (a : IntTopCohomology Y p) (x : IntTopRelCohomology Y B q) :
    intTopPairHomeomorphEquiv e he (p + q) (intCupRelRight (topSSet Y) (subspaceSubcomplex Y B) a x) =
      intCupRelRight (topSSet X) (subspaceSubcomplex X A) (intTopCohomologyMap ⟨e, e.continuous⟩ p a) (intTopPairHomeomorphEquiv e he q x) :=
  intTopRelCohomologyMap_cupRelRight_g ⟨e, e.continuous⟩ (fun x hx => (he x).mp hx) a x

/-- Continuous local orientation on a rank-`r` real vector bundle `E → B`: a choice of fiber
generator `ori b ∈ H^r(E_b, E_b \ {0}; ℤ)` matching a constant sign `s ∈ {1, -1}` on a linear
trivialization around every point `b₀ : B`. -/
structure BundleOrientation {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) where
  ori : ∀ b : B, IntTopRelCohomology (E b) {v | v ≠ 0} r
  local_compat : ∀ b₀ : B,
    ∃ (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
      (_ : t.IsLinear ℝ) (s : ℤ),
      b₀ ∈ t.baseSet ∧ (s = 1 ∨ s = -1) ∧
      ∀ b (hb : b ∈ t.baseSet),
        ori b = s • intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero r)
          ⟨fun v => eF (t (Bundle.TotalSpace.mk' F b v)).2,
            eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
              (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact hb))⟩
          (fun v hv => by
            change eF (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0
            rw [← h0, ← t.linearEquivAt_apply (R := ℝ) b hb v]
            exact (t.linearEquivAt ℝ b hb).map_ne_zero_iff.mpr hv) r (intStdThomClass r)

/-- Restriction of an integral relative cohomology class on `(E, E \ 0)` to a single fiber `E b`. -/
def intFiberRestrict {B : Type} [TopologicalSpace B] {F : Type} [TopologicalSpace F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, Zero (E b)] [FiberBundle F E] {r : ℕ} (b : B) :
    IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r →ₗ[ℤ]
      IntTopRelCohomology (E b) {v | v ≠ 0} r :=
  intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := nonzeroSet F E) (fiberIncl F E b) (fun _ h => h) r

/-- The integral Thom cup-product map `Φ_m(u)(x) = π^* x ⌣ u`. -/
def intThomCupMap {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [∀ b, Zero (E b)] [FiberBundle F E]
    {r : ℕ} (m : ℕ) (u : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r) :
    IntTopCohomology B m →ₗ[ℤ] IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) (m + r) where
  toFun x := intCupRelRight (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E))
    (intTopCohomologyMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩ m x) u
  map_add' _ _ := by simp [map_add]
  map_smul' c x := by
    change intCupRelRight _ _ (intTopCohomologyMap _ m (c • x)) u = c • _
    rw [map_zsmul, map_zsmul]; rfl

/-! ### 2. Finite-Cover Mayer–Vietoris Induction over `ℤ` -/

section IntBundleInduction

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

private abbrev intBundleSub (F : Type) (E : B → Type) (U : Set B) : Type := ↥(Bundle.TotalSpace.proj ⁻¹' U : Set (Bundle.TotalSpace F E))
private abbrev intBundleSubNZ (F : Type) (E : B → Type) [∀ b, Zero (E b)] (U : Set B) : Set (intBundleSub F E U) := Subtype.val ⁻¹' nonzeroSet F E
private def intProjSub (U : Set B) : C(intBundleSub F E U, ↥U) := ⟨fun p => ⟨p.1.1, p.2⟩, ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk _⟩
private def intFiberInclSub (U : Set B) (b : ↥U) : C(E b.1, intBundleSub F E U) := ⟨fun v => ⟨Bundle.TotalSpace.mk' F b.1 v, b.2⟩, (FiberBundle.continuous_totalSpaceMk F E b.1).subtype_mk _⟩
private def intFiberRestrictSub (U : Set B) (b : ↥U) (r : ℕ) : IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) r →ₗ[ℤ] IntTopRelCohomology (E b.1) {v | v ≠ 0} r :=
  intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := intBundleSubNZ F E U) (intFiberInclSub (F := F) (E := E) U b) (fun _ h => h) r
private def intCupSub (U : Set B) {r : ℕ} (m : ℕ) (u : IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) r) :
    IntTopCohomology ↥U m →ₗ[ℤ] IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) (m + r) where
  toFun x := intCupRelRight (topSSet (intBundleSub F E U)) (subspaceSubcomplex (intBundleSub F E U) (intBundleSubNZ F E U)) (intTopCohomologyMap (intProjSub (F := F) (E := E) U) m x) u
  map_add' _ _ := by simp [map_add]
  map_smul' c x := by change intCupRelRight _ _ (intTopCohomologyMap _ m (c • x)) u = c • _; rw [map_zsmul, map_zsmul]; rfl
private def IntHasThomProp {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) (U : Set B) : Prop :=
  (∀ k, k < r → Subsingleton (IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) k)) ∧
  (∃ u : IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) r,
    (∀ b : ↥U, intFiberRestrictSub (F := F) (E := E) U b r u = O.ori b.1) ∧ (∀ m, Function.Bijective (intCupSub (F := F) (E := E) U m u)))

/-- If `c • O.ori b = O.ori b`, then `c = 1` (since `O.ori b` is a `ℤ`-generator of `H^r(E_b, E_b \ {0}; ℤ)`). -/
lemma bundleOrientation_smul_eq_self {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) (b : B) {c : ℤ} (hc : c • O.ori b = O.ori b) : c = 1 := by
  rcases O.local_compat b with ⟨t, ht, s, hb, hs, hcompat⟩
  let eb : E b ≃ₜ (Fin r → ℝ) := (t.continuousLinearEquivAt ℝ b hb).toHomeomorph.trans eF
  have heb : ∀ v : E b, v ∈ ({v | v ≠ 0} : Set (E b)) ↔ eb v ∈ finNonzero r := fun v => by
    simp only [Set.mem_ofPred_eq, finNonzero, eb, Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      ← h0, ne_eq, (t.continuousLinearEquivAt ℝ b hb).map_eq_zero_iff]
  have hori : O.ori b = s • intTopPairHomeomorphEquiv eb heb r (intStdThomClass r) := by rw [hcompat b hb]; congr 1
  rw [hori] at hc
  have h1 := congrArg (fun z => intStdThomEquivInt r ((intTopPairHomeomorphEquiv eb heb r).symm z)) hc
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, LinearEquiv.symm_apply_apply, intStdThomEquivInt_apply_std,
    smul_eq_mul, smul_eq_mul, mul_one] at h1
  rcases hs with rfl | rfl <;> omega

private lemma intThomClass_unique_of_surj {U : Set B} {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0)
    (u u' : IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) r)
    (hu : ∀ b : ↥U, intFiberRestrictSub (F := F) (E := E) U b r u = O.ori b.1)
    (hsurj : Function.Surjective (intCupSub (F := F) (E := E) U 0 u))
    (hu' : ∀ b : ↥U, intFiberRestrictSub (F := F) (E := E) U b r u' = O.ori b.1) : u' = u := by
  obtain ⟨x, hx⟩ := hsurj (intRelCohomologyCast _ _ (Nat.zero_add r).symm u')
  have hx1 : x = intCohomologyOne (topSSet ↥U) := by
    refine Quotient.inductionOn' x (fun α hα => congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun σ => ?_))) hx
    let b : ↥U := ((TopCat.of ↥U).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0)
    have hconst : intTopCohomologyMap (intFiberInclSub (F := F) (E := E) U b) 0
        (intTopCohomologyMap (intProjSub (F := F) (E := E) U) 0 (intCohomologyMk _ 0 α)) =
        α.1 σ • intCohomologyOne (topSSet (E b.1)) := by
      refine congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun _ => ?_))
      change α.1 _ = α.1 σ * 1; rw [mul_one]
      exact congrArg α.1 (((TopCat.of ↥U).toSSetObjEquiv (op ⦋0⦌)).injective (by
        ext t; have ht : t = stdSimplexVertex (k := 0) 0 := Subtype.ext (funext fun i => by
          fin_cases i; have h1 := t.2.2; have h2 := (stdSimplexVertex (k := 0) 0).2.2
          rw [Fin.sum_univ_one] at h1 h2; exact h1.trans h2.symm)
        rw [ht]; rfl))
    have hfb := congrArg (intFiberRestrictSub (F := F) (E := E) U b (0 + r)) hα
    have hcr := intTopRelCohomologyMap_cupRelRight_g (intFiberInclSub (F := F) (E := E) U b)
      (A := {v | v ≠ 0}) (B := intBundleSubNZ F E U) (fun _ h => h)
      (intTopCohomologyMap (intProjSub (F := F) (E := E) U) 0 (intCohomologyMk _ 0 α)) u
    have hfb' := hcr.symm.trans hfb
    change intCupRelRight _ _ _ (intFiberRestrictSub (F := F) (E := E) U b r u) = _ at hfb'
    have hsm : intCupRelRight (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0})
        (α.1 σ • intCohomologyOne (topSSet (E b.1))) (intFiberRestrictSub (F := F) (E := E) U b r u) =
        α.1 σ • intCupRelRight (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0})
          (intCohomologyOne (topSSet (E b.1))) (intFiberRestrictSub (F := F) (E := E) U b r u) :=
      congrArg (fun f : IntTopRelCohomology (E b.1) {v | v ≠ 0} r →ₗ[ℤ] _ => f (intFiberRestrictSub (F := F) (E := E) U b r u))
        (map_zsmul (intCupRelRight (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0})) (α.1 σ) (intCohomologyOne (topSSet (E b.1))))
    rw [hconst, hsm, intCupRelRight_one] at hfb'
    have hcast : ∀ {k l : ℕ} (hk : k = l) (z : IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) k),
        intFiberRestrictSub (F := F) (E := E) U b l (intRelCohomologyCast _ _ hk z) =
          intRelCohomologyCast (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0}) hk (intFiberRestrictSub (F := F) (E := E) U b k z) := by
      rintro _ _ rfl _; rfl
    change _ = intFiberRestrictSub (F := F) (E := E) U b (0 + r) (intRelCohomologyCast _ _ (Nat.zero_add r).symm u') at hfb'
    rw [hcast] at hfb'
    have h1 := congrArg (intRelCohomologyCast (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0}) (Nat.zero_add r)) hfb'
    rw [map_zsmul, intRelCohomologyCast_cancel_g (Nat.zero_add r).symm, intRelCohomologyCast_cancel_g (Nat.zero_add r).symm, hu b, hu' b] at h1
    exact bundleOrientation_smul_eq_self O b.1 h1
  rw [hx1] at hx
  have h1 : intCupSub (F := F) (E := E) U 0 u (intCohomologyOne (topSSet ↥U)) = intRelCohomologyCast _ _ (Nat.zero_add r).symm u := by
    change intCupRelRight _ _ (intTopCohomologyMap (intProjSub U) 0 (intCohomologyOne _)) u = _
    rw [show intTopCohomologyMap (intProjSub (F := F) (E := E) U) 0 (intCohomologyOne (topSSet ↥U)) = intCohomologyOne (topSSet (intBundleSub F E U)) from rfl, intCupRelRight_one]
  have h2 := congrArg (intRelCohomologyCast _ _ (Nat.zero_add r)) (h1.symm.trans hx)
  rw [intRelCohomologyCast_cancel_g (Nat.zero_add r).symm, intRelCohomologyCast_cancel_g (Nat.zero_add r).symm] at h2; exact h2.symm

private lemma isEmpty_intTopCohomology_subsingleton {X : Type} [TopologicalSpace X] [IsEmpty X] (k : ℕ) : Subsingleton (IntTopCohomology X k) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun σ => isEmptyElim (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexVertex 0))))⟩
private lemma isEmpty_intTopRelCohomology_subsingleton {X : Type} [TopologicalSpace X] [IsEmpty X] (A : Set X) (k : ℕ) : Subsingleton (IntTopRelCohomology X A k) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun σ => isEmptyElim (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexVertex 0))))⟩

private lemma intHasThomProp_empty {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) : IntHasThomProp O ∅ := by
  have : IsEmpty ↥(∅ : Set B) := ⟨fun b => b.2⟩; have : IsEmpty (intBundleSub F E ∅) := ⟨fun p => p.2⟩
  have := isEmpty_intTopCohomology_subsingleton (X := ↥(∅ : Set B)); have := isEmpty_intTopRelCohomology_subsingleton (X := intBundleSub F E ∅) (intBundleSubNZ F E ∅)
  exact ⟨fun k _ => isEmpty_intTopRelCohomology_subsingleton _ k, 0, fun b => False.elim b.2, fun _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

omit [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
private def intTrivBundleSubHomeo {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    {V : Set B} (hV : V ⊆ t.baseSet) : intBundleSub F E V ≃ₜ ↥V × (Fin r → ℝ) where
  toFun p := (⟨p.1.1, p.2⟩, eF (t p.1).2)
  invFun q := ⟨t.invFun (q.1.1, eF.symm q.2), by
    have hproj : (t.invFun (q.1.1, eF.symm q.2)).1 = q.1.1 := t.proj_symm_apply' (hV q.1.2)
    change (t.invFun (q.1.1, eF.symm q.2)).1 ∈ V; rw [hproj]; exact q.1.2⟩
  left_inv p := Subtype.ext (by
    have hps : p.1 ∈ t.source := by rw [t.mem_source]; exact hV p.2
    change t.invFun (p.1.1, eF.symm (eF (t p.1).2)) = p.1
    rw [eF.symm_apply_apply, show (p.1.1, (t p.1).2) = t p.1 from Prod.ext (t.proj_toFun p.1 hps).symm rfl]; exact t.left_inv hps)
  right_inv := fun ⟨⟨b, hb⟩, w⟩ => Prod.ext (Subtype.ext (t.proj_symm_apply' (hV hb)))
    (by have hinv : t (t.invFun (b, eF.symm w)) = (b, eF.symm w) := t.right_inv (by rw [t.mem_target]; exact hV hb)
        change eF (t (t.invFun (b, eF.symm w))).2 = w; rw [hinv]; exact eF.apply_symm_apply w)
  continuous_toFun := (((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk (fun p => p.2)).prodMk
    (eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous continuous_subtype_val (fun p => by rw [t.mem_source]; exact hV p.2)))
  continuous_invFun := (t.continuousOn_invFun.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk (eF.symm.continuous.comp continuous_snd))
    (fun q => by rw [t.mem_target]; exact hV q.1.2)).subtype_mk (fun q => by
      have hproj : (t.invFun (q.1.1, eF.symm q.2)).1 = q.1.1 := t.proj_symm_apply' (hV q.1.2)
      show (t.invFun (q.1.1, eF.symm q.2)).1 ∈ V; rw [hproj]; exact q.1.2)

private lemma intHasThomProp_of_subset_triv {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [t.IsLinear ℝ] (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcompat : ∀ b (hb : b ∈ t.baseSet), O.ori b = s • intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero r)
      ⟨fun v => eF (t (Bundle.TotalSpace.mk' F b v)).2,
        eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
          (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact hb))⟩
      (fun v hv => by change eF (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0; rw [← h0, ← t.linearEquivAt_apply (R := ℝ) b hb v]; exact (t.linearEquivAt ℝ b hb).map_ne_zero_iff.mpr hv) r (intStdThomClass r))
    {V : Set B} (hV : V ⊆ t.baseSet) : IntHasThomProp O V := by
  let e := intTrivBundleSubHomeo (F := F) (E := E) eF t hV
  have he : ∀ p : intBundleSub F E V, p ∈ intBundleSubNZ F E V ↔ e p ∈ Set.univ ×ˢ finNonzero r := fun p => by
    have hbp : p.1.1 ∈ t.baseSet := hV p.2
    have hlin : (t.linearEquivAt ℝ p.1.1 hbp) p.1.2 = (t p.1).2 := by rw [Bundle.Trivialization.linearEquivAt_apply]
    change p.1.2 ≠ 0 ↔ ((⟨p.1.1, p.2⟩ : ↥V), eF (t p.1).2) ∈ Set.univ ×ˢ finNonzero r
    simp only [Set.mem_prod, Set.mem_univ, true_and, finNonzero, Set.mem_ofPred_eq]
    rw [← h0, ← hlin, ne_eq, ne_eq, (t.linearEquivAt ℝ p.1.1 hbp).map_eq_zero_iff]
  refine ⟨fun k hk => (intTopPairHomeomorphEquiv e he k).toEquiv.subsingleton_congr.mp (intTrivialBundle_relCohomology_lt_subsingleton ↥V r k hk), ?_⟩
  let u0 : IntTopRelCohomology (intBundleSub F E V) (intBundleSubNZ F E V) r :=
    intTopPairHomeomorphEquiv e he r (intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero r) (B := finNonzero r) ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r))
  let u := s • u0
  refine ⟨u, fun b => ?_, fun m => ?_⟩
  · rw [map_zsmul, hcompat b.1 (hV b.2)]; congr 1; dsimp only [u0]
    exact Quotient.inductionOn' (intStdThomClass r) fun α => congrArg (intRelCohomologyMk (topSSet (E b.1)) (subspaceSubcomplex (E b.1) {v | v ≠ 0}) r)
      (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of (Fin r → ℝ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
  · have hfac : (intCupSub (F := F) (E := E) V m u : IntTopCohomology ↥V m → _) =
        (fun z => s • z) ∘ intTopPairHomeomorphEquiv e he (m + r) ∘ intTrivialBundleThomIso ↥V r m := by
      funext x; simp only [Function.comp_apply, intCupSub, LinearMap.coe_mk, AddHom.coe_mk, intTrivialBundleThomIso_apply, u]
      rw [map_zsmul, intTopPairHomeomorphEquiv_cupRelRight]; congr 1
      exact congrArg (fun a => intCupRelRight (topSSet (intBundleSub F E V)) (subspaceSubcomplex (intBundleSub F E V) (intBundleSubNZ F E V)) a u0)
        (intTopCohomologyMap_comp_eq_g (f := ⟨e, e.continuous⟩) (g := ⟨Prod.fst, continuous_fst⟩) (h := intProjSub (F := F) (E := E) V) (fun _ => rfl) m x).symm
    have hs_bij : Function.Bijective (fun z : IntTopRelCohomology (intBundleSub F E V) (intBundleSubNZ F E V) (m + r) => s • z) :=
      ⟨fun a b hab => by
        rcases hs with rfl | rfl
        · dsimp only at hab; rw [one_zsmul, one_zsmul] at hab; exact hab
        · dsimp only at hab; rw [neg_one_zsmul, neg_one_zsmul] at hab; exact neg_inj.mp hab,
       fun z => ⟨s • z, by
        rcases hs with rfl | rfl
        · dsimp only; rw [one_zsmul, one_zsmul]
        · dsimp only; rw [neg_one_zsmul, neg_one_zsmul, neg_neg]⟩⟩
    rw [hfac]; exact hs_bij.comp ((intTopPairHomeomorphEquiv e he (m + r)).bijective.comp (intTrivialBundleThomIso ↥V r m).bijective)

private def intSubHomeo {X : Type} [TopologicalSpace X] {U : Set X} (S : Set ↥U) (T : Set X) (hST : ∀ x : ↥U, x ∈ S ↔ x.1 ∈ T) (hTU : T ⊆ U) : ↥S ≃ₜ ↥T where
  toFun y := ⟨y.1.1, (hST y.1).mp y.2⟩; invFun y := ⟨⟨y.1, hTU y.2⟩, (hST ⟨y.1, hTU y.2⟩).mpr y.2⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _; continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
private def intTopCohomologyHomeoEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (m : ℕ) : IntTopCohomology Y m ≃ₗ[ℤ] IntTopCohomology X m where
  toFun := intTopCohomologyMap ⟨e, e.continuous⟩ m; invFun := intTopCohomologyMap ⟨e.symm, e.symm.continuous⟩ m; map_add' := map_add _; map_smul' := map_smul _
  left_inv z := (intTopCohomologyMap_comp_eq_g (h := ContinuousMap.id _) (fun _ => e.apply_symm_apply _) m z).trans (intTopCohomologyMap_id_g (fun _ => rfl) m z)
  right_inv z := (intTopCohomologyMap_comp_eq_g (h := ContinuousMap.id _) (fun _ => e.symm_apply_apply _) m z).trans (intTopCohomologyMap_id_g (fun _ => rfl) m z)
private def intMvCupLM {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : IntTopRelCohomology EY A r) (k : ℕ) :
    IntTopRelCohomology Y ∅ k →ₗ[ℤ] IntTopRelCohomology EY A (k + r) where
  toFun x := intCupRelRight (topSSet EY) (subspaceSubcomplex EY A) (intTopCohomologyMap π k (intTopRelCohomologyEmptyEquiv Y k x)) u
  map_add' _ _ := by simp [map_add]
  map_smul' c x := by change intCupRelRight _ _ (intTopCohomologyMap π k (intTopRelCohomologyEmptyEquiv Y k (c • x))) u = c • _; rw [map_zsmul, map_zsmul, map_zsmul]; rfl
private abbrev intMvSubProj {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (π : C(EY, Y)) (S : Set Y) : C(↥(π ⁻¹' S), ↥S) :=
  ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
private lemma intEmptyEquiv_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : Set.MapsTo f (∅ : Set X) (∅ : Set Y)) (k : ℕ) (x : IntTopRelCohomology Y ∅ k) :
    intTopCohomologyMap f k (intTopRelCohomologyEmptyEquiv Y k x) = intTopRelCohomologyEmptyEquiv X k (intTopRelCohomologyMap f hf k x) :=
  Quotient.inductionOn' x fun α => by
    change intTopCohomologyMap f k (intTopRelCohomologyEmptyEquiv Y k (intRelCohomologyMk _ _ k α)) = intTopRelCohomologyEmptyEquiv X k (intRelCohomologyMk _ _ k _)
    simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]; rfl

private lemma intMvCup_natural {X₁ X₂ E₁ E₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace E₁] [TopologicalSpace E₂]
    {A₁ : Set E₁} {A₂ : Set E₂} (fX : C(X₁, X₂)) (fE : C(E₁, E₂)) (hfE : Set.MapsTo fE A₁ A₂)
    (π₁ : C(E₁, X₁)) (π₂ : C(E₂, X₂)) (hπ : ∀ p, fX (π₁ p) = π₂ (fE p)) {r : ℕ}
    (u : IntTopRelCohomology E₂ A₂ r) (k : ℕ) (x : IntTopRelCohomology X₂ ∅ k) :
    intTopRelCohomologyMap fE hfE (k + r) (intMvCupLM π₂ A₂ u k x) =
      intMvCupLM π₁ A₁ (intTopRelCohomologyMap fE hfE r u) k (intTopRelCohomologyMap fX (fun _ h => False.elim h) k x) := by
  dsimp only [intMvCupLM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [intTopRelCohomologyMap_cupRelRight_g]
  congr 1
  rw [intTopCohomologyMap_comp_eq_g (h := π₂.comp fE) (fun _ => rfl),
    ← intTopCohomologyMap_comp_eq_g (f := π₁) (g := fX) (h := π₂.comp fE) hπ,
    intEmptyEquiv_natural fX (fun _ h => False.elim h) k x]

private lemma intMvCup_sq1 {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] {P Q : Set Y}
    (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : IntTopRelCohomology EY A r) (k : ℕ) (x : IntTopRelCohomology Y ∅ k) :
    intMvRestr (P := π ⁻¹' P) (Q := π ⁻¹' Q) A (k + r) (intMvCupLM π A u k x) =
      LinearMap.prodMap (intMvCupLM (intMvSubProj π P) (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (intMvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) r u) k)
        (intMvCupLM (intMvSubProj π Q) (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (intMvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) r u) k)
        (intMvRestr (P := P) (Q := Q) ∅ k x) :=
  Prod.ext (intMvCup_natural (intMvInclP (P := P)) (intMvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) (intMvSubProj π P) π (fun _ => rfl) u k x)
    (intMvCup_natural (intMvInclQ (Q := Q)) (intMvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) (intMvSubProj π Q) π (fun _ => rfl) u k x)

private lemma intMvCup_sq2 {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] {P Q : Set Y}
    (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : IntTopRelCohomology EY A r) (k : ℕ)
    (xy : IntTopRelCohomology ↥P (Subtype.val ⁻¹' (∅ : Set Y)) k × IntTopRelCohomology ↥Q (Subtype.val ⁻¹' (∅ : Set Y)) k) :
    intMvDiff (P := π ⁻¹' P) (Q := π ⁻¹' Q) A (k + r)
      (LinearMap.prodMap (intMvCupLM (intMvSubProj π P) (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (intMvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) r u) k)
        (intMvCupLM (intMvSubProj π Q) (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (intMvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) r u) k) xy) =
      intMvCupLM (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
        (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), EY)) (fun _ h => Set.mem_preimage.mp h) r u) k
        (intMvDiff (P := P) (Q := Q) ∅ k xy) := by
  rcases xy with ⟨x, y⟩; let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let uP := intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (intMvInclP (P := PE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uQ := intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (intMvInclQ (Q := QE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uI := intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u
  have h1 := (intMvCup_natural (A₁ := Subtype.val ⁻¹' A) (intMvInterP (P := P) (Q := Q)) (intMvInterP (P := PE) (Q := QE)) (fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)) πI (intMvSubProj π P) (fun _ => rfl) uP k x).trans
    (congrArg (fun w => intMvCupLM πI (Subtype.val ⁻¹' A) w k _)
      (intTopRelCohomologyMap_comp_eq_g (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' A) (C := A)
        (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h => Set.mem_preimage.mp h) (fun _ => rfl) r u))
  have h2 := (intMvCup_natural (A₁ := Subtype.val ⁻¹' A) (intMvInterQ (P := P) (Q := Q)) (intMvInterQ (P := PE) (Q := QE)) (fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)) πI (intMvSubProj π Q) (fun _ => rfl) uQ k y).trans
    (congrArg (fun w => intMvCupLM πI (Subtype.val ⁻¹' A) w k _)
      (intTopRelCohomologyMap_comp_eq_g (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' A) (C := A)
        (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h => Set.mem_preimage.mp h) (fun _ => rfl) r u))
  exact (congrArg₂ (· - ·) h1 h2).trans (map_sub (intMvCupLM πI (Subtype.val ⁻¹' A) uI k) _ _).symm

/-- Integral Mayer–Vietoris Five Lemma for `intCupRelRight` along a continuous projection `π : EY → Y`. -/
private lemma intMvCupBijective {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] {P Q : Set Y}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (π : C(EY, Y)) (A : Set EY) {r : ℕ} (u : IntTopRelCohomology EY A r)
    (hvanI : ∀ k < r, Subsingleton (IntTopRelCohomology ↥(π ⁻¹' P ∩ π ⁻¹' Q) (Subtype.val ⁻¹' A) k))
    (hP_bij : ∀ m, Function.Bijective (intMvCupLM (intMvSubProj π P) (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (intMvInclP (P := π ⁻¹' P)) (fun _ h => Set.mem_preimage.mp h) r u) m))
    (hQ_bij : ∀ m, Function.Bijective (intMvCupLM (intMvSubProj π Q) (Subtype.val ⁻¹' A) (intTopRelCohomologyMap (intMvInclQ (Q := π ⁻¹' Q)) (fun _ h => Set.mem_preimage.mp h) r u) m))
    (hI_bij : ∀ m, Function.Bijective (intMvCupLM (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
      (Subtype.val ⁻¹' A) (intTopRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) r u) m)) (m : ℕ) :
    Function.Bijective (intMvCupLM π A u m) := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let uP := intTopRelCohomologyMap (intMvInclP (P := PE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uQ := intTopRelCohomologyMap (intMvInclQ (Q := QE)) (fun _ h => Set.mem_preimage.mp h) r u
  let uI := intTopRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u
  let ΦY (k : ℕ) := intMvCupLM π A u k; let ΦP (k : ℕ) := intMvCupLM (intMvSubProj π P) (Subtype.val ⁻¹' A) uP k
  let ΦQ (k : ℕ) := intMvCupLM (intMvSubProj π Q) (Subtype.val ⁻¹' A) uQ k; let ΦPQ (k : ℕ) := LinearMap.prodMap (ΦP k) (ΦQ k)
  let ΦI (k : ℕ) := intMvCupLM πI (Subtype.val ⁻¹' A) uI k
  have hΦPQ_bij : ∀ k, Function.Bijective (ΦPQ k) := fun k =>
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext ((hP_bij k).1 (congrArg Prod.fst h)) ((hQ_bij k).1 (congrArg Prod.snd h)),
     fun ⟨a, b⟩ => let ⟨x, hx⟩ := (hP_bij k).2 a; let ⟨y, hy⟩ := (hQ_bij k).2 b; ⟨(x, y), Prod.ext hx hy⟩⟩
  have hsq1 : ∀ k x, intMvRestr (P := PE) (Q := QE) A (k + r) (ΦY k x) = ΦPQ k (intMvRestr (P := P) (Q := Q) ∅ k x) := intMvCup_sq1 π A u
  have hsq2 : ∀ k xy, intMvDiff (P := PE) (Q := QE) A (k + r) (ΦPQ k xy) = ΦI k (intMvDiff (P := P) (Q := Q) ∅ k xy) := intMvCup_sq2 π A u
  cases m with
  | zero =>
    have hRestr_inj : Function.Injective (intMvRestr (P := PE) (Q := QE) A (0 + r)) := by
      cases r with
      | zero => exact intMvRestr_zero_inj hPE hQE hPQE A
      | succ r' =>
        rw [Nat.zero_add]; have := hvanI r' (Nat.lt_succ_self r'); intro a b hab
        have hker : a - b ∈ LinearMap.ker (intMvRestr (P := PE) (Q := QE) A (r' + 1)) := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
        rw [intMv_exact_at_union hPE hQE hPQE A r'] at hker; rcases hker with ⟨z, hz⟩
        rw [Subsingleton.elim z 0, map_zero] at hz; exact sub_eq_zero.mp hz.symm
    refine ⟨fun x₁ x₂ hx => intMvRestr_zero_inj hP hQ hPQ ∅ ((hΦPQ_bij 0).1 (by rw [← hsq1, ← hsq1, hx])), fun z => ?_⟩
    obtain ⟨xy, hxy⟩ := (hΦPQ_bij 0).2 (intMvRestr (P := PE) (Q := QE) A (0 + r) z)
    have hker : xy ∈ LinearMap.ker (intMvDiff (P := P) (Q := Q) ∅ 0) := by
      rw [LinearMap.mem_ker]; apply (hI_bij 0).1; rw [← hsq2, hxy, map_zero]
      have h0 : intMvRestr (P := PE) (Q := QE) A (0 + r) z ∈ LinearMap.ker (intMvDiff (P := PE) (Q := QE) A (0 + r)) := by
        rw [intMv_exact_at_prod hPE hQE hPQE A (0 + r)]; exact ⟨z, rfl⟩
      exact h0
    rw [intMv_exact_at_prod hP hQ hPQ ∅ 0] at hker; rcases hker with ⟨x, hx⟩
    exact ⟨x, hRestr_inj ((hsq1 0 x).trans (by rw [hx, hxy]))⟩
  | succ m' =>
    have hm_eq : (m' + r) + 1 = (m' + 1) + r := by omega
    let δE : IntTopRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) (m' + r) →ₗ[ℤ] IntTopRelCohomology EY A ((m' + 1) + r) :=
      (intRelCohomologyCast (topSSet EY) (subspaceSubcomplex EY A) hm_eq).comp (intMvDelta hPE hQE hPQE A (m' + r))
    have hδE_ker : LinearMap.ker δE = LinearMap.range (intMvDiff (P := PE) (Q := QE) A (m' + r)) := by
      ext z; rw [LinearMap.mem_ker, ← intMv_exact_at_inter hPE hQE hPQE A (m' + r), LinearMap.mem_ker]
      exact ⟨fun h => by dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
                         have := congrArg (intRelCohomologyCast _ _ hm_eq.symm) h; rw [map_zero, intRelCohomologyCast_cancel_g] at this; exact this,
        fun h => by dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [h, map_zero]⟩
    have hcomm : ∀ {k l : ℕ} (hk : k = l) (w : IntTopRelCohomology EY A k),
        intMvRestr (P := PE) (Q := QE) A l (intRelCohomologyCast _ _ hk w) =
          (intRelCohomologyCast _ _ hk (intMvRestr (P := PE) (Q := QE) A k w).1, intRelCohomologyCast _ _ hk (intMvRestr (P := PE) (Q := QE) A k w).2) := by
      rintro _ _ rfl _; rfl
    have hδE_rng : LinearMap.ker (intMvRestr (P := PE) (Q := QE) A ((m' + 1) + r)) = LinearMap.range δE := by
      ext z; constructor
      · intro hz
        have hz' : intRelCohomologyCast (topSSet EY) (subspaceSubcomplex EY A) hm_eq.symm z ∈ LinearMap.ker (intMvRestr (P := PE) (Q := QE) A ((m' + r) + 1)) := by
          rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hz, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl
        rw [intMv_exact_at_union hPE hQE hPQE A (m' + r)] at hz'; rcases hz' with ⟨w, hw⟩
        exact ⟨w, by dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [hw, intRelCohomologyCast_cancel_g]⟩
      · rintro ⟨w, rfl⟩
        have h0 : intMvRestr (P := PE) (Q := QE) A ((m' + r) + 1) (intMvDelta hPE hQE hPQE A (m' + r) w) = 0 := by
          rw [← LinearMap.mem_ker, intMv_exact_at_union hPE hQE hPQE A (m' + r)]; exact ⟨w, rfl⟩
        rw [LinearMap.mem_ker]; dsimp only [δE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        generalize intMvDelta hPE hQE hPQE A (m' + r) w = y at h0 ⊢
        rw [hcomm, h0, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl
    have hsq_delta : ∀ x : IntTopRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' (∅ : Set Y)) m',
        ΦY (m' + 1) (intMvDelta hP hQ hPQ ∅ m' x) = δE (ΦI m' x) := fun x => by
      dsimp only [δE, ΦY, ΦI, intMvCupLM, uI, πI, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact (intMvDelta_cupRelRight hP hQ hPQ π A u x).symm
    exact fiveLemmaZ
      (intMvDiff (P := P) (Q := Q) ∅ m') (intMvDelta hP hQ hPQ ∅ m') (intMvRestr (P := P) (Q := Q) ∅ (m' + 1)) (intMvDiff (P := P) (Q := Q) ∅ (m' + 1))
      (intMvDiff (P := PE) (Q := QE) A (m' + r)) δE (intMvRestr (P := PE) (Q := QE) A ((m' + 1) + r)) (intMvDiff (P := PE) (Q := QE) A ((m' + 1) + r))
      (ΦPQ m') (ΦI m') (ΦY (m' + 1)) (ΦPQ (m' + 1)) (ΦI (m' + 1))
      (fun xy => hsq2 m' xy) (fun x => (hsq_delta x).symm) (fun x => hsq1 (m' + 1) x) (fun xy => hsq2 (m' + 1) xy)
      (intMv_exact_at_inter hP hQ hPQ ∅ m') (intMv_exact_at_union hP hQ hPQ ∅ m') (intMv_exact_at_prod hP hQ hPQ ∅ (m' + 1))
      hδE_ker hδE_rng (intMv_exact_at_prod hPE hQE hPQE A ((m' + 1) + r)) (hΦPQ_bij m') (hI_bij m') (hΦPQ_bij (m' + 1)) (hI_bij (m' + 1))

private lemma intCupRel_bij_transport {X₁ X₂ E₁ E₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace E₁] [TopologicalSpace E₂] {A₁ : Set E₁} {A₂ : Set E₂} {r m : ℕ}
    (eX : X₁ ≃ₜ X₂) (eE : E₁ ≃ₜ E₂) (heE : ∀ p, p ∈ A₁ ↔ eE p ∈ A₂)
    (π₁ : C(E₁, X₁)) (π₂ : C(E₂, X₂)) (hπ : ∀ p, eX (π₁ p) = π₂ (eE p))
    (u₂ : IntTopRelCohomology E₂ A₂ r) (u₁ : IntTopRelCohomology E₁ A₁ r)
    (hu : u₁ = intTopPairHomeomorphEquiv eE heE r u₂)
    (hbij : Function.Bijective (fun x : IntTopCohomology X₂ m =>
      intCupRelRight (topSSet E₂) (subspaceSubcomplex E₂ A₂) (intTopCohomologyMap π₂ m x) u₂)) :
    Function.Bijective (intMvCupLM π₁ A₁ u₁ m) := by
  have hfac : (intMvCupLM π₁ A₁ u₁ m : _ → _) =
      intTopPairHomeomorphEquiv eE heE (m + r) ∘
        (fun y : IntTopCohomology X₂ m => intCupRelRight (topSSet E₂) (subspaceSubcomplex E₂ A₂) (intTopCohomologyMap π₂ m y) u₂) ∘
        (intTopCohomologyHomeoEquiv eX m).symm ∘ intTopRelCohomologyEmptyEquiv X₁ m := by
    funext x; simp only [Function.comp_apply, intMvCupLM, LinearMap.coe_mk, AddHom.coe_mk, hu]
    rw [intTopPairHomeomorphEquiv_cupRelRight]; congr 2
    exact ((intTopCohomologyMap_comp_eq_g (h := π₂.comp ⟨eE, eE.continuous⟩) (fun _ => rfl) m _).trans
      (intTopCohomologyMap_comp_eq_g (h := π₁) (fun p => by change eX.symm (π₂ (eE p)) = π₁ p; rw [← hπ p, eX.symm_apply_apply]) m _)).symm
  rw [hfac]; exact (intTopPairHomeomorphEquiv eE heE (m + r)).bijective.comp
    (hbij.comp ((intTopCohomologyHomeoEquiv eX m).symm.bijective.comp (intTopRelCohomologyEmptyEquiv X₁ m).bijective))

private lemma intMvVanish {EY : Type} [TopologicalSpace EY] {PE QE : Set EY}
    (hPE : IsOpen PE) (hQE : IsOpen QE) (hPQE : PE ∪ QE = Set.univ) (A : Set EY) {r : ℕ}
    (hP : ∀ k < r, Subsingleton (IntTopRelCohomology ↥PE (Subtype.val ⁻¹' A) k))
    (hQ : ∀ k < r, Subsingleton (IntTopRelCohomology ↥QE (Subtype.val ⁻¹' A) k))
    (hI : ∀ k < r, Subsingleton (IntTopRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) k)) :
    ∀ k < r, Subsingleton (IntTopRelCohomology EY A k) := fun k hk => by
  cases k with
  | zero => have := hP 0 hk; have := hQ 0 hk; exact ⟨fun _ _ => intMvRestr_zero_inj hPE hQE hPQE A (Subsingleton.elim _ _)⟩
  | succ k' =>
    have := hP (k' + 1) hk; have := hQ (k' + 1) hk; have := hI k' (Nat.lt_of_succ_lt hk)
    refine ⟨fun a b => ?_⟩
    have h0 : a - b ∈ LinearMap.ker (intMvRestr (P := PE) (Q := QE) A (k' + 1)) := Subsingleton.elim _ _
    rw [intMv_exact_at_union hPE hQE hPQE A k'] at h0; rcases h0 with ⟨z, hz⟩
    rw [Subsingleton.elim z 0, map_zero] at hz; exact sub_eq_zero.mp hz.symm

private lemma intUnion_inter_agree {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) {V W U : Set B} {SP SI : Set (intBundleSub F E W)} (hUV : U ⊆ V)
    (eP : ↥SP ≃ₜ intBundleSub F E V) (eI : ↥SI ≃ₜ intBundleSub F E U)
    (hvalP : ∀ p, (eP p).1 = p.1.1) (hvalI : ∀ p, (eI p).1 = p.1.1)
    (j : C(↥SI, ↥SP)) (hj : ∀ p, (j p).1 = p.1)
    (heP : ∀ p : ↥SP, p ∈ Subtype.val ⁻¹' intBundleSubNZ F E W ↔ eP p ∈ intBundleSubNZ F E V)
    (heI : ∀ p : ↥SI, p ∈ Subtype.val ⁻¹' intBundleSubNZ F E W ↔ eI p ∈ intBundleSubNZ F E U)
    (hj_m : Set.MapsTo j (Subtype.val ⁻¹' intBundleSubNZ F E W) (Subtype.val ⁻¹' intBundleSubNZ F E W))
    (uV : IntTopRelCohomology (intBundleSub F E V) (intBundleSubNZ F E V) r)
    (uU : IntTopRelCohomology (intBundleSub F E U) (intBundleSubNZ F E U) r)
    (huV : ∀ b : ↥V, intFiberRestrictSub (F := F) (E := E) V b r uV = O.ori b.1)
    (huU : ∀ b : ↥U, intFiberRestrictSub (F := F) (E := E) U b r uU = O.ori b.1)
    (hsurj : Function.Surjective (intCupSub (F := F) (E := E) U 0 uU)) :
    (intTopPairHomeomorphEquiv eI heI r).symm (intTopRelCohomologyMap j hj_m r (intTopPairHomeomorphEquiv eP heP r uV)) = uU := by
  refine intThomClass_unique_of_surj O uU _ huU hsurj fun b => ?_
  let g1 : C(↥SI, intBundleSub F E V) := ⟨fun p => eP (j p), eP.continuous.comp j.continuous⟩
  let g2 : C(intBundleSub F E U, intBundleSub F E V) := ⟨fun p => ⟨p.1, hUV p.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hg1 : Set.MapsTo g1 (Subtype.val ⁻¹' intBundleSubNZ F E W) (intBundleSubNZ F E V) := fun p hp => (heP (j p)).mp (hj_m hp)
  have h1 := intTopRelCohomologyMap_comp_eq_g (f := j) (g := ⟨eP, eP.continuous⟩) (h := g1) (hf := hj_m) (hg := fun p hp => (heP p).mp hp) (hh := hg1) (fun _ => rfl) r uV
  have h2 := intTopRelCohomologyMap_comp_eq_g (A := intBundleSubNZ F E U) (B := Subtype.val ⁻¹' intBundleSubNZ F E W) (C := intBundleSubNZ F E V)
    (f := ⟨eI.symm, eI.symm.continuous⟩) (g := g1) (h := g2)
    (hf := fun p hp => (heI _).mpr (by simpa [eI.apply_symm_apply] using hp)) (hg := hg1) (hh := fun _ h => h)
    (fun p => Subtype.ext (by change (eP (j (eI.symm p))).1 = p.1; rw [hvalP, hj, ← hvalI]; exact congrArg Subtype.val (eI.apply_symm_apply p))) r uV
  have h3 := intTopRelCohomologyMap_comp_eq_g (A := {v | v ≠ 0}) (B := intBundleSubNZ F E U) (C := intBundleSubNZ F E V)
    (f := intFiberInclSub (F := F) (E := E) U b) (g := g2) (h := intFiberInclSub (F := F) (E := E) V ⟨b.1, hUV b.2⟩)
    (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) r uV
  rw [show intTopRelCohomologyMap j hj_m r (intTopPairHomeomorphEquiv eP heP r uV) = intTopRelCohomologyMap g1 hg1 r uV from h1,
    show (intTopPairHomeomorphEquiv eI heI r).symm (intTopRelCohomologyMap g1 hg1 r uV) = intTopRelCohomologyMap g2 (fun _ h => h) r uV from h2]
  exact h3.trans (huV ⟨b.1, hUV b.2⟩)

private lemma intHasThomProp_union {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) {V W : Set B} (hV : IsOpen V) (hW : IsOpen W)
    (hTV : IntHasThomProp O V) (hTW : IntHasThomProp O W) (hTI : IntHasThomProp O (V ∩ W)) :
    IntHasThomProp O (V ∪ W) := by
  let Y := ↥(V ∪ W); let P : Set Y := {y | y.1 ∈ V}; let Q : Set Y := {y | y.1 ∈ W}
  have hP : IsOpen P := hV.preimage continuous_subtype_val; have hQ : IsOpen Q := hW.preimage continuous_subtype_val
  have hPQ : P ∪ Q = Set.univ := by ext ⟨b, hb⟩; simpa [P, Q] using hb
  let EY := intBundleSub F E (V ∪ W); let π : C(EY, Y) := intProjSub (V ∪ W)
  let PE : Set EY := π ⁻¹' P; let QE : Set EY := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let A := intBundleSubNZ F E (V ∪ W)
  let eP : ↥P ≃ₜ ↥V := intSubHomeo P V (fun _ => Iff.rfl) Set.subset_union_left
  let eQ : ↥Q ≃ₜ ↥W := intSubHomeo Q W (fun _ => Iff.rfl) Set.subset_union_right
  let eI : ↥(P ∩ Q) ≃ₜ ↥(V ∩ W) := intSubHomeo (P ∩ Q) (V ∩ W) (fun _ => Iff.rfl) (Set.inter_subset_left.trans Set.subset_union_left)
  let ePE : ↥PE ≃ₜ intBundleSub F E V := intSubHomeo PE (Bundle.TotalSpace.proj ⁻¹' V) (fun _ => Iff.rfl) (Set.preimage_mono Set.subset_union_left)
  let eQE : ↥QE ≃ₜ intBundleSub F E W := intSubHomeo QE (Bundle.TotalSpace.proj ⁻¹' W) (fun _ => Iff.rfl) (Set.preimage_mono Set.subset_union_right)
  let eIE : ↥(PE ∩ QE) ≃ₜ intBundleSub F E (V ∩ W) := intSubHomeo (PE ∩ QE) (Bundle.TotalSpace.proj ⁻¹' (V ∩ W)) (fun _ => Iff.rfl) (Set.preimage_mono (Set.inter_subset_left.trans Set.subset_union_left))
  have hePE : ∀ p : ↥PE, p ∈ Subtype.val ⁻¹' A ↔ ePE p ∈ intBundleSubNZ F E V := fun _ => Iff.rfl
  have heQE : ∀ p : ↥QE, p ∈ Subtype.val ⁻¹' A ↔ eQE p ∈ intBundleSubNZ F E W := fun _ => Iff.rfl
  have heIE : ∀ p : ↥(PE ∩ QE), p ∈ Subtype.val ⁻¹' A ↔ eIE p ∈ intBundleSubNZ F E (V ∩ W) := fun _ => Iff.rfl
  have hsubI : ∀ k < r, Subsingleton (IntTopRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' A) k) := fun k hk =>
    (intTopPairHomeomorphEquiv eIE heIE k).toEquiv.subsingleton_congr.mp (hTI.1 k hk)
  have hvan : ∀ k < r, Subsingleton (IntTopRelCohomology EY A k) :=
    intMvVanish hPE hQE hPQE A (fun k hk => (intTopPairHomeomorphEquiv ePE hePE k).toEquiv.subsingleton_congr.mp (hTV.1 k hk))
      (fun k hk => (intTopPairHomeomorphEquiv eQE heQE k).toEquiv.subsingleton_congr.mp (hTW.1 k hk)) hsubI
  rcases hTV.2 with ⟨uV, huV_ori, huV_bij⟩; rcases hTW.2 with ⟨uW, huW_ori, huW_bij⟩; rcases hTI.2 with ⟨uI, huI_ori, huI_bij⟩
  let uP := intTopPairHomeomorphEquiv ePE hePE r uV; let uQ := intTopPairHomeomorphEquiv eQE heQE r uW
  have hp_m : Set.MapsTo (intMvInterP (P := PE) (Q := QE)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
  have hq_m : Set.MapsTo (intMvInterQ (P := PE) (Q := QE)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
  have hP_eq := intUnion_inter_agree O Set.inter_subset_left ePE eIE (fun _ => rfl) (fun _ => rfl) (intMvInterP (P := PE) (Q := QE)) (fun _ => rfl) hePE heIE hp_m uV uI huV_ori huI_ori (huI_bij 0).2
  have hQ_eq := intUnion_inter_agree O Set.inter_subset_right eQE eIE (fun _ => rfl) (fun _ => rfl) (intMvInterQ (P := PE) (Q := QE)) (fun _ => rfl) heQE heIE hq_m uW uI huW_ori huI_ori (huI_bij 0).2
  have hdiff0 : intMvDiff (P := PE) (Q := QE) A r (uP, uQ) = 0 := by
    change intTopRelCohomologyMap (intMvInterP (P := PE) (Q := QE)) hp_m r uP - intTopRelCohomologyMap (intMvInterQ (P := PE) (Q := QE)) hq_m r uQ = 0
    rw [(intTopPairHomeomorphEquiv eIE heIE r).symm.injective (hP_eq.trans hQ_eq.symm), sub_self]
  rcases (by rw [← intMv_exact_at_prod hPE hQE hPQE A r]; exact hdiff0 : (uP, uQ) ∈ LinearMap.range (intMvRestr (P := PE) (Q := QE) A r)) with ⟨u, hu_restr⟩
  have huP : intTopRelCohomologyMap (intMvInclP (P := PE)) (fun _ h => Set.mem_preimage.mp h) r u = uP := congrArg Prod.fst hu_restr
  have huQ : intTopRelCohomologyMap (intMvInclQ (Q := QE)) (fun _ h => Set.mem_preimage.mp h) r u = uQ := congrArg Prod.snd hu_restr
  have huI : intTopRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u = intTopPairHomeomorphEquiv eIE heIE r uI := by
    rw [show intTopRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) (fun _ h => Set.mem_preimage.mp h) r u =
      intTopRelCohomologyMap (intMvInterP (P := PE) (Q := QE)) hp_m r uP from by rw [← huP]; exact (intTopRelCohomologyMap_comp_eq_g (fun _ => rfl) r u).symm]
    exact (intTopPairHomeomorphEquiv eIE heIE r).symm.injective (by rw [(intTopPairHomeomorphEquiv eIE heIE r).symm_apply_apply]; exact hP_eq)
  have hu_ori : ∀ b : Y, intFiberRestrictSub (F := F) (E := E) (V ∪ W) b r u = O.ori b.1 := fun b => by
    rcases b.2 with hbV | hbW
    · let iVb : C(E b.1, ↥PE) := ⟨fun v => ⟨⟨Bundle.TotalSpace.mk' F b.1 v, Or.inl hbV⟩, hbV⟩, ((FiberBundle.continuous_totalSpaceMk F E b.1).subtype_mk _).subtype_mk _⟩
      exact (((intTopRelCohomologyMap_comp_eq_g (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := A) (f := iVb) (g := intMvInclP (P := PE))
          (h := intFiberInclSub (F := F) (E := E) (V ∪ W) b) (hf := fun _ h => h) (hg := fun _ h => Set.mem_preimage.mp h) (hh := fun _ h => h) (fun _ => rfl) r u).symm.trans
        (congrArg (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) iVb (fun _ h => h) r) huP)).trans
        (intTopRelCohomologyMap_comp_eq_g (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := intBundleSubNZ F E V) (f := iVb) (g := ⟨ePE, ePE.continuous⟩)
          (h := intFiberInclSub (F := F) (E := E) V ⟨b.1, hbV⟩) (hf := fun _ h => h) (hg := fun p hp => (hePE p).mp hp) (hh := fun _ h => h) (fun _ => rfl) r uV)).trans (huV_ori ⟨b.1, hbV⟩)
    · let iWb : C(E b.1, ↥QE) := ⟨fun v => ⟨⟨Bundle.TotalSpace.mk' F b.1 v, Or.inr hbW⟩, hbW⟩, ((FiberBundle.continuous_totalSpaceMk F E b.1).subtype_mk _).subtype_mk _⟩
      exact (((intTopRelCohomologyMap_comp_eq_g (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := A) (f := iWb) (g := intMvInclQ (Q := QE))
          (h := intFiberInclSub (F := F) (E := E) (V ∪ W) b) (hf := fun _ h => h) (hg := fun _ h => Set.mem_preimage.mp h) (hh := fun _ h => h) (fun _ => rfl) r u).symm.trans
        (congrArg (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) iWb (fun _ h => h) r) huQ)).trans
        (intTopRelCohomologyMap_comp_eq_g (A := {v | v ≠ 0}) (B := Subtype.val ⁻¹' A) (C := intBundleSubNZ F E W) (f := iWb) (g := ⟨eQE, eQE.continuous⟩)
          (h := intFiberInclSub (F := F) (E := E) W ⟨b.1, hbW⟩) (hf := fun _ h => h) (hg := fun p hp => (heQE p).mp hp) (hh := fun _ h => h) (fun _ => rfl) r uW)).trans (huW_ori ⟨b.1, hbW⟩)
  refine ⟨hvan, u, hu_ori, fun m => ?_⟩
  have hbij := intMvCupBijective hP hQ hPQ π A u hsubI
    (fun k => intCupRel_bij_transport eP ePE hePE _ (intProjSub V) (fun _ => rfl) uV _ huP (huV_bij k))
    (fun k => intCupRel_bij_transport eQ eQE heQE _ (intProjSub W) (fun _ => rfl) uW _ huQ (huW_bij k))
    (fun k => intCupRel_bij_transport eI eIE heIE _ (intProjSub (V ∩ W)) (fun _ => rfl) uI _ huI (huI_bij k)) m
  have hcomp : (intCupSub (F := F) (E := E) (V ∪ W) m u : _ → _) =
      (intMvCupLM π A u m : _ → _) ∘ (intTopRelCohomologyEmptyEquiv Y m).symm := by funext x; simp [intCupSub, intMvCupLM]; rfl
  rw [hcomp]; exact hbij.comp (intTopRelCohomologyEmptyEquiv Y m).symm.bijective

/-- **General Integral Thom Isomorphism Theorem** for a compact base `B` and oriented rank-`r`
real vector bundle `E → B`. -/
theorem intThomIsomorphism_exists_gen [CompactSpace B] {r : ℕ}
    {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) :
    (∀ k < r, Subsingleton (IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) k)) ∧
    ∃ u : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r,
      (∀ b : B, intFiberRestrict E b u = O.ori b) ∧
      (∀ u' : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r,
        (∀ b : B, intFiberRestrict E b u' = O.ori b) → u' = u) ∧
      (∀ m, Function.Bijective (intThomCupMap F E m u)) := by
  let tAt (b : B) := Classical.choose (O.local_compat b)
  have ht_spec (b : B) := Classical.choose_spec (O.local_compat b)
  let hlinAt (b : B) : (tAt b).IsLinear ℝ := Classical.choose (ht_spec b)
  let sAt (b : B) : ℤ := Classical.choose (Classical.choose_spec (ht_spec b))
  have hs_spec (b : B) := Classical.choose_spec (Classical.choose_spec (ht_spec b))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : B => (tAt b).baseSet)
    (fun b => (tAt b).open_baseSet) (fun b _ => Set.mem_iUnion.mpr ⟨b, (hs_spec b).1⟩)
  have hlist : ∀ L : List B, IsOpen (⋃ b ∈ L, (tAt b).baseSet) ∧ IntHasThomProp O (⋃ b ∈ L, (tAt b).baseSet) := fun L => by
    induction L with
    | nil => simp only [List.not_mem_nil, Set.iUnion_false, Set.iUnion_empty]; exact ⟨isOpen_empty, intHasThomProp_empty O⟩
    | cons b L ih =>
      have : (tAt b).IsLinear ℝ := hlinAt b
      rw [show (⋃ x ∈ b :: L, (tAt x).baseSet) = (tAt b).baseSet ∪ (⋃ x ∈ L, (tAt x).baseSet) by ext y; simp]
      exact ⟨(tAt b).open_baseSet.union ih.1, intHasThomProp_union O (tAt b).open_baseSet ih.1
        (intHasThomProp_of_subset_triv O (tAt b) (sAt b) (hs_spec b).2.1 (hs_spec b).2.2 Set.Subset.rfl) ih.2
        (intHasThomProp_of_subset_triv O (tAt b) (sAt b) (hs_spec b).2.1 (hs_spec b).2.2 Set.inter_subset_left)⟩
  have huniv : (⋃ b ∈ s.toList, (tAt b).baseSet) = Set.univ := by
    ext b; simp only [Set.mem_iUnion, Finset.mem_toList, Set.mem_univ, iff_true]; have := hs (Set.mem_univ b); simpa using this
  rcases (huniv ▸ (hlist s.toList).2 : IntHasThomProp O Set.univ) with ⟨hvanU, uU, huU_ori, huU_bij⟩
  let eB : ↥(Set.univ : Set B) ≃ₜ B := ⟨⟨Subtype.val, fun b => ⟨b, trivial⟩, fun _ => rfl, fun _ => rfl⟩, continuous_subtype_val, continuous_id.subtype_mk _⟩
  let eE : Bundle.TotalSpace F E ≃ₜ intBundleSub F E Set.univ := ⟨⟨fun p => ⟨p, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, continuous_id.subtype_mk _, continuous_subtype_val⟩
  have heE : ∀ p, p ∈ nonzeroSet F E ↔ eE p ∈ intBundleSubNZ F E Set.univ := fun _ => Iff.rfl
  let u := intTopPairHomeomorphEquiv eE heE r uU
  have hfib : ∀ (b : B) (w : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r),
      intFiberRestrict E b w = intFiberRestrictSub (F := F) (E := E) Set.univ ⟨b, trivial⟩ r ((intTopPairHomeomorphEquiv eE heE r).symm w) := fun b w =>
    (intTopRelCohomologyMap_comp_eq_g (A := {v | v ≠ 0}) (f := intFiberInclSub (F := F) (E := E) Set.univ ⟨b, trivial⟩)
      (g := ⟨eE.symm, eE.symm.continuous⟩) (h := fiberIncl F E b) (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) r w).symm
  have hbij : ∀ m, Function.Bijective (intThomCupMap F E m u) := fun m => by
    have hfac : (intThomCupMap F E m u : _ → _) =
        intTopPairHomeomorphEquiv eE heE (m + r) ∘ intCupSub (F := F) (E := E) Set.univ m uU ∘ intTopCohomologyHomeoEquiv eB m := by
      funext x; simp only [Function.comp_apply, intThomCupMap, intCupSub, LinearMap.coe_mk, AddHom.coe_mk]
      rw [intTopPairHomeomorphEquiv_cupRelRight]; congr 2
      exact ((intTopCohomologyMap_comp_eq_g (h := (intProjSub (F := F) (E := E) Set.univ).comp ⟨eE, eE.continuous⟩) (fun _ => rfl) m _).trans
        (intTopCohomologyMap_comp_eq_g (h := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) (fun _ => rfl) m x)).symm
    rw [hfac]; exact (intTopPairHomeomorphEquiv eE heE (m + r)).bijective.comp ((huU_bij m).comp (intTopCohomologyHomeoEquiv eB m).bijective)
  refine ⟨fun k hk => (intTopPairHomeomorphEquiv eE heE k).toEquiv.subsingleton_congr.mp (hvanU k hk), u,
    fun b => by rw [hfib, (intTopPairHomeomorphEquiv eE heE r).symm_apply_apply]; exact huU_ori ⟨b, trivial⟩,
    fun u' hu' => (intTopPairHomeomorphEquiv eE heE r).symm.injective (by
      rw [(intTopPairHomeomorphEquiv eE heE r).symm_apply_apply]
      exact intThomClass_unique_of_surj O uU _ huU_ori (huU_bij 0).2 fun b => by rw [← hfib b.1 u']; exact hu' b.1),
    hbij⟩

end IntBundleInduction

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
