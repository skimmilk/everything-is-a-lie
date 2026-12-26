/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomGlueInduction

/-!
# Mod-2 Thom Class and Mod-2 Thom Isomorphism

Packages the finite-cover Mayer–Vietoris induction from `ThomGlueInduction` into the canonical
mod-2 Thom class `thomClass`, fiber restriction `fiberRestrict`, uniqueness, and the mod-2 Thom
isomorphism `thomCupEquiv : H^m(B; 𝔽₂) ≃ₗ H^{m+r}(E, E \ 0; 𝔽₂)` (`x ↦ π^* x ⌣ U_E`) for any
real vector bundle over a compact base `B`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares

/-- Restriction of a relative cohomology class on `(E, E \ 0)` to a single fiber `(E b, E b \ {0})`. -/
def fiberRestrict {B : Type} [TopologicalSpace B] {F : Type} [TopologicalSpace F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, Zero (E b)] [FiberBundle F E] {r : ℕ} (b : B) :
    topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r →ₗ[ZMod 2]
      topRelCohomology (E b) {v | v ≠ 0} r :=
  topRelCohomologyMap (A := {v | v ≠ 0}) (B := nonzeroSet F E) (fiberIncl F E b) (fun _ h => h) r

section ThomClassAndIso

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

/-- The unique mod-2 Thom class `U_E ∈ H^r(E, E \ 0; 𝔽₂)` for a bundle with fiber `F ≃ₜ ℝ^r`. -/
def thomClassGen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) :
    topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r :=
  Classical.choose (thomIsomorphism_exists_gen (E := E) eF h0).2

lemma thomClassGen_fiber_ne_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) (b : B) :
    fiberRestrict E b (thomClassGen (E := E) eF h0) ≠ 0 :=
  (Classical.choose_spec (thomIsomorphism_exists_gen (E := E) eF h0).2).1 b

lemma thomClassGen_unique {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0)
    (u' : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r)
    (hu' : ∀ b : B, fiberRestrict E b u' ≠ 0) :
    u' = thomClassGen (E := E) eF h0 :=
  (Classical.choose_spec (thomIsomorphism_exists_gen (E := E) eF h0).2).2.1 u' hu'

theorem thomCupMap_bijective_gen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) (m : ℕ) :
    Function.Bijective (thomCupMap F E m (thomClassGen (E := E) eF h0)) :=
  (Classical.choose_spec (thomIsomorphism_exists_gen (E := E) eF h0).2).2.2 m

/-- General mod-2 Thom isomorphism `Φ_m : H^m(B; 𝔽₂) ≃ₗ H^{m+r}(E, E \ 0; 𝔽₂)`. -/
def thomCupEquivGen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) (m : ℕ) :
    topCohomology B m ≃ₗ[ZMod 2] topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) (m + r) :=
  LinearEquiv.ofBijective (thomCupMap F E m (thomClassGen (E := E) eF h0)) (thomCupMap_bijective_gen eF h0 m)

/-- The canonical mod-2 Thom class `U_E ∈ H^r(E, E \ 0; 𝔽₂)` for a rank-`r` Euclidean vector bundle. -/
def thomClass (r : ℕ) (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] :
    topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) r :=
  thomClassGen (E := E) (eucEquivFin r) (eucEquivFin_nonzero r)

/-- Existence and uniqueness of the mod-2 Thom class for a rank-`r` Euclidean vector bundle. -/
theorem thomClass_existsUnique (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] :
    ∃! U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) r,
      ∀ b : B, fiberRestrict E b U ≠ 0 :=
  ⟨thomClass r E, thomClassGen_fiber_ne_zero (eucEquivFin r) (eucEquivFin_nonzero r),
    fun U hU => thomClassGen_unique (eucEquivFin r) (eucEquivFin_nonzero r) U hU⟩

/-- **Mod-2 Thom Isomorphism Bijectivity:** `x ↦ π^* x ⌣ U_E` is bijective in every degree `m`. -/
theorem thomCupMap_bijective (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] (m : ℕ) :
    Function.Bijective (thomCupMap (EuclideanSpace ℝ (Fin r)) E m (thomClass r E)) :=
  thomCupMap_bijective_gen (eucEquivFin r) (eucEquivFin_nonzero r) m

/-- Bijectivity of `thomCupMap` for any class `U` restricting non-trivially to every fiber. -/
theorem thomCupMap_bijective_of_fiber_ne_zero (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
      (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) r)
    (hU : ∀ b : B, fiberRestrict E b U ≠ 0) (m : ℕ) :
    Function.Bijective (thomCupMap (EuclideanSpace ℝ (Fin r)) E m U) := by
  rw [thomClassGen_unique (eucEquivFin r) (eucEquivFin_nonzero r) U hU]
  exact thomCupMap_bijective r E m

/-- **Mod-2 Thom Isomorphism:** `Φ_m : H^m(B; 𝔽₂) ≃ₗ H^{m+r}(E, E \ 0; 𝔽₂)` via `x ↦ π^* x ⌣ U_E`. -/
def thomCupEquiv (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] (m : ℕ) :
    topCohomology B m ≃ₗ[ZMod 2]
      topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) (m + r) :=
  thomCupEquivGen (E := E) (eucEquivFin r) (eucEquivFin_nonzero r) m

/-- Vanishing of relative cohomology below the bundle rank. -/
theorem thom_relCohomology_lt_subsingleton (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    {k : ℕ} (hk : k < r) :
    Subsingleton (topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) k) :=
  (thomIsomorphism_exists_gen (E := E) (eucEquivFin r) (eucEquivFin_nonzero r)).1 k hk

end ThomClassAndIso

/-- Sanity check: on the trivial rank-`r` bundle over `PUnit`, the Thom class is unique and
`thomCupMap` is bijective in degree 0. -/
theorem thomIsomorphism_triv_sanity (r : ℕ) :
    (∃! U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r)))) (nonzeroSet _ _) r,
      ∀ b : PUnit.{1}, fiberRestrict (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) b U ≠ 0) ∧
    Function.Bijective (thomCupMap (EuclideanSpace ℝ (Fin r))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) 0
      (thomClass r (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))))) :=
  ⟨thomClass_existsUnique r _, thomCupMap_bijective r _ 0⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
