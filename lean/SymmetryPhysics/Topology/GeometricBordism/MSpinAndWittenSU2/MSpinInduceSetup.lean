/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalTangentialStructures
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaceCohomology
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.BundleStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.RelativeSteenrodAction
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodChangeOfRings

/-!
# Low-Degree Structure of `𝒜 ⊗_{𝒜(1)} 𝔽₂` and the Canonical `MSpin` `𝒜`-Module Map

Establishes the algebraic and Thom-space bridge for `H^*(MSpin; 𝔽₂) ≅ 𝒜 ⊗_{𝒜(1)} 𝔽₂` below
degree `8`:

1. **Low-degree dimensions of `𝒜 ⊗_{𝒜(1)} 𝔽₂` (`finrank_induceTrivial_below_eight`):**
   identifies `(induceA1ToA trivialA1Module).carrier t ≃ₗ[ZMod 2] a1Compl t` and proves from
   `steenrodFreeOverA1Equiv` and `finrank_steenrodDeg` that its `𝔽₂`-dimensions for `t = 0..7`
   are `1, 0, 0, 0, 1, 0, 1, 1`.
2. **Thom-space `𝒜`-module map (`thomA1InduceHom`, `mspinA1InduceHom`):** for any rank-`k`
   real Euclidean vector bundle `E → B` over compact `B` with continuous fiber norm and
   `w₁(E) = 0`, `w₂(E) = 0`, constructs via `shiftedRelAModule` and `changeOfRingsHomEquiv`
   the canonical left `𝒜`-module homomorphism
   `𝒜 ⊗_{𝒜(1)} 𝔽₂ → H̃^{*+k}(Th(E); 𝔽₂)` sending `Sq^i • (1 ⊗ 1) ↦ Φ(w_i(E))`.
3. **Bijectivity criterion (`thomA1InduceHom_bijective_below_eight`, `mspinA1InduceMap_bijective_of_bSpin_low`):**
   deduces bijectivity in all degrees `t < 8` from the low-degree cohomology basis
   `{1}, ∅, ∅, ∅, {w₄}, ∅, {w₆}, {w₇}` of the base.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.MSpinSetup

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-! ### 1. Exact `𝔽₂`-Dimensions of `(𝒜 ⊗_{𝒜(1)} 𝔽₂)_t` for `t < 8` -/

/-- Canonical degree-`0` generator `1 ⊗ 1` of `𝒜 ⊗_{𝒜(1)} 𝔽₂`. -/
def induceTrivialOne : (induceA1ToA trivialA1Module).carrier 0 :=
  (induceUnit trivialA1Module).toFun 0 (fun _ => 1)

/-- Linear isomorphism `(induceA1ToA trivialA1Module).carrier t ≃ₗ[ZMod 2] a1Compl t`. -/
def induceTrivialEquivA1Compl (t : ℕ) :
    (induceA1ToA trivialA1Module).carrier t ≃ₗ[ZMod 2] a1Compl t :=
  let e0 : trivialA1Module.carrier (t - t) ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f ⟨Nat.sub_self t⟩
      invFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => funext fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }
  let eTensor : (a1Compl t ⊗[ZMod 2] trivialA1Module.carrier (t - t)) ≃ₗ[ZMod 2] a1Compl t :=
    (TensorProduct.congr (LinearEquiv.refl (ZMod 2) (a1Compl t)) e0).trans (TensorProduct.rid (ZMod 2) (a1Compl t))
  { toFun := fun x => eTensor (x ⟨t, Nat.lt_succ_self t⟩)
    invFun := fun v => induceSingleVec trivialA1Module t le_rfl (eTensor.symm v)
    map_add' := fun x y => by
      change eTensor (x ⟨t, Nat.lt_succ_self t⟩ + y ⟨t, Nat.lt_succ_self t⟩) = _
      exact map_add eTensor _ _
    map_smul' := fun c x => by
      change eTensor (c • x ⟨t, Nat.lt_succ_self t⟩) = c • eTensor (x ⟨t, Nat.lt_succ_self t⟩)
      exact map_smul eTensor c _
    left_inv := fun x => by
      funext s
      change induceSingleVec trivialA1Module t le_rfl (eTensor.symm (eTensor (x ⟨t, Nat.lt_succ_self t⟩))) s = x s
      by_cases hs : s.1 = t
      · have hs' : s = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hs
        subst hs'; rw [induceSingleVec_apply_same, LinearEquiv.symm_apply_apply]
      · rw [induceSingleVec_apply_ne trivialA1Module le_rfl _ s hs]
        have hne : t - s.1 ≠ 0 := by have := s.isLt; omega
        have hsub : Subsingleton (trivialA1Module.carrier (t - s.1)) :=
          ⟨fun f g => funext fun ⟨h⟩ => absurd h hne⟩
        have ht0 : Subsingleton (a1Compl s.1 ⊗[ZMod 2] trivialA1Module.carrier (t - s.1)) :=
          ⟨fun a b => by
            have h0 : ∀ z : a1Compl s.1 ⊗[ZMod 2] trivialA1Module.carrier (t - s.1), z = 0 := fun z => by
              induction z using TensorProduct.induction_on with
              | zero => rfl
              | tmul v m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
              | add _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
            rw [h0 a, h0 b]⟩
        exact Subsingleton.elim 0 (x s)
    right_inv := fun v => by
      change eTensor (induceSingleVec trivialA1Module t le_rfl (eTensor.symm v) ⟨t, Nat.lt_succ_self t⟩) = v
      rw [induceSingleVec_apply_same, LinearEquiv.apply_symm_apply] }

private lemma finrank_steenrodDeg_seven : Module.finrank (ZMod 2) (steenrodDeg 7) = 4 := by
  rw [finrank_steenrodDeg]; rfl

private lemma finrank_steenrodDeg_eq_sum_a1Compl (t : ℕ) :
    Module.finrank (ZMod 2) (steenrodDeg t) =
      ∑ i : { i : Fin 8 // basisDeg i ≤ t }, Module.finrank (ZMod 2) (a1Compl (t - basisDeg i.1)) := by
  have : ∀ d, Module.Finite (ZMod 2) (steenrodDeg d) := fun d =>
    Module.Finite.of_basis (admissibleBasis d)
  have : ∀ d, Module.Finite (ZMod 2) (a1Compl d) := fun d => inferInstance
  have : ∀ d, Module.Free (ZMod 2) (a1Compl d) := fun _ => Module.Free.of_divisionRing (ZMod 2) _
  rw [← (steenrodFreeOverA1Equiv t).finrank_eq, Module.finrank_pi_fintype]

private lemma finrank_steenrodDeg_eq_filter_sum (t : ℕ) :
    Module.finrank (ZMod 2) (steenrodDeg t) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => basisDeg i ≤ t),
        Module.finrank (ZMod 2) (a1Compl (t - basisDeg i)) := by
  rw [finrank_steenrodDeg_eq_sum_a1Compl t]
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Exact `𝔽₂`-dimensions of `a1Compl t` for `t = 0..7`: `1, 0, 0, 0, 1, 0, 1, 1`. -/
theorem finrank_a1Compl_below_eight :
    Module.finrank (ZMod 2) (a1Compl 0) = 1 ∧
    Module.finrank (ZMod 2) (a1Compl 1) = 0 ∧
    Module.finrank (ZMod 2) (a1Compl 2) = 0 ∧
    Module.finrank (ZMod 2) (a1Compl 3) = 0 ∧
    Module.finrank (ZMod 2) (a1Compl 4) = 1 ∧
    Module.finrank (ZMod 2) (a1Compl 5) = 0 ∧
    Module.finrank (ZMod 2) (a1Compl 6) = 1 ∧
    Module.finrank (ZMod 2) (a1Compl 7) = 1 := by
  let d (n : ℕ) : ℕ := Module.finrank (ZMod 2) (a1Compl n)
  have hrec : ∀ t, Module.finrank (ZMod 2) (steenrodDeg t) =
      ∑ i : Fin 8, if basisDeg i ≤ t then d (t - basisDeg i) else 0 := fun t => by
    rw [finrank_steenrodDeg_eq_filter_sum t, Finset.sum_filter]
  have hsum8 : ∀ f : Fin 8 → ℕ, ∑ i : Fin 8, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp only [Fin.sum_univ_eight]
  have e0 := hrec 0; rw [finrank_steenrodDeg_zero, hsum8] at e0; simp [basisDeg] at e0
  have hd0 : d 0 = 1 := by omega
  have e1 := hrec 1; rw [finrank_steenrodDeg_one, hsum8] at e1; simp [basisDeg] at e1
  have hd1 : d 1 = 0 := by omega
  have e2 := hrec 2; rw [finrank_steenrodDeg_two, hsum8] at e2; simp [basisDeg] at e2
  have hd2 : d 2 = 0 := by omega
  have e3 := hrec 3; rw [finrank_steenrodDeg_three, hsum8] at e3; simp [basisDeg] at e3
  have hd3 : d 3 = 0 := by omega
  have e4 := hrec 4; rw [finrank_steenrodDeg_four, hsum8] at e4; simp [basisDeg] at e4
  have hd4 : d 4 = 1 := by omega
  have e5 := hrec 5; rw [finrank_steenrodDeg_five, hsum8] at e5; simp [basisDeg] at e5
  have hd5 : d 5 = 0 := by omega
  have e6 := hrec 6; rw [finrank_steenrodDeg_six, hsum8] at e6; simp [basisDeg] at e6
  have hd6 : d 6 = 1 := by omega
  have e7 := hrec 7; rw [finrank_steenrodDeg_seven, hsum8] at e7; simp [basisDeg] at e7
  have hd7 : d 7 = 1 := by omega
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩

/-- Exact `𝔽₂`-dimensions of `(𝒜 ⊗_{𝒜(1)} 𝔽₂)_t` for `t = 0..7`: `1, 0, 0, 0, 1, 0, 1, 1`. -/
theorem finrank_induceTrivial_below_eight :
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 0) = 1 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 1) = 0 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 2) = 0 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 3) = 0 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 4) = 1 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 5) = 0 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 6) = 1 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 7) = 1 := by
  have heq : ∀ t, Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier t) =
      Module.finrank (ZMod 2) (a1Compl t) := fun t => (induceTrivialEquivA1Compl t).finrank_eq
  simp only [heq]
  exact finrank_a1Compl_below_eight

/-! ### 2. Canonical `𝒜`-Module Map `𝒜 ⊗_{𝒜(1)} 𝔽₂ → H̃^{*+k}(Th(E); 𝔽₂)` -/

section ThomInduce

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {k : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin k)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) E]

/-- Thom class `U_E ∈ H̃^k(Th(E); 𝔽₂)` in degree `0 + k` of the Thom space. -/
def thomSpaceClass
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖)) :
    topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} (0 + k) :=
  thomSpaceIso E hnorm 0 (cohomologyOne (topSSet B))

private lemma relSq_cast_eq {S : SSet.{0}} {A : S.Subcomplex} {m₁ m₂ i₁ i₂ n : ℕ}
    (hm : m₁ = m₂) (hi : i₁ = i₂) (h1 : m₁ + i₁ = n) (h2 : m₂ + i₂ = n)
    (z : RelCohomology S A m₂) :
    relCohomologyCast S A h1 (relSq S A m₁ i₁ (relCohomologyCast S A hm.symm z)) =
      relCohomologyCast S A h2 (relSq S A m₂ i₂ z) := by
  subst hm; subst hi; rfl

/-- On the Thom space, `Sq^i(U_E) = Φ_i(w_i(E))` in `H̃^{(0+i)+k}(Th(E); 𝔽₂)`. -/
theorem thomSpace_actSq_thomClass
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖))
    (i : ℕ) :
    (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k).actSq i 0 (thomSpaceClass E hnorm) =
      thomSpaceIso E hnorm (0 + i) (bundleSWClass k E (0 + i)) := by
  have hcast_eqv : ∀ {a b : ℕ} (h : a = b)
      (z : topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} a),
      thomSpaceRelCohomologyEquiv E hnorm b
        (relCohomologyCast (topSSet (ThomSpace (EuclideanSpace ℝ (Fin k)) E))
          (subspaceSubcomplex (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
            {thomBasepoint (EuclideanSpace ℝ (Fin k)) E}) h z) =
        relCohomologyCast (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E))
          (subspaceSubcomplex (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E)
            (nonzeroSet (EuclideanSpace ℝ (Fin k)) E)) h
          (thomSpaceRelCohomologyEquiv E hnorm a z) := by
    rintro _ _ rfl _; rfl
  have hact : (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k).actSq i 0 (thomSpaceClass E hnorm) =
      relCohomologyCast (topSSet (ThomSpace (EuclideanSpace ℝ (Fin k)) E))
        (subspaceSubcomplex (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
          {thomBasepoint (EuclideanSpace ℝ (Fin k)) E})
        (show 0 + k + i = 0 + i + k by omega)
        (relSq (topSSet (ThomSpace (EuclideanSpace ℝ (Fin k)) E))
          (subspaceSubcomplex (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
            {thomBasepoint (EuclideanSpace ℝ (Fin k)) E}) (0 + k) i (thomSpaceClass E hnorm)) := by
    change relCohomologyCast _ _ _
      (relSteenrodAct _ _ i (0 + k) ⟨sqGen i, sqGen_mem_steenrodDeg i⟩ (thomSpaceClass E hnorm)) = _
    rw [relSteenrodAct_sqGen]
  rw [hact]
  apply (thomSpaceRelCohomologyEquiv E hnorm (0 + i + k)).injective
  rw [hcast_eqv, thomSpaceRelCohomologyEquiv_relSq]
  have hU : thomSpaceRelCohomologyEquiv E hnorm (0 + k) (thomSpaceClass E hnorm) =
      relCohomologyCast (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E))
        (subspaceSubcomplex (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E)
          (nonzeroSet (EuclideanSpace ℝ (Fin k)) E)) (Nat.zero_add k).symm (thomClass k E) := by
    have h1 : thomSpaceRelCohomologyEquiv E hnorm (0 + k) (thomSpaceClass E hnorm) =
        thomCupEquiv k E 0 (cohomologyOne (topSSet B)) :=
      (thomSpaceRelCohomologyEquiv E hnorm (0 + k)).apply_symm_apply _
    rw [h1]
    exact cupRelRight_one _ _ _
  have hR : thomSpaceRelCohomologyEquiv E hnorm (0 + i + k)
        (thomSpaceIso E hnorm (0 + i) (bundleSWClass k E (0 + i))) =
      thomCupMap (EuclideanSpace ℝ (Fin k)) E (0 + i) (thomClass k E) (bundleSWClass k E (0 + i)) :=
    (thomSpaceRelCohomologyEquiv E hnorm (0 + i + k)).apply_symm_apply _
  rw [hU, hR, bundleSWClass_spec]
  exact relSq_cast_eq (Nat.zero_add k) (Nat.zero_add i).symm _ _ (thomClass k E)

/-- The degree-`0` `𝒜(1)`-linear map `𝔽₂ → Res^{𝒜}_{𝒜(1)} H̃^{*+k}(Th(E); 𝔽₂)` sending `1 ↦ U_E`,
well-defined whenever `w₁(E) = 0` and `w₂(E) = 0`. -/
def thomTrivialA1Hom
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖))
    (hw1 : bundleSWClass k E 1 = 0) (hw2 : bundleSWClass k E 2 = 0) :
    A1Hom trivialA1Module (restrictAToA1 (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k)) where
  toFun t :=
    match t with
    | 0 =>
      { toFun := fun f => f ⟨rfl⟩ • thomSpaceClass E hnorm
        map_add' := fun _ _ => add_smul _ _ _
        map_smul' := fun c f => by
          change (c * f ⟨rfl⟩) • thomSpaceClass E hnorm = c • (f ⟨rfl⟩ • thomSpaceClass E hnorm)
          exact mul_smul c (f ⟨rfl⟩) (thomSpaceClass E hnorm) }
    | _ + 1 => 0
  map_sq1 t x := by
    cases t with
    | zero =>
      let c : ZMod 2 := x ⟨rfl⟩
      let u : (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k).carrier 0 := thomSpaceClass E hnorm
      change 0 = (shiftedRelAModule _ _ k).actSq 1 0 (c • u)
      rw [LinearMap.map_smul, thomSpace_actSq_thomClass E hnorm 1,
        show bundleSWClass k E (0 + 1) = 0 from by simpa [Nat.zero_add] using hw1, map_zero]
      exact (smul_zero c).symm
    | succ t' => change 0 = (shiftedRelAModule _ _ k).actSq 1 (t' + 1) 0; rw [map_zero]
  map_sq2 t x := by
    cases t with
    | zero =>
      let c : ZMod 2 := x ⟨rfl⟩
      let u : (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k).carrier 0 := thomSpaceClass E hnorm
      change 0 = (shiftedRelAModule _ _ k).actSq 2 0 (c • u)
      rw [LinearMap.map_smul, thomSpace_actSq_thomClass E hnorm 2,
        show bundleSWClass k E (0 + 2) = 0 from by simpa [Nat.zero_add] using hw2, map_zero]
      exact (smul_zero c).symm
    | succ t' => change 0 = (shiftedRelAModule _ _ k).actSq 2 (t' + 1) 0; rw [map_zero]

/-- Canonical global `𝒜`-module homomorphism `𝒜 ⊗_{𝒜(1)} 𝔽₂ → H̃^{*+k}(Th(E); 𝔽₂)` induced by
`changeOfRingsHomEquiv` whenever `w₁(E) = 0` and `w₂(E) = 0`. -/
def thomA1InduceHom
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖))
    (hw1 : bundleSWClass k E 1 = 0) (hw2 : bundleSWClass k E 2 = 0) :
    AHom (induceA1ToA trivialA1Module)
      (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k) :=
  (changeOfRingsHomEquiv trivialA1Module _).symm (thomTrivialA1Hom E hnorm hw1 hw2)

lemma thomA1InduceHom_one
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖))
    (hw1 : bundleSWClass k E 1 = 0) (hw2 : bundleSWClass k E 2 = 0) :
    (thomA1InduceHom E hnorm hw1 hw2).toFun 0 induceTrivialOne = thomSpaceClass E hnorm := by
  have h := LinearMap.congr_fun (congrArg (fun φ : A1Hom _ _ => φ.toFun 0)
    ((changeOfRingsHomEquiv trivialA1Module
      (shiftedRelAModule (ThomSpace (EuclideanSpace ℝ (Fin k)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin k)) E} k)).apply_symm_apply
      (thomTrivialA1Hom E hnorm hw1 hw2)))
    (fun _ => 1)
  exact h.trans (one_smul (ZMod 2) (thomSpaceClass E hnorm))

/-- For every `i : ℕ`, `thomA1InduceHom` maps `Sq^i • (1 ⊗ 1)` to `Φ_i(w_i(E))`. -/
theorem thomA1InduceHom_actSq_one
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖))
    (hw1 : bundleSWClass k E 1 = 0) (hw2 : bundleSWClass k E 2 = 0) (i : ℕ) :
    (thomA1InduceHom E hnorm hw1 hw2).toFun (0 + i)
      ((induceA1ToA trivialA1Module).actSq i 0 induceTrivialOne) =
      thomSpaceIso E hnorm (0 + i) (bundleSWClass k E (0 + i)) := by
  have hmap := (thomA1InduceHom E hnorm hw1 hw2).map_actA i 0 ⟨sqGen i, sqGen_mem_steenrodDeg i⟩ induceTrivialOne
  exact hmap.trans (by
    rw [thomA1InduceHom_one]
    exact thomSpace_actSq_thomClass E hnorm i)

private lemma linearMap_bijective_of_finrank_one {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (f : V →ₗ[ZMod 2] W) (hdim : Module.finrank (ZMod 2) V = 1)
    {x : V} {y : W} (hf : f x = y) (hy : y ≠ 0) (hspan : ∀ w : W, ∃ c : ZMod 2, w = c • y) :
    Function.Bijective f := by
  have hx0 : x ≠ 0 := fun h0 => hy (by rw [← hf, h0, map_zero])
  have hv_span : ∀ v : V, ∃ c : ZMod 2, v = c • x := by
    have : Module.Finite (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq (ZMod 2) V hdim
    have hb_span : ∀ v : V, ∃ c : ZMod 2, v = c • b 0 := fun v =>
      ⟨b.repr v 0, by simpa [Fin.sum_univ_one] using (b.sum_repr v).symm⟩
    rcases hb_span x with ⟨a, ha⟩
    have ha1 : a = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) a |>.resolve_left fun h0 =>
      hx0 (by rw [ha, h0, zero_smul])
    rw [ha1, one_smul] at ha
    intro v; rcases hb_span v with ⟨c, rfl⟩; exact ⟨c, by rw [ha]⟩
  refine ⟨fun v₁ v₂ hv => ?_, fun w => ?_⟩
  · rcases hv_span v₁ with ⟨c₁, rfl⟩; rcases hv_span v₂ with ⟨c₂, rfl⟩
    rw [map_smul, map_smul, hf] at hv
    have hc : (c₁ - c₂) • y = 0 := by rw [sub_smul, hv, sub_self]
    have hcz : c₁ - c₂ = 0 := (smul_eq_zero.mp hc).resolve_right hy
    rw [sub_eq_zero.mp hcz]
  · rcases hspan w with ⟨c, rfl⟩; exact ⟨c • x, by rw [map_smul, hf]⟩

private lemma linearMap_bijective_of_finrank_zero {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) V]
    (f : V →ₗ[ZMod 2] W) (hdim : Module.finrank (ZMod 2) V = 0) (hW : Subsingleton W) :
    Function.Bijective f := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hdim
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun w => ⟨0, Subsingleton.elim _ w⟩⟩

/-- **Bijectivity below degree `8`:** if `H^t(B; 𝔽₂)` has basis `{1}, ∅, ∅, ∅, {w₄}, ∅, {w₆}, {w₇}`
for `t = 0..7` (and `w₁(E) = w₂(E) = 0`), then `thomA1InduceHom` is bijective in every degree `t < 8`. -/
theorem thomA1InduceHom_bijective_below_eight
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E => ‖p.2‖))
    (hw1 : bundleSWClass k E 1 = 0) (hw2 : bundleSWClass k E 2 = 0)
    (h0 : (∀ z : topCohomology B 0, ∃ c : ZMod 2, z = c • cohomologyOne (topSSet B)) ∧
      cohomologyOne (topSSet B) ≠ 0)
    (h1 : Subsingleton (topCohomology B 1))
    (h2 : Subsingleton (topCohomology B 2))
    (h3 : Subsingleton (topCohomology B 3))
    (h4 : (∀ z : topCohomology B 4, ∃ c : ZMod 2, z = c • bundleSWClass k E 4) ∧ bundleSWClass k E 4 ≠ 0)
    (h5 : Subsingleton (topCohomology B 5))
    (h6 : (∀ z : topCohomology B 6, ∃ c : ZMod 2, z = c • bundleSWClass k E 6) ∧ bundleSWClass k E 6 ≠ 0)
    (h7 : (∀ z : topCohomology B 7, ∃ c : ZMod 2, z = c • bundleSWClass k E 7) ∧ bundleSWClass k E 7 ≠ 0) :
    ∀ t < 8, Function.Bijective ((thomA1InduceHom E hnorm hw1 hw2).toFun t) := by
  have hfin : ∀ d, Module.Finite (ZMod 2) ((induceA1ToA trivialA1Module).carrier d) := fun d => by
    have : Module.Finite (ZMod 2) (steenrodDeg d) := Module.Finite.of_basis (admissibleBasis d)
    have : Module.Finite (ZMod 2) (a1Compl d) := inferInstance
    exact Module.Finite.equiv (induceTrivialEquivA1Compl d).symm
  have hrank := finrank_induceTrivial_below_eight
  have h1deg : ∀ (t : ℕ), Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier t) = 1 →
      (∀ z : topCohomology B t, ∃ c : ZMod 2, z = c • bundleSWClass k E t) →
      bundleSWClass k E t ≠ 0 →
      Function.Bijective ((thomA1InduceHom E hnorm hw1 hw2).toFun t) := fun t hdim hspan hne => by
    have hhit : ∃ x, (thomA1InduceHom E hnorm hw1 hw2).toFun t x = thomSpaceIso E hnorm t (bundleSWClass k E t) := by
      rw [← Nat.zero_add t]
      exact ⟨(induceA1ToA trivialA1Module).actSq t 0 induceTrivialOne, thomA1InduceHom_actSq_one E hnorm hw1 hw2 t⟩
    rcases hhit with ⟨x, hx⟩
    exact linearMap_bijective_of_finrank_one _ hdim hx
      (fun h0 => hne ((thomSpaceIso E hnorm t).injective (h0.trans (map_zero _).symm)))
      (fun w => by
        rcases hspan ((thomSpaceIso E hnorm t).symm w) with ⟨c, hc⟩
        exact ⟨c, ((thomSpaceIso E hnorm t).apply_symm_apply w).symm.trans
          ((congrArg (thomSpaceIso E hnorm t) hc).trans (map_smul _ _ _))⟩)
  have h0deg : ∀ (t : ℕ), Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier t) = 0 →
      Subsingleton (topCohomology B t) →
      Function.Bijective ((thomA1InduceHom E hnorm hw1 hw2).toFun t) := fun t hdim hsub =>
    @linearMap_bijective_of_finrank_zero _ _ _ _ _ _ (hfin t) _ hdim
      ((thomSpaceIso E hnorm t).symm.injective.subsingleton (β := topCohomology B t))
  intro t ht
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1deg 0 hrank.1 (by simpa [bundleSWClass_zero] using h0.1) (by simpa [bundleSWClass_zero] using h0.2)
  · exact h0deg 1 hrank.2.1 h1
  · exact h0deg 2 hrank.2.2.1 h2
  · exact h0deg 3 hrank.2.2.2.1 h3
  · exact h1deg 4 hrank.2.2.2.2.1 h4.1 h4.2
  · exact h0deg 5 hrank.2.2.2.2.2.1 h5
  · exact h1deg 6 hrank.2.2.2.2.2.2.1 h6.1 h6.2
  · exact h1deg 7 hrank.2.2.2.2.2.2.2 h7.1 h7.2

end ThomInduce

/-! ### 3. Specialization to `MSpin(k, N, m)` and Concrete Sanity Check -/

/-- Canonical left `𝒜`-module homomorphism `𝒜 ⊗_{𝒜(1)} 𝔽₂ → H̃^{*+k}(Mθ (spinStructure k N m); 𝔽₂)`
whenever `w₁` and `w₂` of `(spinStructure k N m).tautBundle` vanish. -/
def mspinA1InduceHom (k N m : ℕ)
    (hw1 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      bundleSWClass k (spinStructure k N m).tautBundle 1 = 0)
    (hw2 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      bundleSWClass k (spinStructure k N m).tautBundle 2 = 0) :
    AHom (induceA1ToA trivialA1Module)
      (shiftedRelAModule (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)} k) :=
  letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  thomA1InduceHom (spinStructure k N m).tautBundle (spinStructure k N m).continuous_norm hw1 hw2

/-- Conditional `MSpin` cohomology isomorphism below degree `8`: once `BSpin(k, N, m)` has low-degree
mod-2 cohomology basis `{1}, ∅, ∅, ∅, {w₄}, ∅, {w₆}, {w₇}` (and `w₁ = w₂ = 0`), `mspinA1InduceHom`
is an `𝒜`-linear isomorphism in all degrees `t < 8`. -/
theorem mspinA1InduceMap_bijective_of_bSpin_low (k N m : ℕ)
    (hw1 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      bundleSWClass k (spinStructure k N m).tautBundle 1 = 0)
    (hw2 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      bundleSWClass k (spinStructure k N m).tautBundle 2 = 0)
    (h0 : (∀ z : topCohomology (spinStructure k N m).B 0,
      ∃ c : ZMod 2, z = c • cohomologyOne (topSSet (spinStructure k N m).B)) ∧
      cohomologyOne (topSSet (spinStructure k N m).B) ≠ 0)
    (h1 : Subsingleton (topCohomology (spinStructure k N m).B 1))
    (h2 : Subsingleton (topCohomology (spinStructure k N m).B 2))
    (h3 : Subsingleton (topCohomology (spinStructure k N m).B 3))
    (h4 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      (∀ z : topCohomology (spinStructure k N m).B 4,
        ∃ c : ZMod 2, z = c • bundleSWClass k (spinStructure k N m).tautBundle 4) ∧
      bundleSWClass k (spinStructure k N m).tautBundle 4 ≠ 0)
    (h5 : Subsingleton (topCohomology (spinStructure k N m).B 5))
    (h6 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      (∀ z : topCohomology (spinStructure k N m).B 6,
        ∃ c : ZMod 2, z = c • bundleSWClass k (spinStructure k N m).tautBundle 6) ∧
      bundleSWClass k (spinStructure k N m).tautBundle 6 ≠ 0)
    (h7 : letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
      (∀ z : topCohomology (spinStructure k N m).B 7,
        ∃ c : ZMod 2, z = c • bundleSWClass k (spinStructure k N m).tautBundle 7) ∧
      bundleSWClass k (spinStructure k N m).tautBundle 7 ≠ 0) :
    ∀ t < 8, Function.Bijective ((mspinA1InduceHom k N m hw1 hw2).toFun t) :=
  letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  thomA1InduceHom_bijective_below_eight (spinStructure k N m).tautBundle
    (spinStructure k N m).continuous_norm hw1 hw2 h0 h1 h2 h3 h4 h5 h6 h7

/-- Concrete non-vacuous sanity check: `(𝒜 ⊗_{𝒜(1)} 𝔽₂)_t` has verified `𝔽₂`-dimensions
`1, 0, 0, 0, 1, 0, 1, 1` for `t = 0..7`, and on the trivial line bundle over `PUnit`,
`thomA1InduceHom` sends `1 ⊗ 1` to the nonzero Thom class in `H̃^1(Th(ℝ → pt); 𝔽₂)`. -/
theorem mspinInduceSetup_sanity :
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 4) = 1 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 5) = 0 ∧
    Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier 7) = 1 ∧
    (thomA1InduceHom (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))
      (continuous_iff_continuousAt.mpr fun _ => continuous_norm.continuousAt.comp
        ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 1))
          (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) id).mp continuousAt_id).2)
      (by
        have hsub : Subsingleton (topCohomology PUnit.{1} 1) := ⟨fun a b => by
          have hz : ∀ z : topCohomology PUnit.{1} 1, z = 0 := fun z =>
            Quotient.inductionOn' z fun ⟨α, hα⟩ => (Submodule.Quotient.mk_eq_zero _).mpr <| by
              have hα0 : α = 0 := funext fun τ => by
                let σ : (topSSet PUnit.{1}) _⦋2⦌ :=
                  ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋2⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
                have hface : ∀ i : Fin 3, (topSSet PUnit.{1}).δ i σ = τ := fun i =>
                  ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋1⦌)).injective (by ext t)
                have h0 : coboundary (topSSet PUnit.{1}) 1 α σ = 0 := congrFun hα σ
                simp only [coboundary_apply, hface] at h0
                exact (by simpa [Fin.sum_univ_three] using h0 : (3 : ZMod 2) = 0 ∨ α τ = 0).resolve_left (by decide)
              exact ⟨0, Subtype.ext (by simp [hα0])⟩
          rw [hz a, hz b]⟩
        exact @Subsingleton.elim _ hsub _ 0)
      (bundleSWClass_of_gt 1 _ (by omega))).toFun 0 induceTrivialOne ≠ 0 := by
  refine ⟨finrank_induceTrivial_below_eight.2.2.2.2.1,
    finrank_induceTrivial_below_eight.2.2.2.2.2.1,
    finrank_induceTrivial_below_eight.2.2.2.2.2.2.2, ?_⟩
  rw [thomA1InduceHom_one]
  exact thomSpaceCohomology_punit_sanity

end SymmetryPhysics.Topology.GeometricBordism.MSpinSetup
