/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.SignatureBordismInvariance
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ChernPontryaginClasses

/-!
# Oriented Bordism Invariance of the First Pontryagin Number

Establishes the topological properties of the integral first Pontryagin class `p₁` needed for
4-dimensional oriented bordism:

1. **Trivial-bundle vanishing and stabilization** (`prodFinEquiv`, `pontryaginClassGen_trivial_pos`,
   `pontryaginClassGen_add_trivial_two_smul`, `intTopKronecker_natural`).
2. **Oriented boundary vanishing and bordism homomorphism:**
   - `firstPontryaginNumber_eq_zero_of_orientedBoundary` for compact collared oriented smooth
     5-manifolds with boundary admitting a collar splitting `T(∂W) ⊕ ℝ ≃ i^* E_W`;
   - `thetaBordism_firstPontryaginNumber_eq` and
     `firstPontryaginBordismHom : Ω₄^{SO}(pt) →+ ℤ`.
3. **Complex line bundle identity** (`complexToFin2Real`, `pontryaginClass_complexLine_eq_c1_sq`:
   `p₁(L) = c₁(L)²` via `ComplexifyBundle L ≃_ℂ L ×ᵇ ConjBundle L`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Manifold IsManifold Set Function
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality Mod2CapProduct LocalEuclideanHomology IntegralCohomology
  ThomCohomology Tubular PontryaginThom Tangential Theta

/-! ### 1. Trivial-Bundle Vanishing and Stabilization -/

/-- Canonical `ℝ`-linear homeomorphism `(Fin r₁ → ℝ) × (Fin r₂ → ℝ) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)`. -/
def prodFinEquiv (r₁ r₂ : ℕ) : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ) :=
  let eL : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) ≃ₗ[ℝ] (Fin (r₁ + r₂) → ℝ) :=
    { toFun := fun p k => Fin.addCases p.1 p.2 k
      invFun := fun v => (fun i => v (Fin.castAdd r₂ i), fun j => v (Fin.natAdd r₁ j))
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
      right_inv := fun v => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k
      map_add' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k
      map_smul' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k }
  { eL with
    continuous_toFun := eL.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Any positive-degree integral Pontryagin class of a trivial real vector bundle vanishes. -/
theorem pontryaginClassGen_trivial_pos {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ))
    {k : ℕ} (hk : 0 < k) :
    pontryaginClassGen (Bundle.Trivial B F) eF k = 0 := by
  let f : C(B, PUnit.{1}) := ContinuousMap.const B PUnit.unit
  let φ : C(Bundle.TotalSpace F (Bundle.Trivial B F),
      Bundle.TotalSpace (Fin r → ℝ) (Bundle.Trivial PUnit.{1} (Fin r → ℝ))) :=
    ⟨fun x => Bundle.TotalSpace.mk' (Fin r → ℝ) PUnit.unit (eF x.2),
      continuous_iff_continuousAt.mpr fun _ =>
        (FiberBundle.continuousAt_totalSpace (F := Fin r → ℝ)
          (E := Bundle.Trivial PUnit.{1} (Fin r → ℝ)) _).mpr
          ⟨continuousAt_const, eF.continuous.continuousAt.comp
            ((FiberBundle.continuousAt_totalSpace (F := F) (E := Bundle.Trivial B F) id).mp
              continuousAt_id).2⟩⟩
  have h := pontryaginClassGen_pullback (E := Bundle.Trivial PUnit.{1} (Fin r → ℝ))
    (E' := Bundle.Trivial B F) (ContinuousLinearEquiv.refl ℝ (Fin r → ℝ)) eF f φ
    (fun _ => eF.toLinearEquiv) (fun _ _ => rfl) k
  rw [← h, pontryaginClassGen_punit r k, dif_neg hk.ne', map_zero]

/-- Degree-1 2-torsion Whitney sum formula: `2 • p₁(E₁ ⊕ E₂) = 2 • (p₁(E₂) + p₁(E₁))`. -/
theorem pontryaginClassGen_sum_two_smul {B F₁ F₂ : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} (eF₁ : F₁ ≃L[ℝ] (Fin r₁ → ℝ)) (eF₂ : F₂ ≃L[ℝ] (Fin r₂ → ℝ))
    (eF₁₂ : (F₁ × F₂) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)) :
    (2 : ℤ) • pontryaginClassGen (F := F₁ × F₂) (E₁ ×ᵇ E₂) eF₁₂ 1 =
      (2 : ℤ) • (pontryaginClassGen E₂ eF₂ 1 + pontryaginClassGen E₁ eF₁ 1) := by
  have hw := pontryaginClassGen_whitney_sum_two_torsion E₁ E₂ eF₁ eF₂ eF₁₂ 1
  rw [Fin.sum_univ_two] at hw; dsimp only [Fin.val_zero, Fin.val_one] at hw
  have h0 : intCohomologyCast (topSSet B) (by omega : 4 * 0 + 4 * (1 - 0) = 4 * 1)
      (intCup (topSSet B) (pontryaginClassGen E₁ eF₁ 0) (pontryaginClassGen E₂ eF₂ (1 - 0))) =
      pontryaginClassGen E₂ eF₂ 1 := by
    change intCohomologyCast (topSSet B) (by omega : 4 * 0 + 4 * 1 = 4 * 1)
      (intCup (topSSet B) (pontryaginClassGen E₁ eF₁ 0) (pontryaginClassGen E₂ eF₂ 1)) = _
    rw [pontryaginClassGen_zero, intCup_one_left]
  have h1 : intCohomologyCast (topSSet B) (by omega : 4 * 1 + 4 * (1 - 1) = 4 * 1)
      (intCup (topSSet B) (pontryaginClassGen E₁ eF₁ 1) (pontryaginClassGen E₂ eF₂ (1 - 1))) =
      pontryaginClassGen E₁ eF₁ 1 := by
    change intCohomologyCast (topSSet B) (by omega : 4 * 1 + 4 * 0 = 4 * 1)
      (intCup (topSSet B) (pontryaginClassGen E₁ eF₁ 1) (pontryaginClassGen E₂ eF₂ 0)) = _
    rw [pontryaginClassGen_zero, intCup_one_right]; rfl
  rw [h0, h1, zsmul_sub, sub_eq_zero] at hw; exact hw

/-- Adding a trivial real vector bundle leaves `2 • p₁(E)` unchanged. -/
theorem pontryaginClassGen_add_trivial_two_smul {B F₁ F₂ : Type} [TopologicalSpace B]
    [CompactSpace B] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F₁ E] [VectorBundle ℝ F₁ E]
    {r₁ r₂ : ℕ} (eF₁ : F₁ ≃L[ℝ] (Fin r₁ → ℝ)) (eF₂ : F₂ ≃L[ℝ] (Fin r₂ → ℝ))
    (eF₁₂ : (F₁ × F₂) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)) :
    (2 : ℤ) • pontryaginClassGen (F := F₁ × F₂) (E ×ᵇ Bundle.Trivial B F₂) eF₁₂ 1 =
      (2 : ℤ) • pontryaginClassGen E eF₁ 1 := by
  rw [pontryaginClassGen_sum_two_smul E (Bundle.Trivial B F₂) eF₁ eF₂ eF₁₂,
    pontryaginClassGen_trivial_pos eF₂ one_pos, zero_add]

/-- Naturality of `intTopKronecker` under continuous maps. -/
lemma intTopKronecker_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (α : IntTopCohomology Y n) (z : IntTopHomology X n) :
    intTopKronecker n (intTopCohomologyMap f n α) z = intTopKronecker n α (intTopHomologyMap f n z) :=
  Quotient.inductionOn₂' α z fun a c => (intKronecker_chainMap (topSSetMap f) n a.1 c.1).symm

/-! ### 2. Oriented Bordism Invariance of the First Pontryagin Number -/

/-- **Oriented Boundary Vanishing of `p₁`:** if `(W, ∂W)` is a compact Hausdorff collared smooth
oriented 5-manifold with boundary and `T(∂W) ⊕ ℝ` is isomorphic to the pullback of a rank-5 real
vector bundle `E_W` over `W`, then `⟨p₁(T∂W), [∂W]_ℤ⟩ = 0`. -/
theorem firstPontryaginNumber_eq_zero_of_orientedBoundary
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 4).prod (𝓡∂ 1)) ∞ W]
    (C : TopologicalBoundaryCollar W (((𝓡 4).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation 5 ↥((((𝓡 4).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    {FW : Type} [NormedAddCommGroup FW] [NormedSpace ℝ FW] (eFW : FW ≃L[ℝ] (Fin 5 → ℝ))
    (EW : W → Type) [TopologicalSpace (Bundle.TotalSpace FW EW)] [∀ w, TopologicalSpace (EW w)]
    [∀ w, AddCommGroup (EW w)] [∀ w, Module ℝ (EW w)] [FiberBundle FW EW] [VectorBundle ℝ FW EW]
    (φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℝ)
        (TangentSpace (𝓡 4) (M := ↥(((𝓡 4).prod (𝓡∂ 1)).boundary W)) ×ᵇ
          Bundle.Trivial ↥(((𝓡 4).prod (𝓡∂ 1)).boundary W) ℝ),
        Bundle.TotalSpace FW EW))
    (ψ : ∀ x : ↥(((𝓡 4).prod (𝓡∂ 1)).boundary W),
        (TangentSpace (𝓡 4) x × ℝ) ≃ₗ[ℝ] EW x.1)
    (hφ : ∀ x v, φ (Bundle.TotalSpace.mk' _ x v) = Bundle.TotalSpace.mk' FW x.1 (ψ x v)) :
    intTopKronecker 4
      (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ↥(((𝓡 4).prod (𝓡∂ 1)).boundary W))) 1)
      (intManifoldFundamentalClass 4 ↥(((𝓡 4).prod (𝓡∂ 1)).boundary W)
        (intCollaredBoundaryOrientation C O_int)) = 0 := by
  let bdy := ((𝓡 4).prod (𝓡∂ 1)).boundary W
  let iC : C(↥bdy, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let e4 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) := (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearEquiv
  let e1 : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let e41 : (EuclideanSpace ℝ (Fin 4) × ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
    (snocVec 4).toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 5) ℝ).toContinuousLinearEquiv
  have hpull := pontryaginClassGen_pullback (E := EW)
    (E' := TangentSpace (𝓡 4) (M := ↥bdy) ×ᵇ Bundle.Trivial ↥bdy ℝ) eFW e41 iC φ ψ hφ 1
  have hstab := pontryaginClassGen_add_trivial_two_smul (TangentSpace (𝓡 4) (M := ↥bdy)) e4 e1 e41
  have h2eq : (2 : ℤ) • pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ↥bdy)) 1 =
      (2 : ℤ) • intTopCohomologyMap iC 4 (pontryaginClassGen EW eFW 1) := by
    rw [hpull]; exact hstab.symm
  have hzero_bdy : intTopHomologyMap iC 4
      (intManifoldFundamentalClass 4 ↥bdy (intCollaredBoundaryOrientation C O_int)) = 0 := by
    rw [← intCollaredBoundaryFundClass_eq C O_int]
    have hcomp : ∀ z, intHomologyMap (topSSetMap iC) 4 (intHomologyMap (subspaceSSetIso W bdy).inv 4 z) =
        intHomIncl (topSSet W) (subspaceSubcomplex W bdy) 4 z := fun z =>
      Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ 4) (Subtype.ext (by
        change intChainMap (topSSetMap iC) 4 (intChainMap (subspaceSSetIso W bdy).inv 4 c.1) =
          intChainMap (subspaceSubcomplex W bdy).ι 4 c.1
        exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
          rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))
    change intHomologyMap (topSSetMap iC) 4 (intHomologyMap (subspaceSSetIso W bdy).inv 4 _) = 0
    rw [hcomp]
    exact LinearMap.mem_ker.mp ((intHomPairLES_exact_sub (topSSet W) (subspaceSubcomplex W bdy) 4).symm ▸
      ⟨intCollaredFundRel C O_int, rfl⟩)
  have h2val : (2 : ℤ) * intTopKronecker 4
      (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ↥bdy)) 1)
      (intManifoldFundamentalClass 4 ↥bdy (intCollaredBoundaryOrientation C O_int)) = 0 := by
    change (2 : ℤ) • intTopKronecker 4 _ _ = 0
    rw [← LinearMap.smul_apply, ← map_zsmul, h2eq, map_zsmul, LinearMap.smul_apply]
    change (2 : ℤ) • intTopKronecker 4 (intTopCohomologyMap iC 4 _) _ = 0
    rw [intTopKronecker_natural, hzero_bdy]
    change (2 : ℤ) • intHomologyKronecker (topSSet W) 4 _ 0 = 0
    rw [map_zero, zsmul_zero]
  exact (mul_eq_zero.mp h2val).resolve_left (by norm_num)

/-- Continuous inclusion `B.Slab → B.U`. -/
private def inclSlab {k N : ℕ} {hN : 4 + k ≤ N} {hN1 : 4 + k + 1 ≤ N}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold 4 k N hN (orientedStructure k N) X}
    (B : ThetaBordism hN1 s t) : C(B.Slab, B.U) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction of the ambient tangent bundle `T(B.U)` to the compact slab `B.Slab`. -/
private abbrev SlabTangent {k N : ℕ} {hN : 4 + k ≤ N} {hN1 : 4 + k + 1 ≤ N}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold 4 k N hN (orientedStructure k N) X}
    (B : ThetaBordism hN1 s t) : B.Slab → Type :=
  Bundle.Pullback (inclSlab B) (TangentSpace (𝓡 5) (M := B.U))

private local instance instNonemptyTangent5 {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) U] (u : U) : Nonempty (TangentSpace (𝓡 5) u) := ⟨0⟩

private local instance instAddSlabTangent {k N : ℕ} {hN : 4 + k ≤ N} {hN1 : 4 + k + 1 ≤ N}
    {X : Type*} [TopologicalSpace X] {s t : ThetaSingularManifold 4 k N hN (orientedStructure k N) X}
    (B : ThetaBordism hN1 s t) (z : B.Slab) : AddCommGroup (SlabTangent B z) :=
  inferInstanceAs (AddCommGroup (TangentSpace (𝓡 5) z.1))

private lemma collar_tangent_pullback_p1 {k N : ℕ} {hN : 4 + k ≤ N} {hN1 : 4 + k + 1 ≤ N}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold 4 k N hN (orientedStructure k N) X}
    (B : ThetaBordism hN1 s t)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {I : TopologicalSpace.Opens ℝ} {O : TopologicalSpace.Opens B.U}
    (col : Diffeomorph ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 5) (M × ↥I) ↥O ∞)
    (τ₀ : ↥I) (ι : C(M, B.Slab)) (hι : ∀ x : M, (ι x).1 = (col (x, τ₀)).1) :
    (2 : ℤ) • pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M)) 1 =
      (2 : ℤ) • intTopCohomologyMap ι 4 (pontryaginClass (r := 5) (SlabTangent B) 1) := by
  let g : M × ↥I → B.U := fun p => (col p).1
  have hg : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 5) ∞ g := contMDiff_subtype_val.comp col.contMDiff
  let e4 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) := (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearEquiv
  let e1 : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let e5 : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] (Fin 5 → ℝ) := (EuclideanSpace.equiv (Fin 5) ℝ).toContinuousLinearEquiv
  let e41 : (EuclideanSpace ℝ (Fin 4) × ℝ) ≃L[ℝ] (Fin 5 → ℝ) := (snocVec 4).toContinuousLinearEquiv.trans e5
  let ψ : ∀ x : M, (TangentSpace (𝓡 4) x × ℝ) ≃ₗ[ℝ] SlabTangent B (ι x) := fun x =>
    (col.mfderivToContinuousLinearEquiv (by simp) (x, τ₀)).toLinearEquiv
  have hD_eq : ∀ x (v : TangentSpace (𝓡 4) x × ℝ),
      (ψ x v : EuclideanSpace ℝ (Fin 5)) = mfderiv ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 5) g (x, τ₀) v := fun x v => by
    let u := col (x, τ₀)
    have hcomp := mfderiv_comp (x, τ₀)
      ((contMDiff_subtype_val (U := O) u).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((col.contMDiff (x, τ₀)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    have hsub_id : ∀ w : EuclideanSpace ℝ (Fin 5),
        (mfderiv (𝓡 5) (𝓡 5) (Subtype.val : ↥O → B.U) u w : EuclideanSpace ℝ (Fin 5)) = w := fun w => by
      have hmd : MDifferentiableAt (𝓡 5) (𝓡 5) (Subtype.val : ↥O → B.U) u :=
        (contMDiff_subtype_val (U := O) u).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hloc : (extChartAt (𝓡 5) u.1 ∘ (Subtype.val : ↥O → B.U) ∘ (extChartAt (𝓡 5) u).symm) =ᶠ[𝓝 (extChartAt (𝓡 5) u u)] id := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(chartAt (EuclideanSpace ℝ (Fin 5)) u).target,
          (chartAt _ u).open_target.mem_nhds (mem_chart_target _ u), fun y hy => ?_⟩
        simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Function.comp_apply]
        change (chartAt (EuclideanSpace ℝ (Fin 5)) u.1) (((chartAt _ u.1).subtypeRestr ⟨u⟩).symm y).1 = y
        exact ((chartAt (EuclideanSpace ℝ (Fin 5)) u.1).subtypeRestr ⟨u⟩).right_inv hy
      change (if MDifferentiableAt (𝓡 5) (𝓡 5) (Subtype.val : ↥O → B.U) u then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 5) (𝓡 5) u (Subtype.val : ↥O → B.U)) (Set.range (𝓡 5))
          (extChartAt (𝓡 5) u u) else 0) w = w
      rw [if_pos hmd, writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
        hloc.fderiv_eq, fderiv_id]; rfl
    let v' : TangentSpace ((𝓡 4).prod 𝓘(ℝ, ℝ)) (x, τ₀) := v
    have h1 := congrArg (fun φ : TangentSpace ((𝓡 4).prod 𝓘(ℝ, ℝ)) (x, τ₀) →L[ℝ] TangentSpace (𝓡 5) u.1 => φ v') hcomp
    exact (hsub_id _).symm.trans h1.symm
  let φ_fn : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℝ)
      (TangentSpace (𝓡 4) (M := M) ×ᵇ Bundle.Trivial M ℝ) →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 5)) (SlabTangent B) :=
    fun p => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 5)) (ι p.1) (ψ p.1 p.2)
  have hφ_cont : Continuous φ_fn := by
    let toProd : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℝ)
        (TangentSpace (𝓡 4) (M := M) ×ᵇ Bundle.Trivial M ℝ) →
        TangentBundle ((𝓡 4).prod 𝓘(ℝ, ℝ)) (M × ↥I) :=
      fun p => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) × ℝ) (p.1, τ₀) p.2
    have htoProd : Continuous toProd := by
      refine continuous_to_totalSpace_vb (g := toProd)
        ((FiberBundle.continuous_proj _ _).prodMk continuous_const) fun p₀ => ?_
      let tM := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) (M := M)) p₀.1
      let U := (Bundle.TotalSpace.proj : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℝ)
          (TangentSpace (𝓡 4) (M := M) ×ᵇ Bundle.Trivial M ℝ) → M) ⁻¹' tM.baseSet
      refine ⟨U, tM.open_baseSet.preimage (FiberBundle.continuous_proj _ _),
        mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) (M := M)) p₀.1,
        fun _ hp => ⟨hp, mem_chart_source ℝ τ₀⟩, ?_⟩
      have h1 : ContinuousOn (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℝ)
          (TangentSpace (𝓡 4) (M := M) ×ᵇ Bundle.Trivial M ℝ) => (tM ⟨p.1, p.2.1⟩).2) U :=
        (continuous_snd.comp_continuousOn tM.continuousOn_toFun).comp
          (prodPr1 _ _).continuous.continuousOn (fun _ hp => tM.mem_source.mpr hp)
      have h2 : ContinuousOn (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℝ)
          (TangentSpace (𝓡 4) (M := M) ×ᵇ Bundle.Trivial M ℝ) => p.2.2) U :=
        (continuous_iff_continuousAt.mpr fun p =>
          ((FiberBundle.continuousAt_totalSpace (F := ℝ) (E := Bundle.Trivial M ℝ)
            (prodPr1 (Bundle.Trivial M ℝ) (TangentSpace (𝓡 4) (M := M)) ∘ prodSwap _ _)).mp
            ((prodPr1 _ _).continuous.comp (prodSwap _ _).continuous).continuousAt).2).continuousOn
      refine (h1.prodMk h2).congr fun p hp => ?_
      have hmemM : p.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) p₀.1).source := hp
      let c₁ := chartAt (EuclideanSpace ℝ (Fin 4)) p.1
      let c₂ := chartAt (EuclideanSpace ℝ (Fin 4)) p₀.1
      let dI := chartAt ℝ τ₀
      have hc12 : DifferentiableAt ℝ (c₂ ∘ c₁.symm) (c₁ p.1) := by
        have hch := (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) p.1)
        have hch2 := (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) p₀.1)
        have hcc := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 4)) hch hch2).1
        have hmem : c₁ p.1 ∈ (c₁.symm.trans c₂).source :=
          ⟨c₁.map_source (mem_chart_source _ p.1), by
            change c₁.symm (c₁ p.1) ∈ c₂.source; rw [c₁.left_inv (mem_chart_source _ p.1)]; exact hmemM⟩
        have hcc_at := hcc (c₁ p.1) (by simpa [modelWithCornersSelf_coe] using hmem)
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
          Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp] at hcc_at
        exact (hcc_at.contDiffAt ((c₁.symm.trans c₂).open_source.mem_nhds hmem)).differentiableAt (by simp)
      have hdI : HasFDerivAt (dI ∘ dI.symm) (ContinuousLinearMap.id ℝ ℝ) (dI τ₀) :=
        hasFDerivAt_id (dI τ₀) |>.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨dI.target, dI.open_target.mem_nhds (mem_chart_target ℝ τ₀), fun y hy => dI.right_inv hy⟩)
      have hpm := HasFDerivAt.prodMap (c₁ p.1, dI τ₀) hc12.hasFDerivAt hdI
      change fderivWithin ℝ (((c₂.prod dI) ∘ (c₁.prod dI).symm)) (Set.range ((𝓡 4).prod 𝓘(ℝ, ℝ))) (c₁ p.1, dI τ₀) p.2 =
        (fderivWithin ℝ (c₂ ∘ c₁.symm) (Set.range (𝓡 4)) (c₁ p.1) p.2.1, p.2.2)
      rw [ModelWithCorners.Boundaryless.range_eq_univ, ModelWithCorners.Boundaryless.range_eq_univ,
        fderivWithin_univ, fderivWithin_univ]
      change fderiv ℝ (Prod.map (c₂ ∘ c₁.symm) (dI ∘ dI.symm)) (c₁ p.1, dI τ₀) p.2 = _
      rw [hpm.fderiv]; rfl
    have htm : Continuous (tangentMap ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 5) g ∘ toProd) :=
      (hg.continuous_tangentMap (by simp)).comp htoProd
    have htm_eq : (fun p => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 5)) (E := TangentSpace (𝓡 5) (M := B.U))
        (ι p.1).1 (ψ p.1 p.2)) = tangentMap ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 5) g ∘ toProd :=
      funext fun p => Bundle.TotalSpace.ext (hι p.1) (heq_of_eq (hD_eq p.1 p.2))
    refine continuous_iff_continuousAt.mpr fun p =>
      (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 5)) (E := SlabTangent B) φ_fn).mpr
        ⟨(ι.continuous.comp (FiberBundle.continuous_proj _ _)).continuousAt, ?_⟩
    have htr := ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 5))
      (E := TangentSpace (𝓡 5) (M := B.U)) (x₀ := p) (tangentMap ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 5) g ∘ toProd)).mp
      htm.continuousAt).2
    rw [← htm_eq] at htr; exact htr
  have hpull := pontryaginClassGen_pullback (E := SlabTangent B)
    (E' := TangentSpace (𝓡 4) (M := M) ×ᵇ Bundle.Trivial M ℝ) e5 e41 ι ⟨φ_fn, hφ_cont⟩ ψ (fun _ _ => rfl) 1
  have hstab := pontryaginClassGen_add_trivial_two_smul (TangentSpace (𝓡 4) (M := M)) e4 e1 e41
  unfold pontryaginClass
  rw [← hstab, ← hpull]

/-- **Oriented `ThetaBordism` Invariance of `p₁`:** oriented bordant 4-manifolds have equal first
Pontryagin numbers. -/
theorem thetaBordism_firstPontryaginNumber_eq {k N : ℕ} {hN : 4 + k ≤ N} {hN1 : 4 + k + 1 ≤ N}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold 4 k N hN (orientedStructure k N) X}
    (B : ThetaBordism hN1 s t) :
    intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := s.M)) 1)
        (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)) =
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := t.M)) 1)
        (intManifoldFundamentalClass 4 t.M (thetaManifoldIntOrientation t)) := by
  let iL : C(s.M, B.Slab) := ⟨(ThetaBordism.Slab.slabLeftCollar B).bdy, (ThetaBordism.Slab.slabLeftCollar B).continuous_bdy⟩
  let iR : C(t.M, B.Slab) := ⟨(ThetaBordism.Slab.slabRightCollar B).bdy, (ThetaBordism.Slab.slabRightCollar B).continuous_bdy⟩
  have hL := collar_tangent_pullback_p1 B B.leftCollar ⟨0, neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩ iL
    (fun x => congrArg (fun r => (B.leftCollar (x, r)).1) (Subtype.ext (by simp [ThetaBordism.Slab.leftSide])))
  have hR := collar_tangent_pullback_p1 B B.rightCollar ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩ iR
    (fun x => congrArg (fun r => (B.rightCollar (x, r)).1) (Subtype.ext (by simp [ThetaBordism.Slab.rightSide])))
  have h2 : (2 : ℤ) * intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := s.M)) 1)
        (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)) =
      (2 : ℤ) * intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := t.M)) 1)
        (intManifoldFundamentalClass 4 t.M (thetaManifoldIntOrientation t)) := by
    change (2 : ℤ) • intTopKronecker 4 _ _ = (2 : ℤ) • intTopKronecker 4 _ _
    conv_lhs => rw [← LinearMap.smul_apply, ← map_zsmul, hL, map_zsmul, LinearMap.smul_apply]
    conv_rhs => rw [← LinearMap.smul_apply, ← map_zsmul, hR, map_zsmul, LinearMap.smul_apply]
    change (2 : ℤ) • intTopKronecker 4 (intTopCohomologyMap iL 4 _) _ =
      (2 : ℤ) • intTopKronecker 4 (intTopCohomologyMap iR 4 _) _
    rw [intTopKronecker_natural, intTopKronecker_natural, thetaBordism_boundary_pushforward_eq B]
  omega

private lemma firstPontryaginNumber_empty (O : IntManifoldOrientation 4 PEmpty) :
    intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := PEmpty)) 1)
      (intManifoldFundamentalClass 4 PEmpty O) = 0 := by
  have h0 : intManifoldFundamentalClass 4 PEmpty O = 0 := by
    refine Quotient.inductionOn' (intManifoldFundamentalClass 4 PEmpty O) fun c => ?_
    have hc : c.1 = 0 := Finsupp.ext fun σ =>
      (((TopCat.of PEmpty).toSSetObjEquiv (op ⦋4⦌) σ) (stdSimplexZeroVertex 4)).elim
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext (by rw [map_zero]; exact hc.symm)⟩
  unfold intTopKronecker; rw [h0, map_zero]

private lemma contMDiff_sum_openEmb {A M : Type} [TopologicalSpace A] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (ι : A → M) (hι : IsOpenEmbedding ι)
    (hchart : ∀ x : A, chartAt (EuclideanSpace ℝ (Fin 4)) (ι x) =
      (chartAt (EuclideanSpace ℝ (Fin 4)) x).lift_openEmbedding hι) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ ι ∧ ∀ x : A, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) ι x) := by
  have hloc : ∀ x : A, (extChartAt (𝓡 4) (ι x) ∘ ι ∘ (extChartAt (𝓡 4) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 4) x x)] id := fun x => by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(chartAt (EuclideanSpace ℝ (Fin 4)) x).target,
      (chartAt _ x).open_target.mem_nhds (mem_chart_target _ x), fun y hy => ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      Function.comp_apply, hchart x, OpenPartialHomeomorph.lift_openEmbedding_apply,
      (chartAt _ x).right_inv hy, id_eq]
  have hsm : ContMDiff (𝓡 4) (𝓡 4) ∞ ι := fun x => by
    rw [contMDiffAt_iff]
    refine ⟨hι.continuous.continuousAt, ?_⟩
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
    exact contDiffAt_id.congr_of_eventuallyEq (hloc x)
  refine ⟨hsm, fun x => ?_⟩
  have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) ι x := (hsm x).mdifferentiableAt (by simp)
  have hf : ∀ v : EuclideanSpace ℝ (Fin 4), (mfderiv (𝓡 4) (𝓡 4) ι x v : EuclideanSpace ℝ (Fin 4)) = v := fun v => by
    change (if MDifferentiableAt (𝓡 4) (𝓡 4) ι x then
      fderivWithin ℝ (writtenInExtChartAt (𝓡 4) (𝓡 4) x ι) (Set.range (𝓡 4)) (extChartAt (𝓡 4) x x) else 0) v = v
    rw [if_pos hmd, writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
      (hloc x).fderiv_eq, fderiv_id]; rfl
  exact ⟨fun u v huv => (hf u).symm.trans (huv.trans (hf v)), fun v => ⟨v, hf v⟩⟩

private lemma firstPontryaginNumber_sum {M₁ M₂ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁] [IsManifold (𝓡 4) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂] [IsManifold (𝓡 4) ∞ M₂]
    [T2Space (M₁ ⊕ M₂)] (O₁ : IntManifoldOrientation 4 M₁) (O₂ : IntManifoldOrientation 4 M₂) :
    intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₁ ⊕ M₂)) 1)
        (intManifoldFundamentalClass 4 (M₁ ⊕ M₂) (O₁.sum O₂)) =
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₁)) 1)
        (intManifoldFundamentalClass 4 M₁ O₁) +
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₂)) 1)
        (intManifoldFundamentalClass 4 M₂ O₂) := by
  let inlC : C(M₁, M₁ ⊕ M₂) := ⟨Sum.inl, continuous_inl⟩
  let inrC : C(M₂, M₁ ⊕ M₂) := ⟨Sum.inr, continuous_inr⟩
  have hμ : intManifoldFundamentalClass 4 (M₁ ⊕ M₂) (O₁.sum O₂) =
      intTopHomologyMap inlC 4 (intManifoldFundamentalClass 4 M₁ O₁) +
      intTopHomologyMap inrC 4 (intManifoldFundamentalClass 4 M₂ O₂) := by
    have h := congrArg (intTopHomologySumEquiv M₁ M₂ 4).symm (intManifoldFundamentalClass_sum O₁ O₂)
    rw [LinearEquiv.symm_apply_apply] at h; exact h
  have hpull_side : ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A]
      [IsManifold (𝓡 4) ∞ A] (ι : C(A, M₁ ⊕ M₂)),
      ContMDiff (𝓡 4) (𝓡 4) ∞ ι → (∀ x, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) ι x)) →
      intTopCohomologyMap ι 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₁ ⊕ M₂)) 1) =
        pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := A)) 1 := fun {A} _ _ _ _ ι hι_sm hι_bij => by
    let e4 := (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearEquiv
    exact pontryaginClassGen_pullback e4 e4 ι
      ⟨tangentMap (𝓡 4) (𝓡 4) ι, hι_sm.continuous_tangentMap (by simp)⟩
      (fun x => LinearEquiv.ofBijective (mfderiv (𝓡 4) (𝓡 4) ι x).toLinearMap (hι_bij x)) (fun _ _ => rfl) 1
  have hL_diff := contMDiff_sum_openEmb (Sum.inl : M₁ → M₁ ⊕ M₂) IsOpenEmbedding.inl fun x => by
    unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin 4)))]; rfl
  have hR_diff := contMDiff_sum_openEmb (Sum.inr : M₂ → M₁ ⊕ M₂) IsOpenEmbedding.inr fun y => by
    unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin 4)))]; rfl
  have hL : intTopCohomologyMap inlC 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₁ ⊕ M₂)) 1) =
      pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₁)) 1 :=
    hpull_side inlC hL_diff.1 hL_diff.2
  have hR : intTopCohomologyMap inrC 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₁ ⊕ M₂)) 1) =
      pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M₂)) 1 :=
    hpull_side inrC hR_diff.1 hR_diff.2
  rw [hμ]; unfold intTopKronecker; rw [map_add]
  change intTopKronecker 4 _ (intTopHomologyMap inlC 4 _) + intTopKronecker 4 _ (intTopHomologyMap inrC 4 _) = _
  rw [← intTopKronecker_natural, ← intTopKronecker_natural, hL, hR]

/-- **First Pontryagin Number Bordism Homomorphism** `p₁ : Ω₄^{SO}(pt) →+ ℤ`. -/
def firstPontryaginBordismHom (m N : ℕ) (h2 : 2 ≤ 4 + m) (hN2 : 4 + m + 2 ≤ N) :
    ThetaBordismGroup 4 m N h2 hN2 (orientedStructure m N) PUnit.{1} →+ ℤ where
  toFun := Quotient.lift (fun s => intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := s.M)) 1)
      (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)))
    fun _ _ ⟨B⟩ => thetaBordism_firstPontryaginNumber_eq B
  map_zero' := firstPontryaginNumber_empty _
  map_add' a b := Quotient.inductionOn₂ a b fun s t => by
    have : T2Space (s.M ⊕ t.M) := (s.sum (by omega) t).t2M
    exact (congrArg (intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := s.M ⊕ t.M)) 1))
        (congrArg (intManifoldFundamentalClass 4 (s.M ⊕ t.M)) (thetaManifoldIntOrientation_sum (by omega) s t))).trans
      (firstPontryaginNumber_sum (thetaManifoldIntOrientation s) (thetaManifoldIntOrientation t))

@[simp] lemma firstPontryaginBordismHom_mk (m N : ℕ) (h2 : 2 ≤ 4 + m) (hN2 : 4 + m + 2 ≤ N)
    (s : ThetaSingularManifold 4 m N (by omega) (orientedStructure m N) PUnit.{1}) :
    firstPontryaginBordismHom m N h2 hN2 (ThetaBordismGroup.mk s) =
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := s.M)) 1)
        (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)) := rfl

/-! ### 3. First Pontryagin Class of a Complex Line Bundle: `p₁(L) = c₁(L)²` -/

/-- `ℝ`-linear homeomorphism `ℂ ≃L[ℝ] (Fin 2 → ℝ)` sending `z ↦ ![z.re, z.im]`. -/
def complexToFin2Real : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  let eL : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun r z => by ext i; fin_cases i <;> simp
      left_inv := fun _ => Complex.ext rfl rfl
      right_inv := fun _ => by ext i; fin_cases i <;> rfl }
  { eL with
    continuous_toFun := eL.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional }

/-- For every complex line bundle `L → B` over a compact base `B`, `p₁(L) = c₁(L)²` in `H⁴(B; ℤ)`. -/
theorem pontryaginClass_complexLine_eq_c1_sq {B : Type} [TopologicalSpace B] [CompactSpace B]
    (L : B → Type) [TopologicalSpace (Bundle.TotalSpace ℂ L)] [∀ b, TopologicalSpace (L b)]
    [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)] [∀ b, Module ℝ (L b)] [∀ b, IsScalarTower ℝ ℂ (L b)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L] :
    pontryaginClassGen L complexToFin2Real 1 =
      intCohomologyCast (topSSet B) (by omega : 2 + 2 = 4)
        (intCup (topSSet B)
          (chernClassGen L (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1)
          (chernClassGen L (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1)) := by
  let e1 : ℂ ≃L[ℂ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let _ := instTopologicalSpaceComplexifyTotal (F := ℂ) (r := 2) L
  let _ := instFiberBundleComplexify L complexToFin2Real
  let _ := instVectorBundleComplexComplexify L complexToFin2Real
  let _ := vectorBundleReal_of_complex_fin (r := 2) (ComplexifyBundle L)
  let _ := instTopologicalSpaceConjTotal (F := ℂ) (r := 1) L
  let _ := instFiberBundleConj L e1
  let _ := instVectorBundleComplexConj L e1
  let _ := vectorBundleReal_of_complex_fin (r := 1) (ConjBundle L)
  let e2L : (ℂ × (Fin 1 → ℂ)) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun p => ![p.1, p.2 0]
      invFun := fun v => (v 0, fun _ => v 1)
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => by fin_cases i; rfl)
      right_inv := fun _ => by ext i; fin_cases i <;> rfl }
  let e2 : (ℂ × (Fin 1 → ℂ)) ≃L[ℂ] (Fin 2 → ℂ) :=
    { e2L with
      continuous_toFun := e2L.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e2L.symm.toLinearMap.continuous_of_finiteDimensional }
  let ψ : ∀ b : B, ComplexifyBundle L b ≃ₗ[ℂ] (L ×ᵇ ConjBundle L) b := fun b =>
    { toFun := fun z => (z.re + Complex.I • z.im, ⟨z.re - Complex.I • z.im⟩)
      invFun := fun p => ⟨(2⁻¹ : ℝ) • (p.1 + p.2.val), (2⁻¹ : ℝ) • ((-Complex.I) • (p.1 - p.2.val))⟩
      map_add' := fun x y => Prod.ext
        (by change (x.re + y.re) + Complex.I • (x.im + y.im) = (x.re + Complex.I • x.im) + (y.re + Complex.I • y.im)
            rw [smul_add]; abel)
        (ConjFiber.ext (by
            change (x.re + y.re) - Complex.I • (x.im + y.im) = (x.re - Complex.I • x.im) + (y.re - Complex.I • y.im)
            rw [smul_add]; abel))
      map_smul' := fun c z => by
        have hI2 : Complex.I • (Complex.I • z.im) = -z.im := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        have hre : c.re • z.re = (c.re : ℂ) • z.re := (algebraMap_smul ℂ c.re z.re).symm
        have him : c.im • z.im = (c.im : ℂ) • z.im := (algebraMap_smul ℂ c.im z.im).symm
        have hre2 : c.re • z.im = (c.re : ℂ) • z.im := (algebraMap_smul ℂ c.re z.im).symm
        have him2 : c.im • z.re = (c.im : ℂ) • z.re := (algebraMap_smul ℂ c.im z.re).symm
        refine Prod.ext ?_ (ConjFiber.ext ?_)
        · change (c.re • z.re - c.im • z.im) + Complex.I • (c.im • z.re + c.re • z.im) = c • (z.re + Complex.I • z.im)
          rw [smul_add, smul_add, hre, him, hre2, him2, smul_smul, smul_smul, smul_smul]
          conv_rhs => rw [show c = (c.re : ℂ) + (c.im : ℂ) * Complex.I from (Complex.re_add_im c).symm]
          simp only [add_smul, mul_smul, hI2, sub_eq_add_neg, mul_comm Complex.I]
          rw [smul_neg]; abel
        · change (c.re • z.re - c.im • z.im) - Complex.I • (c.im • z.re + c.re • z.im) = star c • (z.re - Complex.I • z.im)
          rw [smul_add, smul_sub, hre, him, hre2, him2, smul_smul, smul_smul, smul_smul]
          conv_rhs => rw [show star c = (c.re : ℂ) - (c.im : ℂ) * Complex.I from by apply Complex.ext <;> simp]
          simp only [sub_eq_add_neg, add_smul, neg_smul, mul_smul, hI2, mul_comm Complex.I]
          rw [smul_neg, neg_neg]; abel
      left_inv := fun ⟨u, v⟩ => Complexify.ext
        (by change (2⁻¹ : ℝ) • ((u + Complex.I • v) + (u - Complex.I • v)) = u
            rw [show (u + Complex.I • v) + (u - Complex.I • v) = (2 : ℝ) • u by rw [two_smul]; abel,
              smul_smul]; norm_num)
        (by change (2⁻¹ : ℝ) • ((-Complex.I) • ((u + Complex.I • v) - (u - Complex.I • v))) = v
            rw [show (u + Complex.I • v) - (u - Complex.I • v) = (2 : ℝ) • (Complex.I • v) by rw [two_smul]; abel,
              ← algebraMap_smul ℂ (2 : ℝ), smul_smul, smul_smul,
              show (-Complex.I) * algebraMap ℝ ℂ 2 * Complex.I = algebraMap ℝ ℂ 2 by
                change (-Complex.I) * (2 : ℂ) * Complex.I = (2 : ℂ)
                calc (-Complex.I) * (2 : ℂ) * Complex.I = -(2 : ℂ) * (Complex.I * Complex.I) := by ring
                  _ = 2 := by rw [Complex.I_mul_I]; ring, algebraMap_smul, smul_smul]; norm_num)
      right_inv := fun ⟨x, ⟨y⟩⟩ => by
        have h1 : Complex.I • ((2⁻¹ : ℝ) • ((-Complex.I) • (x - y))) = (2⁻¹ : ℝ) • (x - y) := by
          rw [← algebraMap_smul ℂ (2⁻¹ : ℝ), smul_smul, smul_smul,
            show Complex.I * algebraMap ℝ ℂ 2⁻¹ * (-Complex.I) = algebraMap ℝ ℂ 2⁻¹ by
              change Complex.I * ((2⁻¹ : ℝ) : ℂ) * (-Complex.I) = ((2⁻¹ : ℝ) : ℂ)
              calc Complex.I * ((2⁻¹ : ℝ) : ℂ) * (-Complex.I) = -((2⁻¹ : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
                _ = ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring, algebraMap_smul]
        refine Prod.ext ?_ (ConjFiber.ext ?_)
        · change (2⁻¹ : ℝ) • (x + y) + Complex.I • ((2⁻¹ : ℝ) • ((-Complex.I) • (x - y))) = x
          rw [h1, ← smul_add, show (x + y) + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul]; norm_num
        · change (2⁻¹ : ℝ) • (x + y) - Complex.I • ((2⁻¹ : ℝ) • ((-Complex.I) • (x - y))) = y
          rw [h1, ← smul_sub, show (x + y) - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel, smul_smul]; norm_num }
  let φ_fn : Bundle.TotalSpace (Fin 2 → ℂ) (ComplexifyBundle L) →
      Bundle.TotalSpace (ℂ × (Fin 1 → ℂ)) (L ×ᵇ ConjBundle L) :=
    fun x => Bundle.TotalSpace.mk' (ℂ × (Fin 1 → ℂ)) x.1 (ψ x.1 x.2)
  have hφ : Continuous φ_fn := continuous_to_totalSpace_vb (g := φ_fn)
    (FiberBundle.continuous_proj (Fin 2 → ℂ) (ComplexifyBundle L)) fun x₀ => by
    let t := trivializationAt ℂ L x₀.1
    let U := (Bundle.TotalSpace.proj : Bundle.TotalSpace (Fin 2 → ℂ) (ComplexifyBundle L) → B) ⁻¹' t.baseSet
    refine ⟨U, t.open_baseSet.preimage (FiberBundle.continuous_proj _ _),
      mem_baseSet_trivializationAt ℂ L x₀.1, fun _ hx => ⟨hx, hx⟩, ?_⟩
    have hto : Continuous (fun x : Bundle.TotalSpace (Fin 2 → ℂ) (ComplexifyBundle L) =>
        Bundle.TotalSpace.mk' (ℂ × ℂ) (E := L ×ᵇ L) x.1 (x.2.re, x.2.im)) := continuous_induced_dom
    let t2 := t.prod t
    have htr : ContinuousOn (fun x => (t2 (Bundle.TotalSpace.mk' (ℂ × ℂ) (E := L ×ᵇ L) x.1 (x.2.re, x.2.im))).2) U :=
      (continuous_snd.comp_continuousOn t2.continuousOn_toFun).comp hto.continuousOn (fun _ hx => t2.mem_source.mpr ⟨hx, hx⟩)
    have hre_c : ContinuousOn (fun x => (t ⟨x.1, x.2.re⟩).2) U := (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)).comp_continuousOn htr
    have him_c : ContinuousOn (fun x => (t ⟨x.1, x.2.im⟩).2) U := (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ)).comp_continuousOn htr
    refine ((hre_c.add ((continuousOn_const (c := Complex.I)).mul him_c)).prodMk
        (continuousOn_pi.mpr fun _ => continuous_star.comp_continuousOn
          (hre_c.sub ((continuousOn_const (c := Complex.I)).mul him_c)))).congr
      fun x hx => ?_
    have hlin := t.linear ℂ hx
    refine Prod.ext (by change (t ⟨x.1, x.2.re + Complex.I • x.2.im⟩).2 = _; rw [hlin.map_add, hlin.map_smul]; rfl)
      (funext fun _ => by
        change star ((t ⟨x.1, x.2.re - Complex.I • x.2.im⟩).2) = star ((t ⟨x.1, x.2.re⟩).2 - Complex.I * (t ⟨x.1, x.2.im⟩).2)
        rw [sub_eq_add_neg, hlin.map_add, show -(Complex.I • x.2.im) = (-Complex.I) • x.2.im by rw [neg_smul],
          hlin.map_smul]; congr 1; ring)
  have hiso : chernClassGen (ComplexifyBundle L) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) 2 =
      chernClassGen (F := ℂ × (Fin 1 → ℂ)) (L ×ᵇ ConjBundle L) e2 2 := by
    have h := chernClassGen_pullback (E := L ×ᵇ ConjBundle L) (E' := ComplexifyBundle L)
      e2 (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) (ContinuousMap.id B) ⟨φ_fn, hφ⟩ ψ (fun _ _ => rfl) 2
    have hid : ∀ z : IntTopCohomology B 4, intTopCohomologyMap (ContinuousMap.id B) 4 z = z :=
      fun z => Quotient.inductionOn' z fun _ => rfl
    exact h.symm.trans (hid _)
  unfold pontryaginClassGen
  rw [hiso, chernClassGen_whitney_sum L (ConjBundle L) e1 (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) e2 2]
  unfold chernSeqMul
  rw [Fin.sum_univ_three]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have ht0 : intCohomologyCast (topSSet B) (by omega : 2 * 0 + 2 * (2 - 0) = 2 * 2)
      (intCup (topSSet B) (chernClassGen L e1 0)
        (chernClassGen (ConjBundle L) (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) (2 - 0))) = 0 := by
    change intCohomologyCast (topSSet B) (by omega : 2 * 0 + 2 * 2 = 2 * 2)
      (intCup (topSSet B) (chernClassGen L e1 0)
        (chernClassGen (ConjBundle L) (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) 2)) = 0
    rw [chernClassGen_gt (r := 1) (ConjBundle L) _ (by omega : 1 < 2), map_zero, map_zero]
  have ht2 : intCohomologyCast (topSSet B) (by omega : 2 * 2 + 2 * (2 - 2) = 2 * 2)
      (intCup (topSSet B) (chernClassGen L e1 2)
        (chernClassGen (ConjBundle L) (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) (2 - 2))) = 0 := by
    rw [chernClassGen_gt (r := 1) L e1 (by omega : 1 < 2), map_zero, LinearMap.zero_apply, map_zero]
  have ht1 : intCohomologyCast (topSSet B) (by omega : 2 * 1 + 2 * (2 - 1) = 2 * 2)
      (intCup (topSSet B) (chernClassGen L e1 1)
        (chernClassGen (ConjBundle L) (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) (2 - 1))) =
      -intCohomologyCast (topSSet B) (by omega : 2 * 1 + 2 * 1 = 2 * 2)
        (intCup (topSSet B) (chernClassGen L e1 1) (chernClassGen L e1 1)) := by
    change intCohomologyCast (topSSet B) (by omega : 2 * 1 + 2 * 1 = 2 * 2)
      (intCup (topSSet B) (chernClassGen L e1 1)
        (chernClassGen (ConjBundle L) (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) 1)) = _
    rw [chernClassGen_conj L e1 1, pow_one, neg_one_zsmul, map_neg, map_neg]
  rw [ht0, ht2, ht1, zero_add, add_zero, pow_one, neg_one_zsmul, map_neg, map_neg, neg_neg, intCohomologyCast_comp]

end SymmetryPhysics.Topology.GeometricBordism
