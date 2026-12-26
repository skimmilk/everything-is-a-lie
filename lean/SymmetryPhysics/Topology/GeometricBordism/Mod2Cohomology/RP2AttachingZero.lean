/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LocalEuclideanHomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2RelativeChains
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2Cover
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularSubdivision

/-!
# Concrete Homology Bridge and Vanishing of the Degree-2 Attaching Map on `H_1(S¹; 𝔽₂)`

This module establishes two ingredients for the mod-2 homology of `RealProjManifold 2`:
1. **Concrete homology bridge:** `mod2HomologyEquivHMod2` identifies the concrete quotient
   homology `Mod2RelativeHomology.Mod2Homology X k` linearly and naturally with Mathlib's
   categorical `(HMod2 k).obj (TopCat.of X)`.
2. **Vanishing of `sqSphere1` on `H_1(S¹; 𝔽₂)`:** Constructing the explicit fundamental 1-cycle
   `γ₊ + γ₋` on `SmoothSphere 1`, we prove it is non-trivial in `H_1(S¹; 𝔽₂)` (via
   `SingularSubdivision.smallRetract` on the two-punctured cover `S¹ \ {(0, ∓1)}`) while its
   image under `sqSphere1` bounds an explicit 2-chain. Given `H_1(S¹; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`, this
   forces `(HMod2 1).map sqSphere1Hom = 0` and hence `mvIncl rp2U rp2V 1 = 0`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Metric Set Topology
open scoped BigOperators
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision

namespace SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

private lemma mod2_add_self_el {M : Type*} [AddCommGroup M] [Module F2 M] (x : M) : x + x = 0 := by
  have h : (2 : F2) = 0 := by decide
  calc x + x = (2 : F2) • x := (two_smul F2 x).symm
    _ = (0 : F2) • x := by rw [h]
    _ = 0 := zero_smul F2 x

/-! ### 1. Natural Linear Equivalence `Mod2Homology X k ≃ₗ[ZMod 2] (HMod2 k).obj (TopCat.of X)` -/

private lemma downNat_prev (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 :=
  ComplexShape.prev_eq' (ComplexShape.down ℕ) rfl

private lemma downNat_next (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero => exact ComplexShape.next_eq_self (ComplexShape.down ℕ) 0 (by simp)
  | succ m => exact ComplexShape.next_eq' (ComplexShape.down ℕ) rfl

/-- Natural linear equivalence identifying `Mod2RelativeHomology.Mod2Homology X k` with
Mathlib's categorical `(HMod2 k).obj (TopCat.of X)`. -/
def mod2HomologyEquivHMod2 (X : Type) [TopologicalSpace X] (k : ℕ) :
    Mod2Homology X k ≃ₗ[ZMod 2] (HMod2 k).obj (TopCat.of X) := by
  let K := mod2ChainComplex X
  let S := K.sc' (k + 1) k (k - 1)
  let hData := S.moduleCatLeftHomologyData
  let iso : (HMod2 k).obj (TopCat.of X) ≅ hData.H :=
    K.homologyIsoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k) ≪≫ hData.homologyIso
  let eCat : (HMod2 k).obj (TopCat.of X) ≃ₗ[ZMod 2]
      (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) := isoToLinearEquiv iso
  have hker : Mod2Cycles X k = LinearMap.ker S.g.hom := by
    cases k with
    | zero =>
      have hg : S.g = 0 := K.shape 0 0 (by simp)
      change (⊤ : Submodule (ZMod 2) (Mod2Chain X 0)) = LinearMap.ker S.g.hom
      rw [hg]; exact LinearMap.ker_zero.symm
    | succ m => rfl
  let eCyc : Mod2Cycles X k ≃ₗ[ZMod 2] LinearMap.ker S.g.hom := LinearEquiv.ofEq _ _ hker
  have hsub : (gradedBoundariesInCycles (boundary X) k).map eCyc.toLinearMap =
      S.moduleCatToCycles.range := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_range, Subtype.exists]
    constructor
    · rintro ⟨a, _, ⟨b, hb⟩, hab⟩
      refine ⟨b, Subtype.ext ?_⟩
      exact hb.trans (congrArg Subtype.val hab)
    · rintro ⟨b, hb⟩; exact ⟨x, hker ▸ hx, ⟨b, congrArg Subtype.val hb⟩, rfl⟩
  exact (Submodule.Quotient.equiv _ _ eCyc hsub).trans eCat.symm

lemma mod2HomologyEquivHMod2_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (z : Mod2Homology X k) :
    mod2HomologyEquivHMod2 Y k (homologyMap f k z) =
      ((HMod2 k).map (TopCat.ofHom f)) (mod2HomologyEquivHMod2 X k z) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let KX := mod2ChainComplex X; let KY := mod2ChainComplex Y
  let fC : KX ⟶ KY := singularChainMap (TopCat.ofHom f)
  let SX := KX.sc' (k + 1) k (k - 1); let SY := KY.sc' (k + 1) k (k - 1)
  let φ : SX ⟶ SY :=
    { τ₁ := fC.f (k + 1), τ₂ := fC.f k, τ₃ := fC.f (k - 1)
      comm₁₂ := fC.comm (k + 1) k, comm₂₃ := fC.comm k (k - 1) }
  let isoX := KX.homologyIsoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k) ≪≫
    SX.moduleCatLeftHomologyData.homologyIso
  let isoY := KY.homologyIsoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k) ≪≫
    SY.moduleCatLeftHomologyData.homologyIso
  have hkerX : ∀ {a : Mod2Chain X k}, a ∈ Mod2Cycles X k → a ∈ LinearMap.ker SX.g.hom := by
    intro a ha; cases k with
    | zero => have hg : SX.g = 0 := KX.shape 0 0 (by simp); rw [hg]; trivial
    | succ m => exact ha
  have hkerY : ∀ {a : Mod2Chain Y k}, a ∈ Mod2Cycles Y k → a ∈ LinearMap.ker SY.g.hom := by
    intro a ha; cases k with
    | zero => have hg : SY.g = 0 := KY.shape 0 0 (by simp); rw [hg]; trivial
    | succ m => exact ha
  let mCyc : SX.moduleCatLeftHomologyData.K ⟶ SY.moduleCatLeftHomologyData.K :=
    ModuleCat.ofHom ((fC.f k).hom.restrict fun x (hx : SX.g.hom x = 0) => by
      change SY.g.hom ((fC.f k).hom x) = 0
      have hcomm := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (fC.comm k (k - 1))) x
      change SY.g.hom ((fC.f k).hom x) = (fC.f (k - 1)).hom (SX.g.hom x) at hcomm
      rw [hcomm, hx]; exact map_zero (fC.f (k - 1)).hom)
  let mH : SX.moduleCatLeftHomologyData.H ⟶ SY.moduleCatLeftHomologyData.H :=
    ModuleCat.ofHom (Submodule.mapQ SX.moduleCatToCycles.range SY.moduleCatToCycles.range mCyc.hom
      (by rintro _ ⟨b, rfl⟩; exact ⟨(fC.f (k + 1)).hom b, Subtype.ext
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (fC.comm (k + 1) k)) b)⟩))
  have hScNat : HomologicalComplex.homologyMap fC k ≫
      (KY.homologyIsoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k)).hom =
      (KX.homologyIsoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k)).hom ≫
        ShortComplex.homologyMap φ := by
    change ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ) k).map fC) ≫
        ShortComplex.homologyMap (KY.isoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k)).hom =
      ShortComplex.homologyMap (KX.isoSc' (k + 1) k (k - 1) (downNat_prev k) (downNat_next k)).hom ≫
        ShortComplex.homologyMap φ
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]; congr 1
    have hprev := downNat_prev k; have hnext := downNat_next k
    refine ShortComplex.Hom.ext ?_ ?_ ?_
    · change fC.f _ ≫ (KY.XIsoOfEq hprev).hom = (KX.XIsoOfEq hprev).hom ≫ fC.f _
      generalize (ComplexShape.down ℕ).prev k = p at hprev ⊢; subst hprev; simp
    · change fC.f k ≫ 𝟙 _ = 𝟙 _ ≫ fC.f k; simp
    · change fC.f _ ≫ (KY.XIsoOfEq hnext).hom = (KX.XIsoOfEq hnext).hom ≫ fC.f _
      generalize (ComplexShape.down ℕ).next k = q at hnext ⊢; subst hnext; simp
  have hModNat : ShortComplex.homologyMap φ ≫ SY.moduleCatLeftHomologyData.homologyIso.hom =
      SX.moduleCatLeftHomologyData.homologyIso.hom ≫ mH := by
    rw [← cancel_epi SX.homologyπ, ← Category.assoc, ShortComplex.homologyπ_naturality,
      Category.assoc, SY.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom,
      ← Category.assoc, ← Category.assoc,
      SX.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom, Category.assoc]
    have hCycNat : ShortComplex.cyclesMap φ ≫ SY.moduleCatLeftHomologyData.cyclesIso.hom =
        SX.moduleCatLeftHomologyData.cyclesIso.hom ≫ mCyc := by
      rw [← cancel_mono SY.moduleCatLeftHomologyData.i, Category.assoc, Category.assoc,
        SY.moduleCatLeftHomologyData.cyclesIso_hom_comp_i, ShortComplex.cyclesMap_i]
      have hcomm : mCyc ≫ SY.moduleCatLeftHomologyData.i = SX.moduleCatLeftHomologyData.i ≫ φ.τ₂ := rfl
      rw [hcomm, ← Category.assoc, SX.moduleCatLeftHomologyData.cyclesIso_hom_comp_i]
    rw [← Category.assoc, hCycNat, Category.assoc]; rfl
  have hNat : HomologicalComplex.homologyMap fC k ≫ isoY.hom = isoX.hom ≫ mH := by
    dsimp only [isoX, isoY, Iso.trans_hom]
    rw [← Category.assoc, hScNat, Category.assoc, hModNat, Category.assoc]
  apply (isoToLinearEquiv isoY).injective
  have hEvalX : (isoToLinearEquiv isoX) (mod2HomologyEquivHMod2 X k (homologyMk X k ⟨c, hc⟩)) =
      Submodule.Quotient.mk ⟨c, hkerX hc⟩ := by
    dsimp only [mod2HomologyEquivHMod2, LinearEquiv.trans_apply]
    exact LinearEquiv.apply_symm_apply (isoToLinearEquiv isoX) _
  have hEvalY : (isoToLinearEquiv isoY) (mod2HomologyEquivHMod2 Y k
      (homologyMap f k (homologyMk X k ⟨c, hc⟩))) =
      Submodule.Quotient.mk ⟨chainMap f k c, hkerY (chainMap_mem_cycles f hc)⟩ := by
    dsimp only [mod2HomologyEquivHMod2, LinearEquiv.trans_apply]
    exact LinearEquiv.apply_symm_apply (isoToLinearEquiv isoY) _
  change (isoToLinearEquiv isoY) (mod2HomologyEquivHMod2 Y k (homologyMap f k (homologyMk X k ⟨c, hc⟩))) =
    (HomologicalComplex.homologyMap fC k ≫ isoY.hom)
      (mod2HomologyEquivHMod2 X k (homologyMk X k ⟨c, hc⟩))
  rw [hEvalY, hNat]
  change _ = mH ((isoToLinearEquiv isoX) (mod2HomologyEquivHMod2 X k (homologyMk X k ⟨c, hc⟩)))
  rw [hEvalX]; rfl

/-! ### 2. Explicit Fundamental 1-Cycle on `SmoothSphere 1` -/

/-- Point `(cos θ, sin θ)` on `SmoothSphere 1`. -/
private def circlePt (θ : ℝ) : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [Metric.mem_sphere, dist_zero_right]
    have h : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]⟩

private lemma continuous_circlePt : Continuous circlePt := by
  refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma sqSphere1_circlePt (θ : ℝ) : sqSphere1 (circlePt θ) = circlePt (2 * θ) := by
  apply Subtype.ext; apply PiLp.ext; intro i
  fin_cases i
  · change Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ); rw [Real.cos_two_mul']
  · change 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ); rw [Real.sin_two_mul]; ring

private lemma circlePt_two_pi_sub (θ : ℝ) : circlePt (2 * Real.pi - θ) = circlePt (-θ) := by
  apply Subtype.ext; apply PiLp.ext; intro i
  fin_cases i
  · change Real.cos (2 * Real.pi - θ) = Real.cos (-θ); rw [Real.cos_two_pi_sub, Real.cos_neg]
  · change Real.sin (2 * Real.pi - θ) = Real.sin (-θ); rw [Real.sin_two_pi_sub, Real.sin_neg]

private lemma toSSet_δ_eval {X : Type} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (σ : SingularSimplex X (n + 1)) (t : StdSimp n) :
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t =
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌) σ (affineSimplex (faceVerts i) t) := by
  rw [← precompAff_faceVerts (TopCat.of X) σ i]; rfl

/-- Upper semicircular 1-simplex `t ↦ (cos(π t_1), sin(π t_1))`. -/
private def upperArcSimplex : SingularSimplex (SmoothSphere 1) 1 :=
  (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).symm
    ⟨fun t => circlePt (Real.pi * t.1 1),
      continuous_circlePt.comp (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp
        continuous_subtype_val))⟩

/-- Lower semicircular 1-simplex `t ↦ (cos(π t_1), -sin(π t_1))`. -/
private def lowerArcSimplex : SingularSimplex (SmoothSphere 1) 1 :=
  (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).symm
    ⟨fun t => circlePt (-(Real.pi * t.1 1)),
      continuous_circlePt.comp ((continuous_const.mul ((continuous_apply (1 : Fin 2)).comp
        continuous_subtype_val)).neg)⟩

/-- Constant 0-simplex at a point `p ∈ SmoothSphere 1`. -/
private def ptSimplex0 (p : SmoothSphere 1) : SingularSimplex (SmoothSphere 1) 0 :=
  (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋0⦌)).symm (ContinuousMap.const _ p)

private lemma faceVerts0_apply_one (t : StdSimp 0) :
    (affineSimplex (faceVerts (0 : Fin 2)) t) 1 = 1 := by
  rw [affineSimplex_apply, Fin.sum_univ_one, faceVerts]
  have h1 : (0 : Fin 2).succAbove 0 = 1 := by decide
  have ht0 : t 0 = 1 := by have := stdSimplex.sum_eq_one t; rwa [Fin.sum_univ_one] at this
  change t 0 * (stdVertex ((0 : Fin 2).succAbove 0)) 1 = 1
  rw [h1, stdVertex_apply, if_pos rfl, mul_one, ht0]

private lemma upperArc_δ0 :
    (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 0 upperArcSimplex =
      ptSimplex0 (circlePt Real.pi) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋0⦌)).injective
  ext1 t; rw [toSSet_δ_eval]
  change circlePt (Real.pi * (affineSimplex (faceVerts (0 : Fin 2)) t) 1) = circlePt Real.pi
  rw [faceVerts0_apply_one, mul_one]

private lemma upperArc_δ1 :
    (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 1 upperArcSimplex =
      ptSimplex0 (circlePt 0) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋0⦌)).injective
  ext1 t; rw [toSSet_δ_eval]
  change circlePt (Real.pi * (affineSimplex (faceVerts (1 : Fin 2)) t) 1) = circlePt 0
  simp [affineSimplex_apply, faceVerts, stdVertex_apply]

private lemma lowerArc_δ0 :
    (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 0 lowerArcSimplex =
      ptSimplex0 (circlePt Real.pi) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋0⦌)).injective
  ext1 t; rw [toSSet_δ_eval]
  change circlePt (-(Real.pi * (affineSimplex (faceVerts (0 : Fin 2)) t) 1)) = circlePt Real.pi
  rw [faceVerts0_apply_one, mul_one]
  apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [circlePt]

private lemma lowerArc_δ1 :
    (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 1 lowerArcSimplex =
      ptSimplex0 (circlePt 0) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋0⦌)).injective
  ext1 t; rw [toSSet_δ_eval]
  change circlePt (-(Real.pi * (affineSimplex (faceVerts (1 : Fin 2)) t) 1)) = circlePt 0
  simp [affineSimplex_apply, faceVerts, stdVertex_apply]

/-- The fundamental 1-cycle `γ₊ + γ₋ ∈ Mod2Cycles (SmoothSphere 1) 1`. -/
def sphere1GenCycle : Mod2Cycles (SmoothSphere 1) 1 :=
  ⟨simplexChain upperArcSimplex + simplexChain lowerArcSimplex, by
    change boundary (SmoothSphere 1) 0
      (simplexChain upperArcSimplex + simplexChain lowerArcSimplex) = 0
    rw [map_add, boundary_simplexChain, boundary_simplexChain, Fin.sum_univ_two, Fin.sum_univ_two,
      upperArc_δ0, upperArc_δ1, lowerArc_δ0, lowerArc_δ1]
    exact mod2_add_self_el _⟩

/-- The image of `sphere1GenCycle` under `sqSphere1` is a boundary in `C_1(S¹; 𝔽₂)`. -/
lemma sqSphere1_map_genCycle_eq_zero :
    homologyMap ⟨sqSphere1, continuous_sqSphere1⟩ 1
      (homologyMk (SmoothSphere 1) 1 sphere1GenCycle) = 0 := by
  rw [homologyMap_mk, homologyMk_eq_zero_iff]
  let σ : SingularSimplex (SmoothSphere 1) 2 :=
    (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋2⦌)).symm
      ⟨fun s => circlePt (2 * Real.pi * s.1 1),
        continuous_circlePt.comp (continuous_const.mul ((continuous_apply (1 : Fin 3)).comp
          continuous_subtype_val))⟩
  let κ : SingularSimplex (SmoothSphere 1) 2 :=
    (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋2⦌)).symm
      (ContinuousMap.const _ (circlePt 0))
  let const1 : SingularSimplex (SmoothSphere 1) 1 :=
    (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).symm
      (ContinuousMap.const _ (circlePt 0))
  have hσ0 : (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 0 σ =
      (TopCat.toSSet.map sqSphere1Hom).app (.op ⦋1⦌) lowerArcSimplex := by
    apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).injective
    ext1 t; rw [toSSet_δ_eval]
    change circlePt (2 * Real.pi * (affineSimplex (faceVerts (0 : Fin 3)) t) 1) =
      sqSphere1 (circlePt (-(Real.pi * t 1)))
    rw [show (affineSimplex (faceVerts (0 : Fin 3)) t) 1 = t 0 by
      simp [affineSimplex_apply, Fin.sum_univ_two, faceVerts, stdVertex_apply], sqSphere1_circlePt]
    have hsum : t 0 + t 1 = 1 := by have := stdSimplex.sum_eq_one t; rwa [Fin.sum_univ_two] at this
    rw [show 2 * Real.pi * t 0 = 2 * Real.pi - 2 * Real.pi * t 1 by
      rw [show t 0 = 1 - t 1 by linarith]; ring, circlePt_two_pi_sub]; congr 1; ring
  have hσ1 : (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 1 σ = const1 := by
    apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).injective
    ext1 t; rw [toSSet_δ_eval]
    change circlePt (2 * Real.pi * (affineSimplex (faceVerts (1 : Fin 3)) t) 1) = circlePt 0
    rw [show (affineSimplex (faceVerts (1 : Fin 3)) t) 1 = 0 by
      simp [affineSimplex_apply, faceVerts, stdVertex_apply], mul_zero]
  have hσ2 : (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ 2 σ =
      (TopCat.toSSet.map sqSphere1Hom).app (.op ⦋1⦌) upperArcSimplex := by
    apply (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).injective
    ext1 t; rw [toSSet_δ_eval]
    change circlePt (2 * Real.pi * (affineSimplex (faceVerts (2 : Fin 3)) t) 1) =
      sqSphere1 (circlePt (Real.pi * t 1))
    have h11 : (1 : Fin 3) = (2 : Fin 3).succAbove 1 := by decide
    rw [show (affineSimplex (faceVerts (2 : Fin 3)) t) 1 = t 1 by
      simp [affineSimplex_apply, faceVerts, stdVertex_apply, h11], sqSphere1_circlePt]; congr 1; ring
  have hκ : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of (SmoothSphere 1))).δ i κ = const1 :=
    fun _ => (TopCat.toSSetObjEquiv (TopCat.of (SmoothSphere 1)) (.op ⦋1⦌)).injective
      (ContinuousMap.ext fun _ => rfl)
  refine ⟨simplexChain σ + simplexChain κ, ?_⟩
  change boundary (SmoothSphere 1) 1 (simplexChain σ + simplexChain κ) =
    chainMap ⟨sqSphere1, continuous_sqSphere1⟩ 1
      (simplexChain upperArcSimplex + simplexChain lowerArcSimplex)
  rw [map_add, boundary_simplexChain, boundary_simplexChain, Fin.sum_univ_three, Fin.sum_univ_three,
    hσ0, hσ1, hσ2, hκ 0, hκ 1, hκ 2, map_add, chainMap_simplexChain, chainMap_simplexChain]
  have h2 : simplexChain const1 + simplexChain const1 = 0 := mod2_add_self_el _
  calc _ = (simplexChain ((TopCat.toSSet.map sqSphere1Hom).app (.op ⦋1⦌) upperArcSimplex) +
          simplexChain ((TopCat.toSSet.map sqSphere1Hom).app (.op ⦋1⦌) lowerArcSimplex)) +
        ((simplexChain const1 + simplexChain const1) +
          (simplexChain const1 + simplexChain const1)) := by abel
    _ = _ := by rw [h2, add_zero, add_zero]; rfl

/-- Non-triviality of `sphere1GenCycle` in `Mod2Homology (SmoothSphere 1) 1`, proved via
`SingularSubdivision.smallRetract` on the two-punctured cover `S¹ \ {(0, -1)}`, `S¹ \ {(0, 1)}`. -/
lemma sphere1GenCycle_ne_zero :
    homologyMk (SmoothSphere 1) 1 sphere1GenCycle ≠ 0 := by
  classical
  intro hzero
  rw [homologyMk_eq_zero_iff] at hzero
  rcases hzero with ⟨c, hc⟩
  let S1 : TopCat.{0} := TopCat.of (SmoothSphere 1)
  let Wp : Set (SmoothSphere 1) := {x | x.1 1 ≠ -1}; let Wm : Set (SmoothSphere 1) := {x | x.1 1 ≠ 1}
  have hWp : IsOpen Wp :=
    isOpen_ne.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
  have hWm : IsOpen Wm :=
    isOpen_ne.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
  have hCov : interior Wp ∪ interior Wm = Set.univ := by
    rw [hWp.interior_eq, hWm.interior_eq]; ext x
    simp only [mem_union, mem_univ, iff_true, Wp, Wm, mem_ofPred_eq]
    by_cases h : x.1 1 = 1 <;> [exact Or.inl (by linarith); exact Or.inr h]
  have hsin_nn : ∀ t : StdSimp 1, 0 ≤ Real.sin (Real.pi * t.1 1) := fun t => by
    have h0 : 0 ≤ Real.pi * t.1 1 := mul_nonneg Real.pi_pos.le (t.2.1 1)
    have h1 : Real.pi * t.1 1 ≤ Real.pi := by
      have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
      nlinarith [Real.pi_pos, t.2.1 0]
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hUp : Set.range (S1.toSSetObjEquiv (.op ⦋1⦌) upperArcSimplex) ⊆ Wp := by
    rintro _ ⟨t, rfl⟩; change Real.sin (Real.pi * t.1 1) ≠ -1; linarith [hsin_nn t]
  have hLo : Set.range (S1.toSSetObjEquiv (.op ⦋1⦌) lowerArcSimplex) ⊆ Wm := by
    rintro _ ⟨t, rfl⟩; change Real.sin (-(Real.pi * t.1 1)) ≠ 1; rw [Real.sin_neg]; linarith [hsin_nn t]
  let ρ := smallRetract S1 (pairCover Wp Wm) (pairCover_interior_eq_univ hCov)
  let ι := smallChainsIncl S1 (pairCover Wp Wm)
  let γp_sm : (smallChains S1 (pairCover Wp Wm)).X 1 :=
    (pairLeftIncl (X := S1) Wp Wm).f 1 (simplexChain (liftSimplexToSubspace upperArcSimplex hUp))
  let γm_sm : (smallChains S1 (pairCover Wp Wm)).X 1 :=
    (pairRightIncl (X := S1) Wp Wm).f 1 (simplexChain (liftSimplexToSubspace lowerArcSimplex hLo))
  have hιp : ι.f 1 γp_sm = simplexChain upperArcSimplex :=
    congrArg (fun f : Mod2 ⟶ (singularChainComplex S1).X 1 => f.hom (1 : ZMod 2))
      (by rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; congr 1 :
        ((TopCat.toSSet.obj (TopCat.of Wp)).ιChainComplex (R := Mod2)
          (liftSimplexToSubspace upperArcSimplex hUp)) ≫ ((pairLeftIncl (X := S1) Wp Wm).f 1 ≫ ι.f 1) =
        (TopCat.toSSet.obj S1).ιChainComplex (R := Mod2) upperArcSimplex)
  have hιm : ι.f 1 γm_sm = simplexChain lowerArcSimplex :=
    congrArg (fun f : Mod2 ⟶ (singularChainComplex S1).X 1 => f.hom (1 : ZMod 2))
      (by rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; congr 1 :
        ((TopCat.toSSet.obj (TopCat.of Wm)).ιChainComplex (R := Mod2)
          (liftSimplexToSubspace lowerArcSimplex hLo)) ≫ ((pairRightIncl (X := S1) Wp Wm).f 1 ≫ ι.f 1) =
        (TopCat.toSSet.obj S1).ιChainComplex (R := Mod2) lowerArcSimplex)
  let sp := mayerVietorisDegreeSplitting (X := S1) Wp Wm 2; let ab := sp.s (ρ.f 2 c)
  let a : Mod2Chain (↥Wp) 2 := ((biprod.fst : singularChainComplex (TopCat.of ↥Wp) ⊞
    singularChainComplex (TopCat.of ↥Wm) ⟶ singularChainComplex (TopCat.of ↥Wp)).f 2) ab
  let b : Mod2Chain (↥Wm) 2 := ((biprod.snd : singularChainComplex (TopCat.of ↥Wp) ⊞
    singularChainComplex (TopCat.of ↥Wm) ⟶ singularChainComplex (TopCat.of ↥Wm)).f 2) ab
  let jWp : C(↥Wp, SmoothSphere 1) := ⟨Subtype.val, continuous_subtype_val⟩
  let jWm : C(↥Wm, SmoothSphere 1) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsplit : simplexChain upperArcSimplex + simplexChain lowerArcSimplex =
      chainMap jWp 1 (boundary (↥Wp) 1 a) + chainMap jWm 1 (boundary (↥Wm) 1 b) := by
    have hρc : (smallChains S1 (pairCover Wp Wm)).d 2 1 (ρ.f 2 c) = γp_sm + γm_sm := by
      have hcomm := ConcreteCategory.congr_hom (ρ.comm 2 1) c
      have hsec := ConcreteCategory.congr_hom
        (congrArg (fun f => f.f 1) (incl_comp_smallRetract S1 (pairCover Wp Wm)
          (pairCover_interior_eq_univ hCov))) (γp_sm + γm_sm)
      change ((smallChains S1 (pairCover Wp Wm)).d 2 1) (ρ.f 2 c) =
        (ρ.f 1) (boundary (SmoothSphere 1) 1 c) at hcomm
      rw [hcomm, hc]
      have hadd : (ι.f 1) (γp_sm + γm_sm) =
          simplexChain upperArcSimplex + simplexChain lowerArcSimplex := by
        rw [map_add, hιp, hιm]; rfl
      change (ρ.f 1) (simplexChain upperArcSimplex + simplexChain lowerArcSimplex) = _
      rw [← hadd]; exact hsec
    have hsg : ((mayerVietorisShortComplex (X := S1) Wp Wm).g.f 2) ab = ρ.f 2 c :=
      ConcreteCategory.congr_hom sp.s_g (ρ.f 2 c)
    have htot : ((mayerVietorisShortComplex (X := S1) Wp Wm).g.f 2) ab =
        (pairLeftIncl (X := S1) Wp Wm).f 2 a + (pairRightIncl (X := S1) Wp Wm).f 2 b := by
      have h1 : (biprod.fst ≫ pairLeftIncl (X := S1) Wp Wm +
          biprod.snd ≫ pairRightIncl (X := S1) Wp Wm) =
          (mayerVietorisShortComplex (X := S1) Wp Wm).g := by
        rw [← Category.id_comp (mayerVietorisShortComplex (X := S1) Wp Wm).g, ← biprod.total,
          Preadditive.add_comp, Category.assoc, Category.assoc, biprod.inl_desc, biprod.inr_desc]
      exact (ConcreteCategory.congr_hom (congrArg (fun f => f.f 2) h1) ab).symm
    have hLcomp : pairLeftIncl (X := S1) Wp Wm ≫ ι = singularChainMap (TopCat.ofHom jWp) :=
      HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => by
        rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
          SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
    have hRcomp : pairRightIncl (X := S1) Wp Wm ≫ ι = singularChainMap (TopCat.ofHom jWm) :=
      HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => by
        rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
          SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
    have hbd : ι.f 1 ((smallChains S1 (pairCover Wp Wm)).d 2 1 (ρ.f 2 c)) =
        chainMap jWp 1 (boundary (↥Wp) 1 a) + chainMap jWm 1 (boundary (↥Wm) 1 b) := by
      rw [← hsg, htot, map_add, map_add]
      congr 1
      · have h1 := ConcreteCategory.congr_hom ((pairLeftIncl (X := S1) Wp Wm).comm 2 1) a
        change ((smallChains S1 (pairCover Wp Wm)).d 2 1) ((pairLeftIncl (X := S1) Wp Wm).f 2 a) =
          (pairLeftIncl (X := S1) Wp Wm).f 1 (boundary (↥Wp) 1 a) at h1
        rw [h1]; exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) hLcomp) _
      · have h2 := ConcreteCategory.congr_hom ((pairRightIncl (X := S1) Wp Wm).comm 2 1) b
        change ((smallChains S1 (pairCover Wp Wm)).d 2 1) ((pairRightIncl (X := S1) Wp Wm).f 2 b) =
          (pairRightIncl (X := S1) Wp Wm).f 1 (boundary (↥Wm) 1 b) at h2
        rw [h2]; exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) hRcomp) _
    rw [hρc, map_add, hιp, hιm] at hbd; exact hbd
  let w : Mod2Chain (SmoothSphere 1) 1 :=
    simplexChain upperArcSimplex + chainMap jWp 1 (boundary (↥Wp) 1 a)
  have hw_eq : w = simplexChain lowerArcSimplex + chainMap jWm 1 (boundary (↥Wm) 1 b) := by
    calc w = simplexChain upperArcSimplex +
          (simplexChain lowerArcSimplex + simplexChain lowerArcSimplex) +
          chainMap jWp 1 (boundary (↥Wp) 1 a) := by rw [mod2_add_self_el, add_zero]
      _ = (simplexChain upperArcSimplex + simplexChain lowerArcSimplex) +
          simplexChain lowerArcSimplex + chainMap jWp 1 (boundary (↥Wp) 1 a) := by abel
      _ = (chainMap jWp 1 (boundary (↥Wp) 1 a) + chainMap jWm 1 (boundary (↥Wm) 1 b)) +
          simplexChain lowerArcSimplex + chainMap jWp 1 (boundary (↥Wp) 1 a) := by rw [hsplit]
      _ = (simplexChain lowerArcSimplex + chainMap jWm 1 (boundary (↥Wm) 1 b)) +
          (chainMap jWp 1 (boundary (↥Wp) 1 a) + chainMap jWp 1 (boundary (↥Wp) 1 a)) := by abel
      _ = _ := by rw [mod2_add_self_el, add_zero]
  have hsupp_in : ∀ τ ∈ (mod2ChainEquivFinsupp (SmoothSphere 1) 1 w).support,
      Set.range (S1.toSSetObjEquiv (.op ⦋1⦌) τ) ⊆ Wp ∩ Wm := by
    intro τ hτ
    have hsub_map : ∀ {U : Set (SmoothSphere 1)} (x : Mod2Chain (↥U) 1)
        {σ : SingularSimplex (SmoothSphere 1) 1},
        σ ∈ (mod2ChainEquivFinsupp (SmoothSphere 1) 1
          (chainMap ⟨Subtype.val, continuous_subtype_val⟩ 1 x)).support →
        Set.range (S1.toSSetObjEquiv (.op ⦋1⦌) σ) ⊆ U := by
      intro U x σ hσ
      rw [mod2ChainEquivFinsupp_chainMap] at hσ
      obtain ⟨σ', _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
      rintro _ ⟨t, rfl⟩; exact (TopCat.toSSetObjEquiv (TopCat.of ↥U) (.op ⦋1⦌) σ' t).2
    refine subset_inter ?_ ?_
    · have h1 : τ ∈ (mod2ChainEquivFinsupp (SmoothSphere 1) 1 (simplexChain upperArcSimplex) +
          mod2ChainEquivFinsupp (SmoothSphere 1) 1 (chainMap jWp 1 (boundary (↥Wp) 1 a))).support := by
        simpa [w, map_add] using hτ
      rcases Finset.mem_union.mp (Finsupp.support_add h1) with hL | hR
      · rw [mod2ChainEquivFinsupp_simplexChain] at hL
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hL)]; exact hUp
      · exact hsub_map _ hR
    · have h2 : τ ∈ (mod2ChainEquivFinsupp (SmoothSphere 1) 1 (simplexChain lowerArcSimplex) +
          mod2ChainEquivFinsupp (SmoothSphere 1) 1 (chainMap jWm 1 (boundary (↥Wm) 1 b))).support := by
        rw [hw_eq] at hτ; simpa [map_add] using hτ
      rcases Finset.mem_union.mp (Finsupp.support_add h2) with hL | hR
      · rw [mod2ChainEquivFinsupp_simplexChain] at hL
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hL)]; exact hLo
      · exact hsub_map _ hR
  let t0 : StdSimp 0 := stdVertex (0 : Fin 1)
  let Φ : Mod2Chain (SmoothSphere 1) 0 →ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.linearCombination (ZMod 2) (fun v : SingularSimplex (SmoothSphere 1) 0 =>
      if 0 < (S1.toSSetObjEquiv (.op ⦋0⦌) v t0).1 0 then (1 : ZMod 2) else 0)).comp
      (mod2ChainEquivFinsupp (SmoothSphere 1) 0).toLinearMap
  have hΦ_simplex (v : SingularSimplex (SmoothSphere 1) 0) :
      Φ (simplexChain v) = if 0 < (S1.toSSetObjEquiv (.op ⦋0⦌) v t0).1 0 then 1 else 0 := by
    simp [Φ]
  have hΦ_one : Φ (boundary (SmoothSphere 1) 0 w) = 1 := by
    have hbdw : boundary (SmoothSphere 1) 0 w =
        simplexChain (ptSimplex0 (circlePt Real.pi)) + simplexChain (ptSimplex0 (circlePt 0)) := by
      dsimp only [w]
      rw [map_add, ← boundary_chainMap, boundary_boundary, add_zero,
        boundary_simplexChain, Fin.sum_univ_two, upperArc_δ0, upperArc_δ1]
    rw [hbdw, map_add, hΦ_simplex, hΦ_simplex]
    have hpi : ¬ (0 < (circlePt Real.pi).1 0) := by
      change ¬ (0 < Real.cos Real.pi); rw [Real.cos_pi]; norm_num
    have h0 : 0 < (circlePt 0).1 0 := by
      change 0 < Real.cos 0; rw [Real.cos_zero]; norm_num
    change (if 0 < (circlePt Real.pi).1 0 then (1 : ZMod 2) else 0) +
      (if 0 < (circlePt 0).1 0 then (1 : ZMod 2) else 0) = 1
    rw [if_neg hpi, if_pos h0, zero_add]
  have hΦ_zero : Φ (boundary (SmoothSphere 1) 0 w) = 0 := by
    set fw := mod2ChainEquivFinsupp (SmoothSphere 1) 1 w
    have hw_sum : w = ∑ τ ∈ fw.support, fw τ • simplexChain τ := by
      apply (mod2ChainEquivFinsupp (SmoothSphere 1) 1).injective
      change fw = _
      rw [map_sum]; conv_lhs => rw [← Finsupp.sum_single fw]; rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, mod2ChainEquivFinsupp_simplexChain, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hw_sum, map_sum, map_sum]
    apply Finset.sum_eq_zero; intro τ hτ
    rw [map_smul, map_smul, boundary_simplexChain, Fin.sum_univ_two, map_add,
      hΦ_simplex, hΦ_simplex]
    have hrange := hsupp_in τ hτ
    let g : StdSimp 1 → ℝ := fun t => (S1.toSSetObjEquiv (.op ⦋1⦌) τ t).1 0
    have hg_cont : Continuous g :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).comp
        (S1.toSSetObjEquiv (.op ⦋1⦌) τ).continuous
    have hg_ne : ∀ t, g t ≠ 0 := fun t ht => by
      have hmem := hrange ⟨t, rfl⟩
      have hsq := norm_sq_sphere1 (S1.toSSetObjEquiv (.op ⦋1⦌) τ t)
      change g t ^ 2 + ((S1.toSSetObjEquiv (.op ⦋1⦌) τ t).1 1) ^ 2 = 1 at hsq
      rw [ht] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith :
        ((S1.toSSetObjEquiv (.op ⦋1⦌) τ t).1 1) ^ 2 = 1 ^ 2) with hpos | hneg
      · exact hmem.2 hpos
      · exact hmem.1 hneg
    have hsame_sign : ∀ t₁ t₂ : StdSimp 1, 0 < g t₁ ↔ 0 < g t₂ := by
      have : PreconnectedSpace (StdSimp 1) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
      have hpre : _root_.IsPreconnected (g '' (Set.univ : Set (StdSimp 1))) :=
        isPreconnected_univ.image g hg_cont.continuousOn
      have hsub : g '' (Set.univ : Set (StdSimp 1)) ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
        rintro _ ⟨t, _, rfl⟩; exact lt_or_gt_of_ne (hg_ne t).symm
      have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) := by
        rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩
        exact absurd (lt_trans (Set.mem_Ioi.mp h1) (Set.mem_Iio.mp h2)) (lt_irrefl 0)
      rcases hpre.subset_or_subset isOpen_Ioi isOpen_Iio hdisj hsub with hPos | hNeg
      · exact fun t₁ t₂ => ⟨fun _ => hPos ⟨t₂, mem_univ _, rfl⟩, fun _ => hPos ⟨t₁, mem_univ _, rfl⟩⟩
      · exact fun t₁ t₂ =>
          ⟨fun h => absurd h (not_lt.mpr (le_of_lt (hNeg ⟨t₁, mem_univ _, rfl⟩))),
           fun h => absurd h (not_lt.mpr (le_of_lt (hNeg ⟨t₂, mem_univ _, rfl⟩)))⟩
    have hiff :
        (0 < (S1.toSSetObjEquiv (.op ⦋0⦌) ((TopCat.toSSet.obj S1).δ 0 τ) t0).1 0) ↔
        (0 < (S1.toSSetObjEquiv (.op ⦋0⦌) ((TopCat.toSSet.obj S1).δ 1 τ) t0).1 0) := by
      rw [toSSet_δ_eval, toSSet_δ_eval]; exact hsame_sign _ _
    change fw τ • ((if 0 < (S1.toSSetObjEquiv (.op ⦋0⦌) ((TopCat.toSSet.obj S1).δ 0 τ) t0).1 0
        then (1 : ZMod 2) else 0) +
      (if 0 < (S1.toSSetObjEquiv (.op ⦋0⦌) ((TopCat.toSSet.obj S1).δ 1 τ) t0).1 0
        then (1 : ZMod 2) else 0)) = 0
    rw [if_congr hiff rfl rfl, mod2_add_self_el, smul_zero]
  rw [hΦ_one] at hΦ_zero
  exact one_ne_zero hΦ_zero

/-! ### 3. Vanishing of `sqSphere1` and `mvIncl rp2U rp2V 1` from `H_1(S¹; 𝔽₂) ≃ₗ 𝔽₂` -/

/-- Given `H_1(S¹; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`, the degree-2 squaring map induces `0` on `H_1(S¹; 𝔽₂)`. -/
theorem HMod2_map_sqSphere1Hom_eq_zero_of_equiv
    (e1 : (HMod2 1).obj (TopCat.of (SmoothSphere 1)) ≃ₗ[F2] F2) :
    (HMod2 1).map sqSphere1Hom = 0 := by
  let z₀ : (HMod2 1).obj (TopCat.of (SmoothSphere 1)) :=
    mod2HomologyEquivHMod2 (SmoothSphere 1) 1 (homologyMk (SmoothSphere 1) 1 sphere1GenCycle)
  have hz₀_ne : z₀ ≠ 0 := fun h =>
    sphere1GenCycle_ne_zero ((mod2HomologyEquivHMod2 (SmoothSphere 1) 1).injective
      (by simpa [z₀] using h))
  have hz₀_map : ((HMod2 1).map sqSphere1Hom) z₀ = 0 := by
    change ((HMod2 1).map (TopCat.ofHom ⟨sqSphere1, continuous_sqSphere1⟩))
      (mod2HomologyEquivHMod2 (SmoothSphere 1) 1 (homologyMk (SmoothSphere 1) 1 sphere1GenCycle)) = 0
    rw [← mod2HomologyEquivHMod2_natural, sqSphere1_map_genCycle_eq_zero, map_zero]
  have hf2 : ∀ a : F2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hez : e1 z₀ = 1 := (hf2 (e1 z₀)).resolve_left fun h =>
    hz₀_ne (e1.injective (by rw [h, map_zero]))
  apply ModuleCat.hom_ext; ext x
  rcases hf2 (e1 x) with hx0 | hx1
  · have : x = 0 := e1.injective (by rw [hx0, map_zero])
    rw [this, map_zero]; rfl
  · have : x = z₀ := e1.injective (by rw [hx1, hez])
    rw [this, hz₀_map]; rfl

/-- Given `H_1(S¹; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`, the inclusion `rp2U ∩ rp2V ↪ rp2V` induces `0` on `H_1`. -/
theorem HMod2_map_rp2_interInclRight_eq_zero_of_equiv
    (e1 : (HMod2 1).obj (TopCat.of (SmoothSphere 1)) ≃ₗ[F2] F2) :
    (HMod2 1).map (interInclRight rp2U rp2V) = 0 := by
  have hsq : (HMod2RP2InterIsoSphere1 1).inv ≫ (HMod2 1).map (interInclRight rp2U rp2V) ≫
      (HMod2RP2VIsoSphere1 1).hom = (HMod2 1).map sqSphere1Hom := by
    rw [HMod2RP2InterIsoSphere1_inv_eq]
    dsimp only [HMod2RP2VIsoSphere1, Iso.trans_hom, Functor.mapIso_hom, HMod2IsoOfHomotopyEquiv]
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 1
    simpa [Category.assoc] using sphere1ToInter_comp_interInclRight_comp_vToRP1
  rw [HMod2_map_sqSphere1Hom_eq_zero_of_equiv e1] at hsq
  have h1 : (HMod2 1).map (interInclRight rp2U rp2V) ≫ (HMod2RP2VIsoSphere1 1).hom = 0 := by
    rw [← cancel_epi (HMod2RP2InterIsoSphere1 1).inv, comp_zero]; exact hsq
  rw [← cancel_mono (HMod2RP2VIsoSphere1 1).hom, zero_comp]
  exact h1

/-- Given `H_1(S¹; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`, the Mayer–Vietoris diagonal map `mvIncl rp2U rp2V 1` is `0`. -/
theorem mvIncl_rp2_one_eq_zero_of_equiv
    (e1 : (HMod2 1).obj (TopCat.of (SmoothSphere 1)) ≃ₗ[F2] F2) :
    mvIncl rp2U rp2V 1 = 0 := by
  have : Subsingleton ((HMod2 1).obj (TopCat.of ↥rp2U)) :=
    HMod2SubsingletonOfContractible rp2U_isContractible one_ne_zero
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Prod.ext (Subsingleton.elim _ _) ?_
  change -(((HMod2 1).map (interInclRight rp2U rp2V)) x) = 0
  rw [HMod2_map_rp2_interInclRight_eq_zero_of_equiv e1]; simp

end SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
