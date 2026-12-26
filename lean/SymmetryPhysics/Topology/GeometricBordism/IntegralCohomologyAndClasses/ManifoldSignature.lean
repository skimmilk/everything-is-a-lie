/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.RealIntersectionForm
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralComplexProj

/-!
# Topological Signature of Oriented `4k`-Manifolds

Defines `manifoldSignature k M O : ℤ` as `b₊ - b₋` of `realIntersectionForm k M O` on `H^{2k}(M; ℝ)`
and proves:
- Orientation-reversal antisymmetry (`manifoldSignature_reverse`);
- Disjoint-sum additivity (`manifoldSignature_sum`);
- Vanishing on `S^{4k}` for `k ≥ 1` (`manifoldSignature_sphere`);
- Unit signature on a positively oriented point (`manifoldSignature_punit`);
- `|σ(ℂℙ², O)| = 1` for every orientation `O` of `ℂℙ²` (`manifoldSignature_cp2_abs_eq_one`),
  with explicit witness `complexProjTwo_hasOrientation_and_signature`.
-/

noncomputable section

open Topology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open scoped BigOperators TensorProduct

instance instChartedSpacePUnitFourZero :
    ChartedSpace (EuclideanSpace ℝ (Fin (4 * 0))) PUnit.{1} :=
  instChartedSpacePUnit

instance instChartedSpaceComplexProjTwoFour :
    ChartedSpace (EuclideanSpace ℝ (Fin 4)) (ComplexProjManifold 2) :=
  instChartedSpaceComplexProjManifold 2

instance instChartedSpaceComplexProjTwoFourOne :
    ChartedSpace (EuclideanSpace ℝ (Fin (4 * 1))) (ComplexProjManifold 2) :=
  instChartedSpaceComplexProjManifold 2

/-! ### 1. Topological Signature and Structural Properties -/

/-- **Topological Signature `σ(M, O) ∈ ℤ`** of a compact oriented `4k`-manifold `(M, O)`, defined as
`b₊ - b₋` of the real intersection form `realIntersectionForm k M O` on `H^{2k}(M; ℝ)`. -/
def manifoldSignature (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) : ℤ :=
  letI : Module.Finite ℝ (RealCohomology M (2 * k)) := realCohomology_finite (4 * k) M O (2 * k)
  bilinSignature (realIntersectionForm k M O)
    (realIntersectionForm_symm_nondegenerate k M O).1
    (realIntersectionForm_symm_nondegenerate k M O).2

/-- **Orientation Reversal:** reversing the orientation negates the signature, `σ(M, -O) = -σ(M, O)`. -/
theorem manifoldSignature_reverse
    (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    manifoldSignature k M O.reverse = -manifoldSignature k M O := by
  have : Module.Finite ℝ (RealCohomology M (2 * k)) := realCohomology_finite (4 * k) M O (2 * k)
  obtain ⟨P, N, hPN⟩ := exists_isPosNegSplitting (realIntersectionForm k M O)
    (realIntersectionForm_symm_nondegenerate k M O).1 (realIntersectionForm_symm_nondegenerate k M O).2
  have hRev : IsPosNegSplitting (realIntersectionForm k M O.reverse) N P :=
    ⟨hPN.1.symm, fun x hxN hx0 => by rw [realIntersectionForm_reverse]; linarith [hPN.2.2 x hxN hx0],
      fun x hxP hx0 => by rw [realIntersectionForm_reverse]; linarith [hPN.2.1 x hxP hx0]⟩
  dsimp only [manifoldSignature]
  rw [bilinSignature_eq_of_splitting _ _ hPN, bilinSignature_eq_of_splitting _ _ hRev]; ring

/-- **Disjoint-Sum Additivity:** `σ(M₁ ⊕ M₂, O₁ ⊕ O₂) = σ(M₁, O₁) + σ(M₂, O₂)`. -/
theorem manifoldSignature_sum
    (k : ℕ) (M₁ M₂ : Type)
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M₂]
    (O₁ : IntManifoldOrientation (4 * k) M₁) (O₂ : IntManifoldOrientation (4 * k) M₂) :
    manifoldSignature k (M₁ ⊕ M₂) (O₁.sum O₂) = manifoldSignature k M₁ O₁ + manifoldSignature k M₂ O₂ := by
  let inlC : C(M₁, M₁ ⊕ M₂) := ⟨Sum.inl, continuous_inl⟩; let inrC : C(M₂, M₁ ⊕ M₂) := ⟨Sum.inr, continuous_inr⟩
  have : Module.Finite ℝ (RealCohomology M₁ (2 * k)) := realCohomology_finite (4 * k) M₁ O₁ (2 * k)
  have : Module.Finite ℝ (RealCohomology M₂ (2 * k)) := realCohomology_finite (4 * k) M₂ O₂ (2 * k)
  have : Module.Finite ℝ (RealCohomology (M₁ ⊕ M₂) (2 * k)) := realCohomology_finite (4 * k) (M₁ ⊕ M₂) (O₁.sum O₂) (2 * k)
  let eC := intTopCohomologySumEquiv M₁ M₂ (2 * k)
  let fwd := (mapRealTensor (intTopCohomologyMap inlC (2 * k))).prod (mapRealTensor (intTopCohomologyMap inrC (2 * k)))
  let bwdL := mapRealTensor (eC.symm.toLinearMap.comp (LinearMap.inl ℤ _ _))
  let bwdR := mapRealTensor (eC.symm.toLinearMap.comp (LinearMap.inr ℤ _ _))
  have hL : ∀ u, fwd (bwdL u) = (u, 0) := fun u => TensorProduct.induction_on u (Prod.ext (by simp) (by simp))
    (fun r a => Prod.ext (by change r ⊗ₜ[ℤ] (eC (eC.symm (a, 0))).1 = r ⊗ₜ[ℤ] a; rw [eC.apply_symm_apply])
      (by change r ⊗ₜ[ℤ] (eC (eC.symm (a, 0))).2 = 0; rw [eC.apply_symm_apply]; simp))
    (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  have hR : ∀ v, fwd (bwdR v) = (0, v) := fun v => TensorProduct.induction_on v (Prod.ext (by simp) (by simp))
    (fun r b => Prod.ext (by change r ⊗ₜ[ℤ] (eC (eC.symm (0, b))).1 = 0; rw [eC.apply_symm_apply]; simp)
      (by change r ⊗ₜ[ℤ] (eC (eC.symm (0, b))).2 = r ⊗ₜ[ℤ] b; rw [eC.apply_symm_apply]))
    (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  let eR : RealCohomology (M₁ ⊕ M₂) (2 * k) ≃ₗ[ℝ] RealCohomology M₁ (2 * k) × RealCohomology M₂ (2 * k) :=
    LinearEquiv.ofLinearMap fwd (bwdL.comp (LinearMap.fst ℝ _ _) + bwdR.comp (LinearMap.snd ℝ _ _))
      (LinearMap.ext fun ⟨u, v⟩ => by change fwd (bwdL u + bwdR v) = (u, v); rw [map_add, hL u, hR v]; exact Prod.ext (add_zero u) (zero_add v))
      (LinearMap.ext fun x => TensorProduct.induction_on x (by simp)
        (fun r a => by
          change r ⊗ₜ[ℤ] eC.symm ((eC a).1, 0) + r ⊗ₜ[ℤ] eC.symm (0, (eC a).2) = r ⊗ₜ[ℤ] a
          rw [← TensorProduct.tmul_add, ← map_add, show ((eC a).1, (0 : IntTopCohomology M₂ (2 * k))) + (0, (eC a).2) = eC a from by ext <;> simp, eC.symm_apply_apply])
        (fun _ _ hu hv => by simp [map_add, hu, hv]))
  have hNat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (a b : IntTopCohomology Y (2 * k)) (μ : IntTopHomology X (4 * k)),
      intHomologyKronecker (topSSet Y) (2 * k + 2 * k) (intCup (topSSet Y) a b)
        (intHomologyCast (topSSet Y) (by omega : 4 * k = 2 * k + 2 * k) (intTopHomologyMap f (4 * k) μ)) =
      intHomologyKronecker (topSSet X) (2 * k + 2 * k) (intCup (topSSet X) (intTopCohomologyMap f (2 * k) a) (intTopCohomologyMap f (2 * k) b))
        (intHomologyCast (topSSet X) (by omega : 4 * k = 2 * k + 2 * k) μ) := fun {X Y} _ _ f a b μ => by
    have hcast : ∀ {m n : ℕ} (h : m = n) (z : IntTopHomology X m),
        intHomologyCast (topSSet Y) h (intTopHomologyMap f m z) = intTopHomologyMap f n (intHomologyCast (topSSet X) h z) := by
      rintro _ _ rfl _; rfl
    rw [hcast]
    generalize intHomologyCast (topSSet X) (by omega : 4 * k = 2 * k + 2 * k) μ = z
    exact Quotient.inductionOn₃' a b z fun α β c => by
      change intHomologyKronecker (topSSet Y) _ (intCup _ (intCohomologyMk _ _ α) (intCohomologyMk _ _ β))
          (intHomologyMk _ _ ⟨intChainMap (topSSetMap f) _ c.1, _⟩) =
        intHomologyKronecker (topSSet X) _ (intCup _ (intCohomologyMk _ _ _) (intCohomologyMk _ _ _)) (intHomologyMk _ _ c)
      rw [intCup_mk, intCup_mk, intHomologyKronecker_mk, intHomologyKronecker_mk, intKronecker_chainMap]; rfl
  have hPairSum : ∀ a b : IntTopCohomology (M₁ ⊕ M₂) (2 * k),
      intIntersectionPairing k (M₁ ⊕ M₂) (O₁.sum O₂) a b =
        intIntersectionPairing k M₁ O₁ (intTopCohomologyMap inlC (2 * k) a) (intTopCohomologyMap inlC (2 * k) b) +
        intIntersectionPairing k M₂ O₂ (intTopCohomologyMap inrC (2 * k) a) (intTopCohomologyMap inrC (2 * k) b) := fun a b => by
    have hμ : intManifoldFundamentalClass (4 * k) (M₁ ⊕ M₂) (O₁.sum O₂) =
        intTopHomologyMap inlC (4 * k) (intManifoldFundamentalClass (4 * k) M₁ O₁) +
        intTopHomologyMap inrC (4 * k) (intManifoldFundamentalClass (4 * k) M₂ O₂) := by
      have h := congrArg (intTopHomologySumEquiv M₁ M₂ (4 * k)).symm (intManifoldFundamentalClass_sum O₁ O₂)
      rw [LinearEquiv.symm_apply_apply] at h; exact h
    simp only [intIntersectionPairing_apply, hμ, map_add, hNat]
  have hFormSum : ∀ x y : RealCohomology (M₁ ⊕ M₂) (2 * k),
      realIntersectionForm k (M₁ ⊕ M₂) (O₁.sum O₂) x y =
        realIntersectionForm k M₁ O₁ (eR x).1 (eR y).1 + realIntersectionForm k M₂ O₂ (eR x).2 (eR y).2 := fun x y => by
    refine TensorProduct.induction_on x (by simp) (fun r₁ a => ?_)
      (fun u v hu hv => by simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, hu, hv]; ring)
    refine TensorProduct.induction_on y (by simp) (fun r₂ b => ?_)
      (fun u v hu hv => by simp only [map_add, Prod.fst_add, Prod.snd_add, hu, hv]; ring)
    have he1 : ∀ (r : ℝ) (c : IntTopCohomology (M₁ ⊕ M₂) (2 * k)),
        (eR (r ⊗ₜ[ℤ] c)).1 = r ⊗ₜ[ℤ] intTopCohomologyMap inlC (2 * k) c := fun _ _ => rfl
    have he2 : ∀ (r : ℝ) (c : IntTopCohomology (M₁ ⊕ M₂) (2 * k)),
        (eR (r ⊗ₜ[ℤ] c)).2 = r ⊗ₜ[ℤ] intTopCohomologyMap inrC (2 * k) c := fun _ _ => rfl
    rw [he1, he1, he2, he2, realIntersectionForm_tmul, realIntersectionForm_tmul, realIntersectionForm_tmul,
      hPairSum, Int.cast_add, mul_add]
  obtain ⟨P₁, N₁, hPN₁⟩ := exists_isPosNegSplitting (realIntersectionForm k M₁ O₁)
    (realIntersectionForm_symm_nondegenerate k M₁ O₁).1 (realIntersectionForm_symm_nondegenerate k M₁ O₁).2
  obtain ⟨P₂, N₂, hPN₂⟩ := exists_isPosNegSplitting (realIntersectionForm k M₂ O₂)
    (realIntersectionForm_symm_nondegenerate k M₂ O₂).1 (realIntersectionForm_symm_nondegenerate k M₂ O₂).2
  let P : Submodule ℝ (RealCohomology (M₁ ⊕ M₂) (2 * k)) := (P₁.prod P₂).comap eR.toLinearMap
  let N : Submodule ℝ (RealCohomology (M₁ ⊕ M₂) (2 * k)) := (N₁.prod N₂).comap eR.toLinearMap
  have hPN : IsPosNegSplitting (realIntersectionForm k (M₁ ⊕ M₂) (O₁.sum O₂)) P N := by
    refine ⟨⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨⟨hxP₁, hxP₂⟩, ⟨hxN₁, hxN₂⟩⟩ => eR.injective (by
        rw [map_zero]; exact Prod.ext
          ((Submodule.eq_bot_iff _).mp hPN₁.1.inf_eq_bot _ ⟨hxP₁, hxN₁⟩)
          ((Submodule.eq_bot_iff _).mp hPN₂.1.inf_eq_bot _ ⟨hxP₂, hxN₂⟩))),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => by
        obtain ⟨p₁, hp₁, n₁, hn₁, h1⟩ := Submodule.mem_sup.mp (hPN₁.1.sup_eq_top.symm ▸ Submodule.mem_top : (eR x).1 ∈ P₁ ⊔ N₁)
        obtain ⟨p₂, hp₂, n₂, hn₂, h2⟩ := Submodule.mem_sup.mp (hPN₂.1.sup_eq_top.symm ▸ Submodule.mem_top : (eR x).2 ∈ P₂ ⊔ N₂)
        have hsum : eR.symm (p₁, p₂) + eR.symm (n₁, n₂) = x := eR.injective (by rw [map_add, eR.apply_symm_apply, eR.apply_symm_apply]; exact Prod.ext h1 h2)
        have hmemP : eR.symm (p₁, p₂) ∈ P := by change eR (eR.symm (p₁, p₂)) ∈ P₁.prod P₂; rw [eR.apply_symm_apply]; exact ⟨hp₁, hp₂⟩
        have hmemN : eR.symm (n₁, n₂) ∈ N := by change eR (eR.symm (n₁, n₂)) ∈ N₁.prod N₂; rw [eR.apply_symm_apply]; exact ⟨hn₁, hn₂⟩
        exact hsum ▸ Submodule.add_mem_sup hmemP hmemN)⟩,
      fun x hx hx0 => by
        have hx₁ : (eR x).1 ∈ P₁ := hx.1; have hx₂ : (eR x).2 ∈ P₂ := hx.2
        rw [hFormSum]
        have hne : (eR x).1 ≠ 0 ∨ (eR x).2 ≠ 0 := by
          by_contra h; push Not at h; exact hx0 (eR.injective (by rw [map_zero]; exact Prod.ext h.1 h.2))
        rcases hne with h1 | h2
        · have hpos := hPN₁.2.1 _ hx₁ h1
          by_cases h2' : (eR x).2 = 0
          · rw [h2', map_zero, add_zero]; exact hpos
          · linarith [hPN₂.2.1 _ hx₂ h2']
        · have hpos := hPN₂.2.1 _ hx₂ h2
          by_cases h1' : (eR x).1 = 0
          · rw [h1', map_zero, zero_add]; exact hpos
          · linarith [hPN₁.2.1 _ hx₁ h1'],
      fun x hx hx0 => by
        have hx₁ : (eR x).1 ∈ N₁ := hx.1; have hx₂ : (eR x).2 ∈ N₂ := hx.2
        rw [hFormSum]
        have hne : (eR x).1 ≠ 0 ∨ (eR x).2 ≠ 0 := by
          by_contra h; push Not at h; exact hx0 (eR.injective (by rw [map_zero]; exact Prod.ext h.1 h.2))
        rcases hne with h1 | h2
        · have hneg := hPN₁.2.2 _ hx₁ h1
          by_cases h2' : (eR x).2 = 0
          · rw [h2', map_zero, add_zero]; exact hneg
          · linarith [hPN₂.2.2 _ hx₂ h2']
        · have hneg := hPN₂.2.2 _ hx₂ h2
          by_cases h1' : (eR x).1 = 0
          · rw [h1', map_zero, zero_add]; exact hneg
          · linarith [hPN₁.2.2 _ hx₁ h1']⟩
  have hfin : ∀ (S₁ : Submodule ℝ (RealCohomology M₁ (2 * k))) (S₂ : Submodule ℝ (RealCohomology M₂ (2 * k))),
      Module.finrank ℝ ↥((S₁.prod S₂).comap eR.toLinearMap) = Module.finrank ℝ S₁ + Module.finrank ℝ S₂ := fun S₁ S₂ => by
    let eqv : ↥((S₁.prod S₂).comap eR.toLinearMap) ≃ₗ[ℝ] ↥S₁ × ↥S₂ :=
      { toFun := fun x => (⟨(eR x.1).1, x.2.1⟩, ⟨(eR x.1).2, x.2.2⟩)
        invFun := fun p => ⟨eR.symm (p.1.1, p.2.1), by change eR (eR.symm _) ∈ S₁.prod S₂; rw [eR.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩⟩
        map_add' := fun _ _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
        map_smul' := fun _ _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
        left_inv := fun x => Subtype.ext (eR.symm_apply_apply x.1)
        right_inv := fun p => Prod.ext (Subtype.ext (congrArg Prod.fst (eR.apply_symm_apply _)))
          (Subtype.ext (congrArg Prod.snd (eR.apply_symm_apply _))) }
    rw [eqv.finrank_eq, Module.finrank_prod]
  dsimp only [manifoldSignature]
  rw [bilinSignature_eq_of_splitting _ _ hPN, bilinSignature_eq_of_splitting _ _ hPN₁, bilinSignature_eq_of_splitting _ _ hPN₂,
    hfin P₁ P₂, hfin N₁ N₂]; push_cast; ring

/-! ### 2. Signature Computations: `S^{4k}`, `PUnit`, and `ℂℙ²` -/

private def tensorRealEquivReal {A : Type*} [AddCommGroup A] (eZ : A ≃ₗ[ℤ] ℤ) :
    TensorProduct ℤ ℝ A ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofLinearMap
    (liftRealTensor
      { toFun := fun r =>
          { toFun := fun a => r * (eZ a : ℝ)
            map_add' := fun _ _ => by simp [map_add, mul_add]
            map_smul' := fun m _ => by simp [zsmul_eq_mul]; ring }
        map_add' := fun a b => LinearMap.ext fun y => by change (a + b) * (eZ y : ℝ) = a * (eZ y : ℝ) + b * (eZ y : ℝ); ring
        map_smul' := fun m a => LinearMap.ext fun y => by change (m • a) * (eZ y : ℝ) = m • (a * (eZ y : ℝ)); simp [zsmul_eq_mul]; ring }
      (fun c r y => by change (c * r) * (eZ y : ℝ) = c * (r * (eZ y : ℝ)); ring))
    { toFun := fun r => r ⊗ₜ[ℤ] eZ.symm 1
      map_add' := fun _ _ => TensorProduct.add_tmul _ _ _
      map_smul' := fun _ _ => rfl }
    (LinearMap.ext fun r => by change r * (eZ (eZ.symm 1) : ℝ) = r; rw [eZ.apply_symm_apply]; simp)
    (LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun r a => by
      change (r * (eZ a : ℝ)) ⊗ₜ[ℤ] eZ.symm 1 = r ⊗ₜ[ℤ] a
      rw [show r * (eZ a : ℝ) = (eZ a) • r by rw [zsmul_eq_mul, mul_comm], tmul_zsmul_eq]
      congr 1; apply eZ.injective; rw [map_zsmul, eZ.apply_symm_apply]; simp)
      (fun _ _ h1 h2 => by simp [map_add, h1, h2]))

/-- For every `k ≥ 1`, the `4k`-sphere has zero signature: `σ(S^{4k}, O) = 0`. -/
theorem manifoldSignature_sphere (k : ℕ) (hk : 1 ≤ k)
    (O : IntManifoldOrientation (4 * k) (SmoothSphere (4 * k))) :
    manifoldSignature k (SmoothSphere (4 * k)) O = 0 := by
  have : Subsingleton (IntTopCohomology (SmoothSphere (4 * k)) (2 * k)) :=
    intTopCohomology_smoothSphere_ne_subsingleton (4 * k) (by omega) (by omega) (by omega)
  have : Subsingleton (RealCohomology (SmoothSphere (4 * k)) (2 * k)) :=
    ⟨fun x y => by
      have hz : ∀ z : RealCohomology (SmoothSphere (4 * k)) (2 * k), z = 0 := fun z =>
        TensorProduct.induction_on z rfl (fun r a => by rw [Subsingleton.elim a 0, TensorProduct.tmul_zero])
          (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
      rw [hz x, hz y]⟩
  have : Module.Finite ℝ (RealCohomology (SmoothSphere (4 * k)) (2 * k)) := realCohomology_finite (4 * k) _ O (2 * k)
  have hsp : IsPosNegSplitting (realIntersectionForm k (SmoothSphere (4 * k)) O) ⊥ ⊥ :=
    ⟨⟨disjoint_bot_left, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)⟩,
      fun _ h hx => absurd h hx, fun _ h hx => absurd h hx⟩
  dsimp only [manifoldSignature]; rw [bilinSignature_eq_of_splitting _ _ hsp, finrank_bot]; rfl

/-- The positively oriented point `PUnit.{1}` has signature `σ(pt) = 1`. -/
theorem manifoldSignature_punit : manifoldSignature 0 PUnit.{1} punitIntOrientation = 1 := by
  have : Module.Finite ℝ (RealCohomology PUnit.{1} 0) := realCohomology_finite 0 PUnit.{1} punitIntOrientation 0
  have hpair : intIntersectionPairing 0 PUnit.{1} punitIntOrientation
      (intCohomologyOne (topSSet PUnit.{1})) (intCohomologyOne (topSSet PUnit.{1})) = 1 := by
    rw [intIntersectionPairing_apply, intCup_one_right]
    exact intTopHomologyPUnitZeroEquiv_fundamentalClass
  let σ₀ : (topSSet PUnit.{1}) _⦋0⦌ :=
    ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
  let eC : IntTopCohomology PUnit.{1} 0 ≃ₗ[ℤ] ℤ :=
    LinearEquiv.ofLinearMap (LinearMap.flip (intHomologyKronecker (topSSet PUnit.{1}) 0) punitZeroCycle)
      (LinearMap.toSpanSingleton ℤ _ (intCohomologyOne (topSSet PUnit.{1})))
      (LinearMap.ext fun c => by
        change intHomologyKronecker (topSSet PUnit.{1}) 0 (c • intCohomologyOne _) punitZeroCycle = c
        rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
        change c * intKronecker (topSSet PUnit.{1}) 0 (intCochainOne _) (intSimplexChain _ σ₀) = c
        rw [intKronecker_simplexChain]; simp [intCochainOne])
      (LinearMap.ext fun α => Quotient.inductionOn' α fun c => congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun σ => by
        have hσ : σ = σ₀ := ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).injective (by ext t)
        change intKronecker (topSSet PUnit.{1}) 0 c.1 (intSimplexChain _ σ₀) * 1 = c.1 σ
        rw [mul_one, intKronecker_simplexChain, hσ])))
  let eR : RealCohomology PUnit.{1} 0 ≃ₗ[ℝ] ℝ := tensorRealEquivReal eC
  have hsp : IsPosNegSplitting (realIntersectionForm 0 PUnit.{1} punitIntOrientation) ⊤ ⊥ :=
    ⟨isCompl_top_bot, fun x _ hx0 => by
      have hx : x = eR x ⊗ₜ[ℤ] intCohomologyOne (topSSet PUnit.{1}) := by
        have h := (eR.symm_apply_apply x).symm
        change x = eR x ⊗ₜ[ℤ] eC.symm 1 at h
        rwa [show eC.symm 1 = intCohomologyOne (topSSet PUnit.{1}) from by change (1 : ℤ) • intCohomologyOne _ = _; exact one_smul ℤ _] at h
      have hne : eR x ≠ 0 := fun h0 => hx0 (eR.injective (h0.trans (map_zero eR).symm))
      rw [hx, realIntersectionForm_tmul, hpair, Int.cast_one, mul_one]; exact mul_self_pos.mpr hne, fun _ h hx => absurd h hx⟩
  dsimp only [manifoldSignature]
  rw [bilinSignature_eq_of_splitting _ _ hsp, finrank_top, finrank_bot, eR.finrank_eq, Module.finrank_self]; rfl

/-- **Signature of `ℂℙ²`:** for every orientation `O` of `ℂℙ²`, `|σ(ℂℙ², O)| = 1`. -/
theorem manifoldSignature_cp2_abs_eq_one
    (O : IntManifoldOrientation 4 (ComplexProjManifold 2)) :
    |manifoldSignature 1 (ComplexProjManifold 2) O| = 1 := by
  have : Module.Finite ℝ (RealCohomology (ComplexProjManifold 2) 2) := realCohomology_finite 4 (ComplexProjManifold 2) O 2
  obtain ⟨eZ⟩ := cp2_intCohomology_two_equiv_int
  let eR : RealCohomology (ComplexProjManifold 2) 2 ≃ₗ[ℝ] ℝ := tensorRealEquivReal eZ
  have hdim : Module.finrank ℝ (RealCohomology (ComplexProjManifold 2) 2) = 1 :=
    eR.finrank_eq.trans (Module.finrank_self ℝ)
  obtain ⟨P, N, hPN⟩ := exists_isPosNegSplitting (realIntersectionForm 1 (ComplexProjManifold 2) O)
    (realIntersectionForm_symm_nondegenerate 1 (ComplexProjManifold 2) O).1
    (realIntersectionForm_symm_nondegenerate 1 (ComplexProjManifold 2) O).2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [hPN.1.sup_eq_top, hPN.1.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim] at hsum
  dsimp only [manifoldSignature]; rw [bilinSignature_eq_of_splitting _ _ hPN]
  have hcases : (Module.finrank ℝ P = 1 ∧ Module.finrank ℝ N = 0) ∨ (Module.finrank ℝ P = 0 ∧ Module.finrank ℝ N = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Non-vacuous witness: `ℂℙ²` admits an explicit integral orientation with `|σ(ℂℙ²)| = 1`. -/
theorem complexProjTwo_hasOrientation_and_signature :
    ∃ O : IntManifoldOrientation 4 (ComplexProjManifold 2),
      |manifoldSignature 1 (ComplexProjManifold 2) O| = 1 :=
  ⟨complexProjIntOrientation 2, manifoldSignature_cp2_abs_eq_one _⟩

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
