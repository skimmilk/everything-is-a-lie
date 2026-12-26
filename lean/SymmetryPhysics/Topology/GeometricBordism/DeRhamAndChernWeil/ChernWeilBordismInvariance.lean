/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlabOrientedAtlas
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilCP2Euler
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.FundamentalClassIntegration
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup

/-!
# Oriented Bordism Invariance of the Chern–Weil First Pontryagin Integral

Establishes naturality of the de Rham integration map and smooth tangent-bundle connection
pullback along local diffeomorphisms, and uses the oriented slab atlas
(`ThetaBordismSlabOrientedAtlas`) together with boundary vanishing
(`ChernWeilBoundaryVanishing`) to construct the Chern–Weil first Pontryagin bordism homomorphism:

1. `deRhamIntegrationHom_natural`: naturality of `deRhamIntegrationHom` under smooth maps.
2. `pullbackOrthogonalConnection` & `realSingularMap_firstPontryaginClass`: pulling back a
   `SmoothOrthogonalConnection d N` along any smooth local diffeomorphism `f : M → N` preserves
   the singular cohomology class of the Chern–Weil first Pontryagin form.
3. `cwPontryaginEval`: evaluates `⟨deRhamIntegrationHom [p₁(R_conn)], [s]_ℤ⟩` on any oriented
   4D `ThetaSingularManifold`, independent of `conn` (`cwPontryaginEval_eq_any`) and agreeing
   with `integralForm` (`cwPontryaginEval_eq_integralForm`).
4. `cwPontryaginEval_eq_of_bordism`: oriented bordism invariance of `∫_M p₁(R_conn)`.
5. `chernWeilPontryaginBordismHom : Ω₄^{SO}(pt) →+ ℝ` and `chernWeilPontryaginBordismHom_cp2 = 3`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open scoped Classical ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality LocalEuclideanHomology IntegralCohomology Tubular PontryaginThom Tangential Theta

/-! ### 1. Naturality of `deRhamIntegrationHom` and Pullback of Tangent Connections -/

section PullbackNaturality

/-- Naturality of the de Rham integration homomorphism `H^k_{dR} → H^k_{sing}(·; ℝ)` under smooth maps. -/
theorem deRhamIntegrationHom_natural {d d' : ℕ} {M N : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [BoundarylessManifold (𝓡 d) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d')) N] [IsManifold (𝓡 d') ∞ N] [BoundarylessManifold (𝓡 d') N]
    (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f) (k : ℕ) (x : DeRhamCohomology (𝓡 d') N k) :
    realSingularMap ⟨f, hf.continuous⟩ k (deRhamIntegrationHom d' N k x) =
      deRhamIntegrationHom d M k (deRhamPullback f hf x) :=
  (realToSmoothSing_bijective_compact d M k).1 <| by
    rw [realToSmoothSing_natural (d := d) (d' := d') f hf, realToSmoothSing_deRhamIntegrationHom,
      realToSmoothSing_deRhamIntegrationHom, smoothDeRhamInt_natural]

lemma deRhamPullback_firstPontryaginClass {d d' r : ℕ} {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d')) N] [IsManifold (𝓡 d') ∞ N]
    (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f)
    (C : SmoothOrthogonalBundleConnection (𝓡 d') N r) :
    deRhamPullback f hf (firstPontryaginClass C) =
      firstPontryaginClass (pullbackConnection f hf C) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (pullbackForm_firstPontryaginForm f hf C))

private lemma mfderiv_opensLift_eq {d : ℕ} {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f) (U : Opens N)
    (x : (Opens.comap ⟨f, hf.continuous⟩ U : Opens M)) :
    mfderiv (𝓡 d) (𝓡 d) (fun z : ↥(Opens.comap ⟨f, hf.continuous⟩ U) ↦ (⟨f z.1, z.2⟩ : U)) x =
      mfderiv (𝓡 d) (𝓡 d) f x.1 := by
  let g : ↥(Opens.comap ⟨f, hf.continuous⟩ U) → ↥U := fun z ↦ ⟨f z.1, z.2⟩
  have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))
  have h1 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) x
    ((contMDiff_opensVal U (g x)).mdifferentiableAt (by simp))
    ((hg x).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) x
    ((hf x.1).mdifferentiableAt (by simp))
    ((contMDiff_opensVal (Opens.comap ⟨f, hf.continuous⟩ U) x).mdifferentiableAt (by simp))
  have heq : ((Subtype.val : ↥U → N) ∘ g) = f ∘ (Subtype.val : ↥(Opens.comap ⟨f, hf.continuous⟩ U) → M) := rfl
  rw [heq] at h1
  have hcomp := h1.symm.trans h2
  rw [mfderiv_opensVal, mfderiv_opensVal] at hcomp
  exact (ContinuousLinearMap.id_comp _).symm.trans (hcomp.trans (ContinuousLinearMap.comp_id _))

/-- Pullback of a `SmoothOrthogonalConnection d N` along a smooth local diffeomorphism `f : M → N`. -/
def pullbackOrthogonalConnection {d : ℕ} {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f)
    (hbij : ∀ x : M, Function.Bijective (mfderiv (𝓡 d) (𝓡 d) f x))
    (conn : SmoothOrthogonalConnection d N) : SmoothOrthogonalConnection d M where
  toBundleConnection := pullbackConnection f hf conn.toBundleConnection
  coframe α i :=
    pullbackForm
      (fun x : ↥((pullbackBundleAtlas f hf conn.toBundleConnection.atlas).U α) ↦
        (⟨f x.1, x.2⟩ : conn.toBundleConnection.atlas.U α))
      ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _)))
      (conn.coframe α i)
  coframe_bijective α x := by
    dsimp only [pullbackConnection, pullbackBundleAtlas] at α x ⊢
    have hmf := mfderiv_opensLift_eq f hf (conn.toBundleConnection.atlas.U α) x
    have hfun : (fun v : TangentSpace (𝓡 d) x.1 ↦
        WithLp.toLp 2 (fun i : Fin d ↦
          pullbackForm (fun z : ↥(Opens.comap ⟨f, hf.continuous⟩ (conn.toBundleConnection.atlas.U α)) ↦
              (⟨f z.1, z.2⟩ : conn.toBundleConnection.atlas.U α))
            ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _)))
            (conn.coframe α i) x (fun _ ↦ v))) =
        (fun w : TangentSpace (𝓡 d) (f x.1) ↦
          WithLp.toLp 2 (fun i : Fin d ↦ conn.coframe α i ⟨f x.1, x.2⟩ (fun _ ↦ w))) ∘
        (mfderiv (𝓡 d) (𝓡 d) f x.1) := by
      funext v; apply PiLp.ext; intro i
      change conn.coframe α i ⟨f x.1, x.2⟩
        (fun _ ↦ mfderiv (𝓡 d) (𝓡 d)
          (fun z : ↥(Opens.comap ⟨f, hf.continuous⟩ (conn.toBundleConnection.atlas.U α)) ↦
            (⟨f z.1, z.2⟩ : conn.toBundleConnection.atlas.U α)) x v) = _
      rw [hmf]; rfl
    exact (show Function.Bijective _ from hfun.symm ▸ (conn.coframe_bijective α ⟨f x.1, x.2⟩).comp (hbij x.1))
  coframe_transition β α i := by
    dsimp only [pullbackConnection, pullbackBundleAtlas] at β α ⊢
    let B := conn.toBundleConnection.atlas
    let fβ : ↥(Opens.comap ⟨f, hf.continuous⟩ (B.U β)) → ↥(B.U β) := fun z ↦ ⟨f z.1, z.2⟩
    let hfβ : ContMDiff (𝓡 d) (𝓡 d) ∞ fβ :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))
    let fα : ↥(Opens.comap ⟨f, hf.continuous⟩ (B.U α)) → ↥(B.U α) := fun z ↦ ⟨f z.1, z.2⟩
    let hfα : ContMDiff (𝓡 d) (𝓡 d) ∞ fα :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))
    let fαβ : ↥(Opens.comap ⟨f, hf.continuous⟩ (B.U α) ⊓ Opens.comap ⟨f, hf.continuous⟩ (B.U β)) →
        ↥(B.U α ⊓ B.U β) := fun z ↦ ⟨f z.1, z.2⟩
    let hfαβ : ContMDiff (𝓡 d) (𝓡 d) ∞ fαβ :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))
    have hL : pullbackForm (opensInterR (Opens.comap ⟨f, hf.continuous⟩ (B.U α)) (Opens.comap ⟨f, hf.continuous⟩ (B.U β)))
        (contMDiff_opensInterR _ _) (pullbackForm fβ hfβ (conn.coframe β i)) =
        pullbackForm fαβ hfαβ (pullbackForm (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _)
          (conn.coframe β i)) := by
      rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
    change pullbackForm (opensInterR (Opens.comap ⟨f, hf.continuous⟩ (B.U α)) (Opens.comap ⟨f, hf.continuous⟩ (B.U β)))
        (contMDiff_opensInterR _ _) (pullbackForm fβ hfβ (conn.coframe β i)) = _
    rw [hL, conn.coframe_transition β α i, pullbackForm_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext x v
    simp only [pullbackForm_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    have hR : pullbackForm (opensInterL (Opens.comap ⟨f, hf.continuous⟩ (B.U α)) (Opens.comap ⟨f, hf.continuous⟩ (B.U β)))
        (contMDiff_opensInterL _ _) (pullbackForm fα hfα (conn.coframe α j)) =
        pullbackForm fαβ hfαβ (pullbackForm (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _)
          (conn.coframe α j)) := by
      rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
    exact congrArg (fun η : DiffForm (𝓡 d) _ 1 ↦ η x v) hR.symm

/-- Pulling back the singular cohomology class of `p₁(R_conn)` along any smooth local
diffeomorphism `f : M → N` between compact closed 4-manifolds recovers the Chern–Weil class on `M`
for any smooth orthogonal connection on `M`. -/
theorem realSingularMap_firstPontryaginClass {M N : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [BoundarylessManifold (𝓡 4) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N] [BoundarylessManifold (𝓡 4) N]
    (f : M → N) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hbij : ∀ x : M, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) f x))
    (connM : SmoothOrthogonalConnection 4 M) (connN : SmoothOrthogonalConnection 4 N) :
    realSingularMap ⟨f, hf.continuous⟩ 4
      (deRhamIntegrationHom 4 N 4 (firstPontryaginClass connN.toBundleConnection)) =
      deRhamIntegrationHom 4 M 4 (firstPontryaginClass connM.toBundleConnection) := by
  rw [deRhamIntegrationHom_natural (d := 4) (d' := 4) f hf, deRhamPullback_firstPontryaginClass]
  exact congrArg (deRhamIntegrationHom 4 M 4)
    (firstPontryaginClass_eq_any (pullbackOrthogonalConnection f hf hbij connN) connM)

end PullbackNaturality

/-! ### 2. Chern–Weil First Pontryagin Number on Oriented 4D `ThetaSingularManifold`s -/

section BordismInvariance

/-- Evaluates the Chern–Weil first Pontryagin class of an oriented 4D `ThetaSingularManifold` on
its integral fundamental class. -/
def cwPontryaginEval {m N : ℕ} {hN : 4 + m ≤ N}
    (s : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}) : ℝ :=
  let conn := Classical.choice (exists_smoothOrthogonalConnection 4 s.M)
  realKronecker (topSSet s.M) 4
    (deRhamIntegrationHom 4 s.M 4 (firstPontryaginClass conn.toBundleConnection))
    (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s))

/-- `cwPontryaginEval s` is independent of the choice of `SmoothOrthogonalConnection 4 s.M`. -/
theorem cwPontryaginEval_eq_any {m N : ℕ} {hN : 4 + m ≤ N}
    (s : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1})
    (conn : SmoothOrthogonalConnection 4 s.M) :
    cwPontryaginEval s =
      realKronecker (topSSet s.M) 4
        (deRhamIntegrationHom 4 s.M 4 (firstPontryaginClass conn.toBundleConnection))
        (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)) := by
  unfold cwPontryaginEval; dsimp only
  rw [firstPontryaginClass_eq_any (Classical.choice (exists_smoothOrthogonalConnection 4 s.M)) conn]

/-- When `O : OrientedAtlas (𝓡 4) s.M` induces `thetaManifoldIntOrientation s`, `cwPontryaginEval s`
equals the differential-form integral `∫_{s.M} p₁(R_conn)`. -/
theorem cwPontryaginEval_eq_integralForm {m N : ℕ} {hN : 4 + m ≤ N}
    (s : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1})
    (O : OrientedAtlas (𝓡 4) s.M)
    (hO : orientedAtlasToIntManifoldOrientation O = thetaManifoldIntOrientation s)
    (conn : SmoothOrthogonalConnection 4 s.M) :
    cwPontryaginEval s =
      integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginCurvatureForm conn) := by
  rw [cwPontryaginEval_eq_any s conn, integralForm_eq_realKronecker_fundamentalClass, hO]
  rfl

lemma cwPontryaginEval_empty {m N : ℕ} (hN : 4 + m ≤ N) :
    cwPontryaginEval (ThetaSingularManifold.empty 4 m N hN (orientedStructure m N) PUnit.{1}) = 0 := by
  let e := ThetaSingularManifold.empty 4 m N hN (orientedStructure m N) PUnit.{1}
  change cwPontryaginEval e = 0
  unfold cwPontryaginEval; dsimp only
  have hzero : intManifoldFundamentalClass 4 e.M (thetaManifoldIntOrientation e) = 0 :=
    (intManifoldFundamentalClass_unique fun x ↦ PEmpty.elim x).symm
  rw [hzero, map_zero]

private lemma contMDiff_and_bij_of_chart_id {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁] [IsManifold (𝓡 4) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂] [IsManifold (𝓡 4) ∞ M₂]
    (f : M₁ → M₂) (hf_cont : Continuous f)
    (hchart : ∀ x : M₁,
      writtenInExtChartAt (𝓡 4) (𝓡 4) x f =ᶠ[𝓝 (extChartAt (𝓡 4) x x)] id) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ f ∧
      ∀ x : M₁, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) f x) := by
  have hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f := fun x ↦ by
    rw [contMDiffAt_iff]; refine ⟨hf_cont.continuousAt, ?_⟩
    have h1 : ContDiffWithinAt ℝ ∞ (id : EuclideanSpace ℝ (Fin 4) → _) (Set.range (𝓡 4)) (extChartAt (𝓡 4) x x) :=
      contDiffAt_id.contDiffWithinAt
    exact h1.congr_of_eventuallyEq (nhdsWithin_le_nhds (hchart x)) (hchart x).self_of_nhds
  refine ⟨hf, fun x ↦ ?_⟩
  have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) f x := (hf x).mdifferentiableAt (by simp)
  have hmf : mfderiv (𝓡 4) (𝓡 4) f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp only [mfderiv, hmd, ↓reduceIte]
    have hrg : Set.range (𝓡 4) = Set.univ := ModelWithCorners.Boundaryless.range_eq_univ
    rw [hrg, fderivWithin_univ]
    exact (hasFDerivAt_id (extChartAt (𝓡 4) x x) |>.congr_of_eventuallyEq (hchart x)).fderiv
  rw [hmf]; exact Function.bijective_id

private lemma sum_inl_smooth_and_bij {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁] [IsManifold (𝓡 4) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂] [IsManifold (𝓡 4) ∞ M₂] :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (Sum.inl : M₁ → M₁ ⊕ M₂) ∧
      ∀ x : M₁, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (Sum.inl : M₁ → M₁ ⊕ M₂) x) := by
  refine contMDiff_and_bij_of_chart_id Sum.inl continuous_inl fun x ↦ ?_
  let cx := chartAt (EuclideanSpace ℝ (Fin 4)) x
  let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) (Sum.inl x : M₁ ⊕ M₂)
  have hc : e₁ = cx.lift_openEmbedding Topology.IsOpenEmbedding.inl := by
    change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin 4)) (M := M₁) (M' := M₂)).chartAt (Sum.inl x) = _
    unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin 4)))]; rfl
  filter_upwards [cx.open_target.mem_nhds (cx.map_source (mem_chart_source _ x))] with y hy
  change e₁ (Sum.inl (cx.symm y)) = y
  rw [hc]; simp only [OpenPartialHomeomorph.lift_openEmbedding, OpenPartialHomeomorph.coe_mk,
    Sum.inl_injective.extend_apply, cx.right_inv hy]

private lemma sum_inr_smooth_and_bij {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁] [IsManifold (𝓡 4) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂] [IsManifold (𝓡 4) ∞ M₂] :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (Sum.inr : M₂ → M₁ ⊕ M₂) ∧
      ∀ y : M₂, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (Sum.inr : M₂ → M₁ ⊕ M₂) y) := by
  refine contMDiff_and_bij_of_chart_id Sum.inr continuous_inr fun y ↦ ?_
  let cy := chartAt (EuclideanSpace ℝ (Fin 4)) y
  let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) (Sum.inr y : M₁ ⊕ M₂)
  have hc : e₁ = cy.lift_openEmbedding Topology.IsOpenEmbedding.inr := by
    change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin 4)) (M := M₁) (M' := M₂)).chartAt (Sum.inr y) = _
    unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin 4)))]; rfl
  filter_upwards [cy.open_target.mem_nhds (cy.map_source (mem_chart_source _ y))] with z hz
  change e₁ (Sum.inr (cy.symm z)) = z
  rw [hc]; simp only [OpenPartialHomeomorph.lift_openEmbedding, OpenPartialHomeomorph.coe_mk,
    Sum.inr_injective.extend_apply, cy.right_inv hz]

lemma cwPontryaginEval_sum {m N : ℕ} {hN : 4 + m ≤ N}
    (s t : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}) :
    cwPontryaginEval (s.sum (by omega) t) = cwPontryaginEval s + cwPontryaginEval t := by
  have : T2Space (s.M ⊕ t.M) := (s.sum (by omega) t).t2M
  obtain ⟨connST⟩ := exists_smoothOrthogonalConnection 4 (s.M ⊕ t.M)
  obtain ⟨connS⟩ := exists_smoothOrthogonalConnection 4 s.M
  obtain ⟨connT⟩ := exists_smoothOrthogonalConnection 4 t.M
  obtain ⟨hL_sm, hL_bij⟩ := sum_inl_smooth_and_bij (M₁ := s.M) (M₂ := t.M)
  obtain ⟨hR_sm, hR_bij⟩ := sum_inr_smooth_and_bij (M₁ := s.M) (M₂ := t.M)
  rw [cwPontryaginEval_eq_any (s.sum (by omega) t) connST, cwPontryaginEval_eq_any s connS,
    cwPontryaginEval_eq_any t connT]
  change realKronecker (topSSet (s.M ⊕ t.M)) 4
    (deRhamIntegrationHom 4 (s.M ⊕ t.M) 4 (firstPontryaginClass connST.toBundleConnection))
    (intManifoldFundamentalClass 4 (s.M ⊕ t.M) (thetaManifoldIntOrientation (s.sum (by omega) t))) = _
  rw [thetaManifoldIntOrientation_sum (by omega) s t]
  have hfund : intManifoldFundamentalClass 4 (s.M ⊕ t.M)
      ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t)) =
      intTopHomologyMap ⟨Sum.inl, continuous_inl⟩ 4 (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)) +
      intTopHomologyMap ⟨Sum.inr, continuous_inr⟩ 4 (intManifoldFundamentalClass 4 t.M (thetaManifoldIntOrientation t)) := by
    have h := congrArg (intTopHomologySumEquiv s.M t.M 4).symm
      (intManifoldFundamentalClass_sum (thetaManifoldIntOrientation s) (thetaManifoldIntOrientation t))
    rwa [LinearEquiv.symm_apply_apply] at h
  rw [hfund, map_add]
  change realKronecker (topSSet (s.M ⊕ t.M)) 4 _ (intHomologyMap (topSSetMap ⟨Sum.inl, continuous_inl⟩) 4 _) +
    realKronecker (topSSet (s.M ⊕ t.M)) 4 _ (intHomologyMap (topSSetMap ⟨Sum.inr, continuous_inr⟩) 4 _) = _
  rw [← realKronecker_map (topSSetMap ⟨Sum.inl, continuous_inl⟩) 4,
    ← realKronecker_map (topSSetMap ⟨Sum.inr, continuous_inr⟩) 4]
  change realKronecker (topSSet s.M) 4 (realSingularMap ⟨Sum.inl, hL_sm.continuous⟩ 4 _) _ +
    realKronecker (topSSet t.M) 4 (realSingularMap ⟨Sum.inr, hR_sm.continuous⟩ 4 _) _ = _
  rw [realSingularMap_firstPontryaginClass Sum.inl hL_sm hL_bij connS connST,
    realSingularMap_firstPontryaginClass Sum.inr hR_sm hR_bij connT connST]

private lemma bordismBdy_inl_smooth_and_bij {m N : ℕ} {hN : 4 + m ≤ N} {hN1 : 4 + m + 1 ≤ N}
    {s t : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}}
    (B : ThetaBordism hN1 s t) :
    let W := slabOrientedManifold B
    let fL : s.M → ↥(Model5Bdy.boundary W.carrier) := fun x ↦ bordismBdyHomeo B (.inl x)
    ContMDiff (𝓡 4) (𝓡 4) ∞ fL ∧
      ∀ x : s.M, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) fL x) := by
  intro W fL
  refine contMDiff_and_bij_of_chart_id fL ((bordismBdyHomeo B).continuous.comp continuous_inl) fun x ↦ ?_
  let cx := chartAt (EuclideanSpace ℝ (Fin 4)) x
  let q : ↥(Model5Bdy.boundary W.carrier) := fL x
  let qS : B.Slab := q.1
  have hlt : ∀ z : s.M, B.E (fL z).1.1 (Fin.last (4 + m)) < B.δ := fun z ↦ by
    change B.E (ThetaBordism.Slab.slabLeftCollar B |>.bdy z).1 (Fin.last (4 + m)) < B.δ
    rw [ThetaBordism.Slab.slabLeftCollar_bdy_val, B.leftCollar_E, snocVec_last]; exact B.δ_pos
  have hcs : ∀ z : s.M, (B.leftCollar.symm ⟨(fL z).1.1, hlt z⟩).1 = z := fun z ↦ by
    have h1 : (⟨(fL z).1.1, hlt z⟩ : _) = B.leftCollar (z, ⟨0, by linarith [B.δ_pos], B.δ_pos⟩) :=
      Subtype.ext (ThetaBordism.Slab.slabLeftCollar_bdy_val B z)
    rw [h1, B.leftCollar.symm_apply_apply]
  have hch_q : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS =
      (ThetaBordism.Slab.leftSide B).chart B qS cx := by
    change (if hz : B.E qS.1 (Fin.last (4 + m)) < B.δ then
      (ThetaBordism.Slab.leftSide B).chart B qS (chartAt _ (B.leftCollar.symm ⟨qS.1, hz⟩).1) else _) = _
    rw [dif_pos (hlt x), hcs x]; rfl
  filter_upwards [cx.open_target.mem_nhds (cx.map_source (mem_chart_source _ x))] with y hy
  change (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS (fL (cx.symm y)).1).1 = y
  rw [hch_q]
  let wS : B.Slab := (fL (cx.symm y)).1
  have hmem : wS.1 ∈ (ThetaBordism.Slab.leftSide B).O := hlt (cx.symm y)
  change (if hz : wS.1 ∈ (ThetaBordism.Slab.leftSide B).O then
    (cx (B.leftCollar.symm ⟨wS.1, hz⟩).1, _) else (0, 0)).1 = y
  rw [dif_pos hmem, hcs (cx.symm y), cx.right_inv hy]

private lemma bordismBdy_inr_smooth_and_bij {m N : ℕ} {hN : 4 + m ≤ N} {hN1 : 4 + m + 1 ≤ N}
    {s t : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}}
    (B : ThetaBordism hN1 s t) :
    let W := slabOrientedManifold B
    let fR : t.M → ↥(Model5Bdy.boundary W.carrier) := fun y ↦ bordismBdyHomeo B (.inr y)
    ContMDiff (𝓡 4) (𝓡 4) ∞ fR ∧
      ∀ y : t.M, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) fR y) := by
  intro W fR
  refine contMDiff_and_bij_of_chart_id fR ((bordismBdyHomeo B).continuous.comp continuous_inr) fun y ↦ ?_
  let cy := chartAt (EuclideanSpace ℝ (Fin 4)) y
  let q : ↥(Model5Bdy.boundary W.carrier) := fR y
  let qS : B.Slab := q.1
  have hgt : ∀ z : t.M, B.L - B.δ < B.E (fR z).1.1 (Fin.last (4 + m)) := fun z ↦ by
    change B.L - B.δ < B.E (ThetaBordism.Slab.slabRightCollar B |>.bdy z).1 (Fin.last (4 + m))
    rw [ThetaBordism.Slab.slabRightCollar_bdy_val, B.rightCollar_E, snocVec_last]; linarith [B.δ_pos]
  have hcs : ∀ z : t.M, (B.rightCollar.symm ⟨(fR z).1.1, hgt z⟩).1 = z := fun z ↦ by
    have h1 : (⟨(fR z).1.1, hgt z⟩ : _) =
        B.rightCollar (z, ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩) :=
      Subtype.ext (ThetaBordism.Slab.slabRightCollar_bdy_val B z)
    rw [h1, B.rightCollar.symm_apply_apply]
  have hnotlt : ¬ B.E qS.1 (Fin.last (4 + m)) < B.δ := by
    have htauL : B.E qS.1 (Fin.last (4 + m)) = B.L := by
      change B.E (ThetaBordism.Slab.slabRightCollar B |>.bdy y).1 (Fin.last (4 + m)) = B.L
      rw [ThetaBordism.Slab.slabRightCollar_bdy_val, B.rightCollar_E, snocVec_last]
    rw [htauL]; linarith [B.δ_pos, B.δ_lt]
  have hch_q : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS =
      (ThetaBordism.Slab.rightSide B).chart B qS cy := by
    change (if hz : B.E qS.1 (Fin.last (4 + m)) < B.δ then _
      else if hz' : B.L - B.δ < B.E qS.1 (Fin.last (4 + m)) then
        (ThetaBordism.Slab.rightSide B).chart B qS (chartAt _ (B.rightCollar.symm ⟨qS.1, hz'⟩).1) else _) = _
    rw [dif_neg hnotlt, dif_pos (hgt y), hcs y]; rfl
  filter_upwards [cy.open_target.mem_nhds (cy.map_source (mem_chart_source _ y))] with z hz
  change (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS (fR (cy.symm z)).1).1 = z
  rw [hch_q]
  let wS : B.Slab := (fR (cy.symm z)).1
  have hmem : wS.1 ∈ (ThetaBordism.Slab.rightSide B).O := hgt (cy.symm z)
  change (if hz : wS.1 ∈ (ThetaBordism.Slab.rightSide B).O then
    (cy (B.rightCollar.symm ⟨wS.1, hz⟩).1, _) else (0, 0)).1 = z
  rw [dif_pos hmem, hcs (cy.symm z), cy.right_inv hz]

/-- **Oriented Bordism Invariance of the Chern–Weil First Pontryagin Integral:** if `s` and `t`
are cobordant via an oriented 4D `ThetaBordism B`, then `cwPontryaginEval s = cwPontryaginEval t`. -/
theorem cwPontryaginEval_eq_of_bordism {m N : ℕ} {hN : 4 + m ≤ N} {hN1 : 4 + m + 1 ≤ N}
    {s t : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}}
    (B : ThetaBordism hN1 s t) :
    cwPontryaginEval s = cwPontryaginEval t := by
  let W := slabOrientedManifold B
  let BdyW := ↥(Model5Bdy.boundary W.carrier)
  let φ : s.M ⊕ t.M ≃ₜ BdyW := bordismBdyHomeo B
  obtain ⟨connBdy⟩ := exists_smoothOrthogonalConnection 4 BdyW
  obtain ⟨connS⟩ := exists_smoothOrthogonalConnection 4 s.M
  obtain ⟨connT⟩ := exists_smoothOrthogonalConnection 4 t.M
  obtain ⟨hfL, hbijL⟩ := bordismBdy_inl_smooth_and_bij B
  obtain ⟨hfR, hbijR⟩ := bordismBdy_inr_smooth_and_bij B
  have hvan : realKronecker (topSSet BdyW) 4
      (deRhamIntegrationHom 4 BdyW 4 (firstPontryaginClass connBdy.toBundleConnection))
      (intManifoldFundamentalClass 4 BdyW (orientedAtlasToIntManifoldOrientation (boundaryOrientedAtlas W.orientedAtlas))) = 0 :=
    (integralForm_eq_realKronecker_fundamentalClass 4 BdyW (boundaryOrientedAtlas W.orientedAtlas)
      (firstPontryaginCurvatureForm connBdy)).symm.trans
      (integralForm_firstPontryaginCurvatureForm_eq_zero_of_orientedBoundary W connBdy)
  rw [← intManifoldFundamentalClass_comapHomeo
      (orientedAtlasToIntManifoldOrientation (boundaryOrientedAtlas W.orientedAtlas)) φ,
    slabOrientedAtlas_boundary_orientation B] at hvan
  have hfund_sub : intManifoldFundamentalClass 4 (s.M ⊕ t.M)
      ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse) =
      intTopHomologyMap ⟨Sum.inl, continuous_inl⟩ 4 (intManifoldFundamentalClass 4 s.M (thetaManifoldIntOrientation s)) -
      intTopHomologyMap ⟨Sum.inr, continuous_inr⟩ 4 (intManifoldFundamentalClass 4 t.M (thetaManifoldIntOrientation t)) := by
    have h := congrArg (intTopHomologySumEquiv s.M t.M 4).symm
      (intManifoldFundamentalClass_sum (thetaManifoldIntOrientation s) (thetaManifoldIntOrientation t).reverse)
    rw [LinearEquiv.symm_apply_apply, intManifoldFundamentalClass_reverse] at h
    change _ = intTopHomologyMap ⟨Sum.inl, continuous_inl⟩ 4 _ +
      intTopHomologyMap ⟨Sum.inr, continuous_inr⟩ 4 (-_) at h
    rw [map_neg, ← sub_eq_add_neg] at h; exact h
  let φC : C(s.M ⊕ t.M, BdyW) := ⟨φ, φ.continuous⟩
  let fLC : C(s.M, BdyW) := ⟨fun x ↦ φ (.inl x), hfL.continuous⟩
  let fRC : C(t.M, BdyW) := ⟨fun y ↦ φ (.inr y), hfR.continuous⟩
  have hvan_sub : realKronecker (topSSet BdyW) 4
      (deRhamIntegrationHom 4 BdyW 4 (firstPontryaginClass connBdy.toBundleConnection))
      (intTopHomologyMap φC 4
        (intManifoldFundamentalClass 4 (s.M ⊕ t.M)
          ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse))) = 0 := by
    by_cases hm : Even m
    · rw [if_pos hm, intManifoldFundamentalClass_reverse, map_neg, map_neg] at hvan
      exact neg_eq_zero.mp hvan
    · rwa [if_neg hm] at hvan
  rw [hfund_sub, map_sub, map_sub] at hvan_sub
  have hcomp_hom : ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, s.M ⊕ t.M)) (hC : C(Y, BdyW)),
      (∀ u, φC (g u) = hC u) → ∀ z : IntTopHomology Y 4,
      intTopHomologyMap φC 4 (intTopHomologyMap g 4 z) = intTopHomologyMap hC 4 z := fun g hC hfg z ↦
    Quotient.inductionOn' z fun c ↦ congrArg (intHomologyMk _ 4) (Subtype.ext (by
      change intChainMap (topSSetMap φC) 4 (intChainMap (topSSetMap g) 4 c.1) =
        intChainMap (topSSetMap hC) 4 c.1
      exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun _ _ ↦ by
        simp only [intChainMap_single]; congr 1
        exact ((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ ↦ hfg _)))
  rw [hcomp_hom ⟨Sum.inl, continuous_inl⟩ fLC (fun _ ↦ rfl),
    hcomp_hom ⟨Sum.inr, continuous_inr⟩ fRC (fun _ ↦ rfl)] at hvan_sub
  change realKronecker (topSSet BdyW) 4 _ (intHomologyMap (topSSetMap fLC) 4 _) -
    realKronecker (topSSet BdyW) 4 _ (intHomologyMap (topSSetMap fRC) 4 _) = 0 at hvan_sub
  rw [← realKronecker_map (topSSetMap fLC) 4, ← realKronecker_map (topSSetMap fRC) 4] at hvan_sub
  have hL : realSingularMap fLC 4
      (deRhamIntegrationHom 4 BdyW 4 (firstPontryaginClass connBdy.toBundleConnection)) =
      deRhamIntegrationHom 4 s.M 4 (firstPontryaginClass connS.toBundleConnection) :=
    realSingularMap_firstPontryaginClass (fun x ↦ φ (.inl x)) hfL hbijL connS connBdy
  have hR : realSingularMap fRC 4
      (deRhamIntegrationHom 4 BdyW 4 (firstPontryaginClass connBdy.toBundleConnection)) =
      deRhamIntegrationHom 4 t.M 4 (firstPontryaginClass connT.toBundleConnection) :=
    realSingularMap_firstPontryaginClass (fun y ↦ φ (.inr y)) hfR hbijR connT connBdy
  change realKronecker (topSSet s.M) 4 (realSingularMap fLC 4 _) _ -
    realKronecker (topSSet t.M) 4 (realSingularMap fRC 4 _) _ = 0 at hvan_sub
  rw [hL, hR] at hvan_sub
  rw [cwPontryaginEval_eq_any s connS, cwPontryaginEval_eq_any t connT]
  exact sub_eq_zero.mp hvan_sub

/-! ### 3. The Chern–Weil First Pontryagin Bordism Homomorphism and `ℂℙ²` Normalization -/

/-- The oriented bordism homomorphism `Ω₄^{SO}(pt) →+ ℝ` sending `[M]` to `∫_M p₁(R_conn)`. -/
def chernWeilPontryaginBordismHom (m N : ℕ) (h2 : 2 ≤ 4 + m) (hN2 : 4 + m + 2 ≤ N) :
    ThetaBordismGroup 4 m N h2 hN2 (orientedStructure m N) PUnit.{1} →+ ℝ where
  toFun := Quotient.lift cwPontryaginEval fun _ _ ⟨B⟩ ↦ cwPontryaginEval_eq_of_bordism B
  map_zero' := cwPontryaginEval_empty (by omega)
  map_add' a b := Quotient.inductionOn₂ a b fun s t ↦ cwPontryaginEval_sum s t

@[simp] lemma chernWeilPontryaginBordismHom_mk (m N : ℕ) (h2 : 2 ≤ 4 + m) (hN2 : 4 + m + 2 ≤ N)
    (s : ThetaSingularManifold 4 m N (by omega) (orientedStructure m N) PUnit.{1}) :
    chernWeilPontryaginBordismHom m N h2 hN2 (ThetaBordismGroup.mk s) = cwPontryaginEval s := rfl

/-- Normalization on `ℂℙ²`: `chernWeilPontryaginBordismHom` sends `[ℂℙ²] ↦ 3`. -/
theorem chernWeilPontryaginBordismHom_cp2 (m N : ℕ) (hm : 5 ≤ m) (hN2 : 4 + m + 2 ≤ N) :
    chernWeilPontryaginBordismHom m N (by omega) hN2
      (ThetaBordismGroup.mk (cp2SOThetaManifold m N hm (by omega))) = 3 := by
  rw [chernWeilPontryaginBordismHom_mk]
  obtain ⟨conn⟩ := exists_smoothOrthogonalConnection 4 (ComplexProj.ComplexProjManifold 2)
  have hO2 : orientedAtlasToIntManifoldOrientation cpOrientedAtlas2 = complexProjIntOrientation 2 := by
    have hgen : (orientedAtlasToIntManifoldOrientation cpOrientedAtlas2).localGen =
        (complexProjIntOrientation 2).localGen := funext fun p ↦ by
      obtain ⟨i, hi⟩ := cpOrientedAtlas2.covers p
      rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart cpOrientedAtlas2 i hi,
        complexProjIntOrientation_localGen 2 i hi]; rfl
    cases ha : orientedAtlasToIntManifoldOrientation cpOrientedAtlas2
    cases hb : complexProjIntOrientation 2
    rw [ha, hb] at hgen; simp only at hgen; subst hgen; rfl
  rw [cwPontryaginEval_eq_integralForm (cp2SOThetaManifold m N hm (by omega)) cpOrientedAtlas2
    (hO2.trans (thetaManifoldIntOrientation_cp2 m N hm (by omega)).symm) conn]
  exact integralForm_cp2_firstPontryaginCurvatureForm conn

/-- Concrete non-vacuous witness: `chernWeilPontryaginBordismHom` evaluates to `3 ≠ 0` on `[ℂℙ²]`. -/
theorem chernWeilPontryaginBordismHom_nontrivial_witness :
    chernWeilPontryaginBordismHom 5 11 (by omega) (by omega)
      (ThetaBordismGroup.mk (cp2SOThetaManifold 5 11 (by omega) (by omega))) = 3 :=
  chernWeilPontryaginBordismHom_cp2 5 11 (by omega) (by omega)

end BordismInvariance

end SymmetryPhysics.Topology.GeometricBordism
