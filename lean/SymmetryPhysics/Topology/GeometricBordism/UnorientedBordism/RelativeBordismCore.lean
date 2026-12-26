/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismCylinderStretch

/-!
# Positive-Dimensional Relative Bordism Core

Core algebraic and gluing lemmas for positive-dimensional relative singular `(d + 1)`-manifolds
`RelSingularManifoldPos d X A` and the Conner–Floyd corner-free relative bordism relation
`RelBordantPos`:

- `diffeoSumCongr`, `diffeoSum4Swap`, `gluedIdDiffeo_right`, `gluedClosedClass_reparam_left`
- `RelSingularManifoldPos` with `.empty`, `.sum`, `.map`, `.bdySingularManifold`
- `RelBordantPos` and its constructor `relBordantPos_mk`
- `relBordantPos_refl`, `relBordantPos_symm`, `relBordantPos_trans`, `relBordantPos_sum`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

open RelBordismAux

/-! ### 1. Auxiliary Diffeomorphisms and Reparametrization of Glued Classes -/

section SumDiffeoAux

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- Functorial sum of two `C^∞` diffeomorphisms `M₁ ≃ₘ^∞ N₁` and `M₂ ≃ₘ^∞ N₂`. -/
def diffeoSumCongr {M₁ M₂ N₁ N₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace H M₁] [TopologicalSpace M₂] [ChartedSpace H M₂]
    [TopologicalSpace N₁] [ChartedSpace H N₁] [TopologicalSpace N₂] [ChartedSpace H N₂]
    (φ₁ : Diffeomorph I I M₁ N₁ ∞) (φ₂ : Diffeomorph I I M₂ N₂ ∞) :
    Diffeomorph I I (M₁ ⊕ M₂) (N₁ ⊕ N₂) ∞ where
  toEquiv := Equiv.sumCongr φ₁.toEquiv φ₂.toEquiv
  contMDiff_toFun := (ContMDiff.inl.comp φ₁.contMDiff).sumElim (ContMDiff.inr.comp φ₂.contMDiff)
  contMDiff_invFun := (ContMDiff.inl.comp φ₁.symm.contMDiff).sumElim (ContMDiff.inr.comp φ₂.symm.contMDiff)

/-- Four-way sum interchange diffeomorphism `(A ⊕ B) ⊕ (C ⊕ D) ≃ₘ^∞ (A ⊕ C) ⊕ (B ⊕ D)`. -/
def diffeoSum4Swap {A B C D : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
    [TopologicalSpace C] [ChartedSpace H C] [TopologicalSpace D] [ChartedSpace H D] :
    Diffeomorph I I ((A ⊕ B) ⊕ (C ⊕ D)) ((A ⊕ C) ⊕ (B ⊕ D)) ∞ where
  toEquiv :=
    { toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
        (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
      invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
        (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
      left_inv := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
      right_inv := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
  contMDiff_toFun :=
    ((ContMDiff.inl.comp ContMDiff.inl).sumElim (ContMDiff.inr.comp ContMDiff.inl)).sumElim
      ((ContMDiff.inl.comp ContMDiff.inr).sumElim (ContMDiff.inr.comp ContMDiff.inr))
  contMDiff_invFun :=
    ((ContMDiff.inl.comp ContMDiff.inl).sumElim (ContMDiff.inr.comp ContMDiff.inl)).sumElim
      ((ContMDiff.inl.comp ContMDiff.inr).sumElim (ContMDiff.inr.comp ContMDiff.inr))

lemma range_preComp_bdy {d : ℕ} {N N' P : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N'] [IsManifold (𝓡 d) ∞ N']
    [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    (c : BoundaryCollar (𝓡 d) ∞ N' P) (φ : Diffeomorph (𝓡 d) (𝓡 d) N N' ∞) :
    Set.range (c.preComp φ).bdy = Set.range c.bdy := by
  ext p; constructor
  · rintro ⟨x, rfl⟩; exact ⟨φ x, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨φ.symm y, by change c.bdy (φ (φ.symm y)) = _; rw [φ.apply_symm_apply]⟩

/-- Gluing manifolds with identical left collar and pointwise equal right collars are diffeomorphic. -/
def gluedIdDiffeo_right {d : ℕ} {N A W : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    (c₁ : BoundaryCollar (𝓡 d) ∞ N A) (c₂ c₂' : BoundaryCollar (𝓡 d) ∞ N W)
    (hcl₁ : IsClosed (Set.range c₁.bdy))
    (hcl₂ : IsClosed (Set.range c₂.bdy)) (hcl₂' : IsClosed (Set.range c₂'.bdy))
    (hval : ∀ p : collarOpen N, c₂.val p = c₂'.val p) :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1))
      (GluingData.mk c₁ c₂ hcl₁ hcl₂).GluedManifold
      (GluingData.mk c₁ c₂' hcl₁ hcl₂').GluedManifold ∞ := by
  let D : GluingData (𝓡 d) ∞ N A W := ⟨c₁, c₂, hcl₁, hcl₂⟩
  let D' : GluingData (𝓡 d) ∞ N A W := ⟨c₁, c₂', hcl₁, hcl₂'⟩
  have hbdy : ∀ x, c₂.bdy x = c₂'.bdy x := fun x ↦ hval ⟨(x, 0), mem_collarDomain_zero x⟩
  have htgt : ∀ {w : W}, w ∈ c₂.target ↔ w ∈ c₂'.target := fun {w} ↦
    ⟨fun hw ↦ by
        have hv : c₂'.val ⟨c₂.symmVal ⟨w, hw⟩, c₂.symmVal_mem_collar ⟨w, hw⟩⟩ = w :=
          (hval _).symm.trans (c₂.val_symmVal ⟨w, hw⟩)
        exact hv ▸ c₂'.val_mem_target _,
     fun hw ↦ by
        have hv : c₂.val ⟨c₂'.symmVal ⟨w, hw⟩, c₂'.symmVal_mem_collar ⟨w, hw⟩⟩ = w :=
          (hval _).trans (c₂'.val_symmVal ⟨w, hw⟩)
        exact hv ▸ c₂.val_mem_target _⟩
  have hsymm : ∀ {w : W} (h : w ∈ c₂.target) (h' : w ∈ c₂'.target),
      c₂.symmVal ⟨w, h⟩ = c₂'.symmVal ⟨w, h'⟩ := fun {w} h h' ↦ by
    have hv : c₂'.val ⟨c₂.symmVal ⟨w, h⟩, c₂.symmVal_mem_collar ⟨w, h⟩⟩ = w :=
      (hval _).symm.trans (c₂.val_symmVal ⟨w, h⟩)
    exact congrArg Subtype.val
      (c₂'.toDiffeomorph.injective (Subtype.ext (hv.trans (c₂'.val_symmVal ⟨w, h'⟩).symm)))
  let toF : D.GluedManifold → D'.GluedManifold :=
    D.liftMap D'.ι₁ D'.ι₂ fun x ↦ by change D'.ι₁ (c₁.bdy x) = D'.ι₂ (c₂.bdy x); rw [hbdy]; exact D'.ι₁_bdy_eq_ι₂_bdy x
  let invF : D'.GluedManifold → D.GluedManifold :=
    D'.liftMap D.ι₁ D.ι₂ fun x ↦ by change D.ι₁ (c₁.bdy x) = D.ι₂ (c₂'.bdy x); rw [← hbdy]; exact D.ι₁_bdy_eq_ι₂_bdy x
  refine ⟨⟨toF, invF, fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl,
    fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl⟩, ?_, ?_⟩
  · intro z; rcases D.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨x₀⟩ := D.nonempty_N_of_mem_U_seam hz
      refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo D' x₀).symm ∘ seamDiffeo D x₀)
        ((seamDiffeo D' x₀).symm.contMDiff.comp (seamDiffeo D x₀).contMDiff) hz fun ⟨u, hu⟩ ↦ ?_
      change toF u = ((seamDiffeo D' x₀).symm (seamDiffeo D x₀ ⟨u, hu⟩)).1
      rcases hu with ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
      · have ha' : a ∈ D'.c₁.target := ha
        have hst : seamDiffeo D x₀ ⟨D.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ = seamDiffeo D' x₀ ⟨D'.ι₁ a, Or.inl ⟨a, ha', rfl⟩⟩ := by
          apply Subtype.ext; change D.seamToFun x₀ (D.ι₁ a) = D'.seamToFun x₀ (D'.ι₁ a)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, ha', ↓reduceDIte]; rfl
        rw [hst, (seamDiffeo D' x₀).symm_apply_apply]; rfl
      · have hw' : w ∈ D'.c₂.target := htgt.mp hw
        have hst : seamDiffeo D x₀ ⟨D.ι₂ w, Or.inr ⟨w, hw, rfl⟩⟩ = seamDiffeo D' x₀ ⟨D'.ι₂ w, Or.inr ⟨w, hw', rfl⟩⟩ := by
          apply Subtype.ext; change D.seamToFun x₀ (D.ι₂ w) = D'.seamToFun x₀ (D'.ι₂ w)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw, hw', ↓reduceDIte]
          exact congrArg (fun p : N × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (hsymm hw hw')
        rw [hst, (seamDiffeo D' x₀).symm_apply_apply]; rfl
    · exact contMDiffAt_of_comp_ι₁ D ha (contMDiffAt_ι₁ D' ha)
    · exact contMDiffAt_of_comp_ι₂ D hw (contMDiffAt_ι₂ D' fun ⟨x, hx⟩ ↦ hw ⟨x, (hbdy x).trans hx⟩)
  · intro z; rcases D'.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨x₀⟩ := D'.nonempty_N_of_mem_U_seam hz
      refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo D x₀).symm ∘ seamDiffeo D' x₀)
        ((seamDiffeo D x₀).symm.contMDiff.comp (seamDiffeo D' x₀).contMDiff) hz fun ⟨u, hu⟩ ↦ ?_
      change invF u = ((seamDiffeo D x₀).symm (seamDiffeo D' x₀ ⟨u, hu⟩)).1
      rcases hu with ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
      · have ha' : a ∈ D.c₁.target := ha
        have hst : seamDiffeo D' x₀ ⟨D'.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ = seamDiffeo D x₀ ⟨D.ι₁ a, Or.inl ⟨a, ha', rfl⟩⟩ := by
          apply Subtype.ext; change D'.seamToFun x₀ (D'.ι₁ a) = D.seamToFun x₀ (D.ι₁ a)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, ha', ↓reduceDIte]; rfl
        rw [hst, (seamDiffeo D x₀).symm_apply_apply]; rfl
      · have hw' : w ∈ D.c₂.target := htgt.mpr hw
        have hst : seamDiffeo D' x₀ ⟨D'.ι₂ w, Or.inr ⟨w, hw, rfl⟩⟩ = seamDiffeo D x₀ ⟨D.ι₂ w, Or.inr ⟨w, hw', rfl⟩⟩ := by
          apply Subtype.ext; change D'.seamToFun x₀ (D'.ι₂ w) = D.seamToFun x₀ (D.ι₂ w)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw, hw', ↓reduceDIte]
          exact congrArg (fun p : N × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (hsymm hw' hw).symm
        rw [hst, (seamDiffeo D x₀).symm_apply_apply]; rfl
    · exact contMDiffAt_of_comp_ι₁ D' ha (contMDiffAt_ι₁ D ha)
    · exact contMDiffAt_of_comp_ι₂ D' hw (contMDiffAt_ι₂ D fun ⟨x, hx⟩ ↦ hw ⟨x, (hbdy x).symm.trans hx⟩)

/-- Reparametrizing both the seam `N' ≃ₘ^∞ N` and the left piece `P' ≃ₘ^∞ P` preserves the closed
glued bordism class `[P' ∪_{N'} Q] = [P ∪_N Q]`. -/
theorem gluedClosedClass_reparam_left {d : ℕ} {X : Type} [TopologicalSpace X] {N N' P P' Q : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N]
    [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N'] [IsManifold (𝓡 d) ∞ N'] [CompactSpace N']
    [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    [TopologicalSpace P'] [T2Space P'] [CompactSpace P']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P'] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P']
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
    (φ : Diffeomorph (𝓡 d) (𝓡 d) N N' ∞)
    (Φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) P' P ∞)
    (cP' : BoundaryCollar (𝓡 d) ∞ N' P') (cQ' : BoundaryCollar (𝓡 d) ∞ N' Q)
    (hP' : Set.range cP'.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P')
    (hQ' : Set.range cQ'.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (hbP : ∀ x, Φ (cP'.bdy (φ x)) = cP.bdy x) (hbQ : ∀ x, cQ'.bdy (φ x) = cQ.bdy x)
    (fP' : P' → X) (fP : P → X) (fQ : Q → X) (hfP' : Continuous fP') (hfP : Continuous fP) (hfQ : Continuous fQ)
    (hagree' : ∀ x, fP' (cP'.bdy x) = fQ (cQ'.bdy x)) (hagree : ∀ x, fP (cP.bdy x) = fQ (cQ.bdy x))
    (hf : ∀ p', fP' p' = fP (Φ p')) :
    gluedClosedClass cP' cQ' hP' hQ' fP' fQ hfP' hfQ hagree' =
      gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hagree := by
  have hQφ : Set.range (cQ'.preComp φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q :=
    (range_preComp_bdy cQ' φ).trans hQ'
  have hPφ : Set.range (cP'.preComp φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P' :=
    (range_preComp_bdy cP' φ).trans hP'
  have hbP' : (postCompGlobalDiffeo (cP'.preComp φ) Φ).bdy = cP.bdy := funext hbP
  have hPΦ : Set.range (postCompGlobalDiffeo (cP'.preComp φ) Φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P := by
    rw [hbP']; exact hP
  have hstep1 := gluedClosedClass_symm cP' cQ' hP' hQ' fP' fQ hfP' hfQ hagree'
  have hstep2 := (gluedClosedClass_preComp φ cQ' cP' hQ' hP' hQφ hPφ fQ fP' hfQ hfP' (fun x ↦ (hagree' x).symm)).symm
  have hstep3 := gluedClosedClass_postCompRight (cQ'.preComp φ) (cP'.preComp φ) Φ hQφ hPφ hPΦ fQ fP' hfQ hfP'
    (fun x ↦ (hagree' (φ x)).symm)
  have hconv : gluedClosedClass (cQ'.preComp φ) (postCompGlobalDiffeo (cP'.preComp φ) Φ) hQφ hPΦ
      fQ (fP' ∘ Φ.symm) hfQ (hfP'.comp Φ.symm.continuous)
      (fun x ↦ by change fQ (cQ'.bdy (φ x)) = fP' (Φ.symm (Φ (cP'.bdy (φ x)))); rw [Φ.symm_apply_apply]; exact (hagree' (φ x)).symm) =
    gluedClosedClass (cQ'.preComp φ) (postCompGlobalDiffeo (cP'.preComp φ) Φ) hQφ hPΦ
      fQ fP hfQ hfP (fun x ↦ by rw [hbP', show (cQ'.preComp φ).bdy x = cQ.bdy x from hbQ x]; exact (hagree x).symm) :=
    gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun
      | .inl _ => rfl
      | .inr p => by change fP p = fP' (Φ.symm p); rw [hf, Φ.apply_symm_apply]
  have hstep4 := glued_collar_indep (cQ'.preComp φ) (postCompGlobalDiffeo (cP'.preComp φ) Φ) hQφ hPΦ
    cQ cP hQ hP (funext hbQ) hbP' fQ fP hfQ hfP
    (fun x ↦ by rw [hbP', show (cQ'.preComp φ).bdy x = cQ.bdy x from hbQ x]; exact (hagree x).symm)
  exact (((hstep1.trans hstep2).trans hstep3).trans (hconv.trans hstep4)).trans
    (gluedClosedClass_symm cQ cP hQ hP fQ fP hfQ hfP (fun x ↦ (hagree x).symm))

end SumDiffeoAux

/-! ### 2. Positive-Dimensional Relative Singular Manifolds and Relative Bordism -/

/-- A positive-dimensional relative singular `(d + 1)`-manifold in a topological pair `(X, A)`:
a compact Hausdorff smooth `(d + 1)`-manifold with boundary `M` and a continuous map `f : M → X`
carrying `∂M` into `A`. -/
structure RelSingularManifoldPos (d : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) : Type 1 where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  [charted : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [manifold : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
  f : M → X
  hf : Continuous f
  mapsTo_bdy : Set.MapsTo f (((𝓡 d).prod (𝓡∂ 1)).boundary M) A

attribute [instance] RelSingularManifoldPos.top RelSingularManifoldPos.t2
  RelSingularManifoldPos.compact RelSingularManifoldPos.charted RelSingularManifoldPos.manifold

namespace RelSingularManifoldPos

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- Empty relative singular `(d + 1)`-manifold. -/
abbrev empty (d : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) : RelSingularManifoldPos d X A where
  M := PEmpty
  f := PEmpty.elim
  hf := continuous_of_discreteTopology
  mapsTo_bdy := fun e ↦ e.elim

/-- Disjoint union of two relative singular `(d + 1)`-manifolds. -/
abbrev sum (s₁ s₂ : RelSingularManifoldPos d X A) : RelSingularManifoldPos d X A where
  M := s₁.M ⊕ s₂.M
  f := Sum.elim s₁.f s₂.f
  hf := s₁.hf.sumElim s₂.hf
  mapsTo_bdy := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    exacts [s₁.mapsTo_bdy hp, s₂.mapsTo_bdy hq]

/-- Pushforward of a relative singular `(d + 1)`-manifold along a pair map `(X, A) → (Y, B)`. -/
abbrev map (s : RelSingularManifoldPos d X A) {φ : X → Y} (hφ : Continuous φ) (hAB : Set.MapsTo φ A B) :
    RelSingularManifoldPos d Y B where
  M := s.M
  f := φ ∘ s.f
  hf := hφ.comp s.hf
  mapsTo_bdy := hAB.comp s.mapsTo_bdy

/-- The closed boundary `d`-manifold `∂M` mapped continuously into `A`. -/
def bdySingularManifold (s : RelSingularManifoldPos d X A) :
    HausdorffSingularManifold.{0} (↥A) ∞ (𝓡 d) where
  M := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M)
  f := fun q ↦ ⟨s.f q.1, s.mapsTo_bdy q.2⟩
  hf := (s.hf.comp continuous_subtype_val).subtype_mk _

end RelSingularManifoldPos

/-- Conner–Floyd corner-free relative bordism relation on `RelSingularManifoldPos d X A`:
`(M₁, f₁) ~ (M₂, f₂)` iff there is a compact Hausdorff smooth `(d + 1)`-manifold with boundary `V`
mapped into `A` with boundary `∂M₁ ⊕ ∂M₂` such that the closed glued manifold
`(M₁ ⊕ M₂) ∪_{∂M₁ ⊕ ∂M₂} V` vanishes in `UnorientedBordismGroup (d + 1) X`. -/
def RelBordantPos {d : ℕ} {X : Type} [TopologicalSpace X] {A : Set X}
    (s₁ s₂ : RelSingularManifoldPos d X A) : Prop :=
  ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : CompactSpace V)
    (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V)
    (_ : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ V)
    (g : V → ↥A) (hg : Continuous g)
    (c₁ : BoundaryCollar (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)) s₁.M)
    (c₂ : BoundaryCollar (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)) s₂.M)
    (cV : BoundaryCollar (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M) ⊕ ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)) V)
    (h₁ : ∀ q, c₁.bdy q = q.1) (h₂ : ∀ q, c₂.bdy q = q.1)
    (hV : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V)
    (hag₁ : ∀ q, s₁.f (c₁.bdy q) = (g (cV.bdy (.inl q))).1)
    (hag₂ : ∀ q, s₂.f (c₂.bdy q) = (g (cV.bdy (.inr q))).1),
    gluedClosedClass (c₁.sum c₂) cV
      (range_sum_bdy_eq c₁ c₂ (by ext p; simp [h₁]) (by ext p; simp [h₂])) hV
      (Sum.elim s₁.f s₂.f) (Subtype.val ∘ g) (s₁.hf.sumElim s₂.hf) (continuous_subtype_val.comp hg)
      (fun | .inl q => hag₁ q | .inr q => hag₂ q) = 0

section RelBordantPosProps

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- Constructor for `RelBordantPos` accepting arbitrary compact boundary parametrizations `N₁, N₂`. -/
theorem relBordantPos_mk {s₁ s₂ : RelSingularManifoldPos d X A}
    {N₁ N₂ V : Type}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁] [CompactSpace N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂] [CompactSpace N₂]
    [TopologicalSpace V] [T2Space V] [CompactSpace V]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ V]
    (g : V → ↥A) (hg : Continuous g)
    (c₁ : BoundaryCollar (𝓡 d) ∞ N₁ s₁.M) (c₂ : BoundaryCollar (𝓡 d) ∞ N₂ s₂.M)
    (cV : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) V)
    (h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)
    (h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)
    (hV : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V)
    (hag₁ : ∀ x, s₁.f (c₁.bdy x) = (g (cV.bdy (.inl x))).1)
    (hag₂ : ∀ y, s₂.f (c₂.bdy y) = (g (cV.bdy (.inr y))).1)
    (hzero : gluedClosedClass (c₁.sum c₂) cV (range_sum_bdy_eq c₁ c₂ h₁ h₂) hV
      (Sum.elim s₁.f s₂.f) (Subtype.val ∘ g) (s₁.hf.sumElim s₂.hf) (continuous_subtype_val.comp hg)
      (fun | .inl x => hag₁ x | .inr y => hag₂ y) = 0) :
    RelBordantPos s₁ s₂ := by
  let φ₁ := boundaryDiffeoOfCollar c₁ h₁
  let φ₂ := boundaryDiffeoOfCollar c₂ h₂
  let c₁' := c₁.preComp φ₁.symm
  let c₂' := c₂.preComp φ₂.symm
  let φ12 := diffeoSumCongr φ₁.symm φ₂.symm
  let cV' := cV.preComp φ12
  have hc₁' : ∀ q, c₁'.bdy q = q.1 := fun q ↦ by
    change (φ₁ (φ₁.symm q)).1 = q.1; rw [φ₁.apply_symm_apply]
  have hc₂' : ∀ q, c₂'.bdy q = q.1 := fun q ↦ by
    change (φ₂ (φ₂.symm q)).1 = q.1; rw [φ₂.apply_symm_apply]
  have hV' : Set.range cV'.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V := (range_preComp_bdy cV φ12).trans hV
  have hS' : Set.range ((c₁.sum c₂).preComp φ12).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (s₁.M ⊕ s₂.M) :=
    (range_preComp_bdy (c₁.sum c₂) φ12).trans (range_sum_bdy_eq c₁ c₂ h₁ h₂)
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g, hg, c₁', c₂', cV', hc₁', hc₂', hV',
    fun q ↦ hag₁ (φ₁.symm q), fun q ↦ hag₂ (φ₂.symm q), ?_⟩
  rw [glued_collar_indep (c₁'.sum c₂') cV'
      (range_sum_bdy_eq c₁' c₂' (by ext p; simp [hc₁']) (by ext p; simp [hc₂'])) hV'
      ((c₁.sum c₂).preComp φ12) cV' hS' hV' (by funext z; cases z <;> rfl) rfl
      (Sum.elim s₁.f s₂.f) (Subtype.val ∘ g) (s₁.hf.sumElim s₂.hf) (continuous_subtype_val.comp hg)
      (fun | .inl q => hag₁ (φ₁.symm q) | .inr q => hag₂ (φ₂.symm q)),
    gluedClosedClass_preComp φ12 (c₁.sum c₂) cV (range_sum_bdy_eq c₁ c₂ h₁ h₂) hV hS' hV'
      (Sum.elim s₁.f s₂.f) (Subtype.val ∘ g) (s₁.hf.sumElim s₂.hf) (continuous_subtype_val.comp hg)
      (fun | .inl x => hag₁ x | .inr y => hag₂ y),
    hzero]

theorem relBordantPos_refl (s : RelSingularManifoldPos d X A) : RelBordantPos s s := by
  obtain ⟨c, hc⟩ := exists_boundaryCollar_of_compact (d := d) (W := s.M)
  have hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s.M := by ext p; simp [hc]
  refine ⟨↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun p ↦ ⟨s.f p.1.1, s.mapsTo_bdy p.1.2⟩,
    ((s.hf.comp continuous_subtype_val).comp continuous_fst).subtype_mk _,
    c, c, cylCollarSum _, hc, hc, range_cylCollarSum_bdy _,
    fun q ↦ by change s.f (c.bdy q) = s.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylLeftCollar_bdy],
    fun q ↦ by change s.f (c.bdy q) = s.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylRightCollar_bdy], ?_⟩
  convert cylinder_double_nullBordant c hM s.f s.hf using 1
  exact gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun
    | .inl _ => rfl | .inr p => by change s.f (c.bdy p.1) = s.f p.1.1; rw [hc]

theorem relBordantPos_symm {s₁ s₂ : RelSingularManifoldPos d X A} (h : RelBordantPos s₁ s₂) :
    RelBordantPos s₂ s₁ := by
  rcases h with ⟨V, _, _, _, _, _, g, hg, c₁, c₂, cV, h₁, h₂, hV, hag₁, hag₂, hzero⟩
  let swapB := Diffeomorph.sumComm (I := 𝓡 d)
    (M := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)) (M' := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)) (n := ∞)
  let swapM := Diffeomorph.sumComm (I := (𝓡 d).prod (𝓡∂ 1)) (M := s₂.M) (M' := s₁.M) (n := ∞)
  have h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M := by ext p; simp [h₁]
  have h2r : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M := by ext p; simp [h₂]
  have hV' : Set.range (cV.preComp swapB).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V :=
    (range_preComp_bdy cV swapB).trans hV
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g, hg, c₂, c₁, cV.preComp swapB, h₂, h₁, hV', hag₂, hag₁, ?_⟩
  rw [gluedClosedClass_reparam_left swapB.symm swapM (c₂.sum c₁) (cV.preComp swapB)
      (range_sum_bdy_eq c₂ c₁ h2r h1r) hV' (c₁.sum c₂) cV (range_sum_bdy_eq c₁ c₂ h1r h2r) hV
      (fun | .inl _ => rfl | .inr _ => rfl) (fun | .inl _ => rfl | .inr _ => rfl)
      (Sum.elim s₂.f s₁.f) (Sum.elim s₁.f s₂.f) (Subtype.val ∘ g)
      (s₂.hf.sumElim s₁.hf) (s₁.hf.sumElim s₂.hf) (continuous_subtype_val.comp hg)
      (fun | .inl q => hag₂ q | .inr q => hag₁ q) (fun | .inl q => hag₁ q | .inr q => hag₂ q)
      (fun | .inl _ => rfl | .inr _ => rfl),
    hzero]

theorem relBordantPos_trans {s₁ s₂ s₃ : RelSingularManifoldPos d X A}
    (h12 : RelBordantPos s₁ s₂) (h23 : RelBordantPos s₂ s₃) : RelBordantPos s₁ s₃ := by
  rcases h12 with ⟨V₁₂, _, _, _, _, _, g₁₂, hg₁₂, c₁, c₂, cV₁₂, h₁, h₂, hV₁₂, hag₁, hag₂, hzero₁₂⟩
  rcases h23 with ⟨V₂₃, _, _, _, _, _, g₂₃, hg₂₃, c₂', c₃, cV₂₃, h₂', h₃, hV₂₃, hag₂', hag₃, hzero₂₃⟩
  have h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M := by ext p; simp [h₁]
  have h2r : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M := by ext p; simp [h₂]
  have h2r' : Set.range c₂'.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M := by ext p; simp [h₂']
  have h3r : Set.range c₃.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₃.M := by ext p; simp [h₃]
  have hcl₁ : IsClosed (Set.range c₁.bdy) := h1r.symm ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary (M := s₁.M) enatTop_ne_zero
  have hcl₃ : IsClosed (Set.range c₃.bdy) := h3r.symm ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary (M := s₃.M) enatTop_ne_zero
  have hclL₁₂ : IsClosed (Set.range cV₁₂.splitSumLeft.bdy) := (isCompact_range cV₁₂.splitSumLeft.continuous_bdy).isClosed
  have hclR₁₂ : IsClosed (Set.range cV₁₂.splitSumRight.bdy) := (isCompact_range cV₁₂.splitSumRight.continuous_bdy).isClosed
  have hclL₂₃ : IsClosed (Set.range cV₂₃.splitSumLeft.bdy) := (isCompact_range cV₂₃.splitSumLeft.continuous_bdy).isClosed
  have hclR₂₃ : IsClosed (Set.range cV₂₃.splitSumRight.bdy) := (isCompact_range cV₂₃.splitSumRight.continuous_bdy).isClosed
  let D_V : GluingData (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)) V₁₂ V₂₃ :=
    ⟨cV₁₂.splitSumRight, cV₂₃.splitSumLeft, hclR₁₂, hclL₂₃⟩
  have hdL : Disjoint cV₁₂.splitSumLeft.target (Set.range D_V.c₁.bdy) :=
    cV₁₂.disjoint_splitSum.mono_right (range_bdy_subset_target cV₁₂.splitSumRight)
  have hdR : Disjoint cV₂₃.splitSumRight.target (Set.range D_V.c₂.bdy) :=
    cV₂₃.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV₂₃.splitSumLeft)
  let cVL := D_V.pushCollarLeft cV₁₂.splitSumLeft hdL
  let cVR := D_V.pushCollarRight cV₂₃.splitSumRight hdR
  have hdisjLR : Disjoint cVL.target cVR.target := by
    rw [Set.disjoint_left]; rintro z ⟨_, ⟨⟨v₁, _⟩, hv₁, rfl⟩, rfl⟩ ⟨_, ⟨⟨v₂, _⟩, hv₂, rfl⟩, hEq⟩
    obtain ⟨q, hq, _⟩ := (D_V.ι₁_eq_ι₂_iff).mp hEq.symm
    exact Set.disjoint_left.mp hdL hv₁ ⟨q, hq.symm⟩
  let cV₁₃ := cVL.sumDisjoint cVR hdisjLR
  have hV₁₃bdy : Set.range cV₁₃.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary D_V.GluedManifold := by
    rw [D_V.boundary_gluedManifold enatTop_ne_zero, ← hV₁₂, ← hV₂₃]; ext z; constructor
    · rintro ⟨q₁ | q₃, rfl⟩
      · exact Or.inl ⟨cV₁₂.bdy (.inl q₁), ⟨⟨.inl q₁, rfl⟩, fun ⟨q₂, hq⟩ ↦ Set.disjoint_left.mp hdL (cV₁₂.splitSumLeft.bdy_mem_target q₁) ⟨q₂, hq⟩⟩, rfl⟩
      · exact Or.inr ⟨cV₂₃.bdy (.inr q₃), ⟨⟨.inr q₃, rfl⟩, fun ⟨q₂, hq⟩ ↦ Set.disjoint_left.mp hdR (cV₂₃.splitSumRight.bdy_mem_target q₃) ⟨q₂, hq⟩⟩, rfl⟩
    · rintro (⟨v₁, ⟨⟨q₁ | q₂, rfl⟩, hnot⟩, rfl⟩ | ⟨v₂, ⟨⟨q₂ | q₃, rfl⟩, hnot⟩, rfl⟩)
      · exact ⟨.inl q₁, rfl⟩
      · exact absurd ⟨q₂, rfl⟩ hnot
      · exact absurd ⟨q₂, rfl⟩ hnot
      · exact ⟨.inr q₃, rfl⟩
  have hga : ∀ q, g₁₂ (D_V.c₁.bdy q) = g₂₃ (D_V.c₂.bdy q) := fun q ↦ Subtype.ext (by
    change (g₁₂ (cV₁₂.bdy (.inr q))).1 = (g₂₃ (cV₂₃.bdy (.inl q))).1
    rw [← hag₂ q, ← hag₂' q, h₂, h₂'])
  let g₁₃ : D_V.GluedManifold → ↥A := D_V.liftMap g₁₂ g₂₃ hga
  have hg₁₃ : Continuous g₁₃ := D_V.continuous_liftMap g₁₂ g₂₃ hg₁₂ hg₂₃ hga
  refine ⟨D_V.GluedManifold, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g₁₃, hg₁₃, c₁, c₃, cV₁₃, h₁, h₃, hV₁₃bdy, fun q ↦ hag₁ q, fun q ↦ hag₃ q, ?_⟩
  rw [glued_split_eq c₁ c₃ cV₁₃ h1r h3r hV₁₃bdy s₁.f s₃.f (Subtype.val ∘ g₁₃) s₁.hf s₃.hf
    (continuous_subtype_val.comp hg₁₃) hag₁ hag₃]
  let D_L : GluingData (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)) s₁.M V₁₂ := ⟨c₁, cV₁₂.splitSumLeft, hcl₁, hclL₁₂⟩
  have hclVL : IsClosed (Set.range cVL.bdy) := (isCompact_range cVL.continuous_bdy).isClosed
  let D_13L := splitGluingFirst c₁ cV₁₃ hcl₁ (isCompact_range cV₁₃.splitSumLeft.continuous_bdy).isClosed
  let Φid := gluedIdDiffeo_right c₁ cV₁₃.splitSumLeft cVL hcl₁
    (isCompact_range cV₁₃.splitSumLeft.continuous_bdy).isClosed hclVL (fun _ ↦ rfl)
  let Φass := (gluedAssocDiffeo D_L D_V cV₁₂.disjoint_splitSum
    (isCompact_range (D_L.pushCollarRight D_V.c₁ _).continuous_bdy).isClosed hclVL).symm
  let Φ1 := Φid.trans Φass
  have hV₁₂sp : Set.range cV₁₂.splitSumLeft.bdy ∪ Set.range cV₁₂.splitSumRight.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V₁₂ := by
    rw [← hV₁₂]; ext v; constructor
    · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩); exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
    · rintro ⟨q | q, rfl⟩; exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
  have hV₂₃sp : Set.range cV₂₃.splitSumLeft.bdy ∪ Set.range cV₂₃.splitSumRight.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V₂₃ := by
    rw [← hV₂₃]; ext v; constructor
    · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩); exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
    · rintro ⟨q | q, rfl⟩; exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
  let D_LV := assocGluingLeft D_L D_V cV₁₂.disjoint_splitSum
    (isCompact_range (D_L.pushCollarRight D_V.c₁ (cV₁₂.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV₁₂.splitSumLeft))).continuous_bdy).isClosed
  have hLV_bdy : Set.range (D_LV.pushCollarRight cV₂₃.splitSumRight
      (cV₂₃.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV₂₃.splitSumLeft))).bdy =
      ((𝓡 d).prod (𝓡∂ 1)).boundary D_LV.GluedManifold :=
    range_pushCollarRight_bdy_eq D_LV cV₂₃.splitSumRight _
      (range_pushCollarRight_bdy_eq D_L D_V.c₁ (cV₁₂.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV₁₂.splitSumLeft)) h1r hV₁₂sp) hV₂₃sp
  have hV₁₃sp : Set.range cV₁₃.splitSumLeft.bdy ∪ Set.range cV₁₃.splitSumRight.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary D_V.GluedManifold := by
    rw [← hV₁₃bdy]; ext v; constructor
    · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩); exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
    · rintro ⟨q | q, rfl⟩; exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
  have hdisj13R : Disjoint cV₁₃.splitSumRight.target (Set.range D_13L.c₂.bdy) :=
    cV₁₃.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV₁₃.splitSumLeft)
  have h13L_bdy : Set.range (D_13L.pushCollarRight cV₁₃.splitSumRight hdisj13R).bdy =
      ((𝓡 d).prod (𝓡∂ 1)).boundary D_13L.GluedManifold :=
    range_pushCollarRight_bdy_eq D_13L cV₁₃.splitSumRight hdisj13R h1r hV₁₃sp
  have hstep1 : gluedClosedClass c₃ (D_13L.pushCollarRight cV₁₃.splitSumRight hdisj13R) h3r h13L_bdy
      s₃.f (D_13L.liftMap s₁.f (Subtype.val ∘ g₁₃) hag₁) s₃.hf
      (D_13L.continuous_liftMap s₁.f (Subtype.val ∘ g₁₃) s₁.hf (continuous_subtype_val.comp hg₁₃) hag₁) hag₃ =
    gluedClosedClass (D_LV.pushCollarRight cV₂₃.splitSumRight _) c₃ hLV_bdy h3r
      (D_LV.liftMap (D_L.liftMap s₁.f (Subtype.val ∘ g₁₂) hag₁) (Subtype.val ∘ g₂₃)
        (fun q ↦ by change (g₁₂ (D_V.c₁.bdy q)).1 = (g₂₃ (D_V.c₂.bdy q)).1; rw [hga]))
      s₃.f (D_LV.continuous_liftMap _ _ (D_L.continuous_liftMap _ _ s₁.hf (continuous_subtype_val.comp hg₁₂) _)
        (continuous_subtype_val.comp hg₂₃) _) s₃.hf (fun q ↦ (hag₃ q).symm) := by
    refine (gluedClosedClass_symm c₃ (D_13L.pushCollarRight cV₁₃.splitSumRight hdisj13R) h3r h13L_bdy
      s₃.f (D_13L.liftMap s₁.f (Subtype.val ∘ g₁₃) hag₁) s₃.hf
      (D_13L.continuous_liftMap s₁.f (Subtype.val ∘ g₁₃) s₁.hf (continuous_subtype_val.comp hg₁₃) hag₁) hag₃).trans ?_
    exact gluedClosedClass_reparam_left (Diffeomorph.refl _ _ _) Φ1
      (D_13L.pushCollarRight cV₁₃.splitSumRight hdisj13R) c₃ h13L_bdy h3r
      (D_LV.pushCollarRight cV₂₃.splitSumRight _) c₃ hLV_bdy h3r
      (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ s₃.f _ _ s₃.hf _ _
      (fun w ↦ Quotient.inductionOn' w fun
        | .inl _ => rfl
        | .inr u => Quotient.inductionOn' u fun | .inl _ => rfl | .inr _ => rfl)
  rw [hstep1]
  have hd_DV : Disjoint D_V.c₁.target (Set.range D_L.c₂.bdy) :=
    cV₁₂.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV₁₂.splitSumLeft)
  let D_23C : GluingData (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₃.M)) V₂₃ s₃.M := ⟨cV₂₃.splitSumRight, c₃, hclR₂₃, hcl₃⟩
  have hd_23L : Disjoint cV₂₃.splitSumLeft.target (Set.range D_23C.c₁.bdy) :=
    cV₂₃.disjoint_splitSum.mono_right (range_bdy_subset_target cV₂₃.splitSumRight)
  have hDL_bdy := range_pushCollarRight_bdy_eq D_L D_V.c₁ hd_DV h1r hV₁₂sp
  have h23C_bdy := range_pushCollarLeft_bdy_eq D_23C cV₂₃.splitSumLeft hd_23L hV₂₃sp h3r
  rw [glued_assoc_eq D_LV D_23C cV₂₃.disjoint_splitSum hDL_bdy hV₂₃sp h3r
    (D_L.liftMap s₁.f (Subtype.val ∘ g₁₂) hag₁) (Subtype.val ∘ g₂₃) s₃.f
    (D_L.continuous_liftMap _ _ s₁.hf (continuous_subtype_val.comp hg₁₂) _) (continuous_subtype_val.comp hg₂₃) s₃.hf
    (fun q ↦ by change (g₁₂ (D_V.c₁.bdy q)).1 = (g₂₃ (D_V.c₂.bdy q)).1; rw [hga]) (fun q ↦ (hag₃ q).symm)]
  refine (glued_add_glued_eq_glued (D_L.pushCollarRight D_V.c₁ hd_DV) c₂ (D_23C.pushCollarLeft cV₂₃.splitSumLeft hd_23L)
    hDL_bdy h2r h23C_bdy
    (D_L.liftMap s₁.f (Subtype.val ∘ g₁₂) hag₁) s₂.f (D_23C.liftMap (Subtype.val ∘ g₂₃) s₃.f (fun q ↦ (hag₃ q).symm))
    (D_L.continuous_liftMap _ _ s₁.hf (continuous_subtype_val.comp hg₁₂) _) s₂.hf
    (D_23C.continuous_liftMap _ _ (continuous_subtype_val.comp hg₂₃) s₃.hf _)
    (fun q ↦ (hag₂ q).symm) (fun q ↦ by rw [h₂, ← h₂']; exact hag₂' q)).symm.trans ?_
  have hfDL : Continuous (D_L.liftMap s₁.f (Subtype.val ∘ g₁₂) hag₁) :=
    D_L.continuous_liftMap _ _ s₁.hf (continuous_subtype_val.comp hg₁₂) _
  have hf23C : Continuous (D_23C.liftMap (Subtype.val ∘ g₂₃) s₃.f (fun q ↦ (hag₃ q).symm)) :=
    D_23C.continuous_liftMap _ _ (continuous_subtype_val.comp hg₂₃) s₃.hf _
  have hterm1 : gluedClosedClass (D_L.pushCollarRight D_V.c₁ hd_DV) c₂ hDL_bdy h2r
      (D_L.liftMap s₁.f (Subtype.val ∘ g₁₂) hag₁) s₂.f hfDL s₂.hf (fun q ↦ (hag₂ q).symm) = 0 :=
    (gluedClosedClass_symm (D_L.pushCollarRight D_V.c₁ hd_DV) c₂ hDL_bdy h2r
      (D_L.liftMap s₁.f (Subtype.val ∘ g₁₂) hag₁) s₂.f hfDL s₂.hf (fun q ↦ (hag₂ q).symm)).trans
      ((glued_split_eq c₁ c₂ cV₁₂ h1r h2r hV₁₂ s₁.f s₂.f (Subtype.val ∘ g₁₂) s₁.hf s₂.hf
        (continuous_subtype_val.comp hg₁₂) hag₁ hag₂).symm.trans hzero₁₂)
  have hterm2 : gluedClosedClass c₂ (D_23C.pushCollarLeft cV₂₃.splitSumLeft hd_23L) h2r h23C_bdy
      s₂.f (D_23C.liftMap (Subtype.val ∘ g₂₃) s₃.f (fun q ↦ (hag₃ q).symm)) s₂.hf hf23C (fun q ↦ by rw [h₂, ← h₂']; exact hag₂' q) = 0 := by
    rw [glued_collar_indep c₂ (D_23C.pushCollarLeft cV₂₃.splitSumLeft hd_23L) h2r h23C_bdy
      c₂' (D_23C.pushCollarLeft cV₂₃.splitSumLeft hd_23L) h2r' h23C_bdy (funext fun q ↦ (h₂ q).trans (h₂' q).symm) rfl
      s₂.f (D_23C.liftMap (Subtype.val ∘ g₂₃) s₃.f (fun q ↦ (hag₃ q).symm)) s₂.hf hf23C (fun q ↦ by rw [h₂, ← h₂']; exact hag₂' q)]
    let swapB := Diffeomorph.sumComm (I := 𝓡 d)
      (M := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₃.M)) (M' := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)) (n := ∞)
    let swapM := Diffeomorph.sumComm (I := (𝓡 d).prod (𝓡∂ 1)) (M := s₃.M) (M' := s₂.M) (n := ∞)
    let D_23S := splitGluingFirst c₃ (cV₂₃.preComp swapB) hcl₃
      (isCompact_range (cV₂₃.preComp swapB).splitSumLeft.continuous_bdy).isClosed
    have hV₂₃' : Set.range (cV₂₃.preComp swapB).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V₂₃ :=
      (range_preComp_bdy cV₂₃ swapB).trans hV₂₃
    have hV₂₃'sp : Set.range (cV₂₃.preComp swapB).splitSumLeft.bdy ∪
        Set.range (cV₂₃.preComp swapB).splitSumRight.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V₂₃ := by
      rw [← hV₂₃']; ext v; constructor
      · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩); exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
      · rintro ⟨q | q, rfl⟩; exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
    have hd_23SR : Disjoint (cV₂₃.preComp swapB).splitSumRight.target (Set.range D_23S.c₂.bdy) :=
      (cV₂₃.preComp swapB).disjoint_splitSum.symm.mono_right (range_bdy_subset_target (cV₂₃.preComp swapB).splitSumLeft)
    have h23S_bdy := range_pushCollarRight_bdy_eq D_23S (cV₂₃.preComp swapB).splitSumRight hd_23SR h3r hV₂₃'sp
    let Φ2 := (gluedSwapDiffeo D_23C).trans (gluedIdDiffeo_right c₃ cV₂₃.splitSumRight (cV₂₃.preComp swapB).splitSumLeft
      hcl₃ hclR₂₃ (isCompact_range (cV₂₃.preComp swapB).splitSumLeft.continuous_bdy).isClosed (fun _ ↦ rfl))
    have hf23S : Continuous (D_23S.liftMap s₃.f (Subtype.val ∘ g₂₃) hag₃) :=
      D_23S.continuous_liftMap s₃.f (Subtype.val ∘ g₂₃) s₃.hf (continuous_subtype_val.comp hg₂₃) hag₃
    refine (gluedClosedClass_symm c₂' (D_23C.pushCollarLeft cV₂₃.splitSumLeft hd_23L) h2r' h23C_bdy
      s₂.f (D_23C.liftMap (Subtype.val ∘ g₂₃) s₃.f (fun q ↦ (hag₃ q).symm)) s₂.hf hf23C _).trans ?_
    refine (gluedClosedClass_reparam_left (Diffeomorph.refl _ _ _) Φ2
      (D_23C.pushCollarLeft cV₂₃.splitSumLeft hd_23L) c₂' h23C_bdy h2r'
      (D_23S.pushCollarRight (cV₂₃.preComp swapB).splitSumRight hd_23SR) c₂' h23S_bdy h2r'
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (D_23C.liftMap (Subtype.val ∘ g₂₃) s₃.f (fun q ↦ (hag₃ q).symm))
      (D_23S.liftMap s₃.f (Subtype.val ∘ g₂₃) hag₃) s₂.f hf23C hf23S s₂.hf
      (fun q ↦ (hag₂' q).symm) (fun q ↦ (hag₂' q).symm)
      (fun w ↦ Quotient.inductionOn' w fun | .inl _ => rfl | .inr _ => rfl)).trans ?_
    refine (gluedClosedClass_symm (D_23S.pushCollarRight (cV₂₃.preComp swapB).splitSumRight hd_23SR) c₂'
      h23S_bdy h2r' (D_23S.liftMap s₃.f (Subtype.val ∘ g₂₃) hag₃) s₂.f hf23S s₂.hf (fun q ↦ (hag₂' q).symm)).trans ?_
    refine (glued_split_eq c₃ c₂' (cV₂₃.preComp swapB) h3r h2r' hV₂₃'
      s₃.f s₂.f (Subtype.val ∘ g₂₃) s₃.hf s₂.hf (continuous_subtype_val.comp hg₂₃) hag₃ hag₂').symm.trans ?_
    exact (gluedClosedClass_reparam_left swapB.symm swapM (c₃.sum c₂') (cV₂₃.preComp swapB)
      (range_sum_bdy_eq c₃ c₂' h3r h2r') hV₂₃' (c₂'.sum c₃) cV₂₃ (range_sum_bdy_eq c₂' c₃ h2r' h3r) hV₂₃
      (fun | .inl _ => rfl | .inr _ => rfl) (fun | .inl _ => rfl | .inr _ => rfl)
      (Sum.elim s₃.f s₂.f) (Sum.elim s₂.f s₃.f) (Subtype.val ∘ g₂₃)
      (s₃.hf.sumElim s₂.hf) (s₂.hf.sumElim s₃.hf) (continuous_subtype_val.comp hg₂₃)
      (fun | .inl q => hag₃ q | .inr q => hag₂' q) (fun | .inl q => hag₂' q | .inr q => hag₃ q)
      (fun | .inl _ => rfl | .inr _ => rfl)).trans hzero₂₃
  rw [hterm1, hterm2, zero_add]

theorem relBordantPos_sum {s₁ t₁ s₂ t₂ : RelSingularManifoldPos d X A}
    (h₁ : RelBordantPos s₁ t₁) (h₂ : RelBordantPos s₂ t₂) : RelBordantPos (s₁.sum s₂) (t₁.sum t₂) := by
  rcases h₁ with ⟨V₁, _, _, _, _, _, g₁, hg₁, c₁, d₁, cV₁, hc₁, hd₁, hV₁, ha₁, hb₁, hz₁⟩
  rcases h₂ with ⟨V₂, _, _, _, _, _, g₂, hg₂, c₂, d₂, cV₂, hc₂, hd₂, hV₂, ha₂, hb₂, hz₂⟩
  have h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M := by ext p; simp [hc₁]
  have h2r : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M := by ext p; simp [hc₂]
  have k1r : Set.range d₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary t₁.M := by ext p; simp [hd₁]
  have k2r : Set.range d₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary t₂.M := by ext p; simp [hd₂]
  let swB := diffeoSum4Swap (I := 𝓡 d)
    (A := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)) (B := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M))
    (C := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary t₁.M)) (D := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary t₂.M))
  let swM := diffeoSum4Swap (I := (𝓡 d).prod (𝓡∂ 1)) (A := s₁.M) (B := s₂.M) (C := t₁.M) (D := t₂.M)
  have hV12 : Set.range ((cV₁.sum cV₂).preComp swB).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (V₁ ⊕ V₂) :=
    (range_preComp_bdy (cV₁.sum cV₂) swB).trans (range_sum_bdy_eq cV₁ cV₂ hV₁ hV₂)
  refine relBordantPos_mk (Sum.elim g₁ g₂) (hg₁.sumElim hg₂) (c₁.sum c₂) (d₁.sum d₂) ((cV₁.sum cV₂).preComp swB)
    (range_sum_bdy_eq c₁ c₂ h1r h2r) (range_sum_bdy_eq d₁ d₂ k1r k2r) hV12
    (fun | .inl q => by change s₁.f (c₁.bdy q) = (g₁ (cV₁.bdy (.inl q))).1; exact ha₁ q
         | .inr q => by change s₂.f (c₂.bdy q) = (g₂ (cV₂.bdy (.inl q))).1; exact ha₂ q)
    (fun | .inl q => by change t₁.f (d₁.bdy q) = (g₁ (cV₁.bdy (.inr q))).1; exact hb₁ q
         | .inr q => by change t₂.f (d₂.bdy q) = (g₂ (cV₂.bdy (.inr q))).1; exact hb₂ q) ?_
  have hrepar := gluedClosedClass_reparam_left swB.symm swM ((c₁.sum c₂).sum (d₁.sum d₂)) ((cV₁.sum cV₂).preComp swB)
    (range_sum_bdy_eq _ _ (range_sum_bdy_eq c₁ c₂ h1r h2r) (range_sum_bdy_eq d₁ d₂ k1r k2r)) hV12
    ((c₁.sum d₁).sum (c₂.sum d₂)) (cV₁.sum cV₂)
    (range_sum_bdy_eq _ _ (range_sum_bdy_eq c₁ d₁ h1r k1r) (range_sum_bdy_eq c₂ d₂ h2r k2r))
    (range_sum_bdy_eq cV₁ cV₂ hV₁ hV₂)
    (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
    (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
    (Sum.elim (Sum.elim s₁.f s₂.f) (Sum.elim t₁.f t₂.f)) (Sum.elim (Sum.elim s₁.f t₁.f) (Sum.elim s₂.f t₂.f))
    (Sum.elim (Subtype.val ∘ g₁) (Subtype.val ∘ g₂))
    ((s₁.hf.sumElim s₂.hf).sumElim (t₁.hf.sumElim t₂.hf)) ((s₁.hf.sumElim t₁.hf).sumElim (s₂.hf.sumElim t₂.hf))
    ((continuous_subtype_val.comp hg₁).sumElim (continuous_subtype_val.comp hg₂))
    (fun | .inl (.inl q) => ha₁ q | .inl (.inr q) => ha₂ q | .inr (.inl q) => hb₁ q | .inr (.inr q) => hb₂ q)
    (fun | .inl (.inl q) => ha₁ q | .inl (.inr q) => hb₁ q | .inr (.inl q) => ha₂ q | .inr (.inr q) => hb₂ q)
    (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  have hconv : gluedClosedClass ((c₁.sum c₂).sum (d₁.sum d₂)) ((cV₁.sum cV₂).preComp swB)
      (range_sum_bdy_eq _ _ (range_sum_bdy_eq c₁ c₂ h1r h2r) (range_sum_bdy_eq d₁ d₂ k1r k2r)) hV12
      (Sum.elim (Sum.elim s₁.f s₂.f) (Sum.elim t₁.f t₂.f)) (Subtype.val ∘ Sum.elim g₁ g₂)
      ((s₁.hf.sumElim s₂.hf).sumElim (t₁.hf.sumElim t₂.hf)) (continuous_subtype_val.comp (hg₁.sumElim hg₂))
      (fun | .inl (.inl q) => ha₁ q | .inl (.inr q) => ha₂ q | .inr (.inl q) => hb₁ q | .inr (.inr q) => hb₂ q) =
    gluedClosedClass ((c₁.sum c₂).sum (d₁.sum d₂)) ((cV₁.sum cV₂).preComp swB)
      (range_sum_bdy_eq _ _ (range_sum_bdy_eq c₁ c₂ h1r h2r) (range_sum_bdy_eq d₁ d₂ k1r k2r)) hV12
      (Sum.elim (Sum.elim s₁.f s₂.f) (Sum.elim t₁.f t₂.f)) (Sum.elim (Subtype.val ∘ g₁) (Subtype.val ∘ g₂))
      ((s₁.hf.sumElim s₂.hf).sumElim (t₁.hf.sumElim t₂.hf))
      ((continuous_subtype_val.comp hg₁).sumElim (continuous_subtype_val.comp hg₂))
      (fun | .inl (.inl q) => ha₁ q | .inl (.inr q) => ha₂ q | .inr (.inl q) => hb₁ q | .inr (.inr q) => hb₂ q) :=
    gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun
      | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
  rw [hconv, hrepar,
    gluedClosedClass_sum (c₁.sum d₁) cV₁ (range_sum_bdy_eq c₁ d₁ h1r k1r) hV₁
      (c₂.sum d₂) cV₂ (range_sum_bdy_eq c₂ d₂ h2r k2r) hV₂
      (range_sum_bdy_eq _ _ (range_sum_bdy_eq c₁ d₁ h1r k1r) (range_sum_bdy_eq c₂ d₂ h2r k2r))
      (range_sum_bdy_eq cV₁ cV₂ hV₁ hV₂)
      (Sum.elim s₁.f t₁.f) (Subtype.val ∘ g₁) (s₁.hf.sumElim t₁.hf) (continuous_subtype_val.comp hg₁)
      (fun | .inl q => ha₁ q | .inr q => hb₁ q)
      (Sum.elim s₂.f t₂.f) (Subtype.val ∘ g₂) (s₂.hf.sumElim t₂.hf) (continuous_subtype_val.comp hg₂)
      (fun | .inl q => ha₂ q | .inr q => hb₂ q),
    hz₁, hz₂, zero_add]

end RelBordantPosProps

end SymmetryPhysics.Topology.GeometricBordism
