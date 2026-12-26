/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomIsomorphism

/-!
# Canonical Orientation of Complex Vector Bundles and Complex Projective Space

This module provides:
1. **Canonical integral orientation on complex vector bundles** (`complexBundleOrientation`):
   every rank-`r` complex vector bundle `E → B` carries a canonical orientation with `+1`
   transition signs on every complex trivialization (via `glComplex_action_intComplexStdThomClass`),
   yielding the complex Euler class `complexEulerClassGen` / `complexEulerClass` and its naturality
   under fiberwise `ℂ`-linear isomorphisms (`complexEulerClassGen_pullback`).
2. **Complex projective space `ComplexProjSpace r`** (`ℂℙ^{r-1}`) as the quotient of
   `(Fin r → ℂ) \ {0}` by `ℂˣ`, with openness of the quotient map (`isOpenMap_complexProjMk`)
   and compactness (`instCompactSpaceComplexProjSpace`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Canonical Orientation and Euler Class of Complex Vector Bundles -/

/-- Homeomorphism `F ≃ₜ (Fin (2 * r) → ℝ)` induced by `eF : F ≃L[ℂ] (Fin r → ℂ)`. -/
def complexFiberHomeo {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {r : ℕ}
    (eF : F ≃L[ℂ] (Fin r → ℂ)) : F ≃ₜ (Fin (2 * r) → ℝ) :=
  eF.toHomeomorph.trans (complexHomeoReal2 r)

lemma complexFiberHomeo_nonzero {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {r : ℕ}
    (eF : F ≃L[ℂ] (Fin r → ℂ)) (v : F) : v ≠ 0 ↔ complexFiberHomeo eF v ≠ 0 :=
  (eF.map_ne_zero_iff).symm.trans (complexHomeoReal2_nz r (eF v))

/-- Every `ℂ`-linear equivalence `g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)` fixes `intComplexStdThomClass r`. -/
lemma complexLinearEquiv_action_intComplexStdThomClass {r : ℕ}
    (g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) :
    intTopRelCohomologyMap (A := complexNonzero r) (B := complexNonzero r)
      ⟨g, g.toLinearMap.continuous_of_finiteDimensional⟩
      (fun _ hv => g.map_ne_zero_iff.mpr hv) (2 * r) (intComplexStdThomClass r) =
      intComplexStdThomClass r := by
  let M : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix' g.toLinearMap
  let N : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix' g.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hdet : M.det ≠ 0 := by
    intro h0; have h1 := congrArg Matrix.det hMN; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hact := glComplex_action_intComplexStdThomClass M hdet
  have heq : ∀ v : Fin r → ℂ, M.mulVec v = g v := fun v =>
    congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' g.toLinearMap)) v
  have hsame : intTopRelCohomologyMap (A := complexNonzero r) (B := complexNonzero r)
      ⟨g, g.toLinearMap.continuous_of_finiteDimensional⟩ (fun v hv => g.map_ne_zero_iff.mpr hv) (2 * r)
      (intComplexStdThomClass r) =
      intTopRelCohomologyMap (A := complexNonzero r) (B := complexNonzero r)
        (complexMatMulVecCont M) (complexMatMulVec_mapsTo hdet) (2 * r) (intComplexStdThomClass r) :=
    Quotient.inductionOn' (intComplexStdThomClass r) fun α =>
      congrArg (intRelCohomologyMk _ _ (2 * r)) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of (Fin r → ℂ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => (heq _).symm))))
  exact hsame.trans hact

private lemma intTopRelCohomologyMap_comp_eq_c {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

/-- Pulling back `intStdThomClass (2 * r)` via `complexFiberHomeo eF ∘ φ` equals pulling back
`intComplexStdThomClass r` via `eF ∘ φ`. -/
lemma complexFiberHomeo_pullback_eq {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) {A : Set X} (φ : C(X, F)) (hφ : Set.MapsTo φ A {v | v ≠ 0}) :
    intTopRelCohomologyMap (A := A) (B := finNonzero (2 * r))
      ⟨fun x => complexFiberHomeo eF (φ x), (complexFiberHomeo eF).continuous.comp φ.continuous⟩
      (fun _ hx => (complexFiberHomeo_nonzero eF (φ _)).mp (hφ hx)) (2 * r) (intStdThomClass (2 * r)) =
    intTopRelCohomologyMap (A := A) (B := complexNonzero r)
      ⟨fun x => eF (φ x), eF.continuous.comp φ.continuous⟩
      (fun _ hx => eF.map_ne_zero_iff.mpr (hφ hx)) (2 * r) (intComplexStdThomClass r) :=
  (intTopRelCohomologyMap_comp_eq_c (A := A) (B := complexNonzero r) (C := finNonzero (2 * r))
    (f := ⟨fun x => eF (φ x), eF.continuous.comp φ.continuous⟩)
    (g := ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
    (hf := fun _ hx => eF.map_ne_zero_iff.mpr (hφ hx))
    (hg := fun v hv => (complexHomeoReal2_nz r v).mp hv) (fun _ => rfl) (2 * r) (intStdThomClass (2 * r))).symm

/-- Canonical integral orientation on any rank-`r` complex vector bundle `E → B`. -/
def complexBundleOrientation {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    BundleOrientation E (complexFiberHomeo eF) (complexFiberHomeo_nonzero eF) where
  ori b :=
    let t := trivializationAt F E b
    let hb := mem_baseSet_trivializationAt F E b
    intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero (2 * r))
      ⟨fun v => complexFiberHomeo eF (t (Bundle.TotalSpace.mk' F b v)).2,
        (complexFiberHomeo eF).continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
          (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact hb))⟩
      (fun v hv => by
        change complexFiberHomeo eF (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0
        rw [← complexFiberHomeo_nonzero eF, ← t.linearEquivAt_apply (R := ℂ) b hb v]
        exact (t.linearEquivAt ℂ b hb).map_ne_zero_iff.mpr hv) (2 * r) (intStdThomClass (2 * r))
  local_compat b₀ := by
    let t₀ := trivializationAt F E b₀
    refine ⟨t₀, inferInstance, 1, mem_baseSet_trivializationAt F E b₀, Or.inl rfl, fun b hb => ?_⟩
    rw [one_zsmul]
    let t := trivializationAt F E b
    have htb : b ∈ t.baseSet := mem_baseSet_trivializationAt F E b
    let φ : C(E b, F) := ⟨fun v => (t (Bundle.TotalSpace.mk' F b v)).2,
      (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact htb)⟩
    let φ₀ : C(E b, F) := ⟨fun v => (t₀ (Bundle.TotalSpace.mk' F b v)).2,
      (continuous_snd.comp_continuousOn t₀.continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t₀.mem_source]; exact hb)⟩
    have hφ : Set.MapsTo φ {v | v ≠ 0} {v | v ≠ 0} := fun v hv => by
      change (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0; rw [← t.linearEquivAt_apply (R := ℂ) b htb v]
      exact (t.linearEquivAt ℂ b htb).map_ne_zero_iff.mpr hv
    have hφ₀ : Set.MapsTo φ₀ {v | v ≠ 0} {v | v ≠ 0} := fun v hv => by
      change (t₀ (Bundle.TotalSpace.mk' F b v)).2 ≠ 0; rw [← t₀.linearEquivAt_apply (R := ℂ) b hb v]
      exact (t₀.linearEquivAt ℂ b hb).map_ne_zero_iff.mpr hv
    have hL := complexFiberHomeo_pullback_eq eF φ hφ
    have hR := complexFiberHomeo_pullback_eq eF φ₀ hφ₀
    let g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
      eF.toLinearEquiv.symm.trans ((t₀.linearEquivAt ℂ b hb).symm.trans ((t.linearEquivAt ℂ b htb).trans eF.toLinearEquiv))
    have hcomp : ∀ v : E b, g (eF (φ₀ v)) = eF (φ v) := fun v => by
      simp only [g, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
      change eF ((t.linearEquivAt ℂ b htb) ((t₀.linearEquivAt ℂ b hb).symm (eF.symm (eF (φ₀ v))))) = eF (φ v)
      rw [eF.symm_apply_apply]
      change eF ((t.linearEquivAt ℂ b htb) ((t₀.linearEquivAt ℂ b hb).symm (t₀ (Bundle.TotalSpace.mk' F b v)).2)) =
        eF (t (Bundle.TotalSpace.mk' F b v)).2
      rw [← t₀.linearEquivAt_apply (R := ℂ) b hb v, LinearEquiv.symm_apply_apply, t.linearEquivAt_apply (R := ℂ) b htb v]
    have hact := complexLinearEquiv_action_intComplexStdThomClass g
    change intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero (2 * r))
      ⟨fun v => complexFiberHomeo eF (φ v), _⟩ _ (2 * r) (intStdThomClass (2 * r)) =
      intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero (2 * r))
        ⟨fun v => complexFiberHomeo eF (φ₀ v), _⟩ _ (2 * r) (intStdThomClass (2 * r))
    rw [hL, hR]
    exact (intTopRelCohomologyMap_comp_eq_c (A := {v | v ≠ 0}) (B := complexNonzero r) (C := complexNonzero r)
      (f := ⟨fun v => eF (φ₀ v), eF.continuous.comp φ₀.continuous⟩)
      (g := ⟨g, g.toLinearMap.continuous_of_finiteDimensional⟩)
      (h := ⟨fun v => eF (φ v), eF.continuous.comp φ.continuous⟩)
      (hf := fun _ hv => eF.map_ne_zero_iff.mpr (hφ₀ hv))
      (hg := fun _ hv => g.map_ne_zero_iff.mpr hv)
      (hh := fun _ hv => eF.map_ne_zero_iff.mpr (hφ hv)) hcomp (2 * r) (intComplexStdThomClass r)).symm.trans
      (congrArg (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := complexNonzero r)
        ⟨fun v => eF (φ₀ v), eF.continuous.comp φ₀.continuous⟩ (fun _ hv => eF.map_ne_zero_iff.mpr (hφ₀ hv)) (2 * r)) hact)

/-- On any complex trivialization `t`, the canonical orientation matches `+1` times the
pullback of `intComplexStdThomClass r`. -/
lemma complexBundleOrientation_ori_eq_of_triv {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [t.IsLinear ℂ] (b : B) (hb : b ∈ t.baseSet) :
    (complexBundleOrientation E eF).ori b =
      intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := complexNonzero r)
        ⟨fun v => eF (t (Bundle.TotalSpace.mk' F b v)).2,
          eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
            (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact hb))⟩
        (fun v hv => by
          change eF (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0
          rw [← t.linearEquivAt_apply (R := ℂ) b hb v]
          exact eF.map_ne_zero_iff.mpr ((t.linearEquivAt ℂ b hb).map_ne_zero_iff.mpr hv))
        (2 * r) (intComplexStdThomClass r) := by
  let t₀ := trivializationAt F E b
  have hb₀ : b ∈ t₀.baseSet := mem_baseSet_trivializationAt F E b
  let φ₀ : C(E b, F) := ⟨fun v => (t₀ (Bundle.TotalSpace.mk' F b v)).2,
    (continuous_snd.comp_continuousOn t₀.continuousOn_toFun).comp_continuous
      (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t₀.mem_source]; exact hb₀)⟩
  let φ : C(E b, F) := ⟨fun v => (t (Bundle.TotalSpace.mk' F b v)).2,
    (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
      (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact hb)⟩
  have hφ₀ : Set.MapsTo φ₀ {v | v ≠ 0} {v | v ≠ 0} := fun v hv => by
    change (t₀ (Bundle.TotalSpace.mk' F b v)).2 ≠ 0; rw [← t₀.linearEquivAt_apply (R := ℂ) b hb₀ v]
    exact (t₀.linearEquivAt ℂ b hb₀).map_ne_zero_iff.mpr hv
  have hφ : Set.MapsTo φ {v | v ≠ 0} {v | v ≠ 0} := fun v hv => by
    change (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0; rw [← t.linearEquivAt_apply (R := ℂ) b hb v]
    exact (t.linearEquivAt ℂ b hb).map_ne_zero_iff.mpr hv
  have hL := complexFiberHomeo_pullback_eq eF φ₀ hφ₀
  let g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
    eF.toLinearEquiv.symm.trans ((t.linearEquivAt ℂ b hb).symm.trans ((t₀.linearEquivAt ℂ b hb₀).trans eF.toLinearEquiv))
  have hcomp : ∀ v : E b, g (eF (φ v)) = eF (φ₀ v) := fun v => by
    simp only [g, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    change eF ((t₀.linearEquivAt ℂ b hb₀) ((t.linearEquivAt ℂ b hb).symm (eF.symm (eF (φ v))))) = eF (φ₀ v)
    rw [eF.symm_apply_apply]
    change eF ((t₀.linearEquivAt ℂ b hb₀) ((t.linearEquivAt ℂ b hb).symm (t (Bundle.TotalSpace.mk' F b v)).2)) =
      eF (t₀ (Bundle.TotalSpace.mk' F b v)).2
    rw [← t.linearEquivAt_apply (R := ℂ) b hb v, LinearEquiv.symm_apply_apply, t₀.linearEquivAt_apply (R := ℂ) b hb₀ v]
  change intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero (2 * r))
    ⟨fun v => complexFiberHomeo eF (φ₀ v), _⟩ _ (2 * r) (intStdThomClass (2 * r)) = _
  rw [hL]
  exact (intTopRelCohomologyMap_comp_eq_c (A := {v | v ≠ 0}) (B := complexNonzero r) (C := complexNonzero r)
    (f := ⟨fun v => eF (φ v), eF.continuous.comp φ.continuous⟩)
    (g := ⟨g, g.toLinearMap.continuous_of_finiteDimensional⟩)
    (h := ⟨fun v => eF (φ₀ v), eF.continuous.comp φ₀.continuous⟩)
    (hf := fun _ hv => eF.map_ne_zero_iff.mpr (hφ hv))
    (hg := fun _ hv => g.map_ne_zero_iff.mpr hv)
    (hh := fun _ hv => eF.map_ne_zero_iff.mpr (hφ₀ hv)) hcomp (2 * r) (intComplexStdThomClass r)).symm.trans
    (congrArg (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := complexNonzero r)
      ⟨fun v => eF (φ v), eF.continuous.comp φ.continuous⟩ (fun _ hv => eF.map_ne_zero_iff.mpr (hφ hv)) (2 * r))
      (complexLinearEquiv_action_intComplexStdThomClass g))

/-- Any fiberwise `ℂ`-linear equivalence automatically preserves canonical complex orientations. -/
lemma complexBundleOrientation_pullback_ori {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [FiberBundle F' E'] [VectorBundle ℂ F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (eF' : F' ≃L[ℂ] (Fin r → ℂ))
    {b' : B'} {b : B} (ψ : E' b' ≃ₗ[ℂ] E b) (hψ_cont : Continuous ψ) :
    intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := {v | v ≠ 0}) ⟨ψ, hψ_cont⟩
      (fun _ hv => ψ.map_ne_zero_iff.mpr hv) (2 * r) ((complexBundleOrientation E eF).ori b) =
      (complexBundleOrientation E' eF').ori b' := by
  let t := trivializationAt F E b; have hb := mem_baseSet_trivializationAt F E b
  let t' := trivializationAt F' E' b'; have hb' := mem_baseSet_trivializationAt F' E' b'
  rw [complexBundleOrientation_ori_eq_of_triv eF t b hb, complexBundleOrientation_ori_eq_of_triv eF' t' b' hb']
  let g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
    eF'.toLinearEquiv.symm.trans ((t'.linearEquivAt ℂ b' hb').symm.trans (ψ.trans ((t.linearEquivAt ℂ b hb).trans eF.toLinearEquiv)))
  have hcomp : ∀ v : E' b', g (eF' (t' (Bundle.TotalSpace.mk' F' b' v)).2) = eF (t (Bundle.TotalSpace.mk' F b (ψ v))).2 := fun v => by
    simp only [g, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    change eF ((t.linearEquivAt ℂ b hb) (ψ ((t'.linearEquivAt ℂ b' hb').symm (eF'.symm (eF' (t' (Bundle.TotalSpace.mk' F' b' v)).2))))) = _
    rw [eF'.symm_apply_apply, ← t'.linearEquivAt_apply (R := ℂ) b' hb' v, LinearEquiv.symm_apply_apply, t.linearEquivAt_apply (R := ℂ) b hb]
  let hMap : C(E' b', Fin r → ℂ) :=
    ⟨fun v => eF (t (Bundle.TotalSpace.mk' F b (ψ v))).2,
      eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
        ((FiberBundle.continuous_totalSpaceMk F E b).comp hψ_cont) (fun _ => by rw [t.mem_source]; exact hb))⟩
  have hhMap : Set.MapsTo hMap {v | v ≠ 0} (complexNonzero r) := fun v hv => by
    change eF (t (Bundle.TotalSpace.mk' F b (ψ v))).2 ≠ 0
    rw [← t.linearEquivAt_apply (R := ℂ) b hb]
    exact eF.map_ne_zero_iff.mpr ((t.linearEquivAt ℂ b hb).map_ne_zero_iff.mpr (ψ.map_ne_zero_iff.mpr hv))
  let f' : C(E' b', Fin r → ℂ) :=
    ⟨fun v => eF' (t' (Bundle.TotalSpace.mk' F' b' v)).2,
      eF'.continuous.comp ((continuous_snd.comp_continuousOn t'.continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk F' E' b') (fun _ => by rw [t'.mem_source]; exact hb'))⟩
  have hf' : Set.MapsTo f' {v | v ≠ 0} (complexNonzero r) := fun v hv => by
    change eF' (t' (Bundle.TotalSpace.mk' F' b' v)).2 ≠ 0
    rw [← t'.linearEquivAt_apply (R := ℂ) b' hb' v]
    exact eF'.map_ne_zero_iff.mpr ((t'.linearEquivAt ℂ b' hb').map_ne_zero_iff.mpr hv)
  refine (intTopRelCohomologyMap_comp_eq_c (A := {v | v ≠ 0}) (B := {v | v ≠ 0}) (C := complexNonzero r)
    (h := hMap) (hh := hhMap) (fun _ => rfl) (2 * r) (intComplexStdThomClass r)).trans ?_
  exact (intTopRelCohomologyMap_comp_eq_c (A := {v | v ≠ 0}) (B := complexNonzero r) (C := complexNonzero r)
    (f := f') (g := ⟨g, g.toLinearMap.continuous_of_finiteDimensional⟩)
    (h := hMap) (hf := hf') (hg := fun _ hv => g.map_ne_zero_iff.mpr hv) (hh := hhMap) hcomp (2 * r)
    (intComplexStdThomClass r)).symm.trans
    (congrArg (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := complexNonzero r) f' hf' (2 * r))
      (complexLinearEquiv_action_intComplexStdThomClass g))

/-- The integral Euler class of a rank-`r` complex vector bundle `E → B` in `H^{2r}(B; ℤ)`. -/
def complexEulerClassGen {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) : IntTopCohomology B (2 * r) :=
  eulerClassGen (complexBundleOrientation E eF)

/-- Complex Euler class specialized to `F = EuclideanSpace ℂ (Fin r)`. -/
def complexEulerClass {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℂ (Fin r)) E] : IntTopCohomology B (2 * r) :=
  complexEulerClassGen E (EuclideanSpace.equiv (Fin r) ℂ).toContinuousLinearEquiv

/-- Naturality of the complex Euler class under fiberwise `ℂ`-linear bundle isomorphisms. -/
theorem complexEulerClassGen_pullback {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [FiberBundle F' E'] [VectorBundle ℂ F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (eF' : F' ≃L[ℂ] (Fin r → ℂ))
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' ≃ₗ[ℂ] E (f b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v)) :
    intTopCohomologyMap f (2 * r) (complexEulerClassGen E eF) = complexEulerClassGen E' eF' := by
  have hψ_cont : ∀ b', Continuous (ψ b') := fun b' => by
    let t := trivializationAt F E (f b'); have hb := mem_baseSet_trivializationAt F E (f b')
    have hcomp : Continuous (fun v : E' b' => (t (φ (Bundle.TotalSpace.mk' F' b' v))).2) :=
      (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
        (φ.continuous.comp (FiberBundle.continuous_totalSpaceMk F' E' b'))
        (fun v => by rw [t.mem_source, hφ_eq]; exact hb)
    have hinv := (t.continuousLinearEquivAt ℂ (f b') hb).symm.continuous.comp hcomp
    refine hinv.congr fun v => ?_
    change (t.linearEquivAt ℂ (f b') hb).symm (t (φ (Bundle.TotalSpace.mk' F' b' v))).2 = ψ b' v
    rw [hφ_eq, ← t.linearEquivAt_apply (R := ℂ) (f b') hb, LinearEquiv.symm_apply_apply]
  exact eulerClassGen_pullback (complexBundleOrientation E eF) (complexBundleOrientation E' eF') f φ
    (fun ⟨b', v⟩ hv => by change (φ (Bundle.TotalSpace.mk' F' b' v)).2 ≠ 0; rw [hφ_eq]; exact (ψ b').map_ne_zero_iff.mpr hv)
    (fun b' => by change φ (Bundle.TotalSpace.mk' F' b' 0) = Bundle.TotalSpace.mk' F (f b') 0; rw [hφ_eq, map_zero])
    (fun b' => ⟨ψ b', hψ_cont b'⟩) hφ_eq (fun b' _ hv => (ψ b').map_ne_zero_iff.mpr hv)
    (fun b' => complexBundleOrientation_pullback_ori eF eF' (ψ b') (hψ_cont b'))

/-! ### 2. Complex Projective Space `ComplexProjSpace r` and Compactness -/

/-- Equivalence relation on `(Fin r → ℂ) \ {0}` identifying nonzero complex scalar multiples. -/
def complexProjSetoid (r : ℕ) : Setoid {v : Fin r → ℂ // v ≠ 0} where
  r v w := ∃ c : ℂˣ, c • v.1 = w.1
  iseqv :=
    ⟨fun _ => ⟨1, one_smul _ _⟩,
     fun ⟨c, h⟩ => ⟨c⁻¹, by rw [← h, inv_smul_smul]⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [mul_smul, h₁, h₂]⟩⟩

/-- Complex projective space `ℂℙ^{r-1}` as the quotient of `(Fin r → ℂ) \ {0}` by `ℂˣ`. -/
def ComplexProjSpace (r : ℕ) : Type := Quotient (complexProjSetoid r)

instance instTopologicalSpaceComplexProjSpace (r : ℕ) : TopologicalSpace (ComplexProjSpace r) :=
  inferInstanceAs (TopologicalSpace (Quotient (complexProjSetoid r)))

/-- Quotient projection `(v : Fin r → ℂ) (hv : v ≠ 0) ↦ [v] ∈ ℂℙ^{r-1}`. -/
def complexProjMk {r : ℕ} (v : Fin r → ℂ) (hv : v ≠ 0) : ComplexProjSpace r :=
  Quotient.mk (complexProjSetoid r) ⟨v, hv⟩

lemma complexProjMk_smul {r : ℕ} (c : ℂˣ) (v : Fin r → ℂ) (hv : v ≠ 0) :
    complexProjMk (c • v) (smul_ne_zero c.ne_zero hv) = complexProjMk v hv :=
  Quotient.sound ⟨c⁻¹, inv_smul_smul c v⟩

/-- The quotient map `(Fin r → ℂ) \ {0} → ℂℙ^{r-1}` is an open map. -/
lemma isOpenMap_complexProjMk (r : ℕ) : IsOpenMap (Quotient.mk (complexProjSetoid r)) := by
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen ((Quotient.mk (complexProjSetoid r)) ⁻¹' ((Quotient.mk (complexProjSetoid r)) '' U))
  have hpre : (Quotient.mk (complexProjSetoid r)) ⁻¹' ((Quotient.mk (complexProjSetoid r)) '' U) =
      ⋃ c : ℂˣ, (fun x : {v : Fin r → ℂ // v ≠ 0} => ⟨c • x.1, smul_ne_zero c.ne_zero x.2⟩) ⁻¹' U := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩; rcases Quotient.exact hxy with ⟨c, hc⟩
      have hsub : (⟨c⁻¹ • x.1, smul_ne_zero c⁻¹.ne_zero x.2⟩ : {v : Fin r → ℂ // v ≠ 0}) = y :=
        Subtype.ext (by change c⁻¹ • x.1 = y.1; rw [← hc, inv_smul_smul])
      exact ⟨c⁻¹, hsub.symm ▸ hy⟩
    · rintro ⟨c, hx⟩
      exact ⟨⟨c • x.1, smul_ne_zero c.ne_zero x.2⟩, hx, Quotient.sound ⟨c⁻¹, inv_smul_smul c x.1⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun c => hU.preimage ((continuous_const.smul continuous_subtype_val).subtype_mk _)

/-- Every complex projective space `ℂℙ^{r-1}` is compact. -/
instance instCompactSpaceComplexProjSpace (r : ℕ) : CompactSpace (ComplexProjSpace r) := by
  cases r with
  | zero =>
    have : IsEmpty (ComplexProjSpace 0) := ⟨fun x => Quotient.inductionOn' x fun v => v.2 (funext fun i => i.elim0)⟩
    infer_instance
  | succ m =>
    let K : Set (Fin (m + 1) → ℂ) := (⋂ i : Fin (m + 1), {w | ‖w i‖ ≤ 1}) ∩ (⋃ i : Fin (m + 1), {w | ‖w i‖ = 1})
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (m + 1) => Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    have hK_sub : K ⊆ Set.pi Set.univ fun _ : Fin (m + 1) => Metric.closedBall (0 : ℂ) 1 :=
      fun w hw i _ => by simpa [Metric.mem_closedBall, dist_zero_right] using Set.mem_iInter.mp hw.1 i
    have hK_closed : IsClosed K :=
      (isClosed_iInter fun i => isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const).inter
        (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const)
    have hK_compact : IsCompact K := hbox.of_isClosed_subset hK_closed hK_sub
    have hK_nz : ∀ w : K, w.1 ≠ 0 := fun ⟨w, hw⟩ h0 => by
      rcases Set.mem_iUnion.mp hw.2 with ⟨i, hi⟩
      change ‖w i‖ = 1 at hi
      rw [show w = 0 from h0] at hi; simp at hi
    let f : K → ComplexProjSpace (m + 1) := fun w => complexProjMk w.1 (hK_nz w)
    have hf_cont : Continuous f :=
      continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
    have hf_surj : Function.Surjective f := fun x => Quotient.inductionOn' x fun ⟨v, hv⟩ => by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) => ‖v i‖) Finset.univ_nonempty
      have hv0 : v i₀ ≠ 0 := fun h0 => hv (funext fun j => norm_eq_zero.mp (le_antisymm
        (le_trans (hi₀ j (Finset.mem_univ j)) (by rw [h0, norm_zero])) (norm_nonneg _)))
      let c : ℂˣ := Units.mk0 (v i₀)⁻¹ (inv_ne_zero hv0)
      have hwK : c • v ∈ K := by
        refine ⟨Set.mem_iInter.mpr fun j => ?_, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
        · change ‖(v i₀)⁻¹ * v j‖ ≤ 1
          rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hv0), mul_one]
          exact hi₀ j (Finset.mem_univ j)
        · change ‖(v i₀)⁻¹ * v i₀‖ = 1; rw [inv_mul_cancel₀ hv0, norm_one]
      exact ⟨⟨c • v, hwK⟩, complexProjMk_smul c v hv⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    exact ⟨by rw [← Set.range_eq_univ.mpr hf_surj]; exact isCompact_range hf_cont⟩

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
