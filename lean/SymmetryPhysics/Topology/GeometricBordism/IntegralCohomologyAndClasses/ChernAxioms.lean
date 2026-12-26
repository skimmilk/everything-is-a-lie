/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ChernClasses

/-!
# Whitney Sum Formula for Integral Chern Classes

Proves the Whitney sum formula `chernClassGen_whitney_sum` for integral Chern classes over compact
bases via Grothendieck's projective bundle construction:
1. `intTopPair_lift_of_restrict_zero` and `intRelToAbs_cpOpenV0_inj`: topological pair exactness
   helpers and injectivity of `H^{2(n+1)}(ℂℙ^{n+1}, V_0; ℤ) → H^{2(n+1)}(ℂℙ^{n+1}; ℤ)`.
2. `projBundleClass_pullback_inj`: naturality of `projBundleClass` under fiberwise injective
   `ℂ`-linear bundle maps.
3. `projBundleProd_lift_of_inl_zero`: lifting classes on `ℙ(E₁ ⊕ E₂)` that vanish on `ℙ(E₁)` to
   relative classes modulo the open neighborhood `U₁ = {[v₁, v₂] | v₁ ≠ 0}`.
4. `chernClassGen_whitney_sum`: `c_k(E₁ ⊕ E₂) = ∑_{j=0}^k c_j(E₁) ⌣ c_{k-j}(E₂)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Topological Pair Helpers and Total-Space Continuity -/

lemma intTopCohomologyMap_comp_eq_ca {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

lemma intTopRelCohomologyMap_comp_eq_ca {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

lemma intRelToAbs_natural_top_ca {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) (u : IntTopRelCohomology Y B k) :
    intTopCohomologyMap f k (intRelToAbs (topSSet Y) (subspaceSubcomplex Y B) k u) =
      intRelToAbs (topSSet X) (subspaceSubcomplex X A) k (intTopRelCohomologyMap f hf k u) :=
  Quotient.inductionOn' u fun _ => rfl

lemma continuous_to_totalSpace_vb {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {g : X → Bundle.TotalSpace F E} (hproj : Continuous fun x => (g x).1)
    (hloc : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, (g x).1 ∈ (trivializationAt F E (g x₀).1).baseSet) ∧
      ContinuousOn (fun x => ((trivializationAt F E (g x₀).1) (g x)).2) U) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases hloc x₀ with ⟨U, hU, hx₀, hmem, hfib⟩
  let t := trivializationAt F E (g x₀).1
  have hcomp : ContinuousOn (fun x => t.invFun ((g x).1, (t (g x)).2)) U :=
    t.continuousOn_invFun.comp (hproj.continuousOn.prodMk hfib) (fun x hx => t.mem_target.mpr (hmem x hx))
  have hcongr : ContinuousOn g U := hcomp.congr fun x hx => by
    have hsrc : g x ∈ t.source := t.mem_source.mpr (hmem x hx)
    have hpair : ((g x).1, (t (g x)).2) = t (g x) := Prod.ext (t.coe_fst hsrc).symm rfl
    dsimp only; rw [hpair]; exact (t.left_inv hsrc).symm
  exact hcongr.continuousAt (hU.mem_nhds hx₀)

def caSubspaceTopIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm
        ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
          ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => by ext ⟨σ, _⟩; exact ((TopCat.of ↥A).toSSetObjEquiv _).injective (by ext _; rfl) }
  inv :=
    { app := fun m => TypeCat.ofHom fun σ =>
        ⟨(topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))).app m σ,
          by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m σ) t).2⟩
      naturality := fun _ _ _ => by ext σ; exact Subtype.ext (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; rfl)) }
  hom_inv_id := by ext m ⟨σ, hσ⟩; exact Subtype.ext (((TopCat.of X).toSSetObjEquiv m).injective (by ext t; rfl))
  inv_hom_id := by ext m σ; exact ((TopCat.of ↥A).toSSetObjEquiv m).injective (by ext t; rfl)

lemma intTopPair_lift_of_restrict_zero {X : Type} [TopologicalSpace X] (U : Set X) (k : ℕ)
    (x : IntTopCohomology X k)
    (hx : intTopCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) k x = 0) :
    ∃ u : IntTopRelCohomology X U k, intRelToAbs (topSSet X) (subspaceSubcomplex X U) k u = x := by
  have hmem : x ∈ LinearMap.ker (intCohomologyMap (subspaceSubcomplex X U).ι k) := by
    rw [LinearMap.mem_ker]
    have hcomp : intCohomologyMap (caSubspaceTopIso X U).inv k (intCohomologyMap (subspaceSubcomplex X U).ι k x) =
        intTopCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) k x :=
      Quotient.inductionOn' x fun _ => rfl
    have hcancel : intCohomologyMap (caSubspaceTopIso X U).hom k
        (intCohomologyMap (caSubspaceTopIso X U).inv k (intCohomologyMap (subspaceSubcomplex X U).ι k x)) =
        intCohomologyMap (subspaceSubcomplex X U).ι k x :=
      Quotient.inductionOn' (intCohomologyMap (subspaceSubcomplex X U).ι k x) fun α =>
        congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun σ =>
          congrArg α.1 (congrFun (congrArg (fun φ => φ.hom) (congrArg (fun f => f.app _) (caSubspaceTopIso X U).hom_inv_id)) σ)))
    rw [← hcancel, hcomp, hx, map_zero]
  rw [intPairLES_exact_abs] at hmem; exact hmem

/-! ### 2. Pullback of Hyperplane Class Along Fiberwise Injective Bundle Maps -/

/-- Continuous map `ℙ(E') → ℙ(E)` induced by a fiberwise injective `ℂ`-linear bundle map `(f, φ, ψ)`. -/
def projBundleMapInj {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)]
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' →ₗ[ℂ] E (f b')) (hψ_inj : ∀ b', Function.Injective (ψ b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v)) :
    C(ComplexProjBundle F' E', ComplexProjBundle F E) where
  toFun := Quotient.lift (fun p => Quotient.mk (complexProjBundleSetoid F E) ⟨φ p.1, by
      change (φ (Bundle.TotalSpace.mk' F' p.1.1 p.1.2)).2 ≠ 0
      rw [hφ_eq]; exact fun h0 => p.2 (hψ_inj p.1.1 (h0.trans (map_zero _).symm))⟩)
    fun p q ⟨c, hc⟩ => Quotient.sound ⟨c, by
      have h3 : φ (Bundle.TotalSpace.mk' F' p.1.1 ((c : ℂ) • p.1.2)) = φ q.1 := congrArg φ hc
      rw [hφ_eq, map_smul] at h3
      change Bundle.TotalSpace.mk' F (φ p.1).1 ((c : ℂ) • (φ p.1).2) = φ q.1
      rw [← h3, show φ p.1 = Bundle.TotalSpace.mk' F (f p.1.1) (ψ p.1.1 p.1.2) from hφ_eq p.1.1 p.1.2]⟩
  continuous_toFun := (continuous_quotient_mk'.comp ((φ.continuous.comp continuous_subtype_val).subtype_mk _)).quotient_lift _

/-- Naturality of `projBundleClass` under any fiberwise injective `ℂ`-linear bundle map. -/
theorem projBundleClass_pullback_inj {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [FiberBundle F' E'] [VectorBundle ℂ F' E'] [VectorBundle ℝ F' E']
    {r r' : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (eF' : F' ≃L[ℂ] (Fin r' → ℂ))
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' →ₗ[ℂ] E (f b')) (hψ_inj : ∀ b', Function.Injective (ψ b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v)) :
    intTopCohomologyMap (projBundleMapInj f φ ψ hψ_inj hφ_eq) 2 (projBundleClass E eF) = projBundleClass E' eF' := by
  let _ := compactSpace_complexProjBundle (E := E) eF
  let _ := compactSpace_complexProjBundle (E := E') eF'
  let _ := instFiberBundleTautLine E eF
  let _ := instVectorBundleComplexTautLine E eF
  let _ := instVectorBundleRealTautLine E eF
  let _ := instFiberBundleTautLine E' eF'
  let _ := instVectorBundleComplexTautLine E' eF'
  let _ := instVectorBundleRealTautLine E' eF'
  let fℙ := projBundleMapInj f φ ψ hψ_inj hφ_eq
  have hfℙ_proj : ∀ ℓ', projBundleProj F E (fℙ ℓ') = f (projBundleProj F' E' ℓ') := fun ℓ' =>
    Quotient.inductionOn' ℓ' fun p => congrArg Bundle.TotalSpace.proj (hφ_eq p.1.1 p.1.2)
  have hmk_tr : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v : E b₁), Bundle.TotalSpace.mk' F b₂ (hb ▸ v) = Bundle.TotalSpace.mk' F b₁ v := by
    rintro _ _ rfl _; rfl
  have hadd_tr : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v w : E b₁), hb ▸ (v + w) = (hb ▸ v) + (hb ▸ w) := by rintro _ _ rfl _ _; rfl
  have hsmul_tr : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (c : ℂ) (v : E b₁), hb ▸ (c • v) = c • (hb ▸ v) := by rintro _ _ rfl _ _; rfl
  have hmem : ∀ (ℓ' : ComplexProjBundle F' E') (v : E' (projBundleProj F' E' ℓ')),
      v ∈ tautLineSubmodule F' E' ℓ' →
      ((hfℙ_proj ℓ').symm ▸ ψ (projBundleProj F' E' ℓ') v : E (projBundleProj F E (fℙ ℓ'))) ∈ tautLineSubmodule F E (fℙ ℓ') := by
    intro ℓ' v ⟨p, c, hp, hvc⟩
    refine ⟨⟨φ p.1, by change (φ (Bundle.TotalSpace.mk' F' p.1.1 p.1.2)).2 ≠ 0; rw [hφ_eq]; exact fun h0 => p.2 (hψ_inj p.1.1 (h0.trans (map_zero _).symm))⟩,
      c, by rw [← hp]; rfl, ?_⟩
    have h1 : φ (Bundle.TotalSpace.mk' F' p.1.1 (c • p.1.2)) = Bundle.TotalSpace.mk' F (f (projBundleProj F' E' ℓ')) (ψ (projBundleProj F' E' ℓ') v) := by
      rw [hvc, hφ_eq]
    have h2 : Bundle.TotalSpace.mk' F (φ p.1).1 (c • (φ p.1).2) = φ (Bundle.TotalSpace.mk' F' p.1.1 (c • p.1.2)) := by
      rw [hφ_eq, hφ_eq, map_smul]
    rw [h2, h1, hmk_tr]
  let ψL_lin : ∀ ℓ' : ComplexProjBundle F' E', TautLineBundle F' E' ℓ' →ₗ[ℂ] TautLineBundle F E (fℙ ℓ') := fun ℓ' =>
    { toFun := fun v => ⟨(hfℙ_proj ℓ').symm ▸ ψ (projBundleProj F' E' ℓ') v.1, hmem ℓ' v.1 v.2⟩
      map_add' := fun v₁ v₂ => Subtype.ext (by change (hfℙ_proj ℓ').symm ▸ ψ _ (v₁.1 + v₂.1) = _; rw [map_add, hadd_tr]; rfl)
      map_smul' := fun c v => Subtype.ext (by change (hfℙ_proj ℓ').symm ▸ ψ _ (c • v.1) = _; rw [map_smul, hsmul_tr]; rfl) }
  have hψL_bij : ∀ ℓ', Function.Bijective (ψL_lin ℓ') := fun ℓ' => by
    refine ⟨fun v₁ v₂ hv => Subtype.ext (hψ_inj _ ?_), fun w => ?_⟩
    · have h1 := congrArg Subtype.val hv
      have h2 := hmk_tr (hfℙ_proj ℓ').symm (ψ _ v₁.1)
      have h3 := hmk_tr (hfℙ_proj ℓ').symm (ψ _ v₂.1)
      exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp ((h2.symm.trans (congrArg (Bundle.TotalSpace.mk' F _) h1)).trans h3)).2
    · refine Quotient.inductionOn' ℓ' (fun p => by
        intro w; rcases w with ⟨w, ⟨q, c, hq, hwc⟩⟩
        rcases Quotient.exact hq with ⟨u, hu⟩
        have hq1 : Bundle.TotalSpace.mk' F q.1.1 ((u : ℂ) • q.1.2) = Bundle.TotalSpace.mk' F (f p.1.1) (ψ p.1.1 p.1.2) :=
          hu.trans (hφ_eq p.1.1 p.1.2)
        have hqp : q.1.1 = f p.1.1 := congrArg Bundle.TotalSpace.proj hq1
        have hq_eq : hqp ▸ ((u : ℂ) • q.1.2) = ψ p.1.1 p.1.2 :=
          eq_of_heq (Bundle.TotalSpace.ext_iff.mp ((hmk_tr hqp ((u : ℂ) • q.1.2)).trans hq1)).2
        have hscale : Bundle.TotalSpace.mk' F (f p.1.1) (ψ p.1.1 ((c * (u : ℂ)⁻¹) • p.1.2)) =
            Bundle.TotalSpace.mk' F (projBundleProj F E (fℙ (Quotient.mk (complexProjBundleSetoid F' E') p))) w := by
          rw [map_smul, ← hq_eq, ← hsmul_tr hqp, hmk_tr hqp, smul_smul, mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one]; exact hwc
        refine ⟨⟨(c * (u : ℂ)⁻¹) • p.1.2, ⟨p, c * (u : ℂ)⁻¹, rfl, rfl⟩⟩, Subtype.ext ?_⟩
        exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp ((hmk_tr _ _).trans hscale)).2) w
  let ψL : ∀ ℓ', TautLineBundle F' E' ℓ' ≃ₗ[ℂ] TautLineBundle F E (fℙ ℓ') := fun ℓ' => LinearEquiv.ofBijective (ψL_lin ℓ') (hψL_bij ℓ')
  let φL_fn : Bundle.TotalSpace ℂ (TautLineBundle F' E') → Bundle.TotalSpace ℂ (TautLineBundle F E) :=
    fun x => Bundle.TotalSpace.mk' ℂ (fℙ x.1) (ψL x.1 x.2)
  have hφL_cont : Continuous φL_fn := by
    refine continuous_induced_rng.mpr ?_
    have hcomp : tautLineEmbed F E ∘ φL_fn = fun x => (fℙ x.1, φ (tautLineEmbed F' E' x).2) := by
      funext ⟨ℓ', v⟩; refine Prod.ext rfl ?_
      change Bundle.TotalSpace.mk' F (projBundleProj F E (fℙ ℓ')) ((hfℙ_proj ℓ').symm ▸ ψ (projBundleProj F' E' ℓ') v.1) =
        φ (Bundle.TotalSpace.mk' F' (projBundleProj F' E' ℓ') v.1)
      rw [hφ_eq, hmk_tr]
    have he' : Continuous (tautLineEmbed F' E') := continuous_induced_dom
    change Continuous (tautLineEmbed F E ∘ φL_fn); rw [hcomp]
    exact (fℙ.continuous.comp (continuous_fst.comp he')).prodMk (φ.continuous.comp (continuous_snd.comp he'))
  have heul := complexEulerClassGen_pullback
    (E := TautLineBundle F E) (E' := TautLineBundle F' E')
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    fℙ ⟨φL_fn, hφL_cont⟩ ψL (fun _ _ => rfl)
  change intTopCohomologyMap fℙ 2
      (-complexEulerClassGen (TautLineBundle F E) (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) =
    -complexEulerClassGen (TautLineBundle F' E') (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  rw [map_neg, heul]

/-! ### 3. Direct-Sum Projective Bundle Open Cover and Deformation Retraction -/

def prodPr1 {B F₁ F₂ : Type} [TopologicalSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] :
    C(Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂), Bundle.TotalSpace F₁ E₁) :=
  ⟨fun p => Bundle.TotalSpace.mk' F₁ p.1 p.2.1,
    continuous_to_totalSpace_vb (FiberBundle.continuous_proj (F₁ × F₂) (E₁ ×ᵇ E₂)) fun p₀ => by
      let t := trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) p₀.1
      refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt _ _ p₀.1,
        fun p hp => (t.mem_source.mp hp).1,
        (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun)).congr fun _ _ => rfl⟩⟩

def prodInl {B F₁ F₂ : Type} [TopologicalSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] :
    C(Bundle.TotalSpace F₁ E₁, Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :=
  ⟨fun p => Bundle.TotalSpace.mk' (F₁ × F₂) p.1 (p.2, 0),
    continuous_to_totalSpace_vb (FiberBundle.continuous_proj F₁ E₁) fun p₀ => by
      let t₁ := trivializationAt F₁ E₁ p₀.1; let t₂ := trivializationAt F₂ E₂ p₀.1
      refine ⟨Bundle.TotalSpace.proj ⁻¹' (t₁.baseSet ∩ t₂.baseSet),
        (t₁.open_baseSet.inter t₂.open_baseSet).preimage (FiberBundle.continuous_proj F₁ E₁),
        ⟨mem_baseSet_trivializationAt F₁ E₁ p₀.1, mem_baseSet_trivializationAt F₂ E₂ p₀.1⟩, fun p hp => hp, ?_⟩
      refine ((continuous_snd.comp_continuousOn t₁.continuousOn_toFun).mono (fun p hp => by rw [t₁.mem_source]; exact hp.1)).prodMk
        (continuousOn_const (c := (0 : F₂))) |>.congr fun p hp => Prod.ext rfl ?_
      change (t₂ (Bundle.TotalSpace.mk' F₂ p.1 0)).2 = 0
      rw [← t₂.linearEquivAt_apply (R := ℝ) p.1 hp.2 0, map_zero]⟩

def prodSwap {B F₁ F₂ : Type} [TopologicalSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] :
    C(Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂), Bundle.TotalSpace (F₂ × F₁) (E₂ ×ᵇ E₁)) :=
  ⟨fun p => Bundle.TotalSpace.mk' (F₂ × F₁) p.1 (p.2.2, p.2.1),
    continuous_to_totalSpace_vb (FiberBundle.continuous_proj (F₁ × F₂) (E₁ ×ᵇ E₂)) fun p₀ => by
      let t := trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) p₀.1
      refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt _ _ p₀.1,
        fun p hp => ⟨(t.mem_source.mp hp).2, (t.mem_source.mp hp).1⟩,
        ((continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun)).prodMk
          (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun))).congr fun _ _ => rfl⟩⟩

def projBundleProdOpen1 {B : Type} (F₁ F₂ : Type) [TopologicalSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)] :
    Set (ComplexProjBundle (F₁ × F₂) (E₁ ×ᵇ E₂)) :=
  {ℓ | ∀ p : {p : Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) // p.2 ≠ 0},
    Quotient.mk (complexProjBundleSetoid (F₁ × F₂) (E₁ ×ᵇ E₂)) p = ℓ → p.1.2.1 ≠ 0}

lemma isOpen_projBundleProdOpen1 {B F₁ F₂ : Type} [TopologicalSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [IsScalarTower ℝ ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedSpace ℝ F₂] [IsScalarTower ℝ ℂ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂] [VectorBundle ℝ F₂ E₂] :
    IsOpen (projBundleProdOpen1 F₁ F₂ E₁ E₂) := by
  change IsOpen ((Quotient.mk (complexProjBundleSetoid (F₁ × F₂) (E₁ ×ᵇ E₂))) ⁻¹' projBundleProdOpen1 F₁ F₂ E₁ E₂)
  have hpre : (Quotient.mk (complexProjBundleSetoid (F₁ × F₂) (E₁ ×ᵇ E₂))) ⁻¹' projBundleProdOpen1 F₁ F₂ E₁ E₂ =
      {p | p.1.2.1 ≠ 0} := by
    ext p; refine ⟨fun h => h p rfl, fun hp q hq h0 => ?_⟩
    rcases Quotient.exact hq with ⟨c, hc⟩
    have hb : q.1.1 = p.1.1 := (Bundle.TotalSpace.ext_iff.mp hc).1
    rcases q with ⟨⟨b', v₁', v₂'⟩, _⟩; rcases p with ⟨⟨b, v₁, v₂⟩, _⟩
    dsimp only at hb h0 hp; subst hb
    have h2 : (c : ℂ) • (v₁', v₂') = (v₁, v₂) := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2
    have h1 := congrArg Prod.fst h2; simp [h0] at h1; exact hp h1.symm
  rw [hpre]
  exact (isOpen_nonzeroSet (F := F₁) (E := E₁)).preimage ((prodPr1 (F₁ := F₁) (F₂ := F₂) E₁ E₂).continuous.comp continuous_subtype_val)

lemma projBundleProd_lift_of_inl_zero {B F₁ F₂ : Type} [TopologicalSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [IsScalarTower ℝ ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedSpace ℝ F₂] [IsScalarTower ℝ ℂ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {k : ℕ} (x : IntTopCohomology (ComplexProjBundle (F₁ × F₂) (E₁ ×ᵇ E₂)) k)
    (hx : intTopCohomologyMap (projBundleMapInj (ContinuousMap.id B) (prodInl E₁ E₂)
      (fun b => LinearMap.inl ℂ (E₁ b) (E₂ b)) (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)) k x = 0) :
    ∃ u : IntTopRelCohomology (ComplexProjBundle (F₁ × F₂) (E₁ ×ᵇ E₂)) (projBundleProdOpen1 F₁ F₂ E₁ E₂) k,
      intRelToAbs (topSSet _) (subspaceSubcomplex _ (projBundleProdOpen1 F₁ F₂ E₁ E₂)) k u = x := by
  let U := projBundleProdOpen1 F₁ F₂ E₁ E₂
  have hU : IsOpen U := isOpen_projBundleProdOpen1 (F₁ := F₁) (F₂ := F₂) E₁ E₂
  let q : {p : Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) // p.2 ≠ 0} → ComplexProjBundle (F₁ × F₂) (E₁ ×ᵇ E₂) :=
    Quotient.mk (complexProjBundleSetoid (F₁ × F₂) (E₁ ×ᵇ E₂))
  let qU : ↥(q ⁻¹' U) → ↥U := fun p => ⟨q p.1, p.2⟩
  have hqU_open : IsOpenMap qU := fun W hW => by
    have hW' : IsOpen (Subtype.val '' W) := (hU.preimage continuous_quotient_mk').isOpenMap_subtype_val W hW
    have hqW : IsOpen (q '' (Subtype.val '' W)) := isOpenMap_projBundleMk (E := E₁ ×ᵇ E₂) _ hW'
    have heq : qU '' W = Subtype.val ⁻¹' (q '' (Subtype.val '' W)) := by
      ext ⟨ℓ, hℓ⟩; constructor
      · rintro ⟨⟨p, hp⟩, hpW, hpeq⟩; exact ⟨p, ⟨⟨p, hp⟩, hpW, rfl⟩, congrArg Subtype.val hpeq⟩
      · rintro ⟨p, ⟨⟨p', hp'⟩, hp'W, rfl⟩, hpeq⟩; exact ⟨⟨p', hp'⟩, hp'W, Subtype.ext hpeq⟩
    rw [heq]; exact hqW.preimage continuous_subtype_val
  have hq_out : ∀ ℓ : ComplexProjBundle (F₁ × F₂) (E₁ ×ᵇ E₂), q (Quotient.out ℓ) = ℓ := Quotient.out_eq
  have hqU_surj : Function.Surjective qU := fun ⟨ℓ, hℓ⟩ =>
    ⟨⟨Quotient.out ℓ, by change q (Quotient.out ℓ) ∈ U; rw [hq_out]; exact hℓ⟩, Subtype.ext (hq_out ℓ)⟩
  have hqU_quot : IsQuotientMap qU := hqU_open.isQuotientMap ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _) hqU_surj
  let ιU : C(ComplexProjBundle F₁ E₁, ↥U) :=
    ⟨fun ℓ => ⟨projBundleMapInj (ContinuousMap.id B) (prodInl (F₁ := F₁) (F₂ := F₂) E₁ E₂) (fun b => LinearMap.inl ℂ (E₁ b) (E₂ b))
        (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) ℓ,
      Quotient.inductionOn' ℓ fun p => fun r hr h0 => by
        rcases Quotient.exact hr with ⟨c, hc⟩
        have hb : r.1.1 = p.1.1 := congrArg (fun x : Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) => x.1) hc
        rcases r with ⟨⟨b', w₁, w₂⟩, _⟩; rcases p with ⟨⟨b, v₁⟩, hv₁⟩
        dsimp only at hb h0 hv₁; subst hb
        have h2 := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2)
        simp [h0] at h2; exact hv₁ h2.symm⟩,
      (projBundleMapInj _ (prodInl (F₁ := F₁) (F₂ := F₂) E₁ E₂) _ _ _).continuous.subtype_mk _⟩
  let rU : C(↥U, ComplexProjBundle F₁ E₁) :=
    ⟨fun ℓ => Quotient.mk (complexProjBundleSetoid F₁ E₁) ⟨prodPr1 (F₁ := F₁) (F₂ := F₂) E₁ E₂ (Quotient.out ℓ.1).1, ℓ.2 (Quotient.out ℓ.1) (hq_out ℓ.1)⟩,
      hqU_quot.continuous_iff.mpr <| by
        have hc : Continuous fun p : ↥(q ⁻¹' U) =>
            Quotient.mk (complexProjBundleSetoid F₁ E₁) ⟨prodPr1 (F₁ := F₁) (F₂ := F₂) E₁ E₂ p.1.1, p.2 p.1 rfl⟩ :=
          continuous_quotient_mk'.comp (((prodPr1 (F₁ := F₁) (F₂ := F₂) E₁ E₂).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        refine hc.congr fun ⟨p, hp⟩ => ?_
        rcases Quotient.exact (hq_out (q p)).symm with ⟨c, hc⟩
        exact Quotient.sound ⟨c, congrArg (prodPr1 (F₁ := F₁) (F₂ := F₂) E₁ E₂) hc⟩⟩
  let scale_fn : unitInterval × Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) → Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) :=
    fun x => Bundle.TotalSpace.mk' (F₁ × F₂) x.2.1 (x.2.2.1, (1 - (x.1 : ℝ)) • x.2.2.2)
  have hscale_cont : Continuous scale_fn :=
    continuous_to_totalSpace_vb (g := scale_fn)
      (show Continuous fun x : unitInterval × Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) => x.2.1 from
        (FiberBundle.continuous_proj (F₁ × F₂) (E₁ ×ᵇ E₂)).comp continuous_snd) fun x₀ => by
      let t := trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) x₀.2.1
      refine ⟨Set.univ ×ˢ t.source, isOpen_univ.prod t.open_source,
        ⟨trivial, by rw [t.mem_source]; exact mem_baseSet_trivializationAt _ _ x₀.2.1⟩, fun x hx => t.mem_source.mp hx.2, ?_⟩
      have ht : ContinuousOn (fun x : unitInterval × Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) => (t x.2).2) (Set.univ ×ˢ t.source) :=
        (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp continuous_snd.continuousOn (fun _ hx => hx.2)
      refine ((continuous_fst.comp_continuousOn ht).prodMk
        (((continuous_const (y := (1 : ℝ)).sub (continuous_subtype_val.comp continuous_fst)).continuousOn).smul
          (continuous_snd.comp_continuousOn ht))).congr fun x hx => Prod.ext rfl ?_
      have h2 := (t.mem_source.mp hx.2).2
      change (trivializationAt F₂ E₂ x₀.2.1 (Bundle.TotalSpace.mk' F₂ x.2.1 ((1 - (x.1 : ℝ)) • x.2.2.2))).2 = _
      rw [← (trivializationAt F₂ E₂ x₀.2.1).linearEquivAt_apply (R := ℝ) x.2.1 h2, map_smul,
        (trivializationAt F₂ E₂ x₀.2.1).linearEquivAt_apply (R := ℝ) x.2.1 h2]; rfl
  let scale : C(unitInterval × Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂), Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :=
    ⟨scale_fn, hscale_cont⟩
  have hmem_s : ∀ (s : unitInterval) (p : ↥(q ⁻¹' U)),
      (scale (s, p.1.1)).2 ≠ 0 ∧ q ⟨scale (s, p.1.1), fun h0 => p.2 p.1 rfl (congrArg Prod.fst h0)⟩ ∈ U := fun s p =>
    ⟨fun h0 => p.2 p.1 rfl (congrArg Prod.fst h0), fun r hr h0 => by
      rcases Quotient.exact hr with ⟨c, hc⟩
      have hb : r.1.1 = p.1.1.1 := (Bundle.TotalSpace.ext_iff.mp hc).1
      rcases r with ⟨⟨b', w₁, w₂⟩, _⟩; rcases p with ⟨⟨⟨b, v₁, v₂⟩, _⟩, hp⟩
      dsimp only [scale, scale_fn] at hb h0; subst hb
      have h1 := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2)
      simp [h0] at h1; exact hp ⟨⟨_, v₁, v₂⟩, _⟩ rfl h1.symm⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥U) (ιU.comp rU) :=
    { toFun := fun x =>
        let p : ↥(q ⁻¹' U) := ⟨Quotient.out x.2.1, by change q (Quotient.out x.2.1) ∈ U; rw [hq_out]; exact x.2.2⟩
        ⟨q ⟨scale (x.1, p.1.1), (hmem_s x.1 p).1⟩, (hmem_s x.1 p).2⟩
      continuous_toFun :=
        ((IsOpenMap.id.prodMap hqU_open).isQuotientMap (continuous_id.prodMap hqU_quot.continuous)
          (Function.surjective_id.prodMap hqU_surj)).continuous_iff.mpr <| by
        have hc : Continuous fun x : unitInterval × ↥(q ⁻¹' U) =>
            (⟨q ⟨scale (x.1, x.2.1.1), (hmem_s x.1 x.2).1⟩, (hmem_s x.1 x.2).2⟩ : ↥U) :=
          (continuous_quotient_mk'.comp ((scale.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
        refine hc.congr fun ⟨s, p⟩ => Subtype.ext (Quotient.sound ?_)
        rcases Quotient.exact (hq_out (q p.1)).symm with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hb : p.1.1.1 = (Quotient.out (q p.1)).1.1 := (Bundle.TotalSpace.ext_iff.mp hc).1
        have h2 : ∀ {b₁ b₂ : B} (h : b₁ = b₂) (v : (E₁ ×ᵇ E₂) b₁) (w : (E₁ ×ᵇ E₂) b₂),
            Bundle.TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) b₁ ((c : ℂ) • v) = Bundle.TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) b₂ w →
            Bundle.TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) b₁ ((c : ℂ) • (v.1, (1 - (s : ℝ)) • v.2)) =
              Bundle.TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) b₂ (w.1, (1 - (s : ℝ)) • w.2) := by
          rintro _ _ rfl v w heq
          have hv : (c : ℂ) • v = w := eq_of_heq (Bundle.TotalSpace.ext_iff.mp heq).2
          refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
          have h1 : (c : ℂ) • v.1 = w.1 := congrArg Prod.fst hv
          refine Prod.ext h1 ?_
          have h2 : (c : ℂ) • v.2 = w.2 := congrArg Prod.snd hv
          change (c : ℂ) • ((1 - (s : ℝ)) • v.2) = (1 - (s : ℝ)) • w.2
          rw [← h2, ← algebraMap_smul ℂ (1 - (s : ℝ)) v.2, ← algebraMap_smul ℂ (1 - (s : ℝ)) ((c : ℂ) • v.2),
            smul_smul, smul_smul, mul_comm]
        exact h2 hb _ _ hc
      map_zero_left := fun ℓ => Subtype.ext (by
        dsimp only
        exact Eq.trans (Quotient.sound (s := complexProjBundleSetoid (F₁ × F₂) (E₁ ×ᵇ E₂))
          ⟨1, Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [scale, scale_fn]))⟩) (hq_out ℓ.1))
      map_one_left := fun ℓ => Subtype.ext (Quotient.sound (s := complexProjBundleSetoid (F₁ × F₂) (E₁ ×ᵇ E₂))
        ⟨1, Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [scale, scale_fn, prodInl, prodPr1]))⟩) }
  refine intTopPair_lift_of_restrict_zero U k x ?_
  have h1 : intTopCohomologyMap (ContinuousMap.id ↥U) k (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ k x) =
      intTopCohomologyMap (ιU.comp rU) k (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ k x) :=
    congrArg (fun f => f (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ k x))
      (intTopCohomologyMap_eq_of_homotopy H k)
  have hid : ∀ z : IntTopCohomology ↥U k, intTopCohomologyMap (ContinuousMap.id ↥U) k z = z :=
    fun z => Quotient.inductionOn' z fun _ => rfl
  rw [← hid (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ k x), h1,
    intTopCohomologyMap_comp_eq_ca (h := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, _)).comp (ιU.comp rU)) (fun _ => rfl),
    ← intTopCohomologyMap_comp_eq_ca (f := rU) (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, _)).comp ιU) (fun _ => rfl)]
  have hι : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, _)).comp ιU =
      projBundleMapInj (ContinuousMap.id B) (prodInl E₁ E₂) (fun b => LinearMap.inl ℂ (E₁ b) (E₂ b))
        (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) := rfl
  rw [hι, hx, map_zero]

/-! ### 4. Whitney Sum Formula -/

/-- **Whitney Sum Formula for Integral Chern Classes:**
`c_k(E₁ ⊕ E₂) = ∑_{j=0}^k c_j(E₁) ⌣ c_{k-j}(E₂)`. -/
theorem chernClassGen_whitney_sum {B F₁ F₂ : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [IsScalarTower ℝ ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedSpace ℝ F₂] [IsScalarTower ℝ ℂ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} (eF₁ : F₁ ≃L[ℂ] (Fin r₁ → ℂ)) (eF₂ : F₂ ≃L[ℂ] (Fin r₂ → ℂ))
    (eF₁₂ : (F₁ × F₂) ≃L[ℂ] (Fin (r₁ + r₂) → ℂ)) (k : ℕ) :
    chernClassGen (F := F₁ × F₂) (E₁ ×ᵇ E₂) eF₁₂ k = chernSeqMul (chernClassGen E₁ eF₁) (chernClassGen E₂ eF₂) k := by
  have hmul_zero_left : ∀ (c₂ : ∀ j : ℕ, IntTopCohomology B (2 * j)) (hr₁ : r₁ = 0),
      chernSeqMul (chernClassGen E₁ eF₁) c₂ k = c₂ k := fun c₂ hr₁ => by
    rw [chernSeqMul, Fin.sum_univ_succ]
    have hrest : (∑ j : Fin k, intCohomologyCast (topSSet B) (by omega : 2 * j.succ.1 + 2 * (k - j.succ.1) = 2 * k)
        (intCup (topSSet B) (chernClassGen E₁ eF₁ j.succ.1) (c₂ (k - j.succ.1)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [chernClassGen_gt E₁ eF₁ (by simp only [Fin.val_succ]; omega), map_zero, LinearMap.zero_apply, map_zero]
    rw [hrest, add_zero]; exact intCup_one_left (topSSet B) (c₂ k)
  have hmul_zero_right : ∀ (c₁ : ∀ j : ℕ, IntTopCohomology B (2 * j)) (hr₂ : r₂ = 0),
      chernSeqMul c₁ (chernClassGen E₂ eF₂) k = c₁ k := fun c₁ hr₂ => by
    rw [chernSeqMul, Fin.sum_univ_castSucc]
    have hrest : (∑ j : Fin k, intCohomologyCast (topSSet B) (by omega : 2 * j.castSucc.1 + 2 * (k - j.castSucc.1) = 2 * k)
        (intCup (topSSet B) (c₁ j.castSucc.1) (chernClassGen E₂ eF₂ (k - j.castSucc.1)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [chernClassGen_gt E₂ eF₂ (by simp only [Fin.val_castSucc]; omega), map_zero, map_zero]
    rw [hrest, zero_add]
    have h0 : ∀ {a : ℕ} (ha : a = 0), intCohomologyCast (topSSet B) (by omega : 2 * k + 2 * a = 2 * k)
        (intCup (topSSet B) (c₁ k) (chernClassGen E₂ eF₂ a)) = c₁ k := by
      rintro _ rfl; exact intCup_one_right (topSSet B) (c₁ k)
    exact h0 (Nat.sub_self k)
  have hid_B : ∀ {m : ℕ} (z : IntTopCohomology B m), intTopCohomologyMap (ContinuousMap.id B) m z = z :=
    fun z => Quotient.inductionOn' z fun _ => rfl
  have hrank_cast : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
      (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
      [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
      [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
      {r r' : ℕ} (hrr' : r = r') (eF : F ≃L[ℂ] (Fin r → ℂ)),
      chernClassGen E eF k = chernClassGen E (eF.trans (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (finCongr hrr'))) k := by
    rintro _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ rfl eF
    have h := chernClassGen_pullback (E := E) (E' := E) eF
      (eF.trans (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (finCongr rfl)))
      (ContinuousMap.id B) (ContinuousMap.id _) (fun _ => LinearEquiv.refl ℂ _) (fun _ _ => rfl) k
    exact (hid_B _).symm.trans h
  cases r₁ with
  | zero =>
    rw [hmul_zero_left _ rfl]
    have hsub1 : ∀ b, Subsingleton (E₁ b) := fun b =>
      (((trivializationAt F₁ E₁ b).linearEquivAt ℂ b (mem_baseSet_trivializationAt F₁ E₁ b)).trans eF₁.toLinearEquiv).toEquiv.subsingleton_congr.mpr inferInstance
    let eF₂' : F₂ ≃L[ℂ] (Fin (0 + r₂) → ℂ) := eF₂.trans (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (finCongr (Nat.zero_add r₂).symm))
    let ψ2 : ∀ b, (E₁ ×ᵇ E₂) b ≃ₗ[ℂ] E₂ b := fun b =>
      { toFun := Prod.snd
        invFun := fun v => (0, v)
        left_inv := fun ⟨_, _⟩ => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heq := chernClassGen_pullback (E := E₂) (E' := E₁ ×ᵇ E₂) eF₂' eF₁₂ (ContinuousMap.id B)
      ((prodPr1 E₂ E₁).comp (prodSwap E₁ E₂)) ψ2 (fun _ _ => rfl) k
    rw [← heq, hid_B, ← hrank_cast E₂ (Nat.zero_add r₂).symm eF₂]
  | succ n₁ =>
    cases r₂ with
    | zero =>
      rw [hmul_zero_right _ rfl]
      have hsub2 : ∀ b, Subsingleton (E₂ b) := fun b =>
        (((trivializationAt F₂ E₂ b).linearEquivAt ℂ b (mem_baseSet_trivializationAt F₂ E₂ b)).trans eF₂.toLinearEquiv).toEquiv.subsingleton_congr.mpr inferInstance
      let ψ1 : ∀ b, (E₁ ×ᵇ E₂) b ≃ₗ[ℂ] E₁ b := fun b =>
        { toFun := Prod.fst
          invFun := fun v => (v, 0)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have heq := chernClassGen_pullback (E := E₁) (E' := E₁ ×ᵇ E₂) eF₁ eF₁₂ (ContinuousMap.id B) (prodPr1 E₁ E₂) ψ1 (fun _ _ => rfl) k
      rw [← heq, hid_B]
    | succ n₂ =>
      let eF₁₂' : (F₁ × F₂) ≃L[ℂ] (Fin ((n₁ + n₂ + 1) + 1) → ℂ) :=
        eF₁₂.trans (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (finCongr (by omega : n₁ + 1 + (n₂ + 1) = (n₁ + n₂ + 1) + 1)))
      rw [hrank_cast (F := F₁ × F₂) (E₁ ×ᵇ E₂) (by omega : n₁ + 1 + (n₂ + 1) = (n₁ + n₂ + 1) + 1) eF₁₂]; symm
      refine chernClassGen_eq_of_relation (E₁ ×ᵇ E₂) eF₁₂' (chernSeqMul (chernClassGen E₁ eF₁) (chernClassGen E₂ eF₂))
        (by rw [chernSeqMul, Fin.sum_univ_one]; exact intCup_one_left (topSSet B) _)
        (fun j hj => Finset.sum_eq_zero fun i _ => by
          by_cases hi : n₁ + 1 < i.1
          · rw [chernClassGen_gt E₁ eF₁ hi, map_zero, LinearMap.zero_apply, map_zero]
          · rw [chernClassGen_gt E₂ eF₂ (by omega), map_zero, map_zero]) ?_ k
      let P := ComplexProjBundle (F₁ × F₂) (E₁ ×ᵇ E₂)
      let π := projBundleProj (F₁ × F₂) (E₁ ×ᵇ E₂); let t := projBundleClass (E₁ ×ᵇ E₂) eF₁₂'
      let Q₁ := chernPolyEval π t (n₁ + 1) (chernClassGen E₁ eF₁)
      let Q₂ := chernPolyEval π t (n₂ + 1) (chernClassGen E₂ eF₂)
      have hQ1_lift : ∃ u₁ : IntTopRelCohomology P (projBundleProdOpen1 F₁ F₂ E₁ E₂) (2 * (n₁ + 1)),
          intRelToAbs (topSSet P) (subspaceSubcomplex P (projBundleProdOpen1 F₁ F₂ E₁ E₂)) (2 * (n₁ + 1)) u₁ = Q₁ := by
        refine projBundleProd_lift_of_inl_zero (F₁ := F₁) (F₂ := F₂) E₁ E₂ Q₁ ?_
        let ι₁ := projBundleMapInj (ContinuousMap.id B) (prodInl (F₁ := F₁) (F₂ := F₂) E₁ E₂) (fun b => LinearMap.inl ℂ (E₁ b) (E₂ b))
          (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)
        rw [chernPolyEval_pullback π (projBundleProj F₁ E₁) (ContinuousMap.id B) ι₁
          (fun ℓ => Quotient.inductionOn' ℓ fun _ => rfl) t (projBundleClass E₁ eF₁)
          (projBundleClass_pullback_inj eF₁₂' eF₁ (ContinuousMap.id B) (prodInl (F₁ := F₁) (F₂ := F₂) E₁ E₂) _ _ (fun _ _ => rfl)) (n₁ + 1)]
        have hid : (fun j => intTopCohomologyMap (ContinuousMap.id B) (2 * j) (chernClassGen E₁ eF₁ j)) = chernClassGen E₁ eF₁ :=
          funext fun _ => hid_B _
        rw [hid, chernClassGen_relation E₁ eF₁]
      let eF₂₁ : (F₂ × F₁) ≃L[ℂ] (Fin ((n₁ + n₂ + 1) + 1) → ℂ) :=
        (ContinuousLinearEquiv.prodComm ℂ F₂ F₁).trans eF₁₂'
      let fSw := projBundleMap (ContinuousMap.id B) (prodSwap (F₁ := F₁) (F₂ := F₂) E₁ E₂) (fun b => LinearEquiv.prodComm ℂ (E₁ b) (E₂ b)) (fun _ _ => rfl)
      let U₂ : Set P := fSw ⁻¹' projBundleProdOpen1 F₂ F₁ E₂ E₁
      have hU2_open : IsOpen U₂ := (isOpen_projBundleProdOpen1 (F₁ := F₂) (F₂ := F₁) E₂ E₁).preimage fSw.continuous
      have hQ2_lift : ∃ u₂ : IntTopRelCohomology P U₂ (2 * (n₂ + 1)),
          intRelToAbs (topSSet P) (subspaceSubcomplex P U₂) (2 * (n₂ + 1)) u₂ = Q₂ := by
        let Q₂' := chernPolyEval (projBundleProj (F₂ × F₁) (E₂ ×ᵇ E₁)) (projBundleClass (E₂ ×ᵇ E₁) eF₂₁) (n₂ + 1) (chernClassGen E₂ eF₂)
        have hlift' : ∃ v₂ : IntTopRelCohomology (ComplexProjBundle (F₂ × F₁) (E₂ ×ᵇ E₁)) (projBundleProdOpen1 F₂ F₁ E₂ E₁) (2 * (n₂ + 1)),
            intRelToAbs _ _ (2 * (n₂ + 1)) v₂ = Q₂' := by
          refine projBundleProd_lift_of_inl_zero (F₁ := F₂) (F₂ := F₁) E₂ E₁ Q₂' ?_
          let ι₂ := projBundleMapInj (ContinuousMap.id B) (prodInl (F₁ := F₂) (F₂ := F₁) E₂ E₁) (fun b => LinearMap.inl ℂ (E₂ b) (E₁ b))
            (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)
          rw [chernPolyEval_pullback _ (projBundleProj F₂ E₂) (ContinuousMap.id B) ι₂
            (fun ℓ => Quotient.inductionOn' ℓ fun _ => rfl) _ (projBundleClass E₂ eF₂)
            (projBundleClass_pullback_inj eF₂₁ eF₂ (ContinuousMap.id B) (prodInl (F₁ := F₂) (F₂ := F₁) E₂ E₁) _ _ (fun _ _ => rfl)) (n₂ + 1)]
          have hid : (fun j => intTopCohomologyMap (ContinuousMap.id B) (2 * j) (chernClassGen E₂ eF₂ j)) = chernClassGen E₂ eF₂ :=
            funext fun _ => hid_B _
          rw [hid, chernClassGen_relation E₂ eF₂]
        rcases hlift' with ⟨v₂, hv₂⟩
        refine ⟨intTopRelCohomologyMap (A := U₂) (B := projBundleProdOpen1 F₂ F₁ E₂ E₁) fSw (fun _ h => h) (2 * (n₂ + 1)) v₂, ?_⟩
        rw [← intRelToAbs_natural_top_ca (A := U₂) (B := projBundleProdOpen1 F₂ F₁ E₂ E₁) fSw (fun _ h => h), hv₂]
        rw [chernPolyEval_pullback _ π (ContinuousMap.id B) fSw (fun ℓ => Quotient.inductionOn' ℓ fun _ => rfl) _ t
          (projBundleClass_pullback eF₂₁ eF₁₂' (ContinuousMap.id B) (prodSwap E₁ E₂) _ (fun _ _ => rfl)) (n₂ + 1)]
        have hid : (fun j => intTopCohomologyMap (ContinuousMap.id B) (2 * j) (chernClassGen E₂ eF₂ j)) = chernClassGen E₂ eF₂ :=
          funext fun _ => hid_B _
        rw [hid]
      rcases hQ1_lift with ⟨u₁, hu₁⟩; rcases hQ2_lift with ⟨u₂, hu₂⟩
      have hcov : projBundleProdOpen1 F₁ F₂ E₁ E₂ ∪ U₂ = Set.univ := by
        ext ℓ; simp only [Set.mem_union, Set.mem_univ, iff_true]
        refine Quotient.inductionOn' ℓ fun ⟨⟨b, v₁, v₂⟩, hv⟩ => ?_
        by_cases h1 : v₁ = 0
        · right; intro q hq h0; rcases Quotient.exact hq with ⟨c, hc⟩
          have hb : q.1.1 = b := congrArg Bundle.TotalSpace.proj hc
          rcases q with ⟨⟨b', w₂, w₁⟩, _⟩; dsimp only at hb h0; subst hb
          have h2 := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2)
          simp [h0] at h2; exact hv (Prod.ext h1 h2.symm)
        · left; intro q hq h0; rcases Quotient.exact hq with ⟨c, hc⟩
          have hb : q.1.1 = b := congrArg Bundle.TotalSpace.proj hc
          rcases q with ⟨⟨b', w₁, w₂⟩, _⟩; dsimp only at hb h0; subst hb
          have h2 := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2)
          simp [h0] at h2; exact h1 h2.symm
      have hcup0 : intCup (topSSet P) Q₁ Q₂ = 0 := by
        rw [← hu₁, ← hu₂, ← intRelToAbs_intOpenRelCup (isOpen_projBundleProdOpen1 (F₁ := F₁) (F₂ := F₂) E₁ E₂) hU2_open u₁ u₂]
        have huniv : intOpenRelCup (isOpen_projBundleProdOpen1 (F₁ := F₁) (F₂ := F₂) E₁ E₂) hU2_open u₁ u₂ = 0 :=
          Quotient.inductionOn' (intOpenRelCup (isOpen_projBundleProdOpen1 (F₁ := F₁) (F₂ := F₂) E₁ E₂) hU2_open u₁ u₂) fun α =>
            congrArg (intRelCohomologyMk _ _ _) (Subtype.ext (funext fun σ =>
              (intRelCochains_mem_iff _ _ α.1).mp α.2.1 σ (by rintro _ ⟨s, rfl⟩; rw [hcov]; trivial)))
        rw [huniv, map_zero]
      have hmul := chernPolyEval_mul π t (n₁ + 1) (n₂ + 1) (chernClassGen E₁ eF₁) (chernClassGen E₂ eF₂)
        (fun _ hj => chernClassGen_gt E₁ eF₁ hj) (fun _ hj => chernClassGen_gt E₂ eF₂ hj)
      rw [hcup0, map_zero] at hmul
      have hdeg : n₁ + 1 + (n₂ + 1) = (n₁ + n₂ + 1) + 1 := by omega
      have hpoly_eq : ∀ {a b : ℕ} (hab : a = b),
          chernPolyEval π t a (chernSeqMul (chernClassGen E₁ eF₁) (chernClassGen E₂ eF₂)) = 0 →
          chernPolyEval π t b (chernSeqMul (chernClassGen E₁ eF₁) (chernClassGen E₂ eF₂)) = 0 := by rintro _ _ rfl h; exact h
      exact hpoly_eq hdeg hmul.symm

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
