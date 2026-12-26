/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ChernTopEuler

/-!
# Conjugate Complex Vector Bundles and Complexification of Real Vector Bundles

Builds on `ChernTopEuler` to construct:
1. Orientation reversal `BundleOrientation.neg` and `eulerClassGen_neg`.
2. **Conjugate complex vector bundles** `ConjBundle E` (fiberwise conjugate scalar multiplication
   `c •_conj v = star c • v`) with `FiberBundle` / `VectorBundle ℂ` instances, and the conjugate
   Chern class identity `chernClassGen_conj : c_k(Ē) = (-1)^k • c_k(E)`.
3. **Complexification of real vector bundles** `ComplexifyBundle E` (fiberwise `V ⊗_ℝ ℂ`
   represented as pairs `(re, im)`) with `FiberBundle` / `VectorBundle ℂ` instances.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Finite-Dimensional CLM Continuity and Orientation Negation -/

lemma continuousOn_clm_fin_of_cols {B R : Type} [TopologicalSpace B] [RCLike R] {r : ℕ}
    {S : Set B} {g : B → ((Fin r → R) →L[R] (Fin r → R))}
    (hg : ∀ j : Fin r, ContinuousOn (fun b => g b (Pi.single j 1)) S) :
    ContinuousOn g S := by
  let fromCols : (Fin r → (Fin r → R)) →ₗ[R] ((Fin r → R) →L[R] (Fin r → R)) :=
    { toFun := fun cols => LinearMap.toContinuousLinearMap
        { toFun := fun v => ∑ j : Fin r, v j • cols j
          map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply, smul_assoc, Finset.smul_sum] }
      map_add' := fun c₁ c₂ => ContinuousLinearMap.ext fun v => by
        change ∑ j, v j • (c₁ j + c₂ j) = (∑ j, v j • c₁ j) + ∑ j, v j • c₂ j
        simp only [smul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => ContinuousLinearMap.ext fun v => by
        change ∑ j, v j • (a • c j) = a • ∑ j, v j • c j
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
  have hcont : Continuous fromCols := fromCols.continuous_of_finiteDimensional
  have hpi : ContinuousOn (fun b j => g b (Pi.single j 1)) S := continuousOn_pi.mpr hg
  refine (hcont.comp_continuousOn hpi).congr fun b _ => ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : R) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul]; rfl

lemma vectorBundleReal_of_complex_fin {B : Type} [TopologicalSpace B] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle (Fin r → ℂ) E] [VectorBundle ℂ (Fin r → ℂ) E] :
    VectorBundle ℝ (Fin r → ℂ) E := by
  have toReal : ∀ T : Bundle.Trivialization (Fin r → ℂ) (Bundle.TotalSpace.proj : Bundle.TotalSpace (Fin r → ℂ) E → B),
      T.IsLinear ℂ → T.IsLinear ℝ := fun T _ =>
    ⟨fun b hb => ⟨(T.linear ℂ hb).map_add, fun c v => by
      change (T (Bundle.TotalSpace.mk' _ b (c • v))).2 = c • (T (Bundle.TotalSpace.mk' _ b v)).2
      rw [← algebraMap_smul ℂ c v, ← algebraMap_smul ℂ c (T (Bundle.TotalSpace.mk' _ b v)).2]
      exact (T.linear ℂ hb).map_smul (algebraMap ℝ ℂ c) v⟩⟩
  let restrictL : ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) →ₗ[ℝ] ((Fin r → ℂ) →L[ℝ] (Fin r → ℂ)) :=
    { toFun := fun L => L.restrictScalars ℝ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hrc : Continuous restrictL := restrictL.continuous_of_finiteDimensional
  exact
    { trivialization_linear' := fun T hT => toReal T (VectorBundle.trivialization_linear' (R := ℂ) (F := Fin r → ℂ) (E := E) T)
      continuousOn_coordChange' := fun T₁ T₂ h₁ h₂ => by
        have _ : T₁.IsLinear ℂ := VectorBundle.trivialization_linear' (R := ℂ) (F := Fin r → ℂ) (E := E) T₁
        have _ : T₂.IsLinear ℂ := VectorBundle.trivialization_linear' (R := ℂ) (F := Fin r → ℂ) (E := E) T₂
        have _ : T₁.IsLinear ℝ := toReal T₁ inferInstance; have _ : T₂.IsLinear ℝ := toReal T₂ inferInstance
        refine (hrc.comp_continuousOn (VectorBundle.continuousOn_coordChange' (R := ℂ) (F := Fin r → ℂ) (E := E) T₁ T₂)).congr fun b hb =>
          ContinuousLinearMap.ext fun w => ?_
        change (T₁.coordChangeL ℝ T₂ b) w = (T₁.coordChangeL ℂ T₂ b) w
        rw [Bundle.Trivialization.coordChangeL_apply T₁ T₂ hb, Bundle.Trivialization.coordChangeL_apply T₁ T₂ hb] }

/-- Reversing orientation on a real vector bundle negates its integral Euler class. -/
def BundleOrientation.neg {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) :
    BundleOrientation E eF h0 where
  ori b := -O.ori b
  local_compat b₀ := by
    rcases O.local_compat b₀ with ⟨t, _, s, hb, hs, hc⟩
    refine ⟨t, inferInstance, -s, hb, by rcases hs with rfl | rfl <;> simp, fun b htb => ?_⟩
    rw [hc b htb, neg_zsmul]

lemma eulerClassGen_neg {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) :
    eulerClassGen O.neg = -eulerClassGen O := by
  have hthom : intThomClassGen O.neg = -intThomClassGen O :=
    (intThomClassGen_unique O.neg (-intThomClassGen O) fun b => by
      rw [map_neg, intThomClassGen_fiber]; rfl).symm
  unfold eulerClassGen; rw [hthom, map_neg, map_neg]

/-! ### 2. Conjugate Complex Vector Bundles and `c_k(Ē) = (-1)^k c_k(E)` -/

/-- Wrapper equipping a complex vector space with the conjugate `ℂ`-scalar multiplication `c •_conj v = star c • v`. -/
@[ext]
structure ConjFiber (X : Type) where
  val : X

instance instAddCommGroupConjFiber (X : Type) [AddCommGroup X] : AddCommGroup (ConjFiber X) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ConjFiber.ext (add_assoc _ _ _)
  zero_add _ := ConjFiber.ext (zero_add _)
  add_zero _ := ConjFiber.ext (add_zero _)
  neg_add_cancel _ := ConjFiber.ext (neg_add_cancel _)
  add_comm _ _ := ConjFiber.ext (add_comm _ _)
  nsmul_zero _ := ConjFiber.ext (zero_nsmul _)
  nsmul_succ _ _ := ConjFiber.ext (succ_nsmul _ _)
  zsmul_zero' _ := ConjFiber.ext (zero_zsmul _)
  zsmul_succ' n x := ConjFiber.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ConjFiber.ext (SubNegMonoid.zsmul_neg' n x.val)

instance instTopologicalSpaceConjFiber (X : Type) [TopologicalSpace X] : TopologicalSpace (ConjFiber X) :=
  TopologicalSpace.induced ConjFiber.val inferInstance

instance instModuleRealConjFiber (X : Type) [AddCommGroup X] [Module ℝ X] : Module ℝ (ConjFiber X) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ConjFiber.ext (one_smul _ _)
  mul_smul _ _ _ := ConjFiber.ext (mul_smul _ _ _)
  smul_zero _ := ConjFiber.ext (smul_zero _)
  smul_add _ _ _ := ConjFiber.ext (smul_add _ _ _)
  add_smul _ _ _ := ConjFiber.ext (add_smul _ _ _)
  zero_smul _ := ConjFiber.ext (zero_smul _ _)

instance instModuleComplexConjFiber (X : Type) [AddCommGroup X] [Module ℂ X] : Module ℂ (ConjFiber X) where
  smul c x := ⟨star c • x.val⟩
  one_smul _ := ConjFiber.ext (by change star (1 : ℂ) • _ = _; simp)
  mul_smul c₁ c₂ x := ConjFiber.ext (by
    change star (c₁ * c₂) • x.val = star c₁ • (star c₂ • x.val); rw [star_mul', mul_smul])
  smul_zero c := ConjFiber.ext (by change star c • (0 : X) = 0; exact smul_zero _)
  smul_add c x y := ConjFiber.ext (by change star c • (x.val + y.val) = _; exact smul_add _ _ _)
  add_smul c₁ c₂ x := ConjFiber.ext (by
    change star (c₁ + c₂) • x.val = star c₁ • x.val + star c₂ • x.val; rw [star_add, add_smul])
  zero_smul x := ConjFiber.ext (by change star (0 : ℂ) • x.val = 0; simp)

instance instIsScalarTowerConjFiber (X : Type) [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] :
    IsScalarTower ℝ ℂ (ConjFiber X) :=
  ⟨fun r c x => congrArg ConjFiber.mk (by
    change star (r • c) • x.val = r • (star c • x.val)
    rw [star_smul, star_trivial, smul_assoc])⟩

/-- Fiberwise complex conjugate bundle `Ē` of a complex vector bundle `E → B`. -/
abbrev ConjBundle {B : Type} (E : B → Type) : B → Type := fun b => ConjFiber (E b)

/-- Total-space topology on `ConjBundle E` (modeled on `Fin r → ℂ`) induced by `⟨b, ⟨v⟩⟩ ↦ ⟨b, v⟩`. -/
@[instance_reducible]
def instTopologicalSpaceConjTotal {B F : Type} {r : ℕ} (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] :
    TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) (ConjBundle E)) :=
  TopologicalSpace.induced (fun x : Bundle.TotalSpace (Fin r → ℂ) (ConjBundle E) =>
    Bundle.TotalSpace.mk' F x.1 x.2.val) inferInstance

/-- Local trivialization of `ConjBundle E` induced by a `ℂ`-linear trivialization `t` of `E`. -/
def conjTriv {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ] :
    letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
    Bundle.Trivialization (Fin r → ℂ) (Bundle.TotalSpace.proj : Bundle.TotalSpace (Fin r → ℂ) (ConjBundle E) → B) := by
  letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
  let toOrig : Bundle.TotalSpace (Fin r → ℂ) (ConjBundle E) → Bundle.TotalSpace F E :=
    fun x => Bundle.TotalSpace.mk' F x.1 x.2.val
  have htoOrig : Continuous toOrig := continuous_induced_dom
  exact
    { toFun := fun x => (x.1, fun i => star (eF (t (toOrig x)).2 i))
      invFun := fun p => Bundle.TotalSpace.mk' (Fin r → ℂ) p.1 ⟨t.symm p.1 (eF.symm (fun i => star (p.2 i)))⟩
      source := Bundle.TotalSpace.proj ⁻¹' t.baseSet
      target := t.baseSet ×ˢ Set.univ
      map_source' := fun x hx => ⟨hx, trivial⟩
      map_target' := fun p hp => hp.1
      left_inv' := fun x hx => Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg ConjFiber.mk (by
        have h1 : (fun i => star (star (eF (t (toOrig x)).2 i))) = eF (t (toOrig x)).2 := funext fun i => star_star _
        rw [h1, eF.symm_apply_apply]; exact t.symm_apply_apply_mk hx x.2.val)))
      right_inv' := fun ⟨b, w⟩ ⟨hb, _⟩ => Prod.ext rfl (funext fun i => by
        change star (eF (t (Bundle.TotalSpace.mk' F b (t.symm b (eF.symm (fun j => star (w j)))))).2 i) = w i
        rw [t.apply_mk_symm hb, eF.apply_symm_apply, star_star])
      open_source := t.open_baseSet.preimage ((FiberBundle.continuous_proj F E).comp htoOrig)
      open_target := t.open_baseSet.prod isOpen_univ
      continuousOn_toFun := ((FiberBundle.continuous_proj F E).comp htoOrig).continuousOn.prodMk
        (continuousOn_pi.mpr fun i => Complex.continuous_conj.comp_continuousOn
          ((continuous_apply i).comp_continuousOn (eF.continuous.comp_continuousOn
            ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp htoOrig.continuousOn
              (fun _ hx => t.mem_source.mpr hx)))))
      continuousOn_invFun := (IsInducing.mk (f := toOrig) rfl).continuousOn_iff.mpr <|
        (t.continuousOn_invFun.comp (continuousOn_fst.prodMk (eF.symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun i => Complex.continuous_conj.comp_continuousOn
            ((continuous_apply i).comp_continuousOn continuousOn_snd))))
          (fun p hp => t.mem_target.mpr hp.1)).congr fun p hp => t.mk_symm hp.1 _
      baseSet := t.baseSet
      open_baseSet := t.open_baseSet
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }

lemma conjTriv_isLinear {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ] :
    letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
    (conjTriv eF t).IsLinear ℂ := by
  let _ := instTopologicalSpaceConjTotal (F := F) (r := r) E
  exact ⟨fun b hb =>
    { map_add := fun x y => funext fun i => by
        change star (eF (t ⟨b, x.val + y.val⟩).2 i) = star (eF (t ⟨b, x.val⟩).2 i) + star (eF (t ⟨b, y.val⟩).2 i)
        rw [← t.linearEquivAt_apply (R := ℂ) b hb, map_add, map_add, Pi.add_apply, star_add,
          t.linearEquivAt_apply (R := ℂ) b hb, t.linearEquivAt_apply (R := ℂ) b hb]
      map_smul := fun c x => funext fun i => by
        change star (eF (t ⟨b, star c • x.val⟩).2 i) = c * star (eF (t ⟨b, x.val⟩).2 i)
        rw [← t.linearEquivAt_apply (R := ℂ) b hb, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
          star_mul', star_star, t.linearEquivAt_apply (R := ℂ) b hb] }⟩

@[instance_reducible]
def instFiberBundleConj {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
    FiberBundle (Fin r → ℂ) (ConjBundle E) := by
  letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
  exact
    { totalSpaceMk_isInducing' := fun b => by
        have h1 : IsInducing (fun x : Bundle.TotalSpace (Fin r → ℂ) (ConjBundle E) =>
            Bundle.TotalSpace.mk' F x.1 x.2.val) := IsInducing.mk rfl
        have h2 : IsInducing (fun v : ConjBundle E b => Bundle.TotalSpace.mk' F b v.val) :=
          (FiberBundle.totalSpaceMk_isInducing F E b).comp (IsInducing.mk rfl)
        exact h1.of_comp_iff.mp h2
      trivializationAtlas' := {T | ∃ b : B, T = conjTriv eF (trivializationAt F E b)}
      trivializationAt' := fun b => conjTriv eF (trivializationAt F E b)
      mem_baseSet_trivializationAt' := fun b => mem_baseSet_trivializationAt F E b
      trivialization_mem_atlas' := fun b => ⟨b, rfl⟩ }

theorem instVectorBundleComplexConj {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
    letI := instFiberBundleConj E eF
    VectorBundle ℂ (Fin r → ℂ) (ConjBundle E) := by
  let _ := instTopologicalSpaceConjTotal (F := F) (r := r) E
  let _ := instFiberBundleConj E eF
  exact
    { trivialization_linear' := fun T hT => by rcases hT.out with ⟨_, hT⟩; rw [hT]; exact conjTriv_isLinear eF _
      continuousOn_coordChange' := fun T₁ T₂ h₁ h₂ => by
        rcases h₁.out with ⟨b₁, h₁⟩; rcases h₂.out with ⟨b₂, h₂⟩; subst h₁; subst h₂
        have _ := conjTriv_isLinear eF (trivializationAt F E b₁); have _ := conjTriv_isLinear eF (trivializationAt F E b₂)
        refine continuousOn_clm_fin_of_cols fun j => ?_
        have hcont : ContinuousOn (fun b => (conjTriv eF (trivializationAt F E b₂)
            ((conjTriv eF (trivializationAt F E b₁)).invFun (b, Pi.single j (1 : ℂ)))).2)
            ((conjTriv eF (trivializationAt F E b₁)).baseSet ∩ (conjTriv eF (trivializationAt F E b₂)).baseSet) :=
          (continuous_snd.comp_continuousOn (conjTriv eF (trivializationAt F E b₂)).continuousOn_toFun).comp
            ((conjTriv eF (trivializationAt F E b₁)).continuousOn_invFun.comp
              (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h.1, trivial⟩)) (fun _ h => h.2)
        refine hcont.congr fun b hb => ?_
        let T1 := conjTriv eF (trivializationAt F E b₁)
        let T2 := conjTriv eF (trivializationAt F E b₂)
        change T1.coordChangeL ℂ T2 b (Pi.single j 1) = (T2 (T1.invFun (b, Pi.single j 1))).2
        rw [Bundle.Trivialization.coordChangeL_apply T1 T2 hb, T1.mk_symm hb.1]; rfl }

/-- **Chern Classes of a Conjugate Bundle:** `c_k(Ē) = (-1)^k • c_k(E)`. -/
theorem chernClassGen_conj {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (k : ℕ) :
    letI := instTopologicalSpaceConjTotal (F := F) (r := r) E
    letI := instFiberBundleConj E eF
    letI := instVectorBundleComplexConj E eF
    letI := vectorBundleReal_of_complex_fin (r := r) (ConjBundle E)
    chernClassGen (ConjBundle E) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ)) k =
      (-1 : ℤ) ^ k • chernClassGen E eF k := by
  let _ := instTopologicalSpaceConjTotal (F := F) (r := r) E
  let _ := instFiberBundleConj E eF
  let _ := instVectorBundleComplexConj E eF
  let _ := vectorBundleReal_of_complex_fin (r := r) (ConjBundle E)
  cases r with
  | zero =>
    cases k with
    | zero => simp [chernClassGen_zero]
    | succ k' => rw [chernClassGen_gt _ _ (Nat.zero_lt_succ k'), chernClassGen_gt _ _ (Nat.zero_lt_succ k'), zsmul_zero]
  | succ n =>
    let Fb := Fin (n + 1) → ℂ; let eFb := ContinuousLinearEquiv.refl ℂ Fb
    let toOrig : C(Bundle.TotalSpace Fb (ConjBundle E), Bundle.TotalSpace F E) :=
      ⟨fun x => Bundle.TotalSpace.mk' F x.1 x.2.val, continuous_induced_dom⟩
    let fℙ : C(ComplexProjBundle Fb (ConjBundle E), ComplexProjBundle F E) :=
      ⟨Quotient.lift (fun p => Quotient.mk (complexProjBundleSetoid F E) ⟨toOrig p.1, fun h0 => p.2 (ConjFiber.ext h0)⟩)
        fun p q ⟨c, hc⟩ => Quotient.sound ⟨Units.mk0 (star (c : ℂ)) (star_ne_zero.mpr c.ne_zero), by
          exact congrArg toOrig hc⟩,
        (continuous_quotient_mk'.comp ((toOrig.continuous.comp continuous_subtype_val).subtype_mk _)).quotient_lift _⟩
    have hfℙ_proj : ∀ ℓ, projBundleProj F E (fℙ ℓ) = projBundleProj Fb (ConjBundle E) ℓ :=
      fun ℓ => Quotient.inductionOn' ℓ fun _ => rfl
    have hconj_t : intTopCohomologyMap fℙ 2 (projBundleClass E eF) = -projBundleClass (ConjBundle E) eFb := by
      let _ := compactSpace_complexProjBundle (E := E) eF
      let _ := compactSpace_complexProjBundle (E := ConjBundle E) eFb
      let _ := instFiberBundleTautLine E eF; let _ := instVectorBundleComplexTautLine E eF; let _ := instVectorBundleRealTautLine E eF
      let _ := instFiberBundleTautLine (ConjBundle E) eFb; let _ := instVectorBundleComplexTautLine (ConjBundle E) eFb
      let _ := instVectorBundleRealTautLine (ConjBundle E) eFb
      have hmk : ∀ {b₁ b₂ : B} (h : b₁ = b₂) (u : E b₂),
          Bundle.TotalSpace.mk' F b₁ (h.symm ▸ u) = Bundle.TotalSpace.mk' F b₂ u := fun h _ => by subst h; rfl
      have hcont : ∀ {b₁ b₂ : B} (h : b₁ = b₂),
          Continuous (fun u : E b₂ => (h.symm ▸ u : E b₁)) := fun h => by subst h; exact continuous_id
      have hnz : ∀ {b₁ b₂ : B} (h : b₁ = b₂) (u : E b₂), (h.symm ▸ u : E b₁) = 0 → u = 0 := fun h _ hu => by subst h; exact hu
      have hzero : ∀ {b₁ b₂ : B} (h : b₁ = b₂), (h.symm ▸ (0 : E b₂) : E b₁) = 0 := fun h => by subst h; rfl
      have hsm : ∀ {b₁ b₂ : B} (h : b₁ = b₂) (c : ℂ) (u₁ u₂ : E b₂), u₁ = c • u₂ → (h.symm ▸ u₁ : E b₁) = c • (h.symm ▸ u₂ : E b₁) :=
        fun h _ _ _ hu => by subst h; exact hu
      let castE : ∀ ℓ, E (projBundleProj Fb (ConjBundle E) ℓ) → E (projBundleProj F E (fℙ ℓ)) :=
        fun ℓ w => (hfℙ_proj ℓ).symm ▸ w
      have hmem : ∀ (ℓ : ComplexProjBundle Fb (ConjBundle E)) (v : TautLineBundle Fb (ConjBundle E) ℓ),
          castE ℓ v.1.val ∈ tautLineSubmodule F E (fℙ ℓ) := fun ℓ ⟨v, ⟨p, c, hp, hvc⟩⟩ => by
        refine ⟨⟨toOrig p.1, fun h0 => p.2 (ConjFiber.ext h0)⟩, star c, by rw [← hp]; rfl, ?_⟩
        rw [hmk (hfℙ_proj ℓ) v.val]; exact congrArg toOrig hvc
      let φL : C(Bundle.TotalSpace ℂ (TautLineBundle Fb (ConjBundle E)), Bundle.TotalSpace ℂ (TautLineBundle F E)) :=
        ⟨fun x => Bundle.TotalSpace.mk' ℂ (fℙ x.1) ⟨castE x.1 x.2.1.val, hmem x.1 x.2⟩,
          continuous_induced_rng.mpr (by
            have hfun : (fun x : Bundle.TotalSpace ℂ (TautLineBundle Fb (ConjBundle E)) =>
                tautLineEmbed F E (Bundle.TotalSpace.mk' ℂ (fℙ x.1) ⟨castE x.1 x.2.1.val, hmem x.1 x.2⟩)) =
                fun x => (fℙ x.1, toOrig (tautLineEmbed Fb (ConjBundle E) x).2) :=
              funext fun x => Prod.ext rfl (hmk (hfℙ_proj x.1) x.2.1.val)
            change Continuous (fun x : Bundle.TotalSpace ℂ (TautLineBundle Fb (ConjBundle E)) =>
              tautLineEmbed F E (Bundle.TotalSpace.mk' ℂ (fℙ x.1) ⟨castE x.1 x.2.1.val, hmem x.1 x.2⟩))
            rw [hfun]
            exact (fℙ.continuous.comp (continuous_fst.comp (continuous_induced_dom (f := tautLineEmbed Fb (ConjBundle E))))).prodMk
              (toOrig.continuous.comp (continuous_snd.comp (continuous_induced_dom (f := tautLineEmbed Fb (ConjBundle E))))))⟩
      let φfib : ∀ ℓ, C(TautLineBundle Fb (ConjBundle E) ℓ, TautLineBundle F E (fℙ ℓ)) := fun ℓ =>
        ⟨fun v => ⟨castE ℓ v.1.val, hmem ℓ v⟩,
          ((hcont (hfℙ_proj ℓ)).comp (continuous_induced_dom.comp continuous_subtype_val)).subtype_mk _⟩
      have hφfib_nz : ∀ ℓ, Set.MapsTo (φfib ℓ) {v | v ≠ 0} {v | v ≠ 0} := fun ℓ v hv h0 =>
        hv (Subtype.ext (ConjFiber.ext (hnz (hfℙ_proj ℓ) v.1.val (congrArg Subtype.val h0))))
      let e1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
      have hori : ∀ ℓ, intTopRelCohomologyMap (φfib ℓ) (hφfib_nz ℓ) 2
          ((complexBundleOrientation (TautLineBundle F E) e1).ori (fℙ ℓ)) =
          ((complexBundleOrientation (TautLineBundle Fb (ConjBundle E)) e1).neg).ori ℓ := fun ℓ => by
        let tE := trivializationAt ℂ (TautLineBundle F E) (fℙ ℓ)
        let tB := trivializationAt ℂ (TautLineBundle Fb (ConjBundle E)) ℓ
        have hE := mem_baseSet_trivializationAt ℂ (TautLineBundle F E) (fℙ ℓ)
        have hB := mem_baseSet_trivializationAt ℂ (TautLineBundle Fb (ConjBundle E)) ℓ
        rw [complexBundleOrientation_ori_eq_of_triv e1 tE (fℙ ℓ) hE]
        change _ = -((complexBundleOrientation (TautLineBundle Fb (ConjBundle E)) e1).ori ℓ)
        rw [complexBundleOrientation_ori_eq_of_triv e1 tB ℓ hB]
        let gE : C(TautLineBundle F E (fℙ ℓ), Fin 1 → ℂ) :=
          ⟨fun v => e1 (tE (Bundle.TotalSpace.mk' ℂ (fℙ ℓ) v)).2,
            e1.continuous.comp ((continuous_snd.comp_continuousOn tE.continuousOn_toFun).comp_continuous
              (FiberBundle.continuous_totalSpaceMk ℂ (TautLineBundle F E) (fℙ ℓ)) (fun _ => by rw [tE.mem_source]; exact hE))⟩
        have hgE : Set.MapsTo gE {v | v ≠ 0} (complexNonzero 1) := fun v hv => by
          change e1 (tE (Bundle.TotalSpace.mk' ℂ (fℙ ℓ) v)).2 ≠ 0
          rw [← tE.linearEquivAt_apply (R := ℂ) (fℙ ℓ) hE v]; exact e1.map_ne_zero_iff.mpr ((tE.linearEquivAt ℂ (fℙ ℓ) hE).map_ne_zero_iff.mpr hv)
        let gB : C(TautLineBundle Fb (ConjBundle E) ℓ, Fin 1 → ℂ) :=
          ⟨fun v => e1 (tB (Bundle.TotalSpace.mk' ℂ ℓ v)).2,
            e1.continuous.comp ((continuous_snd.comp_continuousOn tB.continuousOn_toFun).comp_continuous
              (FiberBundle.continuous_totalSpaceMk ℂ (TautLineBundle Fb (ConjBundle E)) ℓ) (fun _ => by rw [tB.mem_source]; exact hB))⟩
        have hgB : Set.MapsTo gB {v | v ≠ 0} (complexNonzero 1) := fun v hv => by
          change e1 (tB (Bundle.TotalSpace.mk' ℂ ℓ v)).2 ≠ 0
          rw [← tB.linearEquivAt_apply (R := ℂ) ℓ hB v]; exact e1.map_ne_zero_iff.mpr ((tB.linearEquivAt ℂ ℓ hB).map_ne_zero_iff.mpr hv)
        let a : ℂ := (tE (Bundle.TotalSpace.mk' ℂ (fℙ ℓ) (φfib ℓ ((tB.linearEquivAt ℂ ℓ hB).symm 1)))).2
        have ha : a ≠ 0 := by
          have h1 : φfib ℓ ((tB.linearEquivAt ℂ ℓ hB).symm 1) ≠ 0 :=
            hφfib_nz ℓ ((tB.linearEquivAt ℂ ℓ hB).symm.map_ne_zero_iff.mpr one_ne_zero)
          change (tE (Bundle.TotalSpace.mk' ℂ (fℙ ℓ) (φfib ℓ ((tB.linearEquivAt ℂ ℓ hB).symm 1)))).2 ≠ 0
          rw [← tE.linearEquivAt_apply (R := ℂ) (fℙ ℓ) hE]; exact (tE.linearEquivAt ℂ (fℙ ℓ) hE).map_ne_zero_iff.mpr h1
        let mulA : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
          { toFun := fun w => a • w, invFun := fun w => a⁻¹ • w
            left_inv := fun w => by simp [smul_smul, inv_mul_cancel₀ ha]
            right_inv := fun w => by simp [smul_smul, mul_inv_cancel₀ ha]
            map_add' := fun _ _ => smul_add _ _ _, map_smul' := fun _ _ => smul_comm _ _ _ }
        let conj1 : C(Fin 1 → ℂ, Fin 1 → ℂ) := ⟨fun z i => star (z i), continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)⟩
        have hconj1_nz : Set.MapsTo conj1 (complexNonzero 1) (complexNonzero 1) :=
          fun _ hz h0 => hz (funext fun i => star_eq_zero.mp (congrFun h0 i))
        have hcomp_pt : ∀ v : TautLineBundle Fb (ConjBundle E) ℓ, gE (φfib ℓ v) = mulA (conj1 (gB v)) := fun v => by
          let z : ℂ := (tB.linearEquivAt ℂ ℓ hB) v
          have hv : v = z • (tB.linearEquivAt ℂ ℓ hB).symm 1 := by
            apply (tB.linearEquivAt ℂ ℓ hB).injective; rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
          have hφv : φfib ℓ v = star z • φfib ℓ ((tB.linearEquivAt ℂ ℓ hB).symm 1) :=
            Subtype.ext (hsm (hfℙ_proj ℓ) (star z) v.1.val ((tB.linearEquivAt ℂ ℓ hB).symm 1).1.val (by rw [hv]; rfl))
          ext i
          change e1 (tE (Bundle.TotalSpace.mk' ℂ (fℙ ℓ) (φfib ℓ v))).2 i = a * star (e1 (tB (Bundle.TotalSpace.mk' ℂ ℓ v)).2 i)
          rw [← tE.linearEquivAt_apply (R := ℂ) (fℙ ℓ) hE, hφv, map_smul, map_smul, tE.linearEquivAt_apply (R := ℂ) (fℙ ℓ) hE,
            ← tB.linearEquivAt_apply (R := ℂ) ℓ hB]
          exact mul_comm (star z) a
        have hstep1 := intTopRelCohomologyMap_comp_eq_ca (f := φfib ℓ) (g := gE)
          (hf := hφfib_nz ℓ) (hg := hgE)
          (h := (⟨mulA, mulA.toLinearMap.continuous_of_finiteDimensional⟩ : C(Fin 1 → ℂ, Fin 1 → ℂ)).comp (conj1.comp gB))
          (hh := fun _ hv => mulA.map_ne_zero_iff.mpr (hconj1_nz (hgB hv))) hcomp_pt 2 (intComplexStdThomClass 1)
        have hstep2 := intTopRelCohomologyMap_comp_eq_ca (f := conj1.comp gB)
          (g := (⟨mulA, mulA.toLinearMap.continuous_of_finiteDimensional⟩ : C(Fin 1 → ℂ, Fin 1 → ℂ)))
          (hf := fun _ hv => hconj1_nz (hgB hv)) (hg := fun _ hz => mulA.map_ne_zero_iff.mpr hz)
          (h := (⟨mulA, mulA.toLinearMap.continuous_of_finiteDimensional⟩ : C(Fin 1 → ℂ, Fin 1 → ℂ)).comp (conj1.comp gB))
          (hh := fun _ hv => mulA.map_ne_zero_iff.mpr (hconj1_nz (hgB hv))) (fun _ => rfl) 2 (intComplexStdThomClass 1)
        have hstep3 := intTopRelCohomologyMap_comp_eq_ca (f := gB) (g := conj1)
          (hf := hgB) (hg := hconj1_nz) (h := conj1.comp gB)
          (hh := fun _ hv => hconj1_nz (hgB hv)) (fun _ => rfl) 2 (intComplexStdThomClass 1)
        refine hstep1.trans (hstep2.symm.trans ?_)
        rw [complexLinearEquiv_action_intComplexStdThomClass mulA, ← hstep3,
          intComplexStdThomClass_conj 1, pow_one, neg_one_zsmul, map_neg]
      have heul := eulerClassGen_pullback
        (complexBundleOrientation (TautLineBundle F E) e1)
        (complexBundleOrientation (TautLineBundle Fb (ConjBundle E)) e1).neg
        fℙ φL (fun ⟨ℓ, _⟩ hv => hφfib_nz ℓ hv)
        (fun ℓ => Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (hzero (hfℙ_proj ℓ)))))
        φfib (fun _ _ => rfl) hφfib_nz hori
      rw [eulerClassGen_neg] at heul
      change intTopCohomologyMap fℙ 2 (-complexEulerClassGen (TautLineBundle F E) e1) =
        -(-complexEulerClassGen (TautLineBundle Fb (ConjBundle E)) e1)
      rw [map_neg]; exact congrArg Neg.neg heul
    symm
    refine chernClassGen_eq_of_relation (ConjBundle E) eFb (fun j => (-1 : ℤ) ^ j • chernClassGen E eF j)
      (by simp [chernClassGen_zero]) (fun j hj => by rw [chernClassGen_gt E eF hj, zsmul_zero]) ?_ k
    have hrel0 := congrArg (intTopCohomologyMap fℙ (2 * (n + 1))) (chernClassGen_relation E eF)
    rw [map_zero, chernPolyEval_pullback (projBundleProj F E) (projBundleProj Fb (ConjBundle E))
      (ContinuousMap.id B) fℙ hfℙ_proj (projBundleClass E eF) (-projBundleClass (ConjBundle E) eFb) hconj_t (n + 1)] at hrel0
    have hid : ∀ {m : ℕ} (z : IntTopCohomology B m), intTopCohomologyMap (ContinuousMap.id B) m z = z :=
      fun z => Quotient.inductionOn' z fun _ => rfl
    have hsmul : (-1 : ℤ) ^ (n + 1) • chernPolyEval (projBundleProj Fb (ConjBundle E)) (-projBundleClass (ConjBundle E) eFb) (n + 1)
        (fun j => intTopCohomologyMap (ContinuousMap.id B) (2 * j) (chernClassGen E eF j)) = 0 := by rw [hrel0, zsmul_zero]
    rw [← hsmul, chernPolyEval, chernPolyEval]
    have hsum_smul : ∀ (a : ℤ) (s : Finset (Fin (n + 2))) (g : Fin (n + 2) → IntTopCohomology (ComplexProjBundle Fb (ConjBundle E)) (2 * (n + 1))),
        a • ∑ i ∈ s, g i = ∑ i ∈ s, a • g i := fun _ _ _ => Finset.smul_sum
    rw [hsum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hid, intCupPow2_neg, map_zsmul, smul_smul]
    have hpow_eq : (-1 : ℤ) ^ (n + 1 - i.1) = (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ i.1 := by
      rw [← pow_add, show n + 1 + i.1 = (n + 1 - i.1) + 2 * i.1 by have := i.2; omega, pow_add, pow_mul]; norm_num
    rw [← hpow_eq]
    change intCohomologyCast _ _ ((-1 : ℤ) ^ (n + 1 - i.1) •
      intCup _ (intTopCohomologyMap (projBundleProj Fb (ConjBundle E)) (2 * (n + 1 - i.1)) (chernClassGen E eF (n + 1 - i.1)))
        (intCupPow2 (projBundleClass (ConjBundle E) eFb) i.1)) = _
    rw [map_zsmul]

/-! ### 3. Complexification of Real Vector Bundles -/

/-- Complexification `V ⊗_ℝ ℂ` of a real vector space `V`, represented as pairs `(re, im)`. -/
@[ext]
structure Complexify (X : Type) where
  re : X
  im : X

instance instAddCommGroupComplexify (X : Type) [AddCommGroup X] : AddCommGroup (Complexify X) where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  add_assoc _ _ _ := Complexify.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Complexify.ext (zero_add _) (zero_add _)
  add_zero _ := Complexify.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := Complexify.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Complexify.ext (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := Complexify.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Complexify.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Complexify.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := Complexify.ext (SubNegMonoid.zsmul_succ' n x.re) (SubNegMonoid.zsmul_succ' n x.im)
  zsmul_neg' n x := Complexify.ext (SubNegMonoid.zsmul_neg' n x.re) (SubNegMonoid.zsmul_neg' n x.im)

instance instTopologicalSpaceComplexify (X : Type) [TopologicalSpace X] : TopologicalSpace (Complexify X) :=
  TopologicalSpace.induced (fun z : Complexify X => (z.re, z.im)) inferInstance

instance instModuleRealComplexify (X : Type) [AddCommGroup X] [Module ℝ X] : Module ℝ (Complexify X) where
  smul r x := ⟨r • x.re, r • x.im⟩
  one_smul _ := Complexify.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Complexify.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Complexify.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Complexify.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Complexify.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Complexify.ext (zero_smul _ _) (zero_smul _ _)

instance instModuleComplexComplexify (X : Type) [AddCommGroup X] [Module ℝ X] : Module ℂ (Complexify X) where
  smul c x := ⟨c.re • x.re - c.im • x.im, c.im • x.re + c.re • x.im⟩
  one_smul x := Complexify.ext
    (by change (1 : ℂ).re • x.re - (1 : ℂ).im • x.im = x.re; simp)
    (by change (1 : ℂ).im • x.re + (1 : ℂ).re • x.im = x.im; simp)
  mul_smul c₁ c₂ x := Complexify.ext
    (by change (c₁ * c₂).re • x.re - (c₁ * c₂).im • x.im = c₁.re • (c₂.re • x.re - c₂.im • x.im) - c₁.im • (c₂.im • x.re + c₂.re • x.im)
        simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add, mul_smul]; abel)
    (by change (c₁ * c₂).im • x.re + (c₁ * c₂).re • x.im = c₁.im • (c₂.re • x.re - c₂.im • x.im) + c₁.re • (c₂.im • x.re + c₂.re • x.im)
        simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add, mul_smul]; abel)
  smul_zero c := Complexify.ext
    (by change c.re • (0 : X) - c.im • (0 : X) = 0; simp)
    (by change c.im • (0 : X) + c.re • (0 : X) = 0; simp)
  smul_add c x y := Complexify.ext
    (by change c.re • (x.re + y.re) - c.im • (x.im + y.im) = (c.re • x.re - c.im • x.im) + (c.re • y.re - c.im • y.im)
        simp only [smul_add]; abel)
    (by change c.im • (x.re + y.re) + c.re • (x.im + y.im) = (c.im • x.re + c.re • x.im) + (c.im • y.re + c.re • y.im)
        simp only [smul_add]; abel)
  add_smul c₁ c₂ x := Complexify.ext
    (by change (c₁ + c₂).re • x.re - (c₁ + c₂).im • x.im = (c₁.re • x.re - c₁.im • x.im) + (c₂.re • x.re - c₂.im • x.im)
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel)
    (by change (c₁ + c₂).im • x.re + (c₁ + c₂).re • x.im = (c₁.im • x.re + c₁.re • x.im) + (c₂.im • x.re + c₂.re • x.im)
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel)
  zero_smul x := Complexify.ext
    (by change (0 : ℂ).re • x.re - (0 : ℂ).im • x.im = 0; simp)
    (by change (0 : ℂ).im • x.re + (0 : ℂ).re • x.im = 0; simp)

instance instIsScalarTowerComplexify (X : Type) [AddCommGroup X] [Module ℝ X] : IsScalarTower ℝ ℂ (Complexify X) :=
  ⟨fun r c x => Complexify.ext
    (by change (r • c).re • x.re - (r • c).im • x.im = r • (c.re • x.re - c.im • x.im)
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, smul_sub, mul_smul])
    (by change (r • c).im • x.re + (r • c).re • x.im = r • (c.im • x.re + c.re • x.im)
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, smul_add, mul_smul])⟩

/-- Fiberwise complexification `E_ℂ` of a real vector bundle `E → B`. -/
abbrev ComplexifyBundle {B : Type} (E : B → Type) : B → Type := fun b => Complexify (E b)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
