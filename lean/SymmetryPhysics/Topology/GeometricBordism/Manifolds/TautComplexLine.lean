/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.ComplexProjBundle

/-!
# Tautological Complex Line Bundle and Hyperplane Class

This module constructs the tautological complex line bundle `TautLineBundle F E` (`𝒪_E(-1) → ℙ(E)`)
over the complex projective bundle `ℙ(E) = ComplexProjBundle F E`:
1. Fiber subspaces `tautLineSubmodule F E ℓ ⊆ E(π(ℓ))` and induced total-space topology via
   `tautLineEmbed F E : TotalSpace ℂ (TautLineBundle F E) → ℙ(E) × TotalSpace F E`.
2. Affine coordinate patches `tautLinePatch eF t i` and complex-linear local trivializations
   `tautLineTriv eF t i`, giving `FiberBundle ℂ`, `VectorBundle ℂ ℂ`, and `VectorBundle ℝ ℂ`.
3. The hyperplane class `projBundleClass E eF := -e(𝒪_E(-1)) ∈ H^2(ℙ(E); ℤ)` and its
   naturality under fiberwise `ℂ`-linear bundle morphisms.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

/-! ### 1. Tautological Subspaces and Total-Space Topology -/

/-- The 1-dimensional complex subspace `ℓ ⊆ E(π(ℓ))` corresponding to `ℓ ∈ ℙ(E)`. -/
def tautLineSubmodule {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E]
    (ℓ : ComplexProjBundle F E) : Submodule ℂ (E (projBundleProj F E ℓ)) where
  carrier := {v | ∃ (p : {p : Bundle.TotalSpace F E // p.2 ≠ 0}) (c : ℂ),
    Quotient.mk (complexProjBundleSetoid F E) p = ℓ ∧
    Bundle.TotalSpace.mk' F p.1.1 (c • p.1.2) = Bundle.TotalSpace.mk' F (projBundleProj F E ℓ) v}
  zero_mem' := ⟨ℓ.out, 0, Quotient.out_eq ℓ, by
    have hb : ℓ.out.1.1 = projBundleProj F E ℓ := congrArg (projBundleProj F E) (Quotient.out_eq ℓ)
    cases h : ℓ.out.1 with | mk b' v' =>
      simp only [h] at hb; subst hb; exact Bundle.TotalSpace.ext rfl (by simp)⟩
  add_mem' := by
    rintro u v ⟨p, c₁, hp, h1⟩ ⟨q, c₂, hq, h2⟩
    rcases Quotient.exact (hp.trans hq.symm) with ⟨u0, hu0⟩
    have hb1 : p.1.1 = projBundleProj F E ℓ := congrArg Bundle.TotalSpace.proj h1
    have hb2 : q.1.1 = projBundleProj F E ℓ := congrArg Bundle.TotalSpace.proj h2
    refine ⟨p, c₁ + c₂ * (u0 : ℂ), hp, ?_⟩
    rcases p with ⟨⟨b, pv⟩, hpv⟩; rcases q with ⟨⟨b', qv⟩, hqv⟩
    dsimp only at hb1 hb2; subst hb1; subst hb2
    have h1' : c₁ • pv = u := eq_of_heq (Bundle.TotalSpace.ext_iff.mp h1).2
    have h2' : c₂ • qv = v := eq_of_heq (Bundle.TotalSpace.ext_iff.mp h2).2
    have hu' : (u0 : ℂ) • pv = qv := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hu0).2
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (by change (c₁ + c₂ * (u0 : ℂ)) • pv = u + v; rw [add_smul, mul_smul, hu', h1', h2']))
  smul_mem' := by
    rintro a u ⟨p, c, hp, h1⟩
    refine ⟨p, a * c, hp, ?_⟩
    have hb : p.1.1 = projBundleProj F E ℓ := congrArg Bundle.TotalSpace.proj h1
    rcases p with ⟨⟨b, pv⟩, hpv⟩; dsimp only at hb; subst hb
    have h1' : c • pv = u := eq_of_heq (Bundle.TotalSpace.ext_iff.mp h1).2
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (by change (a * c) • pv = a • u; rw [mul_smul, h1']))

/-- Fiber of the tautological complex line bundle `𝒪_E(-1) → ℙ(E)`. -/
def TautLineBundle {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E]
    (ℓ : ComplexProjBundle F E) : Type :=
  ↥(tautLineSubmodule F E ℓ)

instance instAddCommGroupTautLine {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] (ℓ : ComplexProjBundle F E) :
    AddCommGroup (TautLineBundle F E ℓ) := inferInstanceAs (AddCommGroup ↥(tautLineSubmodule F E ℓ))

instance instModuleComplexTautLine {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] (ℓ : ComplexProjBundle F E) :
    Module ℂ (TautLineBundle F E ℓ) := inferInstanceAs (Module ℂ ↥(tautLineSubmodule F E ℓ))

instance instModuleRealTautLine {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] (ℓ : ComplexProjBundle F E) :
    Module ℝ (TautLineBundle F E ℓ) := Module.compHom (TautLineBundle F E ℓ) (algebraMap ℝ ℂ)

instance instIsScalarTowerTautLine {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] (ℓ : ComplexProjBundle F E) :
    IsScalarTower ℝ ℂ (TautLineBundle F E ℓ) :=
  ⟨fun r c x => by
    change ((r • c) • x) = (algebraMap ℝ ℂ r) • (c • x)
    rw [Algebra.smul_def, mul_smul]⟩

instance instTopologicalSpaceTautLineFiber {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] (ℓ : ComplexProjBundle F E) :
    TopologicalSpace (TautLineBundle F E ℓ) := inferInstanceAs (TopologicalSpace ↥(tautLineSubmodule F E ℓ))

/-- Ambient embedding `TotalSpace ℂ (TautLineBundle F E) → ℙ(E) × TotalSpace F E`. -/
def tautLineEmbed {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E]
    (x : Bundle.TotalSpace ℂ (TautLineBundle F E)) : ComplexProjBundle F E × Bundle.TotalSpace F E :=
  (x.1, Bundle.TotalSpace.mk' F (projBundleProj F E x.1) x.2.1)

instance instTopologicalSpaceTautLineTotal {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] :
    TopologicalSpace (Bundle.TotalSpace ℂ (TautLineBundle F E)) :=
  TopologicalSpace.induced (tautLineEmbed F E) inferInstance

/-! ### 2. Affine Coordinate Patches and Local Trivializations -/

/-- Open affine coordinate patch `U(t, i) ⊆ ℙ(E)` where the `i`-th coordinate of `eF ∘ t` is nonzero. -/
def tautLinePatch {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (i : Fin r) : Set (ComplexProjBundle F E) :=
  {ℓ | projBundleProj F E ℓ ∈ t.baseSet ∧
    ∀ p : {p : Bundle.TotalSpace F E // p.2 ≠ 0}, Quotient.mk _ p = ℓ → (eF (t p.1).2) i ≠ 0}

lemma isOpen_tautLinePatch {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (i : Fin r) : IsOpen (tautLinePatch eF t i) := by
  change IsOpen ((Quotient.mk (complexProjBundleSetoid F E)) ⁻¹' tautLinePatch eF t i)
  have hpre : (Quotient.mk (complexProjBundleSetoid F E)) ⁻¹' tautLinePatch eF t i =
      ({p | p.1.1 ∈ t.baseSet ∧ (eF (t p.1).2) i ≠ 0} : Set {p : Bundle.TotalSpace F E // p.2 ≠ 0}) := by
    ext p; constructor
    · rintro ⟨h, hall⟩; exact ⟨h, hall p rfl⟩
    · rintro ⟨hp, hi⟩; refine ⟨hp, fun q hq => ?_⟩
      rcases Quotient.exact hq with ⟨c, hc⟩
      have hb : q.1.1 = p.1.1 := show (Bundle.TotalSpace.mk' F q.1.1 (c • q.1.2)).proj = p.1.1 from congrArg Bundle.TotalSpace.proj hc
      have hq_base : q.1.1 ∈ t.baseSet := hb.symm ▸ hp
      have heq : (t (Bundle.TotalSpace.mk' F q.1.1 ((c : ℂ) • q.1.2))).2 = (t p.1).2 := by
        rw [← Units.smul_def, hc]
      rw [← t.linearEquivAt_apply (R := ℂ) q.1.1 hq_base, map_smul,
        t.linearEquivAt_apply (R := ℂ) q.1.1 hq_base] at heq
      intro h0; apply hi; rw [← heq, map_smul]; simp [h0]
  rw [hpre]
  have hU : IsOpen ((fun p : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => p.1) ⁻¹' t.source) :=
    t.open_source.preimage continuous_subtype_val
  have hcont : ContinuousOn (fun p : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => (eF (t p.1).2) i)
      ((fun p => p.1) ⁻¹' t.source) :=
    ((continuous_apply i).comp (eF.continuous.comp continuous_snd)).comp_continuousOn
      (t.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ h => h))
  have h2 := hcont.isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℂ)))
  have heq_set : ({p | p.1.1 ∈ t.baseSet ∧ (eF (t p.1).2) i ≠ 0} : Set {p : Bundle.TotalSpace F E // p.2 ≠ 0}) =
      ((fun p : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => p.1) ⁻¹' t.source) ∩
        ((fun p => (eF (t p.1).2) i) ⁻¹' ({z | z ≠ 0} : Set ℂ)) := by
    ext p; simp [t.mem_source]
  rw [heq_set]; exact h2

private lemma totalSpace_mk_cast {B F : Type} {E : B → Type} {b₁ b₂ : B} (h : b₁ = b₂) (v : E b₁) :
    Bundle.TotalSpace.mk' F b₁ v = Bundle.TotalSpace.mk' F b₂ (h ▸ v) := by
  subst h; rfl

private lemma isInducing_tautLineEmbed {B : Type} [TopologicalSpace B] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] :
    IsInducing (tautLineEmbed F E) := ⟨rfl⟩

/-- Lift `z : ℂ` into the fiber `TautLineBundle F E ℓ` over the patch `tautLinePatch eF t i`. -/
private def tautLineLift {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (i : Fin r) (ℓ : ComplexProjBundle F E) (z : ℂ) : TautLineBundle F E ℓ :=
  let p := ℓ.out
  have hp_eq : Quotient.mk _ p = ℓ := Quotient.out_eq ℓ
  have hb : p.1.1 = projBundleProj F E ℓ := congrArg (projBundleProj F E) hp_eq
  let c : ℂ := z / (eF (t p.1).2) i
  ⟨hb ▸ (c • p.1.2), ⟨p, c, hp_eq, totalSpace_mk_cast hb (c • p.1.2)⟩⟩

private lemma tautLineLift_mk {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (i : Fin r) {ℓ : ComplexProjBundle F E} (hℓ : ℓ ∈ tautLinePatch eF t i) (z : ℂ)
    (q : {p : Bundle.TotalSpace F E // p.2 ≠ 0}) (hq : Quotient.mk (complexProjBundleSetoid F E) q = ℓ) :
    Bundle.TotalSpace.mk' F (projBundleProj F E ℓ) (tautLineLift eF t i ℓ z).1 =
      Bundle.TotalSpace.mk' F q.1.1 ((z / (eF (t q.1).2) i) • q.1.2) := by
  unfold tautLineLift
  have hp_eq : Quotient.mk (complexProjBundleSetoid F E) ℓ.out = ℓ := Quotient.out_eq ℓ
  have hb : ℓ.out.1.1 = projBundleProj F E ℓ := congrArg (projBundleProj F E) hp_eq
  refine (totalSpace_mk_cast hb _).symm.trans ?_
  rcases Quotient.exact (hp_eq.trans hq.symm) with ⟨u, hu⟩
  have hbp : ℓ.out.1.1 = q.1.1 :=
    show (Bundle.TotalSpace.mk' F ℓ.out.1.1 (u • ℓ.out.1.2)).proj = q.1.1 from congrArg Bundle.TotalSpace.proj hu
  have hq_base : q.1.1 ∈ t.baseSet := by
    have : q.1.1 = projBundleProj F E ℓ := congrArg (projBundleProj F E) hq
    rw [this]; exact hℓ.1
  have hpi : (eF (t ℓ.out.1).2) i ≠ 0 := hℓ.2 ℓ.out hp_eq
  rcases q with ⟨⟨bq, vq⟩, hvq⟩
  generalize ℓ.out = p at hbp hu hpi
  rcases p with ⟨⟨bp, vp⟩, hvp⟩
  dsimp only at hbp hu hpi hq_base ⊢
  subst hbp
  have hvq' : (u : ℂ) • vp = vq := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hu).2
  have hcoord : (eF (t (Bundle.TotalSpace.mk' F bp vq)).2) i = (u : ℂ) * (eF (t (Bundle.TotalSpace.mk' F bp vp)).2) i := by
    rw [← hvq', ← t.linearEquivAt_apply (R := ℂ) bp hq_base, map_smul,
      t.linearEquivAt_apply (R := ℂ) bp hq_base, map_smul]; rfl
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change (z / (eF (t (Bundle.TotalSpace.mk' F bp vp)).2) i) • vp = (z / (eF (t (Bundle.TotalSpace.mk' F bp vq)).2) i) • vq
  rw [hcoord, ← hvq', smul_smul]; congr 1; field_simp [hpi, u.ne_zero]

/-- Local trivialization of `𝒪_E(-1) → ℙ(E)` over the open patch `tautLinePatch eF t i`. -/
def tautLineTriv {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (i : Fin r) : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ (TautLineBundle F E) → ComplexProjBundle F E) where
  toFun x := (x.1, (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) x.2.1)).2) i)
  invFun y := Bundle.TotalSpace.mk' ℂ y.1 (if y.1 ∈ tautLinePatch eF t i then tautLineLift eF t i y.1 y.2 else 0)
  source := Bundle.TotalSpace.proj ⁻¹' tautLinePatch eF t i
  target := tautLinePatch eF t i ×ˢ Set.univ
  map_source' _ hx := ⟨hx, trivial⟩
  map_target' _ hy := hy.1
  left_inv' x hx := by
    have hx' : x.1 ∈ tautLinePatch eF t i := hx
    dsimp only; rw [if_pos hx']
    refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
    rcases x.2.2 with ⟨⟨⟨bq, vq⟩, hvq⟩, c, hq, hqv⟩
    have hlift := tautLineLift_mk eF t i hx' ((eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) x.2.1)).2) i) ⟨⟨bq, vq⟩, hvq⟩ hq
    have hbq : bq = projBundleProj F E x.1 := congrArg (projBundleProj F E) hq
    have hqi : (eF (t (Bundle.TotalSpace.mk' F bq vq)).2) i ≠ 0 := hx'.2 ⟨⟨bq, vq⟩, hvq⟩ hq
    dsimp only at hbq hqv hlift hqi
    subst hbq
    have hx2 : c • vq = x.2.1 := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hqv).2
    have hcoord : (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) x.2.1)).2) i =
        c * (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) vq)).2) i := by
      rw [← hx2, ← t.linearEquivAt_apply (R := ℂ) (projBundleProj F E x.1) hx'.1, map_smul,
        t.linearEquivAt_apply (R := ℂ) (projBundleProj F E x.1) hx'.1, map_smul]; rfl
    have heq : (tautLineLift eF t i x.1 ((eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) x.2.1)).2) i)).1 =
        ((eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) x.2.1)).2) i /
          (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1) vq)).2) i) • vq :=
      eq_of_heq (Bundle.TotalSpace.ext_iff.mp hlift).2
    rw [heq, hcoord, mul_div_cancel_right₀ _ hqi, hx2]
  right_inv' y hy := by
    dsimp only; rw [if_pos hy.1]
    refine Prod.ext rfl ?_
    have hlift := tautLineLift_mk eF t i hy.1 y.2 y.1.out (Quotient.out_eq y.1)
    have hpi : (eF (t y.1.out.1).2) i ≠ 0 := hy.1.2 y.1.out (Quotient.out_eq y.1)
    have hb : y.1.out.1.1 ∈ t.baseSet := by
      have : y.1.out.1.1 = projBundleProj F E y.1 := congrArg (projBundleProj F E) (Quotient.out_eq y.1)
      rw [this]; exact hy.1.1
    change (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E y.1) (tautLineLift eF t i y.1 y.2).1)).2) i = y.2
    rw [hlift, ← t.linearEquivAt_apply (R := ℂ) _ hb, map_smul, t.linearEquivAt_apply (R := ℂ) _ hb, map_smul]
    exact div_mul_cancel₀ y.2 hpi
  open_source := (isOpen_tautLinePatch eF t i).preimage (continuous_fst.comp (isInducing_tautLineEmbed F E).continuous)
  open_target := (isOpen_tautLinePatch eF t i).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun x : Bundle.TotalSpace ℂ (TautLineBundle F E) => x.1)
        (Bundle.TotalSpace.proj ⁻¹' tautLinePatch eF t i) :=
      (continuous_fst.comp (isInducing_tautLineEmbed F E).continuous).continuousOn
    have h2 : ContinuousOn (fun x : Bundle.TotalSpace ℂ (TautLineBundle F E) =>
        (eF (t (tautLineEmbed F E x).2).2) i) (Bundle.TotalSpace.proj ⁻¹' tautLinePatch eF t i) :=
      ((continuous_apply i).comp (eF.continuous.comp continuous_snd)).comp_continuousOn
        (t.continuousOn_toFun.comp (continuous_snd.comp (isInducing_tautLineEmbed F E).continuous).continuousOn
          (fun x hx => by rw [t.mem_source]; exact hx.1))
    exact h1.prodMk h2
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let mkQ : {p : Bundle.TotalSpace F E // p.2 ≠ 0} → ComplexProjBundle F E :=
      Quotient.mk (complexProjBundleSetoid F E)
    have hq : IsQuotientMap (fun p : ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ =>
        (⟨(mkQ p.1.1, p.2), ⟨p.1.2, trivial⟩⟩ : ↥(tautLinePatch eF t i ×ˢ (Set.univ : Set ℂ)))) := by
      let f0 : ↥(mkQ ⁻¹' tautLinePatch eF t i) → ↥(tautLinePatch eF t i) :=
        fun p => ⟨mkQ p.1, p.2⟩
      have hopen : IsOpenMap f0 := by
        intro W hW; rw [isOpen_induced_iff] at hW ⊢; rcases hW with ⟨V, hV, rfl⟩
        have hU' : IsOpen (mkQ ⁻¹' tautLinePatch eF t i) :=
          (isOpen_tautLinePatch eF t i).preimage continuous_quotient_mk'
        refine ⟨mkQ '' (V ∩ mkQ ⁻¹' tautLinePatch eF t i),
          isOpenMap_projBundleMk _ (hV.inter hU'), ?_⟩
        ext ⟨ℓ, hℓ⟩
        exact ⟨fun ⟨p, ⟨hV, hU⟩, heq⟩ => ⟨⟨p, hU⟩, hV, Subtype.ext heq⟩,
          fun ⟨⟨p, hU⟩, hV, heq⟩ => ⟨p, ⟨hV, hU⟩, congrArg Subtype.val heq⟩⟩
      have hsurj : Function.Surjective f0 := fun ⟨ℓ, hℓ⟩ => by
        have hout : mkQ ℓ.out = ℓ := Quotient.out_eq ℓ
        exact ⟨⟨ℓ.out, by change mkQ ℓ.out ∈ tautLinePatch eF t i; rw [hout]; exact hℓ⟩, Subtype.ext hout⟩
      let e1 : ↥(tautLinePatch eF t i) × ℂ ≃ₜ ↥(tautLinePatch eF t i ×ˢ (Set.univ : Set ℂ)) :=
        { toFun := fun x => ⟨(x.1.1, x.2), ⟨x.1.2, trivial⟩⟩
          invFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
          continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val) }
      have hf0_cont : Continuous f0 := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
      have hq1 : IsQuotientMap (Prod.map f0 (id : ℂ → ℂ) :
          ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ → ↥(tautLinePatch eF t i) × ℂ) :=
        (hopen.prodMap IsOpenMap.id).isQuotientMap (hf0_cont.prodMap continuous_id)
          (hsurj.prodMap Function.surjective_id)
      exact e1.isQuotientMap.comp hq1
    rw [hq.continuous_iff, (isInducing_tautLineEmbed F E).continuous_iff]
    have hcont : Continuous (fun p : ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ =>
        (mkQ p.1.1, Bundle.TotalSpace.mk' F p.1.1.1.1 ((p.2 / (eF (t p.1.1.1).2) i) • p.1.1.1.2))) := by
      refine (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
      refine continuous_to_totalSpace_c
        (show Continuous fun p : ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ => p.1.1.1.1 from
          (FiberBundle.continuous_proj F E).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
        fun ⟨⟨q₀, hq₀⟩, z₀⟩ => by
          let t₀ := trivializationAt F E q₀.1.1
          let W0 : Set (↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ) := (fun p => p.1.1.1.1) ⁻¹' t₀.baseSet
          refine ⟨W0, t₀.open_baseSet.preimage ((FiberBundle.continuous_proj F E).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))),
            mem_baseSet_trivializationAt F E q₀.1.1, fun _ h => h, ?_⟩
          have hdenom : ContinuousOn (fun p : ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ => (eF (t p.1.1.1).2) i) W0 :=
            ((continuous_apply i).comp (eF.continuous.comp continuous_snd)).comp_continuousOn
              (t.continuousOn_toFun.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
                (fun p _ => by rw [t.mem_source]; exact p.1.2.1))
          have hcoef : ContinuousOn (fun p : ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ => p.2 / (eF (t p.1.1.1).2) i) W0 :=
            continuous_snd.continuousOn.div hdenom (fun p _ => p.1.2.2 p.1.1 rfl)
          have hvec : ContinuousOn (fun p : ↥(mkQ ⁻¹' tautLinePatch eF t i) × ℂ => (t₀ p.1.1.1).2) W0 :=
            continuous_snd.comp_continuousOn (t₀.continuousOn_toFun.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
              (fun p hp => by rw [t₀.mem_source]; exact hp))
          exact (hcoef.smul hvec).congr fun p hp => by
            change (t₀ (Bundle.TotalSpace.mk' F p.1.1.1.1 ((p.2 / (eF (t p.1.1.1).2) i) • p.1.1.1.2))).2 = _
            rw [← t₀.linearEquivAt_apply (R := ℂ) p.1.1.1.1 hp, map_smul, t₀.linearEquivAt_apply (R := ℂ) p.1.1.1.1 hp]; rfl
    refine hcont.congr fun ⟨⟨q, hq⟩, z⟩ => ?_
    have hq' : mkQ q ∈ tautLinePatch eF t i := hq
    change (mkQ q, Bundle.TotalSpace.mk' F q.1.1 ((z / (eF (t q.1).2) i) • q.1.2)) =
      (mkQ q, Bundle.TotalSpace.mk' F (projBundleProj F E (mkQ q))
        (if mkQ q ∈ tautLinePatch eF t i then tautLineLift eF t i (mkQ q) z else (0 : TautLineBundle F E (mkQ q))).1)
    rw [if_pos hq']
    exact Prod.ext rfl (tautLineLift_mk eF t i hq' z q rfl).symm
  baseSet := tautLinePatch eF t i
  open_baseSet := isOpen_tautLinePatch eF t i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

lemma tautLineTriv_isLinear {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (i : Fin r) : (tautLineTriv eF t i).IsLinear ℂ where
  linear ℓ hℓ :=
    { map_add := fun u v => by
        change (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E ℓ) (u.1 + v.1))).2) i = _
        rw [← t.linearEquivAt_apply (R := ℂ) (projBundleProj F E ℓ) hℓ.1, map_add, map_add,
          t.linearEquivAt_apply (R := ℂ) (projBundleProj F E ℓ) hℓ.1,
          t.linearEquivAt_apply (R := ℂ) (projBundleProj F E ℓ) hℓ.1]; rfl
      map_smul := fun c u => by
        change (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E ℓ) (c • u.1))).2) i = _
        rw [← t.linearEquivAt_apply (R := ℂ) (projBundleProj F E ℓ) hℓ.1, map_smul, map_smul,
          t.linearEquivAt_apply (R := ℂ) (projBundleProj F E ℓ) hℓ.1]; rfl }

/-! ### 3. FiberBundle, VectorBundle, and Hyperplane Class `t_E` -/

lemma tautLineBundle_cover {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (ℓ : ComplexProjBundle F E) :
    ∃ i : Fin r, ℓ ∈ tautLinePatch eF (trivializationAt F E (projBundleProj F E ℓ)) i := by
  let t := trivializationAt F E (projBundleProj F E ℓ)
  have hb : projBundleProj F E ℓ ∈ t.baseSet := mem_baseSet_trivializationAt F E (projBundleProj F E ℓ)
  set p := ℓ.out
  have hbp : p.1.1 = projBundleProj F E ℓ := congrArg (projBundleProj F E) (Quotient.out_eq ℓ)
  have hp_nz : eF (t p.1).2 ≠ 0 := by
    rw [← t.linearEquivAt_apply (R := ℂ) p.1.1 (hbp.symm ▸ hb)]
    exact eF.map_ne_zero_iff.mpr ((t.linearEquivAt ℂ p.1.1 (hbp.symm ▸ hb)).map_ne_zero_iff.mpr p.2)
  have hex : ∃ i : Fin r, (eF (t p.1).2) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hp_nz (funext hall)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hb, fun q hq => ?_⟩
  rcases Quotient.exact ((Quotient.out_eq ℓ).trans hq.symm) with ⟨c, hc⟩
  have heq : (t (Bundle.TotalSpace.mk' F p.1.1 ((c : ℂ) • p.1.2))).2 = (t q.1).2 := by
    rw [← Units.smul_def, hc]
  rw [← t.linearEquivAt_apply (R := ℂ) p.1.1 (hbp.symm ▸ hb), map_smul,
    t.linearEquivAt_apply (R := ℂ) p.1.1 (hbp.symm ▸ hb)] at heq
  rw [← heq, map_smul]; exact mul_ne_zero c.ne_zero hi

/-- `FiberBundle ℂ` structure on `𝒪_E(-1) → ℙ(E)`. -/
@[instance_reducible]
def instFiberBundleTautLine {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) : FiberBundle ℂ (TautLineBundle F E) where
  totalSpaceMk_isInducing' ℓ := by
    have h1 : IsInducing (tautLineEmbed F E) := isInducing_tautLineEmbed F E
    have h2 : IsInducing (fun v : TautLineBundle F E ℓ => (ℓ, Bundle.TotalSpace.mk' F (projBundleProj F E ℓ) v.1)) :=
      isInducing_const_prod.mpr ((FiberBundle.totalSpaceMk_isInducing F E (projBundleProj F E ℓ)).comp IsInducing.subtypeVal)
    exact h1.of_comp_iff.mp h2
  trivializationAtlas' := {T | ∃ (b : B) (i : Fin r), T = tautLineTriv eF (trivializationAt F E b) i}
  trivializationAt' ℓ := tautLineTriv eF (trivializationAt F E (projBundleProj F E ℓ)) (Classical.choose (tautLineBundle_cover eF ℓ))
  mem_baseSet_trivializationAt' ℓ := Classical.choose_spec (tautLineBundle_cover eF ℓ)
  trivialization_mem_atlas' ℓ := ⟨projBundleProj F E ℓ, Classical.choose (tautLineBundle_cover eF ℓ), rfl⟩

/-- `VectorBundle ℂ ℂ` structure on `𝒪_E(-1) → ℙ(E)`. -/
theorem instVectorBundleComplexTautLine {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    letI := instFiberBundleTautLine E eF; VectorBundle ℂ ℂ (TautLineBundle F E) := by
  let _ := instFiberBundleTautLine E eF
  exact
    { trivialization_linear' := fun T hT => by
        rcases hT.out with ⟨_, _, hT⟩; rw [hT]; exact tautLineTriv_isLinear eF _ _
      continuousOn_coordChange' := fun T₁ T₂ h₁ h₂ => by
        rcases h₁.out with ⟨b₁, i₁, h₁⟩; rcases h₂.out with ⟨b₂, i₂, h₂⟩
        subst h₁; subst h₂
        let t₁ := trivializationAt F E b₁; let t₂ := trivializationAt F E b₂
        let T1 := tautLineTriv eF t₁ i₁; let T2 := tautLineTriv eF t₂ i₂
        have hcont : ContinuousOn (fun ℓ : ComplexProjBundle F E => (T2 (T1.invFun (ℓ, (1 : ℂ)))).2)
            (T1.baseSet ∩ T2.baseSet) :=
          (continuous_snd.comp_continuousOn T2.continuousOn_toFun).comp
            (T1.continuousOn_invFun.comp (continuousOn_id.prodMk continuousOn_const)
              (fun ℓ hℓ => ⟨hℓ.1, trivial⟩))
            (fun ℓ hℓ => hℓ.2)
        have hscale : Continuous (fun z : ℂ => z • ContinuousLinearMap.id ℂ ℂ) :=
          continuous_id.smul continuous_const
        refine (hscale.comp_continuousOn hcont).congr fun ℓ hℓ => ?_
        apply ContinuousLinearMap.ext; intro w
        have := tautLineTriv_isLinear eF t₁ i₁; have := tautLineTriv_isLinear eF t₂ i₂
        let g : ℂ ≃ₗ[ℂ] ℂ := (T1.linearEquivAt ℂ ℓ hℓ.1).symm.trans (T2.linearEquivAt ℂ ℓ hℓ.2)
        have hcoord_eq : ∀ z : ℂ, (T2 (T1.invFun (ℓ, z))).2 = g z := fun z => by
          have h1 : T1.invFun (ℓ, z) = Bundle.TotalSpace.mk' ℂ ℓ ((T1.linearEquivAt ℂ ℓ hℓ.1).symm z) :=
            (T1.mk_symm hℓ.1 z).symm
          rw [h1, ← T2.linearEquivAt_apply (R := ℂ) ℓ hℓ.2]; rfl
        have hL : (T1.coordChangeL ℂ T2 ℓ) w = g w := by
          rw [Bundle.Trivialization.coordChangeL_apply T1 T2 hℓ]
          exact (congrArg (fun x => (T2 x).2) (T1.mk_symm hℓ.1 w)).trans (hcoord_eq w)
        change (T1.coordChangeL ℂ T2 ℓ) w = ((T2 (T1.invFun (ℓ, 1))).2) * w
        rw [hL, show w = w • (1 : ℂ) from ((smul_eq_mul w 1).trans (mul_one w)).symm, map_smul, ← hcoord_eq 1]
        simp [smul_eq_mul, mul_comm] }

/-- `VectorBundle ℝ ℂ` structure on `𝒪_E(-1) → ℙ(E)` obtained by restricting scalars to `ℝ`. -/
theorem instVectorBundleRealTautLine {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    letI := instFiberBundleTautLine E eF; VectorBundle ℝ ℂ (TautLineBundle F E) := by
  let _ := instFiberBundleTautLine E eF
  let _ := instVectorBundleComplexTautLine E eF
  have toRealLin : ∀ T : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ (TautLineBundle F E) → ComplexProjBundle F E),
      T.IsLinear ℂ → T.IsLinear ℝ := fun T _ =>
    ⟨fun ℓ hℓ => ⟨(T.linear ℂ hℓ).map_add, fun r v => (T.linear ℂ hℓ).map_smul (algebraMap ℝ ℂ r) v⟩⟩
  exact
    { trivialization_linear' := fun T hT =>
        toRealLin T (VectorBundle.trivialization_linear' (R := ℂ) (F := ℂ) (E := TautLineBundle F E) T)
      continuousOn_coordChange' := fun T₁ T₂ h₁ h₂ => by
        have hC1 : T₁.IsLinear ℂ := VectorBundle.trivialization_linear' (R := ℂ) (F := ℂ) (E := TautLineBundle F E) T₁
        have hC2 : T₂.IsLinear ℂ := VectorBundle.trivialization_linear' (R := ℂ) (F := ℂ) (E := TautLineBundle F E) T₂
        have _ : T₁.IsLinear ℝ := toRealLin T₁ hC1
        have _ : T₂.IsLinear ℝ := toRealLin T₂ hC2
        have hC := VectorBundle.continuousOn_coordChange' (R := ℂ) (F := ℂ) (E := TautLineBundle F E) T₁ T₂
        let restrictCLM : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
          LinearMap.mkContinuous
            { toFun := fun L => L.restrictScalars ℝ
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl } 1 fun L => by
              rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x => L.le_opNorm x
        refine (restrictCLM.continuous.comp_continuousOn hC).congr fun ℓ hℓ => ContinuousLinearMap.ext fun w => ?_
        change (T₁.coordChangeL ℝ T₂ ℓ) w = (T₁.coordChangeL ℂ T₂ ℓ) w
        rw [Bundle.Trivialization.coordChangeL_apply T₁ T₂ hℓ, Bundle.Trivialization.coordChangeL_apply T₁ T₂ hℓ] }

/-- The hyperplane class `t_E := -e(𝒪_E(-1)) ∈ H^2(ℙ(E); ℤ)` of a rank-`r` complex vector bundle. -/
def projBundleClass {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) : IntTopCohomology (ComplexProjBundle F E) 2 := by
  letI := compactSpace_complexProjBundle (E := E) eF
  letI := instFiberBundleTautLine E eF
  letI := instVectorBundleComplexTautLine E eF
  letI := instVectorBundleRealTautLine E eF
  exact -complexEulerClassGen (TautLineBundle F E) (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
