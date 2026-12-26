/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ComplexOrientation

/-!
# Complex Projective Bundles and Local Trivializations

This module constructs the complex projective bundle `ComplexProjBundle F E` (`ℙ(E) = (E \ 0)/ℂˣ`)
of any rank-`r` complex vector bundle `E → B`:
1. Quotient topology and openness of `E \ 0 → ℙ(E)` (`isOpenMap_projBundleMk`).
2. Continuous bundle projection `projBundleProj F E : C(ℙ(E), B)`.
3. Local product homeomorphisms `projBundleLocalHomeo eF t : π⁻¹(t.baseSet) ≃ₜ t.baseSet × ℂℙ^{r-1}`.
4. Compactness `compactSpace_complexProjBundle` of `ℙ(E)` over any compact base space `B`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Filter
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

/-! ### 1. Complex Projective Bundle `ComplexProjBundle F E` -/

/-- Equivalence relation on `E \ 0` identifying nonzero complex scalar multiples in the same fiber. -/
def complexProjBundleSetoid {B : Type} (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] :
    Setoid {p : Bundle.TotalSpace F E // p.2 ≠ 0} where
  r p q := ∃ c : ℂˣ, Bundle.TotalSpace.mk' F p.1.1 (c • p.1.2) = q.1
  iseqv :=
    ⟨fun _ => ⟨1, by rw [one_smul]⟩,
     fun {p q} ⟨c, h⟩ => by
       rcases p with ⟨⟨b, v⟩, hv⟩; rcases q with ⟨⟨b', w⟩, hw⟩
       have hb : b = b' := congrArg Bundle.TotalSpace.proj h; subst hb
       have h2 : c • v = w := eq_of_heq (Bundle.TotalSpace.ext_iff.mp h).2
       refine ⟨c⁻¹, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
       change c⁻¹ • w = v; rw [← h2, inv_smul_smul],
     fun {p q s} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => by
       rcases p with ⟨⟨b, v⟩, hv⟩; rcases q with ⟨⟨b', w⟩, hw⟩; rcases s with ⟨⟨b'', u⟩, hu⟩
       have hb1 : b = b' := congrArg Bundle.TotalSpace.proj h₁; subst hb1
       have hb2 : b = b'' := congrArg Bundle.TotalSpace.proj h₂; subst hb2
       have h1' : c₁ • v = w := eq_of_heq (Bundle.TotalSpace.ext_iff.mp h₁).2
       have h2' : c₂ • w = u := eq_of_heq (Bundle.TotalSpace.ext_iff.mp h₂).2
       refine ⟨c₂ * c₁, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
       change (c₂ * c₁) • v = u; rw [mul_smul, h1', h2']⟩

/-- The complex projective bundle `ℙ(E) = (E \ 0) / ℂˣ`. -/
def ComplexProjBundle {B : Type} (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] : Type :=
  Quotient (complexProjBundleSetoid F E)

instance instTopologicalSpaceComplexProjBundle {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] :
    TopologicalSpace (ComplexProjBundle F E) :=
  inferInstanceAs (TopologicalSpace (Quotient (complexProjBundleSetoid F E)))

/-- Quotient map `p ∈ E \ 0 ↦ [p] ∈ ℙ(E)`. -/
def projBundleMk {B F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    (p : Bundle.TotalSpace F E) (hp : p.2 ≠ 0) : ComplexProjBundle F E :=
  Quotient.mk (complexProjBundleSetoid F E) ⟨p, hp⟩

/-- Bundle projection `π : ℙ(E) → B`. -/
def projBundleProj {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] :
    C(ComplexProjBundle F E, B) :=
  ⟨Quotient.lift (fun p => p.1.1) (fun p q ⟨c, h⟩ => show (Bundle.TotalSpace.mk' F p.1.1 (c • p.1.2)).proj = q.1.1 from congrArg Bundle.TotalSpace.proj h),
    ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).quotient_lift _⟩

lemma continuous_to_totalSpace_c {X B F : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace F] {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {f : X → Bundle.TotalSpace F E}
    (hproj : Continuous fun x => (f x).1)
    (htriv : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, (f x).1 ∈ (trivializationAt F E (f x₀).1).baseSet) ∧
      ContinuousOn (fun x => (trivializationAt F E (f x₀).1 (f x)).2) U) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases htriv x₀ with ⟨U, hU_open, hx₀, hU_sub, hU_cont⟩
  let t := trivializationAt F E (f x₀).1
  have hcomp : ContinuousOn (fun x => t.invFun ((f x).1, (t (f x)).2)) U :=
    t.continuousOn_invFun.comp (hproj.continuousOn.prodMk hU_cont) (fun x hx => by rw [t.mem_target]; exact hU_sub x hx)
  refine (hcomp.congr fun x hx => ?_).continuousAt (hU_open.mem_nhds hx₀)
  have hsrc : f x ∈ t.source := by rw [t.mem_source]; exact hU_sub x hx
  have hfst : (t (f x)).1 = (f x).1 := t.coe_fst hsrc
  rw [← hfst]; exact (t.left_inv hsrc).symm

/-- Scalar multiplication by `c : ℂ` on the total space of a complex vector bundle is continuous. -/
lemma continuous_complexSmulTotal {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    (c : ℂ) : Continuous (fun p : Bundle.TotalSpace F E => Bundle.TotalSpace.mk' F p.1 (c • p.2)) :=
  continuous_to_totalSpace_c (FiberBundle.continuous_proj F E) fun p₀ => by
    let t := trivializationAt F E p₀.1
    refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt F E p₀.1,
      fun p hp => by change p.1 ∈ t.baseSet; exact t.mem_source.mp hp, ?_⟩
    exact (continuousOn_const.smul (continuous_snd.comp_continuousOn t.continuousOn_toFun)).congr fun p hp => by
      have hb : p.1 ∈ t.baseSet := t.mem_source.mp hp
      change (t (Bundle.TotalSpace.mk' F p.1 (c • p.2))).2 = c • (t p).2
      rw [← t.linearEquivAt_apply (R := ℂ) p.1 hb, map_smul, t.linearEquivAt_apply (R := ℂ) p.1 hb]

/-- The quotient map `E \ 0 → ℙ(E)` is an open map. -/
lemma isOpenMap_projBundleMk {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E] :
    IsOpenMap (Quotient.mk (complexProjBundleSetoid F E)) := by
  intro U hU; rw [isOpen_coinduced]
  change IsOpen ((Quotient.mk (complexProjBundleSetoid F E)) ⁻¹' ((Quotient.mk (complexProjBundleSetoid F E)) '' U))
  have hpre : (Quotient.mk (complexProjBundleSetoid F E)) ⁻¹' ((Quotient.mk (complexProjBundleSetoid F E)) '' U) =
      ⋃ c : ℂˣ, (fun x : {p : Bundle.TotalSpace F E // p.2 ≠ 0} =>
        ⟨Bundle.TotalSpace.mk' F x.1.1 (c • x.1.2), smul_ne_zero c.ne_zero x.2⟩) ⁻¹' U := by
    ext ⟨⟨b, v⟩, hv⟩; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨⟨b', w⟩, hw⟩, hy, hxy⟩; rcases Quotient.exact hxy with ⟨c, hc⟩
      have hb : b' = b := congrArg Bundle.TotalSpace.proj hc; subst hb
      have h2 : c • w = v := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2
      have hsub : (⟨Bundle.TotalSpace.mk' F b' (c⁻¹ • v), smul_ne_zero c⁻¹.ne_zero hv⟩ :
          {p : Bundle.TotalSpace F E // p.2 ≠ 0}) = ⟨⟨b', w⟩, hw⟩ :=
        Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by change c⁻¹ • v = w; rw [← h2, inv_smul_smul])))
      exact ⟨c⁻¹, hsub.symm ▸ hy⟩
    · rintro ⟨c, hx⟩
      refine ⟨⟨Bundle.TotalSpace.mk' F b (c • v), smul_ne_zero c.ne_zero hv⟩, hx,
        Quotient.sound ⟨c⁻¹, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩⟩
      change c⁻¹ • (c • v) = v; exact inv_smul_smul c v
  rw [hpre]
  exact isOpen_iUnion fun c => hU.preimage (((continuous_complexSmulTotal (c : ℂ)).comp continuous_subtype_val).subtype_mk _)

/-! ### 2. Local Product Trivializations and Compactness of `ℙ(E)` -/

private lemma isOpenMap_projBundleMk_restrict {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {U : Set B} (hU : IsOpen U) :
    IsQuotientMap (fun p : ↥((fun x : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => x.1.1) ⁻¹' U) =>
      (⟨Quotient.mk (complexProjBundleSetoid F E) p.1, p.2⟩ : ↥(projBundleProj F E ⁻¹' U))) := by
  let f : ↥((fun x : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => x.1.1) ⁻¹' U) → ↥(projBundleProj F E ⁻¹' U) :=
    fun p => ⟨Quotient.mk (complexProjBundleSetoid F E) p.1, p.2⟩
  have hf_cont : Continuous f := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have hf_surj : Function.Surjective f := fun ⟨ℓ, hℓ⟩ =>
    ⟨⟨ℓ.out, by
        have h : ℓ.out.1.1 = projBundleProj F E ℓ := congrArg (projBundleProj F E) (Quotient.out_eq ℓ)
        change ℓ.out.1.1 ∈ U; rw [h]; exact hℓ⟩,
      Subtype.ext (Quotient.out_eq ℓ)⟩
  have hf_open : IsOpenMap f := by
    intro W hW
    rw [isOpen_induced_iff] at hW ⊢
    rcases hW with ⟨V, hV, rfl⟩
    have hU' : IsOpen ((fun x : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => x.1.1) ⁻¹' U) :=
      hU.preimage ((FiberBundle.continuous_proj F E).comp continuous_subtype_val)
    refine ⟨Quotient.mk (complexProjBundleSetoid F E) '' (V ∩ (fun x => x.1.1) ⁻¹' U),
      isOpenMap_projBundleMk _ (hV.inter hU'), ?_⟩
    ext ⟨ℓ, hℓ⟩
    constructor
    · rintro ⟨p, ⟨hpV, hpU⟩, heq⟩; exact ⟨⟨p, hpU⟩, hpV, Subtype.ext heq⟩
    · rintro ⟨⟨p, hpU⟩, hpV, heq⟩; exact ⟨p, ⟨hpV, hpU⟩, congrArg Subtype.val heq⟩
  exact hf_open.isQuotientMap hf_cont hf_surj

private def projBundleLocalSnd {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (ℓ : ↥(projBundleProj F E ⁻¹' t.baseSet)) : ComplexProjSpace r :=
  let p := ℓ.1.out
  have hp : p.1.1 ∈ t.baseSet := by
    have h : p.1.1 = projBundleProj F E ℓ.1 := congrArg (projBundleProj F E) (Quotient.out_eq ℓ.1)
    rw [h]; exact ℓ.2
  complexProjMk (eF (t p.1).2) (by
    rw [← t.linearEquivAt_apply (R := ℂ) p.1.1 hp p.1.2]
    exact eF.map_ne_zero_iff.mpr ((t.linearEquivAt ℂ p.1.1 hp).map_ne_zero_iff.mpr p.2))

private lemma projBundleLocalSnd_mk {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (p : {p : Bundle.TotalSpace F E // p.2 ≠ 0}) (hp : p.1.1 ∈ t.baseSet) :
    projBundleLocalSnd eF t ⟨Quotient.mk (complexProjBundleSetoid F E) p, hp⟩ =
      complexProjMk (eF (t p.1).2) (by
        rw [← t.linearEquivAt_apply (R := ℂ) p.1.1 hp p.1.2]
        exact eF.map_ne_zero_iff.mpr ((t.linearEquivAt ℂ p.1.1 hp).map_ne_zero_iff.mpr p.2)) := by
  unfold projBundleLocalSnd
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk (complexProjBundleSetoid F E) p)) with ⟨c, hc⟩
  set q := (Quotient.mk (complexProjBundleSetoid F E) p).out
  have hb : q.1.1 = p.1.1 := show (Bundle.TotalSpace.mk' F q.1.1 (c • q.1.2)).proj = p.1.1 from congrArg Bundle.TotalSpace.proj hc
  have hq_base : q.1.1 ∈ t.baseSet := hb.symm ▸ hp
  refine Quotient.sound ⟨c, ?_⟩
  have heq : (t (Bundle.TotalSpace.mk' F q.1.1 ((c : ℂ) • q.1.2))).2 = (t p.1).2 := by
    rw [← Units.smul_def, hc]
  change (c : ℂ) • eF (t q.1).2 = eF (t p.1).2
  rw [← heq, ← t.linearEquivAt_apply (R := ℂ) q.1.1 hq_base ((c : ℂ) • q.1.2), map_smul, map_smul,
    t.linearEquivAt_apply (R := ℂ) q.1.1 hq_base]

private def projBundleLocalInv {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (x : ↥t.baseSet × ComplexProjSpace r) : ↥(projBundleProj F E ⁻¹' t.baseSet) :=
  let w := x.2.out
  let p := t.invFun (x.1.1, eF.symm w.1)
  have hproj : p.1 = x.1.1 := t.proj_symm_apply' x.1.2
  have hp_nz : p.2 ≠ 0 := by
    intro h0
    have h2 : (t p).2 = eF.symm w.1 := congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact x.1.2))
    rw [← t.linearEquivAt_apply (R := ℂ) p.1 (hproj.symm ▸ x.1.2), h0, map_zero] at h2
    exact w.2 (eF.symm.map_eq_zero_iff.mp h2.symm)
  ⟨projBundleMk p hp_nz, by change p.1 ∈ t.baseSet; rw [hproj]; exact x.1.2⟩

private lemma projBundleLocalInv_mk {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (b : ↥t.baseSet) (w : {v : Fin r → ℂ // v ≠ 0}) :
    (projBundleLocalInv eF t (b, Quotient.mk (complexProjSetoid r) w)).1 =
      projBundleMk (t.invFun (b.1, eF.symm w.1)) (by
        intro h0
        have hproj : (t.invFun (b.1, eF.symm w.1)).1 = b.1 := t.proj_symm_apply' b.2
        have h2 : (t (t.invFun (b.1, eF.symm w.1))).2 = eF.symm w.1 :=
          congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact b.2))
        rw [← t.linearEquivAt_apply (R := ℂ) _ (hproj.symm ▸ b.2), h0, map_zero] at h2
        exact w.2 (eF.symm.map_eq_zero_iff.mp h2.symm)) := by
  unfold projBundleLocalInv
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk (complexProjSetoid r) w)) with ⟨c, hc⟩
  set w' := (Quotient.mk (complexProjSetoid r) w).out
  refine Quotient.sound ⟨c, ?_⟩
  have hp1 : (t.invFun (b.1, eF.symm w'.1)).1 = b.1 := t.proj_symm_apply' b.2
  have hp2 : (t.invFun (b.1, eF.symm w.1)).1 = b.1 := t.proj_symm_apply' b.2
  have h1 : t (Bundle.TotalSpace.mk' F (t.invFun (b.1, eF.symm w'.1)).1 (c • (t.invFun (b.1, eF.symm w'.1)).2)) =
      t (t.invFun (b.1, eF.symm w.1)) := by
    refine Prod.ext (by rw [t.coe_fst (by rw [t.mem_source, hp1]; exact b.2),
      t.coe_fst (by rw [t.mem_source, hp2]; exact b.2), hp1, hp2]) ?_
    have hb1 : (t.invFun (b.1, eF.symm w'.1)).1 ∈ t.baseSet := hp1.symm ▸ b.2
    rw [Units.smul_def, ← t.linearEquivAt_apply (R := ℂ) _ hb1, map_smul, t.linearEquivAt_apply (R := ℂ) _ hb1]
    have hr1 : (t (t.invFun (b.1, eF.symm w'.1))).2 = eF.symm w'.1 :=
      congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact b.2))
    have hr2 : (t (t.invFun (b.1, eF.symm w.1))).2 = eF.symm w.1 :=
      congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact b.2))
    rw [hr1, hr2, ← map_smul, ← Units.smul_def, hc]
  exact t.injOn (by rw [t.mem_source, hp1]; exact b.2) (by rw [t.mem_source, hp2]; exact b.2) h1

/-- Local trivialization `π⁻¹(t.baseSet) ≃ₜ t.baseSet × ℂℙ^{r-1}` of `ℙ(E)` over a complex
trivialization `t`. -/
def projBundleLocalHomeo {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ] :
    ↥(projBundleProj F E ⁻¹' t.baseSet) ≃ₜ (↥t.baseSet × ComplexProjSpace r) where
  toFun ℓ := (⟨projBundleProj F E ℓ.1, ℓ.2⟩, projBundleLocalSnd eF t ℓ)
  invFun := projBundleLocalInv eF t
  left_inv ℓ := by
    rcases ℓ with ⟨ℓ, hℓ⟩
    refine Quotient.inductionOn' ℓ (fun p => ?_) hℓ; intro hp
    have hp' : p.1.1 ∈ t.baseSet := hp
    ext; change (projBundleLocalInv eF t (⟨p.1.1, hp'⟩, projBundleLocalSnd eF t ⟨Quotient.mk _ p, hp'⟩)).1 = _
    rw [projBundleLocalSnd_mk eF t p hp']
    refine (projBundleLocalInv_mk eF t ⟨p.1.1, hp'⟩ ⟨eF (t p.1).2, _⟩).trans ?_
    refine Quotient.sound ⟨1, ?_⟩
    rw [one_smul]
    change t.invFun (p.1.1, eF.symm (eF (t p.1).2)) = p.1
    rw [eF.symm_apply_apply]
    have hsrc : p.1 ∈ t.source := by rw [t.mem_source]; exact hp'
    have hfst : (t p.1).1 = p.1.1 := t.coe_fst hsrc
    rw [← hfst]; exact t.left_inv hsrc
  right_inv x := by
    rcases x with ⟨b, y⟩
    refine Quotient.inductionOn' y fun w => ?_
    refine Prod.ext (Subtype.ext ?_) ?_
    · change projBundleProj F E (projBundleLocalInv eF t (b, Quotient.mk _ w)).1 = b.1
      rw [projBundleLocalInv_mk eF t b w]; exact t.proj_symm_apply' b.2
    · change projBundleLocalSnd eF t (projBundleLocalInv eF t (b, Quotient.mk _ w)) = Quotient.mk _ w
      have hmk := projBundleLocalInv_mk eF t b w
      have hproj : (t.invFun (b.1, eF.symm w.1)).1 = b.1 := t.proj_symm_apply' b.2
      have hnz : (t.invFun (b.1, eF.symm w.1)).2 ≠ 0 := by
        intro h0
        have h2 : (t (t.invFun (b.1, eF.symm w.1))).2 = eF.symm w.1 :=
          congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact b.2))
        rw [← t.linearEquivAt_apply (R := ℂ) _ (hproj.symm ▸ b.2), h0, map_zero] at h2
        exact w.2 (eF.symm.map_eq_zero_iff.mp h2.symm)
      have hbase : (t.invFun (b.1, eF.symm w.1)).1 ∈ t.baseSet := by rw [hproj]; exact b.2
      have heq : projBundleLocalInv eF t (b, Quotient.mk _ w) =
          ⟨Quotient.mk (complexProjBundleSetoid F E) ⟨t.invFun (b.1, eF.symm w.1), hnz⟩, hbase⟩ := Subtype.ext hmk
      refine (congrArg (projBundleLocalSnd eF t) heq).trans ((projBundleLocalSnd_mk eF t ⟨t.invFun (b.1, eF.symm w.1), hnz⟩ hbase).trans ?_)
      have hr : (t (t.invFun (b.1, eF.symm w.1))).2 = eF.symm w.1 :=
        congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact b.2))
      exact Quotient.sound ⟨1, by rw [one_smul]; change eF (t (t.invFun (b.1, eF.symm w.1))).2 = w.1; rw [hr, eF.apply_symm_apply]⟩
  continuous_toFun := by
    refine Continuous.prodMk (((projBundleProj F E).continuous.comp continuous_subtype_val).subtype_mk _) ?_
    rw [(isOpenMap_projBundleMk_restrict t.open_baseSet).continuous_iff]
    have hcomp : (projBundleLocalSnd eF t ∘ fun p : ↥((fun x : {p : Bundle.TotalSpace F E // p.2 ≠ 0} => x.1.1) ⁻¹' t.baseSet) =>
        (⟨Quotient.mk _ p.1, p.2⟩ : ↥(projBundleProj F E ⁻¹' t.baseSet))) =
        fun p => complexProjMk (eF (t p.1.1).2) (by
          rw [← t.linearEquivAt_apply (R := ℂ) p.1.1.1 p.2 p.1.1.2]
          exact eF.map_ne_zero_iff.mpr ((t.linearEquivAt ℂ p.1.1.1 p.2).map_ne_zero_iff.mpr p.1.2)) :=
      funext fun p => projBundleLocalSnd_mk eF t p.1 p.2
    rw [hcomp]
    exact continuous_quotient_mk'.comp ((eF.continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun p => by rw [t.mem_source]; exact p.2))).subtype_mk _)
  continuous_invFun := by
    have hq : IsQuotientMap (Prod.map id (Quotient.mk (complexProjSetoid r)) :
        ↥t.baseSet × {v : Fin r → ℂ // v ≠ 0} → ↥t.baseSet × ComplexProjSpace r) :=
      (IsOpenMap.id.prodMap (isOpenMap_complexProjMk r)).isQuotientMap
        (continuous_id.prodMap continuous_quotient_mk')
        (Function.surjective_id.prodMap Quotient.exists_rep)
    rw [hq.continuous_iff]
    refine Continuous.subtype_mk ?_ _
    have hcont : Continuous (fun x : ↥t.baseSet × {v : Fin r → ℂ // v ≠ 0} =>
        projBundleMk (t.invFun (x.1.1, eF.symm x.2.1)) (by
          intro h0
          have hproj : (t.invFun (x.1.1, eF.symm x.2.1)).1 = x.1.1 := t.proj_symm_apply' x.1.2
          have h2 : (t (t.invFun (x.1.1, eF.symm x.2.1))).2 = eF.symm x.2.1 :=
            congrArg Prod.snd (t.right_inv (by rw [t.mem_target]; exact x.1.2))
          rw [← t.linearEquivAt_apply (R := ℂ) _ (hproj.symm ▸ x.1.2), h0, map_zero] at h2
          exact x.2.2 (eF.symm.map_eq_zero_iff.mp h2.symm))) :=
      continuous_quotient_mk'.comp ((t.continuousOn_invFun.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (eF.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)))
        (fun x => by rw [t.mem_target]; exact x.1.2)).subtype_mk _)
    exact hcont.congr fun x => (projBundleLocalInv_mk eF t x.1 x.2).symm

/-- Every complex projective bundle over a compact base is compact. -/
lemma compactSpace_complexProjBundle {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) : CompactSpace (ComplexProjBundle F E) := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  intro f _
  obtain ⟨b₀, -, hb₀⟩ := isCompact_univ.ultrafilter_le_nhds (f.map (projBundleProj F E)) (by simp)
  let t := trivializationAt F E b₀
  have hbt : b₀ ∈ t.baseSet := mem_baseSet_trivializationAt F E b₀
  let W : Set (ComplexProjBundle F E) := projBundleProj F E ⁻¹' t.baseSet
  have hW_mem : W ∈ f := hb₀ (t.open_baseSet.mem_nhds hbt)
  let e := projBundleLocalHomeo eF t
  have hne : Filter.NeBot (Filter.comap (Subtype.val : ↥W → ComplexProjBundle F E) f) :=
    Filter.comap_neBot fun s hs => by
      rcases Filter.nonempty_of_mem (Filter.inter_mem hs hW_mem) with ⟨x, hxs, hxW⟩; exact ⟨⟨x, hxW⟩, hxs⟩
  let g : Ultrafilter ↥W := Ultrafilter.of (Filter.comap (Subtype.val : ↥W → ComplexProjBundle F E) f)
  have hg_le : (g : Filter ↥W) ≤ Filter.comap Subtype.val f := Ultrafilter.of_le _
  have hg_map : Filter.map (Subtype.val : ↥W → ComplexProjBundle F E) g = f :=
    Ultrafilter.unique f ((Filter.map_mono hg_le).trans Filter.map_comap_le)
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.ultrafilter_le_nhds (g.map (fun w => (e w).2)) (by simp)
  let x₀ : ↥W := e.symm (⟨b₀, hbt⟩, y₀)
  refine ⟨x₀.1, Set.mem_univ _, ?_⟩
  rw [← hg_map]
  have hbase : Filter.Tendsto (fun w : ↥W => (e w).1) g (𝓝 ⟨b₀, hbt⟩) := by
    rw [nhds_subtype_eq_comap, Filter.tendsto_comap_iff]
    exact (show Filter.Tendsto (projBundleProj F E) f (𝓝 b₀) from hb₀).comp hg_map.le
  have hprod : Filter.Tendsto e g (𝓝 (⟨b₀, hbt⟩, y₀)) := by
    rw [nhds_prod_eq]; exact hbase.prodMk hy₀
  have hx0_lim : Filter.Tendsto (fun w : ↥W => w) g (𝓝 x₀) :=
    ((e.symm.continuous.tendsto (⟨b₀, hbt⟩, y₀)).comp hprod).congr fun w => e.symm_apply_apply w
  exact (continuous_subtype_val.tendsto x₀).comp hx0_lim

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
