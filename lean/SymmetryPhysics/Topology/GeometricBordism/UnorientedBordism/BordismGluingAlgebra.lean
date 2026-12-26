/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismGluingAssoc

/-!
# Splitting Smooth Collar Gluing Along a Disjoint Sum Boundary

Constructs the smooth splitting diffeomorphism

  `gluedSplitDiffeo : (A ⊕ B) ∪_{N₁ ⊕ N₂} W ≃ₘ^∞ B ∪_{N₂} (A ∪_{N₁} W)`

and derives the bordism-class equality `glued_split_eq` in `UnorientedBordismGroup (d + 1) X`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section SplitHelpers

variable {d : ℕ} {N₁ N₂ A B : Type}
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂]
  [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B]

private lemma contMDiffAt_sum_inl {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Y]
    {f : A ⊕ B → Y} {a : A}
    (hf : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun x ↦ f (.inl x)) a) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ f (.inl a) := by
  refine (hf.comp (.inl a) ((contMDiff_id (M := A)).sumElim (contMDiff_const (M := B) (c := a))).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inl.mem_nhds ⟨a, rfl⟩] with x ⟨a', ha'⟩; cases ha'; rfl

private lemma contMDiffAt_sum_inr {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Y]
    {f : A ⊕ B → Y} {b : B}
    (hf : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun y ↦ f (.inr y)) b) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ f (.inr b) := by
  refine (hf.comp (.inr b) ((contMDiff_const (M := A) (c := b)).sumElim (contMDiff_id (M := B))).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inr.mem_nhds ⟨b, rfl⟩] with x ⟨b', hb'⟩; cases hb'; rfl

private lemma sum_target_inl_mem (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    {a : A} (ha : a ∈ cA.target) : Sum.inl a ∈ (cA.sum cB).target :=
  (show (cA.sum cB).val ⟨(.inl (cA.symmVal ⟨a, ha⟩).1, (cA.symmVal ⟨a, ha⟩).2), cA.symmVal_mem_collar ⟨a, ha⟩⟩ = .inl a from
    congrArg Sum.inl (cA.val_symmVal ⟨a, ha⟩)) ▸ (cA.sum cB).val_mem_target _

private lemma sum_target_inr_mem (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    {b : B} (hb : b ∈ cB.target) : Sum.inr b ∈ (cA.sum cB).target :=
  (show (cA.sum cB).val ⟨(.inr (cB.symmVal ⟨b, hb⟩).1, (cB.symmVal ⟨b, hb⟩).2), cB.symmVal_mem_collar ⟨b, hb⟩⟩ = .inr b from
    congrArg Sum.inr (cB.val_symmVal ⟨b, hb⟩)) ▸ (cA.sum cB).val_mem_target _

private lemma sum_symmVal_inl (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    {a : A} (ha : a ∈ cA.target) (has : Sum.inl a ∈ (cA.sum cB).target) :
    (cA.sum cB).symmVal ⟨.inl a, has⟩ = (.inl (cA.symmVal ⟨a, ha⟩).1, (cA.symmVal ⟨a, ha⟩).2) := by
  have h2 : (cA.sum cB).val ⟨(.inl (cA.symmVal ⟨a, ha⟩).1, (cA.symmVal ⟨a, ha⟩).2), cA.symmVal_mem_collar ⟨a, ha⟩⟩ = .inl a :=
    congrArg Sum.inl (cA.val_symmVal ⟨a, ha⟩)
  exact congrArg Subtype.val ((cA.sum cB).toDiffeomorph.injective (Subtype.ext (((cA.sum cB).val_symmVal ⟨.inl a, has⟩).trans h2.symm)))

private lemma sum_symmVal_inr (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    {b : B} (hb : b ∈ cB.target) (hbs : Sum.inr b ∈ (cA.sum cB).target) :
    (cA.sum cB).symmVal ⟨.inr b, hbs⟩ = (.inr (cB.symmVal ⟨b, hb⟩).1, (cB.symmVal ⟨b, hb⟩).2) := by
  have h2 : (cA.sum cB).val ⟨(.inr (cB.symmVal ⟨b, hb⟩).1, (cB.symmVal ⟨b, hb⟩).2), cB.symmVal_mem_collar ⟨b, hb⟩⟩ = .inr b :=
    congrArg Sum.inr (cB.val_symmVal ⟨b, hb⟩)
  exact congrArg Subtype.val ((cA.sum cB).toDiffeomorph.injective (Subtype.ext (((cA.sum cB).val_symmVal ⟨.inr b, hbs⟩).trans h2.symm)))

private lemma mem_of_sum_target_inl (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    {a : A} (hab : Sum.inl a ∈ (cA.sum cB).target) : a ∈ cA.target := by
  rcases cA.sum_target_subset cB hab with ⟨a', ha', h⟩ | ⟨_, _, h⟩
  · exact Sum.inl_injective h ▸ ha'
  · exact absurd h Sum.inr_ne_inl

private lemma mem_of_sum_target_inr (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    {b : B} (hab : Sum.inr b ∈ (cA.sum cB).target) : b ∈ cB.target := by
  rcases cA.sum_target_subset cB hab with ⟨_, _, h⟩ | ⟨b', hb', h⟩
  · exact absurd h Sum.inl_ne_inr
  · exact Sum.inr_injective h ▸ hb'

lemma range_sum_bdy_eq (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    (hA : Set.range cA.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary A)
    (hB : Set.range cB.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary B) :
    Set.range (cA.sum cB).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (A ⊕ B) := by
  rw [ModelWithCorners.boundary_disjointUnion, ← hA, ← hB]; ext z; constructor
  · rintro ⟨x | y, rfl⟩
    · exact Or.inl ⟨cA.bdy x, ⟨x, rfl⟩, rfl⟩
    · exact Or.inr ⟨cB.bdy y, ⟨y, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr y, rfl⟩

end SplitHelpers

section Split

variable {d : ℕ} {N₁ N₂ A B W : Type}
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
  [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
  [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- First stage of sequential gluing `A ∪_{N₁} W`. -/
def splitGluingFirst (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W)
    (hclA : IsClosed (Set.range cA.bdy)) (hclW₁ : IsClosed (Set.range cW.splitSumLeft.bdy)) :
    GluingData (𝓡 d) ∞ N₁ A W where
  c₁ := cA; c₂ := cW.splitSumLeft; hclosed₁ := hclA; hclosed₂ := hclW₁

/-- Second stage of sequential gluing `B ∪_{N₂} (A ∪_{N₁} W)`. -/
def splitGluingSeq (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W)
    (hclA : IsClosed (Set.range cA.bdy)) (hclB : IsClosed (Set.range cB.bdy))
    (hclW₁ : IsClosed (Set.range cW.splitSumLeft.bdy))
    (hclR : IsClosed (Set.range ((splitGluingFirst cA cW hclA hclW₁).pushCollarRight cW.splitSumRight
      (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))).bdy)) :
    GluingData (𝓡 d) ∞ N₂ B (splitGluingFirst cA cW hclA hclW₁).GluedManifold where
  c₁ := cB
  c₂ := (splitGluingFirst cA cW hclA hclW₁).pushCollarRight cW.splitSumRight
    (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))
  hclosed₁ := hclB
  hclosed₂ := hclR

private lemma contMDiff_gluedSplitTo (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W)
    (hclAB : IsClosed (Set.range (cA.sum cB).bdy)) (hclW : IsClosed (Set.range cW.bdy))
    (hclA : IsClosed (Set.range cA.bdy)) (hclB : IsClosed (Set.range cB.bdy))
    (hclW₁ : IsClosed (Set.range cW.splitSumLeft.bdy))
    (hclR : IsClosed (Set.range ((splitGluingFirst cA cW hclA hclW₁).pushCollarRight cW.splitSumRight
      (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))).bdy)) :
    let Dsum : GluingData (𝓡 d) ∞ (N₁ ⊕ N₂) (A ⊕ B) W := ⟨cA.sum cB, cW, hclAB, hclW⟩
    let D₁ := splitGluingFirst cA cW hclA hclW₁
    let Dseq := splitGluingSeq cA cB cW hclA hclB hclW₁ hclR
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (Dsum.liftMap (Sum.elim (Dseq.ι₂ ∘ D₁.ι₁) Dseq.ι₁) (Dseq.ι₂ ∘ D₁.ι₂) fun
        | .inl x => congrArg Dseq.ι₂ (D₁.ι₁_bdy_eq_ι₂_bdy x)
        | .inr y => Dseq.ι₁_bdy_eq_ι₂_bdy y) := by
  intro Dsum D₁ Dseq z
  let J := (𝓡 d).prod (𝓡∂ 1)
  let hdR : Disjoint cW.splitSumRight.target (Set.range cW.splitSumLeft.bdy) :=
    cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft)
  let toF := Dsum.liftMap (Sum.elim (Dseq.ι₂ ∘ D₁.ι₁) Dseq.ι₁) (Dseq.ι₂ ∘ D₁.ι₂) fun
    | .inl x => congrArg Dseq.ι₂ (D₁.ι₁_bdy_eq_ι₂_bdy x)
    | .inr y => Dseq.ι₁_bdy_eq_ι₂_bdy y
  rcases Dsum.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨ab, hab, rfl⟩ | ⟨w, hw, rfl⟩
  · obtain ⟨xy₀⟩ := Dsum.nonempty_N_of_mem_U_seam hz
    rcases hq0 : (seamDiffeo Dsum xy₀ ⟨z, hz⟩).1.1 with x₀ | y₀
    · have hopen : IsOpen {q : gluedSeamOpen Dsum | (seamDiffeo Dsum xy₀ q).1.1 ∈ Set.range (@Sum.inl N₁ N₂)} :=
        (isOpen_range_inl.preimage continuous_fst).preimage (continuous_subtype_val.comp (seamDiffeo Dsum xy₀).continuous)
      let U : Opens Dsum.GluedManifold := ⟨Subtype.val '' {q : gluedSeamOpen Dsum | (seamDiffeo Dsum xy₀ q).1.1 ∈ Set.range (@Sum.inl N₁ N₂)},
        (gluedSeamOpen Dsum).isOpen.isOpenMap_subtype_val _ hopen⟩
      have hzU : z ∈ U := ⟨⟨z, hz⟩, ⟨x₀, hq0.symm⟩, rfl⟩
      have htoS : ∀ u : U, u.1 ∈ Dsum.U_seam := fun ⟨_, q, _, hq⟩ ↦ hq ▸ q.2
      let incU : U → gluedSeamOpen Dsum := fun u ↦ ⟨u.1, htoS u⟩
      let proj : U → seamOpen N₁ := fun u ↦ ⟨(Sum.elim id (fun _ ↦ x₀) (seamDiffeo Dsum xy₀ (incU u)).1.1, (seamDiffeo Dsum xy₀ (incU u)).1.2), (seamDiffeo Dsum xy₀ (incU u)).2⟩
      have hproj : ContMDiff J J ∞ proj := (BoundaryCollar.contMDiff_opens_iff (f := proj)).mpr
        ((((contMDiff_id.sumElim contMDiff_const).comp contMDiff_fst).prodMk contMDiff_snd).comp
          ((contMDiff_subtype_val (U := seamOpen (N₁ ⊕ N₂))).comp ((seamDiffeo Dsum xy₀).contMDiff.comp
            (contMDiff_liftSub (fun u : U ↦ u) htoS contMDiff_id))))
      have hnb : ∀ u : U, ((seamDiffeo D₁ x₀).symm (proj u)).1 ∉ Set.range Dseq.c₂.bdy := fun u ⟨y, hy⟩ ↦ by
        rcases ((seamDiffeo D₁ x₀).symm (proj u)).2 with ⟨a, _, hEq⟩ | ⟨w, hw, hEq⟩
        · obtain ⟨x, _, hx⟩ := (D₁.ι₁_eq_ι₂_iff).mp (hEq.trans hy.symm)
          exact Set.disjoint_left.mp hdR (cW.splitSumRight.bdy_mem_target y) ⟨x, hx.symm⟩
        · exact Set.disjoint_left.mp cW.disjoint_splitSum hw (D₁.ι₂_injective (hEq.trans hy.symm) ▸ cW.splitSumRight.bdy_mem_target y)
      let hS : U → gluedSeamOpen D₁ := fun u ↦ (seamDiffeo D₁ x₀).symm (proj u)
      let f1 : U → Dseq.U₂Open := fun u ↦ Dseq.openEmbedRightDiffeo ⟨(hS u).1, hnb u⟩
      refine contMDiffAt_of_diffeo_eq (φ := f1)
        (Dseq.openEmbedRightDiffeo.contMDiff.comp (contMDiff_liftSub hS hnb ((seamDiffeo D₁ x₀).symm.contMDiff.comp hproj)))
        hzU fun ⟨_, q, ⟨x, hx⟩, hEq⟩ ↦ ?_
      cases hEq
      have hqEq : incU ⟨q.1, q, ⟨x, hx⟩, rfl⟩ = q := Subtype.ext rfl
      change toF q.1 = Dseq.ι₂ ((seamDiffeo D₁ x₀).symm (proj ⟨q.1, q, ⟨x, hx⟩, rfl⟩)).1
      rcases q.2 with ⟨ab, hab, hqab⟩ | ⟨w, hw, hqw⟩
      · cases ab with
        | inl a =>
          have ha : a ∈ cA.target := mem_of_sum_target_inl cA cB hab
          have hs' := sum_symmVal_inl cA cB ha hab
          have hpEq : proj ⟨q.1, q, ⟨x, hx⟩, rfl⟩ = seamDiffeo D₁ x₀ ⟨D₁.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ := by
            apply Subtype.ext; dsimp only [proj]; rw [hqEq]
            have hq' : q = ⟨Dsum.ι₁ (.inl a), Or.inl ⟨.inl a, hab, rfl⟩⟩ := Subtype.ext hqab.symm
            rw [hq']; change (Sum.elim id (fun _ ↦ x₀) (Dsum.seamToFun xy₀ (Dsum.ι₁ (.inl a))).1, (Dsum.seamToFun xy₀ (Dsum.ι₁ (.inl a))).2) = D₁.seamToFun x₀ (D₁.ι₁ a)
            have ha1 : a ∈ D₁.c₁.target := ha
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hab, ha1, ↓reduceDIte]
            change (Sum.elim id (fun _ ↦ x₀) ((cA.sum cB).symmVal ⟨.inl a, hab⟩).1, mkHalfClamped (1 - ((cA.sum cB).symmVal ⟨.inl a, hab⟩).2.1 0)) = _
            rw [hs']; rfl
          rw [hpEq, (seamDiffeo D₁ x₀).symm_apply_apply, ← hqab]; rfl
        | inr b =>
          exfalso
          have hb : b ∈ cB.target := mem_of_sum_target_inr cA cB hab
          have hs' := sum_symmVal_inr cA cB hb hab
          have hq' : q = ⟨Dsum.ι₁ (.inr b), Or.inl ⟨.inr b, hab, rfl⟩⟩ := Subtype.ext hqab.symm
          rw [hq'] at hx; change Sum.inl x = (Dsum.seamToFun xy₀ (Dsum.ι₁ (.inr b))).1 at hx
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hab, ↓reduceDIte] at hx
          change Sum.inl x = ((cA.sum cB).symmVal ⟨.inr b, hab⟩).1 at hx
          rw [hs'] at hx; exact Sum.inl_ne_inr hx
      · rcases splitSum_mem_or cW hw with ⟨hw1, _⟩ | ⟨hw2, hy2⟩
        · obtain ⟨_, hs⟩ := mem_splitSumLeft_target cW hw1
          have hpEq : proj ⟨q.1, q, ⟨x, hx⟩, rfl⟩ = seamDiffeo D₁ x₀ ⟨D₁.ι₂ w, Or.inr ⟨w, hw1, rfl⟩⟩ := by
            apply Subtype.ext; dsimp only [proj]; rw [hqEq]
            have hq' : q = ⟨Dsum.ι₂ w, Or.inr ⟨w, hw, rfl⟩⟩ := Subtype.ext hqw.symm
            rw [hq']; change (Sum.elim id (fun _ ↦ x₀) (Dsum.seamToFun xy₀ (Dsum.ι₂ w)).1, (Dsum.seamToFun xy₀ (Dsum.ι₂ w)).2) = D₁.seamToFun x₀ (D₁.ι₂ w)
            have hw1' : w ∈ D₁.c₂.target := hw1
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw, hw1', ↓reduceDIte]
            change (Sum.elim id (fun _ ↦ x₀) (cW.symmVal ⟨w, hw⟩).1, mkHalfClamped (1 + (cW.symmVal ⟨w, hw⟩).2.1 0)) = _
            rw [hs]; rfl
          rw [hpEq, (seamDiffeo D₁ x₀).symm_apply_apply, ← hqw]; rfl
        · exfalso
          have hq' : q = ⟨Dsum.ι₂ w, Or.inr ⟨w, hw, rfl⟩⟩ := Subtype.ext hqw.symm
          rw [hq'] at hx; change Sum.inl x = (Dsum.seamToFun xy₀ (Dsum.ι₂ w)).1 at hx
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw, ↓reduceDIte] at hx
          exact Sum.inl_ne_inr (hx.trans hy2)
    · have hopen : IsOpen {q : gluedSeamOpen Dsum | (seamDiffeo Dsum xy₀ q).1.1 ∈ Set.range (@Sum.inr N₁ N₂)} :=
        (isOpen_range_inr.preimage continuous_fst).preimage (continuous_subtype_val.comp (seamDiffeo Dsum xy₀).continuous)
      let U : Opens Dsum.GluedManifold := ⟨Subtype.val '' {q : gluedSeamOpen Dsum | (seamDiffeo Dsum xy₀ q).1.1 ∈ Set.range (@Sum.inr N₁ N₂)},
        (gluedSeamOpen Dsum).isOpen.isOpenMap_subtype_val _ hopen⟩
      have hzU : z ∈ U := ⟨⟨z, hz⟩, ⟨y₀, hq0.symm⟩, rfl⟩
      have htoS : ∀ u : U, u.1 ∈ Dsum.U_seam := fun ⟨_, q, _, hq⟩ ↦ hq ▸ q.2
      let incU : U → gluedSeamOpen Dsum := fun u ↦ ⟨u.1, htoS u⟩
      let proj : U → seamOpen N₂ := fun u ↦ ⟨(Sum.elim (fun _ ↦ y₀) id (seamDiffeo Dsum xy₀ (incU u)).1.1, (seamDiffeo Dsum xy₀ (incU u)).1.2), (seamDiffeo Dsum xy₀ (incU u)).2⟩
      have hproj : ContMDiff J J ∞ proj := (BoundaryCollar.contMDiff_opens_iff (f := proj)).mpr
        ((((contMDiff_const.sumElim contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd).comp
          ((contMDiff_subtype_val (U := seamOpen (N₁ ⊕ N₂))).comp ((seamDiffeo Dsum xy₀).contMDiff.comp
            (contMDiff_liftSub (fun u : U ↦ u) htoS contMDiff_id))))
      refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo Dseq y₀).symm ∘ proj) ((seamDiffeo Dseq y₀).symm.contMDiff.comp hproj) hzU fun ⟨_, q, ⟨y, hy⟩, hEq⟩ ↦ ?_
      cases hEq
      have hqEq : incU ⟨q.1, q, ⟨y, hy⟩, rfl⟩ = q := Subtype.ext rfl
      change toF q.1 = ((seamDiffeo Dseq y₀).symm (proj ⟨q.1, q, ⟨y, hy⟩, rfl⟩)).1
      rcases q.2 with ⟨ab, hab, hqab⟩ | ⟨w, hw, hqw⟩
      · cases ab with
        | inl a =>
          exfalso
          have ha : a ∈ cA.target := mem_of_sum_target_inl cA cB hab
          have hs' := sum_symmVal_inl cA cB ha hab
          have hq' : q = ⟨Dsum.ι₁ (.inl a), Or.inl ⟨.inl a, hab, rfl⟩⟩ := Subtype.ext hqab.symm
          rw [hq'] at hy; change Sum.inr y = (Dsum.seamToFun xy₀ (Dsum.ι₁ (.inl a))).1 at hy
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hab, ↓reduceDIte] at hy
          change Sum.inr y = ((cA.sum cB).symmVal ⟨.inl a, hab⟩).1 at hy
          rw [hs'] at hy; exact Sum.inr_ne_inl hy
        | inr b =>
          have hb : b ∈ cB.target := mem_of_sum_target_inr cA cB hab
          have hs' := sum_symmVal_inr cA cB hb hab
          have hpEq : proj ⟨q.1, q, ⟨y, hy⟩, rfl⟩ = seamDiffeo Dseq y₀ ⟨Dseq.ι₁ b, Or.inl ⟨b, hb, rfl⟩⟩ := by
            apply Subtype.ext; dsimp only [proj]; rw [hqEq]
            have hq' : q = ⟨Dsum.ι₁ (.inr b), Or.inl ⟨.inr b, hab, rfl⟩⟩ := Subtype.ext hqab.symm
            rw [hq']; change (Sum.elim (fun _ ↦ y₀) id (Dsum.seamToFun xy₀ (Dsum.ι₁ (.inr b))).1, (Dsum.seamToFun xy₀ (Dsum.ι₁ (.inr b))).2) = Dseq.seamToFun y₀ (Dseq.ι₁ b)
            have hb' : b ∈ Dseq.c₁.target := hb
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hab, hb', ↓reduceDIte]
            change (Sum.elim (fun _ ↦ y₀) id ((cA.sum cB).symmVal ⟨.inr b, hab⟩).1, mkHalfClamped (1 - ((cA.sum cB).symmVal ⟨.inr b, hab⟩).2.1 0)) = _
            rw [hs']; rfl
          rw [hpEq, (seamDiffeo Dseq y₀).symm_apply_apply, ← hqab]; rfl
      · rcases splitSum_mem_or cW hw with ⟨hw1, hx1⟩ | ⟨hw2, _⟩
        · exfalso
          have hq' : q = ⟨Dsum.ι₂ w, Or.inr ⟨w, hw, rfl⟩⟩ := Subtype.ext hqw.symm
          rw [hq'] at hy; change Sum.inr y = (Dsum.seamToFun xy₀ (Dsum.ι₂ w)).1 at hy
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw, ↓reduceDIte] at hy
          exact Sum.inr_ne_inl (hy.trans hx1)
        · obtain ⟨_, hs⟩ := mem_splitSumRight_target cW hw2
          have hmem : D₁.ι₂ w ∈ Dseq.c₂.target := mem_pushCollarRight_target_iff D₁ cW.splitSumRight hdR hw2
          have hpEq : proj ⟨q.1, q, ⟨y, hy⟩, rfl⟩ = seamDiffeo Dseq y₀ ⟨Dseq.ι₂ (D₁.ι₂ w), Or.inr ⟨D₁.ι₂ w, hmem, rfl⟩⟩ := by
            apply Subtype.ext; dsimp only [proj]; rw [hqEq]
            have hq' : q = ⟨Dsum.ι₂ w, Or.inr ⟨w, hw, rfl⟩⟩ := Subtype.ext hqw.symm
            rw [hq']; change (Sum.elim (fun _ ↦ y₀) id (Dsum.seamToFun xy₀ (Dsum.ι₂ w)).1, (Dsum.seamToFun xy₀ (Dsum.ι₂ w)).2) = Dseq.seamToFun y₀ (Dseq.ι₂ (D₁.ι₂ w))
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw, hmem, ↓reduceDIte]
            change (Sum.elim (fun _ ↦ y₀) id (cW.symmVal ⟨w, hw⟩).1, mkHalfClamped (1 + (cW.symmVal ⟨w, hw⟩).2.1 0)) = _
            rw [hs]
            exact congrArg (fun p : N₂ × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (symmVal_pushCollarRight D₁ cW.splitSumRight hdR hw2 hmem).symm
          rw [hpEq, (seamDiffeo Dseq y₀).symm_apply_apply, ← hqw]; rfl
  · refine contMDiffAt_of_comp_ι₁ Dsum hab ?_
    cases ab with
    | inl a =>
      have ha : a ∉ Set.range D₁.c₁.bdy := fun ⟨x, hx⟩ ↦ hab ⟨.inl x, congrArg Sum.inl hx⟩
      have hnb : D₁.ι₁ a ∉ Set.range Dseq.c₂.bdy := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, _⟩ := (D₁.ι₁_eq_ι₂_iff).mp hy.symm; exact ha ⟨x, hx.symm⟩
      exact contMDiffAt_sum_inl ((contMDiffAt_ι₂ Dseq hnb).comp a (contMDiffAt_ι₁ D₁ ha))
    | inr b =>
      have hb : b ∉ Set.range Dseq.c₁.bdy := fun ⟨y, hy⟩ ↦ hab ⟨.inr y, congrArg Sum.inr hy⟩
      exact contMDiffAt_sum_inr (contMDiffAt_ι₁ Dseq hb)
  · have hw1 : w ∉ Set.range D₁.c₂.bdy := fun ⟨x, hx⟩ ↦ hw ⟨.inl x, hx⟩
    have hw2 : D₁.ι₂ w ∉ Set.range Dseq.c₂.bdy := fun ⟨y, hy⟩ ↦ hw ⟨.inr y, D₁.ι₂_injective hy⟩
    exact contMDiffAt_of_comp_ι₂ Dsum hw ((contMDiffAt_ι₂ Dseq hw2).comp w (contMDiffAt_ι₂ D₁ hw1))

private lemma contMDiff_gluedSplitInv (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W)
    (hclAB : IsClosed (Set.range (cA.sum cB).bdy)) (hclW : IsClosed (Set.range cW.bdy))
    (hclA : IsClosed (Set.range cA.bdy)) (hclB : IsClosed (Set.range cB.bdy))
    (hclW₁ : IsClosed (Set.range cW.splitSumLeft.bdy))
    (hclR : IsClosed (Set.range ((splitGluingFirst cA cW hclA hclW₁).pushCollarRight cW.splitSumRight
      (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))).bdy)) :
    let Dsum : GluingData (𝓡 d) ∞ (N₁ ⊕ N₂) (A ⊕ B) W := ⟨cA.sum cB, cW, hclAB, hclW⟩
    let D₁ := splitGluingFirst cA cW hclA hclW₁
    let Dseq := splitGluingSeq cA cB cW hclA hclB hclW₁ hclR
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (Dseq.liftMap (Dsum.ι₁ ∘ Sum.inr) (D₁.liftMap (Dsum.ι₁ ∘ Sum.inl) Dsum.ι₂ fun x ↦ Dsum.ι₁_bdy_eq_ι₂_bdy (.inl x))
        fun y ↦ Dsum.ι₁_bdy_eq_ι₂_bdy (.inr y)) := by
  intro Dsum D₁ Dseq z
  let J := (𝓡 d).prod (𝓡∂ 1)
  let hdR : Disjoint cW.splitSumRight.target (Set.range cW.splitSumLeft.bdy) :=
    cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft)
  let invF := Dseq.liftMap (Dsum.ι₁ ∘ Sum.inr) (D₁.liftMap (Dsum.ι₁ ∘ Sum.inl) Dsum.ι₂ fun x ↦ Dsum.ι₁_bdy_eq_ι₂_bdy (.inl x))
    fun y ↦ Dsum.ι₁_bdy_eq_ι₂_bdy (.inr y)
  rcases Dseq.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨b, hb, rfl⟩ | ⟨u, hu, rfl⟩
  · obtain ⟨y₀⟩ := Dseq.nonempty_N_of_mem_U_seam hz
    let hmap : seamOpen N₂ → seamOpen (N₁ ⊕ N₂) := fun p ↦ ⟨(.inr p.1.1, p.1.2), p.2⟩
    have hhmap : ContMDiff J J ∞ hmap := (BoundaryCollar.contMDiff_opens_iff (f := hmap)).mpr
      (((ContMDiff.inr.comp contMDiff_fst).prodMk contMDiff_snd).comp (contMDiff_subtype_val (U := seamOpen N₂)))
    refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo Dsum (.inr y₀)).symm ∘ hmap ∘ seamDiffeo Dseq y₀)
      ((seamDiffeo Dsum (.inr y₀)).symm.contMDiff.comp (hhmap.comp (seamDiffeo Dseq y₀).contMDiff)) hz fun ⟨w, hw⟩ ↦ ?_
    change invF w = ((seamDiffeo Dsum (.inr y₀)).symm (hmap (seamDiffeo Dseq y₀ ⟨w, hw⟩))).1
    rcases hw with ⟨b, hb, rfl⟩ | ⟨u, hu, rfl⟩
    · have hbs : Sum.inr b ∈ (cA.sum cB).target := sum_target_inr_mem cA cB hb
      have hbs' : Sum.inr b ∈ Dsum.c₁.target := hbs
      have hs' := sum_symmVal_inr cA cB hb hbs
      have hst : hmap (seamDiffeo Dseq y₀ ⟨Dseq.ι₁ b, Or.inl ⟨b, hb, rfl⟩⟩) = seamDiffeo Dsum (.inr y₀) ⟨Dsum.ι₁ (.inr b), Or.inl ⟨.inr b, hbs', rfl⟩⟩ := by
        apply Subtype.ext; change (.inr (Dseq.seamToFun y₀ (Dseq.ι₁ b)).1, (Dseq.seamToFun y₀ (Dseq.ι₁ b)).2) = Dsum.seamToFun (.inr y₀) (Dsum.ι₁ (.inr b))
        have hb' : b ∈ Dseq.c₁.target := hb
        simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hb', hbs', ↓reduceDIte]
        change ((Sum.inr (cB.symmVal ⟨b, hb⟩).1 : N₁ ⊕ N₂), mkHalfClamped (1 - (cB.symmVal ⟨b, hb⟩).2.1 0)) =
          (((cA.sum cB).symmVal ⟨.inr b, hbs⟩).1, mkHalfClamped (1 - ((cA.sum cB).symmVal ⟨.inr b, hbs⟩).2.1 0))
        rw [hs']
      rw [hst, (seamDiffeo Dsum (.inr y₀)).symm_apply_apply]; rfl
    · rcases hu with ⟨_, ⟨⟨w, _⟩, hw2, rfl⟩, hEq⟩
      have hEq' : D₁.ι₂ w = u := hEq; subst hEq'
      have hmem : D₁.ι₂ w ∈ Dseq.c₂.target := mem_pushCollarRight_target_iff D₁ cW.splitSumRight hdR hw2
      obtain ⟨hw, hs⟩ := mem_splitSumRight_target cW hw2
      have hw' : w ∈ Dsum.c₂.target := hw
      have hst : hmap (seamDiffeo Dseq y₀ ⟨Dseq.ι₂ (D₁.ι₂ w), Or.inr ⟨D₁.ι₂ w, hmem, rfl⟩⟩) = seamDiffeo Dsum (.inr y₀) ⟨Dsum.ι₂ w, Or.inr ⟨w, hw', rfl⟩⟩ := by
        apply Subtype.ext; change (.inr (Dseq.seamToFun y₀ (Dseq.ι₂ (D₁.ι₂ w))).1, (Dseq.seamToFun y₀ (Dseq.ι₂ (D₁.ι₂ w))).2) = Dsum.seamToFun (.inr y₀) (Dsum.ι₂ w)
        simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hmem, hw', ↓reduceDIte]
        change ((Sum.inr (Dseq.c₂.symmVal ⟨D₁.ι₂ w, hmem⟩).1 : N₁ ⊕ N₂), mkHalfClamped (1 + (Dseq.c₂.symmVal ⟨D₁.ι₂ w, hmem⟩).2.1 0)) =
          ((cW.symmVal ⟨w, hw⟩).1, mkHalfClamped (1 + (cW.symmVal ⟨w, hw⟩).2.1 0))
        rw [hs]
        exact congrArg (fun p : N₂ × EuclideanHalfSpace 1 ↦ ((Sum.inr p.1 : N₁ ⊕ N₂), mkHalfClamped (1 + p.2.1 0)))
          (symmVal_pushCollarRight D₁ cW.splitSumRight hdR hw2 hmem)
      rw [hst, (seamDiffeo Dsum (.inr y₀)).symm_apply_apply]; rfl
  · have hbs : Sum.inr b ∉ Set.range Dsum.c₁.bdy := by
      rintro ⟨x | y, h⟩
      · exact Sum.inl_ne_inr h
      · exact hb ⟨y, Sum.inr_injective h⟩
    exact contMDiffAt_of_comp_ι₁ Dseq hb ((contMDiffAt_ι₁ Dsum hbs).comp b ContMDiff.inr.contMDiffAt)
  · refine contMDiffAt_of_comp_ι₂ Dseq hu ?_
    rcases D₁.mem_U_seam_or_U₁_or_U₂ u with huS | ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨x₀⟩ := D₁.nonempty_N_of_mem_U_seam huS
      let hmap : seamOpen N₁ → seamOpen (N₁ ⊕ N₂) := fun p ↦ ⟨(.inl p.1.1, p.1.2), p.2⟩
      have hhmap : ContMDiff J J ∞ hmap := (BoundaryCollar.contMDiff_opens_iff (f := hmap)).mpr
        (((ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd).comp (contMDiff_subtype_val (U := seamOpen N₁)))
      refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo Dsum (.inl x₀)).symm ∘ hmap ∘ seamDiffeo D₁ x₀)
        ((seamDiffeo Dsum (.inl x₀)).symm.contMDiff.comp (hhmap.comp (seamDiffeo D₁ x₀).contMDiff)) huS fun ⟨v, hvS⟩ ↦ ?_
      change invF (Dseq.ι₂ v) = ((seamDiffeo Dsum (.inl x₀)).symm (hmap (seamDiffeo D₁ x₀ ⟨v, hvS⟩))).1
      rcases hvS with ⟨a, ha, rfl⟩ | ⟨w, hw1, rfl⟩
      · have has : Sum.inl a ∈ (cA.sum cB).target := sum_target_inl_mem cA cB ha
        have has' : Sum.inl a ∈ Dsum.c₁.target := has
        have hs' := sum_symmVal_inl cA cB ha has
        have hst : hmap (seamDiffeo D₁ x₀ ⟨D₁.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩) = seamDiffeo Dsum (.inl x₀) ⟨Dsum.ι₁ (.inl a), Or.inl ⟨.inl a, has', rfl⟩⟩ := by
          apply Subtype.ext; change (.inl (D₁.seamToFun x₀ (D₁.ι₁ a)).1, (D₁.seamToFun x₀ (D₁.ι₁ a)).2) = Dsum.seamToFun (.inl x₀) (Dsum.ι₁ (.inl a))
          have ha' : a ∈ D₁.c₁.target := ha
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha', has', ↓reduceDIte]
          change ((Sum.inl (cA.symmVal ⟨a, ha⟩).1 : N₁ ⊕ N₂), mkHalfClamped (1 - (cA.symmVal ⟨a, ha⟩).2.1 0)) =
            (((cA.sum cB).symmVal ⟨.inl a, has⟩).1, mkHalfClamped (1 - ((cA.sum cB).symmVal ⟨.inl a, has⟩).2.1 0))
          rw [hs']
        rw [hst, (seamDiffeo Dsum (.inl x₀)).symm_apply_apply]; rfl
      · obtain ⟨hw, hs⟩ := mem_splitSumLeft_target cW hw1
        have hw' : w ∈ Dsum.c₂.target := hw
        have hst : hmap (seamDiffeo D₁ x₀ ⟨D₁.ι₂ w, Or.inr ⟨w, hw1, rfl⟩⟩) = seamDiffeo Dsum (.inl x₀) ⟨Dsum.ι₂ w, Or.inr ⟨w, hw', rfl⟩⟩ := by
          apply Subtype.ext; change (.inl (D₁.seamToFun x₀ (D₁.ι₂ w)).1, (D₁.seamToFun x₀ (D₁.ι₂ w)).2) = Dsum.seamToFun (.inl x₀) (Dsum.ι₂ w)
          have hw1' : w ∈ D₁.c₂.target := hw1
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hw1', hw', ↓reduceDIte]
          change ((Sum.inl (cW.splitSumLeft.symmVal ⟨w, hw1⟩).1 : N₁ ⊕ N₂), mkHalfClamped (1 + (cW.splitSumLeft.symmVal ⟨w, hw1⟩).2.1 0)) =
            ((cW.symmVal ⟨w, hw⟩).1, mkHalfClamped (1 + (cW.symmVal ⟨w, hw⟩).2.1 0))
          rw [hs]
        rw [hst, (seamDiffeo Dsum (.inl x₀)).symm_apply_apply]; rfl
    · have has : Sum.inl a ∉ Set.range Dsum.c₁.bdy := by
        rintro ⟨x | y, h⟩
        · exact ha ⟨x, Sum.inl_injective h⟩
        · exact Sum.inr_ne_inl h
      exact contMDiffAt_of_comp_ι₁ D₁ ha ((contMDiffAt_ι₁ Dsum has).comp a ContMDiff.inl.contMDiffAt)
    · have hnbW : w ∉ Set.range Dsum.c₂.bdy := by
        rintro ⟨x | y, hx⟩
        · exact hw ⟨x, hx⟩
        · exact hu ⟨y, congrArg D₁.ι₂ hx⟩
      exact contMDiffAt_of_comp_ι₂ D₁ hw (contMDiffAt_ι₂ Dsum hnbW)

/-- `C^∞` splitting diffeomorphism `(A ⊕ B) ∪_{N₁ ⊕ N₂} W ≃ₘ^∞ B ∪_{N₂} (A ∪_{N₁} W)`. -/
def gluedSplitDiffeo (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W)
    (hclAB : IsClosed (Set.range (cA.sum cB).bdy)) (hclW : IsClosed (Set.range cW.bdy))
    (hclA : IsClosed (Set.range cA.bdy)) (hclB : IsClosed (Set.range cB.bdy))
    (hclW₁ : IsClosed (Set.range cW.splitSumLeft.bdy))
    (hclR : IsClosed (Set.range ((splitGluingFirst cA cW hclA hclW₁).pushCollarRight cW.splitSumRight
      (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))).bdy)) :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1))
      (GluingData.mk (cA.sum cB) cW hclAB hclW).GluedManifold
      (splitGluingSeq cA cB cW hclA hclB hclW₁ hclR).GluedManifold ∞ :=
  let Dsum : GluingData (𝓡 d) ∞ (N₁ ⊕ N₂) (A ⊕ B) W := ⟨cA.sum cB, cW, hclAB, hclW⟩
  let D₁ := splitGluingFirst cA cW hclA hclW₁
  let Dseq := splitGluingSeq cA cB cW hclA hclB hclW₁ hclR
  { toEquiv :=
      { toFun := Dsum.liftMap (Sum.elim (Dseq.ι₂ ∘ D₁.ι₁) Dseq.ι₁) (Dseq.ι₂ ∘ D₁.ι₂) fun
          | .inl x => congrArg Dseq.ι₂ (D₁.ι₁_bdy_eq_ι₂_bdy x) | .inr y => Dseq.ι₁_bdy_eq_ι₂_bdy y
        invFun := Dseq.liftMap (Dsum.ι₁ ∘ Sum.inr) (D₁.liftMap (Dsum.ι₁ ∘ Sum.inl) Dsum.ι₂ fun x ↦ Dsum.ι₁_bdy_eq_ι₂_bdy (.inl x))
          fun y ↦ Dsum.ι₁_bdy_eq_ι₂_bdy (.inr y)
        left_inv := fun z ↦ Quotient.inductionOn' z fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
        right_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr u => Quotient.inductionOn' u fun | .inl _ => rfl | .inr _ => rfl }
    contMDiff_toFun := contMDiff_gluedSplitTo cA cB cW hclAB hclW hclA hclB hclW₁ hclR
    contMDiff_invFun := contMDiff_gluedSplitInv cA cB cW hclAB hclW hclA hclB hclW₁ hclR }

/-- Splitting identity in `UnorientedBordismGroup (d + 1) X`:
`[(A ⊕ B) ∪_{N₁ ⊕ N₂} W] = [B ∪_{N₂} (A ∪_{N₁} W)]`. -/
theorem glued_split_eq {X : Type} [TopologicalSpace X]
    [CompactSpace N₁] [CompactSpace N₂] [T2Space A] [CompactSpace A] [T2Space B] [CompactSpace B] [T2Space W] [CompactSpace W]
    (cA : BoundaryCollar (𝓡 d) ∞ N₁ A) (cB : BoundaryCollar (𝓡 d) ∞ N₂ B)
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W)
    (hA : Set.range cA.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary A)
    (hB : Set.range cB.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary B)
    (hW : Set.range cW.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (fA : A → X) (fB : B → X) (fW : W → X) (hfA : Continuous fA) (hfB : Continuous fB) (hfW : Continuous fW)
    (h1 : ∀ x, fA (cA.bdy x) = fW (cW.bdy (.inl x))) (h2 : ∀ y, fB (cB.bdy y) = fW (cW.bdy (.inr y))) :
    have hAB : Set.range (cA.sum cB).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (A ⊕ B) := range_sum_bdy_eq cA cB hA hB
    have hclA : IsClosed (Set.range cA.bdy) := hA ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
    have hclW₁ : IsClosed (Set.range cW.splitSumLeft.bdy) := (isCompact_range cW.splitSumLeft.continuous_bdy).isClosed
    have hWsplit : Set.range cW.splitSumLeft.bdy ∪ Set.range cW.splitSumRight.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary W := by
      rw [← hW]; ext w; constructor
      · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩); exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]
      · rintro ⟨x | y, rfl⟩; exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
    let D₁ := splitGluingFirst cA cW hclA hclW₁
    have hD₁bdy : Set.range (D₁.pushCollarRight cW.splitSumRight
        (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))).bdy =
        ((𝓡 d).prod (𝓡∂ 1)).boundary D₁.GluedManifold :=
      range_pushCollarRight_bdy_eq D₁ cW.splitSumRight _ hA hWsplit
    gluedClosedClass (cA.sum cB) cW hAB hW (Sum.elim fA fB) fW (hfA.sumElim hfB) hfW (fun | .inl x => h1 x | .inr y => h2 y) =
    gluedClosedClass cB (D₁.pushCollarRight cW.splitSumRight
      (cW.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cW.splitSumLeft))) hB hD₁bdy
      fB (D₁.liftMap fA fW h1) hfB (D₁.continuous_liftMap fA fW hfA hfW h1) h2 := by
  intro hAB hclA hclW₁ hWsplit D₁ hD₁bdy
  have hclAB : IsClosed (Set.range (cA.sum cB).bdy) := hAB ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  have hclW : IsClosed (Set.range cW.bdy) := hW ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  have hclB : IsClosed (Set.range cB.bdy) := hB ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  have hclR : IsClosed (Set.range (D₁.pushCollarRight cW.splitSumRight _).bdy) :=
    hD₁bdy ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  exact gluedClosedClass_eq_of_diffeo (gluedSplitDiffeo cA cB cW hclAB hclW hclA hclB hclW₁ hclR) fun z ↦
    Quotient.inductionOn' z fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

end Split

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
