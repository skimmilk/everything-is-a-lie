/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismCutAndPaste

/-!
# Associativity of Smooth Collar Gluing

Provides pointwise smoothness transfer lemmas across `GluingData.ι₁` and `GluingData.ι₂`,
helper lemmas for `pushCollarLeft`/`pushCollarRight` and `splitSumLeft`/`splitSumRight`, the
smooth associativity diffeomorphism

  `gluedAssocDiffeo : (A ∪_{N₁} B) ∪_{N₂} C ≃ₘ^∞ A ∪_{N₁} (B ∪_{N₂} C)`

for disjoint boundary collars on `B`, and the bordism-class identity `glued_assoc_eq`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section GluingAssocHelpers

variable {d : ℕ}

lemma range_bdy_subset_target {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) : Set.range c.bdy ⊆ c.target :=
  fun _ ⟨x, hx⟩ ↦ hx ▸ c.bdy_mem_target x

lemma contMDiff_liftSub {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) X]
    [TopologicalSpace Y] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Y]
    {U : Opens X} {V W : Opens Y} (h : U → V) (hsub : ∀ u : U, (h u).1 ∈ W)
    (hh : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ h) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun u : U ↦ (⟨(h u).1, hsub u⟩ : W)) :=
  (BoundaryCollar.contMDiff_opens_iff (f := fun u : U ↦ (⟨(h u).1, hsub u⟩ : W))).mpr
    ((contMDiff_subtype_val (U := V)).comp hh)

lemma contMDiffAt_of_diffeo_eq {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) X]
    [TopologicalSpace Y] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Y]
    {f : X → Y} {U : Opens X} {V : Opens Y} {φ : U → V}
    (hφ : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ φ) {x : X} (hx : x ∈ U)
    (heq : ∀ u : U, f u.1 = (φ u).1) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ f x :=
  (contMDiffAt_subtype_iff (U := U) (f := f) (x := ⟨x, hx⟩)).mp
    ((contMDiff_subtype_val.comp hφ).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))

lemma contMDiffAt_ι₁ {N A B : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N A B) {a : A} (ha : a ∉ Set.range D.c₁.bdy) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ D.ι₁ a :=
  contMDiffAt_of_diffeo_eq (φ := D.openEmbedLeftDiffeo) D.openEmbedLeftDiffeo.contMDiff ha fun _ ↦ rfl

lemma contMDiffAt_ι₂ {N A B : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N A B) {b : B} (hb : b ∉ Set.range D.c₂.bdy) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ D.ι₂ b :=
  contMDiffAt_of_diffeo_eq (φ := D.openEmbedRightDiffeo) D.openEmbedRightDiffeo.contMDiff hb fun _ ↦ rfl

lemma contMDiffAt_of_comp_ι₁ {N A B Y : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    [TopologicalSpace Y] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Y]
    (D : GluingData (𝓡 d) ∞ N A B) {f : D.GluedManifold → Y} {a : A} (ha : a ∉ Set.range D.c₁.bdy)
    (hf : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun x ↦ f (D.ι₁ x)) a) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ f (D.ι₁ a) := by
  let w₀ : D.U₁Open := D.openEmbedLeftDiffeo ⟨a, ha⟩
  have hw₀ : (D.openEmbedLeftDiffeo.symm w₀).1 = a := congrArg Subtype.val (D.openEmbedLeftDiffeo.symm_apply_apply ⟨a, ha⟩)
  have hf' : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun x ↦ f (D.ι₁ x)) (D.openEmbedLeftDiffeo.symm w₀).1 := by
    rw [hw₀]; exact hf
  have hcomp : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun w : D.U₁Open ↦ f (D.ι₁ (D.openEmbedLeftDiffeo.symm w).1)) w₀ :=
    ContMDiffAt.comp (g := fun x ↦ f (D.ι₁ x)) w₀ hf'
      ((contMDiff_subtype_val (U := D.complBdy₁Open)).comp D.openEmbedLeftDiffeo.symm.contMDiff).contMDiffAt
  refine (contMDiffAt_subtype_iff (U := D.U₁Open) (f := f) (x := w₀)).mp (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_))
  change f w.1 = f (D.openEmbedLeftDiffeo (D.openEmbedLeftDiffeo.symm w)).1
  rw [D.openEmbedLeftDiffeo.apply_symm_apply]

lemma contMDiffAt_of_comp_ι₂ {N A B Y : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    [TopologicalSpace Y] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Y]
    (D : GluingData (𝓡 d) ∞ N A B) {f : D.GluedManifold → Y} {b : B} (hb : b ∉ Set.range D.c₂.bdy)
    (hf : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun y ↦ f (D.ι₂ y)) b) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ f (D.ι₂ b) := by
  let w₀ : D.U₂Open := D.openEmbedRightDiffeo ⟨b, hb⟩
  have hw₀ : (D.openEmbedRightDiffeo.symm w₀).1 = b := congrArg Subtype.val (D.openEmbedRightDiffeo.symm_apply_apply ⟨b, hb⟩)
  have hf' : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun y ↦ f (D.ι₂ y)) (D.openEmbedRightDiffeo.symm w₀).1 := by
    rw [hw₀]; exact hf
  have hcomp : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun w : D.U₂Open ↦ f (D.ι₂ (D.openEmbedRightDiffeo.symm w).1)) w₀ :=
    ContMDiffAt.comp (g := fun y ↦ f (D.ι₂ y)) w₀ hf'
      ((contMDiff_subtype_val (U := D.complBdy₂Open)).comp D.openEmbedRightDiffeo.symm.contMDiff).contMDiffAt
  refine (contMDiffAt_subtype_iff (U := D.U₂Open) (f := f) (x := w₀)).mp (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_))
  change f w.1 = f (D.openEmbedRightDiffeo (D.openEmbedRightDiffeo.symm w)).1
  rw [D.openEmbedRightDiffeo.apply_symm_apply]

lemma mem_pushCollarLeft_target_iff {N₁ N₂ A B : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N₁ A B) (cL : BoundaryCollar (𝓡 d) ∞ N₂ A) (hd : Disjoint cL.target (Set.range D.c₁.bdy))
    {a : A} (ha : a ∈ cL.target) : D.ι₁ a ∈ (D.pushCollarLeft cL hd).target := by
  have h1 : (D.pushCollarLeft cL hd).val ⟨cL.symmVal ⟨a, ha⟩, cL.symmVal_mem_collar ⟨a, ha⟩⟩ = D.ι₁ a := by
    change D.ι₁ (cL.val ⟨cL.symmVal ⟨a, ha⟩, cL.symmVal_mem_collar ⟨a, ha⟩⟩) = D.ι₁ a
    rw [cL.val_symmVal ⟨a, ha⟩]
  exact h1 ▸ (D.pushCollarLeft cL hd).val_mem_target _

lemma symmVal_pushCollarLeft {N₁ N₂ A B : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N₁ A B) (cL : BoundaryCollar (𝓡 d) ∞ N₂ A) (hd : Disjoint cL.target (Set.range D.c₁.bdy))
    {a : A} (ha : a ∈ cL.target) (hmem : D.ι₁ a ∈ (D.pushCollarLeft cL hd).target) :
    (D.pushCollarLeft cL hd).symmVal ⟨D.ι₁ a, hmem⟩ = cL.symmVal ⟨a, ha⟩ := by
  have h1 : (D.pushCollarLeft cL hd).val ⟨cL.symmVal ⟨a, ha⟩, cL.symmVal_mem_collar ⟨a, ha⟩⟩ = D.ι₁ a := by
    change D.ι₁ (cL.val ⟨cL.symmVal ⟨a, ha⟩, cL.symmVal_mem_collar ⟨a, ha⟩⟩) = D.ι₁ a
    rw [cL.val_symmVal ⟨a, ha⟩]
  exact congrArg Subtype.val ((D.pushCollarLeft cL hd).toDiffeomorph.injective
    (Subtype.ext (((D.pushCollarLeft cL hd).val_symmVal ⟨D.ι₁ a, hmem⟩).trans h1.symm)))

lemma mem_pushCollarRight_target_iff {N₁ N₂ A B : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N₁ A B) (cR : BoundaryCollar (𝓡 d) ∞ N₂ B) (hd : Disjoint cR.target (Set.range D.c₂.bdy))
    {b : B} (hb : b ∈ cR.target) : D.ι₂ b ∈ (D.pushCollarRight cR hd).target := by
  have h1 : (D.pushCollarRight cR hd).val ⟨cR.symmVal ⟨b, hb⟩, cR.symmVal_mem_collar ⟨b, hb⟩⟩ = D.ι₂ b := by
    change D.ι₂ (cR.val ⟨cR.symmVal ⟨b, hb⟩, cR.symmVal_mem_collar ⟨b, hb⟩⟩) = D.ι₂ b
    rw [cR.val_symmVal ⟨b, hb⟩]
  exact h1 ▸ (D.pushCollarRight cR hd).val_mem_target _

lemma symmVal_pushCollarRight {N₁ N₂ A B : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N₁ A B) (cR : BoundaryCollar (𝓡 d) ∞ N₂ B) (hd : Disjoint cR.target (Set.range D.c₂.bdy))
    {b : B} (hb : b ∈ cR.target) (hmem : D.ι₂ b ∈ (D.pushCollarRight cR hd).target) :
    (D.pushCollarRight cR hd).symmVal ⟨D.ι₂ b, hmem⟩ = cR.symmVal ⟨b, hb⟩ := by
  have h1 : (D.pushCollarRight cR hd).val ⟨cR.symmVal ⟨b, hb⟩, cR.symmVal_mem_collar ⟨b, hb⟩⟩ = D.ι₂ b := by
    change D.ι₂ (cR.val ⟨cR.symmVal ⟨b, hb⟩, cR.symmVal_mem_collar ⟨b, hb⟩⟩) = D.ι₂ b
    rw [cR.val_symmVal ⟨b, hb⟩]
  exact congrArg Subtype.val ((D.pushCollarRight cR hd).toDiffeomorph.injective
    (Subtype.ext (((D.pushCollarRight cR hd).val_symmVal ⟨D.ι₂ b, hmem⟩).trans h1.symm)))

lemma mem_splitSumLeft_target {N₁ N₂ W : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W) {w : W} (hw : w ∈ cW.splitSumLeft.target) :
    ∃ hw' : w ∈ cW.target, cW.symmVal ⟨w, hw'⟩ = (.inl (cW.splitSumLeft.symmVal ⟨w, hw⟩).1, (cW.splitSumLeft.symmVal ⟨w, hw⟩).2) := by
  let q := cW.splitSumLeft.symmVal ⟨w, hw⟩
  have h1 : cW.val ⟨(.inl q.1, q.2), cW.splitSumLeft.symmVal_mem_collar ⟨w, hw⟩⟩ = w :=
    cW.splitSumLeft.val_symmVal ⟨w, hw⟩
  exact ⟨h1 ▸ cW.val_mem_target _, congrArg Subtype.val (cW.toDiffeomorph.injective
    (Subtype.ext ((cW.val_symmVal ⟨w, h1 ▸ cW.val_mem_target _⟩).trans h1.symm)))⟩

lemma mem_splitSumRight_target {N₁ N₂ W : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W) {w : W} (hw : w ∈ cW.splitSumRight.target) :
    ∃ hw' : w ∈ cW.target, cW.symmVal ⟨w, hw'⟩ = (.inr (cW.splitSumRight.symmVal ⟨w, hw⟩).1, (cW.splitSumRight.symmVal ⟨w, hw⟩).2) := by
  let q := cW.splitSumRight.symmVal ⟨w, hw⟩
  have h1 : cW.val ⟨(.inr q.1, q.2), cW.splitSumRight.symmVal_mem_collar ⟨w, hw⟩⟩ = w :=
    cW.splitSumRight.val_symmVal ⟨w, hw⟩
  exact ⟨h1 ▸ cW.val_mem_target _, congrArg Subtype.val (cW.toDiffeomorph.injective
    (Subtype.ext ((cW.val_symmVal ⟨w, h1 ▸ cW.val_mem_target _⟩).trans h1.symm)))⟩

lemma splitSum_mem_or {N₁ N₂ W : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    (cW : BoundaryCollar (𝓡 d) ∞ (N₁ ⊕ N₂) W) {w : W} (hw : w ∈ cW.target) :
    (∃ h1 : w ∈ cW.splitSumLeft.target, (cW.symmVal ⟨w, hw⟩).1 = .inl (cW.splitSumLeft.symmVal ⟨w, h1⟩).1) ∨
    (∃ h2 : w ∈ cW.splitSumRight.target, (cW.symmVal ⟨w, hw⟩).1 = .inr (cW.splitSumRight.symmVal ⟨w, h2⟩).1) := by
  rcases hq : (cW.symmVal ⟨w, hw⟩).1 with x | y
  · have hv : cW.splitSumLeft.val ⟨(x, (cW.symmVal ⟨w, hw⟩).2), cW.symmVal_mem_collar ⟨w, hw⟩⟩ = w := by
      change cW.val ⟨(.inl x, (cW.symmVal ⟨w, hw⟩).2), _⟩ = w
      rw [← hq]; exact cW.val_symmVal ⟨w, hw⟩
    have h1 : w ∈ cW.splitSumLeft.target := hv ▸ cW.splitSumLeft.val_mem_target _
    obtain ⟨_, hs⟩ := mem_splitSumLeft_target cW h1
    exact Or.inl ⟨h1, by rw [← hq, hs]⟩
  · have hv : cW.splitSumRight.val ⟨(y, (cW.symmVal ⟨w, hw⟩).2), cW.symmVal_mem_collar ⟨w, hw⟩⟩ = w := by
      change cW.val ⟨(.inr y, (cW.symmVal ⟨w, hw⟩).2), _⟩ = w
      rw [← hq]; exact cW.val_symmVal ⟨w, hw⟩
    have h2 : w ∈ cW.splitSumRight.target := hv ▸ cW.splitSumRight.val_mem_target _
    obtain ⟨_, hs⟩ := mem_splitSumRight_target cW h2
    exact Or.inr ⟨h2, by rw [← hq, hs]⟩

lemma range_pushCollarRight_bdy_eq {N₁ N₂ A B : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N₁ A B) (cR : BoundaryCollar (𝓡 d) ∞ N₂ B) (hd : Disjoint cR.target (Set.range D.c₂.bdy))
    (hA : Set.range D.c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary A)
    (hB : Set.range D.c₂.bdy ∪ Set.range cR.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary B) :
    Set.range (D.pushCollarRight cR hd).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary D.GluedManifold := by
  rw [D.boundary_gluedManifold enatTop_ne_zero, ← hA, ← hB, Set.sdiff_self, Set.image_empty, Set.empty_union]
  ext z; constructor
  · rintro ⟨y, rfl⟩
    exact ⟨cR.bdy y, ⟨Or.inr ⟨y, rfl⟩, fun h ↦ Set.disjoint_left.mp hd (cR.bdy_mem_target y) h⟩, rfl⟩
  · rintro ⟨b, ⟨h1 | ⟨y, rfl⟩, h2⟩, rfl⟩
    · exact absurd h1 h2
    · exact ⟨y, rfl⟩

lemma range_pushCollarLeft_bdy_eq {N₁ N₂ A B : Type*}
    [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
    (D : GluingData (𝓡 d) ∞ N₂ A B) (cL : BoundaryCollar (𝓡 d) ∞ N₁ A) (hd : Disjoint cL.target (Set.range D.c₁.bdy))
    (hA : Set.range cL.bdy ∪ Set.range D.c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary A)
    (hB : Set.range D.c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary B) :
    Set.range (D.pushCollarLeft cL hd).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary D.GluedManifold := by
  rw [D.boundary_gluedManifold enatTop_ne_zero, ← hA, ← hB, Set.sdiff_self, Set.image_empty, Set.union_empty]
  ext z; constructor
  · rintro ⟨x, rfl⟩
    exact ⟨cL.bdy x, ⟨Or.inl ⟨x, rfl⟩, fun h ↦ Set.disjoint_left.mp hd (cL.bdy_mem_target x) h⟩, rfl⟩
  · rintro ⟨a, ⟨⟨x, rfl⟩ | h1, h2⟩, rfl⟩
    · exact ⟨x, rfl⟩
    · exact absurd h1 h2

end GluingAssocHelpers

/-! ### Associativity Diffeomorphism `(A ∪_{N₁} B) ∪_{N₂} C ≃ₘ^∞ A ∪_{N₁} (B ∪_{N₂} C)` -/

section Assoc

variable {d : ℕ} {N₁ N₂ A B C : Type}
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₂] [IsManifold (𝓡 d) ∞ N₂]
  [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) A] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) B] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ B]
  [TopologicalSpace C] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) C] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ C]

/-- Left-associated gluing data `(A ∪_{N₁} B) ∪_{N₂} C`. -/
def assocGluingLeft (D₁ : GluingData (𝓡 d) ∞ N₁ A B) (D₂ : GluingData (𝓡 d) ∞ N₂ B C)
    (hdisj : Disjoint D₁.c₂.target D₂.c₁.target)
    (hclosedL : IsClosed (Set.range (D₁.pushCollarRight D₂.c₁ (hdisj.symm.mono_right (range_bdy_subset_target D₁.c₂))).bdy)) :
    GluingData (𝓡 d) ∞ N₂ D₁.GluedManifold C where
  c₁ := D₁.pushCollarRight D₂.c₁ (hdisj.symm.mono_right (range_bdy_subset_target D₁.c₂))
  c₂ := D₂.c₂
  hclosed₁ := hclosedL
  hclosed₂ := D₂.hclosed₂

/-- Right-associated gluing data `A ∪_{N₁} (B ∪_{N₂} C)`. -/
def assocGluingRight (D₁ : GluingData (𝓡 d) ∞ N₁ A B) (D₂ : GluingData (𝓡 d) ∞ N₂ B C)
    (hdisj : Disjoint D₁.c₂.target D₂.c₁.target)
    (hclosedR : IsClosed (Set.range (D₂.pushCollarLeft D₁.c₂ (hdisj.mono_right (range_bdy_subset_target D₂.c₁))).bdy)) :
    GluingData (𝓡 d) ∞ N₁ A D₂.GluedManifold where
  c₁ := D₁.c₁
  c₂ := D₂.pushCollarLeft D₁.c₂ (hdisj.mono_right (range_bdy_subset_target D₂.c₁))
  hclosed₁ := D₁.hclosed₁
  hclosed₂ := hclosedR

/-- `C^∞` associativity diffeomorphism `(A ∪_{N₁} B) ∪_{N₂} C ≃ₘ^∞ A ∪_{N₁} (B ∪_{N₂} C)` for
disjoint boundary collars `D₁.c₂, D₂.c₁` on `B`. -/
def gluedAssocDiffeo (D₁ : GluingData (𝓡 d) ∞ N₁ A B) (D₂ : GluingData (𝓡 d) ∞ N₂ B C)
    (hdisj : Disjoint D₁.c₂.target D₂.c₁.target)
    (hclosedL : IsClosed (Set.range (D₁.pushCollarRight D₂.c₁ (hdisj.symm.mono_right (range_bdy_subset_target D₁.c₂))).bdy))
    (hclosedR : IsClosed (Set.range (D₂.pushCollarLeft D₁.c₂ (hdisj.mono_right (range_bdy_subset_target D₂.c₁))).bdy)) :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1))
      (assocGluingLeft D₁ D₂ hdisj hclosedL).GluedManifold
      (assocGluingRight D₁ D₂ hdisj hclosedR).GluedManifold ∞ := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let hdR : Disjoint D₂.c₁.target (Set.range D₁.c₂.bdy) := hdisj.symm.mono_right (range_bdy_subset_target D₁.c₂)
  let hdL : Disjoint D₁.c₂.target (Set.range D₂.c₁.bdy) := hdisj.mono_right (range_bdy_subset_target D₂.c₁)
  let DL := assocGluingLeft D₁ D₂ hdisj hclosedL
  let DR := assocGluingRight D₁ D₂ hdisj hclosedR
  let toF : DL.GluedManifold → DR.GluedManifold :=
    DL.liftMap (D₁.liftMap DR.ι₁ (DR.ι₂ ∘ D₂.ι₁) fun x ↦ DR.ι₁_bdy_eq_ι₂_bdy x) (DR.ι₂ ∘ D₂.ι₂)
      fun y ↦ congrArg DR.ι₂ (D₂.ι₁_bdy_eq_ι₂_bdy y)
  let invF : DR.GluedManifold → DL.GluedManifold :=
    DR.liftMap (DL.ι₁ ∘ D₁.ι₁) (D₂.liftMap (DL.ι₁ ∘ D₁.ι₂) DL.ι₂ fun y ↦ DL.ι₁_bdy_eq_ι₂_bdy y)
      fun x ↦ congrArg DL.ι₁ (D₁.ι₁_bdy_eq_ι₂_bdy x)
  have hL : LeftInverse invF toF := fun z ↦ Quotient.inductionOn' z fun
    | .inl u => Quotient.inductionOn' u fun | .inl _ => rfl | .inr _ => rfl
    | .inr _ => rfl
  have hR : RightInverse invF toF := fun z ↦ Quotient.inductionOn' z fun
    | .inl _ => rfl
    | .inr u => Quotient.inductionOn' u fun | .inl _ => rfl | .inr _ => rfl
  have hto_cm : ContMDiff J J ∞ toF := fun z ↦ by
    rcases DL.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨y₀⟩ := DL.nonempty_N_of_mem_U_seam hz
      have hseamSub : ∀ w : gluedSeamOpen D₂, w.1 ∈ DR.complBdy₂Open := fun ⟨w, hw⟩ ⟨x, hx⟩ ↦ by
        rcases hw with ⟨b, hb, hEq⟩ | ⟨c, _, hEq⟩
        · exact Set.disjoint_left.mp hdisj (D₂.ι₁_injective (hx.trans hEq.symm) ▸ D₁.c₂.bdy_mem_target x) hb
        · obtain ⟨y, hy, _⟩ := (D₂.ι₁_eq_ι₂_iff).mp (hx.trans hEq.symm)
          exact Set.disjoint_left.mp hdL (D₁.c₂.bdy_mem_target x) ⟨y, hy.symm⟩
      let hS : gluedSeamOpen DL → gluedSeamOpen D₂ := fun w ↦ (seamDiffeo D₂ y₀).symm (seamDiffeo DL y₀ w)
      let fS : gluedSeamOpen DL → DR.U₂Open := fun w ↦ DR.openEmbedRightDiffeo ⟨(hS w).1, hseamSub (hS w)⟩
      refine contMDiffAt_of_diffeo_eq (φ := fS)
        (DR.openEmbedRightDiffeo.contMDiff.comp (contMDiff_liftSub hS (fun w ↦ hseamSub (hS w))
          ((seamDiffeo D₂ y₀).symm.contMDiff.comp (seamDiffeo DL y₀).contMDiff))) hz fun ⟨w, hw⟩ ↦ ?_
      change toF w = DR.ι₂ ((seamDiffeo D₂ y₀).symm (seamDiffeo DL y₀ ⟨w, hw⟩)).1
      rcases hw with ⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩
      · rcases hu with ⟨_, ⟨⟨b, _⟩, hb, rfl⟩, hEq⟩
        have hEq' : D₁.ι₂ b = u := hEq; subst hEq'
        have hmem : D₁.ι₂ b ∈ DL.c₁.target := mem_pushCollarRight_target_iff D₁ D₂.c₁ hdR hb
        have hst : seamDiffeo DL y₀ ⟨DL.ι₁ (D₁.ι₂ b), Or.inl ⟨D₁.ι₂ b, hmem, rfl⟩⟩ = seamDiffeo D₂ y₀ ⟨D₂.ι₁ b, Or.inl ⟨b, hb, rfl⟩⟩ := by
          apply Subtype.ext; change DL.seamToFun y₀ (DL.ι₁ (D₁.ι₂ b)) = D₂.seamToFun y₀ (D₂.ι₁ b)
          have hb' : b ∈ D₂.c₁.target := hb
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hmem, hb', ↓reduceDIte]
          exact congrArg (fun p : N₂ × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 - p.2.1 0))) (symmVal_pushCollarRight D₁ D₂.c₁ hdR hb' hmem)
        rw [hst, (seamDiffeo D₂ y₀).symm_apply_apply]; rfl
      · have hst : seamDiffeo DL y₀ ⟨DL.ι₂ c, Or.inr ⟨c, hc, rfl⟩⟩ = seamDiffeo D₂ y₀ ⟨D₂.ι₂ c, Or.inr ⟨c, hc, rfl⟩⟩ := by
          apply Subtype.ext; change DL.seamToFun y₀ (DL.ι₂ c) = D₂.seamToFun y₀ (D₂.ι₂ c)
          have hc2 : c ∈ D₂.c₂.target := hc
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hc, hc2, ↓reduceDIte]; rfl
        rw [hst, (seamDiffeo D₂ y₀).symm_apply_apply]; rfl
    · refine contMDiffAt_of_comp_ι₁ DL hu ?_
      rcases D₁.mem_U_seam_or_U₁_or_U₂ u with huS | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨x₀⟩ := D₁.nonempty_N_of_mem_U_seam huS
        refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo DR x₀).symm ∘ seamDiffeo D₁ x₀)
          ((seamDiffeo DR x₀).symm.contMDiff.comp (seamDiffeo D₁ x₀).contMDiff) huS fun ⟨v, hvS⟩ ↦ ?_
        change toF (DL.ι₁ v) = ((seamDiffeo DR x₀).symm (seamDiffeo D₁ x₀ ⟨v, hvS⟩)).1
        rcases hvS with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · have hst : seamDiffeo D₁ x₀ ⟨D₁.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ = seamDiffeo DR x₀ ⟨DR.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ := by
            apply Subtype.ext; change D₁.seamToFun x₀ (D₁.ι₁ a) = DR.seamToFun x₀ (DR.ι₁ a)
            have haR : a ∈ DR.c₁.target := ha
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, haR, ↓reduceDIte]; rfl
          rw [hst, (seamDiffeo DR x₀).symm_apply_apply]; rfl
        · have hmem : D₂.ι₁ b ∈ DR.c₂.target := mem_pushCollarLeft_target_iff D₂ D₁.c₂ hdL hb
          have hst : seamDiffeo D₁ x₀ ⟨D₁.ι₂ b, Or.inr ⟨b, hb, rfl⟩⟩ = seamDiffeo DR x₀ ⟨DR.ι₂ (D₂.ι₁ b), Or.inr ⟨D₂.ι₁ b, hmem, rfl⟩⟩ := by
            apply Subtype.ext; change D₁.seamToFun x₀ (D₁.ι₂ b) = DR.seamToFun x₀ (DR.ι₂ (D₂.ι₁ b))
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hb, hmem, ↓reduceDIte]
            exact congrArg (fun p : N₁ × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (symmVal_pushCollarLeft D₂ D₁.c₂ hdL hb hmem).symm
          rw [hst, (seamDiffeo DR x₀).symm_apply_apply]; rfl
      · exact contMDiffAt_of_comp_ι₁ D₁ ha (contMDiffAt_ι₁ DR ha)
      · have hb2 : b ∉ Set.range D₂.c₁.bdy := fun ⟨y, hy⟩ ↦ hu ⟨y, congrArg D₁.ι₂ hy⟩
        have hnb1 : D₂.ι₁ b ∉ Set.range DR.c₂.bdy := fun ⟨x, hx⟩ ↦ hb ⟨x, D₂.ι₁_injective hx⟩
        exact contMDiffAt_of_comp_ι₂ D₁ hb ((contMDiffAt_ι₂ DR hnb1).comp b (contMDiffAt_ι₁ D₂ hb2))
    · have hnb : D₂.ι₂ c ∉ Set.range DR.c₂.bdy := fun ⟨x, hx⟩ ↦ by
        obtain ⟨y, _, hy⟩ := (D₂.ι₁_eq_ι₂_iff).mp hx; exact hc ⟨y, hy.symm⟩
      exact contMDiffAt_of_comp_ι₂ DL hc ((contMDiffAt_ι₂ DR hnb).comp c (contMDiffAt_ι₂ D₂ hc))
  have hinv_cm : ContMDiff J J ∞ invF := fun z ↦ by
    rcases DR.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨x₀⟩ := DR.nonempty_N_of_mem_U_seam hz
      have hseamSub : ∀ w : gluedSeamOpen D₁, w.1 ∈ DL.complBdy₁Open := fun ⟨w, hw⟩ ⟨y, hy⟩ ↦ by
        rcases hw with ⟨a, _, hEq⟩ | ⟨b, hb, hEq⟩
        · obtain ⟨x, _, hx⟩ := (D₁.ι₁_eq_ι₂_iff).mp (hEq.trans hy.symm)
          exact Set.disjoint_left.mp hdR (D₂.c₁.bdy_mem_target y) ⟨x, hx.symm⟩
        · exact Set.disjoint_left.mp hdisj hb (D₁.ι₂_injective (hy.trans hEq.symm) ▸ D₂.c₁.bdy_mem_target y)
      let hS : gluedSeamOpen DR → gluedSeamOpen D₁ := fun w ↦ (seamDiffeo D₁ x₀).symm (seamDiffeo DR x₀ w)
      let fS : gluedSeamOpen DR → DL.U₁Open := fun w ↦ DL.openEmbedLeftDiffeo ⟨(hS w).1, hseamSub (hS w)⟩
      refine contMDiffAt_of_diffeo_eq (φ := fS)
        (DL.openEmbedLeftDiffeo.contMDiff.comp (contMDiff_liftSub hS (fun w ↦ hseamSub (hS w))
          ((seamDiffeo D₁ x₀).symm.contMDiff.comp (seamDiffeo DR x₀).contMDiff))) hz fun ⟨w, hw⟩ ↦ ?_
      change invF w = DL.ι₁ ((seamDiffeo D₁ x₀).symm (seamDiffeo DR x₀ ⟨w, hw⟩)).1
      rcases hw with ⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩
      · have hst : seamDiffeo DR x₀ ⟨DR.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ = seamDiffeo D₁ x₀ ⟨D₁.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ := by
          apply Subtype.ext; change DR.seamToFun x₀ (DR.ι₁ a) = D₁.seamToFun x₀ (D₁.ι₁ a)
          have ha1 : a ∈ D₁.c₁.target := ha
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, ha, ha1, ↓reduceDIte]; rfl
        rw [hst, (seamDiffeo D₁ x₀).symm_apply_apply]; rfl
      · rcases hu with ⟨_, ⟨⟨b, _⟩, hb, rfl⟩, hEq⟩
        have hEq' : D₂.ι₁ b = u := hEq; subst hEq'
        have hmem : D₂.ι₁ b ∈ DR.c₂.target := mem_pushCollarLeft_target_iff D₂ D₁.c₂ hdL hb
        have hst : seamDiffeo DR x₀ ⟨DR.ι₂ (D₂.ι₁ b), Or.inr ⟨D₂.ι₁ b, hmem, rfl⟩⟩ = seamDiffeo D₁ x₀ ⟨D₁.ι₂ b, Or.inr ⟨b, hb, rfl⟩⟩ := by
          apply Subtype.ext; change DR.seamToFun x₀ (DR.ι₂ (D₂.ι₁ b)) = D₁.seamToFun x₀ (D₁.ι₂ b)
          have hb' : b ∈ D₁.c₂.target := hb
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hmem, hb', ↓reduceDIte]
          exact congrArg (fun p : N₁ × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (symmVal_pushCollarLeft D₂ D₁.c₂ hdL hb' hmem)
        rw [hst, (seamDiffeo D₁ x₀).symm_apply_apply]; rfl
    · have hnb : D₁.ι₁ a ∉ Set.range DL.c₁.bdy := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, _⟩ := (D₁.ι₁_eq_ι₂_iff).mp hy.symm; exact ha ⟨x, hx.symm⟩
      exact contMDiffAt_of_comp_ι₁ DR ha ((contMDiffAt_ι₁ DL hnb).comp a (contMDiffAt_ι₁ D₁ ha))
    · refine contMDiffAt_of_comp_ι₂ DR hu ?_
      rcases D₂.mem_U_seam_or_U₁_or_U₂ u with huS | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · obtain ⟨y₀⟩ := D₂.nonempty_N_of_mem_U_seam huS
        refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo DL y₀).symm ∘ seamDiffeo D₂ y₀)
          ((seamDiffeo DL y₀).symm.contMDiff.comp (seamDiffeo D₂ y₀).contMDiff) huS fun ⟨v, hvS⟩ ↦ ?_
        change invF (DR.ι₂ v) = ((seamDiffeo DL y₀).symm (seamDiffeo D₂ y₀ ⟨v, hvS⟩)).1
        rcases hvS with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
        · have hmem : D₁.ι₂ b ∈ DL.c₁.target := mem_pushCollarRight_target_iff D₁ D₂.c₁ hdR hb
          have hst : seamDiffeo D₂ y₀ ⟨D₂.ι₁ b, Or.inl ⟨b, hb, rfl⟩⟩ = seamDiffeo DL y₀ ⟨DL.ι₁ (D₁.ι₂ b), Or.inl ⟨D₁.ι₂ b, hmem, rfl⟩⟩ := by
            apply Subtype.ext; change D₂.seamToFun y₀ (D₂.ι₁ b) = DL.seamToFun y₀ (DL.ι₁ (D₁.ι₂ b))
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hb, hmem, ↓reduceDIte]
            exact congrArg (fun p : N₂ × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 - p.2.1 0))) (symmVal_pushCollarRight D₁ D₂.c₁ hdR hb hmem).symm
          rw [hst, (seamDiffeo DL y₀).symm_apply_apply]; rfl
        · have hst : seamDiffeo D₂ y₀ ⟨D₂.ι₂ c, Or.inr ⟨c, hc, rfl⟩⟩ = seamDiffeo DL y₀ ⟨DL.ι₂ c, Or.inr ⟨c, hc, rfl⟩⟩ := by
            apply Subtype.ext; change D₂.seamToFun y₀ (D₂.ι₂ c) = DL.seamToFun y₀ (DL.ι₂ c)
            have hcL : c ∈ DL.c₂.target := hc
            simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hc, hcL, ↓reduceDIte]; rfl
          rw [hst, (seamDiffeo DL y₀).symm_apply_apply]; rfl
      · have hb1 : b ∉ Set.range D₁.c₂.bdy := fun ⟨x, hx⟩ ↦ hu ⟨x, congrArg D₂.ι₁ hx⟩
        have hnb2 : D₁.ι₂ b ∉ Set.range DL.c₁.bdy := fun ⟨y, hy⟩ ↦ hb ⟨y, D₁.ι₂_injective hy⟩
        exact contMDiffAt_of_comp_ι₁ D₂ hb ((contMDiffAt_ι₁ DL hnb2).comp b (contMDiffAt_ι₂ D₁ hb1))
      · exact contMDiffAt_of_comp_ι₂ D₂ hc (contMDiffAt_ι₂ DL hc)
  exact ⟨⟨toF, invF, hL, hR⟩, hto_cm, hinv_cm⟩

/-- Associativity of closed collar gluing in `UnorientedBordismGroup (d + 1) X`:
`[(A ∪_{N₁} B) ∪_{N₂} C] = [A ∪_{N₁} (B ∪_{N₂} C)]`. -/
theorem glued_assoc_eq {X : Type} [TopologicalSpace X]
    [CompactSpace N₁] [CompactSpace N₂] [T2Space A] [CompactSpace A] [T2Space B] [CompactSpace B] [T2Space C] [CompactSpace C]
    (D₁ : GluingData (𝓡 d) ∞ N₁ A B) (D₂ : GluingData (𝓡 d) ∞ N₂ B C)
    (hdisj : Disjoint D₁.c₂.target D₂.c₁.target)
    (hA : Set.range D₁.c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary A)
    (hB : Set.range D₁.c₂.bdy ∪ Set.range D₂.c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary B)
    (hC : Set.range D₂.c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary C)
    (fA : A → X) (fB : B → X) (fC : C → X) (hfA : Continuous fA) (hfB : Continuous fB) (hfC : Continuous fC)
    (h1 : ∀ x, fA (D₁.c₁.bdy x) = fB (D₁.c₂.bdy x)) (h2 : ∀ y, fB (D₂.c₁.bdy y) = fC (D₂.c₂.bdy y)) :
    gluedClosedClass (D₁.pushCollarRight D₂.c₁ (hdisj.symm.mono_right (range_bdy_subset_target D₁.c₂))) D₂.c₂
      (range_pushCollarRight_bdy_eq D₁ D₂.c₁ _ hA hB) hC
      (D₁.liftMap fA fB h1) fC (D₁.continuous_liftMap fA fB hfA hfB h1) hfC h2 =
    gluedClosedClass D₁.c₁ (D₂.pushCollarLeft D₁.c₂ (hdisj.mono_right (range_bdy_subset_target D₂.c₁)))
      hA (range_pushCollarLeft_bdy_eq D₂ D₁.c₂ _ hB hC)
      fA (D₂.liftMap fB fC h2) hfA (D₂.continuous_liftMap fB fC hfB hfC h2) h1 := by
  have hclL : IsClosed (Set.range (D₁.pushCollarRight D₂.c₁ (hdisj.symm.mono_right (range_bdy_subset_target D₁.c₂))).bdy) :=
    (range_pushCollarRight_bdy_eq D₁ D₂.c₁ _ hA hB) ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  have hclR : IsClosed (Set.range (D₂.pushCollarLeft D₁.c₂ (hdisj.mono_right (range_bdy_subset_target D₂.c₁))).bdy) :=
    (range_pushCollarLeft_bdy_eq D₂ D₁.c₂ _ hB hC) ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  exact gluedClosedClass_eq_of_diffeo (gluedAssocDiffeo D₁ D₂ hdisj hclL hclR) fun z ↦
    Quotient.inductionOn' z fun
      | .inl u => Quotient.inductionOn' u fun | .inl _ => rfl | .inr _ => rfl
      | .inr _ => rfl

end Assoc

/-! ### Post-Composition of a Boundary Collar by a Global Diffeomorphism -/

section PostCompGlobal

variable {d : ℕ}

/-- Post-compose a boundary collar with a global `C^∞` diffeomorphism `Φ : W ≃ₘ^∞ W'`. -/
def postCompGlobalDiffeo {N W W' : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [TopologicalSpace W'] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    (c : BoundaryCollar (𝓡 d) ∞ N W) (Φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) W W' ∞) :
    BoundaryCollar (𝓡 d) ∞ N W' :=
  let tgt : Opens W' := ⟨Φ '' c.target, Φ.toHomeomorph.isOpenMap _ c.isOpen_target⟩
  { targetOpen := tgt
    toDiffeomorph :=
      let ψ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) c.targetOpen tgt ∞ :=
        { toEquiv :=
            { toFun := fun w ↦ ⟨Φ w.1, ⟨w.1, w.2, rfl⟩⟩
              invFun := fun w' ↦ ⟨Φ.symm w'.1, by rcases w'.2 with ⟨w, hw, hEq⟩; rw [← hEq, Φ.symm_apply_apply]; exact hw⟩
              left_inv := fun w ↦ Subtype.ext (Φ.symm_apply_apply w.1)
              right_inv := fun w' ↦ Subtype.ext (Φ.apply_symm_apply w'.1) }
          contMDiff_toFun := (BoundaryCollar.contMDiff_opens_iff (f := fun w : c.targetOpen ↦ (⟨Φ w.1, ⟨w.1, w.2, rfl⟩⟩ : tgt))).mpr
            (Φ.contMDiff.comp (contMDiff_subtype_val (U := c.targetOpen)))
          contMDiff_invFun := (BoundaryCollar.contMDiff_opens_iff (f := fun w' : tgt ↦ (⟨Φ.symm w'.1, _⟩ : c.targetOpen))).mpr
            (Φ.symm.contMDiff.comp (contMDiff_subtype_val (U := tgt))) }
      c.toDiffeomorph.trans ψ }

lemma postCompGlobalDiffeo_bdy {N W W' : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [TopologicalSpace W'] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    (c : BoundaryCollar (𝓡 d) ∞ N W) (Φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) W W' ∞) (x : N) :
    (postCompGlobalDiffeo c Φ).bdy x = Φ (c.bdy x) := rfl

/-- Applying a global diffeomorphism `Φ : Q ≃ₘ^∞ Q'` to the right factor preserves the closed
glued bordism class `[P ∪_N Q]`. -/
theorem gluedClosedClass_postCompRight {N P Q Q' X : Type} [TopologicalSpace X]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
    [TopologicalSpace P] [T2Space P] [CompactSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
    [TopologicalSpace Q'] [T2Space Q'] [CompactSpace Q'] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q'] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q']
    (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q)
    (Φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) Q Q' ∞)
    (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (hQ' : Set.range (postCompGlobalDiffeo cQ Φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q')
    (fP : P → X) (fQ : Q → X) (hfP : Continuous fP) (hfQ : Continuous fQ)
    (ha : ∀ x, fP (cP.bdy x) = fQ (cQ.bdy x)) :
    gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ ha =
    gluedClosedClass cP (postCompGlobalDiffeo cQ Φ) hP hQ' fP (fQ ∘ Φ.symm) hfP (hfQ.comp Φ.symm.continuous)
      (fun x ↦ by rw [postCompGlobalDiffeo_bdy, Function.comp_apply, Φ.symm_apply_apply]; exact ha x) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let D₁ := fullGluingData cP cQ hP hQ
  let D₂ := fullGluingData cP (postCompGlobalDiffeo cQ Φ) hP hQ'
  have hsymm : ∀ {q : Q} (hq : q ∈ cQ.target) (hq' : Φ q ∈ (postCompGlobalDiffeo cQ Φ).target),
      (postCompGlobalDiffeo cQ Φ).symmVal ⟨Φ q, hq'⟩ = cQ.symmVal ⟨q, hq⟩ := fun {q} hq hq' ↦ by
    have hv : (postCompGlobalDiffeo cQ Φ).val ⟨cQ.symmVal ⟨q, hq⟩, cQ.symmVal_mem_collar ⟨q, hq⟩⟩ = Φ q :=
      congrArg Φ (cQ.val_symmVal ⟨q, hq⟩)
    exact congrArg Subtype.val ((postCompGlobalDiffeo cQ Φ).toDiffeomorph.injective
      (Subtype.ext (((postCompGlobalDiffeo cQ Φ).val_symmVal ⟨Φ q, hq'⟩).trans hv.symm)))
  let toF : D₁.GluedManifold → D₂.GluedManifold :=
    D₁.liftMap D₂.ι₁ (D₂.ι₂ ∘ Φ) fun x ↦ D₂.ι₁_bdy_eq_ι₂_bdy x
  let invF : D₂.GluedManifold → D₁.GluedManifold :=
    D₂.liftMap D₁.ι₁ (D₁.ι₂ ∘ Φ.symm) fun x ↦ by
      change D₁.ι₁ (cP.bdy x) = D₁.ι₂ (Φ.symm (Φ (cQ.bdy x))); rw [Φ.symm_apply_apply]; exact D₁.ι₁_bdy_eq_ι₂_bdy x
  let Ψ : Diffeomorph J J D₁.GluedManifold D₂.GluedManifold ∞ :=
    { toEquiv :=
        { toFun := toF, invFun := invF
          left_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr q => congrArg D₁.ι₂ (Φ.symm_apply_apply q)
          right_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr q' => congrArg D₂.ι₂ (Φ.apply_symm_apply q') }
      contMDiff_toFun := fun z ↦ by
        rcases D₁.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · obtain ⟨x₀⟩ := D₁.nonempty_N_of_mem_U_seam hz
          refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo D₂ x₀).symm ∘ seamDiffeo D₁ x₀)
            ((seamDiffeo D₂ x₀).symm.contMDiff.comp (seamDiffeo D₁ x₀).contMDiff) hz fun ⟨w, hw⟩ ↦ ?_
          change toF w = ((seamDiffeo D₂ x₀).symm (seamDiffeo D₁ x₀ ⟨w, hw⟩)).1
          rcases hw with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · have hst : seamDiffeo D₁ x₀ ⟨D₁.ι₁ p, Or.inl ⟨p, hp, rfl⟩⟩ = seamDiffeo D₂ x₀ ⟨D₂.ι₁ p, Or.inl ⟨p, hp, rfl⟩⟩ := by
              apply Subtype.ext; change D₁.seamToFun x₀ (D₁.ι₁ p) = D₂.seamToFun x₀ (D₂.ι₁ p)
              have hp2 : p ∈ D₂.c₁.target := hp
              simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hp, hp2, ↓reduceDIte]; rfl
            rw [hst, (seamDiffeo D₂ x₀).symm_apply_apply]; rfl
          · have hq2 : Φ q ∈ D₂.c₂.target := ⟨q, hq, rfl⟩
            have hst : seamDiffeo D₁ x₀ ⟨D₁.ι₂ q, Or.inr ⟨q, hq, rfl⟩⟩ = seamDiffeo D₂ x₀ ⟨D₂.ι₂ (Φ q), Or.inr ⟨Φ q, hq2, rfl⟩⟩ := by
              apply Subtype.ext; change D₁.seamToFun x₀ (D₁.ι₂ q) = D₂.seamToFun x₀ (D₂.ι₂ (Φ q))
              simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hq, hq2, ↓reduceDIte]
              exact congrArg (fun p : N × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (hsymm hq hq2).symm
            rw [hst, (seamDiffeo D₂ x₀).symm_apply_apply]; rfl
        · exact contMDiffAt_of_comp_ι₁ D₁ hp (contMDiffAt_ι₁ D₂ hp)
        · have hq2 : Φ q ∉ Set.range D₂.c₂.bdy := fun ⟨x, hx⟩ ↦ hq ⟨x, Φ.injective hx⟩
          exact contMDiffAt_of_comp_ι₂ D₁ hq ((contMDiffAt_ι₂ D₂ hq2).comp q Φ.contMDiff.contMDiffAt)
      contMDiff_invFun := fun z ↦ by
        rcases D₂.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨p, hp, rfl⟩ | ⟨q', hq', rfl⟩
        · obtain ⟨x₀⟩ := D₂.nonempty_N_of_mem_U_seam hz
          refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo D₁ x₀).symm ∘ seamDiffeo D₂ x₀)
            ((seamDiffeo D₁ x₀).symm.contMDiff.comp (seamDiffeo D₂ x₀).contMDiff) hz fun ⟨w, hw⟩ ↦ ?_
          change invF w = ((seamDiffeo D₁ x₀).symm (seamDiffeo D₂ x₀ ⟨w, hw⟩)).1
          rcases hw with ⟨p, hp, rfl⟩ | ⟨q', hq', rfl⟩
          · have hst : seamDiffeo D₂ x₀ ⟨D₂.ι₁ p, Or.inl ⟨p, hp, rfl⟩⟩ = seamDiffeo D₁ x₀ ⟨D₁.ι₁ p, Or.inl ⟨p, hp, rfl⟩⟩ := by
              apply Subtype.ext; change D₂.seamToFun x₀ (D₂.ι₁ p) = D₁.seamToFun x₀ (D₁.ι₁ p)
              have hp1 : p ∈ D₁.c₁.target := hp
              simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hp, hp1, ↓reduceDIte]; rfl
            rw [hst, (seamDiffeo D₁ x₀).symm_apply_apply]; rfl
          · rcases hq' with ⟨q, hq, rfl⟩
            have hq1 : q ∈ D₁.c₂.target := hq
            have hq2 : Φ q ∈ D₂.c₂.target := ⟨q, hq, rfl⟩
            have hst : seamDiffeo D₂ x₀ ⟨D₂.ι₂ (Φ q), Or.inr ⟨Φ q, hq2, rfl⟩⟩ = seamDiffeo D₁ x₀ ⟨D₁.ι₂ q, Or.inr ⟨q, hq1, rfl⟩⟩ := by
              apply Subtype.ext; change D₂.seamToFun x₀ (D₂.ι₂ (Φ q)) = D₁.seamToFun x₀ (D₁.ι₂ q)
              simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hq2, hq1, ↓reduceDIte]
              exact congrArg (fun p : N × EuclideanHalfSpace 1 ↦ (p.1, mkHalfClamped (1 + p.2.1 0))) (hsymm hq hq2)
            rw [hst, (seamDiffeo D₁ x₀).symm_apply_apply]; exact congrArg D₁.ι₂ (Φ.symm_apply_apply q)
        · exact contMDiffAt_of_comp_ι₁ D₂ hp (contMDiffAt_ι₁ D₁ hp)
        · have hq1 : Φ.symm q' ∉ Set.range D₁.c₂.bdy := fun ⟨x, hx⟩ ↦ hq' ⟨x, by change Φ (D₁.c₂.bdy x) = q'; rw [hx, Φ.apply_symm_apply]⟩
          exact contMDiffAt_of_comp_ι₂ D₂ hq' ((contMDiffAt_ι₂ D₁ hq1).comp q' Φ.symm.contMDiff.contMDiffAt) }
  exact gluedClosedClass_eq_of_diffeo Ψ fun z ↦ Quotient.inductionOn' z fun
    | .inl _ => rfl | .inr q => by change fQ (Φ.symm (Φ q)) = fQ q; rw [Φ.symm_apply_apply]

end PostCompGlobal

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
