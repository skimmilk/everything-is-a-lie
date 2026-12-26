/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ExteriorDerivative

/-!
# de Rham Mayer–Vietoris Long Exact Sequence and `ℝ`-Linear Five Lemma

Constructs the Mayer–Vietoris long exact sequence in de Rham cohomology for any open cover
`P, Q : TopologicalSpace.Opens M` (`(P : Set M) ∪ (Q : Set M) = Set.univ`) of a smooth
`σ`-compact Hausdorff `d`-manifold `M`, together with the `ℝ`-linear Four and Five Lemmas.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. `ℝ`-Linear Four Lemma (Degree 0) and Five Lemma -/

section FiveLemmaR

variable {A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : Type*}
  [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup C₁] [Module ℝ C₁]
  [AddCommGroup D₁] [Module ℝ D₁] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup A₂] [Module ℝ A₂]
  [AddCommGroup B₂] [Module ℝ B₂] [AddCommGroup C₂] [Module ℝ C₂] [AddCommGroup D₂] [Module ℝ D₂]
  [AddCommGroup E₂] [Module ℝ E₂]

/-- Degree-0 Four Lemma over `ℝ`. -/
theorem fourLemmaR_bijective_of_inj_left {f₁ : A₁ →ₗ[ℝ] B₁} {g₁ : B₁ →ₗ[ℝ] C₁} {f₂ : A₂ →ₗ[ℝ] B₂}
    {g₂ : B₂ →ₗ[ℝ] C₂} {α : A₁ →ₗ[ℝ] A₂} {β : B₁ →ₗ[ℝ] B₂} {γ : C₁ →ₗ[ℝ] C₂}
    (hf₁ : Injective f₁) (hf₂ : Injective f₂) (hex₁ : LinearMap.ker g₁ = LinearMap.range f₁)
    (hex₂ : LinearMap.ker g₂ = LinearMap.range f₂) (hsq₁ : ∀ a, β (f₁ a) = f₂ (α a))
    (hsq₂ : ∀ b, γ (g₁ b) = g₂ (β b)) (hβ : Bijective β) (hγ : Injective γ) : Bijective α := by
  refine ⟨fun a₁ a₂ h ↦ hf₁ (hβ.1 (by rw [hsq₁, hsq₁, h])), fun a₂ ↦ ?_⟩
  obtain ⟨b₁, hb₁⟩ := hβ.2 (f₂ a₂)
  have hg₂ : g₂ (β b₁) = 0 := by rw [hb₁]; exact LinearMap.mem_ker.mp (hex₂.symm ▸ ⟨a₂, rfl⟩)
  obtain ⟨a₁, ha₁⟩ := hex₁ ▸ LinearMap.mem_ker.mpr (hγ (by rw [hsq₂, hg₂, map_zero]))
  exact ⟨a₁, hf₂ (by rw [← hsq₁, ha₁, hb₁])⟩

/-- Five Lemma over `ℝ`. -/
theorem fiveLemmaR {f₁ : A₁ →ₗ[ℝ] B₁} {g₁ : B₁ →ₗ[ℝ] C₁} {h₁ : C₁ →ₗ[ℝ] D₁} {k₁ : D₁ →ₗ[ℝ] E₁}
    {f₂ : A₂ →ₗ[ℝ] B₂} {g₂ : B₂ →ₗ[ℝ] C₂} {h₂ : C₂ →ₗ[ℝ] D₂} {k₂ : D₂ →ₗ[ℝ] E₂}
    {α : A₁ →ₗ[ℝ] A₂} {β : B₁ →ₗ[ℝ] B₂} {γ : C₁ →ₗ[ℝ] C₂} {δ : D₁ →ₗ[ℝ] D₂} {ε : E₁ →ₗ[ℝ] E₂}
    (heB₁ : LinearMap.ker g₁ = LinearMap.range f₁) (heC₁ : LinearMap.ker h₁ = LinearMap.range g₁)
    (heD₁ : LinearMap.ker k₁ = LinearMap.range h₁) (heB₂ : LinearMap.ker g₂ = LinearMap.range f₂)
    (heC₂ : LinearMap.ker h₂ = LinearMap.range g₂) (heD₂ : LinearMap.ker k₂ = LinearMap.range h₂)
    (hsq₁ : ∀ a, β (f₁ a) = f₂ (α a)) (hsq₂ : ∀ b, γ (g₁ b) = g₂ (β b))
    (hsq₃ : ∀ c, δ (h₁ c) = h₂ (γ c)) (hsq₄ : ∀ d, ε (k₁ d) = k₂ (δ d))
    (hα : Surjective α) (hβ : Bijective β) (hδ : Bijective δ) (hε : Injective ε) : Bijective γ := by
  constructor
  · rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨b₁, rfl⟩ := heC₁ ▸ LinearMap.mem_ker.mpr (hδ.1 (by rw [hsq₃, hc, map_zero, map_zero]))
    obtain ⟨a₂, ha₂⟩ := heB₂ ▸ LinearMap.mem_ker.mpr (show g₂ (β b₁) = 0 by rw [← hsq₂, hc])
    obtain ⟨a₁, rfl⟩ := hα a₂; rw [show b₁ = f₁ a₁ from hβ.1 (by rw [hsq₁, ha₂])]
    exact LinearMap.mem_ker.mp (heB₁.symm ▸ ⟨a₁, rfl⟩)
  · intro c₂; obtain ⟨d₁, hd₁⟩ := hδ.2 (h₂ c₂)
    have hk₂ : k₂ (δ d₁) = 0 := by rw [hd₁]; exact LinearMap.mem_ker.mp (heD₂.symm ▸ ⟨c₂, rfl⟩)
    obtain ⟨c₁, hc₁⟩ := heD₁ ▸ LinearMap.mem_ker.mpr (hε (by rw [hsq₄, hk₂, map_zero]))
    obtain ⟨b₂, hb₂⟩ := heC₂ ▸ LinearMap.mem_ker.mpr (show h₂ (c₂ - γ c₁) = 0 by rw [map_sub, ← hsq₃, hc₁, hd₁, sub_self])
    obtain ⟨b₁, hb₁⟩ := hβ.2 b₂; refine ⟨c₁ + g₁ b₁, ?_⟩; rw [map_add, hsq₂, hb₁, hb₂]; abel

end FiveLemmaR

/-! ### 2. Open-Submanifold Pullbacks, Gluing, and Smooth Partition of Unity -/

section OpenSubmanifoldForms

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

/-- Every open subset of `ℝ^d` is `σ`-compact. -/
instance instSigmaCompactSpaceOpensEuclid (U : Opens (EuclideanSpace ℝ (Fin d))) : SigmaCompactSpace U :=
  haveI : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  inferInstance
lemma extDeriv_neg {k : ℕ} (η : DiffForm (𝓡 d) M k) : GeometricBordism.extDeriv (-η) = -GeometricBordism.extDeriv η := by
  simpa using extDeriv_smul (-1 : ℝ) η
lemma extDeriv_sub {k : ℕ} (η₁ η₂ : DiffForm (𝓡 d) M k) :
    GeometricBordism.extDeriv (η₁ - η₂) = GeometricBordism.extDeriv η₁ - GeometricBordism.extDeriv η₂ := by
  rw [sub_eq_add_neg, extDeriv_add, extDeriv_neg, sub_eq_add_neg]
lemma pullbackForm_sub {d' : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d')) N]
    [IsManifold (𝓡 d') ∞ N] {f : M → N} (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f) {k : ℕ} (η₁ η₂ : DiffForm (𝓡 d') N k) :
    pullbackForm f hf (η₁ - η₂) = pullbackForm f hf η₁ - pullbackForm f hf η₂ := by ext x v; rfl
omit [IsManifold (𝓡 d) ∞ M] in
lemma contMDiff_opens_val (U : Opens M) : ContMDiff (𝓡 d) (𝓡 d) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
def opensInterLeft (P Q : Opens M) : (P ⊓ Q : Opens M) → P := fun x ↦ ⟨x.1, x.2.1⟩
def opensInterRight (P Q : Opens M) : (P ⊓ Q : Opens M) → Q := fun x ↦ ⟨x.1, x.2.2⟩
def opensInterSwap (P Q : Opens M) : (Q ⊓ P : Opens M) → (P ⊓ Q : Opens M) := fun x ↦ ⟨x.1, x.2.2, x.2.1⟩
omit [IsManifold (𝓡 d) ∞ M] in
lemma contMDiff_opensInterLeft (P Q : Opens M) : ContMDiff (𝓡 d) (𝓡 d) ∞ (opensInterLeft P Q) := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
omit [IsManifold (𝓡 d) ∞ M] in
lemma contMDiff_opensInterRight (P Q : Opens M) : ContMDiff (𝓡 d) (𝓡 d) ∞ (opensInterRight P Q) := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
omit [IsManifold (𝓡 d) ∞ M] in
lemma contMDiff_opensInterSwap (P Q : Opens M) : ContMDiff (𝓡 d) (𝓡 d) ∞ (opensInterSwap P Q) := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
omit [IsManifold (𝓡 d) ∞ M] in
lemma mfderiv_opens_val (U : Opens M) (x : U) :
    mfderiv (𝓡 d) (𝓡 d) (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hmd : MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : U → M) x := (contMDiff_opens_val U x).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt (𝓡 d) (𝓡 d) x (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt (𝓡 d) x x)] id := by
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x.1
    filter_upwards [(e.subtypeRestr (s := U) ⟨x⟩).open_target.mem_nhds ((e.subtypeRestr (s := U) ⟨x⟩).map_source (mem_chart_source _ x))] with y hy
    change e (((e.subtypeRestr (s := U) ⟨x⟩).symm y) : M) = y
    rw [show (((e.subtypeRestr (s := U) ⟨x⟩).symm y) : M) = e.symm y from e.subtypeRestr_symm_apply ⟨x⟩ hy, e.right_inv (e.subtypeRestr_target_subset ⟨x⟩ hy)]
  ext v
  change (if MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : U → M) x then
    fderivWithin ℝ (writtenInExtChartAt (𝓡 d) (𝓡 d) x (Subtype.val : U → M)) (Set.range (𝓡 d)) (extChartAt (𝓡 d) x x) else 0) v = v
  rw [if_pos hmd, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, fderiv_id]; rfl
omit [IsManifold (𝓡 d) ∞ M] in
private lemma mfderiv_opens_of_val_comp {U V : Opens M} (f : U → V) (hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f)
    (hval : (Subtype.val : V → M) ∘ f = (Subtype.val : U → M)) (x : U) :
    mfderiv (𝓡 d) (𝓡 d) f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hcomp := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) x ((contMDiff_opens_val V (f x)).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  rw [hval, mfderiv_opens_val, mfderiv_opens_val] at hcomp; ext v
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L v) hcomp.symm
omit [IsManifold (𝓡 d) ∞ M] in
lemma mfderiv_opensInterLeft (P Q : Opens M) (x : (P ⊓ Q : Opens M)) : mfderiv (𝓡 d) (𝓡 d) (opensInterLeft P Q) x = ContinuousLinearMap.id ℝ _ :=
  mfderiv_opens_of_val_comp _ (contMDiff_opensInterLeft P Q) rfl x
omit [IsManifold (𝓡 d) ∞ M] in
lemma mfderiv_opensInterRight (P Q : Opens M) (x : (P ⊓ Q : Opens M)) : mfderiv (𝓡 d) (𝓡 d) (opensInterRight P Q) x = ContinuousLinearMap.id ℝ _ :=
  mfderiv_opens_of_val_comp _ (contMDiff_opensInterRight P Q) rfl x
omit [IsManifold (𝓡 d) ∞ M] in
lemma mfderiv_opensInterSwap (P Q : Opens M) (x : (Q ⊓ P : Opens M)) : mfderiv (𝓡 d) (𝓡 d) (opensInterSwap P Q) x = ContinuousLinearMap.id ℝ _ :=
  mfderiv_opens_of_val_comp _ (contMDiff_opensInterSwap P Q) rfl x
@[simp] lemma pullbackForm_opens_val_apply {U : Opens M} {k : ℕ} (η : DiffForm (𝓡 d) M k) (x : U) (v : Fin k → TangentSpace (𝓡 d) x) :
    pullbackForm (Subtype.val : U → M) (contMDiff_opens_val U) η x v = η x.1 v := by simp only [pullbackForm_apply, mfderiv_opens_val]; rfl
@[simp] lemma pullbackForm_opensInterLeft_apply {P Q : Opens M} {k : ℕ} (α : DiffForm (𝓡 d) P k) (x : (P ⊓ Q : Opens M)) (v : Fin k → TangentSpace (𝓡 d) x) :
    pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α x v = α ⟨x.1, x.2.1⟩ v := by simp only [pullbackForm_apply, mfderiv_opensInterLeft, opensInterLeft]; rfl
@[simp] lemma pullbackForm_opensInterRight_apply {P Q : Opens M} {k : ℕ} (β : DiffForm (𝓡 d) Q k) (x : (P ⊓ Q : Opens M)) (v : Fin k → TangentSpace (𝓡 d) x) :
    pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β x v = β ⟨x.1, x.2.2⟩ v := by simp only [pullbackForm_apply, mfderiv_opensInterRight, opensInterRight]; rfl
lemma pullbackForm_interLeft_val {P Q : Opens M} {k : ℕ} (η : DiffForm (𝓡 d) M k) :
    pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) η) =
    pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) η) := by
  ext x v; exact (pullbackForm_opensInterLeft_apply _ x v).trans ((pullbackForm_opens_val_apply η ⟨x.1, x.2.1⟩ v).trans
    ((pullbackForm_opens_val_apply η ⟨x.1, x.2.2⟩ v).symm.trans (pullbackForm_opensInterRight_apply _ x v).symm))

private abbrev AltForm (d k : ℕ) := ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin d)) ℝ (Fin k)
private def toAlt {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    {k : ℕ} {x : N} (η : TangentSpace (𝓡 d) x [⋀^Fin k]→L[ℝ] ℝ) : AltForm d k := η
private def diteForm {k : ℕ} (p : Prop) (a : p → AltForm d k) (b : ¬p → AltForm d k) : AltForm d k :=
  if h : p then a h else b h
private lemma diteForm_pos {k : ℕ} {p : Prop} (h : p) (a : p → AltForm d k) (b : ¬p → AltForm d k) :
    diteForm p a b = a h := dif_pos h
private lemma diteForm_neg {k : ℕ} {p : Prop} (h : ¬p) (a : p → AltForm d k) (b : ¬p → AltForm d k) :
    diteForm p a b = b h := dif_neg h
private def mkInter {P Q : Opens M} {x : M} (hP : x ∈ P) (hQ : x ∈ Q) : (P ⊓ Q : Opens M) := ⟨x, hP, hQ⟩

private lemma formInChart_subtypeRestr_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {U : Opens N} {k : ℕ} (α : DiffForm (𝓡 d) U k)
    (η : ∀ x : N, ContinuousAlternatingMap ℝ (TangentSpace (𝓡 d) x) ℝ (Fin k))
    (hagree : ∀ (x : U) (v : Fin k → EuclideanSpace ℝ (Fin d)), η x.1 v = α x v)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hs : Nonempty U) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (e.subtypeRestr hs).target) :
    formInChart (𝓡 d) η e y = formInChart (𝓡 d) α (e.subtypeRestr hs) y := by
  let xU : U := (e.subtypeRestr hs).symm y
  have hsymm : (xU : N) = e.symm y := e.subtypeRestr_symm_apply hs hy
  have hcoord : (𝓡 d).extendCoordChange e (chartAt (EuclideanSpace ℝ (Fin d)) (e.symm y)) =ᶠ[𝓝 y]
      (𝓡 d).extendCoordChange (e.subtypeRestr hs) (chartAt (EuclideanSpace ℝ (Fin d)) xU) := by
    have hopen : IsOpen ((e.subtypeRestr hs).target ∩ (e.subtypeRestr hs).symm ⁻¹' (chartAt (EuclideanSpace ℝ (Fin d)) xU).source) :=
      (e.subtypeRestr hs).continuousOn_symm.isOpen_inter_preimage (e.subtypeRestr hs).open_target
        (chartAt (EuclideanSpace ℝ (Fin d)) xU).open_source
    filter_upwards [hopen.mem_nhds ⟨hy, mem_chart_source (EuclideanSpace ℝ (Fin d)) xU⟩] with z hz
    change chartAt (EuclideanSpace ℝ (Fin d)) (e.symm y) (e.symm z) =
      chartAt (EuclideanSpace ℝ (Fin d)) xU.1 (((e.subtypeRestr hs).symm z) : N)
    rw [← hsymm]; exact congrArg (chartAt (EuclideanSpace ℝ (Fin d)) xU.1) (e.subtypeRestr_symm_apply hs hz.1).symm
  have hfd : fderivWithin ℝ ((𝓡 d).extendCoordChange e (chartAt (EuclideanSpace ℝ (Fin d)) (e.symm y))) (Set.range (𝓡 d)) y =
      fderivWithin ℝ ((𝓡 d).extendCoordChange (e.subtypeRestr hs) (chartAt (EuclideanSpace ℝ (Fin d)) xU)) (Set.range (𝓡 d)) y := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, fderivWithin_univ, hcoord.fderiv_eq]
  ext v; have hval : ∀ w : Fin k → EuclideanSpace ℝ (Fin d), η (e.symm y) w = α xU w := fun w ↦ by
    have h := hagree xU w; rwa [hsymm] at h
  change η (e.symm y) (fun i ↦ fderivWithin ℝ ((𝓡 d).extendCoordChange e (chartAt (EuclideanSpace ℝ (Fin d)) (e.symm y))) (Set.range (𝓡 d)) y (v i)) =
    α xU (fun i ↦ fderivWithin ℝ ((𝓡 d).extendCoordChange (e.subtypeRestr hs) (chartAt (EuclideanSpace ℝ (Fin d)) xU)) (Set.range (𝓡 d)) y (v i))
  rw [hval, hfd]

private lemma contDiffWithinAt_of_subtypeRestr {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {U : Opens N} {k : ℕ} (α : DiffForm (𝓡 d) U k)
    (η : ∀ x : N, ContinuousAlternatingMap ℝ (TangentSpace (𝓡 d) x) ℝ (Fin k))
    (hagree : ∀ (x : U) (v : Fin k → EuclideanSpace ℝ (Fin d)), η x.1 v = α x v)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))} (he : e ∈ atlas _ N)
    {y : EuclideanSpace ℝ (Fin d)} (hye : y ∈ e.target) (hxU : e.symm y ∈ U) :
    ContDiffWithinAt ℝ ∞ (formInChart (𝓡 d) η e) (e.extend (𝓡 d)).target y := by
  let hs : Nonempty U := ⟨⟨e.symm y, hxU⟩⟩
  have hy_sub : y ∈ (e.subtypeRestr hs).target := by
    rw [OpenPartialHomeomorph.subtypeRestr_def]; exact ⟨hye, by rwa [Opens.openPartialHomeomorphSubtypeCoe_target]⟩
  have hcd := α.smooth_in_maximalAtlas ((contDiffGroupoid ∞ (𝓡 d)).subtypeRestr_mem_maximalAtlas he hs) y (by simpa using hy_sub)
  have hev : formInChart (𝓡 d) η e =ᶠ[𝓝 y] formInChart (𝓡 d) α (e.subtypeRestr hs) := by
    filter_upwards [(e.subtypeRestr hs).open_target.mem_nhds hy_sub] with z hz
    exact formInChart_subtypeRestr_eq α η hagree hs hz
  exact ((hcd.contDiffAt (by simpa using (e.subtypeRestr hs).open_target.mem_nhds hy_sub)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Glue two matching smooth `k`-forms on an open cover `P ∪ Q = Set.univ` of `M`. -/
def glueDiffForm {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ}
    (α : DiffForm (𝓡 d) P k) (β : DiffForm (𝓡 d) Q k)
    (hagree : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α =
      pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β) : DiffForm (𝓡 d) M k where
  toFun x := diteForm (x ∈ P) (fun hx ↦ toAlt (α ⟨x, hx⟩))
    (fun hx ↦ toAlt (β ⟨x, ((Set.ext_iff.mp hPQ x).mpr trivial).resolve_left hx⟩))
  smooth_in_chart e he y hy := by
    have hye : y ∈ e.target := by simpa using hy
    by_cases hxP : e.symm y ∈ P
    · exact contDiffWithinAt_of_subtypeRestr α _ (fun w v ↦ congrFun (congrArg DFunLike.coe (diteForm_pos w.2 _ _)) v) he hye hxP
    · refine contDiffWithinAt_of_subtypeRestr β _ (fun w v ↦ ?_) he hye (((Set.ext_iff.mp hPQ (e.symm y)).mpr trivial).resolve_left hxP)
      by_cases hwP : w.1 ∈ P
      · refine (congrFun (congrArg DFunLike.coe (diteForm_pos hwP _ _)) v).trans ?_
        have h := congrArg (fun η : DiffForm (𝓡 d) ↥(P ⊓ Q) k ↦ η (mkInter hwP w.2) v) hagree
        exact (pullbackForm_opensInterLeft_apply α (mkInter hwP w.2) v).symm.trans (h.trans (pullbackForm_opensInterRight_apply β (mkInter hwP w.2) v))
      · exact congrFun (congrArg DFunLike.coe (diteForm_neg hwP _ _)) v

lemma pullbackForm_glueDiffForm_left {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ}
    (α : DiffForm (𝓡 d) P k) (β : DiffForm (𝓡 d) Q k)
    (hagree : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α = pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β) :
    pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) (glueDiffForm hPQ α β hagree) = α := by
  ext x v; rw [pullbackForm_opens_val_apply]; exact congrFun (congrArg DFunLike.coe (diteForm_pos x.2 _ _)) v
lemma pullbackForm_glueDiffForm_right {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ}
    (α : DiffForm (𝓡 d) P k) (β : DiffForm (𝓡 d) Q k)
    (hagree : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α = pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β) :
    pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) (glueDiffForm hPQ α β hagree) = β := by
  ext x v; rw [pullbackForm_opens_val_apply]; by_cases hxP : x.1 ∈ P
  · refine (congrFun (congrArg DFunLike.coe (diteForm_pos hxP _ _)) v).trans ?_
    have h := congrArg (fun η : DiffForm (𝓡 d) ↥(P ⊓ Q) k ↦ η (mkInter hxP x.2) v) hagree
    exact (pullbackForm_opensInterLeft_apply α (mkInter hxP x.2) v).symm.trans (h.trans (pullbackForm_opensInterRight_apply β (mkInter hxP x.2) v))
  · exact congrFun (congrArg DFunLike.coe (diteForm_neg hxP _ _)) v
lemma glueDiffForm_unique {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ} {γ₁ γ₂ : DiffForm (𝓡 d) M k}
    (hP : pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ₁ = pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ₂)
    (hQ : pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ₁ = pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ₂) : γ₁ = γ₂ := by
  ext x v; rcases (Set.ext_iff.mp hPQ x).mpr trivial with hxP | hxQ
  · exact (pullbackForm_opens_val_apply γ₁ ⟨x, hxP⟩ v).symm.trans ((congrArg (fun η : DiffForm (𝓡 d) P k ↦ η ⟨x, hxP⟩ v) hP).trans (pullbackForm_opens_val_apply γ₂ ⟨x, hxP⟩ v))
  · exact (pullbackForm_opens_val_apply γ₁ ⟨x, hxQ⟩ v).symm.trans ((congrArg (fun η : DiffForm (𝓡 d) Q k ↦ η ⟨x, hxQ⟩ v) hQ).trans (pullbackForm_opens_val_apply γ₂ ⟨x, hxQ⟩ v))
lemma glueDiffForm_eq_zero {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ} {α : DiffForm (𝓡 d) P k} {β : DiffForm (𝓡 d) Q k}
    (hagree : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α = pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β)
    (hα : α = 0) (hβ : β = 0) : glueDiffForm hPQ α β hagree = 0 :=
  glueDiffForm_unique hPQ (by rw [pullbackForm_glueDiffForm_left, pullbackForm_zero, hα]) (by rw [pullbackForm_glueDiffForm_right, pullbackForm_zero, hβ])
lemma extDeriv_glueDiffForm {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ} (α : DiffForm (𝓡 d) P k) (β : DiffForm (𝓡 d) Q k)
    (hagree : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α = pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β) :
    GeometricBordism.extDeriv (glueDiffForm hPQ α β hagree) =
      glueDiffForm hPQ (GeometricBordism.extDeriv α) (GeometricBordism.extDeriv β) (by rw [pullbackForm_extDeriv, pullbackForm_extDeriv, hagree]) :=
  glueDiffForm_unique hPQ (by rw [pullbackForm_extDeriv, pullbackForm_glueDiffForm_left, pullbackForm_glueDiffForm_left])
    (by rw [pullbackForm_extDeriv, pullbackForm_glueDiffForm_right, pullbackForm_glueDiffForm_right])

/-- Smooth 2-element partition of unity subordinate to an open cover `P ∪ Q = Set.univ`. -/
theorem exists_two_smoothPOU [T2Space M] [SigmaCompactSpace M]
    {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) :
    ∃ (ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯),
      tsupport ρP ⊆ (P : Set M) ∧ tsupport ρQ ⊆ (Q : Set M) ∧ ∀ x : M, ρP x + ρQ x = 1 := by
  let U : Bool → Set M := fun b ↦ if b then (P : Set M) else (Q : Set M)
  have hcov : Set.univ ⊆ ⋃ b, U b := fun x _ ↦ by
    rcases (Set.ext_iff.mp hPQ x).mpr trivial with hxP | hxQ
    · exact Set.mem_iUnion.mpr ⟨true, hxP⟩
    · exact Set.mem_iUnion.mpr ⟨false, hxQ⟩
  obtain ⟨ρ, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 d) (M := M) isClosed_univ U
    (fun b ↦ by cases b <;> [exact Q.isOpen; exact P.isOpen]) hcov
  refine ⟨ρ true, ρ false, hsub true, hsub false, fun x ↦ ?_⟩
  have h1 := ρ.sum_eq_one (x := x) trivial
  change ∑ᶠ b : Bool, ρ b x = 1 at h1; rwa [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1

/-- Extend `ρQ • η` by zero from `P ⊓ Q` to `P`, given `tsupport ρQ ⊆ Q`. -/
def extendFormToP {P Q : Opens M} (ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    {k : ℕ} (η : DiffForm (𝓡 d) ↥(P ⊓ Q) k) : DiffForm (𝓡 d) P k where
  toFun x := diteForm (x.1 ∈ Q) (fun hx ↦ ρQ x.1 • toAlt (η (mkInter x.2 hx))) (fun _ ↦ 0)
  smooth_in_chart e he y hy := by
    have hye : y ∈ e.target := by simpa using hy
    by_cases hxQ : (e.symm y).1 ∈ Q
    · let PQ : Opens P := ⟨Subtype.val ⁻¹' (Q : Set M), Q.isOpen.preimage continuous_subtype_val⟩
      let ρQ_I : C^∞⟮𝓡 d, ↥(P ⊓ Q); 𝓘(ℝ), ℝ⟯ := ⟨ρQ ∘ Subtype.val, ρQ.contMDiff.comp (contMDiff_opens_val (P ⊓ Q))⟩
      let eP_I : PQ → (P ⊓ Q : Opens M) := fun w ↦ mkInter w.1.2 w.2
      have heP_I : ContMDiff (𝓡 d) (𝓡 d) ∞ eP_I :=
        (ContMDiff.subtypeVal_comp_iff _ _).mp ((contMDiff_opens_val P).comp (contMDiff_opens_val PQ))
      let αPQ : DiffForm (𝓡 d) PQ k := pullbackForm eP_I heP_I (DiffForm.smulFun ρQ_I η)
      have hmf : ∀ w : PQ, mfderiv (𝓡 d) (𝓡 d) eP_I w = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := fun w ↦ by
        have hcomp := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) w
          ((contMDiff_opens_val (P ⊓ Q) (eP_I w)).mdifferentiableAt (by simp)) ((heP_I w).mdifferentiableAt (by simp))
        have hcomp2 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 d) w
          ((contMDiff_opens_val P w.1).mdifferentiableAt (by simp)) ((contMDiff_opens_val PQ w).mdifferentiableAt (by simp))
        have hval : (Subtype.val : (P ⊓ Q : Opens M) → M) ∘ eP_I = (Subtype.val : P → M) ∘ (Subtype.val : PQ → P) := rfl
        rw [hval, hcomp2, mfderiv_opens_val, mfderiv_opens_val, mfderiv_opens_val] at hcomp
        ext v; exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L v) hcomp.symm
      refine contDiffWithinAt_of_subtypeRestr αPQ _ (fun w v ↦ ?_) he hye hxQ
      exact (congrFun (congrArg DFunLike.coe (diteForm_pos w.2 _ _)) v).trans (by simp only [αPQ, pullbackForm_apply, hmf]; rfl)
    · have hnhds : e.target ∩ e.symm ⁻¹' ((Subtype.val : P → M) ⁻¹' (tsupport ρQ)ᶜ) ∈ 𝓝 y :=
        (e.continuousOn_symm.isOpen_inter_preimage e.open_target
          ((isClosed_tsupport ρQ).isOpen_compl.preimage continuous_subtype_val)).mem_nhds ⟨hye, fun h ↦ hxQ (hρQ h)⟩
      have hev : formInChart (𝓡 d) (fun z : P ↦ diteForm (z.1 ∈ Q) (fun hz ↦ ρQ z.1 • toAlt (η (mkInter z.2 hz))) (fun _ ↦ 0)) e =ᶠ[𝓝 y]
          fun _ ↦ 0 := by
        filter_upwards [hnhds] with z hz
        have h0 : ρQ (e.symm z).1 = 0 := image_eq_zero_of_notMem_tsupport hz.2
        ext v; by_cases hQ : (e.symm z).1 ∈ Q
        · exact (congrFun (congrArg DFunLike.coe (diteForm_pos hQ _ _)) _).trans (by change ρQ (e.symm z).1 * _ = 0; rw [h0, zero_mul])
        · exact congrFun (congrArg DFunLike.coe (diteForm_neg hQ _ _)) _
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Extend `-(ρP • η)` by zero from `P ⊓ Q` to `Q`, given `tsupport ρP ⊆ P`. -/
def extendFormToQ {P Q : Opens M} (ρP : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρP : tsupport ρP ⊆ (P : Set M))
    {k : ℕ} (η : DiffForm (𝓡 d) ↥(P ⊓ Q) k) : DiffForm (𝓡 d) Q k :=
  -(extendFormToP (P := Q) (Q := P) ρP hρP (pullbackForm (opensInterSwap P Q) (contMDiff_opensInterSwap P Q) η))

lemma extendFormToP_sub_extendFormToQ {P Q : Opens M}
    {ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯} (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) {k : ℕ} (η : DiffForm (𝓡 d) ↥(P ⊓ Q) k) :
    pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (extendFormToP ρQ hρQ η) -
      pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (extendFormToQ ρP hρP η) = η := by
  ext x v; rw [DiffForm.sub_apply, ContinuousAlternatingMap.sub_apply, pullbackForm_opensInterLeft_apply, pullbackForm_opensInterRight_apply]
  have hL : (extendFormToP ρQ hρQ η ⟨x.1, x.2.1⟩) v = ρQ x.1 * η x v := congrFun (congrArg DFunLike.coe (diteForm_pos x.2.2 _ _)) v
  have hR : (extendFormToQ ρP hρP η ⟨x.1, x.2.2⟩) v = -(ρP x.1 * η x v) := by
    have hsw : pullbackForm (opensInterSwap P Q) (contMDiff_opensInterSwap P Q) η (mkInter x.2.2 x.2.1) v = η x v := by
      simp only [pullbackForm_apply, mfderiv_opensInterSwap, opensInterSwap, mkInter]; rfl
    exact congrArg Neg.neg ((congrFun (congrArg DFunLike.coe (diteForm_pos x.2.1 _ _)) v).trans (by
      change ρP x.1 * pullbackForm (opensInterSwap P Q) _ η (mkInter x.2.2 x.2.1) v = _; rw [hsw]))
  rw [hL, hR]; calc ρQ x.1 * η x v - -(ρP x.1 * η x v) = (ρP x.1 + ρQ x.1) * η x v := by ring
    _ = η x v := by rw [hsum x.1, one_mul]

private lemma extendFormToP_add {P Q : Opens M} (ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    {k : ℕ} (η₁ η₂ : DiffForm (𝓡 d) ↥(P ⊓ Q) k) : extendFormToP ρQ hρQ (η₁ + η₂) = extendFormToP ρQ hρQ η₁ + extendFormToP ρQ hρQ η₂ := by
  ext x v; change _ = extendFormToP ρQ hρQ η₁ x v + extendFormToP ρQ hρQ η₂ x v; by_cases hx : x.1 ∈ Q
  · have h1 : extendFormToP ρQ hρQ η₁ x v = ρQ x.1 * η₁ (mkInter x.2 hx) v := congrFun (congrArg DFunLike.coe (diteForm_pos hx _ _)) v
    have h2 : extendFormToP ρQ hρQ η₂ x v = ρQ x.1 * η₂ (mkInter x.2 hx) v := congrFun (congrArg DFunLike.coe (diteForm_pos hx _ _)) v
    exact (congrFun (congrArg DFunLike.coe (diteForm_pos hx _ _)) v).trans (by rw [h1, h2]; change ρQ x.1 * (η₁ _ v + η₂ _ v) = _; ring)
  · have h1 : extendFormToP ρQ hρQ η₁ x v = 0 := congrFun (congrArg DFunLike.coe (diteForm_neg hx _ _)) v
    have h2 : extendFormToP ρQ hρQ η₂ x v = 0 := congrFun (congrArg DFunLike.coe (diteForm_neg hx _ _)) v
    exact (congrFun (congrArg DFunLike.coe (diteForm_neg hx _ _)) v).trans (by rw [h1, h2, add_zero]; rfl)
private lemma extendFormToP_smul {P Q : Opens M} (ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    {k : ℕ} (c : ℝ) (η : DiffForm (𝓡 d) ↥(P ⊓ Q) k) : extendFormToP ρQ hρQ (c • η) = c • extendFormToP ρQ hρQ η := by
  ext x v; change _ = c * extendFormToP ρQ hρQ η x v; by_cases hx : x.1 ∈ Q
  · have h1 : extendFormToP ρQ hρQ η x v = ρQ x.1 * η (mkInter x.2 hx) v := congrFun (congrArg DFunLike.coe (diteForm_pos hx _ _)) v
    exact (congrFun (congrArg DFunLike.coe (diteForm_pos hx _ _)) v).trans (by rw [h1]; change ρQ x.1 * (c * η _ v) = _; ring)
  · have h1 : extendFormToP ρQ hρQ η x v = 0 := congrFun (congrArg DFunLike.coe (diteForm_neg hx _ _)) v
    exact (congrFun (congrArg DFunLike.coe (diteForm_neg hx _ _)) v).trans (by rw [h1, mul_zero]; rfl)

private lemma extendFormToQ_add {P Q : Opens M} (ρP : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρP : tsupport ρP ⊆ (P : Set M))
    {k : ℕ} (η₁ η₂ : DiffForm (𝓡 d) ↥(P ⊓ Q) k) : extendFormToQ ρP hρP (η₁ + η₂) = extendFormToQ ρP hρP η₁ + extendFormToQ ρP hρP η₂ := by
  simp only [extendFormToQ, pullbackForm_add, extendFormToP_add, neg_add]
private lemma extendFormToQ_smul {P Q : Opens M} (ρP : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρP : tsupport ρP ⊆ (P : Set M))
    {k : ℕ} (c : ℝ) (η : DiffForm (𝓡 d) ↥(P ⊓ Q) k) : extendFormToQ ρP hρP (c • η) = c • extendFormToQ ρP hρP η := by
  simp only [extendFormToQ, pullbackForm_smul, extendFormToP_smul, smul_neg]

end OpenSubmanifoldForms

/-! ### 3. de Rham Mayer–Vietoris Long Exact Sequence -/

section DeRhamMV

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

/-- de Rham Mayer–Vietoris restriction `H^k_{dR}(M) →ₗ[ℝ] H^k_{dR}(P) × H^k_{dR}(Q)`. -/
def deRhamMvRestr (P Q : Opens M) (k : ℕ) :
    DeRhamCohomology (𝓡 d) M k →ₗ[ℝ] DeRhamCohomology (𝓡 d) P k × DeRhamCohomology (𝓡 d) Q k :=
  LinearMap.prod (deRhamPullback (Subtype.val : P → M) (contMDiff_opens_val P))
    (deRhamPullback (Subtype.val : Q → M) (contMDiff_opens_val Q))

/-- de Rham Mayer–Vietoris difference `(a, b) ↦ i_P^* a - i_Q^* b`. -/
def deRhamMvDiff (P Q : Opens M) (k : ℕ) :
    DeRhamCohomology (𝓡 d) P k × DeRhamCohomology (𝓡 d) Q k →ₗ[ℝ] DeRhamCohomology (𝓡 d) ↥(P ⊓ Q) k where
  toFun xy := deRhamPullback (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) xy.1 -
    deRhamPullback (opensInterRight P Q) (contMDiff_opensInterRight P Q) xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c xy := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]

private lemma extDeriv_extend_agree {P Q : Opens M}
    {ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯} (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) {k : ℕ} {η : DiffForm (𝓡 d) ↥(P ⊓ Q) k} (hη : GeometricBordism.extDeriv η = 0) :
    pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (GeometricBordism.extDeriv (extendFormToP ρQ hρQ η)) =
    pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (GeometricBordism.extDeriv (extendFormToQ ρP hρP η)) := by
  rw [pullbackForm_extDeriv, pullbackForm_extDeriv, ← sub_eq_zero, ← extDeriv_sub, extendFormToP_sub_extendFormToQ hρP hρQ hsum, hη]

private def glueExtDeriv {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ)
    {ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯} (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) {k : ℕ} (η : closedForms (𝓡 d) ↥(P ⊓ Q) k) : DiffForm (𝓡 d) M (k + 1) :=
  glueDiffForm hPQ (GeometricBordism.extDeriv (extendFormToP ρQ hρQ η.1))
    (GeometricBordism.extDeriv (extendFormToQ ρP hρP η.1)) (extDeriv_extend_agree hρP hρQ hsum η.2)

private lemma pullbackForm_glueExtDeriv_left {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ)
    {ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯} (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) {k : ℕ} (η : closedForms (𝓡 d) ↥(P ⊓ Q) k) :
    pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) (glueExtDeriv hPQ hρP hρQ hsum η) = GeometricBordism.extDeriv (extendFormToP ρQ hρQ η.1) :=
  pullbackForm_glueDiffForm_left hPQ _ _ _
private lemma pullbackForm_glueExtDeriv_right {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ)
    {ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯} (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) {k : ℕ} (η : closedForms (𝓡 d) ↥(P ⊓ Q) k) :
    pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) (glueExtDeriv hPQ hρP hρQ hsum η) = GeometricBordism.extDeriv (extendFormToQ ρP hρP η.1) :=
  pullbackForm_glueDiffForm_right hPQ _ _ _
private lemma extDeriv_glueExtDeriv {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ)
    {ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯} (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) {k : ℕ} (η : closedForms (𝓡 d) ↥(P ⊓ Q) k) :
    GeometricBordism.extDeriv (glueExtDeriv hPQ hρP hρQ hsum η) = 0 := by
  dsimp only [glueExtDeriv]; rw [extDeriv_glueDiffForm]; exact glueDiffForm_eq_zero hPQ _ (extDeriv_extDeriv _) (extDeriv_extDeriv _)

private def deRhamMvDeltaWithPOU {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ)
    (ρP ρQ : C^∞⟮𝓡 d, M; 𝓘(ℝ), ℝ⟯) (hρP : tsupport ρP ⊆ (P : Set M)) (hρQ : tsupport ρQ ⊆ (Q : Set M))
    (hsum : ∀ x : M, ρP x + ρQ x = 1) (k : ℕ) :
    DeRhamCohomology (𝓡 d) ↥(P ⊓ Q) k →ₗ[ℝ] DeRhamCohomology (𝓡 d) M (k + 1) :=
  let lift : closedForms (𝓡 d) ↥(P ⊓ Q) k →ₗ[ℝ] DeRhamCohomology (𝓡 d) M (k + 1) :=
    { toFun := fun η ↦ deRhamMk (𝓡 d) M (glueExtDeriv hPQ hρP hρQ hsum η) (extDeriv_glueExtDeriv hPQ hρP hρQ hsum η)
      map_add' := fun η₁ η₂ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (glueDiffForm_unique hPQ
        (by rw [pullbackForm_glueExtDeriv_left]; change _ = pullbackForm _ _ (_ + _)
            rw [pullbackForm_add, pullbackForm_glueExtDeriv_left, pullbackForm_glueExtDeriv_left, Submodule.coe_add, extendFormToP_add, extDeriv_add])
        (by rw [pullbackForm_glueExtDeriv_right]; change _ = pullbackForm _ _ (_ + _)
            rw [pullbackForm_add, pullbackForm_glueExtDeriv_right, pullbackForm_glueExtDeriv_right, Submodule.coe_add, extendFormToQ_add, extDeriv_add])))
      map_smul' := fun c η ↦ congrArg Submodule.Quotient.mk (Subtype.ext (glueDiffForm_unique hPQ
        (by rw [pullbackForm_glueExtDeriv_left]; change _ = pullbackForm _ _ (c • _)
            rw [pullbackForm_smul, pullbackForm_glueExtDeriv_left, Submodule.coe_smul, extendFormToP_smul, extDeriv_smul])
        (by rw [pullbackForm_glueExtDeriv_right]; change _ = pullbackForm _ _ (c • _)
            rw [pullbackForm_smul, pullbackForm_glueExtDeriv_right, Submodule.coe_smul, extendFormToQ_smul, extDeriv_smul]))) }
  Submodule.liftQ (exactForms (𝓡 d) ↥(P ⊓ Q) k) lift
    (by cases k with
      | zero => intro z hz; rw [exactForms, Submodule.mem_bot] at hz; subst hz; exact LinearMap.map_zero lift
      | succ k =>
        intro z hz; rw [exactForms, Submodule.mem_map] at hz; rcases hz with ⟨ζ, _, hζ⟩
        have hζ' : GeometricBordism.extDeriv ζ = z.1 := congrArg Subtype.val hζ
        rw [LinearMap.mem_ker]; change Submodule.Quotient.mk _ = (0 : DeRhamCohomology (𝓡 d) M (k + 2))
        rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map]
        have hgl : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q)
              (extendFormToP ρQ hρQ z.1 - GeometricBordism.extDeriv (extendFormToP ρQ hρQ ζ)) =
            pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q)
              (extendFormToQ ρP hρP z.1 - GeometricBordism.extDeriv (extendFormToQ ρP hρP ζ)) := by
          rw [pullbackForm_sub, pullbackForm_sub, pullbackForm_extDeriv, pullbackForm_extDeriv, ← sub_eq_zero]
          have h1 := extendFormToP_sub_extendFormToQ hρP hρQ hsum z.1
          have h2 : GeometricBordism.extDeriv (pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (extendFormToP ρQ hρQ ζ)) -
              GeometricBordism.extDeriv (pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (extendFormToQ ρP hρP ζ)) = z.1 := by
            rw [← extDeriv_sub, extendFormToP_sub_extendFormToQ hρP hρQ hsum, hζ']
          calc _ = (pullbackForm (opensInterLeft P Q) _ (extendFormToP ρQ hρQ z.1) - pullbackForm (opensInterRight P Q) _ (extendFormToQ ρP hρP z.1)) -
                  (GeometricBordism.extDeriv (pullbackForm (opensInterLeft P Q) _ (extendFormToP ρQ hρQ ζ)) -
                    GeometricBordism.extDeriv (pullbackForm (opensInterRight P Q) _ (extendFormToQ ρP hρP ζ))) := by abel
            _ = 0 := by rw [h1, h2, sub_self]
        refine ⟨glueDiffForm hPQ _ _ hgl, trivial, Subtype.ext ?_⟩
        change GeometricBordism.extDeriv (glueDiffForm hPQ _ _ hgl) = glueExtDeriv hPQ hρP hρQ hsum z
        exact glueDiffForm_unique hPQ
          (by rw [pullbackForm_extDeriv, pullbackForm_glueDiffForm_left, pullbackForm_glueExtDeriv_left, extDeriv_sub, extDeriv_extDeriv, sub_zero])
          (by rw [pullbackForm_extDeriv, pullbackForm_glueDiffForm_right, pullbackForm_glueExtDeriv_right, extDeriv_sub, extDeriv_extDeriv, sub_zero]))

/-- de Rham Mayer–Vietoris connecting homomorphism `δ_MV : H^k_{dR}(P ⊓ Q) →ₗ[ℝ] H^{k+1}_{dR}(M)`. -/
def deRhamMvDelta [T2Space M] [SigmaCompactSpace M] {P Q : Opens M}
    (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    DeRhamCohomology (𝓡 d) ↥(P ⊓ Q) k →ₗ[ℝ] DeRhamCohomology (𝓡 d) M (k + 1) :=
  let h := exists_two_smoothPOU (d := d) hPQ; let h1 := Classical.choose_spec h; let h2 := Classical.choose_spec h1
  deRhamMvDeltaWithPOU hPQ (Classical.choose h) (Classical.choose h1) h2.1 h2.2.1 h2.2.2 k

/-- Partition-of-unity-independent characterization of `deRhamMvDelta`. -/
theorem deRhamMvDelta_eq_of_split [T2Space M] [SigmaCompactSpace M] {P Q : Opens M}
    (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) {k : ℕ}
    (η : DiffForm (𝓡 d) ↥(P ⊓ Q) k) (hη : GeometricBordism.extDeriv η = 0)
    (α : DiffForm (𝓡 d) P k) (β : DiffForm (𝓡 d) Q k)
    (hsplit : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α -
      pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β = η)
    (γ : DiffForm (𝓡 d) M (k + 1)) (hγ : GeometricBordism.extDeriv γ = 0)
    (hγP : pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ = GeometricBordism.extDeriv α)
    (hγQ : pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ = GeometricBordism.extDeriv β) :
    deRhamMvDelta hPQ k (deRhamMk (𝓡 d) ↥(P ⊓ Q) η hη) = deRhamMk (𝓡 d) M γ hγ := by
  let h := exists_two_smoothPOU (d := d) hPQ
  let ρP := Classical.choose h; let h1 := Classical.choose_spec h; let ρQ := Classical.choose h1
  have h2 : tsupport ρP ⊆ (P : Set M) ∧ tsupport ρQ ⊆ (Q : Set M) ∧ ∀ x : M, ρP x + ρQ x = 1 := Classical.choose_spec h1
  rw [← sub_eq_zero]; change (Submodule.Quotient.mk _ : DeRhamCohomology (𝓡 d) M (k + 1)) = 0
  rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map]
  have hag : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (extendFormToP ρQ h2.2.1 η - α) =
      pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (extendFormToQ ρP h2.1 η - β) := by
    rw [pullbackForm_sub, pullbackForm_sub, ← sub_eq_zero]
    have hsp := extendFormToP_sub_extendFormToQ h2.1 h2.2.1 h2.2.2 η
    calc _ = (pullbackForm (opensInterLeft P Q) _ (extendFormToP ρQ h2.2.1 η) - pullbackForm (opensInterRight P Q) _ (extendFormToQ ρP h2.1 η)) -
            (pullbackForm (opensInterLeft P Q) _ α - pullbackForm (opensInterRight P Q) _ β) := by abel
      _ = 0 := by rw [hsp, hsplit, sub_self]
  refine ⟨glueDiffForm hPQ (extendFormToP ρQ h2.2.1 η - α) (extendFormToQ ρP h2.1 η - β) hag, trivial, Subtype.ext ?_⟩
  change GeometricBordism.extDeriv (glueDiffForm hPQ _ _ hag) = glueExtDeriv hPQ h2.1 h2.2.1 h2.2.2 ⟨η, hη⟩ - γ
  exact glueDiffForm_unique hPQ
    (by rw [pullbackForm_extDeriv, pullbackForm_glueDiffForm_left, pullbackForm_sub, pullbackForm_glueExtDeriv_left, hγP, extDeriv_sub])
    (by rw [pullbackForm_extDeriv, pullbackForm_glueDiffForm_right, pullbackForm_sub, pullbackForm_glueExtDeriv_right, hγQ, extDeriv_sub])

/-- Degree-0 injectivity of `deRhamMvRestr`. -/
theorem deRhamMvRestr_zero_inj {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) :
    Injective (deRhamMvRestr (d := d) P Q 0) := fun a b h ↦
  Quotient.inductionOn₂' a b (fun α β h' ↦ by
    have hsub0 : ∀ (U : Opens M), deRhamPullback (Subtype.val : U → M) (contMDiff_opens_val U) (Submodule.Quotient.mk α) =
        deRhamPullback (Subtype.val : U → M) (contMDiff_opens_val U) (Submodule.Quotient.mk β) →
        pullbackForm (Subtype.val : U → M) (contMDiff_opens_val U) α.1 = pullbackForm (Subtype.val : U → M) (contMDiff_opens_val U) β.1 := fun U hU ↦ by
      rw [← sub_eq_zero, ← map_sub] at hU
      have h0 : (Submodule.Quotient.mk ⟨pullbackForm (Subtype.val : U → M) (contMDiff_opens_val U) (α.1 - β.1), by
          change GeometricBordism.extDeriv _ = 0; rw [← pullbackForm_extDeriv, extDeriv_sub, show GeometricBordism.extDeriv α.1 = 0 from α.2,
            show GeometricBordism.extDeriv β.1 = 0 from β.2, sub_self, pullbackForm_zero]⟩ : DeRhamCohomology (𝓡 d) U 0) = 0 := hU
      rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_bot] at h0
      exact sub_eq_zero.mp (by rw [← pullbackForm_sub]; exact congrArg Subtype.val h0)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (glueDiffForm_unique hPQ (hsub0 P (congrArg Prod.fst h')) (hsub0 Q (congrArg Prod.snd h'))))) h

/-- Exactness at `H^k_{dR}(P) × H^k_{dR}(Q)`. -/
theorem deRhamMv_exact_at_prod [T2Space M] [SigmaCompactSpace M] {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    LinearMap.ker (deRhamMvDiff (d := d) P Q k) = LinearMap.range (deRhamMvRestr (d := d) P Q k) := by
  ext ⟨a, b⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn₂' a b fun α β h ↦ ?_
    have h0 : (Submodule.Quotient.mk ⟨pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α.1 -
        pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β.1, _⟩ : DeRhamCohomology (𝓡 d) ↥(P ⊓ Q) k) = 0 := h
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨α', hα'eq, β', hβ'eq, hagree⟩ : ∃ (α' : closedForms (𝓡 d) P k)
        (_ : (Submodule.Quotient.mk α' : DeRhamCohomology (𝓡 d) P k) = Submodule.Quotient.mk α) (β' : closedForms (𝓡 d) Q k)
        (_ : (Submodule.Quotient.mk β' : DeRhamCohomology (𝓡 d) Q k) = Submodule.Quotient.mk β),
        pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α'.1 = pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β'.1 := by
      cases k with
      | zero => rw [exactForms, Submodule.mem_bot] at h0; exact ⟨α, rfl, β, rfl, sub_eq_zero.mp (congrArg Subtype.val h0)⟩
      | succ m =>
        rw [exactForms, Submodule.mem_map] at h0; rcases h0 with ⟨ζ, _, hζ⟩
        have hζ' : GeometricBordism.extDeriv ζ = pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α.1 -
            pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β.1 := congrArg Subtype.val hζ
        obtain ⟨ρP, ρQ, hρP, hρQ, hsum⟩ := exists_two_smoothPOU (d := d) hPQ
        let α' : closedForms (𝓡 d) P (m + 1) := ⟨α.1 - GeometricBordism.extDeriv (extendFormToP ρQ hρQ ζ), by
          change GeometricBordism.extDeriv (α.1 - _) = 0; rw [extDeriv_sub, show GeometricBordism.extDeriv α.1 = 0 from α.2, extDeriv_extDeriv, sub_self]⟩
        let β' : closedForms (𝓡 d) Q (m + 1) := ⟨β.1 - GeometricBordism.extDeriv (extendFormToQ ρP hρP ζ), by
          change GeometricBordism.extDeriv (β.1 - _) = 0; rw [extDeriv_sub, show GeometricBordism.extDeriv β.1 = 0 from β.2, extDeriv_extDeriv, sub_self]⟩
        refine ⟨α', ?_, β', ?_, ?_⟩
        · rw [← sub_eq_zero]; change (Submodule.Quotient.mk (α' - α) : DeRhamCohomology (𝓡 d) P (m + 1)) = 0
          rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map]
          exact ⟨-extendFormToP ρQ hρQ ζ, trivial, Subtype.ext (by change GeometricBordism.extDeriv (-_) = (α.1 - _) - α.1; rw [extDeriv_neg]; abel)⟩
        · rw [← sub_eq_zero]; change (Submodule.Quotient.mk (β' - β) : DeRhamCohomology (𝓡 d) Q (m + 1)) = 0
          rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map]
          exact ⟨-extendFormToQ ρP hρP ζ, trivial, Subtype.ext (by change GeometricBordism.extDeriv (-_) = (β.1 - _) - β.1; rw [extDeriv_neg]; abel)⟩
        · rw [pullbackForm_sub, pullbackForm_sub, pullbackForm_extDeriv, pullbackForm_extDeriv, ← sub_eq_zero]
          have hd : GeometricBordism.extDeriv (pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (extendFormToP ρQ hρQ ζ)) -
              GeometricBordism.extDeriv (pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (extendFormToQ ρP hρP ζ)) =
              pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α.1 - pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β.1 := by
            rw [← extDeriv_sub, extendFormToP_sub_extendFormToQ hρP hρQ hsum, hζ']
          calc _ = (pullbackForm (opensInterLeft P Q) _ α.1 - pullbackForm (opensInterRight P Q) _ β.1) -
                  (GeometricBordism.extDeriv (pullbackForm (opensInterLeft P Q) _ (extendFormToP ρQ hρQ ζ)) -
                    GeometricBordism.extDeriv (pullbackForm (opensInterRight P Q) _ (extendFormToQ ρP hρP ζ))) := by abel
            _ = 0 := by rw [hd, sub_self]
    refine ⟨deRhamMk (𝓡 d) M (glueDiffForm hPQ α'.1 β'.1 hagree) (by rw [extDeriv_glueDiffForm]; exact glueDiffForm_eq_zero hPQ _ α'.2 β'.2), ?_⟩
    exact Prod.ext ((congrArg Submodule.Quotient.mk (Subtype.ext (pullbackForm_glueDiffForm_left hPQ α'.1 β'.1 hagree))).trans hα'eq)
      ((congrArg Submodule.Quotient.mk (Subtype.ext (pullbackForm_glueDiffForm_right hPQ α'.1 β'.1 hagree))).trans hβ'eq)
  · rintro ⟨x, hx⟩; rw [← hx]; refine Quotient.inductionOn' x fun γ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (by
      change pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ.1) -
        pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ.1) = 0
      rw [pullbackForm_interLeft_val, sub_self]))

/-- Exactness at `H^k_{dR}(P ⊓ Q)`. -/
theorem deRhamMv_exact_at_inter [T2Space M] [SigmaCompactSpace M] {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    LinearMap.ker (deRhamMvDelta (M := M) hPQ k) = LinearMap.range (deRhamMvDiff (d := d) P Q k) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' z (fun η ↦ fun hη ↦ ?_)
    obtain ⟨ρP, ρQ, hρP, hρQ, hsum⟩ := exists_two_smoothPOU (d := d) hPQ; let γ := glueExtDeriv hPQ hρP hρQ hsum η
    have hΔ := deRhamMvDelta_eq_of_split hPQ η.1 η.2 (extendFormToP ρQ hρQ η.1) (extendFormToQ ρP hρP η.1)
      (extendFormToP_sub_extendFormToQ hρP hρQ hsum η.1) γ (extDeriv_glueExtDeriv hPQ hρP hρQ hsum η)
      (pullbackForm_glueExtDeriv_left hPQ hρP hρQ hsum η) (pullbackForm_glueExtDeriv_right hPQ hρP hρQ hsum η)
    change deRhamMvDelta hPQ k (deRhamMk (𝓡 d) ↥(P ⊓ Q) η.1 η.2) = 0 at hη
    rw [hη] at hΔ; symm at hΔ; rw [deRhamMk, Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map] at hΔ
    rcases hΔ with ⟨θ, _, hθ⟩; have hθ' : GeometricBordism.extDeriv θ = γ := congrArg Subtype.val hθ
    let α : closedForms (𝓡 d) P k := ⟨extendFormToP ρQ hρQ η.1 - pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) θ, by
      change GeometricBordism.extDeriv (_ - _) = 0; rw [extDeriv_sub, ← pullbackForm_extDeriv, hθ', pullbackForm_glueExtDeriv_left, sub_self]⟩
    let β : closedForms (𝓡 d) Q k := ⟨extendFormToQ ρP hρP η.1 - pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) θ, by
      change GeometricBordism.extDeriv (_ - _) = 0; rw [extDeriv_sub, ← pullbackForm_extDeriv, hθ', pullbackForm_glueExtDeriv_right, sub_self]⟩
    refine ⟨(Submodule.Quotient.mk α, Submodule.Quotient.mk β), congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
    change pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α.1 - pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β.1 = η.1
    rw [pullbackForm_sub, pullbackForm_sub, pullbackForm_interLeft_val]
    calc _ = pullbackForm (opensInterLeft P Q) _ (extendFormToP ρQ hρQ η.1) - pullbackForm (opensInterRight P Q) _ (extendFormToQ ρP hρP η.1) := by abel
      _ = η.1 := extendFormToP_sub_extendFormToQ hρP hρQ hsum η.1
  · rintro ⟨⟨a, b⟩, rfl⟩; refine Quotient.inductionOn₂' a b fun α β ↦
      deRhamMvDelta_eq_of_split hPQ _ _ α.1 β.1 rfl 0 extDeriv_zero
        (by rw [pullbackForm_zero, show GeometricBordism.extDeriv α.1 = 0 from α.2])
        (by rw [pullbackForm_zero, show GeometricBordism.extDeriv β.1 = 0 from β.2])

/-- Exactness at `H^{k+1}_{dR}(M)`. -/
theorem deRhamMv_exact_at_union [T2Space M] [SigmaCompactSpace M] {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    LinearMap.ker (deRhamMvRestr (d := d) P Q (k + 1)) = LinearMap.range (deRhamMvDelta (M := M) hPQ k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' x (fun γ ↦ fun hγ ↦ ?_)
    have h1 : (Submodule.Quotient.mk ⟨pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ.1, _⟩ : DeRhamCohomology (𝓡 d) P (k + 1)) = 0 := congrArg Prod.fst hγ
    have h2 : (Submodule.Quotient.mk ⟨pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ.1, _⟩ : DeRhamCohomology (𝓡 d) Q (k + 1)) = 0 := congrArg Prod.snd hγ
    rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map] at h1 h2; rcases h1 with ⟨α, _, hα⟩; rcases h2 with ⟨β, _, hβ⟩
    have hα' : GeometricBordism.extDeriv α = pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ.1 := congrArg Subtype.val hα
    have hβ' : GeometricBordism.extDeriv β = pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ.1 := congrArg Subtype.val hβ
    let η := pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α - pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β
    have hη : GeometricBordism.extDeriv η = 0 := by
      dsimp only [η]; rw [extDeriv_sub, ← pullbackForm_extDeriv, ← pullbackForm_extDeriv, hα', hβ', pullbackForm_interLeft_val, sub_self]
    exact ⟨deRhamMk (𝓡 d) ↥(P ⊓ Q) η hη, deRhamMvDelta_eq_of_split hPQ η hη α β rfl γ.1 γ.2 hα'.symm hβ'.symm⟩
  · rintro ⟨z, rfl⟩; refine Quotient.inductionOn' z fun η ↦ ?_
    obtain ⟨ρP, ρQ, hρP, hρQ, hsum⟩ := exists_two_smoothPOU (d := d) hPQ
    let γ := glueExtDeriv hPQ hρP hρQ hsum η
    change deRhamMvRestr P Q (k + 1) (deRhamMvDelta hPQ k (deRhamMk (𝓡 d) ↥(P ⊓ Q) η.1 η.2)) = 0
    rw [deRhamMvDelta_eq_of_split hPQ η.1 η.2 (extendFormToP ρQ hρQ η.1) (extendFormToQ ρP hρP η.1)
      (extendFormToP_sub_extendFormToQ hρP hρQ hsum η.1) γ (extDeriv_glueExtDeriv hPQ hρP hρQ hsum η)
      (pullbackForm_glueExtDeriv_left hPQ hρP hρQ hsum η) (pullbackForm_glueExtDeriv_right hPQ hρP hρQ hsum η)]
    refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ?_) ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
    · rw [exactForms, Submodule.mem_map]; exact ⟨extendFormToP ρQ hρQ η.1, trivial, Subtype.ext (pullbackForm_glueExtDeriv_left hPQ hρP hρQ hsum η).symm⟩
    · rw [exactForms, Submodule.mem_map]; exact ⟨extendFormToQ ρP hρP η.1, trivial, Subtype.ext (pullbackForm_glueExtDeriv_right hPQ hρP hρQ hsum η).symm⟩

/-- Non-vacuous sanity check: `deRhamMv_exact_at_prod` instantiates on the trivial cover of `ℝ¹`. -/
theorem deRhamMv_sanity_r1 :
    LinearMap.ker (deRhamMvDiff (d := 1) (M := EuclideanSpace ℝ (Fin 1)) ⊤ ⊤ 0) =
      LinearMap.range (deRhamMvRestr (d := 1) (M := EuclideanSpace ℝ (Fin 1)) ⊤ ⊤ 0) :=
  deRhamMv_exact_at_prod (by simp) 0

end DeRhamMV

end SymmetryPhysics.Topology.GeometricBordism
