/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ExteriorDerivative

/-!
# Open-Submanifold Gluing and Matrix-Valued Differential Forms

This file provides local-to-global gluing of smooth differential forms on open covers and the
differential calculus of matrix-valued forms on smooth manifolds (with or without boundary):

- **Open-submanifold gluing:** `mfderiv_opensVal`, `mfderiv_opensInterL`, `mfderiv_opensInterR`,
  `glueLocalDiffForm`, `pullbackForm_glueLocalDiffForm`, `diffForm_eq_of_cover`, and
  `extendByZeroDiffForm` for general `ModelWithCorners ℝ E H`.
- **Matrix-valued forms:** `MatSmoothFun I M r` and `MatDiffForm I M r k` with exterior derivative
  `matExtDeriv`, wedge product `matWedge`, smooth matrix actions `matSmulLeft`/`matSmulRight`,
  derivative `matDeriv`, trace `matTrace`, pullback `matPullback`, and block-diagonal sums
  `matBlockDiagFun`/`matBlockDiagForm`.
- **Differential-algebraic identities:** linearity, `d² = 0`, associativity of `matWedge`,
  graded Leibniz rules, orthogonal cancellation and `(dg) gᵀ + g (dgᵀ) = 0`, graded cyclic trace
  invariance (`matTrace_matWedge_comm`), orthogonal conjugation invariance (`matTrace_conj`), and
  pullback naturality.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Open-Submanifold Pullbacks and Local-to-Global Gluing -/

section OpenSubmanifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def opensInterL (P Q : Opens M) : ↥(P ⊓ Q) → P := fun x ↦ ⟨x.1, x.2.1⟩
def opensInterR (P Q : Opens M) : ↥(P ⊓ Q) → Q := fun x ↦ ⟨x.1, x.2.2⟩

omit [IsManifold I ∞ M] in
lemma contMDiff_opensVal (U : Opens M) : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
omit [IsManifold I ∞ M] in
lemma contMDiff_opensInterL (P Q : Opens M) : ContMDiff I I ∞ (opensInterL P Q) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
omit [IsManifold I ∞ M] in
lemma contMDiff_opensInterR (P Q : Opens M) : ContMDiff I I ∞ (opensInterR P Q) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val

omit [IsManifold I ∞ M] in
lemma mfderiv_opensVal (U : Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  have hmd : MDifferentiableAt I I (Subtype.val : U → M) x := (contMDiff_opensVal U x).mdifferentiableAt (by simp)
  let e := chartAt H x.1; have hs : Nonempty U := ⟨x⟩
  have hev : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[𝓝[Set.range I] (extChartAt I x x)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    have hsymm : (((e.subtypeRestr hs).extend I).symm y : M) = e.symm (I.symm y) := e.subtypeRestr_symm_apply hs hy.2
    have hright : e (e.symm (I.symm y)) = I.symm y := e.right_inv (e.subtypeRestr_target_subset hs hy.2)
    change I (e (((e.subtypeRestr hs).extend I).symm y : M)) = y
    rw [hsymm, hright, I.right_inv (extChartAt_target_subset_range x hy)]
  have huniq := I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hpt := hev.eq_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))
  ext v
  change (if MDifferentiableAt I I (Subtype.val : U → M) x then
    fderivWithin ℝ (writtenInExtChartAt I I x (Subtype.val : U → M)) (Set.range I) (extChartAt I x x) else 0) v = v
  rw [if_pos hmd, hev.fderivWithin_eq hpt, fderivWithin_id huniq]; rfl

omit [IsManifold I ∞ M] in
lemma mfderiv_opens_of_val {U V : Opens M} (f : U → V) (hf : ContMDiff I I ∞ f)
    (hval : (Subtype.val : V → M) ∘ f = (Subtype.val : U → M)) (x : U) :
    mfderiv I I f x = ContinuousLinearMap.id ℝ E := by
  have hcomp := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    ((contMDiff_opensVal V (f x)).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  rw [hval, mfderiv_opensVal, mfderiv_opensVal] at hcomp
  ext v; exact congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp.symm

omit [IsManifold I ∞ M] in
lemma mfderiv_opensInterL (P Q : Opens M) (x : ↥(P ⊓ Q)) :
    mfderiv I I (opensInterL P Q) x = ContinuousLinearMap.id ℝ E :=
  mfderiv_opens_of_val _ (contMDiff_opensInterL P Q) rfl x
omit [IsManifold I ∞ M] in
lemma mfderiv_opensInterR (P Q : Opens M) (x : ↥(P ⊓ Q)) :
    mfderiv I I (opensInterR P Q) x = ContinuousLinearMap.id ℝ E :=
  mfderiv_opens_of_val _ (contMDiff_opensInterR P Q) rfl x

lemma pullbackForm_opensVal_eq {U : Opens M} {k : ℕ} (h : ContMDiff I I ∞ (Subtype.val : U → M))
    (η : DiffForm I M k) (x : U) : pullbackForm (Subtype.val : U → M) h η x = η x.1 := by
  ext v; simp only [pullbackForm_apply, mfderiv_opensVal]; rfl
lemma pullbackForm_opensInterL_eq {P Q : Opens M} {k : ℕ} (h : ContMDiff I I ∞ (opensInterL P Q))
    (α : DiffForm I P k) (x : ↥(P ⊓ Q)) : pullbackForm (opensInterL P Q) h α x = α ⟨x.1, x.2.1⟩ := by
  ext v; simp only [pullbackForm_apply, mfderiv_opensInterL, opensInterL]; rfl
lemma pullbackForm_opensInterR_eq {P Q : Opens M} {k : ℕ} (h : ContMDiff I I ∞ (opensInterR P Q))
    (β : DiffForm I Q k) (x : ↥(P ⊓ Q)) : pullbackForm (opensInterR P Q) h β x = β ⟨x.1, x.2.2⟩ := by
  ext v; simp only [pullbackForm_apply, mfderiv_opensInterR, opensInterR]; rfl

private lemma formInChart_subtypeRestr_eq {U : Opens M} {k : ℕ} (α : DiffForm I U k)
    (η : ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (hagree : ∀ (x : U) (v : Fin k → E), η x.1 v = α x v)
    {e : OpenPartialHomeomorph M H} (hs : Nonempty U) {y : E}
    (hy : y ∈ ((e.subtypeRestr hs).extend I).target) :
    formInChart I η e y = formInChart I α (e.subtypeRestr hs) y := by
  let eU := e.subtypeRestr hs; let xU : U := (eU.extend I).symm y
  have hsymm : (xU : M) = (e.extend I).symm y := e.subtypeRestr_symm_apply hs hy.2
  have hopen : IsOpen (eU.target ∩ eU.symm ⁻¹' (chartAt H xU).source) :=
    eU.continuousOn_symm.isOpen_inter_preimage eU.open_target (chartAt H xU).open_source
  have hnhds : I '' (eU.target ∩ eU.symm ⁻¹' (chartAt H xU).source) ∈ 𝓝[Set.range I] y := by
    simpa [I.right_inv (eU.extend_target_subset_range hy)] using
      I.image_mem_nhdsWithin (hopen.mem_nhds ⟨hy.2, mem_chart_source H xU⟩)
  have hcoord : I.extendCoordChange e (chartAt H ((e.extend I).symm y)) =ᶠ[𝓝[Set.range I] y]
      I.extendCoordChange eU (chartAt H xU) := by
    filter_upwards [hnhds] with z hz; rcases hz with ⟨w, hw, rfl⟩
    have hw' : ((eU.symm w : U) : M) = e.symm w := e.subtypeRestr_symm_apply hs hw.1
    change I (chartAt H ((e.extend I).symm y) (e.symm (I.symm (I w)))) =
      I (chartAt H xU.1 ((eU.symm (I.symm (I w))) : M))
    rw [I.left_inv, ← hsymm, hw']
  have hfd : fderivWithin ℝ (I.extendCoordChange e (chartAt H ((e.extend I).symm y))) (Set.range I) y =
      fderivWithin ℝ (I.extendCoordChange eU (chartAt H xU)) (Set.range I) y :=
    hcoord.fderivWithin_eq (hcoord.eq_of_nhdsWithin (eU.extend_target_subset_range hy))
  ext v
  change η ((e.extend I).symm y) (fun i ↦ fderivWithin ℝ
      (I.extendCoordChange e (chartAt H ((e.extend I).symm y))) (Set.range I) y (v i)) =
    α xU (fun i ↦ fderivWithin ℝ (I.extendCoordChange eU (chartAt H xU)) (Set.range I) y (v i))
  rw [hfd, ← hsymm, hagree xU]

/-- Glue a compatible family of local smooth `k`-forms on an open cover into a global `DiffForm`. -/
def glueLocalDiffForm {ι : Type*} {k : ℕ} (U : ι → Opens M) (hcov : ∀ x : M, ∃ α, x ∈ U α)
    (loc : ∀ α, DiffForm I ↥(U α) k)
    (hagree : ∀ α β,
      pullbackForm (opensInterL (U α) (U β)) (contMDiff_opensInterL _ _) (loc α) =
      pullbackForm (opensInterR (U α) (U β)) (contMDiff_opensInterR _ _) (loc β)) :
    DiffForm I M k where
  toFun x := loc (Classical.choose (hcov x)) ⟨x, Classical.choose_spec (hcov x)⟩
  smooth_in_chart e he y hy := by
    let x := (e.extend I).symm y; obtain ⟨α, hα⟩ := hcov x; have hs : Nonempty (U α) := ⟨⟨x, hα⟩⟩
    have heU : e.subtypeRestr hs ∈ maximalAtlas I ∞ ↥(U α) :=
      (contDiffGroupoid ∞ I).subtypeRestr_mem_maximalAtlas he hs
    have hyU : y ∈ ((e.subtypeRestr hs).extend I).target :=
      ⟨hy.1, by rw [OpenPartialHomeomorph.subtypeRestr_def]; exact ⟨hy.2, by rwa [Opens.openPartialHomeomorphSubtypeCoe_target]⟩⟩
    have hpt_agree : ∀ (z : U α) (v : Fin k → E),
        loc (Classical.choose (hcov z.1)) ⟨z.1, Classical.choose_spec (hcov z.1)⟩ v = loc α z v := by
      intro z v
      have h := congrArg (fun η ↦ η ⟨z.1, Classical.choose_spec (hcov z.1), z.2⟩)
        (hagree (Classical.choose (hcov z.1)) α)
      rw [pullbackForm_opensInterL_eq, pullbackForm_opensInterR_eq] at h; exact congrArg (· v) h
    have hnhds : ((e.subtypeRestr hs).extend I).target ∈ 𝓝[Set.range I] y := by
      have hx_src : x ∈ e.source := by have := (e.extend I).map_target hy; rwa [e.extend_source] at this
      have h1 := extend_image_mem_nhdsWithin I (e.open_source.inter (U α).isOpen) inter_subset_left ⟨hx_src, hα⟩
      rw [(e.extend I).right_inv hy] at h1
      refine Filter.mem_of_superset h1 ?_; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨((e.extend I).map_source (by rw [e.extend_source]; exact hw1)).1, ?_⟩
      change I.symm (I (e w)) ∈ (e.subtypeRestr hs).target
      rw [I.left_inv, OpenPartialHomeomorph.subtypeRestr_def]
      refine ⟨e.map_source hw1, ?_⟩
      rw [Opens.openPartialHomeomorphSubtypeCoe_target]; change e.symm (e w) ∈ U α; rwa [e.left_inv hw1]
    have hev : formInChart I
        (fun x : M ↦ loc (Classical.choose (hcov x)) ⟨x, Classical.choose_spec (hcov x)⟩) e =ᶠ[𝓝[Set.range I] y]
        formInChart I (loc α) (e.subtypeRestr hs) := by
      filter_upwards [hnhds] with z hz; exact formInChart_subtypeRestr_eq (loc α) _ hpt_agree hs hz
    exact (((loc α).smooth_in_maximalAtlas heU y hyU).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      hev (formInChart_subtypeRestr_eq (loc α) _ hpt_agree hs hyU) |>.mono (fun _ hz ↦ e.extend_target_subset_range hz)

lemma pullbackForm_glueLocalDiffForm {ι : Type*} {k : ℕ} (U : ι → Opens M)
    (hcov : ∀ x : M, ∃ α, x ∈ U α) (loc : ∀ α, DiffForm I ↥(U α) k)
    (hagree : ∀ α β,
      pullbackForm (opensInterL (U α) (U β)) (contMDiff_opensInterL _ _) (loc α) =
      pullbackForm (opensInterR (U α) (U β)) (contMDiff_opensInterR _ _) (loc β)) (α : ι) :
    pullbackForm (Subtype.val : U α → M) (contMDiff_opensVal (U α))
      (glueLocalDiffForm U hcov loc hagree) = loc α := by
  ext z v; rw [pullbackForm_opensVal_eq]
  have h := congrArg (fun η ↦ η ⟨z.1, Classical.choose_spec (hcov z.1), z.2⟩)
    (hagree (Classical.choose (hcov z.1)) α)
  rw [pullbackForm_opensInterL_eq, pullbackForm_opensInterR_eq] at h; exact congrArg (· v) h

lemma glueLocalDiffForm_apply {ι : Type*} {k : ℕ} (U : ι → Opens M)
    (hcov : ∀ x : M, ∃ α, x ∈ U α) (loc : ∀ α, DiffForm I ↥(U α) k)
    (hagree : ∀ α β,
      pullbackForm (opensInterL (U α) (U β)) (contMDiff_opensInterL _ _) (loc α) =
      pullbackForm (opensInterR (U α) (U β)) (contMDiff_opensInterR _ _) (loc β))
    (α : ι) (x : U α) :
    glueLocalDiffForm U hcov loc hagree x.1 = loc α x := by
  have h := congrArg (fun η ↦ η x) (pullbackForm_glueLocalDiffForm U hcov loc hagree α)
  rwa [pullbackForm_opensVal_eq] at h

lemma diffForm_eq_of_cover {ι : Type*} {k : ℕ} (U : ι → Opens M) (hcov : ∀ x : M, ∃ α, x ∈ U α)
    {η₁ η₂ : DiffForm I M k}
    (h : ∀ α, pullbackForm (Subtype.val : U α → M) (contMDiff_opensVal (U α)) η₁ =
      pullbackForm (Subtype.val : U α → M) (contMDiff_opensVal (U α)) η₂) : η₁ = η₂ := by
  ext x v; obtain ⟨α, hα⟩ := hcov x
  have hα' := congrArg (fun η ↦ η ⟨x, hα⟩) (h α)
  rw [pullbackForm_opensVal_eq, pullbackForm_opensVal_eq] at hα'; exact congrArg (· v) hα'

/-- Extend `ρ • loc` by `0` from `U` to `M` whenever `tsupport ρ ⊆ U`. -/
def extendByZeroDiffForm {k : ℕ} (U : Opens M) (ρ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (hρ : tsupport ρ ⊆ U)
    (loc : DiffForm I U k) : DiffForm I M k :=
  let V : Opens M := ⟨(tsupport ρ)ᶜ, (isClosed_tsupport _).isOpen_compl⟩
  glueLocalDiffForm (fun b : Bool ↦ if b then U else V)
    (fun x ↦ if hx : x ∈ tsupport ρ then ⟨true, hρ hx⟩ else ⟨false, hx⟩)
    (fun b ↦ match b with
      | true => DiffForm.smulFun ⟨ρ ∘ Subtype.val, ρ.contMDiff.comp (contMDiff_opensVal U)⟩ loc
      | false => 0)
    (fun a b ↦ by
      cases a <;> cases b <;> ext x v <;> rw [pullbackForm_opensInterL_eq, pullbackForm_opensInterR_eq]
      · have h0 : ρ x.1 = 0 := image_eq_zero_of_notMem_tsupport x.2.1
        change (0 : ℝ) = ρ x.1 * loc ⟨x.1, x.2.2⟩ v; simp [h0]
      · have h0 : ρ x.1 = 0 := image_eq_zero_of_notMem_tsupport x.2.2
        change ρ x.1 * loc ⟨x.1, x.2.1⟩ v = 0; simp [h0])

@[simp] lemma extendByZeroDiffForm_apply_mem {k : ℕ} (U : Opens M) (ρ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ U) (loc : DiffForm I U k) (x : U) :
    extendByZeroDiffForm U ρ hρ loc x.1 = ρ x.1 • loc x := by
  unfold extendByZeroDiffForm; exact glueLocalDiffForm_apply (fun b : Bool ↦ if b then U else ⟨(tsupport ρ)ᶜ, _⟩) _ _ _ true x

lemma extendByZeroDiffForm_apply_notMem_tsupport {k : ℕ} (U : Opens M) (ρ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ U) (loc : DiffForm I U k) {x : M} (hx : x ∉ tsupport ρ) :
    extendByZeroDiffForm U ρ hρ loc x = 0 := by
  unfold extendByZeroDiffForm; exact glueLocalDiffForm_apply (fun b : Bool ↦ if b then U else ⟨(tsupport ρ)ᶜ, _⟩) _ _ _ false ⟨x, hx⟩

lemma DiffForm.castDegree_rfl {k : ℕ} (η : DiffForm I M k) : DiffForm.castDegree rfl η = η := by ext x v; rfl

end OpenSubmanifold

/-! ### 2. Matrix-Valued Differential Forms and Smooth Matrix Algebra -/

section MatrixForms

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Smooth `r × r` real matrix-valued functions on `M`. -/
abbrev MatSmoothFun (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (r : ℕ) := Matrix (Fin r) (Fin r) C^∞⟮I, M; 𝓘(ℝ), ℝ⟯

/-- Smooth `r × r` matrix-valued differential `k`-forms on `M`. -/
abbrev MatDiffForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (r k : ℕ) := Matrix (Fin r) (Fin r) (DiffForm I M k)

def matEval {r : ℕ} (g : MatSmoothFun I M r) (x : M) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ g i j x
def matIsOrthogonal {r : ℕ} (g : MatSmoothFun I M r) : Prop :=
  ∀ x : M, (matEval g x)ᵀ * matEval g x = 1 ∧ matEval g x * (matEval g x)ᵀ = 1
def matTranspose {r : ℕ} (g : MatSmoothFun I M r) : MatSmoothFun I M r := fun i j ↦ g j i
def matPullbackFun {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (g : MatSmoothFun J N r) :
    MatSmoothFun I M r := fun i j ↦ ⟨g i j ∘ f, (g i j).contMDiff.comp hf⟩
def matDeriv {r : ℕ} (g : MatSmoothFun I M r) : MatDiffForm I M r 1 := fun i j ↦ extDeriv (DiffForm.ofSmoothFun (g i j))
def matExtDeriv {r k : ℕ} (A : MatDiffForm I M r k) : MatDiffForm I M r (k + 1) := fun i j ↦ extDeriv (A i j)
def matWedge {r p q : ℕ} (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    MatDiffForm I M r (p + q) := fun i j ↦ ∑ l : Fin r, DiffForm.wedge (A i l) (B l j)
def matSmulLeft {r k : ℕ} (g : MatSmoothFun I M r) (A : MatDiffForm I M r k) :
    MatDiffForm I M r k := fun i j ↦ ∑ l : Fin r, DiffForm.smulFun (g i l) (A l j)
def matSmulRight {r k : ℕ} (A : MatDiffForm I M r k) (g : MatSmoothFun I M r) :
    MatDiffForm I M r k := fun i j ↦ ∑ l : Fin r, DiffForm.smulFun (g l j) (A i l)
def matTrace {r k : ℕ} (A : MatDiffForm I M r k) : DiffForm I M k := ∑ i : Fin r, A i i
def matPullback {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (A : MatDiffForm J N r k) :
    MatDiffForm I M r k := fun i j ↦ pullbackForm f hf (A i j)
def matCastDegree {r k l : ℕ} (h : k = l) (A : MatDiffForm I M r k) : MatDiffForm I M r l :=
  fun i j ↦ DiffForm.castDegree h (A i j)
def matIsSkew {r k : ℕ} (A : MatDiffForm I M r k) : Prop := ∀ i j, A j i = -A i j

def matBlockDiagFun {r₁ r₂ : ℕ} (g₁ : MatSmoothFun I M r₁) (g₂ : MatSmoothFun I M r₂) :
    MatSmoothFun I M (r₁ + r₂) := fun i j ↦ match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
  | Sum.inl i₁, Sum.inl j₁ => g₁ i₁ j₁ | Sum.inr i₂, Sum.inr j₂ => g₂ i₂ j₂ | _, _ => ⟨fun _ ↦ 0, contMDiff_const⟩

def matBlockDiagForm {r₁ r₂ k : ℕ} (A₁ : MatDiffForm I M r₁ k) (A₂ : MatDiffForm I M r₂ k) :
    MatDiffForm I M (r₁ + r₂) k := fun i j ↦ match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
  | Sum.inl i₁, Sum.inl j₁ => A₁ i₁ j₁ | Sum.inr i₂, Sum.inr j₂ => A₂ i₂ j₂ | _, _ => 0

lemma diffForm_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → DiffForm I M k)
    (x : M) (v : Fin k → TangentSpace I x) : (∑ i ∈ s, f i) x v = ∑ i ∈ s, f i x v := by
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
lemma extDeriv_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → DiffForm I M k) :
    extDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, extDeriv (f i) := by
  induction s using Finset.induction_on with | empty => simp [extDeriv_zero] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extDeriv_add, ih]
lemma pullbackForm_sum {ι : Type*} {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (s : Finset ι) (g : ι → DiffForm J N k) :
    pullbackForm f hf (∑ i ∈ s, g i) = ∑ i ∈ s, pullbackForm f hf (g i) := by
  induction s using Finset.induction_on with | empty => simp [pullbackForm_zero] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pullbackForm_add, ih]
lemma wedge_sum_left {ι : Type*} {p q : ℕ} (s : Finset ι) (f : ι → DiffForm I M p) (β : DiffForm I M q) :
    DiffForm.wedge (∑ i ∈ s, f i) β = ∑ i ∈ s, DiffForm.wedge (f i) β := by
  induction s using Finset.induction_on with | empty => simp [DiffForm.wedge_zero_left] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DiffForm.wedge_add_left, ih]
lemma wedge_sum_right {ι : Type*} {p q : ℕ} (α : DiffForm I M p) (s : Finset ι) (f : ι → DiffForm I M q) :
    DiffForm.wedge α (∑ i ∈ s, f i) = ∑ i ∈ s, DiffForm.wedge α (f i) := by
  induction s using Finset.induction_on with | empty => simp [DiffForm.wedge_zero_right] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DiffForm.wedge_add_right, ih]
lemma smulFun_sum {ι : Type*} {k : ℕ} (g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (s : Finset ι) (f : ι → DiffForm I M k) :
    DiffForm.smulFun g (∑ i ∈ s, f i) = ∑ i ∈ s, DiffForm.smulFun g (f i) := by
  ext x v; simp [diffForm_sum_apply, Finset.mul_sum]

lemma wedge_smulFun_left {p q : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (α : DiffForm I M p) (β : DiffForm I M q) :
    DiffForm.wedge (DiffForm.smulFun f α) β = DiffForm.smulFun f (DiffForm.wedge α β) := by
  ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i)))
    (altWedge_smul_left (f x) ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
      ((β x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap))

lemma wedge_smulFun_right {p q : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (α : DiffForm I M p) (β : DiffForm I M q) :
    DiffForm.wedge α (DiffForm.smulFun f β) = DiffForm.smulFun f (DiffForm.wedge α β) := by
  ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i)))
    (altWedge_smul_right (f x) ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
      ((β x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap))

lemma extDeriv_ofSmoothFun_const (c : ℝ) :
    extDeriv (DiffForm.ofSmoothFun (I := I) (M := M) ⟨fun _ ↦ c, contMDiff_const⟩) = 0 := by
  ext x v
  have hc : formInChart I (DiffForm.ofSmoothFun (I := I) (M := M) ⟨fun _ ↦ c, contMDiff_const⟩) (chartAt H x) =
      fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c := by ext y w; rfl
  change (ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ
      (formInChart I (DiffForm.ofSmoothFun (I := I) (M := M) ⟨fun _ ↦ c, contMDiff_const⟩) (chartAt H x))
      (Set.range I) (extChartAt I x x))) (fun i ↦ (modelToTangent I x).symm (v i)) = 0
  rw [hc, (hasFDerivWithinAt_const (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c)
    (extChartAt I x x) (Set.range I)).fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

lemma extDeriv_ofSmoothFun_mul (f g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    extDeriv (DiffForm.ofSmoothFun (f * g)) =
      DiffForm.smulFun g (extDeriv (DiffForm.ofSmoothFun f)) +
      DiffForm.smulFun f (extDeriv (DiffForm.ofSmoothFun g)) := by
  have heq : DiffForm.ofSmoothFun (f * g) = DiffForm.smulFun f (DiffForm.ofSmoothFun g) := by
    ext x v; simp [DiffForm.ofSmoothFun]
  rw [heq, extDeriv_smulFun]; congr 1; ext x v
  have h1 := congrArg (fun η : DiffForm I M (0 + 1 + 0) ↦ η x (v ∘ finCongr (by omega : 0 + 1 + 0 = 0 + 1)))
    (DiffForm.wedge_comm (extDeriv (DiffForm.ofSmoothFun f)) (DiffForm.ofSmoothFun g))
  have hc : (DiffForm.ofSmoothFun g x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g x) := by ext; rfl
  have h2 := congrArg (· (fun i : Fin (0 + 1) ↦ (modelToTangent I x).symm (v i)))
    (altWedge_constOfIsEmpty_left (g x) ((extDeriv (DiffForm.ofSmoothFun f) x).compContinuousLinearMap
      (modelToTangent I x).toContinuousLinearMap))
  rw [DiffForm.castDegree_apply, h1, DiffForm.smul_apply, ContinuousAlternatingMap.smul_apply,
    mul_zero, pow_zero, one_smul, DiffForm.castDegree_apply]
  change altWedge ((DiffForm.ofSmoothFun g x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
    ((extDeriv (DiffForm.ofSmoothFun f) x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
    (fun i : Fin (0 + 1) ↦ (modelToTangent I x).symm (v i)) = g x • (extDeriv (DiffForm.ofSmoothFun f) x) v
  rw [hc, h2]; rfl

lemma extDeriv_smulFun_right {k : ℕ} (η : DiffForm I M k) (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    extDeriv (DiffForm.smulFun f η) =
      DiffForm.smulFun f (extDeriv η) +
      (-1 : ℝ) ^ k • DiffForm.wedge η (extDeriv (DiffForm.ofSmoothFun f)) := by
  ext x v; rw [extDeriv_smulFun, DiffForm.add_apply, ContinuousAlternatingMap.add_apply, add_comm]; congr 1
  have hc := congrArg (fun α : DiffForm I M (1 + k) ↦ α x (v ∘ finCongr (by omega : 1 + k = k + 1)))
    (DiffForm.wedge_comm (extDeriv (DiffForm.ofSmoothFun f)) η)
  simp only [DiffForm.castDegree_apply, DiffForm.smul_apply, ContinuousAlternatingMap.smul_apply,
    Function.comp_def] at hc ⊢
  simpa using hc

lemma matExtDeriv_add {r k : ℕ} (A B : MatDiffForm I M r k) :
    matExtDeriv (A + B) = matExtDeriv A + matExtDeriv B := Matrix.ext fun i j ↦ extDeriv_add (A i j) (B i j)
lemma matExtDeriv_sub {r k : ℕ} (A B : MatDiffForm I M r k) :
    matExtDeriv (A - B) = matExtDeriv A - matExtDeriv B := Matrix.ext fun i j ↦ by
  show extDeriv (A i j - B i j) = extDeriv (A i j) - extDeriv (B i j)
  rw [sub_eq_add_neg, show -(B i j) = (-1 : ℝ) • B i j by simp, extDeriv_add, extDeriv_smul]; simp [sub_eq_add_neg]
lemma matExtDeriv_smul {r k : ℕ} (c : ℝ) (A : MatDiffForm I M r k) :
    matExtDeriv (c • A) = c • matExtDeriv A := Matrix.ext fun i j ↦ extDeriv_smul c (A i j)
lemma matExtDeriv_matExtDeriv {r k : ℕ} (A : MatDiffForm I M r k) :
    matExtDeriv (matExtDeriv A) = 0 := Matrix.ext fun i j ↦ extDeriv_extDeriv (A i j)

lemma matWedge_add_left {r p q : ℕ} (A₁ A₂ : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (A₁ + A₂) B = matWedge A₁ B + matWedge A₂ B :=
  Matrix.ext fun i j ↦ by simp [matWedge, DiffForm.wedge_add_left, Finset.sum_add_distrib]
lemma matWedge_add_right {r p q : ℕ} (A : MatDiffForm I M r p) (B₁ B₂ : MatDiffForm I M r q) :
    matWedge A (B₁ + B₂) = matWedge A B₁ + matWedge A B₂ :=
  Matrix.ext fun i j ↦ by simp [matWedge, DiffForm.wedge_add_right, Finset.sum_add_distrib]
lemma matWedge_sub_left {r p q : ℕ} (A₁ A₂ : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (A₁ - A₂) B = matWedge A₁ B - matWedge A₂ B := Matrix.ext fun i j ↦ by
  have h : ∀ l, DiffForm.wedge (A₁ i l - A₂ i l) (B l j) = DiffForm.wedge (A₁ i l) (B l j) - DiffForm.wedge (A₂ i l) (B l j) := fun l ↦ by
    rw [sub_eq_add_neg, show -(A₂ i l) = (-1 : ℝ) • A₂ i l by simp, DiffForm.wedge_add_left, DiffForm.wedge_smul_left]; simp [sub_eq_add_neg]
  simp [matWedge, h, Finset.sum_sub_distrib]
lemma matWedge_sub_right {r p q : ℕ} (A : MatDiffForm I M r p) (B₁ B₂ : MatDiffForm I M r q) :
    matWedge A (B₁ - B₂) = matWedge A B₁ - matWedge A B₂ := Matrix.ext fun i j ↦ by
  have h : ∀ l, DiffForm.wedge (A i l) (B₁ l j - B₂ l j) = DiffForm.wedge (A i l) (B₁ l j) - DiffForm.wedge (A i l) (B₂ l j) := fun l ↦ by
    rw [sub_eq_add_neg, show -(B₂ l j) = (-1 : ℝ) • B₂ l j by simp, DiffForm.wedge_add_right, DiffForm.wedge_smul_right]; simp [sub_eq_add_neg]
  simp [matWedge, h, Finset.sum_sub_distrib]
lemma matWedge_smul_left {r p q : ℕ} (c : ℝ) (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (c • A) B = c • matWedge A B := Matrix.ext fun i j ↦ by simp [matWedge, DiffForm.wedge_smul_left, Finset.smul_sum]
lemma matWedge_smul_right {r p q : ℕ} (c : ℝ) (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge A (c • B) = c • matWedge A B := Matrix.ext fun i j ↦ by simp [matWedge, DiffForm.wedge_smul_right, Finset.smul_sum]

lemma matWedge_assoc {r p q s : ℕ} (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) (C : MatDiffForm I M r s) :
    matCastDegree (Nat.add_assoc p q s) (matWedge (matWedge A B) C) = matWedge A (matWedge B C) := by
  ext i j x v
  simp only [matCastDegree, matWedge, DiffForm.castDegree_apply, diffForm_sum_apply, wedge_sum_left, wedge_sum_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    congrArg (fun η : DiffForm I M (p + (q + s)) ↦ η x v) (DiffForm.wedge_assoc (A i l) (B l m) (C m j))

lemma matExtDeriv_matWedge {r p q : ℕ} (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matExtDeriv (matWedge A B) =
      matCastDegree (by omega : p + 1 + q = p + q + 1) (matWedge (matExtDeriv A) B) +
      (-1 : ℝ) ^ p • matWedge A (matExtDeriv B) := Matrix.ext fun i j ↦ by
  ext x v
  simp only [matExtDeriv, matWedge, matCastDegree, Matrix.add_apply, Matrix.smul_apply,
    extDeriv_sum, extDeriv_wedge, Finset.sum_add_distrib, ← Finset.smul_sum, DiffForm.add_apply,
    DiffForm.smul_apply, DiffForm.castDegree_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, diffForm_sum_apply]

lemma matExtDeriv_matSmulLeft {r k : ℕ} (g : MatSmoothFun I M r) (A : MatDiffForm I M r k) :
    matExtDeriv (matSmulLeft g A) =
      matCastDegree (by omega : 1 + k = k + 1) (matWedge (matDeriv g) A) +
      matSmulLeft g (matExtDeriv A) := Matrix.ext fun i j ↦ by
  ext x v
  simp only [matExtDeriv, matSmulLeft, matCastDegree, matWedge, matDeriv, Matrix.add_apply,
    extDeriv_sum, extDeriv_smulFun, Finset.sum_add_distrib, DiffForm.add_apply,
    ContinuousAlternatingMap.add_apply, diffForm_sum_apply, DiffForm.castDegree_apply]

lemma matExtDeriv_matSmulRight {r k : ℕ} (A : MatDiffForm I M r k) (g : MatSmoothFun I M r) :
    matExtDeriv (matSmulRight A g) =
      matSmulRight (matExtDeriv A) g + (-1 : ℝ) ^ k • matWedge A (matDeriv g) := Matrix.ext fun i j ↦ by
  ext x v
  simp only [matExtDeriv, matSmulRight, matWedge, matDeriv, Matrix.add_apply, Matrix.smul_apply,
    extDeriv_sum, extDeriv_smulFun_right, Finset.sum_add_distrib, ← Finset.smul_sum]

lemma matSmulLeft_matSmulRight {r k : ℕ} (g h : MatSmoothFun I M r) (A : MatDiffForm I M r k) :
    matSmulLeft g (matSmulRight A h) = matSmulRight (matSmulLeft g A) h := by
  ext i j x v
  simp only [matSmulLeft, matSmulRight, diffForm_sum_apply, DiffForm.smulFun_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma matSmulLeft_orth_cancel {r k : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g)
    (A : MatDiffForm I M r k) :
    matSmulLeft g (matSmulLeft (matTranspose g) A) = A ∧ matSmulLeft (matTranspose g) (matSmulLeft g A) = A := by
  constructor <;> (
    ext i j x v
    simp only [matSmulLeft, matTranspose, diffForm_sum_apply, DiffForm.smulFun_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
    have h1 : ∀ m, (∑ l : Fin r, g i l x * g m l x) = if i = m then 1 else 0 := fun m ↦ by
      simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).2 i) m
    have h2 : ∀ m, (∑ l : Fin r, g l i x * g l m x) = if i = m then 1 else 0 := fun m ↦ by
      simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).1 i) m
    first | (simp [h1]) | (simp [h2]))

lemma matSmulRight_orth_cancel {r k : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g)
    (A : MatDiffForm I M r k) :
    matSmulRight (matSmulRight A g) (matTranspose g) = A ∧ matSmulRight (matSmulRight A (matTranspose g)) g = A := by
  constructor <;> (
    ext i j x v
    simp only [matSmulRight, matTranspose, diffForm_sum_apply, DiffForm.smulFun_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ m, (∑ l : Fin r, g m l x * g j l x) = if m = j then 1 else 0 := fun m ↦ by
      simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).2 m) j
    have h2 : ∀ m, (∑ l : Fin r, g l m x * g l j x) = if m = j then 1 else 0 := fun m ↦ by
      simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).1 m) j
    have hm1 : ∀ m l, g j l x * (g m l x * A i m x v) = (g m l x * g j l x) * A i m x v := fun _ _ ↦ by ring
    have hm2 : ∀ m l, g l j x * (g l m x * A i m x v) = (g l m x * g l j x) * A i m x v := fun _ _ ↦ by ring
    first | (simp_rw [hm1, ← Finset.sum_mul, h1]; simp) | (simp_rw [hm2, ← Finset.sum_mul, h2]; simp))

lemma matWedge_smulLeft_smulRight {r p q : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulRight A (matTranspose g)) (matSmulLeft g B) = matWedge A B := by
  ext i j x v
  simp only [matWedge, matSmulRight, matSmulLeft, matTranspose, wedge_sum_left, wedge_sum_right,
    wedge_smulFun_left, wedge_smulFun_right, diffForm_sum_apply, DiffForm.smulFun_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ l, ∑ n, ∑ m, g l n x * (g l m x * DiffForm.wedge (A i m) (B n j) x v)
      = ∑ n, ∑ m, (∑ l, g l m x * g l n x) * DiffForm.wedge (A i m) (B n j) x v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ n, ∑ m, (if m = n then (1 : ℝ) else 0) * DiffForm.wedge (A i m) (B n j) x v := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have h : (∑ l, g l m x * g l n x) = if m = n then 1 else 0 := by
          simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).1 m) n
        rw [h]
    _ = ∑ n, DiffForm.wedge (A i n) (B n j) x v := by simp

lemma matWedge_smulLeft {r p q : ℕ} (g : MatSmoothFun I M r) (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulLeft g A) B = matSmulLeft g (matWedge A B) := by
  ext i j x v; simp only [matWedge, matSmulLeft, wedge_sum_left, wedge_smulFun_left, smulFun_sum,
    diffForm_sum_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
lemma matWedge_smulRight {r p q : ℕ} (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) (g : MatSmoothFun I M r) :
    matWedge A (matSmulRight B g) = matSmulRight (matWedge A B) g := by
  ext i j x v; simp only [matWedge, matSmulRight, wedge_sum_right, wedge_smulFun_right, smulFun_sum,
    diffForm_sum_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]

/-- Orthogonal derivative identity: `(dg) gᵀ + g (dgᵀ) = 0`. -/
lemma matDeriv_orth_transpose {r : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g) :
    matSmulRight (matDeriv g) (matTranspose g) + matSmulLeft g (matDeriv (matTranspose g)) = 0 := Matrix.ext fun i j ↦ by
  have hcoe : ∀ x : M, (∑ l : Fin r, g i l * g j l) x = ∑ l : Fin r, g i l x * g j l x := fun x ↦ by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hconst : (∑ l : Fin r, g i l * g j l) = ⟨fun _ ↦ if i = j then (1 : ℝ) else 0, contMDiff_const⟩ := by
    ext x; rw [hcoe x]; simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).2 i) j
  have hsum : extDeriv (DiffForm.ofSmoothFun (∑ l : Fin r, g i l * g j l)) = 0 := by
    rw [hconst]; exact extDeriv_ofSmoothFun_const _
  have hlin : extDeriv (DiffForm.ofSmoothFun (∑ l : Fin r, g i l * g j l)) =
      ∑ l : Fin r, extDeriv (DiffForm.ofSmoothFun (g i l * g j l)) := by
    rw [← extDeriv_sum]; congr 1; ext x v; simp [DiffForm.ofSmoothFun, diffForm_sum_apply, hcoe]
  rw [hlin] at hsum; simp_rw [extDeriv_ofSmoothFun_mul, Finset.sum_add_distrib] at hsum
  simpa [matSmulRight, matSmulLeft, matDeriv, matTranspose] using hsum

lemma matTrace_add {r k : ℕ} (A B : MatDiffForm I M r k) : matTrace (A + B) = matTrace A + matTrace B := by simp [matTrace, Finset.sum_add_distrib]
lemma matTrace_sub {r k : ℕ} (A B : MatDiffForm I M r k) : matTrace (A - B) = matTrace A - matTrace B := by simp [matTrace, Finset.sum_sub_distrib]
lemma matTrace_smul {r k : ℕ} (c : ℝ) (A : MatDiffForm I M r k) : matTrace (c • A) = c • matTrace A := by simp [matTrace, Finset.smul_sum]
lemma matTrace_extDeriv {r k : ℕ} (A : MatDiffForm I M r k) : matTrace (matExtDeriv A) = extDeriv (matTrace A) := by simp [matTrace, matExtDeriv, extDeriv_sum]

/-- Graded cyclic invariance of trace: `tr(A ∧ B) = (-1)^(p * q) tr(B ∧ A)`. -/
lemma matTrace_matWedge_comm {r p q : ℕ} (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matTrace (matWedge A B) =
      (-1 : ℝ) ^ (p * q) • DiffForm.castDegree (Nat.add_comm q p) (matTrace (matWedge B A)) := by
  ext x v
  simp only [matTrace, matWedge, DiffForm.smul_apply, DiffForm.castDegree_apply,
    ContinuousAlternatingMap.smul_apply, diffForm_sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [DiffForm.castDegree_apply] using congrArg (fun η : DiffForm I M (p + q) ↦ η x v)
    (DiffForm.wedge_comm (A i j) (B j i))

/-- Trace invariance under orthogonal conjugation: `tr(g A gᵀ) = tr(A)`. -/
lemma matTrace_conj {r k : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g) (A : MatDiffForm I M r k) :
    matTrace (matSmulRight (matSmulLeft g A) (matTranspose g)) = matTrace A := by
  ext x v
  simp only [matTrace, matSmulRight, matSmulLeft, matTranspose, diffForm_sum_apply,
    DiffForm.smulFun_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ i, ∑ l, ∑ m, g i l x * (g i m x * A m l x v)
      = ∑ l, ∑ m, (∑ i, g i m x * g i l x) * A m l x v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ l, ∑ m, (if m = l then (1 : ℝ) else 0) * A m l x v := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have h : (∑ i, g i m x * g i l x) = if m = l then 1 else 0 := by
          simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg x).1 m) l
        rw [h]
    _ = ∑ l, A l l x v := by simp

lemma matPullback_matExtDeriv {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (A : MatDiffForm J N r k) :
    matPullback f hf (matExtDeriv A) = matExtDeriv (matPullback f hf A) := Matrix.ext fun i j ↦ pullbackForm_extDeriv f hf (A i j)
lemma matPullback_matWedge {r p q : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (A : MatDiffForm J N r p) (B : MatDiffForm J N r q) :
    matPullback f hf (matWedge A B) = matWedge (matPullback f hf A) (matPullback f hf B) :=
  Matrix.ext fun i j ↦ by simp only [matPullback, matWedge, pullbackForm_sum, pullbackForm_wedge]
lemma matPullback_matTrace {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (A : MatDiffForm J N r k) :
    pullbackForm f hf (matTrace A) = matTrace (matPullback f hf A) := by simp only [matTrace, matPullback, pullbackForm_sum]
lemma matPullback_matSmulLeft {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (g : MatSmoothFun J N r) (A : MatDiffForm J N r k) :
    matPullback f hf (matSmulLeft g A) = matSmulLeft (matPullbackFun f hf g) (matPullback f hf A) :=
  Matrix.ext fun i j ↦ by simp only [matPullback, matSmulLeft, matPullbackFun, pullbackForm_sum, pullbackForm_smulFun]
lemma matPullback_matSmulRight {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (A : MatDiffForm J N r k) (g : MatSmoothFun J N r) :
    matPullback f hf (matSmulRight A g) = matSmulRight (matPullback f hf A) (matPullbackFun f hf g) :=
  Matrix.ext fun i j ↦ by simp only [matPullback, matSmulRight, matPullbackFun, pullbackForm_sum, pullbackForm_smulFun]
lemma matPullback_matDeriv {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (g : MatSmoothFun J N r) :
    matPullback f hf (matDeriv g) = matDeriv (matPullbackFun f hf g) := Matrix.ext fun i j ↦ by
  change pullbackForm f hf (extDeriv (DiffForm.ofSmoothFun (g i j))) = extDeriv (DiffForm.ofSmoothFun (matPullbackFun f hf g i j))
  rw [pullbackForm_extDeriv]; congr 1

end MatrixForms

end SymmetryPhysics.Topology.GeometricBordism
