/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions and Taylor-Remainder Nullity for Sard's Theorem

This module provides the core definitions (`criticalSetOn`, `criticalSet`, `IsRegularValueOn`,
`IsRegularValue`) and analytical building blocks for Milnor's inductive proof of Sard's theorem:
1. Smooth local inverse function theorem on an open target neighborhood (`exists_smooth_localDiffeo`).
2. Coordinate-replacement maps and injectivity of their Fréchet derivatives (`coordReplace`).
3. Compactness of critical sets intersected with compact subsets (`isCompact_criticalSetOn_inter`)
   and countable local-to-global nullity (`measure_image_eq_zero_of_local`).
4. Inductive Taylor remainder bounds at high-order critical points (`norm_sub_le_of_iteratedFDeriv_eq_zero`)
   and Lebesgue nullity of the image of `higherCritSet f U m` (`measure_image_higherCritSet_eq_zero`).
-/

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace SymmetryPhysics.Topology.GeometricBordism.Transversality

/-! ### 1. Critical points and regular values -/

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Critical points of `f : E → F` in `U`, where `fderiv ℝ f x` fails to be surjective. -/
def criticalSetOn (f : E → F) (U : Set E) : Set E :=
  {x ∈ U | ¬ Surjective (fderiv ℝ f x)}

/-- Global critical points of `f : E → F`. -/
def criticalSet (f : E → F) : Set E :=
  {x | ¬ Surjective (fderiv ℝ f x)}

/-- `y` is a regular value of `f` on `U` if `fderiv ℝ f x` is surjective on `U ∩ f ⁻¹' {y}`. -/
def IsRegularValueOn (f : E → F) (U : Set E) (y : F) : Prop :=
  ∀ x ∈ U, f x = y → Surjective (fderiv ℝ f x)

/-- `y` is a regular value of `f` if `fderiv ℝ f x` is surjective on `f ⁻¹' {y}`. -/
def IsRegularValue (f : E → F) (y : F) : Prop :=
  ∀ x, f x = y → Surjective (fderiv ℝ f x)

theorem isRegularValueOn_iff_not_mem_image (f : E → F) (U : Set E) (y : F) :
    IsRegularValueOn f U y ↔ y ∉ f '' criticalSetOn f U := by
  refine ⟨fun h ⟨x, ⟨hxU, hc⟩, hfx⟩ => hc (h x hxU hfx), fun hy x hxU hfx => ?_⟩
  by_contra hns; exact hy ⟨x, ⟨hxU, hns⟩, hfx⟩

theorem isRegularValue_iff_not_mem_image (f : E → F) (y : F) :
    IsRegularValue f y ↔ y ∉ f '' criticalSet f := by
  simpa [IsRegularValue, IsRegularValueOn, criticalSet, criticalSetOn] using
    isRegularValueOn_iff_not_mem_image f Set.univ y

end Defs

/-! ### 2. Linear-algebra, calculus, and local-diffeomorphism helpers -/

namespace SardInternal

lemma pi_eq_sum_single {m : ℕ} (v : Fin m → ℝ) :
    v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

lemma bijective_of_det_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : A.det ≠ 0) : Bijective A := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  have hL : u.inv.comp A.toLinearMap = LinearMap.id := by
    rw [← hu]; exact u.inv_val
  have hR : A.toLinearMap.comp u.inv = LinearMap.id := by
    rw [← hu]; exact u.val_inv
  refine ⟨fun x y hxy => ?_, fun y => ⟨u.inv y, ?_⟩⟩
  · have hx := LinearMap.congr_fun hL x
    have hy := LinearMap.congr_fun hL y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy]; exact congrArg u.inv hxy
  · simpa [LinearMap.comp_apply] using LinearMap.congr_fun hR y

lemma det_ne_zero_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hinj : Injective A) : A.det ≠ 0 := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  have hu : IsUnit A.toLinearMap :=
    ⟨⟨A.toLinearMap, e.symm.toLinearMap,
      LinearMap.ext fun y => e.apply_symm_apply y,
      LinearMap.ext fun x => e.symm_apply_apply x⟩, rfl⟩
  exact ((LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mp hu).ne_zero

def cleOfInjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (hinj : Injective A) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv

def projCLM {m : ℕ} (k : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k

def insertZeroCLM {m : ℕ} (i : Fin (m + 1)) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Fin.insertNth (α := fun _ => ℝ) i 0
      map_add' := fun a b => by ext k; refine i.succAboveCases ?_ ?_ k <;> simp
      map_smul' := fun c a => by ext k; refine i.succAboveCases ?_ ?_ k <;> simp }

def insertAt {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (u : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Pi.single i t + insertZeroCLM i u

lemma insertAt_eq_insertNth {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (u : Fin m → ℝ) :
    insertAt i t u = Fin.insertNth (α := fun _ => ℝ) i t u := by
  ext k; refine i.succAboveCases ?_ ?_ k <;> simp [insertAt, insertZeroCLM]

lemma contDiff_insertAt {m : ℕ} (i : Fin (m + 1)) (t : ℝ) : ContDiff ℝ ∞ (insertAt i t) :=
  contDiff_const.add (insertZeroCLM i).contDiff

lemma hasFDerivAt_insertAt {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (insertAt i t) (insertZeroCLM i) u := by
  simpa [insertAt] using (hasFDerivAt_const (Pi.single i t) u).add (insertZeroCLM i).hasFDerivAt

lemma contDiffOn_iteratedFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (r : ℕ) : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ r f) U := by
  intro x hx
  have hle : (∞ : WithTop ℕ∞) + (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    norm_cast
  exact ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := ∞) hle).contDiffWithinAt

lemma norm_iteratedFDeriv_one_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z : E) :
    ‖iteratedFDeriv ℝ 1 f z‖ = ‖fderiv ℝ f z‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
    iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map]

lemma iteratedFDeriv_one_eq_zero_iff {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z : E) :
    iteratedFDeriv ℝ 1 f z = 0 ↔ fderiv ℝ f z = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_one_eq, norm_eq_zero]

/-- Smooth local inverse function theorem on an open target neighborhood. -/
theorem exists_smooth_localDiffeo {m : ℕ} {h : (Fin m → ℝ) → (Fin m → ℝ)}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) {a : Fin m → ℝ}
    (ha : a ∈ U) (hinj : Injective (fderiv ℝ h a)) :
    ∃ φ : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ),
      a ∈ φ.source ∧ φ.source ⊆ U ∧ (∀ x ∈ φ.source, φ x = h x) ∧
      ContDiffOn ℝ ∞ φ.symm φ.target := by
  let A := cleOfInjective (fderiv ℝ h a) hinj
  have hhAt := hh.contDiffAt (hU.mem_nhds ha)
  have hfderiv : HasFDerivAt h (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) a :=
    (hhAt.differentiableAt (by simp)).hasFDerivAt
  let ψ := hhAt.toOpenPartialHomeomorph h hfderiv (by simp)
  have hcont_det : ContinuousOn (fun x => (fderiv ℝ h x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hh.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn)
  let V : Set (Fin m → ℝ) := ψ.source ∩ (U ∩ {x | (fderiv ℝ h x).det ≠ 0})
  have hV_open : IsOpen V :=
    ψ.open_source.inter (hcont_det.isOpen_inter_preimage hU isOpen_ne)
  have haψ := hhAt.mem_toOpenPartialHomeomorph_source hfderiv (by simp)
  let φ := ψ.restrOpen V hV_open
  refine ⟨φ, ⟨haψ, haψ, ha, det_ne_zero_of_injective hinj⟩, fun x hx => hx.2.2.1,
    fun _ _ => rfl, fun y hy => ?_⟩
  have hxV : ψ.symm y ∈ V := hy.2
  have hinj_x : Injective (fderiv ℝ h (ψ.symm y)) := (bijective_of_det_ne_zero hxV.2.2).1
  let Ax := cleOfInjective (fderiv ℝ h (ψ.symm y)) hinj_x
  have hhx : ContDiffAt ℝ ∞ ψ (ψ.symm y) := hh.contDiffAt (hU.mem_nhds hxV.2.1)
  have hfd_x : HasFDerivAt (ψ : (Fin m → ℝ) → (Fin m → ℝ))
      (Ax : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ψ.symm y) :=
    (hhx.differentiableAt (by simp)).hasFDerivAt
  exact (ψ.contDiffAt_symm hy.1 hfd_x hhx).contDiffWithinAt

/-- Coordinate replacement `x ↦ Function.update x i (w x)`. -/
def coordReplace {m : ℕ} (i : Fin m) (w : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Fin m → ℝ :=
  Function.update x i (w x)

theorem contDiffOn_coordReplace {m : ℕ} (i : Fin m) {w : (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (coordReplace i w) U := by
  rw [contDiffOn_pi]; intro k
  by_cases hk : k = i
  · subst hk; simpa [coordReplace] using hw
  · have : (fun x : Fin m → ℝ => coordReplace i w x k) = projCLM k := by
      ext x; simp [coordReplace, projCLM, hk]
    rw [this]; exact (projCLM k).contDiff.contDiffOn

theorem coordReplace_fderiv_injective {m : ℕ} (i : Fin m) {w : (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) {a : Fin m → ℝ}
    (ha : a ∈ U) (hwi : fderiv ℝ w a (Pi.single i 1) ≠ 0) :
    Injective (fderiv ℝ (coordReplace i w) a) := by
  have hdh := ((contDiffOn_coordReplace i hw).contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  have hdw := (hw.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  intro v₁ v₂ heq
  suffices ∀ v, fderiv ℝ (coordReplace i w) a v = 0 → v = 0 from
    sub_eq_zero.mp (this _ (by rw [map_sub, heq, sub_self]))
  intro v hv
  have hko : ∀ k, k ≠ i → v k = 0 := fun k hk => by
    have hcomp : projCLM k ∘ coordReplace i w = projCLM k := by
      ext x; simp [projCLM, coordReplace, hk]
    have hd := ((projCLM k).hasFDerivAt.comp a hdh.hasFDerivAt).unique
      (by simpa [hcomp] using (projCLM k).hasFDerivAt)
    simpa [projCLM, hv] using (congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L v) hd).symm
  have hvs : v = v i • Pi.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hko k hk, hk]
  have hci : projCLM i ∘ coordReplace i w = w := by ext x; simp [projCLM, coordReplace]
  have hdi := ((projCLM i).hasFDerivAt.comp a hdh.hasFDerivAt).unique
    (by simpa [hci] using hdw.hasFDerivAt)
  have hvi0 := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L v) hdi
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at hvi0
  rw [hvs, map_smul, smul_eq_mul] at hvi0
  rw [hvs, (mul_eq_zero.mp hvi0.symm).resolve_right hwi, zero_smul]

/-- The critical set of a `C^∞` map on an open set `U` intersects every compact `K ⊆ U` in a
compact set. -/
theorem isCompact_criticalSetOn_inter {m n : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {U K : Set (Fin m → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K)
    (hKU : K ⊆ U) : IsCompact (criticalSetOn f U ∩ K) := by
  have hfd := (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn
  have hopen : IsOpen {x ∈ U | Surjective (fderiv ℝ f x)} := by
    have heq : {x ∈ U | Surjective (fderiv ℝ f x)} =
        ⋃ B : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ), U ∩ {x | ((fderiv ℝ f x).comp B).det ≠ 0} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨hxU, hs⟩ => ?_, fun ⟨B, hxU, hd⟩ =>
        ⟨hxU, fun y => let ⟨v, hv⟩ := (bijective_of_det_ne_zero hd).2 y; ⟨B v, hv⟩⟩⟩
      obtain ⟨B, hB⟩ := (fderiv ℝ f x).toLinearMap.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr hs)
      refine ⟨B.toContinuousLinearMap, hxU, ?_⟩
      change ((fderiv ℝ f x).toLinearMap.comp B).det ≠ 0
      rw [hB, LinearMap.det_id]
      exact one_ne_zero
    rw [heq]; refine isOpen_iUnion fun B => ?_
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin m → ℝ) (Fin n → ℝ)).flip B).continuous.comp_continuousOn
        hfd)).isOpen_inter_preimage hU isOpen_ne
  have hdiff : criticalSetOn f U ∩ K = K \ {x ∈ U | Surjective (fderiv ℝ f x)} := by
    ext x; simp only [criticalSetOn, mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun ⟨⟨_, hns⟩, hxK⟩ => ⟨hxK, fun h => hns h.2⟩,
      fun ⟨hxK, hnr⟩ => ⟨⟨hKU hxK, fun hs => hnr ⟨hKU hxK, hs⟩⟩, hxK⟩⟩
  rw [hdiff]; exact hK.diff hopen

/-- Countable local-to-global nullity lemma on `Fin m → ℝ`. -/
theorem measure_image_eq_zero_of_local {m n : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin m → ℝ)}
    (hloc : ∀ x ∈ S, ∃ V : Set (Fin m → ℝ), IsOpen V ∧ x ∈ V ∧ volume (f '' (S ∩ V)) = 0) :
    volume (f '' S) = 0 := by
  choose V hVo hxV hVn using fun x : S => hloc x.1 x.2
  obtain ⟨t, htc, hte⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x) := fun y hy => by
    have hyU : y ∈ ⋃ x : S, V x := mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    rw [← hte] at hyU
    rcases mem_iUnion₂.mp hyU with ⟨x, hxt, hyV⟩
    exact mem_biUnion hxt ⟨hy, hyV⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_iUnion₂]
  exact (measure_biUnion_null_iff htc).mpr fun x _ => hVn x

/-! ### 3. High-order critical points `C_m` via Taylor remainder bounds -/

def higherCritSet {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (k : ℕ) : Set (Fin m → ℝ) :=
  {x ∈ U | ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}

/-- Inductive Taylor remainder bound when all derivatives of order `1, …, k` vanish at `x`. -/
theorem norm_sub_le_of_iteratedFDeriv_eq_zero :
    ∀ (k : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F} {U I : Set E}, IsOpen U → Convex ℝ I → I ⊆ U →
      ContDiffOn ℝ ∞ f U → ∀ {x : E}, x ∈ I →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ z ∈ I, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M) →
      ∀ {y : E}, y ∈ I → ‖f y - f x‖ ≤ M * ‖y - x‖ ^ (k + 1)
  | 0, E, F, _, _, _, _, f, U, I, hU, hIc, hIU, hf, x, hxI, _, M, _, hb, y, hyI => by
      have hd : ∀ z ∈ I, DifferentiableAt ℝ f z := fun z hz =>
        (hf.contDiffAt (hU.mem_nhds (hIU hz))).differentiableAt (by simp)
      have hb' : ∀ z ∈ I, ‖fderiv ℝ f z‖ ≤ M := fun z hz => by
        rw [← norm_iteratedFDeriv_one_eq]; exact hb z hz
      simpa [pow_one] using hIc.norm_image_sub_le_of_norm_fderiv_le hd hb' hxI hyI
  | k + 1, E, F, _, _, _, _, f, U, I, hU, hIc, hIU, hf, x, hxI, hvan, M, hM, hb, y, hyI => by
      have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen (m := ∞) hU (by simp)
      have hvan' : ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j (fderiv ℝ f) x = 0 := fun j hj1 hjk => by
        have hval := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := j) (x := x)
        rw [hvan (j + 1) (by omega) (by omega)] at hval
        exact (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.injective
          (hval.symm.trans (LinearIsometryEquiv.map_zero _).symm)
      have hb' : ∀ z ∈ I, ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ f) z‖ ≤ M := fun z hz => by
        have hval := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := k + 1) (x := z)
        have hn : ‖iteratedFDeriv ℝ (k + 2) f z‖ = ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ f) z‖ := by
          rw [hval, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [← hn]; exact hb z hz
      have hfx0 : fderiv ℝ f x = 0 :=
        (iteratedFDeriv_one_eq_zero_iff f x).mp (hvan 1 le_rfl (by omega))
      have hseg := hIc.segment_subset hxI hyI
      have hd : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z := fun z hz =>
        (hf.contDiffAt (hU.mem_nhds (hIU (hseg hz)))).differentiableAt (by simp)
      have hsb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ M * ‖y - x‖ ^ (k + 1) := by
        intro z hz
        have hIH := norm_sub_le_of_iteratedFDeriv_eq_zero k hU hIc hIU hf' hxI hvan' hM hb' (hseg hz)
        rw [hfx0, sub_zero] at hIH
        rcases hz with ⟨a, b, ha, hb0, hab, rfl⟩
        have hzx : a • x + b • y - x = b • (y - x) := by
          have : x = (a + b) • x := by rw [hab, one_smul]
          conv_lhs => rhs; rw [this]
          rw [add_smul, smul_sub]; abel
        have hnz : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
          rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        exact hIH.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hnz (k + 1)) hM)
      simpa [pow_succ, mul_assoc] using (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        hd hsb (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- For `n ≥ 1`, the image of `higherCritSet f U m` has `n`-dimensional Lebesgue measure zero. -/
theorem measure_image_higherCritSet_eq_zero {m n : ℕ} (hn : 1 ≤ n)
    {f : (Fin m → ℝ) → (Fin n → ℝ)} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : volume (f '' higherCritSet f U m) = 0 := by
  refine measure_image_eq_zero_of_local fun x hx => ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx.1
  let L : ℝ := r / 2
  have hL_pos : 0 < L := half_pos hr_pos
  let cube : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Set.Icc (x i - L / 2) (x i + L / 2)
  have hcube_sub : cube ⊆ U := fun z hz => hr_sub <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro i
    have hi : x i - L / 2 ≤ z i ∧ z i ≤ x i + L / 2 := hz i (mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by dsimp only [L] at hi; linarith, by dsimp only [L] at hi; linarith⟩
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hcube_conv : Convex ℝ cube := convex_pi fun _ _ => convex_Icc _ _
  have hcont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (m + 1) f z‖) cube :=
    ((contDiffOn_iteratedFDeriv hU hf (m + 1)).continuousOn.norm).mono hcube_sub
  obtain ⟨M₀, hM₀⟩ := hcube_compact.exists_bound_of_continuousOn hcont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ z ∈ cube, ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤ M := fun z hz =>
    (le_abs_self _).trans ((hM₀ z hz).trans (le_max_left _ _))
  refine ⟨Metric.ball x (L / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hL_pos), ?_⟩
  have hV_sub : Metric.ball x (L / 2) ⊆ cube := fun z hz i _ => by
    have hi := (dist_pi_lt_iff (half_pos hL_pos)).mp (Metric.mem_ball.mp hz) i
    rw [Real.dist_eq, abs_lt] at hi; exact ⟨by linarith, by linarith⟩
  refine measure_mono_null (image_mono (inter_subset_inter_right _ hV_sub)) ?_
  have hle_N : ∀ N : ℕ, 1 ≤ N →
      volume (f '' (higherCritSet f U m ∩ cube)) ≤
        ENNReal.ofReal ((2 * M * L ^ (m + 1)) ^ n) * ((N : ℝ≥0∞)⁻¹) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let subcube (q : Fin m → Fin N) : Set (Fin m → ℝ) :=
      Set.pi Set.univ fun i =>
        Set.Icc (x i - L / 2 + (q i : ℝ) * L / N) (x i - L / 2 + ((q i : ℝ) + 1) * L / N)
    have hcover : cube ⊆ ⋃ q : Fin m → Fin N, subcube q := fun z hz => by
      have hex : ∀ i : Fin m, ∃ q : Fin N, z i ∈ Set.Icc (x i - L / 2 + (q : ℝ) * L / N)
          (x i - L / 2 + ((q : ℝ) + 1) * L / N) := fun i => by
        have hi : x i - L / 2 ≤ z i ∧ z i ≤ x i + L / 2 := hz i (mem_univ i)
        let t : ℝ := (z i - (x i - L / 2)) * N / L
        have ht0 : 0 ≤ t := by positivity [sub_nonneg.mpr hi.1]
        have ht_eq : t * L = (z i - (x i - L / 2)) * N := div_mul_cancel₀ _ hL_pos.ne'
        have htN : t ≤ N := (div_le_iff₀ hL_pos).mpr
          (by nlinarith [show z i - (x i - L / 2) ≤ L by linarith])
        let k : ℕ := min (Nat.floor t) (N - 1)
        refine ⟨⟨k, by omega⟩, ?_, ?_⟩
        · have hk_le : (k : ℝ) ≤ t :=
            (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le ht0)
          have := mul_le_mul_of_nonneg_right hk_le hL_pos.le
          have h2 : (k : ℝ) * L / N ≤ z i - (x i - L / 2) := (div_le_iff₀ hN_pos).mpr (by linarith)
          linarith
        · have htk : t ≤ (k : ℝ) + 1 := by
            by_cases hfl : Nat.floor t ≤ N - 1
            · rw [show k = Nat.floor t from min_eq_left hfl]; exact (Nat.lt_floor_add_one t).le
            · rw [show k = N - 1 from min_eq_right (by omega), Nat.cast_sub hN, Nat.cast_one]
              linarith
          have := mul_le_mul_of_nonneg_right htk hL_pos.le
          have h2 : z i - (x i - L / 2) ≤ ((k : ℝ) + 1) * L / N :=
            (le_div_iff₀ hN_pos).mpr (by linarith)
          linarith
      choose q hq using hex
      exact mem_iUnion.mpr ⟨q, fun i _ => hq i⟩
    have hsub_vol : ∀ q : Fin m → Fin N,
        volume (f '' (higherCritSet f U m ∩ cube ∩ subcube q)) ≤
          ENNReal.ofReal ((2 * (M * (L / N) ^ (m + 1))) ^ n) := fun q => by
      rcases eq_empty_or_nonempty (higherCritSet f U m ∩ cube ∩ subcube q) with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · have himg_sub : f '' (higherCritSet f U m ∩ cube ∩ subcube q) ⊆
            Metric.closedBall (f x₀) (M * (L / N) ^ (m + 1)) := by
          rintro _ ⟨y, ⟨⟨_, hyC⟩, hyQ⟩, rfl⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hdist : ‖y - x₀‖ ≤ L / N := by
            rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
            have hyi : x i - L / 2 + (q i : ℝ) * L / N ≤ y i ∧
                y i ≤ x i - L / 2 + ((q i : ℝ) + 1) * L / N := hyQ i (mem_univ i)
            have hxi : x i - L / 2 + (q i : ℝ) * L / N ≤ x₀ i ∧
                x₀ i ≤ x i - L / 2 + ((q i : ℝ) + 1) * L / N := hx₀.2 i (mem_univ i)
            have hstep : ((q i : ℝ) + 1) * L / N - (q i : ℝ) * L / N = L / N := by ring
            change |y i - x₀ i| ≤ L / N; rw [abs_le]
            exact ⟨by linarith, by linarith⟩
          exact (norm_sub_le_of_iteratedFDeriv_eq_zero m hU hcube_conv hcube_sub hf
            hx₀.1.2 hx₀.1.1.2 hM hbound hyC).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist (m + 1)) hM)
        calc volume (f '' (higherCritSet f U m ∩ cube ∩ subcube q))
            ≤ volume (Metric.closedBall (f x₀) (M * (L / N) ^ (m + 1))) := measure_mono himg_sub
          _ = ENNReal.ofReal ((2 * (M * (L / N) ^ (m + 1))) ^ n) := by
                rw [Real.volume_pi_closedBall _ (by positivity)]
                simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * (M * (L / N) ^ (m + 1)))]
    have hsplit : higherCritSet f U m ∩ cube ⊆
        ⋃ q ∈ (Finset.univ : Finset (Fin m → Fin N)), higherCritSet f U m ∩ cube ∩ subcube q :=
      fun z hz => let ⟨q, hq⟩ := mem_iUnion.mp (hcover hz.2); mem_biUnion (Finset.mem_univ q) ⟨hz, hq⟩
    calc volume (f '' (higherCritSet f U m ∩ cube))
        ≤ volume (⋃ q ∈ (Finset.univ : Finset (Fin m → Fin N)),
            f '' (higherCritSet f U m ∩ cube ∩ subcube q)) := by
          rw [← image_iUnion₂]; exact measure_mono (image_mono hsplit)
      _ ≤ ∑ q : Fin m → Fin N, volume (f '' (higherCritSet f U m ∩ cube ∩ subcube q)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _q : Fin m → Fin N, ENNReal.ofReal ((2 * (M * (L / N) ^ (m + 1))) ^ n) :=
          Finset.sum_le_sum fun q _ => hsub_vol q
      _ = ((N ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * (M * (L / N) ^ (m + 1))) ^ n) := by
          simp [Finset.sum_const, Fintype.card_pi, Finset.prod_const]
      _ ≤ ENNReal.ofReal ((2 * M * L ^ (m + 1)) ^ n) * ((N : ℝ≥0∞)⁻¹) := by
          have hpow : (2 * (M * (L / N) ^ (m + 1))) ^ n =
              (2 * M * L ^ (m + 1)) ^ n * ((N : ℝ) ^ (n * (m + 1)))⁻¹ := by
            rw [div_pow, mul_div_assoc', mul_div_assoc', div_pow, ← pow_mul, mul_comm (m + 1),
              div_eq_mul_inv, mul_assoc]
          rw [hpow, ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            mul_comm ((N ^ m : ℕ) : ℝ≥0∞), mul_assoc]
          gcongr
          have hcast : ((N ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) ^ m) := by
            rw [Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
          have hinvN : ((N : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((N : ℝ)⁻¹) := by
            rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
          rw [hcast, ← ENNReal.ofReal_mul (by positivity), hinvN]
          apply ENNReal.ofReal_le_ofReal
          have hexp : m + 1 ≤ n * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (by omega)
          have h1 : (N : ℝ) ^ (m + 1) ≤ (N : ℝ) ^ (n * (m + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hN) hexp
          have h2 : (N : ℝ) ^ m * ((N : ℝ) ^ (n * (m + 1)))⁻¹ ≤
              (N : ℝ) ^ m * ((N : ℝ) ^ (m + 1))⁻¹ := by gcongr
          refine h2.trans_eq ?_
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne'), one_mul]
  rw [← nonpos_iff_eq_zero]
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ≥0∞)⁻¹)) atTop (𝓝 0) := by
    simpa [ENNReal.inv_top] using tendsto_inv_iff.mpr ENNReal.tendsto_nat_nhds_top
  exact ge_of_tendsto (by simpa using ENNReal.Tendsto.const_mul hinv (Or.inr ENNReal.ofReal_ne_top))
    (eventually_atTop.mpr ⟨1, hle_N⟩)

end SardInternal

end SymmetryPhysics.Topology.GeometricBordism.Transversality
