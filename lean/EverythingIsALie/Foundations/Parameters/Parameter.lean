/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# What is a parameter?

Counting parameters on the *input side* of a theory (fields, couplings, VEVs, discrete labels,
or hand-entered counts) is not invariant: input counts change under field redefinitions, include
directions no measurement can see, and allow an arbitrary map to hide parameters inside the
choice of map itself.

This file defines the number of parameters on the *output side*: it is a property of the set
`S ⊆ ℝⁿ` of observable outcomes a theory allows, not of how the theory is written.

* `SweptBy S r`: `S` is covered by countably many differentiable images of subsets of `ℝʳ`.
* `paramDim S`: the least such `r`.
* `params f := paramDim (range f)` for a theory `f : α → ℝⁿ` with **any** input type `α`
  (continuous couplings, discrete choices, functions, anything).
* `predictions f := n - params f`.

Main results:

* `volume_eq_zero_of_paramDim_lt` (**a prediction is a measure-zero outcome set**): if
  `paramDim S < n` then `S` has Lebesgue measure zero, so data drawn from any continuous
  distribution land outside `S` with probability one, and agreement is real evidence.
  Conversely `paramDim_eq_of_volume_ne_zero`: a theory whose outcome set has positive volume
  has `n` parameters and predicts nothing.
* `params_comp_surjective`: input coordinates are irrelevant (any surjective reparametrization).
* `paramDim_image_le`, `paramDim_image_eq_of_inverse`: invariant under smooth changes of
  observable coordinates (e.g. `θ` versus `sin²θ`).
* `finrank_range_le_paramDim` (**rank lower bound**): the rank of the Jacobian at any point of
  strict differentiability bounds `paramDim` from below. Hence the local codimension
  `#obs − rank J` is an **upper** bound on predictions (`predictions_le_jacobianPredCount`),
  and an explicit factorization (`params_le_of_factor`) is what gives a **lower** bound.
* `params_le_of_factor`: if every observable depends on the inputs only through `r` numbers
  via a differentiable read-out, the theory has at most `r` parameters, however many inputs.
* Oracles and menus: `paramDim_singleton` (a constant fixed in advance has 0 parameters),
  `params_id` (the family of all constants has `n`), `paramDim_iUnion_le` (a countable menu
  of models costs no extra parameters in this exact, measure-zero sense).
* `paramDim_le_of_regular_zeros` / `predictions_ge_of_regular_zeros` (**a prediction is a
  relation**): if every allowed outcome satisfies `k` smooth equations with independent
  derivatives, the theory has at most `n − k` parameters, i.e. at least `k` predictions
  (implicit function theorem plus a countable subcover). This is the intended route to lower
  bounds on predictions for physical observables without diagonalizing anything.
* Worked example: one-loop single-scale gauge unification has 3 inputs written down (one of
  them unobservable) but exactly 2 parameters and exactly 1 prediction (`gutHidden_params`,
  `gutHidden_predictions`).
-/

open MeasureTheory Set Filter Topology

namespace EverythingIsALie.Foundations.Parameters
/-- Observable space: `n` real-valued observables. -/
abbrev Obs (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}

/-! ## 1. Definitions -/

/-- `S` can be swept out by `r` real numbers: it is covered by countably many images of
subsets of `ℝʳ` under maps that are differentiable on those subsets. -/
def SweptBy (S : Set (Obs n)) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (s : ι → Set (Fin r → ℝ)) (g : ι → (Fin r → ℝ) → Obs n),
    (∀ i, DifferentiableOn ℝ (g i) (s i)) ∧ S ⊆ ⋃ i, g i '' s i

theorem sweptBy_self (S : Set (Obs n)) : SweptBy S n :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => id, fun _ => differentiableOn_id,
    fun x hx => mem_iUnion.2 ⟨(), x, hx, rfl⟩⟩

/-- **The parameter dimension of an outcome set**: the least number of real numbers that
sweep it out differentiably. -/
noncomputable def paramDim (S : Set (Obs n)) : ℕ := sInf {r | SweptBy S r}

/-- **Number of parameters of a theory** with an arbitrary input type: the parameter dimension
of the set of outcomes it can produce. -/
noncomputable def params {α : Type*} (f : α → Obs n) : ℕ := paramDim (range f)

/-- **Number of predictions**: the codimension of the outcome set. -/
noncomputable def predictions {α : Type*} (f : α → Obs n) : ℕ := n - params f

theorem paramDim_spec (S : Set (Obs n)) : SweptBy S (paramDim S) :=
  show sInf {r | SweptBy S r} ∈ {r | SweptBy S r} from Nat.sInf_mem ⟨n, sweptBy_self S⟩

theorem paramDim_le_of_sweptBy {S : Set (Obs n)} {r : ℕ} (h : SweptBy S r) : paramDim S ≤ r :=
  Nat.sInf_le h

theorem paramDim_le (S : Set (Obs n)) : paramDim S ≤ n :=
  paramDim_le_of_sweptBy (sweptBy_self S)

/-! ## 2. Padding and truncation between `ℝʳ` and `ℝᵏ` -/

/-- Keep the first `r` coordinates. -/
noncomputable def trunc {r k : ℕ} (h : r ≤ k) : (Fin k → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castLE h i)

/-- Extend by zeros. -/
def pad {r k : ℕ} (x : Fin r → ℝ) : Fin k → ℝ :=
  fun j => if hj : (j : ℕ) < r then x ⟨j, hj⟩ else 0

theorem trunc_pad {r k : ℕ} (h : r ≤ k) (x : Fin r → ℝ) : trunc h (pad x) = x := by
  funext i
  simp [trunc, pad, i.isLt]

theorem SweptBy.mono_dim {S : Set (Obs n)} {r k : ℕ} (hS : SweptBy S r) (h : r ≤ k) :
    SweptBy S k := by
  obtain ⟨ι, hι, s, g, hg, hcov⟩ := hS
  refine ⟨ι, hι, fun i => trunc h ⁻¹' s i, fun i => g i ∘ trunc h, fun i => ?_, ?_⟩
  · exact (hg i).comp (trunc h).differentiableOn (mapsTo_preimage _ _)
  · intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hcov hy)
    refine mem_iUnion.2 ⟨i, pad x, ?_, ?_⟩
    · show trunc h (pad x) ∈ s i
      rw [trunc_pad]; exact hx
    · simp [trunc_pad]

theorem SweptBy.mono {S T : Set (Obs n)} {r : ℕ} (hT : SweptBy T r) (hST : S ⊆ T) :
    SweptBy S r := by
  obtain ⟨ι, hι, s, g, hg, hcov⟩ := hT
  exact ⟨ι, hι, s, g, hg, hST.trans hcov⟩

/-! ## 3. Predictions are measure-zero outcome sets (Sard in fixed dimension) -/

/-- The core lemma: a differentiable image of a subset of `ℝʳ` in `ℝⁿ` with `r < n` is
Lebesgue-null. Proof: pad the source to `ℝⁿ`; the padded map has a non-injective derivative,
hence zero Jacobian determinant, and Mathlib's Sard lemma in fixed dimension applies. -/
theorem volume_image_eq_zero_of_lt {r : ℕ} (hr : r < n) {g : (Fin r → ℝ) → Obs n}
    {s : Set (Fin r → ℝ)} (hg : DifferentiableOn ℝ g s) : volume (g '' s) = 0 := by
  have hle : r ≤ n := hr.le
  set T := trunc hle
  have hsub : g '' s ⊆ (g ∘ T) '' (T ⁻¹' s) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨pad x, ?_, ?_⟩
    · show T (pad x) ∈ s
      rw [trunc_pad]; exact hx
    · simp [T, trunc_pad]
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun y => (fderivWithin ℝ g s (T y)).comp T) (fun y hy => ?_) (fun y _ => ?_)
  · exact ((hg (T y) hy).hasFDerivWithinAt).comp y T.hasFDerivWithinAt (mapsTo_preimage _ _)
  · -- the composite kills the basis vector `e_r`, so it is not injective
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have hv : (Pi.single (⟨r, hr⟩ : Fin n) (1 : ℝ) : Obs n) ∈
        LinearMap.ker (((fderivWithin ℝ g s (T y)).comp T : Obs n →L[ℝ] Obs n) :
          Obs n →ₗ[ℝ] Obs n) := by
      have hT0 : T (Pi.single (⟨r, hr⟩ : Fin n) (1 : ℝ)) = 0 := by
        funext i
        have hne : (Fin.castLE hle i) ≠ (⟨r, hr⟩ : Fin n) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [T, trunc, hne]
      simp [LinearMap.mem_ker, hT0]
    rw [hbot, Submodule.mem_bot] at hv
    have := congrFun hv ⟨r, hr⟩
    simp at this

theorem volume_eq_zero_of_sweptBy {S : Set (Obs n)} {r : ℕ} (hr : r < n) (h : SweptBy S r) :
    volume S = 0 := by
  obtain ⟨ι, hι, s, g, hg, hcov⟩ := h
  exact measure_mono_null hcov (measure_iUnion_null fun i => volume_image_eq_zero_of_lt hr (hg i))

/-- **Prediction theorem.** Fewer parameters than observables ⇒ the outcome set is
Lebesgue-null: generic data are excluded, so agreement with data is non-trivial evidence. -/
theorem volume_eq_zero_of_paramDim_lt {S : Set (Obs n)} (h : paramDim S < n) : volume S = 0 :=
  volume_eq_zero_of_sweptBy h (paramDim_spec S)

/-- **Accommodation theorem.** An outcome set of positive volume needs all `n` parameters:
such a theory predicts nothing. -/
theorem paramDim_eq_of_volume_ne_zero {S : Set (Obs n)} (h : volume S ≠ 0) : paramDim S = n :=
  le_antisymm (paramDim_le S) (not_lt.1 fun hlt => h (volume_eq_zero_of_paramDim_lt hlt))

theorem paramDim_eq_of_mem_nhds {S : Set (Obs n)} {y : Obs n} (h : S ∈ 𝓝 y) :
    paramDim S = n :=
  paramDim_eq_of_volume_ne_zero (Measure.measure_pos_of_mem_nhds (μ := volume) h).ne'

theorem paramDim_univ : paramDim (univ : Set (Obs n)) = n :=
  paramDim_eq_of_mem_nhds (y := 0) univ_mem

/-- A theory with at least one prediction has a Lebesgue-null outcome set. -/
theorem volume_range_eq_zero_of_predictions_pos {α : Type*} {f : α → Obs n}
    (h : 0 < predictions f) : volume (range f) = 0 :=
  volume_eq_zero_of_paramDim_lt (by unfold predictions params at h; omega)

/-! ## 4. Invariance -/

theorem paramDim_mono {S T : Set (Obs n)} (hST : S ⊆ T) : paramDim S ≤ paramDim T :=
  paramDim_le_of_sweptBy ((paramDim_spec T).mono hST)

/-- **Input coordinates are irrelevant.** Any surjective reparametrization of the inputs
(field redefinitions, basis changes, adding or removing redundant labels) leaves the
parameter count unchanged. -/
theorem params_comp_surjective {α β : Type*} (f : α → Obs n) {φ : β → α}
    (hφ : Function.Surjective φ) : params (f ∘ φ) = params f := by
  unfold params; rw [range_comp, hφ.range_eq, image_univ]

/-- Composing with any map of inputs can only lose parameters. -/
theorem params_comp_le {α β : Type*} (f : α → Obs n) (φ : β → α) :
    params (f ∘ φ) ≤ params f :=
  paramDim_mono (range_comp_subset_range φ f)

/-- A differentiable change of observables cannot create parameters. -/
theorem paramDim_image_le (S : Set (Obs n)) {ψ : Obs n → Obs m} (hψ : Differentiable ℝ ψ) :
    paramDim (ψ '' S) ≤ paramDim S := by
  obtain ⟨ι, hι, s, g, hg, hcov⟩ := paramDim_spec S
  refine paramDim_le_of_sweptBy ⟨ι, hι, s, fun i => ψ ∘ g i,
    fun i => hψ.comp_differentiableOn (hg i), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hcov hy)
  exact mem_iUnion.2 ⟨i, x, hx, rfl⟩

/-- **Observable coordinates are irrelevant.** Invariance under a differentiable change of
observables with a differentiable inverse (for example `θ ↦ sin²θ` on a range where it is
invertible, `α ↦ α⁻¹`, or a choice of mass basis). -/
theorem paramDim_image_eq_of_inverse (S : Set (Obs n)) {ψ : Obs n → Obs m} {χ : Obs m → Obs n}
    (hψ : Differentiable ℝ ψ) (hχ : Differentiable ℝ χ) (hχψ : ∀ y ∈ S, χ (ψ y) = y) :
    paramDim (ψ '' S) = paramDim S := by
  refine le_antisymm (paramDim_image_le S hψ) ?_
  have : χ '' (ψ '' S) = S := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [hχψ z hz]; exact hz
    · intro hy; exact ⟨ψ y, ⟨y, hy, rfl⟩, hχψ y hy⟩
  calc paramDim S = paramDim (χ '' (ψ '' S)) := by rw [this]
    _ ≤ paramDim (ψ '' S) := paramDim_image_le _ hχ

/-- **Factorization bound.** If every observable depends on the inputs only through `r` real
numbers, via a differentiable read-out `g`, the theory has at most `r` parameters, no matter
how many inputs it is written with (`h` is completely arbitrary). This is how a lower bound on
predictions is proved. -/
theorem params_le_of_factor {α : Type*} {r : ℕ} (g : (Fin r → ℝ) → Obs n)
    (hg : Differentiable ℝ g) (h : α → (Fin r → ℝ)) : params (g ∘ h) ≤ r := by
  refine le_trans (params_comp_le g h) (paramDim_le_of_sweptBy ?_)
  refine ⟨Unit, inferInstance, fun _ => univ, fun _ => g, fun _ => hg.differentiableOn, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact mem_iUnion.2 ⟨(), x, mem_univ x, rfl⟩

theorem params_le_input_dim {p : ℕ} (f : (Fin p → ℝ) → Obs n) (hf : Differentiable ℝ f) :
    params f ≤ p :=
  params_le_of_factor f hf id

theorem predictions_ge_of_factor {α : Type*} {r : ℕ} (g : (Fin r → ℝ) → Obs n)
    (hg : Differentiable ℝ g) (h : α → (Fin r → ℝ)) : n - r ≤ predictions (g ∘ h) := by
  have := params_le_of_factor g hg h
  unfold predictions; omega

/-! ## 5. The Jacobian rank is a lower bound on parameters -/

/-- **Rank lower bound.** At any point where the theory is strictly differentiable, the rank of
its Jacobian is at most the number of parameters of the outcomes from any neighbourhood.
Proof: project onto the range of the Jacobian; the projected map is a submersion, so by the
inverse function theorem its image contains an open set, which has `paramDim = rank`. -/
theorem finrank_range_le_paramDim {p : ℕ} {f : (Fin p → ℝ) → Obs n}
    {f' : (Fin p → ℝ) →L[ℝ] Obs n} {x : Fin p → ℝ} {U : Set (Fin p → ℝ)}
    (hf : HasStrictFDerivAt f f' x) (hU : U ∈ 𝓝 x) :
    Module.finrank ℝ (LinearMap.range (f' : (Fin p → ℝ) →ₗ[ℝ] Obs n)) ≤ paramDim (f '' U) := by
  set V := LinearMap.range (f' : (Fin p → ℝ) →ₗ[ℝ] Obs n)
  set k := Module.finrank ℝ V
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  let e : V ≃ₗ[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ V).equivFun
  let π : Obs n →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ g)
  have hsurj : LinearMap.range ((π.comp f' : (Fin p → ℝ) →L[ℝ] (Fin k → ℝ)) :
      (Fin p → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨z, hz⟩ := (e.symm y).2
    refine ⟨z, ?_⟩
    have hgz : g (f' z) = e.symm y := by
      have := LinearMap.congr_fun hg (e.symm y)
      have hz' : f' z = (e.symm y : Obs n) := hz
      rw [hz']; simpa using this
    simp [π, hgz]
  have hmap := (π.hasStrictFDerivAt.comp x hf).map_nhds_eq_of_surj hsurj
  have hmem : (π ∘ f) '' U ∈ 𝓝 ((π ∘ f) x) := by
    have h1 : (fun y => π (f y)) '' U ∈ 𝓝 (π (f x)) := hmap ▸ image_mem_map hU
    exact h1
  have hk : paramDim ((π ∘ f) '' U) = k := paramDim_eq_of_mem_nhds hmem
  rw [← hk, image_comp]
  exact paramDim_image_le _ π.differentiable

/-- Consequently the local Jacobian codimension `#obs − rank J` at a point is an **upper**
bound on the number of predictions, never a lower bound. -/
theorem predictions_le_jacobianPredCount {p : ℕ} {f : (Fin p → ℝ) → Obs n}
    {f' : (Fin p → ℝ) →L[ℝ] Obs n} {x : Fin p → ℝ} (hf : HasStrictFDerivAt f f' x) :
    predictions f ≤ n - Module.finrank ℝ (LinearMap.range (f' : (Fin p → ℝ) →ₗ[ℝ] Obs n)) := by
  have h := finrank_range_le_paramDim hf (univ_mem (f := 𝓝 x))
  rw [image_univ] at h
  unfold predictions params; omega

/-! ## 6. Oracles and menus -/

/-- A single outcome fixed in advance has zero parameters (and `n` predictions). -/
theorem paramDim_singleton (c : Obs n) : paramDim ({c} : Set (Obs n)) = 0 := by
  refine Nat.eq_zero_of_le_zero (paramDim_le_of_sweptBy ?_)
  refine ⟨Unit, inferInstance, fun _ => univ, fun _ _ => c, fun _ => differentiableOn_const c, ?_⟩
  intro y hy
  rw [mem_singleton_iff.1 hy]
  exact mem_iUnion.2 ⟨(), 0, mem_univ _, rfl⟩

/-- Choosing the constant after seeing the data corresponds to the identity family `c ↦ c`,
which has all `n` parameters and zero predictions. Allowing an arbitrary map hides parameters
inside the choice of map, sweeping out all of `Obs n`. -/
theorem params_id : params (fun c : Obs n => c) = n := by
  unfold params; rw [range_id']; exact paramDim_univ

theorem predictions_id : predictions (fun c : Obs n => c) = 0 := by
  unfold predictions; rw [params_id]; simp

/-- **Countable menus are free (in the exact sense).** Choosing among countably many models,
each with at most `r` parameters, still gives at most `r` parameters. With finite measurement
precision, a menu of `N` models costs `log N` bits; that refinement is not formalized here. -/
theorem paramDim_iUnion_le {κ : Type} [Countable κ] (S : κ → Set (Obs n)) {r : ℕ}
    (h : ∀ k, paramDim (S k) ≤ r) : paramDim (⋃ k, S k) ≤ r := by
  have h' : ∀ k, SweptBy (S k) r := fun k => (paramDim_spec (S k)).mono_dim (h k)
  choose ι hι s g hg hcov using h'
  have : ∀ k, Countable (ι k) := hι
  refine paramDim_le_of_sweptBy ⟨Σ k, ι k, inferInstance, fun j => s j.1 j.2,
    fun j => g j.1 j.2, fun j => hg j.1 j.2, ?_⟩
  intro y hy
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov k hk)
  exact mem_iUnion.2 ⟨⟨k, i⟩, hi⟩

/-! ## 7. Worked example: one-loop single-scale gauge unification -/

/-- One-loop running with a single unification scale. Inputs: `x 0 = α_GUT⁻¹`,
`x 1 = ln(M_GUT/M_Z)/(2π)`, and `x 2` = a hidden-sector coupling that no low-energy observable
depends on. Outputs: `α_i⁻¹(M_Z) = α_GUT⁻¹ + b_i · ln(M_GUT/M_Z)/(2π)` for `i = 1, 2, 3`. -/
def gutHidden (b : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Obs 3 := fun i => x 0 + b i * x 1

/-- The same theory without the hidden input. -/
def gut (b : Fin 3 → ℝ) (x : Fin 2 → ℝ) : Obs 3 := fun i => x 0 + b i * x 1

theorem gut_differentiable (b : Fin 3 → ℝ) : Differentiable ℝ (gut b) := by
  let L : (Fin 2 → ℝ) →L[ℝ] Obs 3 := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj 0 + b i • ContinuousLinearMap.proj 1
  have : gut b = L := by funext x i; simp [L, gut]
  rw [this]; exact L.differentiable

/-- Drop the hidden coordinate. -/
def dropHidden (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]

theorem gutHidden_eq (b : Fin 3 → ℝ) : gutHidden b = gut b ∘ dropHidden := by
  funext x i; simp [gutHidden, gut, dropHidden]

theorem dropHidden_surjective : Function.Surjective dropHidden := by
  intro y
  refine ⟨![y 0, y 1, 0], ?_⟩
  funext j; fin_cases j <;> simp [dropHidden]

/-- Project onto the first two observables. -/
def first2 (y : Obs 3) : Obs 2 := ![y 0, y 1]

theorem first2_differentiable : Differentiable ℝ first2 := by
  have : first2 = fun y : Obs 3 => fun j : Fin 2 => y (Fin.castLE (by norm_num) j) := by
    funext y j; fin_cases j <;> rfl
  let L : Obs 3 →L[ℝ] Obs 2 := ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (Fin.castLE (by norm_num) j)
  have hL : (fun y : Obs 3 => fun j : Fin 2 => y (Fin.castLE (by norm_num) j)) = L := by
    funext y j; simp [L]
  rw [this, hL]; exact L.differentiable

theorem gut_params (b : Fin 3 → ℝ) (hb : b 0 ≠ b 1) : params (gut b) = 2 := by
  refine le_antisymm (params_le_input_dim _ (gut_differentiable b)) ?_
  have hsurj : first2 '' range (gut b) = univ := by
    refine eq_univ_of_forall fun a => ?_
    have hd : b 0 - b 1 ≠ 0 := sub_ne_zero.2 hb
    set t := (a 0 - a 1) / (b 0 - b 1)
    refine ⟨gut b ![a 0 - b 0 * t, t], ⟨_, rfl⟩, ?_⟩
    funext j; fin_cases j
    · simp [first2, gut]
    · have ht : (b 0 - b 1) * t = a 0 - a 1 := by simp only [t]; field_simp
      simp [first2, gut]
      linear_combination -ht
  calc 2 = paramDim (first2 '' range (gut b)) := by rw [hsurj, paramDim_univ]
    _ ≤ paramDim (range (gut b)) := paramDim_image_le _ first2_differentiable

/-- **Three inputs, two parameters**: the hidden coupling is not a parameter. -/
theorem gutHidden_params (b : Fin 3 → ℝ) (hb : b 0 ≠ b 1) : params (gutHidden b) = 2 := by
  rw [gutHidden_eq, params_comp_surjective _ dropHidden_surjective, gut_params b hb]

/-- **Exactly one prediction** (the familiar unification relation among the three couplings). -/
theorem gutHidden_predictions (b : Fin 3 → ℝ) (hb : b 0 ≠ b 1) :
    predictions (gutHidden b) = 1 := by
  unfold predictions; rw [gutHidden_params b hb]

/-- …and so its outcome set is Lebesgue-null: a random triple of couplings is excluded. -/
theorem gutHidden_volume_zero (b : Fin 3 → ℝ) (hb : b 0 ≠ b 1) :
    volume (range (gutHidden b)) = 0 :=
  volume_range_eq_zero_of_predictions_pos (by rw [gutHidden_predictions b hb]; norm_num)

/-! ## 8. Predictions are relations: the implicit-function bound -/

/-- Local step. Near a point `a` where the constraint map `F : ℝⁿ → ℝᵏ` is `C¹` with surjective
derivative, the level set `F = F a` is the image of an open set of `ℝⁿ⁻ᵏ` under a differentiable
map (implicit function theorem). -/
theorem exists_local_sweep_of_regular {k : ℕ} {F : Obs n → (Fin k → ℝ)} (hF : ContDiff ℝ 1 F)
    {a : Obs n} (ha : (fderiv ℝ F a).range = ⊤) :
    ∃ U ∈ 𝓝 a, ∃ (s : Set (Fin (n - k) → ℝ)) (g : (Fin (n - k) → ℝ) → Obs n),
      DifferentiableOn ℝ g s ∧ U ∩ F ⁻¹' {F a} ⊆ g '' s := by
  set f' := fderiv ℝ F a
  have hf : HasStrictFDerivAt F f' a := hF.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hker : f'.ker.ClosedComplemented := f'.ker_closedComplemented_of_finiteDimensional_range
  set D := hf.implicitFunctionDataOfComplemented F f' ha hker
  -- the implicit function through `a`, as a function on `ker f'`
  set ψ : f'.ker → Obs n := hf.implicitFunction F f' ha (F a)
  have hψD : ψ = fun y => D.implicitFunction.uncurry (F a, y) := rfl
  have hψ : ContDiffAt ℝ 1 ψ 0 := by
    have hl : ContDiffAt ℝ 1 D.leftFun D.pt := hF.contDiffAt
    have hr : ContDiffAt ℝ 1 D.rightFun D.pt := by
      show ContDiffAt ℝ 1 (fun x => Classical.choose hker (x - a)) a
      exact ((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hU := D.contDiffAt_implicitFunction hl hr one_ne_zero
    have hpt : D.prodFun D.pt = (F a, 0) := by
      show (F a, Classical.choose hker (a - a)) = (F a, 0)
      simp
    rw [hpt] at hU
    rw [hψD]
    exact hU.comp (0 : f'.ker) (contDiffAt_const.prodMk contDiffAt_id)
  -- `ψ` is differentiable on a neighbourhood `V` of `0`
  set V : Set f'.ker := {y | ContDiffAt ℝ 1 ψ y}
  have hV : V ∈ 𝓝 (0 : f'.ker) := hψ.eventually (by simp)
  have hψV : DifferentiableOn ℝ ψ V := fun y hy =>
    ((show ContDiffAt ℝ 1 ψ y from hy).differentiableAt one_ne_zero).differentiableWithinAt
  -- points of the level set near `a` are values of `ψ` on `V`
  set φ := hf.implicitToOpenPartialHomeomorph F f' ha
  have hφa : φ a = (F a, 0) := hf.implicitToOpenPartialHomeomorph_self ha
  have hsnd : ∀ᶠ x in 𝓝 a, (φ x).2 ∈ V := by
    have hc : ContinuousAt (fun x => (φ x).2) a :=
      continuousAt_snd.comp (φ.continuousAt (hf.mem_implicitToOpenPartialHomeomorph_source ha))
    have : V ∈ 𝓝 (φ a).2 := by rw [hφa]; exact hV
    exact hc.preimage_mem_nhds this
  have heq := hf.eq_implicitFunction ha
  -- transport `ker f'` to `ℝⁿ⁻ᵏ`
  have hdim : Module.finrank ℝ f'.ker = Module.finrank ℝ (Fin (n - k) → ℝ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f' : Obs n →ₗ[ℝ] (Fin k → ℝ))
    have h2 : Module.finrank ℝ (LinearMap.range (f' : Obs n →ₗ[ℝ] (Fin k → ℝ))) = k := by
      have : LinearMap.range (f' : Obs n →ₗ[ℝ] (Fin k → ℝ)) = ⊤ := ha
      rw [this, finrank_top]; simp
    simp only [Module.finrank_fin_fun] at h1 ⊢
    change Module.finrank ℝ (LinearMap.ker (f' : Obs n →ₗ[ℝ] (Fin k → ℝ))) = n - k
    omega
  let e : f'.ker ≃L[ℝ] (Fin (n - k) → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ hdim).toContinuousLinearEquiv
  refine ⟨{x | hf.implicitFunction F f' ha (F x) (φ x).2 = x} ∩ {x | (φ x).2 ∈ V}, inter_mem heq hsnd, e '' V, ψ ∘ e.symm,
    ?_, ?_⟩
  · refine hψV.comp e.symm.differentiableOn ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  · rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    refine ⟨e (φ x).2, ⟨(φ x).2, hx2, rfl⟩, ?_⟩
    have hFx : F x = F a := hx3
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have : hf.implicitFunction F f' ha (F x) (φ x).2 = x := hx1
    rw [hFx] at this
    exact this

/-- **A prediction is a relation among observables.** If every allowed outcome satisfies `k`
smooth equations `F = 0` whose derivatives are independent (surjective) at every allowed outcome,
the theory has at most `n − k` parameters. -/
theorem paramDim_le_of_regular_zeros {k : ℕ} (S : Set (Obs n)) {F : Obs n → (Fin k → ℝ)}
    (hF : ContDiff ℝ 1 F) (hS0 : ∀ y ∈ S, F y = 0)
    (hreg : ∀ y ∈ S, (fderiv ℝ F y).range = ⊤) : paramDim S ≤ n - k := by
  have hloc : ∀ a : S, ∃ U ∈ 𝓝 (a : Obs n), ∃ (s : Set (Fin (n - k) → ℝ))
      (g : (Fin (n - k) → ℝ) → Obs n), DifferentiableOn ℝ g s ∧ U ∩ F ⁻¹' {F a} ⊆ g '' s :=
    fun a => exists_local_sweep_of_regular hF (hreg a a.2)
  choose U hU s g hg hcov using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun a : S => interior (U a))
    (fun _ => isOpen_interior)
  have : Countable T := hTc.to_subtype
  refine paramDim_le_of_sweptBy ⟨T, this, fun i => s i.1, fun i => g i.1, fun i => hg i.1, ?_⟩
  intro y hy
  have hy' : y ∈ ⋃ a : S, interior (U a) :=
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hU ⟨y, hy⟩)⟩
  rw [← hTU] at hy'
  obtain ⟨a, haT, hya⟩ := mem_iUnion₂.1 hy'
  refine mem_iUnion.2 ⟨⟨a, haT⟩, hcov a ⟨interior_subset hya, ?_⟩⟩
  show F y = F a
  rw [hS0 y hy, hS0 a a.2]

/-- The same, for a theory: `k` independent relations among the observables give at least `k`
predictions. -/
theorem predictions_ge_of_regular_zeros {α : Type*} {k : ℕ} (hk : k ≤ n) (f : α → Obs n)
    {F : Obs n → (Fin k → ℝ)} (hF : ContDiff ℝ 1 F) (hS0 : ∀ x, F (f x) = 0)
    (hreg : ∀ x, (fderiv ℝ F (f x)).range = ⊤) : k ≤ predictions f := by
  have h := paramDim_le_of_regular_zeros (range f) hF (by rintro _ ⟨x, rfl⟩; exact hS0 x)
    (by rintro _ ⟨x, rfl⟩; exact hreg x)
  unfold predictions params; omega

/-- Example: the unification prediction is the linear relation
`(b₂ − b₃) y₁ + (b₃ − b₁) y₂ + (b₁ − b₂) y₃ = 0` among the three inverse couplings, and the
implicit-function bound recovers `1 ≤ predictions` from that relation alone. -/
noncomputable def gutRelation (b : Fin 3 → ℝ) : Obs 3 →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ =>
    (b 1 - b 2) • ContinuousLinearMap.proj 0 + (b 2 - b 0) • ContinuousLinearMap.proj 1 +
      (b 0 - b 1) • ContinuousLinearMap.proj 2

theorem gut_predictions_via_relation (b : Fin 3 → ℝ) (hb : b 0 ≠ b 1) :
    1 ≤ predictions (gut b) := by
  refine predictions_ge_of_regular_zeros (by norm_num) (gut b) (gutRelation b).contDiff
    (fun x => ?_) (fun x => ?_)
  · funext j; simp [gutRelation, gut]; ring
  · rw [(gutRelation b).fderiv]
    show LinearMap.range ((gutRelation b : Obs 3 →L[ℝ] (Fin 1 → ℝ)) : Obs 3 →ₗ[ℝ] (Fin 1 → ℝ)) = ⊤
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨![0, 0, c 0 / (b 0 - b 1)], ?_⟩
    have hd : b 0 - b 1 ≠ 0 := sub_ne_zero.2 hb
    funext j; fin_cases j
    simp [gutRelation]
    field_simp

end EverythingIsALie.Foundations.Parameters