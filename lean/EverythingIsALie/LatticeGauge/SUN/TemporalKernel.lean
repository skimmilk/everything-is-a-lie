/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4TransferKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# All-`N` `SU(N)` Temporal-Plaquette Kernel and Volume-Uniform `L²₀` Spectral Contraction

Constructs the single-link and `L`-link temporal-gauge Wilson transfer operators for compact
`SU(N)` with normalized Haar probability measure `suNHaarMeasure N` at spatial plaquette coupling
zero, and proves volume-uniform and `N`-uniform `L²₀` spectral contraction on all continuous
mean-zero observables:

1. **Single-Link `SU(N)` Temporal Kernel & Universal Doeblin Contraction:**
   `linkWeight N β`, `linkPartition N β`, `linkKernel N β`, and `linkTransfer N β` with
   `N`-independent bounds `exp (-2 β) ≤ linkKernel N β U V ≤ exp (2 β)` (`β ≥ 0`),
   self-adjointness, `L²` non-expansiveness, and universal Doeblin mean-zero `L²` contraction
   `∫ ‖T₁ f‖² ≤ (1 - exp (-2 β))² ∫ ‖f‖²`.
2. **Volume-Uniform and `N`-Uniform `L`-Link Contraction on All Mean-Zero Observables:**
   `transfer N L β` on `Config N L := Fin L → CompactSU N` with product Haar measure
   `haarProd N L`, proving by induction on `L` that
   `∫ ‖T^(L) F‖² ≤ (1 - exp (-2 β))² ∫ ‖F‖²` for every continuous mean-zero `F`, yielding
   iterated exponential decay with explicit volume-uniform and `N`-uniform mass-gap lower bound
   `universalMassGapLowerBound β = -log (1 - exp (-2 β)) > 0` for `β > 0`.
-/

namespace EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.Lie MeasureTheory

noncomputable section

/-! ### 0. Compact-Space Symmetric Probability-Kernel Engine -/

private lemma integrable_of_cont_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
private lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal
private lemma continuous_comp_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → Z} {g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f (g x)) := hf.comp hg
private lemma continuous_parametric_integral_compact {X Y E : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Y → E} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ y, F x y ∂μ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_norm.comp hF)).exists_bound_of_continuousOn continuousOn_id
  refine continuous_of_dominated (bound := fun _ : Y => C)
    (fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC ‖F x y‖ ⟨(x, y), Set.mem_univ _, rfl⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const))

private lemma integral_sq_le_of_nonneg_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r a : α → ℝ) (hr_nn : ∀ x, 0 ≤ r x) (hr_int : Integrable r μ)
    (hra_int : Integrable (fun x => r x * a x) μ) (hra2_int : Integrable (fun x => r x * (a x) ^ 2) μ)
    (hA : 0 < ∫ x, r x ∂μ) : (∫ x, r x * a x ∂μ) ^ 2 ≤ (∫ x, r x ∂μ) * ∫ x, r x * (a x) ^ 2 ∂μ := by
  set A := ∫ x, r x ∂μ; set B := ∫ x, r x * a x ∂μ; set C := ∫ x, r x * (a x) ^ 2 ∂μ
  have h1 : Integrable (fun x => A ^ 2 * (r x * (a x) ^ 2)) μ := hra2_int.const_mul _
  have h2 : Integrable (fun x => 2 * A * B * (r x * a x)) μ := hra_int.const_mul _
  have h3 : Integrable (fun x => B ^ 2 * r x) μ := hr_int.const_mul _
  have h12 : Integrable (fun x => A ^ 2 * (r x * (a x) ^ 2) - 2 * A * B * (r x * a x)) μ := h1.sub h2
  have hnn : 0 ≤ ∫ x, (A ^ 2 * (r x * (a x) ^ 2) - 2 * A * B * (r x * a x) + B ^ 2 * r x) ∂μ :=
    integral_nonneg fun x => by
      rw [show A ^ 2 * (r x * (a x) ^ 2) - 2 * A * B * (r x * a x) + B ^ 2 * r x = r x * (A * a x - B) ^ 2 by ring]
      exact mul_nonneg (hr_nn x) (sq_nonneg _)
  have heval : ∫ x, (A ^ 2 * (r x * (a x) ^ 2) - 2 * A * B * (r x * a x) + B ^ 2 * r x) ∂μ = A * (A * C - B ^ 2) := by
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  rw [heval] at hnn; linarith [nonneg_of_mul_nonneg_right hnn hA]

private def kernelOp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (f : X → ℂ) (x : X) : ℂ := ∫ y, (K x y : ℂ) * f y ∂μ
private lemma kernelOp_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) {f : X → ℂ} (hf : Continuous f) :
    Continuous (kernelOp μ K f) :=
  continuous_parametric_integral_compact ((Complex.continuous_ofReal.comp hK).mul (hf.comp continuous_snd))
private lemma kernelOp_integral_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) (hK_symm : ∀ x y, K x y = K y x)
    (hK_int : ∀ x, ∫ y, K x y ∂μ = 1) {f : X → ℂ} (hf : Continuous f) :
    ∫ x, kernelOp μ K f x ∂μ = ∫ x, f x ∂μ := by
  have hint : Integrable (Function.uncurry fun x y : X => (K x y : ℂ) * f y) (μ.prod μ) :=
    integrable_of_cont_compact ((Complex.continuous_ofReal.comp hK).mul (hf.comp continuous_snd))
  unfold kernelOp; rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only; rw [integral_mul_const, integral_ofReal_complex]; simp_rw [hK_symm _ y]
  rw [hK_int y, Complex.ofReal_one, one_mul]
private lemma kernelOp_selfAdjoint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) (hK_symm : ∀ x y, K x y = K y x)
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, star (f x) * kernelOp μ K g x ∂μ = ∫ x, star (kernelOp μ K f x) * g x ∂μ := by
  have hint : Integrable (Function.uncurry fun x y : X => star (f x) * ((K x y : ℂ) * g y)) (μ.prod μ) :=
    integrable_of_cont_compact
      ((continuous_star.comp (hf.comp continuous_fst)).mul ((Complex.continuous_ofReal.comp hK).mul (hg.comp continuous_snd)))
  calc ∫ x, star (f x) * kernelOp μ K g x ∂μ
      = ∫ x, ∫ y, star (f x) * ((K x y : ℂ) * g y) ∂μ ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [kernelOp, ← integral_const_mul])
    _ = ∫ y, ∫ x, star (f x) * ((K x y : ℂ) * g y) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ y, star (kernelOp μ K f y) * g y ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only
        rw [show (fun x => star (f x) * ((K x y : ℂ) * g y)) = fun x => ((K y x : ℂ) * star (f x)) * g y from
            funext fun x => by rw [hK_symm]; ring, integral_mul_const]
        congr 1; rw [kernelOp, Complex.star_def, ← integral_conj]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [map_mul, Complex.conj_ofReal])

private lemma kernelOp_doeblin_contraction {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) (hK_symm : ∀ x y, K x y = K y x)
    (hK_int : ∀ x, ∫ y, K x y ∂μ = 1) {ε : ℝ} (hε_lt : ε < 1) (hK_ge : ∀ x y, ε ≤ K x y)
    {f : X → ℂ} (hf : Continuous f) (hshift : ∀ x, kernelOp μ K f x = ∫ y, ((K x y - ε : ℝ) : ℂ) * f y ∂μ) :
    ∫ x, ‖kernelOp μ K f x‖ ^ 2 ∂μ ≤ (1 - ε) ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let r : X → X → ℝ := fun x y => K x y - ε
  have hr_cont : Continuous (Function.uncurry r) := hK.sub continuous_const
  have hr_nn : ∀ x y, 0 ≤ r x y := fun x y => sub_nonneg.mpr (hK_ge x y)
  have hr_int : ∀ x, ∫ y, r x y ∂μ = 1 - ε := fun x => by
    have hKx : Integrable (fun y => K x y) μ := integrable_of_cont_compact (hK.comp (continuous_const.prodMk continuous_id))
    dsimp only [r]; rw [integral_sub hKx (integrable_const ε), hK_int x, integral_const, probReal_univ, one_smul]
  have hpt : ∀ x, ‖kernelOp μ K f x‖ ^ 2 ≤ (1 - ε) * ∫ y, r x y * ‖f y‖ ^ 2 ∂μ := fun x => by
    rw [hshift x]
    have h1 : ‖∫ y, (r x y : ℂ) * f y ∂μ‖ ≤ ∫ y, r x y * ‖f y‖ ∂μ :=
      (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn x y)])))
    have hr_x : Continuous (fun y => r x y) := hr_cont.comp (continuous_const.prodMk continuous_id)
    have hcs := integral_sq_le_of_nonneg_kernel (μ := μ) (fun y => r x y) (fun y => ‖f y‖) (hr_nn x)
      (integrable_of_cont_compact hr_x) (integrable_of_cont_compact (hr_x.mul (continuous_norm.comp hf)))
      (integrable_of_cont_compact (hr_x.mul ((continuous_norm.comp hf).pow 2))) (by rw [hr_int x]; linarith)
    rw [hr_int x] at hcs
    exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun y => mul_nonneg (hr_nn x y) (norm_nonneg _))).mpr h1).trans hcs
  have hint_prod : Integrable (Function.uncurry fun x y : X => r x y * ‖f y‖ ^ 2) (μ.prod μ) :=
    integrable_of_cont_compact (hr_cont.mul (((continuous_norm.comp hf).pow 2).comp continuous_snd))
  calc ∫ x, ‖kernelOp μ K f x‖ ^ 2 ∂μ
      ≤ ∫ x, (1 - ε) * ∫ y, r x y * ‖f y‖ ^ 2 ∂μ ∂μ :=
        integral_mono (integrable_of_cont_compact ((continuous_norm.comp (kernelOp_continuous hK hf)).pow 2))
          (hint_prod.integral_prod_left.const_mul _) hpt
    _ = (1 - ε) * ∫ x, ∫ y, r x y * ‖f y‖ ^ 2 ∂μ ∂μ := integral_const_mul _ _
    _ = (1 - ε) * ∫ y, ∫ x, r x y * ‖f y‖ ^ 2 ∂μ ∂μ := by rw [integral_integral_swap hint_prod]
    _ = (1 - ε) ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂μ := by
        have hinner : ∀ y, ∫ x, r x y * ‖f y‖ ^ 2 ∂μ = (1 - ε) * ‖f y‖ ^ 2 := fun y => by
          rw [integral_mul_const]; simp_rw [show ∀ x, r x y = r y x from fun x => by simp [r, hK_symm]]; rw [hr_int y]
        simp_rw [hinner, integral_const_mul]; ring

private lemma kernelOp_l2_nonexpansive {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) (hK_symm : ∀ x y, K x y = K y x)
    (hK_int : ∀ x, ∫ y, K x y ∂μ = 1) (hK_nn : ∀ x y, 0 ≤ K x y) {f : X → ℂ} (hf : Continuous f) :
    ∫ x, ‖kernelOp μ K f x‖ ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simpa using kernelOp_doeblin_contraction hK hK_symm hK_int (ε := 0) zero_lt_one hK_nn hf fun x => by simp [kernelOp]

/-! ### 1. Single-Link `SU(N)` Temporal Wilson Kernel and Universal Doeblin Contraction -/

/-- Single-link temporal Wilson Boltzmann weight `exp((β / N) Re Tr W)` on `CompactSU N`. -/
def linkWeight (N : ℕ) (β : ℝ) (W : CompactSU N) : ℝ := Real.exp ((β / (N : ℝ)) * suNReTr N W)
lemma linkWeight_pos (N : ℕ) (β : ℝ) (W : CompactSU N) : 0 < linkWeight N β W := Real.exp_pos _
lemma continuous_linkWeight (N : ℕ) (β : ℝ) : Continuous (linkWeight N β) :=
  Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
lemma linkWeight_inv (N : ℕ) (β : ℝ) (W : CompactSU N) : linkWeight N β W⁻¹ = linkWeight N β W := by
  unfold linkWeight; rw [suNReTr_inv]
lemma linkWeight_conj (N : ℕ) (β : ℝ) (h W : CompactSU N) : linkWeight N β (h * W * h⁻¹) = linkWeight N β W := by
  unfold linkWeight; rw [suNReTr_conj]
lemma linkWeight_zero (N : ℕ) (W : CompactSU N) : linkWeight N 0 W = 1 := by simp [linkWeight]

/-- Universal `N`-independent Boltzmann weight bounds `exp (-|β|) ≤ w_β(W) ≤ exp |β|`. -/
theorem linkWeight_abs_bounds (N : ℕ) (β : ℝ) (W : CompactSU N) :
    Real.exp (-|β|) ≤ linkWeight N β W ∧ linkWeight N β W ≤ Real.exp |β| := by
  have habs : |(β / (N : ℝ)) * suNReTr N W| ≤ |β| := by
    rw [abs_mul, abs_div, Nat.abs_cast]
    by_cases hN : N = 0
    · simp [hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      calc (|β| / (N : ℝ)) * |suNReTr N W| ≤ (|β| / (N : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left (abs_suNReTr_le N W) (by positivity)
        _ = |β| := div_mul_cancel₀ _ hNpos.ne'
  rw [abs_le] at habs; exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩

theorem linkWeight_bounds (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (W : CompactSU N) :
    Real.exp (-β) ≤ linkWeight N β W ∧ linkWeight N β W ≤ Real.exp β := by
  simpa [abs_of_nonneg hβ] using linkWeight_abs_bounds N β W

/-- Single-link temporal Wilson partition function `Z₁(N, β) = ∫ w_β(W) dμ(W)`. -/
def linkPartition (N : ℕ) (β : ℝ) : ℝ := ∫ W, linkWeight N β W ∂(suNHaarMeasure N)

theorem linkPartition_abs_bounds (N : ℕ) (β : ℝ) :
    Real.exp (-|β|) ≤ linkPartition N β ∧ linkPartition N β ≤ Real.exp |β| := by
  have hint := integrable_of_cont_compact (μ := suNHaarMeasure N) (continuous_linkWeight N β)
  have h1 : ∫ _ : CompactSU N, Real.exp (-|β|) ∂(suNHaarMeasure N) ≤ linkPartition N β :=
    integral_mono (integrable_const _) hint fun W => (linkWeight_abs_bounds N β W).1
  have h2 : linkPartition N β ≤ ∫ _ : CompactSU N, Real.exp |β| ∂(suNHaarMeasure N) :=
    integral_mono hint (integrable_const _) fun W => (linkWeight_abs_bounds N β W).2
  simpa [integral_const, probReal_univ] using And.intro h1 h2

theorem linkPartition_bounds (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β) ≤ linkPartition N β ∧ linkPartition N β ≤ Real.exp β := by
  simpa [abs_of_nonneg hβ] using linkPartition_abs_bounds N β
theorem linkPartition_pos (N : ℕ) (β : ℝ) : 0 < linkPartition N β :=
  lt_of_lt_of_le (Real.exp_pos _) (linkPartition_abs_bounds N β).1
lemma linkPartition_zero (N : ℕ) : linkPartition N 0 = 1 := by simp [linkPartition, linkWeight_zero]

/-- Normalized single-link temporal-plaquette kernel `k_β(U V⁻¹) = w_β(U V⁻¹) / Z₁(N, β)`. -/
def linkKernel (N : ℕ) (β : ℝ) (U V : CompactSU N) : ℝ := linkWeight N β (U * V⁻¹) / linkPartition N β
lemma linkKernel_pos (N : ℕ) (β : ℝ) (U V : CompactSU N) : 0 < linkKernel N β U V :=
  div_pos (linkWeight_pos N β _) (linkPartition_pos N β)
lemma continuous_linkKernel (N : ℕ) (β : ℝ) : Continuous (Function.uncurry (linkKernel N β)) := by
  change Continuous (fun p : CompactSU N × CompactSU N => linkWeight N β (p.1 * p.2⁻¹) / linkPartition N β)
  exact ((continuous_linkWeight N β).comp (continuous_fst.mul continuous_snd.inv)).div_const _
lemma continuous_linkKernel_right (N : ℕ) (β : ℝ) (U : CompactSU N) : Continuous (fun V => linkKernel N β U V) := by
  change Continuous (fun V : CompactSU N => linkWeight N β (U * V⁻¹) / linkPartition N β)
  exact ((continuous_linkWeight N β).comp (continuous_const.mul continuous_inv)).div_const _
lemma linkKernel_symm (N : ℕ) (β : ℝ) (U V : CompactSU N) : linkKernel N β U V = linkKernel N β V U := by
  unfold linkKernel; rw [← linkWeight_inv N β (U * V⁻¹), mul_inv_rev, inv_inv]
lemma linkKernel_biinv (N : ℕ) (β : ℝ) (a b U V : CompactSU N) :
    linkKernel N β (a * U * b) (a * V * b) = linkKernel N β U V := by
  unfold linkKernel; rw [show (a * U * b) * (a * V * b)⁻¹ = a * (U * V⁻¹) * a⁻¹ by group, linkWeight_conj]
lemma linkKernel_zero (N : ℕ) (U V : CompactSU N) : linkKernel N 0 U V = 1 := by
  simp [linkKernel, linkWeight_zero, linkPartition_zero]
lemma linkKernel_integral (N : ℕ) (β : ℝ) (U : CompactSU N) : ∫ V, linkKernel N β U V ∂(suNHaarMeasure N) = 1 := by
  rw [show (fun V => linkKernel N β U V) = fun V => linkWeight N β (V * U⁻¹) / linkPartition N β from
      funext fun V => by rw [linkKernel_symm, linkKernel],
    integral_div, integral_mul_right_eq_self (μ := suNHaarMeasure N) (linkWeight N β) U⁻¹,
    ← linkPartition, div_self (linkPartition_pos N β).ne']

/-- **Universal `N`-independent kernel bounds:** `exp (-2 β) ≤ k_β(U V⁻¹) ≤ exp (2 β)` (`β ≥ 0`). -/
theorem linkKernel_bounds (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (U V : CompactSU N) :
    Real.exp (-2 * β) ≤ linkKernel N β U V ∧ linkKernel N β U V ≤ Real.exp (2 * β) := by
  have hw := linkWeight_bounds N hβ (U * V⁻¹); have hZ := linkPartition_bounds N hβ
  refine ⟨?_, ?_⟩
  · calc Real.exp (-2 * β) = Real.exp (-β) / Real.exp β := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ linkWeight N β (U * V⁻¹) / linkPartition N β := div_le_div₀ (Real.exp_nonneg _) hw.1 (linkPartition_pos N β) hZ.2
  · calc linkWeight N β (U * V⁻¹) / linkPartition N β ≤ Real.exp β / Real.exp (-β) :=
          div_le_div₀ (Real.exp_nonneg _) hw.2 (Real.exp_pos _) hZ.1
      _ = Real.exp (2 * β) := by rw [← Real.exp_sub]; congr 1; ring

/-- Single-link temporal-plaquette convolution operator `(T₁ f)(U) = ∫ k_β(U V⁻¹) f(V) dμ(V)`. -/
def linkTransfer (N : ℕ) (β : ℝ) (f : CompactSU N → ℂ) (U : CompactSU N) : ℂ :=
  ∫ V, (linkKernel N β U V : ℂ) * f V ∂(suNHaarMeasure N)
lemma linkTransfer_one (N : ℕ) (β : ℝ) (U : CompactSU N) : linkTransfer N β (fun _ => 1) U = 1 := by
  unfold linkTransfer; simp_rw [mul_one]; rw [integral_ofReal_complex, linkKernel_integral, Complex.ofReal_one]
lemma linkTransfer_zero (N : ℕ) (f : CompactSU N → ℂ) (U : CompactSU N) :
    linkTransfer N 0 f U = ∫ V, f V ∂(suNHaarMeasure N) := by simp [linkTransfer, linkKernel_zero]
lemma continuous_linkTransfer (N : ℕ) (β : ℝ) {f : CompactSU N → ℂ} (hf : Continuous f) :
    Continuous (linkTransfer N β f) := kernelOp_continuous (continuous_linkKernel N β) hf
theorem linkTransfer_integral_eq (N : ℕ) (β : ℝ) {f : CompactSU N → ℂ} (hf : Continuous f) :
    ∫ U, linkTransfer N β f U ∂(suNHaarMeasure N) = ∫ U, f U ∂(suNHaarMeasure N) :=
  kernelOp_integral_eq (continuous_linkKernel N β) (linkKernel_symm N β) (linkKernel_integral N β) hf
theorem linkTransfer_selfAdjoint (N : ℕ) (β : ℝ) {f g : CompactSU N → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ U, star (f U) * linkTransfer N β g U ∂(suNHaarMeasure N) =
      ∫ U, star (linkTransfer N β f U) * g U ∂(suNHaarMeasure N) :=
  kernelOp_selfAdjoint (continuous_linkKernel N β) (linkKernel_symm N β) hf hg
theorem linkTransfer_l2_nonexpansive (N : ℕ) (β : ℝ) {f : CompactSU N → ℂ} (hf : Continuous f) :
    ∫ U, ‖linkTransfer N β f U‖ ^ 2 ∂(suNHaarMeasure N) ≤ ∫ U, ‖f U‖ ^ 2 ∂(suNHaarMeasure N) :=
  kernelOp_l2_nonexpansive (continuous_linkKernel N β) (linkKernel_symm N β)
    (linkKernel_integral N β) (fun U V => (linkKernel_pos N β U V).le) hf

/-- **Universal Doeblin Contraction for Single-Link `SU(N)` Transfer (`T₁`):**
for every `N : ℕ`, `β ≥ 0`, and continuous mean-zero `f : CompactSU N → ℂ`,
`∫ ‖T₁ f‖² ≤ (1 - exp (-2 β))² ∫ ‖f‖²`. -/
theorem linkTransfer_mean_zero_l2_contraction (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {f : CompactSU N → ℂ} (hf : Continuous f) (hmean : ∫ U, f U ∂(suNHaarMeasure N) = 0) :
    ∫ U, ‖linkTransfer N β f U‖ ^ 2 ∂(suNHaarMeasure N) ≤
      (1 - Real.exp (-2 * β)) ^ 2 * ∫ U, ‖f U‖ ^ 2 ∂(suNHaarMeasure N) := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · simp [linkTransfer_zero, hmean]
  · refine kernelOp_doeblin_contraction (continuous_linkKernel N β) (linkKernel_symm N β)
      (linkKernel_integral N β) (Real.exp_lt_one_iff.mpr (by linarith))
      (fun U V => (linkKernel_bounds N hβpos.le U V).1) hf fun U => ?_
    have h1 : Integrable (fun V => (linkKernel N β U V : ℂ) * f V) (suNHaarMeasure N) :=
      integrable_of_cont_compact ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β U)).mul hf)
    have h2 : Integrable (fun V => (Real.exp (-2 * β) : ℂ) * f V) (suNHaarMeasure N) :=
      integrable_of_cont_compact (continuous_const.mul hf)
    have h0 : ∫ V, (Real.exp (-2 * β) : ℂ) * f V ∂(suNHaarMeasure N) = 0 := by rw [integral_const_mul, hmean, mul_zero]
    rw [show (fun V => ((linkKernel N β U V - Real.exp (-2 * β) : ℝ) : ℂ) * f V) =
        fun V => (linkKernel N β U V : ℂ) * f V - (Real.exp (-2 * β) : ℂ) * f V from
      funext fun V => by push_cast; ring, integral_sub h1 h2, h0, sub_zero]; rfl

/-! ### 2. Volume-Uniform and `N`-Uniform `L`-Link Transfer Operator `T^(L)` -/

/-- `L`-link spatial gauge-field configuration space `Fin L → CompactSU N` and product Haar measure. -/
abbrev Config (N L : ℕ) := Fin L → CompactSU N
def haarProd (N L : ℕ) : Measure (Config N L) := Measure.pi (fun _ : Fin L => suNHaarMeasure N)
instance instIsProbabilityMeasure_haarProd (N L : ℕ) : IsProbabilityMeasure (haarProd N L) := by
  unfold haarProd; infer_instance

/-- Factorized `L`-link temporal-plaquette kernel `∏ e, k_β(U_e V_e⁻¹)`. -/
def prodKernel (N L : ℕ) (β : ℝ) (U V : Config N L) : ℝ := ∏ e : Fin L, linkKernel N β (U e) (V e)
lemma prodKernel_pos (N L : ℕ) (β : ℝ) (U V : Config N L) : 0 < prodKernel N L β U V :=
  Finset.prod_pos fun e _ => linkKernel_pos N β (U e) (V e)
lemma continuous_prodKernel (N L : ℕ) (β : ℝ) : Continuous (Function.uncurry (prodKernel N L β)) := by
  change Continuous (fun p : Config N L × Config N L => ∏ e : Fin L, linkWeight N β (p.1 e * (p.2 e)⁻¹) / linkPartition N β)
  exact continuous_finsetProd _ fun e _ =>
    ((continuous_linkWeight N β).comp (((continuous_apply e).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd).inv)).div_const _
lemma continuous_prodKernel_right (N L : ℕ) (β : ℝ) (U : Config N L) : Continuous (fun V => prodKernel N L β U V) := by
  change Continuous (fun V : Config N L => ∏ e : Fin L, linkKernel N β (U e) (V e))
  exact continuous_finsetProd _ fun e _ => (continuous_linkKernel_right N β (U e)).comp (continuous_apply e)
lemma prodKernel_symm (N L : ℕ) (β : ℝ) (U V : Config N L) : prodKernel N L β U V = prodKernel N L β V U :=
  Finset.prod_congr rfl fun e _ => linkKernel_symm N β (U e) (V e)
lemma prodKernel_zero (N L : ℕ) (U V : Config N L) : prodKernel N L 0 U V = 1 := by simp [prodKernel, linkKernel_zero]
lemma prodKernel_integral (N L : ℕ) (β : ℝ) (U : Config N L) : ∫ V, prodKernel N L β U V ∂(haarProd N L) = 1 := by
  unfold prodKernel haarProd
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin L => suNHaarMeasure N) (fun e v => linkKernel N β (U e) v)]
  simp [linkKernel_integral]

/-- `L`-link temporal-plaquette transfer operator `(T^(L) F)(U) = ∫ prodKernel(U, V) F(V) dμ(V)`. -/
def transfer (N L : ℕ) (β : ℝ) (F : Config N L → ℂ) (U : Config N L) : ℂ :=
  ∫ V, (prodKernel N L β U V : ℂ) * F V ∂(haarProd N L)
lemma transfer_one (N L : ℕ) (β : ℝ) (U : Config N L) : transfer N L β (fun _ => 1) U = 1 := by
  unfold transfer; simp_rw [mul_one]; rw [integral_ofReal_complex, prodKernel_integral, Complex.ofReal_one]
lemma transfer_zero (N L : ℕ) (F : Config N L → ℂ) (U : Config N L) :
    transfer N L 0 F U = ∫ V, F V ∂(haarProd N L) := by simp [transfer, prodKernel_zero]
lemma continuous_transfer (N L : ℕ) (β : ℝ) {F : Config N L → ℂ} (hF : Continuous F) :
    Continuous (transfer N L β F) := kernelOp_continuous (continuous_prodKernel N L β) hF
theorem transfer_integral_eq (N L : ℕ) (β : ℝ) {F : Config N L → ℂ} (hF : Continuous F) :
    ∫ U, transfer N L β F U ∂(haarProd N L) = ∫ U, F U ∂(haarProd N L) :=
  kernelOp_integral_eq (continuous_prodKernel N L β) (prodKernel_symm N L β) (prodKernel_integral N L β) hF
theorem transfer_selfAdjoint (N L : ℕ) (β : ℝ) {F G : Config N L → ℂ} (hF : Continuous F) (hG : Continuous G) :
    ∫ U, star (F U) * transfer N L β G U ∂(haarProd N L) = ∫ U, star (transfer N L β F U) * G U ∂(haarProd N L) :=
  kernelOp_selfAdjoint (continuous_prodKernel N L β) (prodKernel_symm N L β) hF hG
theorem transfer_l2_nonexpansive (N L : ℕ) (β : ℝ) {F : Config N L → ℂ} (hF : Continuous F) :
    ∫ U, ‖transfer N L β F U‖ ^ 2 ∂(haarProd N L) ≤ ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L) :=
  kernelOp_l2_nonexpansive (continuous_prodKernel N L β) (prodKernel_symm N L β)
    (prodKernel_integral N L β) (fun U V => (prodKernel_pos N L β U V).le) hF

private lemma continuous_finCons_config (N L : ℕ) :
    Continuous (fun p : CompactSU N × Config N L => (Fin.cons p.1 p.2 : Config N (L + 1))) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
private lemma integrable_prod_config {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N L : ℕ) {f : CompactSU N × Config N L → E} (hf : Continuous f) :
    Integrable f ((suNHaarMeasure N).prod (haarProd N L)) := integrable_of_cont_compact hf
private lemma haarProd_succ_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N L : ℕ) {f : Config N (L + 1) → E} (hf : Continuous f) :
    ∫ U, f U ∂(haarProd N (L + 1)) = ∫ u₀, ∫ u', f (Fin.cons u₀ u') ∂(haarProd N L) ∂(suNHaarMeasure N) := by
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) => suNHaarMeasure N) 0).symm
  have hsymm : ∀ p : CompactSU N × Config N L,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => CompactSU N) 0).symm p = Fin.cons p.1 p.2 :=
    fun p => by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hcomp : ∫ U, f U ∂(haarProd N (L + 1)) =
      ∫ p : CompactSU N × Config N L, f (Fin.cons p.1 p.2) ∂((suNHaarMeasure N).prod (haarProd N L)) := by
    change ∫ U, f U ∂(Measure.pi fun _ : Fin (L + 1) => suNHaarMeasure N) = _
    rw [← hmp.integral_comp' (g := f)]; exact integral_congr_ae (Filter.Eventually.of_forall fun p => by simp [hsymm])
  have hint : Integrable (fun p : CompactSU N × Config N L => f (Fin.cons p.1 p.2))
      ((suNHaarMeasure N).prod (haarProd N L)) :=
    integrable_prod_config N L (hf.comp (continuous_finCons_config N L))
  rw [hcomp, integral_prod _ hint]
private lemma haarProd_succ_integral_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N L : ℕ) {f : Config N (L + 1) → E} (hf : Continuous f) :
    ∫ U, f U ∂(haarProd N (L + 1)) = ∫ u', ∫ u₀, f (Fin.cons u₀ u') ∂(suNHaarMeasure N) ∂(haarProd N L) := by
  have hint : Integrable (Function.uncurry fun (u₀ : CompactSU N) (u' : Config N L) => f (Fin.cons u₀ u'))
      ((suNHaarMeasure N).prod (haarProd N L)) := integrable_prod_config N L (hf.comp (continuous_finCons_config N L))
  rw [haarProd_succ_integral N L hf, integral_integral_swap hint]

private lemma pythagoras_haar_const_add (N : ℕ) (a : ℂ) {h : CompactSU N → ℂ}
    (hh : Continuous h) (hzero : ∫ u₀, h u₀ ∂(suNHaarMeasure N) = 0) :
    ∫ u₀, ‖a + h u₀‖ ^ 2 ∂(suNHaarMeasure N) = ‖a‖ ^ 2 + ∫ u₀, ‖h u₀‖ ^ 2 ∂(suNHaarMeasure N) := by
  have hexp : ∀ z : ℂ, ‖a + z‖ ^ 2 = ‖a‖ ^ 2 + 2 * (star a * z).re + ‖z‖ ^ 2 := fun z => by
    have hsq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hc : ((‖a + z‖ ^ 2 : ℝ) : ℂ) = ((‖a‖ ^ 2 + 2 * (star a * z).re + ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsq, Complex.ofReal_add, Complex.ofReal_add, hsq, hsq, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hre2 : (2 : ℂ) * ((star a * z).re : ℂ) = star a * z + star (star a * z) := by
        rw [Complex.star_def, Complex.add_conj]; push_cast; ring
      rw [hre2]; simp only [Complex.star_def, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    exact Complex.ofReal_injective hc
  have hcross : ∫ u₀, (star a * h u₀).re ∂(suNHaarMeasure N) = 0 := by
    have hint : Integrable (fun u₀ : CompactSU N => star a * h u₀) (suNHaarMeasure N) :=
      integrable_of_cont_compact (continuous_const.mul hh)
    have hre := Complex.reCLM.integral_comp_comm hint
    change ∫ u₀, (star a * h u₀).re ∂(suNHaarMeasure N) = (∫ u₀, (star a * h u₀) ∂(suNHaarMeasure N)).re at hre
    rw [hre, integral_const_mul, hzero, mul_zero, Complex.zero_re]
  have hi1 : Integrable (fun _ : CompactSU N => ‖a‖ ^ 2) (suNHaarMeasure N) := integrable_const _
  have hi2 : Integrable (fun u₀ : CompactSU N => 2 * (star a * h u₀).re) (suNHaarMeasure N) :=
    integrable_of_cont_compact (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hh)))
  have hi12 : Integrable (fun u₀ : CompactSU N => ‖a‖ ^ 2 + 2 * (star a * h u₀).re) (suNHaarMeasure N) := hi1.add hi2
  have hi3 : Integrable (fun u₀ : CompactSU N => ‖h u₀‖ ^ 2) (suNHaarMeasure N) :=
    integrable_of_cont_compact ((continuous_norm.comp hh).pow 2)
  simp_rw [hexp]; rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const, probReal_univ, one_smul,
    integral_const_mul, hcross, mul_zero, add_zero]

private def linkSliceTransfer (N L : ℕ) (β : ℝ) (H : Config N (L + 1) → ℂ)
    (u₀ : CompactSU N) (v' : Config N L) : ℂ := linkTransfer N β (fun v₀ => H (Fin.cons v₀ v')) u₀
private lemma transfer_succ_split (N L : ℕ) (β : ℝ) {F : Config N (L + 1) → ℂ} (hF : Continuous F)
    (G : Config N L → ℂ) (hG : Continuous G) (H : Config N (L + 1) → ℂ) (hH : Continuous H)
    (hdecomp : ∀ U, F U = G (Fin.tail U) + H U) (u₀ : CompactSU N) (u' : Config N L) :
    transfer N (L + 1) β F (Fin.cons u₀ u') =
      transfer N L β G u' + transfer N L β (linkSliceTransfer N L β H u₀) u' := by
  have hH_slice (v' : Config N L) : Continuous (fun v₀ : CompactSU N => H (Fin.cons v₀ v')) :=
    hH.comp ((continuous_finCons_config N L).comp (continuous_id.prodMk continuous_const))
  have hH₁_cont : Continuous (linkSliceTransfer N L β H u₀) :=
    continuous_parametric_integral_compact
      ((Complex.continuous_ofReal.comp ((continuous_linkKernel_right N β u₀).comp continuous_snd)).mul
        (hH.comp ((continuous_finCons_config N L).comp (continuous_snd.prodMk continuous_fst))))
  have hprod : ∀ v₀ v', (prodKernel N (L + 1) β (Fin.cons u₀ u') (Fin.cons v₀ v') : ℂ) =
      (linkKernel N β u₀ v₀ : ℂ) * (prodKernel N L β u' v' : ℂ) := fun v₀ v' => by
    simp [prodKernel, Fin.prod_univ_succ, Complex.ofReal_mul]
  have hstep1 : transfer N (L + 1) β F (Fin.cons u₀ u') =
      ∫ v', (prodKernel N L β u' v' : ℂ) * linkTransfer N β (fun v₀ => F (Fin.cons v₀ v')) u₀ ∂(haarProd N L) := by
    have hc : Continuous (fun V : Config N (L + 1) => (prodKernel N (L + 1) β (Fin.cons u₀ u') V : ℂ) * F V) :=
      (Complex.continuous_ofReal.comp (continuous_prodKernel_right N (L + 1) β _)).mul hF
    unfold transfer; rw [haarProd_succ_integral_swap N L hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v' => ?_); dsimp only
    simp_rw [hprod, show ∀ v₀, ((linkKernel N β u₀ v₀ : ℂ) * (prodKernel N L β u' v' : ℂ)) * F (Fin.cons v₀ v') =
      (prodKernel N L β u' v' : ℂ) * ((linkKernel N β u₀ v₀ : ℂ) * F (Fin.cons v₀ v')) from fun _ => by ring,
      integral_const_mul]; rfl
  have hinner : ∀ v', linkTransfer N β (fun v₀ => F (Fin.cons v₀ v')) u₀ = G v' + linkSliceTransfer N L β H u₀ v' := fun v' => by
    have ha : Integrable (fun v₀ => (linkKernel N β u₀ v₀ : ℂ) * G v') (suNHaarMeasure N) :=
      integrable_of_cont_compact ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β u₀)).mul continuous_const)
    have hb : Integrable (fun v₀ => (linkKernel N β u₀ v₀ : ℂ) * H (Fin.cons v₀ v')) (suNHaarMeasure N) :=
      integrable_of_cont_compact ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β u₀)).mul (hH_slice v'))
    unfold linkSliceTransfer linkTransfer
    rw [show (fun v₀ => (linkKernel N β u₀ v₀ : ℂ) * F (Fin.cons v₀ v')) =
        fun v₀ => (linkKernel N β u₀ v₀ : ℂ) * G v' + (linkKernel N β u₀ v₀ : ℂ) * H (Fin.cons v₀ v') from
      funext fun v₀ => by rw [hdecomp (Fin.cons v₀ v'), Fin.tail_cons, mul_add], integral_add ha hb,
      integral_mul_const, integral_ofReal_complex, linkKernel_integral, Complex.ofReal_one, one_mul]
  have hia : Integrable (fun v' => (prodKernel N L β u' v' : ℂ) * G v') (haarProd N L) :=
    integrable_of_cont_compact ((Complex.continuous_ofReal.comp (continuous_prodKernel_right N L β u')).mul hG)
  have hib : Integrable (fun v' => (prodKernel N L β u' v' : ℂ) * linkSliceTransfer N L β H u₀ v') (haarProd N L) :=
    integrable_of_cont_compact ((Complex.continuous_ofReal.comp (continuous_prodKernel_right N L β u')).mul hH₁_cont)
  rw [hstep1]; simp_rw [hinner, mul_add]; rw [integral_add hia hib]; rfl

private lemma continuous_H1_aux (N L : ℕ) (β : ℝ) {H : Config N (L + 1) → ℂ} (hH : Continuous H) :
    Continuous (Function.uncurry (linkSliceTransfer N L β H)) := by
  refine continuous_parametric_integral_compact
    (F := fun (p : CompactSU N × Config N L) (v₀ : CompactSU N) => (linkKernel N β p.1 v₀ : ℂ) * H (Fin.cons v₀ p.2)) ?_
  have hk : Continuous (fun q : (CompactSU N × Config N L) × CompactSU N => linkKernel N β q.1.1 q.2) := by
    change Continuous (fun q : (CompactSU N × Config N L) × CompactSU N => linkWeight N β (q.1.1 * q.2⁻¹) / linkPartition N β)
    exact ((continuous_linkWeight N β).comp ((continuous_fst.comp continuous_fst).mul continuous_snd.inv)).div_const _
  exact (Complex.continuous_ofReal.comp hk).mul
    (hH.comp ((continuous_finCons_config N L).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

private lemma continuous_TH1_aux (N L : ℕ) (β : ℝ) {H : Config N (L + 1) → ℂ} (hH : Continuous H) :
    Continuous (fun p : CompactSU N × Config N L => transfer N L β (linkSliceTransfer N L β H p.1) p.2) := by
  have hH₁ : Continuous (Function.uncurry (linkSliceTransfer N L β H)) := continuous_H1_aux N L β hH
  refine continuous_parametric_integral_compact
    (F := fun (p : CompactSU N × Config N L) (v' : Config N L) => (prodKernel N L β p.2 v' : ℂ) * linkSliceTransfer N L β H p.1 v') ?_
  have hk : Continuous (fun q : (CompactSU N × Config N L) × Config N L => prodKernel N L β q.1.2 q.2) := by
    change Continuous (fun q : (CompactSU N × Config N L) × Config N L =>
      ∏ e : Fin L, linkWeight N β (q.1.2 e * (q.2 e)⁻¹) / linkPartition N β)
    exact continuous_finsetProd _ fun e _ =>
      ((continuous_linkWeight N β).comp (((continuous_apply e).comp (continuous_snd.comp continuous_fst)).mul
        ((continuous_apply e).comp continuous_snd).inv)).div_const _
  exact (Complex.continuous_ofReal.comp hk).mul (hH₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

private lemma linkSlice_l2_contraction (N L : ℕ) {β : ℝ} (hβ : 0 ≤ β) {H : Config N (L + 1) → ℂ} (hH : Continuous H)
    (hH_mean0 : ∀ u' : Config N L, ∫ u₀, H (Fin.cons u₀ u') ∂(suNHaarMeasure N) = 0) :
    ∫ u₀, ∫ v', ‖linkSliceTransfer N L β H u₀ v'‖ ^ 2 ∂(haarProd N L) ∂(suNHaarMeasure N) ≤
      (1 - Real.exp (-2 * β)) ^ 2 * ∫ U, ‖H U‖ ^ 2 ∂(haarProd N (L + 1)) := by
  have hH_slice (v' : Config N L) : Continuous (fun v₀ : CompactSU N => H (Fin.cons v₀ v')) :=
    continuous_comp_apply hH (continuous_comp_apply (continuous_finCons_config N L)
      (continuous_id.prodMk (continuous_const (y := v'))))
  have hintH1 : Integrable (fun p : CompactSU N × Config N L => ‖linkSliceTransfer N L β H p.1 p.2‖ ^ 2)
      ((suNHaarMeasure N).prod (haarProd N L)) :=
    integrable_prod_config N L ((continuous_norm.comp (continuous_H1_aux N L β hH)).pow 2)
  have hintH : Integrable (fun p : CompactSU N × Config N L => ‖H (Fin.cons p.1 p.2)‖ ^ 2)
      ((suNHaarMeasure N).prod (haarProd N L)) :=
    integrable_prod_config N L (((continuous_norm.comp hH).pow 2).comp (continuous_finCons_config N L))
  rw [integral_integral_swap (f := fun u₀ v' => ‖linkSliceTransfer N L β H u₀ v'‖ ^ 2) hintH1]
  have hstep := integral_mono hintH1.integral_prod_right (hintH.integral_prod_right.const_mul _)
    fun v' => linkTransfer_mean_zero_l2_contraction N hβ (hH_slice v') (hH_mean0 v')
  have hH_swap := haarProd_succ_integral_swap N L (f := fun U => ‖H U‖ ^ 2) ((continuous_norm.comp hH).pow 2)
  exact hstep.trans_eq (by rw [integral_const_mul, ← hH_swap])

private lemma transfer_succ_step_bound (N L : ℕ) {β : ℝ} (hβ : 0 ≤ β) {H : Config N (L + 1) → ℂ} (hH : Continuous H)
    (hH_mean0 : ∀ u' : Config N L, ∫ u₀, H (Fin.cons u₀ u') ∂(suNHaarMeasure N) = 0) :
    ∫ u₀, ∫ u', ‖transfer N L β (linkSliceTransfer N L β H u₀) u'‖ ^ 2 ∂(haarProd N L) ∂(suNHaarMeasure N) ≤
      (1 - Real.exp (-2 * β)) ^ 2 * ∫ U, ‖H U‖ ^ 2 ∂(haarProd N (L + 1)) := by
  have hintTH : Integrable (fun p : CompactSU N × Config N L =>
      ‖transfer N L β (linkSliceTransfer N L β H p.1) p.2‖ ^ 2) ((suNHaarMeasure N).prod (haarProd N L)) :=
    integrable_prod_config N L ((continuous_norm.comp (continuous_TH1_aux N L β hH)).pow 2)
  have hintH1 : Integrable (fun p : CompactSU N × Config N L => ‖linkSliceTransfer N L β H p.1 p.2‖ ^ 2)
      ((suNHaarMeasure N).prod (haarProd N L)) :=
    integrable_prod_config N L ((continuous_norm.comp (continuous_H1_aux N L β hH)).pow 2)
  have hH₁_slice (u₀ : CompactSU N) : Continuous (linkSliceTransfer N L β H u₀) :=
    continuous_parametric_integral_compact
      ((Complex.continuous_ofReal.comp ((continuous_linkKernel_right N β u₀).comp continuous_snd)).mul
        (hH.comp ((continuous_finCons_config N L).comp (continuous_snd.prodMk continuous_fst))))
  have hstep1 : ∫ u₀, ∫ u', ‖transfer N L β (linkSliceTransfer N L β H u₀) u'‖ ^ 2 ∂(haarProd N L) ∂(suNHaarMeasure N) ≤
      ∫ u₀, ∫ v', ‖linkSliceTransfer N L β H u₀ v'‖ ^ 2 ∂(haarProd N L) ∂(suNHaarMeasure N) :=
    integral_mono hintTH.integral_prod_left hintH1.integral_prod_left fun u₀ =>
      transfer_l2_nonexpansive N L β (hH₁_slice u₀)
  exact hstep1.trans (linkSlice_l2_contraction N L hβ hH hH_mean0)

private lemma pythagoras_config_succ (N L : ℕ) {F : Config N (L + 1) → ℂ} (hF : Continuous F)
    {A : Config N L → ℂ} (hA : Continuous A) {B : CompactSU N → Config N L → ℂ} (hB : Continuous (Function.uncurry B))
    (hsplit : ∀ u₀ u', F (Fin.cons u₀ u') = A u' + B u₀ u') (hB0 : ∀ u', ∫ u₀, B u₀ u' ∂(suNHaarMeasure N) = 0) :
    ∫ U, ‖F U‖ ^ 2 ∂(haarProd N (L + 1)) =
      ∫ u', ‖A u'‖ ^ 2 ∂(haarProd N L) + ∫ u₀, ∫ u', ‖B u₀ u'‖ ^ 2 ∂(haarProd N L) ∂(suNHaarMeasure N) := by
  have h1 := haarProd_succ_integral_swap N L (f := fun U => ‖F U‖ ^ 2) ((continuous_norm.comp hF).pow 2)
  have hintB : Integrable (fun p : CompactSU N × Config N L => ‖B p.1 p.2‖ ^ 2) ((suNHaarMeasure N).prod (haarProd N L)) :=
    integrable_prod_config N L ((continuous_norm.comp hB).pow 2)
  have hiA : Integrable (fun u' => ‖A u'‖ ^ 2) (haarProd N L) := integrable_of_cont_compact ((continuous_norm.comp hA).pow 2)
  have hB_slice (u' : Config N L) : Continuous (fun u₀ : CompactSU N => B u₀ u') :=
    continuous_comp_apply hB (continuous_id.prodMk (continuous_const (y := u')))
  rw [h1, integral_integral_swap (f := fun u₀ u' => ‖B u₀ u'‖ ^ 2) hintB, ← integral_add hiA hintB.integral_prod_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  dsimp only; simp_rw [hsplit]; exact pythagoras_haar_const_add N (A u') (hB_slice u') (hB0 u')

/-- **Volume-Uniform and `N`-Uniform `L²₀` Spectral Contraction on All Mean-Zero Observables:**
for every `N : ℕ`, every spatial link count `L : ℕ`, every `β ≥ 0`, and every continuous
mean-zero observable `F : Config N L → ℂ`,
`∫ ‖T^(L) F‖² ≤ (1 - exp (-2 β))² ∫ ‖F‖²`. -/
theorem transfer_mean_zero_l2_contraction (N : ℕ) :
    ∀ (L : ℕ) {β : ℝ} (_hβ : 0 ≤ β) {F : Config N L → ℂ} (_hF : Continuous F)
      (_hmean : ∫ U, F U ∂(haarProd N L) = 0),
      ∫ U, ‖transfer N L β F U‖ ^ 2 ∂(haarProd N L) ≤
        (1 - Real.exp (-2 * β)) ^ 2 * ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)
  | 0, β, _, F, _, hmean => by
      have hF0 : ∀ U : Config N 0, F U = 0 := fun U => by
        have heq : (fun V : Config N 0 => F V) = fun _ => F U :=
          funext fun V => by congr 1; exact funext fun i => i.elim0
        rw [heq, integral_const, probReal_univ, one_smul] at hmean; exact hmean
      have hT0 : ∀ U : Config N 0, transfer N 0 β F U = 0 := fun U => by simp [transfer, hF0]
      simp [hF0, hT0]
  | L + 1, β, hβ, F, hF, hmean => by
      let G : Config N L → ℂ := fun u' => ∫ u₀, F (Fin.cons u₀ u') ∂(suNHaarMeasure N)
      have hG_cont : Continuous G := continuous_parametric_integral_compact
        (hF.comp ((continuous_finCons_config N L).comp (continuous_snd.prodMk continuous_fst)))
      have hG_mean : ∫ u', G u' ∂(haarProd N L) = 0 := by
        simpa [G] using (haarProd_succ_integral_swap N L hF).symm.trans hmean
      let H : Config N (L + 1) → ℂ := fun U => F U - G (Fin.tail U)
      have hH_cont : Continuous H := hF.sub (hG_cont.comp (continuous_pi fun j => continuous_apply j.succ))
      have hH_slice (u' : Config N L) : Continuous (fun u₀ : CompactSU N => H (Fin.cons u₀ u')) :=
        continuous_comp_apply hH_cont (continuous_comp_apply (continuous_finCons_config N L)
          (continuous_id.prodMk (continuous_const (y := u'))))
      have hH_mean0 : ∀ u' : Config N L, ∫ u₀, H (Fin.cons u₀ u') ∂(suNHaarMeasure N) = 0 := fun u' => by
        have hFi : Integrable (fun u₀ => F (Fin.cons u₀ u')) (suNHaarMeasure N) :=
          integrable_of_cont_compact (continuous_comp_apply hF (continuous_comp_apply (continuous_finCons_config N L)
            (continuous_id.prodMk (continuous_const (y := u')))))
        simp only [H, Fin.tail_cons]; rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
      have hF_pyth : ∫ U, ‖F U‖ ^ 2 ∂(haarProd N (L + 1)) =
          ∫ u', ‖G u'‖ ^ 2 ∂(haarProd N L) + ∫ U, ‖H U‖ ^ 2 ∂(haarProd N (L + 1)) := by
        rw [pythagoras_config_succ N L hF hG_cont (B := fun u₀ u' => H (Fin.cons u₀ u'))
            (hH_cont.comp (continuous_finCons_config N L)) (fun u₀ u' => by simp [H]) hH_mean0,
          haarProd_succ_integral N L (f := fun U => ‖H U‖ ^ 2) ((continuous_norm.comp hH_cont).pow 2)]
      have hTH₁_mean0 : ∀ u' : Config N L, ∫ u₀, transfer N L β (linkSliceTransfer N L β H u₀) u' ∂(suNHaarMeasure N) = 0 := fun u' => by
        have hint : Integrable (Function.uncurry fun (u₀ : CompactSU N) (v' : Config N L) =>
            (prodKernel N L β u' v' : ℂ) * linkSliceTransfer N L β H u₀ v') ((suNHaarMeasure N).prod (haarProd N L)) :=
          integrable_prod_config N L
            ((Complex.continuous_ofReal.comp ((continuous_prodKernel_right N L β u').comp continuous_snd)).mul
              (continuous_H1_aux N L β hH_cont))
        unfold transfer; rw [integral_integral_swap hint]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v' => ?_)
        simp only [linkSliceTransfer, Pi.zero_apply, integral_const_mul, linkTransfer_integral_eq N β (hH_slice v'), hH_mean0 v', mul_zero]
      have hTF_pyth : ∫ U, ‖transfer N (L + 1) β F U‖ ^ 2 ∂(haarProd N (L + 1)) =
          ∫ u', ‖transfer N L β G u'‖ ^ 2 ∂(haarProd N L) +
            ∫ u₀, ∫ u', ‖transfer N L β (linkSliceTransfer N L β H u₀) u'‖ ^ 2 ∂(haarProd N L) ∂(suNHaarMeasure N) :=
        pythagoras_config_succ N L (continuous_transfer N (L + 1) β hF) (continuous_transfer N L β hG_cont)
          (continuous_TH1_aux N L β hH_cont) (transfer_succ_split N L β hF G hG_cont H hH_cont (fun U => by simp [H])) hTH₁_mean0
      rw [hTF_pyth, hF_pyth, mul_add]
      exact add_le_add (transfer_mean_zero_l2_contraction N L hβ hG_cont hG_mean) (transfer_succ_step_bound N L hβ hH_cont hH_mean0)

/-- Iterated `t`-step volume-uniform and `N`-uniform `L²₀` contraction bound. -/
theorem transfer_iter_mean_zero_l2_contraction (N L : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config N L → ℂ} (hF : Continuous F) (hmean : ∫ U, F U ∂(haarProd N L) = 0) (t : ℕ) :
    Real.sqrt (∫ U, ‖(transfer N L β)^[t] F U‖ ^ 2 ∂(haarProd N L)) ≤
      (1 - Real.exp (-2 * β)) ^ t * Real.sqrt (∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)) := by
  have hcm : ∀ k : ℕ, Continuous ((transfer N L β)^[k] F) ∧ ∫ U, (transfer N L β)^[k] F U ∂(haarProd N L) = 0 := fun k => by
    induction k with
    | zero => exact ⟨hF, hmean⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact ⟨continuous_transfer N L β ih.1, (transfer_integral_eq N L β ih.1).trans ih.2⟩
  have hsq : ∀ k : ℕ, ∫ U, ‖(transfer N L β)^[k] F U‖ ^ 2 ∂(haarProd N L) ≤
      ((1 - Real.exp (-2 * β)) ^ k) ^ 2 * ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hmul : (1 - Real.exp (-2 * β)) ^ 2 * (((1 - Real.exp (-2 * β)) ^ k) ^ 2 * ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)) =
            ((1 - Real.exp (-2 * β)) ^ (k + 1)) ^ 2 * ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L) := by rw [pow_succ]; ring
        exact (transfer_mean_zero_l2_contraction N L hβ (hcm k).1 (hcm k).2).trans
          ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq hmul)
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * β) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc Real.sqrt (∫ U, ‖(transfer N L β)^[t] F U‖ ^ 2 ∂(haarProd N L))
      ≤ Real.sqrt (((1 - Real.exp (-2 * β)) ^ t) ^ 2 * ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)) := Real.sqrt_le_sqrt (hsq t)
    _ = (1 - Real.exp (-2 * β)) ^ t * Real.sqrt (∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg h1m_nn t)]
/-- Explicit volume-uniform and `N`-uniform mass-gap lower bound `-log (1 - exp (-2 β))`. -/
def universalMassGapLowerBound (β : ℝ) : ℝ := -Real.log (1 - Real.exp (-2 * β))
theorem universalMassGapLowerBound_pos {β : ℝ} (hβ : 0 < β) : 0 < universalMassGapLowerBound β :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (sub_lt_self 1 (Real.exp_pos _)))
theorem exp_neg_universalMassGapLowerBound {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    Real.exp (-((t : ℝ) * universalMassGapLowerBound β)) = (1 - Real.exp (-2 * β)) ^ t := by
  unfold universalMassGapLowerBound
  rw [show -((t : ℝ) * -Real.log (1 - Real.exp (-2 * β))) = (t : ℝ) * Real.log (1 - Real.exp (-2 * β)) by ring,
    Real.exp_nat_mul, Real.exp_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))]
theorem transfer_iter_l2_exp_decay (N L : ℕ) {β : ℝ} (hβ : 0 < β)
    {F : Config N L → ℂ} (hF : Continuous F) (hmean : ∫ U, F U ∂(haarProd N L) = 0) (t : ℕ) :
    Real.sqrt (∫ U, ‖(transfer N L β)^[t] F U‖ ^ 2 ∂(haarProd N L)) ≤
      Real.exp (-((t : ℝ) * universalMassGapLowerBound β)) * Real.sqrt (∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)) := by
  rw [exp_neg_universalMassGapLowerBound hβ t]; exact transfer_iter_mean_zero_l2_contraction N L hβ.le hF hmean t

end
end EverythingIsALie.LatticeGauge.SUNTemporal
