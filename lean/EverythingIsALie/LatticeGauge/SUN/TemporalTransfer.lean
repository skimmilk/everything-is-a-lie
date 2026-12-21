/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.TemporalKernel
import EverythingIsALie.CompactLie.Classical.SUNHaarWeylIntegration

/-!
# All-`N` `SU(N)` Temporal-Plaquette Gauge Invariance, Character Diagonalization, and Benchmarks

Builds on `LatticeSUNTemporalKernel` to prove for every `N ≥ 2` and `β ≥ 0` (and `β > 0`):

1. **Residual Spatial Gauge Invariance:** `transfer N L β` preserves gauge-invariant observables
   on any finite directed graph `(V, Fin L)` (`transfer_gaugeInvariant`).
2. **Exact All-Irrep Schur Character Diagonalization:** for every dominant partition `lam`,
   `linkTransfer N β (suNSchurClassFn N hN lam) = irrepEigenvalue hN lam hlam β • suNSchurClassFn N hN lam`
   via `suNGroupIrrep_schur`, with universal contraction bound `‖λ_lam‖ ≤ 1 - exp (-2 β)`
   (`lam ≠ 0`) and exact `L`-link product-character diagonalization (`transfer_prodSchurChar`).
3. **Fundamental Matrix-Entry Diagonalization & Strict Positivity:** real eigenvalue
   `fundEigenvalue N β = (1 / N) ∫ k_β(W) Re Tr(W) dμ(W)` satisfying
   `0 < fundEigenvalue N β ≤ 1 - exp (-2 β) < 1` for every `N ≥ 2` and `β > 0`.
4. **4-Link Square Wilson Loops, `SU(3)` Yang–Mills & `SU(2)` Benchmarks, and Master Theorem:**
   exact gauge invariance, zero mean, and eigenvalue `(fundEigenvalue N β) ^ 4` for the 4-link
   square Wilson loop at every `N ≥ 2`, concrete `SU(3)` Yang–Mills (`N = 3`) and `SU(2)` (`N = 2`)
   benchmarks, and `lattice_suN_temporal_transfer_master`.
-/

namespace EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.Lie MeasureTheory

noncomputable section

private lemma integrable_of_cont_compact' {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_ofReal_complex' {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

/-! ### 1. Residual Spatial Gauge Invariance & Exact All-Irrep Character Diagonalization -/

/-- Residual spatial vertex gauge transformation `U_e ↦ g(src e) U_e g(dst e)⁻¹` on any graph. -/
def gaugeAct (N L : ℕ) {V : Type*} (src dst : Fin L → V) (g : V → CompactSU N) (U : Config N L) : Config N L :=
  fun e => g (src e) * U e * (g (dst e))⁻¹

def GaugeInvariant (N L : ℕ) {V : Type*} (src dst : Fin L → V) (F : Config N L → ℂ) : Prop :=
  ∀ g U, F (gaugeAct N L src dst g U) = F U

theorem prodKernel_gaugeAct (N L : ℕ) {V : Type*} (src dst : Fin L → V) (β : ℝ)
    (g : V → CompactSU N) (U W : Config N L) :
    prodKernel N L β (gaugeAct N L src dst g U) (gaugeAct N L src dst g W) = prodKernel N L β U W :=
  Finset.prod_congr rfl fun e _ => linkKernel_biinv N β _ _ (U e) (W e)

/-- `T^(L)` preserves residual spatial gauge invariance on any finite directed graph `(V, Fin L)`. -/
theorem transfer_gaugeInvariant (N L : ℕ) {V : Type*} (src dst : Fin L → V) (β : ℝ)
    {F : Config N L → ℂ} (hF : GaugeInvariant N L src dst F) :
    GaugeInvariant N L src dst (transfer N L β F) := by
  intro g U
  let e_meas : Config N L ≃ᵐ Config N L :=
    { toFun := gaugeAct N L src dst g, invFun := gaugeAct N L src dst (fun v => (g v)⁻¹)
      left_inv := fun W => funext fun e => by simp [gaugeAct, mul_assoc]
      right_inv := fun W => funext fun e => by simp [gaugeAct, mul_assoc]
      measurable_toFun := measurable_pi_lambda _ fun e =>
        (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e)
      measurable_invFun := measurable_pi_lambda _ fun e =>
        (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e) }
  have hmp : MeasurePreserving e_meas (haarProd N L) (haarProd N L) :=
    measurePreserving_pi _ _ fun e => measurePreserving_left_right_mul_suN N (g (src e)) (g (dst e))⁻¹
  unfold transfer; rw [← hmp.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
    change (prodKernel N L β (gaugeAct N L src dst g U) (gaugeAct N L src dst g W) : ℂ) *
        F (gaugeAct N L src dst g W) = (prodKernel N L β U W : ℂ) * F W
    rw [prodKernel_gaugeAct, hF g W])

/-- Exact single-link eigenvalue on any dominant `SU(N)` irreducible character `suNSchurClassFn N hN lam`. -/
def irrepEigenvalue {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (_hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (β : ℝ) : ℂ :=
  (∫ W, (linkKernel N β 1 W : ℂ) * suNSchurClassFn N hN lam W ∂(suNHaarMeasure N)) /
    (Module.finrank ℂ (SUNIrrepSpace N lam) : ℂ)

private lemma clm_trace_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (a : ℂ) (T : V →L[ℂ] V) :
    (LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ))) (a • T) =
      a * LinearMap.trace ℂ V T.toLinearMap := by
  rw [map_smul, smul_eq_mul]; simp

private lemma clm_trace_comp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (U : V →L[ℂ] V) (a : ℂ) (T : V →L[ℂ] V) :
    ((LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ))).comp
      ((ContinuousLinearMap.compL ℂ V V V).flip U)) (a • T) =
      a * LinearMap.trace ℂ V (T.toLinearMap.comp U.toLinearMap) := by
  rw [map_smul, smul_eq_mul]; simp

private lemma clm_trace_of_eq_smul_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {P : V →L[ℂ] V} {c : ℂ} (hc : P.toLinearMap = c • LinearMap.id) :
    (LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ))) P =
      c * (Module.finrank ℂ V : ℂ) := by
  have h1 := clm_trace_smul (1 : ℂ) P; simp only [one_smul, one_mul] at h1
  rw [h1, hc, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul]

private lemma clm_trace_comp_of_eq_smul_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {P U : V →L[ℂ] V} {c : ℂ} (hc : P.toLinearMap = c • LinearMap.id) :
    ((LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ))).comp
      ((ContinuousLinearMap.compL ℂ V V V).flip U)) P = c * LinearMap.trace ℂ V U.toLinearMap := by
  have h1 := clm_trace_comp_smul U (1 : ℂ) P; simp only [one_smul, one_mul] at h1
  rw [h1, hc, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.map_smul, smul_eq_mul]

private lemma irrep_kernel_comm {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (β : ℝ) :
    let ρ : CompactSU N → (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
      fun W => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam W)
    let Pclm : SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam :=
      ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) • ρ W ∂(suNHaarMeasure N)
    ∀ h : CompactSU N, Pclm.toLinearMap.comp (suNGroupIrrep N hN lam hlam h) =
      (suNGroupIrrep N hN lam hlam h).comp Pclm.toLinearMap := by
  intro ρ Pclm h
  have hKρ_int : Integrable (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) • ρ W) (suNHaarMeasure N) :=
    integrable_of_cont_compact'
      ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β 1)).smul (continuous_suNGroupIrrep_clm N hN lam hlam))
  let L := ContinuousLinearMap.compL ℂ (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (ρ h)
  let R := (ContinuousLinearMap.compL ℂ (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (SUNIrrepSpace N lam)).flip (ρ h)
  have hL : L Pclm = ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) • ρ (h * W) ∂(suNHaarMeasure N) := by
    rw [← L.integral_comp_comm hKρ_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
      apply ContinuousLinearMap.ext; intro v
      change (suNGroupIrrep N hN lam hlam h) ((linkKernel N β 1 W : ℂ) • (suNGroupIrrep N hN lam hlam W) v) =
        (linkKernel N β 1 W : ℂ) • (suNGroupIrrep N hN lam hlam (h * W)) v
      rw [map_smul, map_mul]; rfl)
  have hR : R Pclm = ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) • ρ (W * h) ∂(suNHaarMeasure N) := by
    rw [← R.integral_comp_comm hKρ_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
      apply ContinuousLinearMap.ext; intro v
      change (linkKernel N β 1 W : ℂ) • (suNGroupIrrep N hN lam hlam W) ((suNGroupIrrep N hN lam hlam h) v) =
        (linkKernel N β 1 W : ℂ) • (suNGroupIrrep N hN lam hlam (W * h)) v
      rw [map_mul]; rfl)
  have hLR : L Pclm = R Pclm := by
    rw [hL, ← integral_mul_left_eq_self (μ := suNHaarMeasure N)
      (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) • ρ (h * W)) h⁻¹]
    simp_rw [mul_inv_cancel_left]
    rw [← integral_mul_right_eq_self (μ := suNHaarMeasure N)
      (fun W : CompactSU N => (linkKernel N β 1 (h⁻¹ * W) : ℂ) • ρ W) h, hR]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hk : linkKernel N β 1 (h⁻¹ * (W * h)) = linkKernel N β 1 W := by
      unfold linkKernel
      rw [show (1 : CompactSU N) * (h⁻¹ * (W * h))⁻¹ = h⁻¹ * (1 * W⁻¹) * (h⁻¹)⁻¹ by group, linkWeight_conj]
    dsimp only; rw [hk]
  exact congrArg ContinuousLinearMap.toLinearMap hLR.symm

/-- **Exact Single-Link Character Diagonalization for All Dominant `SU(N)` Irreps (`N ≥ 2`):**
`T₁ (χ_lam) = λ_lam(N, β) · χ_lam` via compact `SU(N)` Schur's lemma (`suNGroupIrrep_schur`). -/
theorem linkTransfer_schurChar {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (β : ℝ) (U : CompactSU N) :
    linkTransfer N β (suNSchurClassFn N hN lam) U = irrepEigenvalue hN lam hlam β * suNSchurClassFn N hN lam U := by
  let ρ : CompactSU N → (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
    fun W => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam W)
  have hKρ_int : Integrable (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) • ρ W) (suNHaarMeasure N) :=
    integrable_of_cont_compact'
      ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β 1)).smul (continuous_suNGroupIrrep_clm N hN lam hlam))
  let Pclm : SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam :=
    ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) • ρ W ∂(suNHaarMeasure N)
  obtain ⟨c, hc⟩ := suNGroupIrrep_schur hN lam hlam Pclm.toLinearMap (irrep_kernel_comm hN lam hlam β)
  let trL : (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (SUNIrrepSpace N lam)).comp (ContinuousLinearMap.coeLM ℂ))
  have hdim_pos : 0 < Module.finrank ℂ (SUNIrrepSpace N lam) :=
    Module.finrank_pos_iff.mpr ⟨⟨suNIrrepHWVec N lam, 0, (suNIrrepHWVec_isHighestWeightVector hN hlam).ne_zero⟩⟩
  have hc_val : c = irrepEigenvalue hN lam hlam β := by
    have htr_int : ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * suNSchurClassFn N hN lam W ∂(suNHaarMeasure N) = trL Pclm := by
      rw [← trL.integral_comp_comm hKρ_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_); dsimp only
      rw [clm_trace_smul, suNSchurClassFn_eq_irrep_char hN lam hlam W]; rfl
    have htrP : trL Pclm = c * (Module.finrank ℂ (SUNIrrepSpace N lam) : ℂ) := clm_trace_of_eq_smul_id hc
    rw [irrepEigenvalue, htr_int, htrP, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hdim_pos.ne')]
  have htrU : ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * suNSchurClassFn N hN lam (W * U) ∂(suNHaarMeasure N) =
      c * suNSchurClassFn N hN lam U := by
    let RU : (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →L[ℂ] (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
      (ContinuousLinearMap.compL ℂ (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (SUNIrrepSpace N lam)).flip (ρ U)
    let Rmap : (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →L[ℂ] ℂ := trL.comp RU
    have h1 : ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * suNSchurClassFn N hN lam (W * U) ∂(suNHaarMeasure N) = Rmap Pclm := by
      rw [← Rmap.integral_comp_comm hKρ_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_); dsimp only
      rw [clm_trace_comp_smul, suNSchurClassFn_eq_irrep_char hN lam hlam (W * U)]
      have hmul : (ρ W).toLinearMap.comp (ρ U).toLinearMap = suNGroupIrrep N hN lam hlam (W * U) := by rw [map_mul]; rfl
      rw [hmul]
    rw [h1, clm_trace_comp_of_eq_smul_id (U := ρ U) hc, suNSchurClassFn_eq_irrep_char hN lam hlam U]; rfl
  unfold linkTransfer
  rw [← integral_mul_right_eq_self (μ := suNHaarMeasure N) (fun V => (linkKernel N β U V : ℂ) * suNSchurClassFn N hN lam V) U]
  simp_rw [show ∀ W : CompactSU N, linkKernel N β U (W * U) = linkKernel N β 1 W from fun W => by
    unfold linkKernel; rw [show U * (W * U)⁻¹ = W⁻¹ by group, show (1 : CompactSU N) * W⁻¹ = W⁻¹ by group], htrU, hc_val]

/-- Universal contraction bound `‖λ_lam(N, β)‖ ≤ 1 - exp (-2 β)` on every nontrivial `SU(N)` irrep. -/
theorem norm_irrepEigenvalue_le {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (hne : lam ≠ 0) {β : ℝ} (hβ : 0 ≤ β) :
    ‖irrepEigenvalue hN lam hlam β‖ ≤ 1 - Real.exp (-2 * β) := by
  have hmean : ∫ U, suNSchurClassFn N hN lam U ∂(suNHaarMeasure N) = 0 := by
    rw [suN_haar_integral_schurClassFn hN lam hlam, if_neg hne]
  have hnorm1 : ∫ U, ‖suNSchurClassFn N hN lam U‖ ^ 2 ∂(suNHaarMeasure N) = 1 := by
    have horth := compactSUN_haar_schur_orthogonality hN lam lam hlam hlam; simp only [ite_true] at horth
    rw [show (fun U : CompactSU N => star (suNSchurClassFn N hN lam U) * suNSchurClassFn N hN lam U) =
        fun U => ((‖suNSchurClassFn N hN lam U‖ ^ 2 : ℝ) : ℂ) from funext fun U => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      integral_ofReal_complex'] at horth
    exact Complex.ofReal_injective horth
  have hcon := linkTransfer_mean_zero_l2_contraction N hβ (continuous_suNSchurClassFn hN lam) hmean
  simp_rw [linkTransfer_schurChar hN lam hlam β, norm_mul, mul_pow, integral_const_mul, hnorm1, mul_one] at hcon
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * β) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith [norm_nonneg (irrepEigenvalue hN lam hlam β)]

/-- Product of dominant `SU(N)` Schur characters on `Config N L` and exact `L`-link diagonalization. -/
def prodSchurChar {N : ℕ} (hN : 2 ≤ N) (L : ℕ) (s : Fin L → Fin N → ℕ) (U : Config N L) : ℂ :=
  ∏ e : Fin L, suNSchurClassFn N hN (s e) (U e)

theorem transfer_prodSchurChar {N : ℕ} (hN : 2 ≤ N) (L : ℕ) (β : ℝ) (s : Fin L → Fin N → ℕ)
    (hs : ∀ e, Antitone (s e) ∧ s e ⟨N - 1, by omega⟩ = 0) :
    transfer N L β (prodSchurChar hN L s) = (∏ e : Fin L, irrepEigenvalue hN (s e) (hs e) β) • prodSchurChar hN L s := by
  ext U
  simp only [transfer, prodKernel, prodSchurChar, Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [haarProd, integral_fintype_prod_eq_prod (μ := fun _ : Fin L => suNHaarMeasure N)
    (fun e V => (linkKernel N β (U e) V : ℂ) * suNSchurClassFn N hN (s e) V)]
  simp_rw [show ∀ e : Fin L, ∫ V, (linkKernel N β (U e) V : ℂ) * suNSchurClassFn N hN (s e) V ∂(suNHaarMeasure N) =
    irrepEigenvalue hN (s e) (hs e) β * suNSchurClassFn N hN (s e) (U e) from
    fun e => linkTransfer_schurChar hN (s e) (hs e) β (U e)]

/-! ### 2. Fundamental Matrix-Entry Diagonalization, Positivity, Square Wilson Loops & Benchmarks -/

/-- Real fundamental character eigenvalue `λ_fund(N, β) = (1 / N) ∫ k_β(W) Re Tr(W) dμ(W)`. -/
def fundEigenvalue (N : ℕ) (β : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ W, linkKernel N β 1 W * suNReTr N W ∂(suNHaarMeasure N)

private lemma fund_schur_matrix {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ)
    (hcomm : ∀ h : CompactSU N, h.1 * M = M * h.1) :
    M = (M.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hoff : ∀ i j : Fin N, i ≠ j → M i j = 0 := fun i j hij => by
    let D := suNBlock i j hij Complex.I 0 (by simp)
    have h := congrFun (congrFun (hcomm D) i) j; simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [D, suNBlock, hki, Ne.symm hki, hij]) (fun hm => absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single j (fun k _ hkj => by simp [D, suNBlock, hkj, hij.symm]) (fun hm => absurd (Finset.mem_univ _) hm)] at h
    simp only [D, suNBlock, Matrix.of_apply, and_self, ↓reduceIte, hij.symm, and_false, false_and, Complex.star_def, Complex.conj_I] at h
    exact (mul_eq_zero.mp (show (2 * Complex.I) * M i j = 0 by linear_combination h)).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hdiag : ∀ i j : Fin N, M i i = M j j := fun i j => by
    by_cases hij : i = j
    · subst hij; rfl
    · let R := suNBlock i j hij 0 1 (by simp)
      have h := congrFun (congrFun (hcomm R) i) j; simp only [Matrix.mul_apply] at h
      rw [Finset.sum_eq_single j (fun k _ hkj => by
            by_cases hki : k = i
            · subst hki; simp [R, suNBlock]
            · simp [R, suNBlock, hkj, hki, Ne.symm hki, hij]) (fun hm => absurd (Finset.mem_univ _) hm),
          Finset.sum_eq_single i (fun k _ hki => by
            by_cases hkj : k = j
            · subst hkj; simp [R, suNBlock, Ne.symm hij]
            · simp [R, suNBlock, hki, hkj, Ne.symm hij]) (fun hm => absurd (Finset.mem_univ _) hm)] at h
      have hRij : R.1 i j = 1 := by simp [R, suNBlock, Ne.symm hij]
      rw [hRij, one_mul, mul_one] at h; exact h.symm
  have h0 : Fin N := ⟨0, by omega⟩
  have htr : M.trace = (N : ℂ) * M h0 h0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag _ h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, htr, mul_div_cancel_left₀ _ hN0, hdiag i h0]
  · simp [hij, hoff i j hij]

/-- Every matrix entry `U ↦ U_{ij}` on `CompactSU N` (`N ≥ 2`) has Haar mean zero. -/
theorem integral_fund_entry_zero {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ∫ U : CompactSU N, U.1 i j ∂(suNHaarMeasure N) = 0 := by
  have hk_ex : ∃ k : Fin N, i ≠ k := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h)⟩
  obtain ⟨k, hik⟩ := hk_ex; let D := suNBlock i k hik Complex.I 0 (by simp)
  have h := integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun U : CompactSU N => U.1 i j) D
  have hmul : ∀ U : CompactSU N, (D * U).1 i j = Complex.I * U.1 i j := fun U => by
    change (D.1 * U.1) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun m _ hmi => by simp [D, suNBlock, hmi, Ne.symm hmi, hik])
      (fun hm => absurd (Finset.mem_univ _) hm)]; simp [D, suNBlock]
  simp_rw [hmul, integral_const_mul] at h
  exact (mul_eq_zero.mp (show (Complex.I - 1) * ∫ U : CompactSU N, U.1 i j ∂(suNHaarMeasure N) = 0 by linear_combination h)).resolve_left
    (sub_ne_zero.mpr fun heq => by have := congrArg Complex.re heq; simp at this)

private lemma integral_suNReTr_zero {N : ℕ} (hN : 2 ≤ N) :
    ∫ W : CompactSU N, suNReTr N W ∂(suNHaarMeasure N) = 0 := by
  have hint : ∀ i : Fin N, Integrable (fun W : CompactSU N => (W.1 i i).re) (suNHaarMeasure N) :=
    fun i => integrable_of_cont_compact' (Complex.continuous_re.comp (continuous_suN_entry N i i))
  simp_rw [suNReTr_eq_sum_diag]; rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hre := Complex.reCLM.integral_comp_comm (integrable_of_cont_compact' (μ := suNHaarMeasure N) (continuous_suN_entry N i i))
  change ∫ W : CompactSU N, (W.1 i i).re ∂(suNHaarMeasure N) = (∫ W : CompactSU N, W.1 i i ∂(suNHaarMeasure N)).re at hre
  rw [hre, integral_fund_entry_zero hN i i, Complex.zero_re]

private lemma integral_linkKernel_trace_eq_real (N : ℕ) (β : ℝ) :
    ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1.trace ∂(suNHaarMeasure N) =
      ((∫ W : CompactSU N, linkKernel N β 1 W * suNReTr N W ∂(suNHaarMeasure N) : ℝ) : ℂ) := by
  have hconj : starRingEnd ℂ (∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1.trace ∂(suNHaarMeasure N)) =
      ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1.trace ∂(suNHaarMeasure N) := by
    rw [← integral_conj]
    have hmp : MeasurePreserving (MeasurableEquiv.inv (CompactSU N)) (suNHaarMeasure N) (suNHaarMeasure N) :=
      measurePreserving_inv_suN N
    rw [← hmp.integral_comp' (g := fun W : CompactSU N => (linkKernel N β 1 W : ℂ) * W.1.trace)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hk : linkKernel N β 1 W⁻¹ = linkKernel N β 1 W := by unfold linkKernel; rw [one_mul, one_mul, inv_inv, linkWeight_inv]
    have htr : starRingEnd ℂ (W.1.trace) = W⁻¹.1.trace := by
      change starRingEnd ℂ (W.1.trace) = (star W.1).trace; rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]; rfl
    simp [MeasurableEquiv.inv_apply, map_mul, Complex.conj_ofReal, hk, htr]
  have him : (∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1.trace ∂(suNHaarMeasure N)).im = 0 := by
    have h := congrArg Complex.im hconj; simp only [Complex.conj_im] at h; linarith
  have hre : (∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1.trace ∂(suNHaarMeasure N)).re =
      ∫ W : CompactSU N, linkKernel N β 1 W * suNReTr N W ∂(suNHaarMeasure N) := by
    have hint : Integrable (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) * W.1.trace) (suNHaarMeasure N) :=
      integrable_of_cont_compact' ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β 1)).mul
        (continuous_finsetSum Finset.univ fun i _ => continuous_suN_entry N i i))
    have h := Complex.reCLM.integral_comp_comm hint
    change ∫ W, ((linkKernel N β 1 W : ℂ) * W.1.trace).re ∂(suNHaarMeasure N) =
      (∫ W, (linkKernel N β 1 W : ℂ) * W.1.trace ∂(suNHaarMeasure N)).re at h
    rw [← h]; exact integral_congr_ae (Filter.Eventually.of_forall fun W => by simp [Complex.mul_re, suNReTr])
  apply Complex.ext <;> simp [hre, him]

/-- **Exact Single-Link Fundamental Matrix-Entry Diagonalization (`N ≥ 2`):**
`∫ k_β(U V⁻¹) V_{ij} dμ(V) = fundEigenvalue N β · U_{ij}`. -/
theorem linkTransfer_fund_entry {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (U : CompactSU N) (i j : Fin N) :
    ∫ V, (linkKernel N β U V : ℂ) * V.1 i j ∂(suNHaarMeasure N) = (fundEigenvalue N β : ℂ) * U.1 i j := by
  let M : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun a b => ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1 a b ∂(suNHaarMeasure N)
  have hint : ∀ a b : Fin N, Integrable (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) * W.1 a b) (suNHaarMeasure N) :=
    fun a b => integrable_of_cont_compact' ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β 1)).mul (continuous_suN_entry N a b))
  have hcomm : ∀ h : CompactSU N, h.1 * M = M * h.1 := fun h => by
    have hconj : h.1 * M * h⁻¹.1 = M := by
      ext r c; simp only [Matrix.mul_apply, M, Matrix.of_apply]
      simp_rw [show ∀ a : Fin N, (∑ b, h.1 r b * ∫ W, (linkKernel N β 1 W : ℂ) * W.1 b a ∂(suNHaarMeasure N)) * h⁻¹.1 a c =
          ∫ W, (∑ b, h.1 r b * ((linkKernel N β 1 W : ℂ) * W.1 b a) * h⁻¹.1 a c) ∂(suNHaarMeasure N) from fun a => by
        rw [Finset.sum_mul, integral_finsetSum _ fun b _ => ((hint b a).const_mul _).mul_const _]
        exact Finset.sum_congr rfl fun b _ => by rw [← integral_const_mul, ← integral_mul_const]]
      rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ((hint b a).const_mul _).mul_const _]
      simp_rw [show ∀ W : CompactSU N, (∑ a, ∑ b, h.1 r b * ((linkKernel N β 1 W : ℂ) * W.1 b a) * h⁻¹.1 a c) =
          (linkKernel N β 1 (h * (W * h⁻¹)) : ℂ) * (h * (W * h⁻¹)).1 r c from fun W => by
        rw [show linkKernel N β 1 (h * (W * h⁻¹)) = linkKernel N β 1 W by
          unfold linkKernel; rw [show (1 : CompactSU N) * (h * (W * h⁻¹))⁻¹ = h * (1 * W⁻¹) * h⁻¹ by group, linkWeight_conj]]
        change _ = (linkKernel N β 1 W : ℂ) * (h.1 * (W.1 * h⁻¹.1)) r c; rw [← Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring]
      rw [integral_mul_right_eq_self (μ := suNHaarMeasure N) (fun W => (linkKernel N β 1 (h * W) : ℂ) * (h * W).1 r c) h⁻¹,
          integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun W => (linkKernel N β 1 W : ℂ) * W.1 r c) h]
    calc h.1 * M = (h.1 * M) * (h⁻¹.1 * h.1) := by rw [show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.mul_one]
      _ = (h.1 * M * h⁻¹.1) * h.1 := by simp only [Matrix.mul_assoc]
      _ = M * h.1 := by rw [hconj]
  have hM : M = (fundEigenvalue N β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have htr : M.trace = ((∫ W : CompactSU N, linkKernel N β 1 W * suNReTr N W ∂(suNHaarMeasure N) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, M, Matrix.of_apply]
      rw [← integral_finsetSum _ fun a _ => hint a a,
        show (fun W : CompactSU N => ∑ a : Fin N, (linkKernel N β 1 W : ℂ) * W.1 a a) =
            fun W => (linkKernel N β 1 W : ℂ) * W.1.trace from funext fun W => by rw [← Finset.mul_sum]; rfl,
        integral_linkKernel_trace_eq_real]
    rw [fund_schur_matrix hN M hcomm, htr]; congr 1; simp [fundEigenvalue, div_eq_inv_mul]
  rw [← integral_mul_right_eq_self (μ := suNHaarMeasure N) (fun V => (linkKernel N β U V : ℂ) * V.1 i j) U,
    show (fun W : CompactSU N => (linkKernel N β U (W * U) : ℂ) * (W * U).1 i j) =
      fun W => ∑ k : Fin N, ((linkKernel N β 1 W : ℂ) * W.1 i k) * U.1 k j from funext fun W => by
      rw [show linkKernel N β U (W * U) = linkKernel N β 1 W by
        unfold linkKernel; rw [show U * (W * U)⁻¹ = W⁻¹ by group, show (1 : CompactSU N) * W⁻¹ = W⁻¹ by group]]
      change (linkKernel N β 1 W : ℂ) * (W.1 * U.1) i j = _; simp only [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring,
    integral_finsetSum _ fun k _ => (hint i k).mul_const _]
  simp_rw [integral_mul_const, show ∀ k : Fin N, ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * W.1 i k ∂(suNHaarMeasure N) =
      if i = k then (fundEigenvalue N β : ℂ) else 0 from fun k => by
    simpa [M, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hM i) k,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem linkTransfer_fund_inv_entry {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (U : CompactSU N) (i j : Fin N) :
    ∫ V, (linkKernel N β U V : ℂ) * V⁻¹.1 i j ∂(suNHaarMeasure N) = (fundEigenvalue N β : ℂ) * U⁻¹.1 i j := by
  have hconj := congrArg (starRingEnd ℂ) (linkTransfer_fund_entry hN β U j i); rw [← integral_conj] at hconj
  simpa [map_mul, Complex.conj_ofReal, show ∀ W : CompactSU N, W⁻¹.1 i j = (starRingEnd ℂ) (W.1 j i) from fun _ => rfl] using hconj

theorem linkTransfer_fund_char {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (U : CompactSU N) :
    linkTransfer N β (fun V => V.1.trace) U = (fundEigenvalue N β : ℂ) * U.1.trace := by
  have hint : ∀ i : Fin N, Integrable (fun V : CompactSU N => (linkKernel N β U V : ℂ) * V.1 i i) (suNHaarMeasure N) :=
    fun i => integrable_of_cont_compact' ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β U)).mul (continuous_suN_entry N i i))
  unfold linkTransfer
  rw [show (fun V : CompactSU N => (linkKernel N β U V : ℂ) * V.1.trace) =
      fun V => ∑ i : Fin N, (linkKernel N β U V : ℂ) * V.1 i i from funext fun V => by rw [Matrix.trace, Finset.mul_sum]; rfl,
    integral_finsetSum _ fun i _ => hint i]
  simp_rw [linkTransfer_fund_entry hN β U, ← Finset.mul_sum]; rfl

theorem linkTransfer_conjFund_char {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (U : CompactSU N) :
    linkTransfer N β (fun V => star (V.1.trace)) U = (fundEigenvalue N β : ℂ) * star (U.1.trace) := by
  have hconj := congrArg (starRingEnd ℂ) (linkTransfer_fund_char hN β U)
  unfold linkTransfer at hconj ⊢; rw [← integral_conj] at hconj
  simpa [map_mul, Complex.conj_ofReal, Complex.star_def] using hconj

theorem fundEigenvalue_zero {N : ℕ} (hN : 2 ≤ N) : fundEigenvalue N 0 = 0 := by
  simp [fundEigenvalue, linkKernel_zero, integral_suNReTr_zero hN]

/-- **Strict Positivity and Universal Contraction Bounds for `fundEigenvalue N β`:**
for every `N ≥ 2` and every `β > 0`, `0 < fundEigenvalue N β ≤ 1 - exp (-2 β) < 1`. -/
theorem fundEigenvalue_bounds {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    0 < fundEigenvalue N β ∧ fundEigenvalue N β ≤ 1 - Real.exp (-2 * β) ∧ 1 - Real.exp (-2 * β) < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < fundEigenvalue N β := by
    let g : CompactSU N → ℝ := fun W => (linkWeight N β W - 1) * suNReTr N W
    have hg_cont : Continuous g := ((continuous_linkWeight N β).sub continuous_const).mul (suNReTr_continuous N)
    have hg_nn : ∀ W : CompactSU N, 0 ≤ g W := fun W => by
      dsimp only [g, linkWeight]
      by_cases hx : 0 ≤ suNReTr N W
      · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by positivity) hx))) hx
      · have hx' : suNReTr N W < 0 := not_le.mp hx
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) hx')).le) hx'.le
    have hg1_pos : 0 < g 1 := by
      dsimp only [g, linkWeight]; rw [suNReTr_one, div_mul_cancel₀ _ hNpos.ne']
      exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hβ)) hNpos
    let S : Set (CompactSU N) := {W | g 1 / 2 < g W}
    have hS_open : IsOpen S := isOpen_lt continuous_const hg_cont
    have hS_meas : 0 < (suNHaarMeasure N).real S := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr (hS_open.measure_ne_zero (suNHaarMeasure N) ⟨1, by show g 1 / 2 < g 1; linarith⟩), measure_lt_top _ S⟩
    have hg_int_pos : 0 < ∫ W, g W ∂(suNHaarMeasure N) := by
      have hmono : ∫ W, S.indicator (fun _ => g 1 / 2) W ∂(suNHaarMeasure N) ≤ ∫ W, g W ∂(suNHaarMeasure N) :=
        integral_mono ((integrable_const _).indicator hS_open.measurableSet) (integrable_of_cont_compact' hg_cont) fun W => by
          by_cases hW : W ∈ S
          · rw [Set.indicator_of_mem hW]; exact (show g 1 / 2 < g W from hW).le
          · rw [Set.indicator_of_notMem hW]; exact hg_nn W
      rw [integral_indicator_const _ hS_open.measurableSet, smul_eq_mul] at hmono; nlinarith
    have heq : ∫ W, linkKernel N β 1 W * suNReTr N W ∂(suNHaarMeasure N) = (∫ W, g W ∂(suNHaarMeasure N)) / linkPartition N β := by
      simp_rw [show ∀ W : CompactSU N, linkKernel N β 1 W * suNReTr N W = (linkWeight N β W * suNReTr N W) / linkPartition N β from
        fun W => by unfold linkKernel; rw [one_mul, linkWeight_inv, div_mul_eq_mul_div], integral_div]
      congr 1
      have h1 : Integrable (fun W => linkWeight N β W * suNReTr N W) (suNHaarMeasure N) :=
        integrable_of_cont_compact' ((continuous_linkWeight N β).mul (suNReTr_continuous N))
      have h2 : Integrable (fun W => suNReTr N W) (suNHaarMeasure N) := integrable_of_cont_compact' (suNReTr_continuous N)
      rw [show (fun W => g W) = fun W => linkWeight N β W * suNReTr N W - suNReTr N W from funext fun W => by simp only [g]; ring,
        integral_sub h1 h2, integral_suNReTr_zero hN, sub_zero]
    rw [fundEigenvalue, heq]; exact mul_pos (by positivity) (div_pos hg_int_pos (linkPartition_pos N β))
  have hle : fundEigenvalue N β ≤ 1 - Real.exp (-2 * β) := by
    have htr_cont : Continuous (fun U : CompactSU N => U.1.trace) := continuous_finsetSum _ fun i _ => continuous_suN_entry N i i
    have htr_mean : ∫ U : CompactSU N, U.1.trace ∂(suNHaarMeasure N) = 0 := by
      simp_rw [Matrix.trace, Matrix.diag_apply]
      rw [integral_finsetSum _ fun i _ => integrable_of_cont_compact' (continuous_suN_entry N i i)]
      exact Finset.sum_eq_zero fun i _ => integral_fund_entry_zero hN i i
    have htr_sq : ∫ U : CompactSU N, ‖U.1.trace‖ ^ 2 ∂(suNHaarMeasure N) = 1 := by
      have h := suN_haar_integral_trace_norm_sq hN; rw [integral_ofReal_complex'] at h; exact Complex.ofReal_injective h
    have hcon := linkTransfer_mean_zero_l2_contraction N hβ.le htr_cont htr_mean
    simp_rw [linkTransfer_fund_char hN β, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      mul_pow, integral_const_mul, htr_sq, mul_one] at hcon
    have h1m_nn : 0 ≤ 1 - Real.exp (-2 * β) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    nlinarith
  exact ⟨hpos, hle, sub_lt_self 1 (Real.exp_pos _)⟩

private abbrev Idx4 (N : ℕ) := Fin N × Fin N × Fin N × Fin N

private lemma trace_prod4_idx (N : ℕ) (A B C D : Matrix (Fin N) (Fin N) ℂ) :
    (A * B * C * D).trace = ∑ t : Idx4 N, A t.1 t.2.2.2 * B t.2.2.2 t.2.2.1 * C t.2.2.1 t.2.1 * D t.2.1 t.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]

private lemma loop4_mean_zero_and_transfer {N : ℕ} (β : ℝ)
    (φ : Fin 4 → CompactSU N → Matrix (Fin N) (Fin N) ℂ) (hcont : ∀ e i j, Continuous (fun x => φ e x i j))
    (hzero0 : ∀ i j, ∫ x, φ 0 x i j ∂(suNHaarMeasure N) = 0)
    (heig : ∀ e U i j, ∫ V, (linkKernel N β U V : ℂ) * φ e V i j ∂(suNHaarMeasure N) = (fundEigenvalue N β : ℂ) * φ e U i j) :
    let W : Config N 4 → ℂ := fun U => (φ 0 (U 0) * φ 1 (U 1) * φ 2 (U 2) * φ 3 (U 3)).trace
    (∫ U, W U ∂(haarProd N 4) = 0) ∧ transfer N 4 β W = ((fundEigenvalue N β : ℂ) ^ 4) • W := by
  intro W
  let f0 (t : Idx4 N) : Fin 4 → CompactSU N → ℂ :=
    ![fun x => φ 0 x t.1 t.2.2.2, fun x => φ 1 x t.2.2.2 t.2.2.1, fun x => φ 2 x t.2.2.1 t.2.1, fun x => φ 3 x t.2.1 t.1]
  have hInt : ∀ g : Fin 4 → CompactSU N → ℂ, (∀ e, Continuous (g e)) →
      Integrable (fun V : Config N 4 => g 0 (V 0) * g 1 (V 1) * g 2 (V 2) * g 3 (V 3)) (haarProd N 4) := fun g hg => by
    simpa [haarProd, Fin.prod_univ_four, mul_assoc] using
      Integrable.fintype_prod (μ := fun _ : Fin 4 => suNHaarMeasure N) (f := g) fun e => integrable_of_cont_compact' (hg e)
  have hEval : ∀ g : Fin 4 → CompactSU N → ℂ,
      ∫ V : Config N 4, (g 0 (V 0) * g 1 (V 1) * g 2 (V 2) * g 3 (V 3)) ∂(haarProd N 4) =
        (∫ x, g 0 x ∂(suNHaarMeasure N)) * (∫ x, g 1 x ∂(suNHaarMeasure N)) *
        (∫ x, g 2 x ∂(suNHaarMeasure N)) * (∫ x, g 3 x ∂(suNHaarMeasure N)) := fun g => by
    simpa [haarProd, Fin.prod_univ_four, mul_assoc] using integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 => suNHaarMeasure N) g
  refine ⟨by
    simp_rw [W, trace_prod4_idx]
    change ∫ U, ∑ t : Idx4 N, f0 t 0 (U 0) * f0 t 1 (U 1) * f0 t 2 (U 2) * f0 t 3 (U 3) ∂(haarProd N 4) = 0
    rw [integral_finsetSum _ fun t _ => hInt (f0 t) fun e => by fin_cases e <;> exact hcont _ _ _]
    exact Finset.sum_eq_zero fun t _ => by simpa [f0, hzero0] using hEval (f0 t), funext fun U => ?_⟩
  simp only [transfer, Pi.smul_apply, smul_eq_mul, W, trace_prod4_idx, Finset.mul_sum]
  let fK (t : Idx4 N) : Fin 4 → CompactSU N → ℂ := fun e x => (linkKernel N β (U e) x : ℂ) * f0 t e x
  change ∫ V, ∑ t : Idx4 N, (prodKernel N 4 β U V : ℂ) * (f0 t 0 (V 0) * f0 t 1 (V 1) * f0 t 2 (V 2) * f0 t 3 (V 3)) ∂(haarProd N 4) = _
  rw [show (fun V : Config N 4 => ∑ t : Idx4 N, (prodKernel N 4 β U V : ℂ) * (f0 t 0 (V 0) * f0 t 1 (V 1) * f0 t 2 (V 2) * f0 t 3 (V 3))) =
      fun V => ∑ t : Idx4 N, fK t 0 (V 0) * fK t 1 (V 1) * fK t 2 (V 2) * fK t 3 (V 3) from
      funext fun V => Finset.sum_congr rfl fun t _ => by simp only [fK, prodKernel, Fin.prod_univ_four, Complex.ofReal_mul]; ring,
    integral_finsetSum _ fun t _ => hInt (fK t) fun e =>
      (Complex.continuous_ofReal.comp (continuous_linkKernel_right N β _)).mul (by fin_cases e <;> exact hcont _ _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hEval (fK t)]; simp only [fK, f0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heig]; ring

/-- Standard 4-link plaquette endpoints (`0→1`, `1→2`, `3→2`, `0→3`) and square Wilson loops. -/
def squareSource : Fin 4 → Fin 4 := ![0, 1, 3, 0]
def squareTarget : Fin 4 → Fin 4 := ![1, 2, 2, 3]
def squareWilsonLoop (N : ℕ) (U : Config N 4) : ℂ := (U 0 * U 1 * (U 2)⁻¹ * (U 3)⁻¹).1.trace
def cyclicSquareWilsonLoop (N : ℕ) (U : Config N 4) : ℂ := (U 0 * U 1 * U 2 * U 3).1.trace

private lemma suN_trace_conj (N : ℕ) (g h : CompactSU N) : (h * g * h⁻¹).1.trace = g.1.trace := by
  change (h.1 * g.1 * h⁻¹.1).trace = g.1.trace
  rw [Matrix.trace_mul_cycle, show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]

/-- **All-`N` (`N ≥ 2`) 4-Link Square Wilson-Loop Benchmark.** -/
theorem transfer_square_wilson_loop {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    GaugeInvariant N 4 squareSource squareTarget (squareWilsonLoop N) ∧
      (∫ U, squareWilsonLoop N U ∂(haarProd N 4) = 0) ∧
      transfer N 4 β (squareWilsonLoop N) = ((fundEigenvalue N β : ℂ) ^ 4) • squareWilsonLoop N := by
  refine ⟨fun g U => ?_, loop4_mean_zero_and_transfer β ![fun x => x.1, fun x => x.1, fun x => x⁻¹.1, fun x => x⁻¹.1]
    (fun e i j => by fin_cases e <;> first | exact continuous_suN_entry N i j | exact (continuous_suN_entry N i j).comp continuous_inv)
    (integral_fund_entry_zero hN)
    (fun e U i j => by fin_cases e <;> first | exact linkTransfer_fund_entry hN β U i j | exact linkTransfer_fund_inv_entry hN β U i j)⟩
  unfold squareWilsonLoop
  rw [show gaugeAct N 4 squareSource squareTarget g U 0 * gaugeAct N 4 squareSource squareTarget g U 1 *
      (gaugeAct N 4 squareSource squareTarget g U 2)⁻¹ * (gaugeAct N 4 squareSource squareTarget g U 3)⁻¹ =
      g 0 * (U 0 * U 1 * (U 2)⁻¹ * (U 3)⁻¹) * (g 0)⁻¹ by
    simp only [gaugeAct, squareSource, squareTarget, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; group,
    suN_trace_conj]

/-- **All-`N` (`N ≥ 2`) Cyclically Oriented Square Wilson-Loop Benchmark.** -/
theorem transfer_cyclic_square_wilson_loop {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    GaugeInvariant N 4 id (fun e : Fin 4 => e + 1) (cyclicSquareWilsonLoop N) ∧
      (∫ U, cyclicSquareWilsonLoop N U ∂(haarProd N 4) = 0) ∧
      transfer N 4 β (cyclicSquareWilsonLoop N) = ((fundEigenvalue N β : ℂ) ^ 4) • cyclicSquareWilsonLoop N := by
  refine ⟨fun g U => ?_, loop4_mean_zero_and_transfer β (fun _ x => x.1)
    (fun _ i j => continuous_suN_entry N i j) (integral_fund_entry_zero hN)
    (fun _ U i j => linkTransfer_fund_entry hN β U i j)⟩
  unfold cyclicSquareWilsonLoop
  rw [show gaugeAct N 4 id (fun e : Fin 4 => e + 1) g U 0 * gaugeAct N 4 id (fun e : Fin 4 => e + 1) g U 1 *
      gaugeAct N 4 id (fun e : Fin 4 => e + 1) g U 2 * gaugeAct N 4 id (fun e : Fin 4 => e + 1) g U 3 =
      g 0 * (U 0 * U 1 * U 2 * U 3) * (g 0)⁻¹ by
    simp only [gaugeAct, id_eq, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]; group, suN_trace_conj]

/-- **Concrete `SU(3)` Yang–Mills (`N = 3`, the QCD gauge group) Square Wilson-Loop Benchmark** for every `β > 0`. -/
theorem su3_qcd_square_wilson_loop_benchmark {β : ℝ} (hβ : 0 < β) :
    GaugeInvariant 3 4 squareSource squareTarget (squareWilsonLoop 3) ∧
      (∫ U, squareWilsonLoop 3 U ∂(haarProd 3 4) = 0) ∧
      transfer 3 4 β (squareWilsonLoop 3) = ((fundEigenvalue 3 β : ℂ) ^ 4) • squareWilsonLoop 3 ∧
      (0 < fundEigenvalue 3 β ∧ fundEigenvalue 3 β ≤ 1 - Real.exp (-2 * β) ∧ 1 - Real.exp (-2 * β) < 1) ∧
      (0 < (fundEigenvalue 3 β) ^ 4 ∧ (fundEigenvalue 3 β) ^ 4 ≤ (1 - Real.exp (-2 * β)) ^ 4) ∧
      0 < universalMassGapLowerBound β := by
  have hsq := transfer_square_wilson_loop (N := 3) (by decide) β
  have hbd := fundEigenvalue_bounds (N := 3) (by decide) hβ
  exact ⟨hsq.1, hsq.2.1, hsq.2.2, hbd, ⟨pow_pos hbd.1 4, pow_le_pow_left₀ hbd.1.le hbd.2.1 4⟩, universalMassGapLowerBound_pos hβ⟩

/-- **Concrete `SU(2)` (`N = 2`) Square Wilson-Loop Benchmark** for every `β > 0`. -/
theorem su2_square_wilson_loop_benchmark {β : ℝ} (hβ : 0 < β) :
    GaugeInvariant 2 4 squareSource squareTarget (squareWilsonLoop 2) ∧
      (∫ U, squareWilsonLoop 2 U ∂(haarProd 2 4) = 0) ∧
      transfer 2 4 β (squareWilsonLoop 2) = ((fundEigenvalue 2 β : ℂ) ^ 4) • squareWilsonLoop 2 ∧
      (0 < fundEigenvalue 2 β ∧ fundEigenvalue 2 β ≤ 1 - Real.exp (-2 * β) ∧ 1 - Real.exp (-2 * β) < 1) ∧
      (0 < (fundEigenvalue 2 β) ^ 4 ∧ (fundEigenvalue 2 β) ^ 4 ≤ (1 - Real.exp (-2 * β)) ^ 4) ∧
      0 < universalMassGapLowerBound β := by
  have hsq := transfer_square_wilson_loop (N := 2) (by decide) β
  have hbd := fundEigenvalue_bounds (N := 2) (by decide) hβ
  exact ⟨hsq.1, hsq.2.1, hsq.2.2, hbd, ⟨pow_pos hbd.1 4, pow_le_pow_left₀ hbd.1.le hbd.2.1 4⟩, universalMassGapLowerBound_pos hβ⟩

/-- **Master Theorem for All-`N` (`N ≥ 2`) `SU(N)` Temporal-Plaquette Transfer Operator.** -/
theorem lattice_suN_temporal_transfer_master {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    (∀ U V : CompactSU N, Real.exp (-2 * β) ≤ linkKernel N β U V ∧ linkKernel N β U V ≤ Real.exp (2 * β)) ∧
    0 < universalMassGapLowerBound β ∧
    (∀ (L : ℕ) (F : Config N L → ℂ), Continuous F → (∫ U, F U ∂(haarProd N L) = 0) →
      (∫ U, ‖transfer N L β F U‖ ^ 2 ∂(haarProd N L) ≤
        (1 - Real.exp (-2 * β)) ^ 2 * ∫ U, ‖F U‖ ^ 2 ∂(haarProd N L)) ∧
      ∀ t : ℕ, Real.sqrt (∫ U, ‖(transfer N L β)^[t] F U‖ ^ 2 ∂(haarProd N L)) ≤
        Real.exp (-((t : ℝ) * universalMassGapLowerBound β)) *
          Real.sqrt (∫ U, ‖F U‖ ^ 2 ∂(haarProd N L))) ∧
    (∀ (L : ℕ) (V : Type) (src dst : Fin L → V) (F : Config N L → ℂ),
      GaugeInvariant N L src dst F → GaugeInvariant N L src dst (transfer N L β F)) ∧
    (∀ (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0),
      (∀ U, linkTransfer N β (suNSchurClassFn N hN lam) U =
        irrepEigenvalue hN lam hlam β * suNSchurClassFn N hN lam U) ∧
      (lam ≠ 0 → ‖irrepEigenvalue hN lam hlam β‖ ≤ 1 - Real.exp (-2 * β))) ∧
    (0 < fundEigenvalue N β ∧ fundEigenvalue N β ≤ 1 - Real.exp (-2 * β) ∧ 1 - Real.exp (-2 * β) < 1) ∧
    (GaugeInvariant N 4 squareSource squareTarget (squareWilsonLoop N) ∧
      (∫ U, squareWilsonLoop N U ∂(haarProd N 4) = 0) ∧
      transfer N 4 β (squareWilsonLoop N) = ((fundEigenvalue N β : ℂ) ^ 4) • squareWilsonLoop N) :=
  ⟨fun U V => linkKernel_bounds N hβ.le U V,
   universalMassGapLowerBound_pos hβ,
   fun L _ hF hmean => ⟨transfer_mean_zero_l2_contraction N L hβ.le hF hmean,
     fun t => transfer_iter_l2_exp_decay N L hβ hF hmean t⟩,
   fun L _ src dst _ hF => transfer_gaugeInvariant N L src dst β hF,
   fun lam hlam => ⟨linkTransfer_schurChar hN lam hlam β, fun hne => norm_irrepEigenvalue_le hN hlam hne hβ.le⟩,
   fundEigenvalue_bounds hN hβ,
   transfer_square_wilson_loop hN β⟩

end
end EverythingIsALie.LatticeGauge.SUNTemporal
