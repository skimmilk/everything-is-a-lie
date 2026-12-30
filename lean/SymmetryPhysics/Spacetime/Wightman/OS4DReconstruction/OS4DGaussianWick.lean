/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarDist
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite-Dimensional Gaussian Isserlis / Wick Theorem

Proves the finite-dimensional complex-linear Gaussian Wick theorem (`gaussian_wick_complex`) for
the standard i.i.d. `N(0, 1)` product Gaussian measure `stdGaussMeasure N` on `Fin N → ℝ`:

`∫ x, (∏ i : Fin n, ∑ a : Fin N, v i a * (x a : ℂ)) ∂(stdGaussMeasure N) =
   ∑ P : Pairing n, ∏ e : pairsOf P, ∑ a : Fin N, v e.1 a * v (P.1 e.1) a`.

The proof reduces `N`-dimensional linear forms via `Fintype.prod_sum` and fiberwise pairing
factorization to the 1D standard Gaussian moment identity
`∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) = (Fintype.card (Pairing k) : ℝ)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped NNReal ENNReal

noncomputable section

/-- Standard i.i.d. `N(0, 1)` Gaussian product probability measure on `Fin N → ℝ`. -/
def stdGaussMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => gaussianReal 0 1

instance (N : ℕ) : IsProbabilityMeasure (stdGaussMeasure N) := by
  unfold stdGaussMeasure; infer_instance

/-! ### Section 1: 1D Standard Gaussian Moments and Pairing Cardinality -/

lemma integrable_pow_stdGauss (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k) (gaussianReal 0 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (m + 1 : ℕ) (by simp)).integrable_norm_pow
      (by positivity)
    refine h.mono' (measurable_id.pow_const (m + 1)).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    simp [Real.norm_eq_abs]

private lemma tendsto_pow_mul_stdGaussPDF_zero (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ (k + 1) * gaussianPDFReal 0 1 t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => t ^ (k + 1) * gaussianPDFReal 0 1 t) atBot (𝓝 0) := by
  have hpdf (t : ℝ) : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp [gaussianPDFReal, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hbound (t : ℝ) (ht : 1 ≤ |t|) :
      ‖t ^ (k + 1) * gaussianPDFReal 0 1 t‖ ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ (k + 2) * ((k + 2).factorial : ℝ))) / t ^ 2 := by
    rw [hpdf, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hexp_pos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
    have hsum : (t ^ 2 / 2) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ Real.exp (t ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (t ^ 2 / 2) (by positivity) (k + 2)
    have hexp_le : Real.exp (-(t ^ 2) / 2) ≤ ((k + 2).factorial : ℝ) / (t ^ 2 / 2) ^ (k + 2) := by
      rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg,
        le_div_iff₀ (pow_pos (by nlinarith [sq_abs t] : 0 < t ^ 2 / 2) (k + 2))]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 2).factorial : ℝ))).mp hsum
      rw [← div_eq_inv_mul, div_le_iff₀ hexp_pos]; linarith
    have habs_le : |t| ^ (k + 1) ≤ (t ^ 2) ^ (k + 1) := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) (by nlinarith) (k + 1)
    have ht2_pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
    have ht_ne : t ≠ 0 := fun h => by subst h; simp at ht2_pos
    have hden : (t ^ 2 / 2) ^ (k + 2) = (t ^ 2) ^ (k + 2) / 2 ^ (k + 2) := by rw [div_pow]
    calc |t| ^ (k + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
        ≤ (t ^ 2) ^ (k + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            (((k + 2).factorial : ℝ) / (t ^ 2 / 2) ^ (k + 2))) := by gcongr
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ (k + 2) * ((k + 2).factorial : ℝ))) / t ^ 2 := by
          rw [hden]; field_simp [ht_ne]; ring
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ (k + 2) * ((k + 2).factorial : ℝ))
  have hsq_top : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hsq_bot : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
    have : (fun t : ℝ => t ^ 2) = (fun u : ℝ => u ^ 2) ∘ Neg.neg := funext fun t => by simp
    rw [this]; exact hsq_top.comp tendsto_neg_atBot_atTop
  refine ⟨squeeze_zero_norm'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          exact hbound t (by rwa [abs_of_nonneg (by linarith)]))
      ((tendsto_const_nhds (x := C)).div_atTop hsq_top),
    squeeze_zero_norm'
      (by filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
          exact hbound t (by rw [abs_of_nonpos (by linarith)]; linarith))
      ((tendsto_const_nhds (x := C)).div_atTop hsq_bot)⟩

lemma integral_stdGauss_pow_succ_succ (k : ℕ) :
    ∫ t : ℝ, t ^ (k + 2) ∂(gaussianReal 0 1) =
      (k + 1 : ℝ) * ∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) := by
  have hint (n : ℕ) : Integrable (fun t : ℝ => gaussianPDFReal 0 1 t * t ^ n) volume := by
    have h := integrable_pow_stdGauss n
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at h
    have hnn : gaussianPDF 0 1 = fun t => ((Real.toNNReal (gaussianPDFReal 0 1 t) : ℝ≥0) : ℝ≥0∞) := by
      ext t; simp [gaussianPDF, ENNReal.ofReal]
    rw [hnn, integrable_withDensity_iff_integrable_smul
      (measurable_gaussianPDFReal 0 1).real_toNNReal] at h
    refine h.congr (ae_of_all _ fun t => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 t)]
  have hpdf_deriv (t : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
    have hpdf : gaussianPDFReal 0 1 = fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2) := by
      funext s; simp [gaussianPDFReal, div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [hpdf]
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      simpa [mul_comm] using (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
    exact ((h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ (k + 1) * gaussianPDFReal 0 1 s)
      ((k + 1 : ℝ) * (gaussianPDFReal 0 1 t * t ^ k) - (gaussianPDFReal 0 1 t * t ^ (k + 2))) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 1)) ((k + 1 : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    exact (h1.mul (hpdf_deriv t)).congr_deriv (by rw [pow_succ, pow_succ]; ring)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (((hint k).const_mul (k + 1 : ℝ)).sub (hint (k + 2)))
    (tendsto_pow_mul_stdGaussPDF_zero k).2
    (tendsto_pow_mul_stdGaussPDF_zero k).1
  rw [sub_self, integral_sub ((hint k).const_mul _) (hint (k + 2)), integral_const_mul] at hftc
  have heq (n : ℕ) : ∫ t : ℝ, t ^ n ∂(gaussianReal 0 1) = ∫ t : ℝ, gaussianPDFReal 0 1 t * t ^ n := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun t => gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
  rw [heq (k + 2), heq k]; linarith

/-- Split `Fin 2 ⊕ Fin k ≃ Fin (k + 2)` placing `Sum.inl 0 ↦ 0` and `Sum.inl 1 ↦ j.succ`. -/
private def splitPairingEquiv {k : ℕ} (j : Fin (k + 1)) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => j.succ
    | Sum.inr i =>
      if h : i.1 < j.1 then ⟨i.1 + 1, by omega⟩
      else ⟨i.1 + 2, by omega⟩
  invFun r :=
    if h0 : r.1 = 0 then Sum.inl 0
    else if hj : r.1 = j.1 + 1 then Sum.inl 1
    else if hlt : r.1 < j.1 + 1 then Sum.inr ⟨r.1 - 1, by omega⟩
    else Sum.inr ⟨r.1 - 2, by omega⟩
  left_inv x := by
    rcases x with a | i
    · fin_cases a <;> simp
    · by_cases hij : i.1 < j.1
      · simp only [dif_pos hij]
        have h1 : ¬ i.1 + 1 = 0 := by omega
        have h2 : ¬ i.1 + 1 = j.1 + 1 := by omega
        have h3 : i.1 + 1 < j.1 + 1 := by omega
        simp only [dif_neg h1, dif_neg h2, dif_pos h3]
        simp
      · simp only [dif_neg hij]
        have h1 : ¬ i.1 + 2 = 0 := by omega
        have h2 : ¬ i.1 + 2 = j.1 + 1 := by omega
        have h3 : ¬ i.1 + 2 < j.1 + 1 := by omega
        simp only [dif_neg h1, dif_neg h2, dif_neg h3]
        simp
  right_inv r := by
    by_cases h0 : r.1 = 0
    · simp only [dif_pos h0]; exact Fin.ext h0.symm
    · by_cases hj : r.1 = j.1 + 1
      · simp only [dif_neg h0, dif_pos hj]; exact Fin.ext (by simp [hj])
      · by_cases hlt : r.1 < j.1 + 1
        · simp only [dif_neg h0, dif_neg hj, dif_pos hlt]
          have h1 : r.1 - 1 < j.1 := by omega
          simp only [dif_pos h1]
          exact Fin.ext (by dsimp only; omega)
        · simp only [dif_neg h0, dif_neg hj, dif_neg hlt]
          have h1 : ¬ r.1 - 2 < j.1 := by omega
          simp only [dif_neg h1]
          exact Fin.ext (by dsimp only; omega)

lemma card_pairing_zero : Fintype.card (Pairing 0) = 1 := by
  have huniq : ∀ P : Pairing 0, P = ⟨1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ :=
    fun P => Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, huniq⟩

lemma card_pairing_one : Fintype.card (Pairing 1) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun P => P.2.2 0 (Subsingleton.elim _ _)⟩

private lemma pairing_succ_succ_inr {k : ℕ} (P : Pairing (k + 2)) (i : Fin k) :
    let j : Fin (k + 1) := (P.1 0).pred (P.2.2 0)
    let e := splitPairingEquiv j
    ∃ i' : Fin k, (e.trans (P.1.trans e.symm)) (Sum.inr i) = Sum.inr i' := by
  intro j e
  have he0 : e (Sum.inl 0) = 0 := rfl
  have he1 : e (Sum.inl 1) = P.1 0 := by change j.succ = P.1 0; exact Fin.succ_pred _ _
  let σ0 : Equiv.Perm (Fin 2 ⊕ Fin k) := e.trans (P.1.trans e.symm)
  have hσ0_0 : σ0 (Sum.inl 0) = Sum.inl 1 := by
    change e.symm (P.1 (e (Sum.inl 0))) = Sum.inl 1
    rw [he0, ← he1, Equiv.symm_apply_apply]
  have hσ0_1 : σ0 (Sum.inl 1) = Sum.inl 0 := by
    change e.symm (P.1 (e (Sum.inl 1))) = Sum.inl 0
    rw [he1, P.2.1 0, ← he0, Equiv.symm_apply_apply]
  cases h : σ0 (Sum.inr i) with
  | inl a =>
    exfalso; fin_cases a
    · have := σ0.injective (h.trans hσ0_1.symm); cases this
    · have := σ0.injective (h.trans hσ0_0.symm); cases this
  | inr i' => exact ⟨i', rfl⟩

private def pairingSplitTo {k : ℕ} (P : Pairing (k + 2)) : Fin (k + 1) × Pairing k :=
  let j : Fin (k + 1) := (P.1 0).pred (P.2.2 0)
  let e := splitPairingEquiv j
  let qFun (i : Fin k) : Fin k := (pairing_succ_succ_inr P i).choose
  have hqSpec (i : Fin k) : (e.trans (P.1.trans e.symm)) (Sum.inr i) = Sum.inr (qFun i) :=
    (pairing_succ_succ_inr P i).choose_spec
  have hqInvol (i : Fin k) : qFun (qFun i) = i := by
    have h1 : (e.trans (P.1.trans e.symm)) ((e.trans (P.1.trans e.symm)) (Sum.inr i)) = Sum.inr i := by
      change e.symm (P.1 (e (e.symm (P.1 (e (Sum.inr i)))))) = Sum.inr i
      rw [Equiv.apply_symm_apply, P.2.1, Equiv.symm_apply_apply]
    rw [hqSpec, hqSpec] at h1
    exact Sum.inr.inj h1
  have hqNoFix (i : Fin k) : qFun i ≠ i := fun h => by
    have h1 : (e.trans (P.1.trans e.symm)) (Sum.inr i) = Sum.inr i := by rw [hqSpec, h]
    have h2 : P.1 (e (Sum.inr i)) = e (Sum.inr i) := by
      have := congr_arg e h1; simpa using this
    exact P.2.2 (e (Sum.inr i)) h2
  (j, ⟨⟨qFun, qFun, hqInvol, hqInvol⟩, hqInvol, hqNoFix⟩)

private def pairingSplitFrom {k : ℕ} (x : Fin (k + 1) × Pairing k) : Pairing (k + 2) :=
  let e := splitPairingEquiv x.1
  let τ : Equiv.Perm (Fin 2 ⊕ Fin k) := Equiv.Perm.sumCongr (Equiv.swap 0 1) x.2.1
  ⟨e.symm.trans (τ.trans e),
    fun r => by
      change e (τ (e.symm (e (τ (e.symm r))))) = r
      rw [Equiv.symm_apply_apply]
      have hτ2 (y : Fin 2 ⊕ Fin k) : τ (τ y) = y := by
        cases y with
        | inl a => fin_cases a <;> simp [τ]
        | inr i => simp [τ, x.2.2.1]
      rw [hτ2, Equiv.apply_symm_apply],
    fun r h => by
      have h1 : τ (e.symm r) = e.symm r := by
        have := congr_arg e.symm h; simpa using this
      cases hx : e.symm r with
      | inl a => rw [hx] at h1; fin_cases a <;> simp [τ] at h1
      | inr i => rw [hx] at h1; simp [τ] at h1; exact x.2.2.2 i h1⟩

lemma card_pairing_succ_succ (k : ℕ) :
    Fintype.card (Pairing (k + 2)) = (k + 1) * Fintype.card (Pairing k) := by
  have heq : Pairing (k + 2) ≃ Fin (k + 1) × Pairing k :=
    { toFun := pairingSplitTo
      invFun := pairingSplitFrom
      left_inv := fun P => by
        apply Subtype.ext; apply Equiv.ext; intro r
        let j : Fin (k + 1) := (P.1 0).pred (P.2.2 0)
        let e := splitPairingEquiv j
        have he0 : e (Sum.inl 0) = 0 := rfl
        have he1 : e (Sum.inl 1) = P.1 0 := by change j.succ = P.1 0; exact Fin.succ_pred _ _
        change e (Equiv.Perm.sumCongr (Equiv.swap 0 1) (pairingSplitTo P).2.1 (e.symm r)) = P.1 r
        cases hx : e.symm r with
        | inl a =>
          have hr : r = e (Sum.inl a) := by rw [← hx, Equiv.apply_symm_apply]
          fin_cases a
          · rw [hr]; simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
            change e (Sum.inl ((Equiv.swap 0 1) 0)) = P.1 (e (Sum.inl 0))
            rw [Equiv.swap_apply_left, he0, he1]
          · rw [hr]; simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
            change e (Sum.inl ((Equiv.swap 0 1) 1)) = P.1 (e (Sum.inl 1))
            rw [Equiv.swap_apply_right, he0, he1, P.2.1]
        | inr i =>
          have hr : r = e (Sum.inr i) := by rw [← hx, Equiv.apply_symm_apply]
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr]
          have hspec : (e.trans (P.1.trans e.symm)) (Sum.inr i) = Sum.inr ((pairingSplitTo P).2.1 i) :=
            (pairing_succ_succ_inr P i).choose_spec
          have h := congr_arg e hspec.symm
          simpa [hr] using h
      right_inv := fun ⟨j, Q⟩ => by
        have h0 : (splitPairingEquiv j).symm 0 = Sum.inl 0 := by
          rw [Equiv.symm_apply_eq]; rfl
        have hP0 : (pairingSplitFrom (j, Q)).1 0 = j.succ := by
          change splitPairingEquiv j (Equiv.Perm.sumCongr (Equiv.swap 0 1) Q.1 ((splitPairingEquiv j).symm 0)) = j.succ
          rw [h0]; simp [Equiv.Perm.sumCongr, splitPairingEquiv]
        have hj : (pairingSplitTo (pairingSplitFrom (j, Q))).1 = j := by
          change ((pairingSplitFrom (j, Q)).1 0).pred ((pairingSplitFrom (j, Q)).2.2 0) = j
          simp [hP0]
        apply Prod.ext hj
        apply Subtype.ext; apply Equiv.ext; intro i
        have hspec := (pairing_succ_succ_inr (pairingSplitFrom (j, Q)) i).choose_spec
        change (splitPairingEquiv (pairingSplitTo (pairingSplitFrom (j, Q))).1).symm
          ((pairingSplitFrom (j, Q)).1 (splitPairingEquiv (pairingSplitTo (pairingSplitFrom (j, Q))).1 (Sum.inr i))) =
          Sum.inr ((pairingSplitTo (pairingSplitFrom (j, Q))).2.1 i) at hspec
        rw [hj] at hspec
        have hval : (splitPairingEquiv j).symm ((pairingSplitFrom (j, Q)).1 (splitPairingEquiv j (Sum.inr i))) =
            Sum.inr (Q.1 i) := by
          change (splitPairingEquiv j).symm (splitPairingEquiv j
            (Equiv.Perm.sumCongr (Equiv.swap 0 1) Q.1 ((splitPairingEquiv j).symm (splitPairingEquiv j (Sum.inr i))))) = _
          simp [Equiv.Perm.sumCongr]
        rw [hval] at hspec
        exact (Sum.inr.inj hspec).symm }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin]

/-- Exact 1D standard Gaussian moment identity:
`∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) = (Fintype.card (Pairing k) : ℝ)`. -/
theorem integral_stdGauss_pow_eq_card_pairing :
    ∀ k : ℕ, ∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) = (Fintype.card (Pairing k) : ℝ)
  | 0 => by simp [card_pairing_zero]
  | 1 => by simp [card_pairing_one, integral_id_gaussianReal]
  | k + 2 => by
      rw [integral_stdGauss_pow_succ_succ, integral_stdGauss_pow_eq_card_pairing k,
        card_pairing_succ_succ, Nat.cast_mul]
      push_cast; ring

/-! ### Section 2: Fiberwise Pairing Count and Complex-Linear Gaussian Wick Theorem -/

private def fiberPairingTo {N n : ℕ} (α : Fin n → Fin N)
    (eFib : ∀ a : Fin N, { i : Fin n // α i = a } ≃ Fin (Fintype.card { i : Fin n // α i = a }))
    (P : { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i }) (a : Fin N) :
    Pairing (Fintype.card { i : Fin n // α i = a }) :=
  let σa : Equiv.Perm { i : Fin n // α i = a } :=
    { toFun := fun ⟨i, hi⟩ => ⟨P.1.1 i, (P.2 i).trans hi⟩
      invFun := fun ⟨i, hi⟩ => ⟨P.1.1 i, (P.2 i).trans hi⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (P.1.2.1 i)
      right_inv := fun ⟨i, _⟩ => Subtype.ext (P.1.2.1 i) }
  ⟨(eFib a).symm.trans (σa.trans (eFib a)),
    fun j => by
      change eFib a (σa ((eFib a).symm (eFib a (σa ((eFib a).symm j))))) = j
      rw [Equiv.symm_apply_apply]
      have h2 : σa (σa ((eFib a).symm j)) = (eFib a).symm j := Subtype.ext (P.1.2.1 _)
      rw [h2, Equiv.apply_symm_apply],
    fun j h => by
      have h1 : σa ((eFib a).symm j) = (eFib a).symm j := by
        have := congr_arg (eFib a).symm h; simpa using this
      exact P.1.2.2 _ (congr_arg Subtype.val h1)⟩

private def fiberPairingFrom {N n : ℕ} (α : Fin n → Fin N)
    (eFib : ∀ a : Fin N, { i : Fin n // α i = a } ≃ Fin (Fintype.card { i : Fin n // α i = a }))
    (Q : ∀ a : Fin N, Pairing (Fintype.card { i : Fin n // α i = a })) :
    { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i } :=
  let f (i : Fin n) : Fin n :=
    ((eFib (α i)).symm ((Q (α i)).1 (eFib (α i) ⟨i, rfl⟩))).1
  have hfα (i : Fin n) : α (f i) = α i :=
    ((eFib (α i)).symm ((Q (α i)).1 (eFib (α i) ⟨i, rfl⟩))).2
  have hfinvol (i : Fin n) : f (f i) = i := by
    let a := α i
    have hStep : ∀ (b : Fin N) (hb : b = a) (x : { j : Fin n // α j = b }),
        ((eFib b).symm ((Q b).1 (eFib b x))).1 =
        ((eFib a).symm ((Q a).1 (eFib a ⟨x.1, x.2.trans hb⟩))).1 := by
      intro b hb x; subst hb; rfl
    change ((eFib (α (f i))).symm ((Q (α (f i))).1 (eFib (α (f i)) ⟨f i, rfl⟩))).1 = i
    rw [hStep (α (f i)) (hfα i) ⟨f i, rfl⟩]
    have heqSub : (⟨f i, rfl.trans (hfα i)⟩ : { j : Fin n // α j = a }) =
        (eFib a).symm ((Q a).1 (eFib a ⟨i, rfl⟩)) := Subtype.ext rfl
    rw [heqSub, Equiv.apply_symm_apply, (Q a).2.1, Equiv.symm_apply_apply]
  have hfnofix (i : Fin n) : f i ≠ i := fun h => by
    have hsub : (eFib (α i)).symm ((Q (α i)).1 (eFib (α i) ⟨i, rfl⟩)) = ⟨i, rfl⟩ := Subtype.ext h
    have h2 : (Q (α i)).1 (eFib (α i) ⟨i, rfl⟩) = eFib (α i) ⟨i, rfl⟩ := by
      have := congr_arg (eFib (α i)) hsub; simpa using this
    exact (Q (α i)).2.2 _ h2
  ⟨⟨⟨f, f, hfinvol, hfinvol⟩, hfinvol, hfnofix⟩, hfα⟩

private lemma card_fiber_pairings_aux {N n : ℕ} (α : Fin n → Fin N)
    (eFib : ∀ a : Fin N, { i : Fin n // α i = a } ≃ Fin (Fintype.card { i : Fin n // α i = a })) :
    Fintype.card { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i } =
      ∏ a : Fin N, Fintype.card (Pairing (Fintype.card { i : Fin n // α i = a })) := by
  have heq : { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i } ≃
      (∀ a : Fin N, Pairing (Fintype.card { i : Fin n // α i = a })) :=
    { toFun := fiberPairingTo α eFib
      invFun := fiberPairingFrom α eFib
      left_inv := fun ⟨P, hα⟩ => Subtype.ext (Subtype.ext (Equiv.ext fun i => by
        change ((eFib (α i)).symm ((fiberPairingTo α eFib ⟨P, hα⟩ (α i)).1 (eFib (α i) ⟨i, rfl⟩))).1 = P.1 i
        have hstep : (fiberPairingTo α eFib ⟨P, hα⟩ (α i)).1 (eFib (α i) ⟨i, rfl⟩) =
            eFib (α i) ⟨P.1 i, hα i⟩ := by
          change eFib (α i) ⟨P.1 ((eFib (α i)).symm (eFib (α i) ⟨i, rfl⟩)).1, _⟩ = _
          simp only [Equiv.symm_apply_apply]
        rw [hstep, Equiv.symm_apply_apply]))
      right_inv := fun Q => funext fun a => Subtype.ext (Equiv.ext fun j => by
        let u := (eFib a).symm j
        have hStep : ∀ (b : Fin N) (hb : b = a) (x : { i : Fin n // α i = b }),
            ((eFib b).symm ((Q b).1 (eFib b x))).1 =
              ((eFib a).symm ((Q a).1 (eFib a ⟨x.1, x.2.trans hb⟩))).1 := by
          intro b hb x; subst hb; rfl
        have hval : (fiberPairingFrom α eFib Q).1.1 u.1 = ((eFib a).symm ((Q a).1 j)).1 := by
          change ((eFib (α u.1)).symm ((Q (α u.1)).1 (eFib (α u.1) ⟨u.1, rfl⟩))).1 = _
          rw [hStep (α u.1) u.2 ⟨u.1, rfl⟩]
          have hu : (⟨u.1, rfl.trans u.2⟩ : { i : Fin n // α i = a }) = (eFib a).symm j := Subtype.ext rfl
          rw [hu, Equiv.apply_symm_apply]
        change eFib a ⟨(fiberPairingFrom α eFib Q).1.1 u.1, _⟩ = (Q a).1 j
        have heq' : (⟨(fiberPairingFrom α eFib Q).1.1 u.1,
            ((fiberPairingFrom α eFib Q).2 u.1).trans u.2⟩ : { i : Fin n // α i = a }) =
            (eFib a).symm ((Q a).1 j) := Subtype.ext hval
        rw [heq', Equiv.apply_symm_apply]) }
  rw [Fintype.card_congr heq, Fintype.card_pi]

private lemma card_fiber_pairings {N n : ℕ} (α : Fin n → Fin N) :
    Fintype.card { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i } =
      ∏ a : Fin N, Fintype.card (Pairing (Fintype.card { i : Fin n // α i = a })) :=
  card_fiber_pairings_aux α fun _ => Fintype.equivFin _

private lemma gaussian_monomial_eq_card_pairings {N n : ℕ} (α : Fin n → Fin N) :
    ∫ x : Fin N → ℝ, (∏ i : Fin n, x (α i)) ∂(stdGaussMeasure N) =
      (Fintype.card { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i } : ℝ) := by
  have hfac (x : Fin N → ℝ) :
      ∏ i : Fin n, x (α i) =
        ∏ a : Fin N, (x a) ^ (Fintype.card { i : Fin n // α i = a }) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := α)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i => α i = a), x (α i) =
        ∏ _ ∈ Finset.univ.filter (fun i => α i = a), x a :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const, Fintype.card_subtype]
  simp_rw [hfac]
  unfold stdGaussMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N => gaussianReal 0 1)
    (f := fun (a : Fin N) (t : ℝ) => t ^ Fintype.card { i : Fin n // α i = a })]
  simp_rw [integral_stdGauss_pow_eq_card_pairing]
  rw [card_fiber_pairings α, Nat.cast_prod]

lemma integrable_gaussian_monomial_complex {N n : ℕ} (α : Fin n → Fin N) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin n, (x (α i) : ℂ)) (stdGaussMeasure N) := by
  have hfac (x : Fin N → ℝ) :
      (∏ i : Fin n, (x (α i) : ℂ)) =
        ∏ a : Fin N, ((x a : ℂ) ^ Fintype.card { i : Fin n // α i = a }) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := α)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i => α i = a), (x (α i) : ℂ) =
        ∏ _ ∈ Finset.univ.filter (fun i => α i = a), (x a : ℂ) :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const, Fintype.card_subtype]
  simp_rw [hfac, ← Complex.ofReal_pow]
  unfold stdGaussMeasure
  exact Integrable.fin_nat_prod (μ := fun _ : Fin N => gaussianReal 0 1)
    (f := fun (a : Fin N) (t : ℝ) => ((t ^ Fintype.card { i : Fin n // α i = a } : ℝ) : ℂ))
    fun a => (integrable_pow_stdGauss _).ofReal

/-- **Finite-Dimensional Complex-Linear Gaussian Isserlis / Wick Theorem:**
For every `N, n : ℕ` and complex coefficients `v : Fin n → Fin N → ℂ`,
`𝔼[∏ i, ∑ a, v i a * x_a] = ∑ P : Pairing n, ∏ e : pairsOf P, ∑ a, v e a * v (P e) a`. -/
theorem gaussian_wick_complex (N n : ℕ) (v : Fin n → Fin N → ℂ) :
    ∫ x : Fin N → ℝ, (∏ i : Fin n, ∑ a : Fin N, v i a * (x a : ℂ)) ∂(stdGaussMeasure N) =
      ∑ P : Pairing n, ∏ e : pairsOf P, ∑ a : Fin N, v e.1 a * v (P.1 e.1) a := by
  have hexp (x : Fin N → ℝ) :
      (∏ i : Fin n, ∑ a : Fin N, v i a * (x a : ℂ)) =
        ∑ α : Fin n → Fin N, (∏ i : Fin n, v i (α i)) * (∏ i : Fin n, (x (α i) : ℂ)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun α _ => (integrable_gaussian_monomial_complex α).const_mul _]
  have hterm (α : Fin n → Fin N) :
      ∫ x : Fin N → ℝ, (∏ i : Fin n, v i (α i)) * (∏ i : Fin n, (x (α i) : ℂ)) ∂(stdGaussMeasure N) =
        (∏ i : Fin n, v i (α i)) *
          ((Fintype.card { P : Pairing n // ∀ i : Fin n, α (P.1 i) = α i } : ℕ) : ℂ) := by
    rw [integral_const_mul]
    congr 1
    have hreal (x : Fin N → ℝ) : (∏ i : Fin n, (x (α i) : ℂ)) = ((∏ i : Fin n, x (α i) : ℝ) : ℂ) :=
      (Complex.ofReal_prod Finset.univ fun i => x (α i)).symm
    simp_rw [hreal]
    have hlift : (∫ x : Fin N → ℝ, ((∏ i : Fin n, x (α i) : ℝ) : ℂ) ∂(stdGaussMeasure N)) =
        ((∫ x : Fin N → ℝ, (∏ i : Fin n, x (α i)) ∂(stdGaussMeasure N) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hlift, gaussian_monomial_eq_card_pairings α]
    simp
  simp_rw [hterm]
  have hrhs : (∑ P : Pairing n, ∏ e : pairsOf P, ∑ a : Fin N, v e.1 a * v (P.1 e.1) a) =
      ∑ P : Pairing n, ∑ β : pairsOf P → Fin N, ∏ e : pairsOf P, (v e.1 (β e) * v (P.1 e.1) (β e)) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Fintype.prod_sum]
  rw [hrhs]
  have hbiject (P : Pairing n) :
      (∑ β : pairsOf P → Fin N, ∏ e : pairsOf P, (v e.1 (β e) * v (P.1 e.1) (β e))) =
        ∑ α ∈ Finset.univ.filter (fun α : Fin n → Fin N => ∀ i : Fin n, α (P.1 i) = α i),
          ∏ i : Fin n, v i (α i) := by
    let lift (β : pairsOf P → Fin N) (r : Fin n) : Fin N :=
      if h : r ∈ pairsOf P then β ⟨r, h⟩
      else β ⟨P.1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hnot : ¬ r < P.1 r := fun hr => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        rw [P.2.1 r]; exact (pairing_either_lt P r).resolve_left hnot⟩⟩
    refine Finset.sum_bij (fun β _ => lift β) ?_ ?_ ?_ ?_
    · intro β _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      by_cases h : r ∈ pairsOf P
      · have hnot : P.1 r ∉ pairsOf P := fun h' =>
          Finset.disjoint_left.mp (pairsOf_disjoint P) h' (Finset.mem_image_of_mem P.1 h)
        dsimp only [lift]; rw [dif_pos h, dif_neg hnot]; congr 1; exact Subtype.ext (P.2.1 r)
      · have hp : P.1 r ∈ pairsOf P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnot : ¬ r < P.1 r := fun hr => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
          rw [P.2.1 r]; exact (pairing_either_lt P r).resolve_left hnot⟩
        dsimp only [lift]; rw [dif_neg h, dif_pos hp]
    · intro β₁ _ β₂ _ h
      funext e
      have := congr_fun h e.1
      simpa [lift, dif_pos e.2] using this
    · intro α hα
      have hαP := (Finset.mem_filter.mp hα).2
      refine ⟨fun e => α e.1, Finset.mem_univ _, funext fun r => ?_⟩
      dsimp only [lift]; split_ifs with hr
      · rfl
      · exact hαP r
    · intro β _
      have hpart := pairsOf_partition P
      conv_rhs => rw [hpart]
      rw [Finset.prod_union (pairsOf_disjoint P),
        Finset.prod_image (fun _ _ _ _ h => P.1.injective h), ← Finset.prod_mul_distrib,
        ← Finset.prod_coe_sort (pairsOf P)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hnot : P.1 e.1 ∉ pairsOf P := fun h' =>
        Finset.disjoint_left.mp (pairsOf_disjoint P) h' (Finset.mem_image_of_mem P.1 e.2)
      dsimp only [lift]; rw [dif_pos e.2, dif_neg hnot]
      congr 1; exact congr_arg (v (P.1 e.1)) (congr_arg β (Subtype.ext (P.2.1 e.1))).symm
  simp_rw [hbiject, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
