/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Foundations.RGAndLikelihood.MeasurementUncertainty
import EverythingIsALie.Foundations.Occam.PrefixFreeKraft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Detector-Level Binned Event-Count Likelihood, Forward Folding, and Poisson Deviance

1. `DetectorResponseModel nTrue nReco`: forward response folding `foldCounts`, positivity
   preservation, total expected count conservation, output-side `paramsOn` data-processing
   inequality, and exact `paramsOn`/`predictionsOn` invariance under invertible response matrices.
2. Exact Baker–Cousins (1984) binned Poisson deviance (`poissonTerm`, `poissonDeviance`):
   Gibbs/KL nonnegativity, strict zero characterization (`poissonDeviance n ν = 0 ↔ n = ν`),
   sharp `max`/`min` algebraic bounds, and computable rational sandwich certificates
   (`ratPoissonDevLower`, `ratPoissonDevUpper`).
3. Binned Pearson `χ²`, Neyman `χ²`, and systematic-covariance `χ²`, bin-by-bin bracketing of
   `poissonTerm` between Pearson and Neyman terms, exact profile-systematic `anisoBox` inclusion,
   `countBox` Lebesgue volume bounds, and prefix-free MDL chance-fit bounds.
4. Master theorem (`detector_binned_likelihood_master`) and concrete 2-bin / 3-bin sanity checks.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
/-! ## 1. Detector Forward Response Folding and Parameter Data-Processing Inequality -/

/-- Forward detector response model mapping `nTrue` truth-level cross-section bins to `nReco`
reconstructed event-count bins via response matrix `R`, luminosity `L > 0`, and background `bkg`. -/
structure DetectorResponseModel (nTrue nReco : ℕ) where
  response : Matrix (Fin nReco) (Fin nTrue) ℝ
  response_nonneg : ∀ i j, 0 ≤ response i j
  col_eff_le_one : ∀ j, ∑ i : Fin nReco, response i j ≤ 1
  lumi : ℝ
  lumi_pos : 0 < lumi
  bkg : Fin nReco → ℝ
  bkg_nonneg : ∀ i, 0 ≤ bkg i

/-- Forward folding map `σ ↦ L · (R σ) + bkg` producing expected reconstructed bin counts. -/
def DetectorResponseModel.foldCounts {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) (sigma : Fin nTrue → ℝ) : Fin nReco → ℝ :=
  fun i => D.lumi * (∑ j : Fin nTrue, D.response i j * sigma j) + D.bkg i

theorem DetectorResponseModel.foldCounts_eq_affine {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) (sigma : Fin nTrue → ℝ) :
    D.foldCounts sigma = D.lumi • (D.response *ᵥ sigma) + D.bkg :=
  funext fun i => by simp [DetectorResponseModel.foldCounts, Matrix.mulVec, dotProduct]

theorem DetectorResponseModel.foldCounts_nonneg {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) {sigma : Fin nTrue → ℝ}
    (hsigma : ∀ j, 0 ≤ sigma j) (i : Fin nReco) : 0 ≤ D.foldCounts sigma i :=
  add_nonneg (mul_nonneg D.lumi_pos.le
    (Finset.sum_nonneg fun j _ => mul_nonneg (D.response_nonneg i j) (hsigma j))) (D.bkg_nonneg i)

/-- Positivity preservation when every bin has either positive expected signal or background. -/
theorem DetectorResponseModel.foldCounts_pos {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) {sigma : Fin nTrue → ℝ} (hsigma : ∀ j, 0 ≤ sigma j)
    (hpos : ∀ i, 0 < ∑ j : Fin nTrue, D.response i j * sigma j ∨ 0 < D.bkg i) (i : Fin nReco) :
    0 < D.foldCounts sigma i := by
  dsimp [DetectorResponseModel.foldCounts]
  rcases hpos i with hsig | hbkg
  · exact add_pos_of_pos_of_nonneg (mul_pos D.lumi_pos hsig) (D.bkg_nonneg i)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg D.lumi_pos.le
      (Finset.sum_nonneg fun j _ => mul_nonneg (D.response_nonneg i j) (hsigma j))) hbkg

/-- Positivity preservation when every reconstructed bin has strictly positive background. -/
theorem DetectorResponseModel.foldCounts_pos_of_bkg_pos {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) {sigma : Fin nTrue → ℝ} (hsigma : ∀ j, 0 ≤ sigma j)
    (hbkg : ∀ i, 0 < D.bkg i) (i : Fin nReco) : 0 < D.foldCounts sigma i :=
  D.foldCounts_pos hsigma (fun j => Or.inr (hbkg j)) i

/-- Total expected reconstructed count conservation bound (`∑ᵢ Rᵢⱼ ≤ 1` attenuates total signal). -/
theorem DetectorResponseModel.sum_foldCounts_le {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) {sigma : Fin nTrue → ℝ} (hsigma : ∀ j, 0 ≤ sigma j) :
    ∑ i : Fin nReco, D.foldCounts sigma i ≤
      D.lumi * (∑ j : Fin nTrue, sigma j) + ∑ i : Fin nReco, D.bkg i := by
  have hswap : ∑ i : Fin nReco, (∑ j : Fin nTrue, D.response i j * sigma j) =
      ∑ j : Fin nTrue, (∑ i : Fin nReco, D.response i j) * sigma j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hle : ∑ j : Fin nTrue, (∑ i : Fin nReco, D.response i j) * sigma j ≤
      ∑ j : Fin nTrue, sigma j :=
    Finset.sum_le_sum fun j _ => by simpa using mul_le_mul_of_nonneg_right (D.col_eff_le_one j) (hsigma j)
  calc ∑ i : Fin nReco, D.foldCounts sigma i
      = D.lumi * (∑ i : Fin nReco, ∑ j : Fin nTrue, D.response i j * sigma j) + ∑ i, D.bkg i := by
          simp only [DetectorResponseModel.foldCounts, Finset.sum_add_distrib, Finset.mul_sum]
    _ = D.lumi * (∑ j : Fin nTrue, (∑ i : Fin nReco, D.response i j) * sigma j) + ∑ i, D.bkg i := by
          rw [hswap]
    _ ≤ D.lumi * (∑ j : Fin nTrue, sigma j) + ∑ i : Fin nReco, D.bkg i := by gcongr; exact D.lumi_pos.le

theorem DetectorResponseModel.foldCounts_differentiable {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) : Differentiable ℝ D.foldCounts := by
  let L : Obs nTrue →L[ℝ] Obs nReco := D.lumi • LinearMap.toContinuousLinearMap (Matrix.mulVecLin D.response)
  have h : D.foldCounts = fun sigma => L sigma + D.bkg := funext fun sigma => by rw [D.foldCounts_eq_affine]; rfl
  exact h ▸ L.differentiable.add (differentiable_const D.bkg)

/-- **Output-side parameter data-processing inequality:** detector folding never creates
parameters for any theory cross-section map. -/
theorem DetectorResponseModel.paramsOn_foldCounts_le {α : Type*} {nTrue nReco : ℕ}
    (D : DetectorResponseModel nTrue nReco) (σ : α → Obs nTrue) (S : Set α) :
    paramsOn (D.foldCounts ∘ σ) S ≤ paramsOn σ S := by
  unfold paramsOn; rw [Set.image_comp]; exact paramDim_image_le (σ '' S) D.foldCounts_differentiable

/-- Explicit affine unfolding map `y ↦ L⁻¹ · R⁻¹ (y - bkg)` for a square detector response. -/
noncomputable def DetectorResponseModel.unfoldCounts {n : ℕ}
    (D : DetectorResponseModel n n) (y : Obs n) : Obs n :=
  D.lumi⁻¹ • (D.response⁻¹ *ᵥ (y - D.bkg))

theorem DetectorResponseModel.unfoldCounts_differentiable {n : ℕ}
    (D : DetectorResponseModel n n) : Differentiable ℝ D.unfoldCounts := by
  let L : Obs n →L[ℝ] Obs n := D.lumi⁻¹ • LinearMap.toContinuousLinearMap (Matrix.mulVecLin D.response⁻¹)
  have h : D.unfoldCounts = fun y => L (y - D.bkg) := funext fun _ => rfl
  exact h ▸ L.differentiable.comp (differentiable_id.sub (differentiable_const D.bkg))

theorem DetectorResponseModel.unfoldCounts_foldCounts {n : ℕ}
    (D : DetectorResponseModel n n) (hdet : D.response.det ≠ 0) (sigma : Obs n) :
    D.unfoldCounts (D.foldCounts sigma) = sigma := by
  rw [D.foldCounts_eq_affine, DetectorResponseModel.unfoldCounts, add_sub_cancel_right,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul D.response (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec,
    smul_smul, inv_mul_cancel₀ D.lumi_pos.ne', one_smul]

theorem DetectorResponseModel.foldCounts_unfoldCounts {n : ℕ}
    (D : DetectorResponseModel n n) (hdet : D.response.det ≠ 0) (y : Obs n) :
    D.foldCounts (D.unfoldCounts y) = y := by
  rw [D.foldCounts_eq_affine, DetectorResponseModel.unfoldCounts, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D.response (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ D.lumi_pos.ne', one_smul, sub_add_cancel]

/-- **Invertible detector response invariance:** an invertible square response matrix preserves
both `paramsOn` and `predictionsOn` identically. -/
theorem DetectorResponseModel.paramsOn_foldCounts_eq {α : Type*} {n : ℕ}
    (D : DetectorResponseModel n n) (hdet : D.response.det ≠ 0) (σ : α → Obs n) (S : Set α) :
    paramsOn (D.foldCounts ∘ σ) S = paramsOn σ S := by
  unfold paramsOn; rw [Set.image_comp]
  exact paramDim_image_eq_of_inverse (σ '' S) D.foldCounts_differentiable
    D.unfoldCounts_differentiable (fun y _ => D.unfoldCounts_foldCounts hdet y)

theorem DetectorResponseModel.predictionsOn_foldCounts_eq {α : Type*} {n : ℕ}
    (D : DetectorResponseModel n n) (hdet : D.response.det ≠ 0) (σ : α → Obs n) (S : Set α) :
    predictionsOn (D.foldCounts ∘ σ) S = predictionsOn σ S := by
  unfold predictionsOn; rw [D.paramsOn_foldCounts_eq hdet]

/-! ## 2. Exact Baker–Cousins (1984) Binned Poisson Deviance and Rational Certificates -/

/-- Single-bin Baker–Cousins Poisson deviance `2 (ν - n + n log(n / ν))` (limit `2 ν` at `0`). -/
noncomputable def poissonTerm (obs pred : ℝ) : ℝ :=
  if obs = 0 then 2 * pred else 2 * (pred - obs + obs * Real.log (obs / pred))

/-- Total Baker–Cousins binned Poisson deviance `D(n ‖ ν) = ∑ᵢ poissonTerm (n i) (ν i)`. -/
noncomputable def poissonDeviance {k : ℕ} (n ν : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, poissonTerm (n i) (ν i)

/-- Exact Gibbs / KL nonnegativity of a single Poisson deviance bin term. -/
theorem poissonTerm_nonneg {obs pred : ℝ} (hobs : 0 ≤ obs) (hpred : 0 < pred) :
    0 ≤ poissonTerm obs pred := by
  unfold poissonTerm; split_ifs with h0
  · linarith
  · have hpos : 0 < obs := lt_of_le_of_ne hobs (Ne.symm h0)
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpred hpos)) hpos.le
    have h2 : obs * (pred / obs - 1) = pred - obs := by field_simp
    rw [show Real.log (obs / pred) = -Real.log (pred / obs) by rw [← inv_div, Real.log_inv]]
    linarith

/-- Strict zero characterization: `poissonTerm obs pred = 0 ↔ obs = pred` for `obs ≥ 0, pred > 0`. -/
theorem poissonTerm_eq_zero_iff {obs pred : ℝ} (hobs : 0 ≤ obs) (hpred : 0 < pred) :
    poissonTerm obs pred = 0 ↔ obs = pred := by
  constructor
  · intro hz; unfold poissonTerm at hz; split_ifs at hz with h0
    · linarith
    · have hpos : 0 < obs := lt_of_le_of_ne hobs (Ne.symm h0)
      rw [show Real.log (obs / pred) = -Real.log (pred / obs) by rw [← inv_div, Real.log_inv]] at hz
      by_contra hne
      have hratio : pred / obs ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hpos.ne').mp h1).symm
      have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hpred hpos) hratio) hpos
      have h2 : obs * (pred / obs - 1) = pred - obs := by field_simp
      linarith
  · rintro rfl; unfold poissonTerm; rw [if_neg hpred.ne', div_self hpred.ne', Real.log_one]; ring

theorem poissonDeviance_nonneg {k : ℕ} {n ν : Fin k → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hν : ∀ i, 0 < ν i) : 0 ≤ poissonDeviance n ν :=
  Finset.sum_nonneg fun i _ => poissonTerm_nonneg (hn i) (hν i)

theorem poissonDeviance_self {k : ℕ} {ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i) :
    poissonDeviance ν ν = 0 :=
  Finset.sum_eq_zero fun i _ => (poissonTerm_eq_zero_iff (hν i).le (hν i)).mpr rfl

/-- Exact zero characterization for total Baker–Cousins deviance: `D(n ‖ ν) = 0 ↔ n = ν`. -/
theorem poissonDeviance_eq_zero_iff {k : ℕ} {n ν : Fin k → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hν : ∀ i, 0 < ν i) : poissonDeviance n ν = 0 ↔ n = ν := by
  unfold poissonDeviance
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => poissonTerm_nonneg (hn i) (hν i))]
  exact ⟨fun h => funext fun i => (poissonTerm_eq_zero_iff (hn i) (hν i)).mp (h i (Finset.mem_univ i)),
    fun h i _ => (poissonTerm_eq_zero_iff (hn i) (hν i)).mpr (congrFun h i)⟩

/-! ### Calculus Monotonicity Lemmas for Sharp Rational Sandwich Bounds -/

private lemma kl_aux_g1_monotone :
    MonotoneOn (fun x : ℝ => (x - 1) ^ 2 / 2 - (x - 1 - Real.log x)) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / 2 - (t - 1 - Real.log t)) ((x - 1) ^ 2 / x) x :=
    fun x hx => by
      have hx0 : x ≠ 0 := ne_of_gt hx
      refine (((((hasDerivAt_id x).sub_const 1).pow 2).div_const 2).sub
        (((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx0))).congr_deriv ?_
      simp only [id]; field_simp; ring
  exact monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hxpos : 0 < x := interior_subset hx
      rw [(hderiv x hxpos).deriv]; exact div_nonneg (sq_nonneg _) hxpos.le)

private lemma kl_aux_g2_antitone :
    AntitoneOn (fun x : ℝ => (x - 1) ^ 2 / (2 * x) - (x - 1 - Real.log x)) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / (2 * t) - (t - 1 - Real.log t))
        (-((x - 1) ^ 2 / (2 * x ^ 2))) x := fun x hx => by
      have hx0 : x ≠ 0 := ne_of_gt hx
      have hd1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (x - 1) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const 1).pow 2
      have hd2 : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
      refine ((hd1.div hd2 (mul_ne_zero two_ne_zero hx0)).sub
        (((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx0))).congr_deriv ?_
      field_simp; ring
  exact antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hxpos : 0 < x := interior_subset hx
      rw [(hderiv x hxpos).deriv]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))

private lemma kl_g1_scale {obs pred : ℝ} (hobs : 0 < obs) :
    2 * obs * ((pred / obs - 1) ^ 2 / 2 - (pred / obs - 1 - Real.log (pred / obs))) =
      (obs - pred) ^ 2 / obs - poissonTerm obs pred := by
  unfold poissonTerm; rw [if_neg hobs.ne', show Real.log (obs / pred) = -Real.log (pred / obs) by
    rw [← inv_div, Real.log_inv]]; field_simp; ring

private lemma kl_g2_scale {obs pred : ℝ} (hobs : 0 < obs) (hpred : 0 < pred) :
    2 * obs * ((pred / obs - 1) ^ 2 / (2 * (pred / obs)) - (pred / obs - 1 - Real.log (pred / obs))) =
      (obs - pred) ^ 2 / pred - poissonTerm obs pred := by
  unfold poissonTerm; rw [if_neg hobs.ne', show Real.log (obs / pred) = -Real.log (pred / obs) by
    rw [← inv_div, Real.log_inv]]; field_simp; ring

/-- Sharp algebraic rational lower bound: `(obs - pred)² / max obs pred ≤ poissonTerm obs pred`. -/
theorem poissonTerm_ge_sq_div_max {obs pred : ℝ} (hobs : 0 ≤ obs) (hpred : 0 < pred) :
    (obs - pred) ^ 2 / max obs pred ≤ poissonTerm obs pred := by
  by_cases h0 : obs = 0
  · subst h0; rw [max_eq_right hpred.le]; unfold poissonTerm; rw [if_pos rfl]
    have : (0 - pred) ^ 2 / pred = pred := by field_simp; ring
    linarith
  · have hpos : 0 < obs := lt_of_le_of_ne hobs (Ne.symm h0)
    have hx : 0 < pred / obs := div_pos hpred hpos
    have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
    rcases le_total (pred / obs) 1 with hx1 | hx1
    · rw [max_eq_left ((div_le_one hpos).mp hx1)]
      have hg := kl_aux_g1_monotone hx h1 hx1; dsimp only at hg
      rw [show (1 - 1 : ℝ) ^ 2 / 2 - (1 - 1 - Real.log 1) = 0 by simp] at hg
      linarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 2 * obs), kl_g1_scale (pred := pred) hpos]
    · rw [max_eq_right ((one_le_div hpos).mp hx1)]
      have hg := kl_aux_g2_antitone h1 hx hx1; dsimp only at hg
      rw [show (1 - 1 : ℝ) ^ 2 / (2 * 1) - (1 - 1 - Real.log 1) = 0 by simp] at hg
      linarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 2 * obs), kl_g2_scale hpos hpred]

/-- Sharp algebraic rational upper bound: `poissonTerm obs pred ≤ (obs - pred)² / min obs pred`. -/
theorem poissonTerm_le_sq_div_min {obs pred : ℝ} (hobs : 0 < obs) (hpred : 0 < pred) :
    poissonTerm obs pred ≤ (obs - pred) ^ 2 / min obs pred := by
  have hx : 0 < pred / obs := div_pos hpred hobs
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
  rcases le_total (pred / obs) 1 with hx1 | hx1
  · rw [min_eq_right ((div_le_one hobs).mp hx1)]
    have hg := kl_aux_g2_antitone hx h1 hx1; dsimp only at hg
    rw [show (1 - 1 : ℝ) ^ 2 / (2 * 1) - (1 - 1 - Real.log 1) = 0 by simp] at hg
    linarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 2 * obs), kl_g2_scale hobs hpred]
  · rw [min_eq_left ((one_le_div hobs).mp hx1)]
    have hg := kl_aux_g1_monotone h1 hx hx1; dsimp only at hg
    rw [show (1 - 1 : ℝ) ^ 2 / 2 - (1 - 1 - Real.log 1) = 0 by simp] at hg
    linarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 2 * obs), kl_g1_scale (pred := pred) hobs]

/-- Computable rational lower/upper bin bounds (exact `2 * pred` at `0`) and total certificates. -/
def ratPoissonTermLower (obs pred : ℚ) : ℚ :=
  if obs = 0 then 2 * pred else (obs - pred) ^ 2 / max obs pred

def ratPoissonTermUpper (obs pred : ℚ) : ℚ :=
  if obs = 0 then 2 * pred else (obs - pred) ^ 2 / min obs pred

def ratPoissonDevLower {k : ℕ} (n ν : Fin k → ℚ) : ℚ := ∑ i : Fin k, ratPoissonTermLower (n i) (ν i)

def ratPoissonDevUpper {k : ℕ} (n ν : Fin k → ℚ) : ℚ := ∑ i : Fin k, ratPoissonTermUpper (n i) (ν i)

theorem ratPoissonTerm_sandwich {obs pred : ℚ} (hobs : 0 ≤ obs) (hpred : 0 < pred) :
    (ratPoissonTermLower obs pred : ℝ) ≤ poissonTerm (obs : ℝ) (pred : ℝ) ∧
      poissonTerm (obs : ℝ) (pred : ℝ) ≤ (ratPoissonTermUpper obs pred : ℝ) := by
  by_cases h0 : obs = 0
  · subst h0; simp [ratPoissonTermLower, ratPoissonTermUpper, poissonTerm]
  · have hposR : (0 : ℝ) < (obs : ℝ) := Rat.cast_pos.mpr (lt_of_le_of_ne hobs (Ne.symm h0))
    have hpredR : (0 : ℝ) < (pred : ℝ) := Rat.cast_pos.mpr hpred
    simp only [ratPoissonTermLower, ratPoissonTermUpper, if_neg h0, Rat.cast_div, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_max, Rat.cast_min]
    exact ⟨poissonTerm_ge_sq_div_max hposR.le hpredR, poissonTerm_le_sq_div_min hposR hpredR⟩

/-- **Computable rational sandwich certificate:** `ratPoissonDevLower n ν` and
`ratPoissonDevUpper n ν` bracket the exact transcendental Baker–Cousins Poisson deviance. -/
theorem ratPoissonDev_sandwich {k : ℕ} {n ν : Fin k → ℚ}
    (hn : ∀ i, 0 ≤ n i) (hν : ∀ i, 0 < ν i) :
    (ratPoissonDevLower n ν : ℝ) ≤ poissonDeviance (fun i => (n i : ℝ)) (fun i => (ν i : ℝ)) ∧
      poissonDeviance (fun i => (n i : ℝ)) (fun i => (ν i : ℝ)) ≤ (ratPoissonDevUpper n ν : ℝ) := by
  unfold ratPoissonDevLower ratPoissonDevUpper poissonDeviance; push_cast
  exact ⟨Finset.sum_le_sum fun i _ => (ratPoissonTerm_sandwich (hn i) (hν i)).1,
    Finset.sum_le_sum fun i _ => (ratPoissonTerm_sandwich (hn i) (hν i)).2⟩

/-! ## 3. Binned Pearson / Neyman / Systematic `χ²` and Binned MDL Chance-Fit Bounds -/

/-- Binned Pearson `χ²` (`∑ (nᵢ - νᵢ)² / νᵢ`) and Neyman `χ²` (`∑ (nᵢ - νᵢ)² / nᵢ`). -/
noncomputable def binnedPearsonChi2 {k : ℕ} (n ν : Fin k → ℝ) : ℝ := ∑ i : Fin k, (n i - ν i) ^ 2 / ν i

noncomputable def binnedNeymanChi2 {k : ℕ} (n ν : Fin k → ℝ) : ℝ := ∑ i : Fin k, (n i - ν i) ^ 2 / n i

/-- Binned systematic-covariance `χ²` with Poisson variances `νᵢ` and unit-Gaussian nuisances `θ`. -/
noncomputable def binnedSystematicChi2 {k m : ℕ} (n ν : Fin k → ℝ)
    (Δ : Matrix (Fin k) (Fin m) ℝ) (θ : Fin m → ℝ) : ℝ :=
  (∑ i : Fin k, (n i - (ν i + ∑ a : Fin m, Δ i a * θ a)) ^ 2 / ν i) + ∑ a : Fin m, (θ a) ^ 2

/-- Diagonal Poisson statistical `Measurement` centered at `ν` with standard deviations `√νᵢ`. -/
noncomputable def poissonStatMeasurement {k : ℕ} (ν : Fin k → ℝ) (hν : ∀ i, 0 < ν i) : Measurement k :=
  ⟨ν, fun i => Real.sqrt (ν i), fun i => Real.sqrt_pos.mpr (hν i)⟩

theorem binnedPearsonChi2_eq_chi2 {k : ℕ} (n ν : Fin k → ℝ) (hν : ∀ i, 0 < ν i) :
    binnedPearsonChi2 n ν = chi2 (poissonStatMeasurement ν hν) n :=
  Finset.sum_congr rfl fun i _ => by simp [poissonStatMeasurement, div_pow, Real.sq_sqrt (hν i).le]

theorem binnedPearsonChi2_nonneg {k : ℕ} {n ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i) :
    0 ≤ binnedPearsonChi2 n ν := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hν i).le

theorem binnedNeymanChi2_nonneg {k : ℕ} {n ν : Fin k → ℝ} (hn : ∀ i, 0 < n i) :
    0 ≤ binnedNeymanChi2 n ν := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hn i).le

/-- Every positive-count Baker–Cousins bin term is bracketed between the Pearson and Neyman terms. -/
theorem poissonTerm_between_pearson_neyman {obs pred : ℝ} (hobs : 0 < obs) (hpred : 0 < pred) :
    min ((obs - pred) ^ 2 / pred) ((obs - pred) ^ 2 / obs) ≤ poissonTerm obs pred ∧
      poissonTerm obs pred ≤ max ((obs - pred) ^ 2 / pred) ((obs - pred) ^ 2 / obs) := by
  have hlo := poissonTerm_ge_sq_div_max hobs.le hpred; have hhi := poissonTerm_le_sq_div_min hobs hpred
  rcases le_total obs pred with h | h
  · rw [max_eq_right h] at hlo; rw [min_eq_left h] at hhi
    exact ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩
  · rw [max_eq_left h] at hlo; rw [min_eq_right h] at hhi
    exact ⟨le_trans (min_le_right _ _) hlo, le_trans hhi (le_max_left _ _)⟩

theorem binnedSystematicChi2_nonneg {k m : ℕ} {n ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    (Δ : Matrix (Fin k) (Fin m) ℝ) (θ : Fin m → ℝ) : 0 ≤ binnedSystematicChi2 n ν Δ θ :=
  add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hν i).le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem binnedSystematicChi2_zero {k m : ℕ} (n ν : Fin k → ℝ) (Δ : Matrix (Fin k) (Fin m) ℝ) :
    binnedSystematicChi2 n ν Δ 0 = binnedPearsonChi2 n ν := by simp [binnedSystematicChi2, binnedPearsonChi2]

theorem binnedSystematicChi2_eq_zero_iff {k m : ℕ} {n ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    (Δ : Matrix (Fin k) (Fin m) ℝ) (θ : Fin m → ℝ) :
    binnedSystematicChi2 n ν Δ θ = 0 ↔ n = ν ∧ θ = 0 := by
  constructor
  · intro hz
    have hs1 : 0 ≤ ∑ i : Fin k, (n i - (ν i + ∑ a : Fin m, Δ i a * θ a)) ^ 2 / ν i :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hν i).le
    have h2 : ∑ a : Fin m, (θ a) ^ 2 = 0 := by
      have hs2 : 0 ≤ ∑ a : Fin m, (θ a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold binnedSystematicChi2 at hz; linarith
    have hθ : θ = 0 := funext fun a =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 a (Finset.mem_univ a))
    subst hθ; rw [binnedSystematicChi2_zero] at hz
    refine ⟨funext fun i => ?_, rfl⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => div_nonneg (sq_nonneg _) (hν j).le).mp hz i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right (hν i).ne'))
  · rintro ⟨rfl, rfl⟩; simp [binnedSystematicChi2]

/-- Exact marginalization inequality for systematic nuisance parameters: total stat+syst variance
`νᵢ + ∑ₐ Δᵢₐ²` bounds `(nᵢ - νᵢ)²` directly by `binnedSystematicChi2 n ν Δ θ`. -/
theorem sq_div_stat_add_syst_le_binnedSystematicChi2 {k m : ℕ} {n ν : Fin k → ℝ}
    (hν : ∀ i, 0 < ν i) (Δ : Matrix (Fin k) (Fin m) ℝ) (θ : Fin m → ℝ) (i : Fin k) :
    (n i - ν i) ^ 2 / (ν i + ∑ a : Fin m, (Δ i a) ^ 2) ≤ binnedSystematicChi2 n ν Δ θ := by
  set u : ℝ := n i - (ν i + ∑ a : Fin m, Δ i a * θ a)
  have hvpos : 0 < ν i + ∑ a : Fin m, (Δ i a) ^ 2 :=
    add_pos_of_pos_of_nonneg (hν i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin m => Δ i a) θ
  have hcross : 0 ≤ (∑ a : Fin m, (Δ i a * u - ν i * θ a) ^ 2) / ν i :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hν i).le
  have hexpand : (∑ a : Fin m, (Δ i a * u - ν i * θ a) ^ 2) / ν i =
      (∑ a : Fin m, (Δ i a) ^ 2) * (u ^ 2 / ν i) - 2 * u * (∑ a : Fin m, Δ i a * θ a) +
        ν i * (∑ a : Fin m, (θ a) ^ 2) := by
    have hsum : ∑ a : Fin m, (Δ i a * u - ν i * θ a) ^ 2 =
        (∑ a : Fin m, (Δ i a) ^ 2) * u ^ 2 - 2 * ν i * u * (∑ a : Fin m, Δ i a * θ a) +
          (ν i) ^ 2 * (∑ a : Fin m, (θ a) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow, ← Finset.sum_mul,
        ← Finset.mul_sum]
      congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; have hne := (hν i).ne'; field_simp
  have hprod : (n i - ν i) ^ 2 ≤
      (u ^ 2 / ν i + ∑ a : Fin m, (θ a) ^ 2) * (ν i + ∑ a : Fin m, (Δ i a) ^ 2) := by
    have hu : ν i * (u ^ 2 / ν i) = u ^ 2 := mul_div_cancel₀ _ (hν i).ne'
    rw [show n i - ν i = u + ∑ a : Fin m, Δ i a * θ a by dsimp [u]; ring]
    nlinarith [hcs, hcross, hexpand, hu]
  have hle := Finset.single_le_sum (f := fun j : Fin k => (n j - (ν j + ∑ a : Fin m, Δ j a * θ a)) ^ 2 / ν j)
    (fun j _ => div_nonneg (sq_nonneg _) (hν j).le) (Finset.mem_univ i)
  exact ((div_le_iff₀ hvpos).mpr hprod).trans (by unfold binnedSystematicChi2; linarith)

/-- Pre-registered coordinate count box `∏ᵢ [loᵢ, hiᵢ] ⊆ Obs k`. -/
def countBox {k : ℕ} (lo hi : Fin k → ℝ) : Set (Obs k) := Set.univ.pi fun i => Set.Icc (lo i) (hi i)

/-- Exact Lebesgue volume of a pre-registered count box `countBox lo hi`. -/
theorem volume_countBox {k : ℕ} {lo hi : Fin k → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    volume (countBox lo hi) = ENNReal.ofReal (∏ i : Fin k, (hi i - lo i)) := by
  unfold countBox; change (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]; simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (hle i)]

/-- The Pearson `χ² ≤ τ²` acceptance region sits inside `anisoBox ν (fun i => τ * √(ν i))`. -/
theorem binnedPearson_accept_subset_anisoBox {k : ℕ} {ν : Fin k → ℝ}
    (hν : ∀ i, 0 < ν i) {τ : ℝ} (hτ : 0 ≤ τ) :
    {n : Obs k | binnedPearsonChi2 n ν ≤ τ ^ 2} ⊆ anisoBox ν (fun i => τ * Real.sqrt (ν i)) :=
  fun n hn => chi2Ellipsoid_subset_confBox (poissonStatMeasurement ν hν) hτ
    (by show chi2 (poissonStatMeasurement ν hν) n ≤ τ ^ 2; rwa [← binnedPearsonChi2_eq_chi2 n ν hν])

/-- The profiled systematic `χ² ≤ τ²` acceptance region sits inside the stat+syst `anisoBox`. -/
theorem binnedSystematic_accept_subset_anisoBox {k m : ℕ} {ν : Fin k → ℝ}
    (hν : ∀ i, 0 < ν i) (Δ : Matrix (Fin k) (Fin m) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    {n : Obs k | ∃ θ : Fin m → ℝ, binnedSystematicChi2 n ν Δ θ ≤ τ ^ 2} ⊆
      anisoBox ν (fun i => τ * Real.sqrt (ν i + ∑ a : Fin m, (Δ i a) ^ 2)) := by
  intro n ⟨θ, hθ⟩ i; set v := ν i + ∑ a : Fin m, (Δ i a) ^ 2
  have hvpos : 0 < v := add_pos_of_pos_of_nonneg (hν i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : (n i - ν i) ^ 2 ≤ (τ * Real.sqrt v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hvpos.le]
    exact (div_le_iff₀ hvpos).mp ((sq_div_stat_add_syst_le_binnedSystematicChi2 hν Δ θ i).trans hθ)
  nlinarith [sq_abs (n i - ν i), abs_nonneg (n i - ν i), mul_nonneg hτ (Real.sqrt_nonneg v)]

/-- Nonnegative counts accepted under Baker–Cousins `poissonDeviance n ν ≤ τ²` lie inside an
explicit `anisoBox` of half-width `τ √νᵢ + τ²`. -/
theorem poissonDeviance_accept_subset_anisoBox {k : ℕ} {ν : Fin k → ℝ}
    (hν : ∀ i, 0 < ν i) {τ : ℝ} (hτ : 0 ≤ τ) :
    {n : Obs k | (∀ i, 0 ≤ n i) ∧ poissonDeviance n ν ≤ τ ^ 2} ⊆
      anisoBox ν (fun i => τ * Real.sqrt (ν i) + τ ^ 2) := by
  intro n ⟨hn, hdev⟩ i
  have hterm := (Finset.single_le_sum (fun j _ => poissonTerm_nonneg (hn j) (hν j)) (Finset.mem_univ i)).trans hdev
  have hsq : (n i - ν i) ^ 2 ≤ τ ^ 2 * max (n i) (ν i) :=
    (div_le_iff₀ (lt_of_lt_of_le (hν i) (le_max_right _ _))).mp
      ((poissonTerm_ge_sq_div_max (hn i) (hν i)).trans hterm)
  rcases le_total (n i) (ν i) with hle | hle
  · rw [max_eq_right hle] at hsq
    have hsq' : (n i - ν i) ^ 2 ≤ (τ * Real.sqrt (ν i)) ^ 2 := by rwa [mul_pow, Real.sq_sqrt (hν i).le]
    have h1 : |n i - ν i| ≤ τ * Real.sqrt (ν i) := by
      nlinarith [sq_abs (n i - ν i), abs_nonneg (n i - ν i), mul_nonneg hτ (Real.sqrt_nonneg (ν i))]
    linarith [sq_nonneg τ]
  · rw [max_eq_left hle] at hsq; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hsq_rt : (Real.sqrt (ν i)) ^ 2 = ν i := Real.sq_sqrt (hν i).le
    have hnonneg : 0 ≤ τ * Real.sqrt (ν i) := mul_nonneg hτ (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg τ]

/-- Closed-form Lebesgue volume bound on `{n | binnedPearsonChi2 n ν ≤ τ²}`. -/
theorem volume_binnedPearson_accept_le {k : ℕ} {ν : Fin k → ℝ}
    (hν : ∀ i, 0 < ν i) {τ : ℝ} (hτ : 0 ≤ τ) :
    volume {n : Obs k | binnedPearsonChi2 n ν ≤ τ ^ 2} ≤
      ENNReal.ofReal ((2 * τ) ^ k * ∏ i : Fin k, Real.sqrt (ν i)) :=
  (measure_mono (binnedPearson_accept_subset_anisoBox hν hτ)).trans_eq
    (volume_confBox (poissonStatMeasurement ν hν) hτ)

/-- **Closed-form binned chance-fit volume fraction inside a pre-registered count box:**
`Vol(B ∩ {χ²_Pearson ≤ τ²}) / Vol(B) ≤ ∏ᵢ (2 τ √νᵢ / (hiᵢ - loᵢ))`. -/
theorem binnedPearson_chance_fit_fraction_le {k : ℕ} {lo hi ν : Fin k → ℝ}
    (hlt : ∀ i, lo i < hi i) (hν : ∀ i, 0 < ν i) {τ : ℝ} (hτ : 0 ≤ τ) :
    volume (countBox lo hi ∩ {n : Obs k | binnedPearsonChi2 n ν ≤ τ ^ 2}) /
        volume (countBox lo hi) ≤
      ENNReal.ofReal (∏ i : Fin k, (2 * τ * Real.sqrt (ν i) / (hi i - lo i))) := by
  have hnum := (measure_mono (Set.inter_subset_right (s := countBox lo hi))).trans
    (volume_binnedPearson_accept_le hν hτ)
  rw [volume_countBox (fun i => (hlt i).le)]
  refine (ENNReal.div_le_div_right hnum _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Finset.prod_pos fun i _ => sub_pos.mpr (hlt i))]
  congr 1; rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **Binned MDL prefix-free chance-fit bound:** if every winning binned model `m` in a
prefix-free menu has certified rational count-box fraction `p m < α₀ · 2^(-L(m))`, then the
union chance-fit probability mass across all winners stays strictly below `α₀`. -/
theorem binned_mdl_chance_fit_le_alpha {α : Type*} [DecidableEq α] {k : ℕ}
    (E : PrefixFreeEncoder α) {α₀ : ℚ} (hα : 0 < α₀) {menu winners : List α}
    (hndM : menu.Nodup) (hsub : ∀ m ∈ winners, m ∈ menu) {lo hi : Fin k → ℝ}
    (hlt : ∀ i, lo i < hi i) (ν : α → Fin k → ℝ) (hν : ∀ m ∈ winners, ∀ i, 0 < ν m i)
    {τ : ℝ} (hτ : 0 ≤ τ) (p : α → ℚ) (hp_nn : ∀ m ∈ winners, 0 ≤ p m)
    (hp_lt : ∀ m ∈ winners, p m < alphaShare E α₀ m)
    (hp_cert : ∀ m ∈ winners, ∏ i : Fin k, (2 * τ * Real.sqrt (ν m i) / (hi i - lo i)) ≤ (p m : ℝ)) :
    volume (countBox lo hi ∩ ⋃ m ∈ winners, {n : Obs k | binnedPearsonChi2 n (ν m) ≤ τ ^ 2}) /
        volume (countBox lo hi) ≤ ENNReal.ofReal ((α₀ - remainingAlphaOf E α₀ menu : ℚ) : ℝ) ∧
    volume (countBox lo hi ∩ ⋃ m ∈ winners, {n : Obs k | binnedPearsonChi2 n (ν m) ≤ τ ^ 2}) /
        volume (countBox lo hi) < ENNReal.ofReal (α₀ : ℝ) :=
  measure_iUnion_le_alpha_of_prefixFree E hα hndM hsub (countBox lo hi)
    (fun m => {n : Obs k | binnedPearsonChi2 n (ν m) ≤ τ ^ 2}) p hp_nn hp_lt fun m hm =>
      (binnedPearson_chance_fit_fraction_le hlt (hν m hm) hτ).trans (ENNReal.ofReal_le_ofReal (hp_cert m hm))

/-! ## 4. Master Theorem and Concrete 2-Bin / 3-Bin Sanity Checks -/

/-- **Master theorem for detector-level binned event-count likelihoods.** -/
theorem detector_binned_likelihood_master {α : Type*} {nTrue nReco k m : ℕ}
    (D : DetectorResponseModel nTrue nReco) (Dsq : DetectorResponseModel nTrue nTrue)
    (hdet : Dsq.response.det ≠ 0) (σ : α → Obs nTrue) (S : Set α)
    {sigma0 : Fin nTrue → ℝ} (hsigma0 : ∀ j, 0 ≤ sigma0 j) (hbkg0 : ∀ i, 0 < D.bkg i)
    {nQ νQ : Fin k → ℚ} (hnQ : ∀ i, 0 ≤ nQ i) (hνQ : ∀ i, 0 < νQ i)
    {lo hi ν : Fin k → ℝ} (hlt : ∀ i, lo i < hi i) (hν : ∀ i, 0 < ν i)
    (Δ : Matrix (Fin k) (Fin m) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ i, 0 < D.foldCounts sigma0 i) ∧
    (∑ i : Fin nReco, D.foldCounts sigma0 i ≤ D.lumi * (∑ j, sigma0 j) + ∑ i, D.bkg i) ∧
    paramsOn (D.foldCounts ∘ σ) S ≤ paramsOn σ S ∧ paramsOn (Dsq.foldCounts ∘ σ) S = paramsOn σ S ∧
    (0 ≤ poissonDeviance (fun i => (nQ i : ℝ)) (fun i => (νQ i : ℝ)) ∧
      ((ratPoissonDevLower nQ νQ : ℝ) ≤ poissonDeviance (fun i => (nQ i : ℝ)) (fun i => (νQ i : ℝ)) ∧
        poissonDeviance (fun i => (nQ i : ℝ)) (fun i => (νQ i : ℝ)) ≤ (ratPoissonDevUpper nQ νQ : ℝ))) ∧
    ({n : Obs k | ∃ θ : Fin m → ℝ, binnedSystematicChi2 n ν Δ θ ≤ τ ^ 2} ⊆
      anisoBox ν (fun i => τ * Real.sqrt (ν i + ∑ a : Fin m, (Δ i a) ^ 2))) ∧
    (volume (countBox lo hi ∩ {n : Obs k | binnedPearsonChi2 n ν ≤ τ ^ 2}) / volume (countBox lo hi) ≤
      ENNReal.ofReal (∏ i : Fin k, (2 * τ * Real.sqrt (ν i) / (hi i - lo i)))) :=
  ⟨fun i => D.foldCounts_pos_of_bkg_pos hsigma0 hbkg0 i, D.sum_foldCounts_le hsigma0,
   D.paramsOn_foldCounts_le σ S, Dsq.paramsOn_foldCounts_eq hdet σ S,
   ⟨poissonDeviance_nonneg (fun i => Rat.cast_nonneg.mpr (hnQ i))
      (fun i => Rat.cast_pos.mpr (hνQ i)), ratPoissonDev_sandwich hnQ hνQ⟩,
   binnedSystematic_accept_subset_anisoBox hν Δ hτ, binnedPearson_chance_fit_fraction_le hlt hν hτ⟩

/-- Concrete 2-bin invertible detector response matrix (`80%` diagonal, `10%` migration). -/
noncomputable def exampleDetector2 : DetectorResponseModel 2 2 where
  response := ![![(4 : ℝ) / 5, 1 / 10], ![1 / 10, 4 / 5]]
  response_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  col_eff_le_one := fun j => by fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  lumi := 10; lumi_pos := by norm_num
  bkg := ![1, 2]; bkg_nonneg := fun i => by fin_cases i <;> norm_num

/-- Sanity check (2-bin): invertible detector response, zero deviance at `n = ν = (10, 20)`,
and tight rational bracket `8/15 ≤ D((12, 18) ‖ (10, 20)) ≤ 28/45`. -/
theorem sanity_two_bin_detector_and_deviance :
    exampleDetector2.response.det ≠ 0 ∧ (∀ i, 0 < exampleDetector2.foldCounts ![2, 3] i) ∧
    poissonDeviance (![10, 20] : Fin 2 → ℝ) (![10, 20] : Fin 2 → ℝ) = 0 ∧ (0 : ℝ) < (8 / 15 : ℚ) ∧
    ((8 / 15 : ℚ) : ℝ) ≤ poissonDeviance (![12, 18] : Fin 2 → ℝ) (![10, 20] : Fin 2 → ℝ) ∧
    poissonDeviance (![12, 18] : Fin 2 → ℝ) (![10, 20] : Fin 2 → ℝ) ≤ ((28 / 45 : ℚ) : ℝ) := by
  have hdet : exampleDetector2.response.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [exampleDetector2]; norm_num
  have hpos : ∀ i, 0 < exampleDetector2.foldCounts ![2, 3] i := exampleDetector2.foldCounts_pos_of_bkg_pos
    (fun j => by fin_cases j <;> norm_num) (fun i => by fin_cases i <;> norm_num [exampleDetector2])
  have hzero : poissonDeviance (![10, 20] : Fin 2 → ℝ) (![10, 20] : Fin 2 → ℝ) = 0 :=
    poissonDeviance_self (fun i => by fin_cases i <;> norm_num)
  let nQ : Fin 2 → ℚ := ![12, 18]; let νQ : Fin 2 → ℚ := ![10, 20]
  have hs := ratPoissonDev_sandwich (n := nQ) (ν := νQ)
    (fun i => by fin_cases i <;> norm_num [nQ]) (fun i => by fin_cases i <;> norm_num [νQ])
  have hlo : ratPoissonDevLower nQ νQ = 8 / 15 := by simp [ratPoissonDevLower, ratPoissonTermLower, Fin.sum_univ_two, nQ, νQ]; norm_num
  have hhi : ratPoissonDevUpper nQ νQ = 28 / 45 := by simp [ratPoissonDevUpper, ratPoissonTermUpper, Fin.sum_univ_two, nQ, νQ]; norm_num
  have hN : (fun i => (nQ i : ℝ)) = (![12, 18] : Fin 2 → ℝ) := funext fun i => by fin_cases i <;> norm_num [nQ]
  have hV : (fun i => (νQ i : ℝ)) = (![10, 20] : Fin 2 → ℝ) := funext fun i => by fin_cases i <;> norm_num [νQ]
  rw [hlo, hhi, hN, hV] at hs; exact ⟨hdet, hpos, hzero, by norm_num, hs.1, hs.2⟩

/-- Sanity check (3-bin, including a zero-count bin): exact zero at `n = ν = (2, 10, 25)` and
tight rational sandwich `17/3 ≤ D((0, 15, 25) ‖ (2, 10, 25)) ≤ 13/2`. -/
theorem sanity_three_bin_zero_count_deviance :
    poissonDeviance (![2, 10, 25] : Fin 3 → ℝ) (![2, 10, 25] : Fin 3 → ℝ) = 0 ∧ (0 : ℝ) < (17 / 3 : ℚ) ∧
    ((17 / 3 : ℚ) : ℝ) ≤ poissonDeviance (![0, 15, 25] : Fin 3 → ℝ) (![2, 10, 25] : Fin 3 → ℝ) ∧
    poissonDeviance (![0, 15, 25] : Fin 3 → ℝ) (![2, 10, 25] : Fin 3 → ℝ) ≤ ((13 / 2 : ℚ) : ℝ) := by
  have hzero : poissonDeviance (![2, 10, 25] : Fin 3 → ℝ) (![2, 10, 25] : Fin 3 → ℝ) = 0 :=
    poissonDeviance_self (fun i => by fin_cases i <;> norm_num)
  let nQ : Fin 3 → ℚ := ![0, 15, 25]; let νQ : Fin 3 → ℚ := ![2, 10, 25]
  have hs := ratPoissonDev_sandwich (n := nQ) (ν := νQ)
    (fun i => by fin_cases i <;> norm_num [nQ]) (fun i => by fin_cases i <;> norm_num [νQ])
  have hlo : ratPoissonDevLower nQ νQ = 17 / 3 := by simp [ratPoissonDevLower, ratPoissonTermLower, Fin.sum_univ_three, nQ, νQ]; norm_num
  have hhi : ratPoissonDevUpper nQ νQ = 13 / 2 := by simp [ratPoissonDevUpper, ratPoissonTermUpper, Fin.sum_univ_three, nQ, νQ]; norm_num
  have hN : (fun i => (nQ i : ℝ)) = (![0, 15, 25] : Fin 3 → ℝ) := funext fun i => by fin_cases i <;> norm_num [nQ]
  have hV : (fun i => (νQ i : ℝ)) = (![2, 10, 25] : Fin 3 → ℝ) := funext fun i => by fin_cases i <;> norm_num [νQ]
  rw [hlo, hhi, hN, hV] at hs; exact ⟨hzero, by norm_num, hs.1, hs.2⟩

end EverythingIsALie.Foundations.RGAndLikelihood