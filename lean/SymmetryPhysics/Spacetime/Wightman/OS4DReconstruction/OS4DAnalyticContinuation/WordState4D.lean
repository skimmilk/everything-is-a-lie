/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.WightmanHermitian4D

/-!
# Regularized Borchers-Word OS States and Multi-Parameter Boundary Pairings

Constructs the Bochner-integrated regularized OS Hilbert-space states `osTupleState4D` and
`osWordState4D` smeared against arbitrary scalar Borchers words `w : ScalarWord` at imaginary-time
shift `δ > 0` and bump width `ε ∈ (0, 1]`, together with their multi-parameter forward-tube
boundary pairing `wordEtaPairing`:

1. `norm_regStateShift4D_tuple_le` & `integrable_osTupleState4D_integrand`: uniform polynomial norm
   bound in `‖x‖` and Bochner integrability of the smeared regularized state integrand.
2. `wordEtaPairing`, `wordEtaPairing_zero`, and `tendsto_wordEtaPairing_zero`: multi-parameter
   forward-tube boundary pairing converging to `evalSchwingerList (osWightmanDist E) (scalarWordAdj w₁ ++ w₂)`
   as `(δ₁, δ₂) → (0⁺, 0⁺)`.
3. `integral_prod_tubeLaplace_eq_etaVal`: difference-variable Fubini identity equating full-space
   Lebesgue integration against `tubeLaplace` to `tubeLaplaceEtaVal` on `diffMarginal`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-! ### Coordinate Helpers and Polynomial Norm Bound for `regStateShift4D` -/

/-- Complex time-difference coordinates `w j = δ - i (x_{j+1}⁰ - x_j⁰)` for a tuple `x`. -/
def tupleTimeCoord {d : ℕ} (δ : ℝ) (x : Fin (d + 1) → Momentum) : Fin d → ℂ :=
  fun j => (δ : ℂ) - I * ((x j.succ 0 - x j.castSucc 0 : ℝ) : ℂ)

/-- Spatial difference coordinates `y j a = x_{j+1}^a - x_j^a` for a tuple `x`. -/
def tupleSpaceCoord {d : ℕ} (x : Fin (d + 1) → Momentum) : Fin d → Fin 3 → ℝ :=
  fun j a => x j.succ a.succ - x j.castSucc a.succ

lemma tupleTimeCoord_re {d : ℕ} (δ : ℝ) (x : Fin (d + 1) → Momentum) (j : Fin d) :
    (tupleTimeCoord δ x j).re = δ := by simp [tupleTimeCoord]

lemma tupleTimeCoord_mem_rightPolytube {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin (d + 1) → Momentum) :
    tupleTimeCoord δ x ∈ RightPolytube (Fin d) := fun j => by rw [tupleTimeCoord_re]; exact hδ

lemma norm_tupleTimeCoord_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin (d + 1) → Momentum) :
    ‖tupleTimeCoord δ x‖ ≤ δ + 2 * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
    unfold tupleTimeCoord
    have h1 : |x j.succ 0| ≤ ‖x‖ :=
      (show |x j.succ 0| ≤ ‖x j.succ‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x j.succ) 0).trans
        (norm_le_pi_norm x j.succ)
    have h2 : |x j.castSucc 0| ≤ ‖x‖ :=
      (show |x j.castSucc 0| ≤ ‖x j.castSucc‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x j.castSucc) 0).trans
        (norm_le_pi_norm x j.castSucc)
    calc ‖(δ : ℂ) - I * ((x j.succ 0 - x j.castSucc 0 : ℝ) : ℂ)‖
        ≤ ‖(δ : ℂ)‖ + ‖I * ((x j.succ 0 - x j.castSucc 0 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = δ + |x j.succ 0 - x j.castSucc 0| := by
          rw [Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ δ + 2 * ‖x‖ := by linarith [abs_sub (x j.succ 0) (x j.castSucc 0)]

lemma norm_tupleSpaceCoord_le {d : ℕ} (x : Fin (d + 1) → Momentum) :
    ‖tupleSpaceCoord x‖ ≤ 2 * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => by
      unfold tupleSpaceCoord; rw [Real.norm_eq_abs]
      have h1 : |x j.succ a.succ| ≤ ‖x‖ :=
        (show |x j.succ a.succ| ≤ ‖x j.succ‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x j.succ) a.succ).trans
          (norm_le_pi_norm x j.succ)
      have h2 : |x j.castSucc a.succ| ≤ ‖x‖ :=
        (show |x j.castSucc a.succ| ≤ ‖x j.castSucc‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x j.castSucc) a.succ).trans
          (norm_le_pi_norm x j.castSucc)
      linarith [abs_sub (x j.succ a.succ) (x j.castSucc a.succ)]

/-- Uniform polynomial norm bound in `‖x‖` for `regStateShift4D` at Minkowski-shifted times. -/
lemma norm_regStateShift4D_tuple_le (E : OS1975SchwingerSystem4D) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ x : Fin (d + 1) → Momentum,
        ‖regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) (fun a => x 0 a.succ)
            (tupleTimeCoord δ x) (tupleSpaceCoord x)‖ ≤ C * (1 + ‖x‖) ^ P := by
  obtain ⟨C₀, P₀, Q₀, hC₀_nn, hbd⟩ := norm_bumpConvTube4D_le E (d + d + 1)
  let M : ℝ := 1 + C₀ * (3 + δ + 4) ^ P₀ * (1 + (min δ 1)⁻¹) ^ Q₀
  refine ⟨M, P₀, by positivity, fun {ε} hε hε1 x => ?_⟩
  set v := regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) (fun a => x 0 a.succ)
    (tupleTimeCoord δ x) (tupleSpaceCoord x)
  have hs_re : 0 < ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)).re := by simp; linarith
  have hsq : ‖v‖ ^ 2 = ‖⟪v, v⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hinner := inner_regStateShift4D_eq_bumpConv E hε hε1 hε hε1 hs_re hs_re
    (fun a => x 0 a.succ) (fun a => x 0 a.succ)
    (tupleTimeCoord_mem_rightPolytube hδ x) (tupleTimeCoord_mem_rightPolytube hδ x)
    (tupleSpaceCoord x) (tupleSpaceCoord x)
  have hsum_s : star ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) + ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) = (δ : ℂ) := by
    simp only [map_sub, map_div₀, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]; ring
  have hε_le1 : ∀ k, seamEps d d ε ε k ≤ 1 := fun k => by unfold seamEps; split_ifs <;> exact hε1
  have hre_ge : ∀ j, δ ≤ (seamJoinTime d d (star ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) +
      ((δ / 2 : ℂ) - I * (x 0 0 : ℂ))) (fun j => star (tupleTimeCoord δ x j))
      (tupleTimeCoord δ x) j).re := fun j => by rw [hsum_s]; unfold seamJoinTime; split_ifs <;> simp [tupleTimeCoord]
  have hnorm_w : ‖seamJoinTime d d (star ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) +
      ((δ / 2 : ℂ) - I * (x 0 0 : ℂ))) (fun j => star (tupleTimeCoord δ x j))
      (tupleTimeCoord δ x)‖ ≤ δ + 2 * ‖x‖ := by
    rw [hsum_s]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold seamJoinTime; split_ifs
    · rw [norm_star]; exact (norm_le_pi_norm _ _).trans (norm_tupleTimeCoord_le hδ x)
    · rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]; linarith [norm_nonneg x]
    · exact (norm_le_pi_norm _ _).trans (norm_tupleTimeCoord_le hδ x)
  have hnorm_y : ‖seamJoinSpace d d ((fun a => x 0 a.succ) - (fun a => x 0 a.succ))
      (tupleSpaceCoord x) (tupleSpaceCoord x)‖ ≤ 2 * ‖x‖ := by
    rw [sub_self]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    unfold seamJoinSpace; split_ifs
    · rw [Pi.neg_apply, norm_neg]
      exact ((norm_le_pi_norm (tupleSpaceCoord x ⟨d - 1 - j.1, by omega⟩) a).trans
        (norm_le_pi_norm (tupleSpaceCoord x) _)).trans (norm_tupleSpaceCoord_le x)
    · simp only [Pi.zero_apply, norm_zero]; positivity
    · exact ((norm_le_pi_norm (tupleSpaceCoord x ⟨j.1 - d - 1, by omega⟩) a).trans
        (norm_le_pi_norm (tupleSpaceCoord x) _)).trans (norm_tupleSpaceCoord_le x)
  have hbump := hbd (seamEps_pos hε hε) hε_le1 (fun j => lt_of_lt_of_le hδ (hre_ge j))
    (seamJoinSpace d d ((fun a => x 0 a.succ) - (fun a => x 0 a.succ)) (tupleSpaceCoord x) (tupleSpaceCoord x))
    hδ hre_ge
  have h3 : 3 + ‖seamJoinTime d d (star ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) +
      ((δ / 2 : ℂ) - I * (x 0 0 : ℂ))) (fun j => star (tupleTimeCoord δ x j))
      (tupleTimeCoord δ x)‖ + ‖seamJoinSpace d d ((fun a => x 0 a.succ) - (fun a => x 0 a.succ))
      (tupleSpaceCoord x) (tupleSpaceCoord x)‖ ≤ (3 + δ + 4) * (1 + ‖x‖) := by nlinarith [norm_nonneg x, hδ]
  have hsq_le : ‖v‖ ^ 2 ≤ C₀ * (3 + δ + 4) ^ P₀ * (1 + (min δ 1)⁻¹) ^ Q₀ * (1 + ‖x‖) ^ P₀ := by
    rw [hsq, hinner]
    calc _ ≤ C₀ * ((3 + δ + 4) * (1 + ‖x‖)) ^ P₀ * (1 + (min δ 1)⁻¹) ^ Q₀ :=
          hbump.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h3 P₀) hC₀_nn) (by positivity))
      _ = _ := by rw [mul_pow]; ring
  calc ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
    _ ≤ (1 + ‖x‖) ^ P₀ + C₀ * (3 + δ + 4) ^ P₀ * (1 + (min δ 1)⁻¹) ^ Q₀ * (1 + ‖x‖) ^ P₀ :=
        add_le_add (one_le_pow₀ (by linarith [norm_nonneg x])) hsq_le
    _ = M * (1 + ‖x‖) ^ P₀ := by dsimp only [M]; ring

/-! ### Smeared Regularized States for Tuples and Borchers Words -/

/-- Bochner-integrated regularized OS Hilbert state for a `(d + 1)`-tuple of 4D test functions. -/
def osTupleState4D (E : OS1975SchwingerSystem4D) (d : ℕ) (f : Fin (d + 1) → TestFn4D)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) : OSHilbert1975 E :=
  ∫ x : Fin (d + 1) → Momentum,
    (∏ k : Fin (d + 1), f k (x k)) •
      regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) (fun a => x 0 a.succ)
        (tupleTimeCoord δ x) (tupleSpaceCoord x)

lemma integrable_pow_one_add_mul_prodSchwartz {n : ℕ} (f : Fin n → TestFn4D) (P : ℕ) :
    Integrable (fun x : Fin n → Momentum => (1 + ‖x‖) ^ P * ‖prodSchwartz f x‖) volume := by
  have hbin (x : Fin n → Momentum) : (1 + ‖x‖) ^ P * ‖prodSchwartz f x‖ =
      ∑ i ∈ Finset.range (P + 1), (P.choose i : ℝ) * (‖x‖ ^ i * ‖prodSchwartz f x‖) := by
    rw [add_comm, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]; ring
  simp_rw [hbin]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_mul_pi_schwartz (prodSchwartz f) i).const_mul _

lemma continuous_regStateShift4D_tuple (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun x : Fin (d + 1) → Momentum =>
      regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) (fun a => x 0 a.succ)
        (tupleTimeCoord δ x) (tupleSpaceCoord x)) := by
  have hmap : Continuous (fun x : Fin (d + 1) → Momentum =>
      ((((δ / 2 : ℂ) - I * (x 0 0 : ℂ)), (fun a : Fin 3 => x 0 a.succ)),
       (tupleTimeCoord δ x, tupleSpaceCoord x))) :=
    ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_apply 0))))).prodMk
      (continuous_pi fun a => (continuous_apply a.succ).comp (continuous_apply 0))).prodMk
      ((continuous_pi fun j : Fin d => by
        show Continuous fun x : Fin (d + 1) → Momentum =>
          (δ : ℂ) - I * ((x j.succ 0 - x j.castSucc 0 : ℝ) : ℂ)
        fun_prop).prodMk
        (continuous_pi fun j : Fin d => continuous_pi fun a : Fin 3 => by
          show Continuous fun x : Fin (d + 1) → Momentum => x j.succ a.succ - x j.castSucc a.succ
          fun_prop))
  exact (regStateShift4D_continuousOn_joint E d hε hε1).comp_continuous hmap fun x =>
    ⟨⟨by simp; linarith, trivial⟩, ⟨tupleTimeCoord_mem_rightPolytube hδ x, trivial⟩⟩

lemma integrable_osTupleState4D_integrand (E : OS1975SchwingerSystem4D) (d : ℕ)
    (f : Fin (d + 1) → TestFn4D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : Fin (d + 1) → Momentum =>
      (∏ k : Fin (d + 1), f k (x k)) •
        regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) (fun a => x 0 a.succ)
          (tupleTimeCoord δ x) (tupleSpaceCoord x)) volume := by
  obtain ⟨C, P, -, hbd⟩ := norm_regStateShift4D_tuple_le E d hδ
  have hcont : Continuous (fun x : Fin (d + 1) → Momentum =>
      (∏ k : Fin (d + 1), f k (x k)) •
        regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * (x 0 0 : ℂ)) (fun a => x 0 a.succ)
          (tupleTimeCoord δ x) (tupleSpaceCoord x)) :=
    (continuous_finsetProd _ fun k _ => (f k).continuous.comp (continuous_apply k)).smul
      (continuous_regStateShift4D_tuple E d hε hε1 hδ)
  refine ((integrable_pow_one_add_mul_prodSchwartz f P).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  calc ‖∏ k : Fin (d + 1), f k (x k)‖ * _ ≤ ‖prodSchwartz f x‖ * (C * (1 + ‖x‖) ^ P) :=
        mul_le_mul_of_nonneg_left (hbd hε hε1 x) (norm_nonneg _)
    _ = C * ((1 + ‖x‖) ^ P * ‖prodSchwartz f x‖) := by ring

/-- Regularized OS Hilbert state associated to a scalar Borchers word `w : ScalarWord`. -/
def osWordState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) : OSHilbert1975 E :=
  match w with
  | [] => osVac1975 E
  | f₀ :: rest => osTupleState4D E rest.length (fun k => (f₀ :: rest)[k.1]'k.2) ε hε δ

/-! ### Multi-Parameter Boundary Pairing `wordEtaPairing` -/

lemma timeVec_mem_closedForwardCone {t : ℝ} (ht : 0 ≤ t) :
    (![t, 0, 0, 0] : Momentum) ∈ Spacetime.WightmanTube.ClosedForwardCone :=
  ⟨by simpa using ht, by simp [minkowskiQuad]; exact sq_nonneg t⟩

lemma timeVec_mem_forwardCone {t : ℝ} (ht : 0 < t) :
    (![t, 0, 0, 0] : Momentum) ∈ Spacetime.WightmanTube.ForwardCone :=
  ⟨by simpa using ht, by simp [minkowskiQuad]; exact sq_pos_of_pos ht⟩

/-- Seam-concatenated tuple of test functions for `scalarWordAdj (f₀ :: rest₁) ++ (g₀ :: rest₂)`. -/
def seamTuple {d₁ d₂ : ℕ} (f₁ : Fin (d₁ + 1) → TestFn4D) (f₂ : Fin (d₂ + 1) → TestFn4D) :
    Fin ((d₁ + d₂ + 1) + 1) → TestFn4D := fun k =>
  if h : k.1 ≤ d₁ then conjTestFn (f₁ ⟨d₁ - k.1, by omega⟩)
  else f₂ ⟨k.1 - (d₁ + 1), by omega⟩

/-- Seam imaginary-shift configuration in `(ClosedForwardCone)^(d₁ + d₂ + 1)`. -/
def seamShiftEta (d₁ d₂ : ℕ) (δ₁ δ₂ : ℝ) : Fin (d₁ + d₂ + 1) → Momentum := fun j =>
  ![if j.1 < d₁ then δ₁ else if j.1 = d₁ then (δ₁ + δ₂) / 2 else δ₂, 0, 0, 0]

lemma seamShiftEta_mem_closedForwardCone (d₁ d₂ : ℕ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (j : Fin (d₁ + d₂ + 1)) :
    seamShiftEta d₁ d₂ δ₁ δ₂ j ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  unfold seamShiftEta; split_ifs
  · exact timeVec_mem_closedForwardCone hδ₁
  · exact timeVec_mem_closedForwardCone (by linarith)
  · exact timeVec_mem_closedForwardCone hδ₂

lemma seamShiftEta_mem_forwardCone (d₁ d₂ : ℕ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (j : Fin (d₁ + d₂ + 1)) :
    seamShiftEta d₁ d₂ δ₁ δ₂ j ∈ Spacetime.WightmanTube.ForwardCone := by
  unfold seamShiftEta; split_ifs
  · exact timeVec_mem_forwardCone hδ₁
  · exact timeVec_mem_forwardCone (by linarith)
  · exact timeVec_mem_forwardCone hδ₂

/-- Multi-parameter forward-tube pairing of two Borchers words `(w₁, w₂)` at imaginary shifts `δ₁, δ₂ ≥ 0`. -/
def wordEtaPairing (E : OS1975SchwingerSystem4D) (w₁ w₂ : ScalarWord)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) : ℂ :=
  match w₁, w₂ with
  | [], [] => 1
  | [], g₀ :: rest₂ =>
      tubeLaplaceEtaVal (osWightmanDiff4D E rest₂.length)
        (fun _ => ![δ₂, 0, 0, 0]) (fun _ => timeVec_mem_closedForwardCone hδ₂)
        (diffMarginal rest₂.length (prodSchwartz fun k : Fin (rest₂.length + 1) => (g₀ :: rest₂)[k.1]'k.2))
  | f₀ :: rest₁, [] =>
      tubeLaplaceEtaVal (osWightmanDiff4D E rest₁.length)
        (fun _ => ![δ₁, 0, 0, 0]) (fun _ => timeVec_mem_closedForwardCone hδ₁)
        (diffMarginal rest₁.length (prodSchwartz fun k : Fin (rest₁.length + 1) =>
          conjTestFn ((f₀ :: rest₁)[(Fin.rev k).1]'(Fin.rev k).2)))
  | f₀ :: rest₁, g₀ :: rest₂ =>
      tubeLaplaceEtaVal (osWightmanDiff4D E (rest₁.length + rest₂.length + 1))
        (seamShiftEta rest₁.length rest₂.length δ₁ δ₂)
        (seamShiftEta_mem_closedForwardCone rest₁.length rest₂.length hδ₁ hδ₂)
        (diffMarginal (rest₁.length + rest₂.length + 1) (prodSchwartz
          (seamTuple (fun k : Fin (rest₁.length + 1) => (f₀ :: rest₁)[k.1]'k.2)
            (fun k : Fin (rest₂.length + 1) => (g₀ :: rest₂)[k.1]'k.2))))

private lemma tubeLaplaceEtaVal_eq_of_eta_zero {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T) {η : Fin m → Momentum}
    (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ClosedForwardCone) (h0 : η = 0) (φ : SchwartzConfig m) :
    tubeLaplaceEtaVal T η hη φ = T φ := by
  subst h0
  exact tubeLaplaceEtaVal_zero hsupp φ

private lemma list_getElem_idx_eq {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

lemma wordEtaPairing_zero (E : OS1975SchwingerSystem4D) (w₁ w₂ : ScalarWord) :
    wordEtaPairing E w₁ w₂ le_rfl le_rfl =
      evalSchwingerList (osWightmanDist E) (scalarWordAdj w₁ ++ w₂) := by
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil =>
      simp only [wordEtaPairing, scalarWordAdj, List.reverse_nil, List.map_nil, List.nil_append, evalSchwingerList]
      exact ((osWightmanDist_norm_zero E).trans E.norm_zero).symm
    | cons g₀ rest₂ =>
      simp only [wordEtaPairing]
      rw [tubeLaplaceEtaVal_eq_of_eta_zero (osWightmanDiff4D_forwardConeSupport E rest₂.length) _
        (by ext j μ; fin_cases μ <;> rfl)]
      have hlen : (scalarWordAdj [] ++ g₀ :: rest₂).length = rest₂.length + 1 := by simp [scalarWordAdj]
      unfold evalSchwingerList
      exact (evalSchwingerList_eq_of_len_eq (osWightmanDist E) hlen _ _ fun k => by
        simp only [scalarWordAdj, List.reverse_nil, List.map_nil, List.nil_append]; rfl).symm
  | cons f₀ rest₁ =>
    cases w₂ with
    | nil =>
      simp only [wordEtaPairing]
      rw [tubeLaplaceEtaVal_eq_of_eta_zero (osWightmanDiff4D_forwardConeSupport E rest₁.length) _
        (by ext j μ; fin_cases μ <;> rfl)]
      have hlen : (scalarWordAdj (f₀ :: rest₁) ++ []).length = rest₁.length + 1 := by simp [scalarWordAdj]
      unfold evalSchwingerList
      exact (evalSchwingerList_eq_of_len_eq (osWightmanDist E) hlen _ _ fun k => by
        simp only [scalarWordAdj, List.append_nil, List.getElem_map, List.getElem_reverse,
          List.length_cons, Fin.val_rev]
        exact congrArg conjTestFn (list_getElem_idx_eq (f₀ :: rest₁) _ _ (by
          change rest₁.length + 1 - 1 - k.1 = rest₁.length + 1 - (k.1 + 1); omega))).symm
    | cons g₀ rest₂ =>
      simp only [wordEtaPairing]
      rw [tubeLaplaceEtaVal_eq_of_eta_zero (osWightmanDiff4D_forwardConeSupport E (rest₁.length + rest₂.length + 1)) _
        (by ext j μ; unfold seamShiftEta; split_ifs <;> (fin_cases μ <;> simp))]
      have hlen : (scalarWordAdj (f₀ :: rest₁) ++ g₀ :: rest₂).length = (rest₁.length + rest₂.length + 1) + 1 := by
        simp [scalarWordAdj]; omega
      unfold evalSchwingerList
      exact (evalSchwingerList_eq_of_len_eq (osWightmanDist E) hlen _ _ fun k => by
        unfold seamTuple; dsimp only
        have hlen1 : (scalarWordAdj (f₀ :: rest₁)).length = rest₁.length + 1 := by simp [scalarWordAdj]
        simp only [Fin.val_cast]
        split_ifs with hk
        · rw [List.getElem_append_left (by omega)]
          simp only [scalarWordAdj, List.getElem_map, List.getElem_reverse, List.length_cons]
          exact congrArg conjTestFn (list_getElem_idx_eq (f₀ :: rest₁) _ _ (by omega))
        · rw [List.getElem_append_right (by omega)]
          exact list_getElem_idx_eq (g₀ :: rest₂) _ _ (by omega)).symm

/-- Continuity of `wordEtaPairing E w₁ w₂` down to `(δ₁, δ₂) = (0, 0)` along any filter. -/
theorem tendsto_wordEtaPairing_zero (E : OS1975SchwingerSystem4D) (w₁ w₂ : ScalarWord)
    {α : Type*} {l : Filter α} {δ₁ δ₂ : α → ℝ}
    (hδ₁ : ∀ a, 0 ≤ δ₁ a) (hδ₂ : ∀ a, 0 ≤ δ₂ a)
    (hlim₁ : Tendsto δ₁ l (𝓝 0)) (hlim₂ : Tendsto δ₂ l (𝓝 0)) :
    Tendsto (fun a => wordEtaPairing E w₁ w₂ (hδ₁ a) (hδ₂ a)) l
      (𝓝 (evalSchwingerList (osWightmanDist E) (scalarWordAdj w₁ ++ w₂))) := by
  rw [← wordEtaPairing_zero E w₁ w₂]
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil => exact tendsto_const_nhds
    | cons g₀ rest₂ =>
      refine tendsto_tubeLaplaceEtaVal (osWightmanDiff4D E rest₂.length) _ _ _ ?_
      exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun μ => by
        fin_cases μ <;> simp [hlim₂, tendsto_const_nhds]
  | cons f₀ rest₁ =>
    cases w₂ with
    | nil =>
      refine tendsto_tubeLaplaceEtaVal (osWightmanDiff4D E rest₁.length) _ _ _ ?_
      exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun μ => by
        fin_cases μ <;> simp [hlim₁, tendsto_const_nhds]
    | cons g₀ rest₂ =>
      refine tendsto_tubeLaplaceEtaVal (osWightmanDiff4D E (rest₁.length + rest₂.length + 1)) _ _ _ ?_
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun μ => ?_
      unfold seamShiftEta; split_ifs
      · fin_cases μ <;> simp [hlim₁, tendsto_const_nhds]
      · fin_cases μ
        · simpa using (hlim₁.add hlim₂).div_const 2
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      · fin_cases μ <;> simp [hlim₂, tendsto_const_nhds]

/-! ### Difference-Variable Integral Identity -/

/-- Full-space Lebesgue integral against `tubeLaplace` equals `tubeLaplaceEtaVal` on `diffMarginal`. -/
lemma integral_prod_tubeLaplace_eq_etaVal (E : OS1975SchwingerSystem4D) {m : ℕ}
    (g : Fin (m + 1) → TestFn4D) {η : Fin m → Momentum}
    (hη : ∀ j, η j ∈ Spacetime.WightmanTube.ForwardCone) :
    (∫ x : Fin (m + 1) → Momentum,
      (∏ k : Fin (m + 1), g k (x k)) *
        tubeLaplace m (osWightmanDiff4D E m)
          (ofRealConfig (fun j => x j.succ - x j.castSucc) + I • ofRealConfig η)) =
    tubeLaplaceEtaVal (osWightmanDiff4D E m) η
      (fun j => forwardCone_mem_closedForwardCone_wt (hη j))
      (diffMarginal m (prodSchwartz g)) := by
  rw [tubeLaplaceEtaVal_eq_integral _ hη]
  let e := (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv.symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_diffCoordEquiv m).symm (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hrew : (fun q : Momentum × (Fin m → Momentum) =>
      (∏ k : Fin (m + 1), g k (e q k)) *
        tubeLaplace m (osWightmanDiff4D E m)
          (ofRealConfig (fun j => e q j.succ - e q j.castSucc) + I • ofRealConfig η)) =
      fun q : Momentum × (Fin m → Momentum) =>
        prodSchwartz g ((diffCoordEquiv m).symm q) *
          tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig q.2 + I • ofRealConfig η) := by
    funext ⟨u, ξ⟩
    have hsnd : (fun j : Fin m => ((diffCoordEquiv m).symm (u, ξ)) j.succ -
        ((diffCoordEquiv m).symm (u, ξ)) j.castSucc) = ξ :=
      congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))
    change (∏ k : Fin (m + 1), g k (((diffCoordEquiv m).symm (u, ξ)) k)) *
      tubeLaplace m (osWightmanDiff4D E m)
        (ofRealConfig (fun j => ((diffCoordEquiv m).symm (u, ξ)) j.succ -
          ((diffCoordEquiv m).symm (u, ξ)) j.castSucc) + I • ofRealConfig η) = _
    rw [hsnd]; rfl
  rw [hrew]
  obtain ⟨C_tub, P_tub, Q_tub, hCtub_nn, htub_bd⟩ :=
    tubeLaplace_poly_growth (osWightmanDiff4D_forwardConeSupport E m)
  let c_η : ℝ := configConeMargin (I • ofRealConfig η)
  have hcm_eq (ξ : Fin m → Momentum) :
      configConeMargin (ofRealConfig ξ + I • ofRealConfig η) = c_η := by
    dsimp only [c_η]; unfold configConeMargin; split_ifs with hm
    · rfl
    · refine Finset.inf'_congr _ rfl fun j _ => ?_
      have him1 : imVec ((ofRealConfig ξ + I • ofRealConfig η) j) = η j := by
        ext μ; simp [imVec, ofRealConfig, ofRealVec]
      have him2 : imVec ((I • ofRealConfig η) j) = η j := by
        ext μ; simp [imVec, ofRealConfig, ofRealVec]
      rw [him1, him2]
  have hcm_nn : 0 ≤ c_η := by
    dsimp only [c_η]; unfold configConeMargin; split_ifs with hm
    · exact zero_le_one
    · refine Finset.le_inf' _ _ fun j _ => ?_
      have him : imVec ((I • ofRealConfig η) j) = η j := by ext μ; simp [imVec, ofRealConfig, ofRealVec]
      rw [him]; unfold coneMargin
      have hsq : Real.sqrt (η j 1 ^ 2 + η j 2 ^ 2 + η j 3 ^ 2) ≤ η j 0 :=
        Real.sqrt_le_iff.mpr ⟨(hη j).1.le, by
          have hq := (hη j).2; simp only [minkowskiQuad] at hq; linarith⟩
      linarith
  have htub_le (ξ : Fin m → Momentum) :
      ‖tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig ξ + I • ofRealConfig η)‖ ≤
        C_tub * (1 + ‖η‖ + ‖ξ‖) ^ P_tub * (1 + c_η⁻¹) ^ Q_tub := by
    have hz : ofRealConfig ξ + I • ofRealConfig η ∈ Spacetime.WightmanTube.ForwardTube m := fun j => by
      have him : imVec (ofRealConfig ξ j + I • ofRealConfig η j) = η j := by
        ext μ; simp [imVec, ofRealConfig, ofRealVec]
      simpa [him] using hη j
    have hnorm : ‖ofRealConfig ξ + I • ofRealConfig η‖ ≤ ‖ξ‖ + ‖η‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => by
            simpa [ofRealConfig, ofRealVec, Complex.norm_real] using
              (norm_le_pi_norm (ξ j) μ).trans (norm_le_pi_norm ξ j))
        (by rw [norm_smul, Complex.norm_I, one_mul]
            exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
              (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => by
                simpa [ofRealConfig, ofRealVec, Complex.norm_real] using
                  (norm_le_pi_norm (η j) μ).trans (norm_le_pi_norm η j)))
    have h1 := htub_bd _ hz
    rw [hcm_eq ξ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) P_tub) hCtub_nn)
      (pow_nonneg (by linarith [inv_nonneg.mpr hcm_nn]) Q_tub))
  let M_η : ℝ := C_tub * (2 * (1 + ‖η‖)) ^ P_tub * (1 + c_η⁻¹) ^ Q_tub
  have hcont : Continuous (fun q : Momentum × (Fin m → Momentum) =>
      prodSchwartz g ((diffCoordEquiv m).symm q) *
        tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig q.2 + I • ofRealConfig η)) :=
    ((prodSchwartz g).continuous.comp (diffCoordEquiv m).symm.continuous).mul
      ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp_continuous
        ((continuous_pi fun j => continuous_pi fun μ => Complex.continuous_ofReal.comp
          ((continuous_apply μ).comp ((continuous_apply j).comp continuous_snd))).add continuous_const)
        fun q j => by
          have him : imVec (ofRealConfig q.2 j + I • ofRealConfig η j) = η j := by
            ext μ; simp [imVec, ofRealConfig, ofRealVec]
          simpa [him] using hη j)
  have hdom : Integrable (fun q : Momentum × (Fin m → Momentum) =>
      M_η * ((1 + ‖e q‖) ^ P_tub * ‖prodSchwartz g (e q)‖)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      ((integrable_pow_one_add_mul_prodSchwartz g P_tub).const_mul M_η)
  have hint : Integrable (fun q : Momentum × (Fin m → Momentum) =>
      prodSchwartz g ((diffCoordEquiv m).symm q) *
        tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig q.2 + I • ofRealConfig η)) (volume.prod volume) := by
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨u, ξ⟩ => ?_)
    rw [norm_mul]
    have hξ_le : ‖ξ‖ ≤ 2 * ‖e (u, ξ)‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
        have hj : ξ j = e (u, ξ) j.succ - e (u, ξ) j.castSucc :=
          (congrFun (congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))) j).symm
        rw [hj]
        exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm (e (u, ξ)) j.succ, norm_le_pi_norm (e (u, ξ)) j.castSucc])
    have h1 : 1 + ‖η‖ + ‖ξ‖ ≤ 2 * (1 + ‖η‖) * (1 + ‖e (u, ξ)‖) := by nlinarith [norm_nonneg η, norm_nonneg (e (u, ξ))]
    calc ‖prodSchwartz g ((diffCoordEquiv m).symm (u, ξ))‖ * _
        ≤ ‖prodSchwartz g (e (u, ξ))‖ * (C_tub * (2 * (1 + ‖η‖) * (1 + ‖e (u, ξ)‖)) ^ P_tub *
            (1 + c_η⁻¹) ^ Q_tub) :=
          mul_le_mul_of_nonneg_left ((htub_le ξ).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h1 P_tub) hCtub_nn)
              (pow_nonneg (by linarith [inv_nonneg.mpr hcm_nn]) Q_tub))) (norm_nonneg _)
      _ = M_η * ((1 + ‖e (u, ξ)‖) ^ P_tub * ‖prodSchwartz g (e (u, ξ))‖) := by dsimp only [M_η]; rw [mul_pow]; ring
  rw [MeasureTheory.integral_prod_symm _ hint]
  exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [integral_mul_const, diffMarginal_apply_integral])

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
