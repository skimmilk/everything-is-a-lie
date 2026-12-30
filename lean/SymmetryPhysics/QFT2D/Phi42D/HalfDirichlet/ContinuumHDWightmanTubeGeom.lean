/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# 2D Euclidean Forward-Tube Square-Root Geometry

Pure complex-analytic geometry for the open 2D Euclidean forward tube
`euclidTube2D = {w : ℂ × ℂ | |w.2.im| < w.1.re}`:

1. `tubeRadSq_mem_slitPlane`: for every `c > 0` and `w ∈ euclidTube2D`, the complexified squared
   Euclidean distance `(2 c + w₀)² + w₁²` lies in `Complex.slitPlane`.
2. `tubeSqrt`, `tubeSqrt_sq`, `tubeSqrt_re_pos`, `tubeSqrt_re_gt`, `tubeSqrt_differentiableOn`:
   the principal square root `√((2 c + w₀)² + w₁²)` is Fréchet holomorphic on `euclidTube2D` and
   satisfies `2 c < Re √((2 c + w₀)² + w₁²)` everywhere on `euclidTube2D`.
3. `tubePhase_inv` & `tubePhase_zpow_norm_le`: the holomorphic phase factor
   `((2 c + w₀) - i w₁) / √((2 c + w₀)² + w₁²)` is invertible on `euclidTube2D` with inverse
   `((2 c + w₀) + i w₁) / √((2 c + w₀)² + w₁²)`, yielding uniform polynomial bounds for all
   integer powers `k : ℤ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open Complex

noncomputable section

/-- Open 2D Euclidean forward tube `{(w₀, w₁) ∈ ℂ² | |Im w₁| < Re w₀}`. -/
def euclidTube2D : Set (ℂ × ℂ) := {w : ℂ × ℂ | |w.2.im| < w.1.re}

lemma isOpen_euclidTube2D : IsOpen euclidTube2D :=
  isOpen_lt ((Complex.continuous_im.comp continuous_snd).abs) (Complex.continuous_re.comp continuous_fst)

/-- Complexified Euclidean squared distance `(2 c + w₀)² + w₁²`. -/
def tubeRadSq (c : ℝ) (w : ℂ × ℂ) : ℂ := (((2 * c : ℝ) : ℂ) + w.1) ^ 2 + w.2 ^ 2

theorem tubeRadSq_mem_slitPlane {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    tubeRadSq c w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (tubeRadSq c w).im = 0
  · left
    set R : ℝ := 2 * c + w.1.re
    set t : ℝ := w.1.im
    set a : ℝ := w.2.re
    set b : ℝ := w.2.im
    have hR_gt : |b| < R := by
      have h1 : |b| < w.1.re := hw
      dsimp only [R]; linarith
    have hR_pos : 0 < R := (abs_nonneg b).trans_lt hR_gt
    have him_eq : (tubeRadSq c w).im = 2 * (R * t + a * b) := by
      dsimp only [tubeRadSq, R, t, a, b]
      simp [sq, Complex.add_im, Complex.mul_im]; ring
    have hre_eq : (tubeRadSq c w).re = R ^ 2 - t ^ 2 + a ^ 2 - b ^ 2 := by
      dsimp only [tubeRadSq, R, t, a, b]
      simp [sq, Complex.add_re, Complex.mul_re]; ring
    have hRt : R * t = -(a * b) := by linarith
    have hR2_gt : b ^ 2 < R ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    have hprod : R ^ 2 * (R ^ 2 - t ^ 2 + a ^ 2 - b ^ 2) = (R ^ 2 - b ^ 2) * (R ^ 2 + a ^ 2) := by
      have hsq : (R * t) ^ 2 = (a * b) ^ 2 := by rw [hRt, neg_sq]
      nlinarith
    rw [hre_eq]
    have hpos_prod : 0 < (R ^ 2 - b ^ 2) * (R ^ 2 + a ^ 2) := mul_pos (by linarith) (by positivity)
    nlinarith [sq_pos_of_pos hR_pos]
  · exact Or.inr him

/-- Principal complex square root `√((2 c + w₀)² + w₁²)` on `euclidTube2D`. -/
def tubeSqrt (c : ℝ) (w : ℂ × ℂ) : ℂ := Complex.exp (Complex.log (tubeRadSq c w) / 2)

theorem tubeSqrt_sq {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    (tubeSqrt c w) ^ 2 = tubeRadSq c w := by
  have hne : tubeRadSq c w ≠ 0 := Complex.slitPlane_ne_zero (tubeRadSq_mem_slitPlane hc hw)
  unfold tubeSqrt; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hne]

theorem tubeSqrt_re_pos {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    0 < (tubeSqrt c w).re := by
  have hslit := tubeRadSq_mem_slitPlane hc hw
  have hgt : -Real.pi < (tubeRadSq c w).arg := Complex.neg_pi_lt_arg _
  have hlt : (tubeRadSq c w).arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi => by
    have ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi
    rcases Complex.mem_slitPlane_iff.mp hslit with h | h
    · linarith
    · exact h him
  unfold tubeSqrt
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) ?_
  have him : (Complex.log (tubeRadSq c w) / 2).im = (tubeRadSq c w).arg / 2 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  rw [him]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- **Exact 2D Forward-Tube Real-Part Lower Bound:**
for every `c > 0` and `(w₀, w₁) ∈ euclidTube2D`, `2 c < Re √((2 c + w₀)² + w₁²)`. -/
theorem tubeSqrt_re_gt {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    2 * c < (tubeSqrt c w).re := by
  set u : ℝ := (tubeSqrt c w).re
  set v : ℝ := (tubeSqrt c w).im
  have hu_pos : 0 < u := tubeSqrt_re_pos hc hw
  set R : ℝ := 2 * c + w.1.re
  set t : ℝ := w.1.im
  set a : ℝ := w.2.re
  set b : ℝ := w.2.im
  set R₀ : ℝ := 2 * c
  have hR₀_pos : 0 < R₀ := by positivity
  have hsq := tubeSqrt_sq hc hw
  have hre : u ^ 2 - v ^ 2 = R ^ 2 - t ^ 2 + a ^ 2 - b ^ 2 := by
    have h := congr_arg Complex.re hsq
    simp only [tubeRadSq, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_add] at h
    dsimp only [u, v, R, t, a, b]; linarith
  have him : u * v = R * t + a * b := by
    have h := congr_arg Complex.im hsq
    simp only [tubeRadSq, sq, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add] at h
    dsimp only [u, v, R, t, a, b]; linarith
  have hpoly : u ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * u ^ 2 - (R * t + a * b) ^ 2 = 0 := by
    linear_combination u ^ 2 * hre + (u * v + R * t + a * b) * him
  have hR2_gt : R₀ ^ 2 + b ^ 2 < R ^ 2 := by
    have h1 : |b| < w.1.re := hw
    have h2 : b ^ 2 < w.1.re ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    have h3 : 0 < w.1.re := (abs_nonneg b).trans_lt h1
    dsimp only [R, R₀]; nlinarith
  have hQ_neg : R₀ ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * R₀ ^ 2 - (R * t + a * b) ^ 2 < 0 := by
    have hquad_pos : 0 ≤ (R ^ 2 - R₀ ^ 2) * t ^ 2 + 2 * R * a * b * t + (R₀ ^ 2 + b ^ 2) * a ^ 2 := by
      have hA : 0 < R ^ 2 - R₀ ^ 2 := by linarith [sq_nonneg b]
      have hcomp : (R ^ 2 - R₀ ^ 2) * ((R ^ 2 - R₀ ^ 2) * t ^ 2 + 2 * R * a * b * t + (R₀ ^ 2 + b ^ 2) * a ^ 2) =
          ((R ^ 2 - R₀ ^ 2) * t + R * a * b) ^ 2 + R₀ ^ 2 * (R ^ 2 - R₀ ^ 2 - b ^ 2) * a ^ 2 := by ring
      have hrhs : 0 ≤ ((R ^ 2 - R₀ ^ 2) * t + R * a * b) ^ 2 + R₀ ^ 2 * (R ^ 2 - R₀ ^ 2 - b ^ 2) * a ^ 2 := by
        have h1 : 0 ≤ R₀ ^ 2 * (R ^ 2 - R₀ ^ 2 - b ^ 2) * a ^ 2 :=
          mul_nonneg (mul_nonneg (sq_nonneg R₀) (by linarith)) (sq_nonneg a)
        linarith [sq_nonneg ((R ^ 2 - R₀ ^ 2) * t + R * a * b)]
      nlinarith
    have hid : R₀ ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * R₀ ^ 2 - (R * t + a * b) ^ 2 =
        -R₀ ^ 2 * (R ^ 2 - R₀ ^ 2 - b ^ 2) - ((R ^ 2 - R₀ ^ 2) * t ^ 2 + 2 * R * a * b * t + (R₀ ^ 2 + b ^ 2) * a ^ 2) := by ring
    rw [hid]
    nlinarith [sq_pos_of_pos hR₀_pos]
  by_contra hle; push Not at hle
  have hu2_le : u ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hu_pos.le hle 2
  have hconv : u ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * u ^ 2 - (R * t + a * b) ^ 2 < 0 := by
    have hmul : R₀ ^ 2 * (u ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * u ^ 2 - (R * t + a * b) ^ 2) =
        u ^ 2 * (R₀ ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * R₀ ^ 2 - (R * t + a * b) ^ 2) -
          u ^ 2 * R₀ ^ 2 * (R₀ ^ 2 - u ^ 2) - (R₀ ^ 2 - u ^ 2) * (R * t + a * b) ^ 2 := by ring
    have hlt : R₀ ^ 2 * (u ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * u ^ 2 - (R * t + a * b) ^ 2) < 0 := by
      rw [hmul]
      have h1 : u ^ 2 * (R₀ ^ 4 - (R ^ 2 - b ^ 2 - t ^ 2 + a ^ 2) * R₀ ^ 2 - (R * t + a * b) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hu_pos) hQ_neg
      have h2 : 0 ≤ u ^ 2 * R₀ ^ 2 * (R₀ ^ 2 - u ^ 2) := by nlinarith [sq_nonneg u, sq_nonneg R₀]
      have h3 : 0 ≤ (R₀ ^ 2 - u ^ 2) * (R * t + a * b) ^ 2 := by nlinarith [sq_nonneg (R * t + a * b)]
      linarith
    nlinarith [sq_pos_of_pos hR₀_pos]
  linarith

theorem tubeSqrt_ne_zero {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    tubeSqrt c w ≠ 0 := fun h0 => by
  have h := tubeSqrt_re_pos hc hw
  rw [h0, Complex.zero_re] at h; exact lt_irrefl 0 h

theorem tubeSqrt_norm_ge {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    2 * c ≤ ‖tubeSqrt c w‖ :=
  (tubeSqrt_re_gt hc hw).le.trans (Complex.re_le_norm _)

theorem tubeSqrt_of_real {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (a : ℝ) :
    tubeSqrt c ((t : ℂ), (a : ℂ)) = (Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) : ℂ) := by
  have hw : ((t : ℂ), (a : ℂ)) ∈ euclidTube2D := by simp [euclidTube2D, ht]
  have hsq : (tubeSqrt c ((t : ℂ), (a : ℂ))) ^ 2 = ((Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) : ℂ)) ^ 2 := by
    rw [tubeSqrt_sq hc hw, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), tubeRadSq]
    push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hre := congr_arg Complex.re h
    have h1 := tubeSqrt_re_pos hc hw
    rw [Complex.neg_re, Complex.ofReal_re] at hre
    linarith [Real.sqrt_nonneg ((2 * c + t) ^ 2 + a ^ 2)]

theorem tubeSqrt_differentiableOn {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (tubeSqrt c) euclidTube2D := by
  intro w hw
  have hrad : DifferentiableAt ℂ (tubeRadSq c) w := by
    unfold tubeRadSq
    exact (((differentiableAt_const _).add differentiableAt_fst).pow 2).add (differentiableAt_snd.pow 2)
  have hlog : DifferentiableAt ℂ Complex.log (tubeRadSq c w) :=
    Complex.differentiableAt_log (tubeRadSq_mem_slitPlane hc hw)
  have hhalf : DifferentiableAt ℂ (fun z : ℂ × ℂ => Complex.log (tubeRadSq c z) / 2) w := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ × ℂ => Complex.log (tubeRadSq c z) * ((2 : ℂ)⁻¹)) w :=
      (hlog.comp w hrad).mul_const ((2 : ℂ)⁻¹)
    simpa only [div_eq_mul_inv] using h1
  exact (Complex.differentiableAt_exp.comp w hhalf).differentiableWithinAt

/-- Complexified angular phase `((2 c + w₀) - i w₁) / √((2 c + w₀)² + w₁²)` on `euclidTube2D`. -/
def tubePhase (c : ℝ) (w : ℂ × ℂ) : ℂ :=
  ((((2 * c : ℝ) : ℂ) + w.1) - I * w.2) / tubeSqrt c w

theorem tubePhase_mul_conj {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    tubePhase c w * (((((2 * c : ℝ) : ℂ) + w.1) + I * w.2) / tubeSqrt c w) = 1 := by
  unfold tubePhase
  have hs : tubeSqrt c w ≠ 0 := tubeSqrt_ne_zero hc hw
  have hsq : tubeSqrt c w * tubeSqrt c w = tubeRadSq c w := by
    rw [← sq]; exact tubeSqrt_sq hc hw
  rw [div_mul_div_comm, hsq]
  have hnum : ((((2 * c : ℝ) : ℂ) + w.1) - I * w.2) * ((((2 * c : ℝ) : ℂ) + w.1) + I * w.2) =
      tubeRadSq c w := by
    unfold tubeRadSq; ring_nf; rw [Complex.I_sq]; ring
  rw [hnum, div_self (Complex.slitPlane_ne_zero (tubeRadSq_mem_slitPlane hc hw))]

theorem tubePhase_ne_zero {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    tubePhase c w ≠ 0 := fun h0 => by
  have h := tubePhase_mul_conj hc hw
  rw [h0, zero_mul] at h; exact zero_ne_one h

theorem tubePhase_inv {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    (tubePhase c w)⁻¹ = ((((2 * c : ℝ) : ℂ) + w.1) + I * w.2) / tubeSqrt c w :=
  inv_eq_of_mul_eq_one_right (tubePhase_mul_conj hc hw)

theorem tubePhase_differentiableOn {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (tubePhase c) euclidTube2D := by
  intro w hw
  have hnum : DifferentiableWithinAt ℂ (fun z : ℂ × ℂ => (((2 * c : ℝ) : ℂ) + z.1) - I * z.2) euclidTube2D w :=
    (((differentiableWithinAt_const _).add differentiableWithinAt_fst).sub
      ((differentiableWithinAt_const _).mul differentiableWithinAt_snd))
  have hinv : DifferentiableWithinAt ℂ (fun z : ℂ × ℂ => (tubeSqrt c z)⁻¹) euclidTube2D w :=
    (differentiableAt_inv (tubeSqrt_ne_zero hc hw)).comp_differentiableWithinAt w
      (tubeSqrt_differentiableOn hc w hw)
  have hprod : DifferentiableWithinAt ℂ
      (fun z : ℂ × ℂ => ((((2 * c : ℝ) : ℂ) + z.1) - I * z.2) * (tubeSqrt c z)⁻¹) euclidTube2D w :=
    hnum.mul hinv
  exact hprod.congr (fun z _ => by simp [tubePhase, div_eq_mul_inv])
    (by simp [tubePhase, div_eq_mul_inv])

/-- Uniform polynomial bound for all integer powers of `tubePhase c` on `euclidTube2D`. -/
theorem tubePhase_zpow_norm_le {c : ℝ} (hc : 0 < c) (k : ℤ) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    ‖(tubePhase c w) ^ k‖ ≤ (1 + (‖w.1‖ + ‖w.2‖) / (2 * c)) ^ k.natAbs := by
  have hbase (ε : ℂ) (hε : ‖ε‖ = 1) :
      ‖((((2 * c : ℝ) : ℂ) + w.1) + ε * w.2) / tubeSqrt c w‖ ≤ 1 + (‖w.1‖ + ‖w.2‖) / (2 * c) := by
    rw [norm_div]
    have hnum : ‖(((2 * c : ℝ) : ℂ) + w.1) + ε * w.2‖ ≤ 2 * c + (‖w.1‖ + ‖w.2‖) := by
      calc ‖(((2 * c : ℝ) : ℂ) + w.1) + ε * w.2‖
          ≤ ‖((2 * c : ℝ) : ℂ) + w.1‖ + ‖ε * w.2‖ := norm_add_le _ _
        _ ≤ (‖((2 * c : ℝ) : ℂ)‖ + ‖w.1‖) + ‖ε‖ * ‖w.2‖ := by
            gcongr; exact norm_add_le _ _; exact le_of_eq (norm_mul _ _)
        _ = 2 * c + (‖w.1‖ + ‖w.2‖) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hε, one_mul]; ring
    have hden : 2 * c ≤ ‖tubeSqrt c w‖ := tubeSqrt_norm_ge hc hw
    calc ‖(((2 * c : ℝ) : ℂ) + w.1) + ε * w.2‖ / ‖tubeSqrt c w‖
        ≤ (2 * c + (‖w.1‖ + ‖w.2‖)) / (2 * c) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 + (‖w.1‖ + ‖w.2‖) / (2 * c) := by field_simp [hc.ne']
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast, norm_pow]
    have h1 : ‖tubePhase c w‖ ≤ 1 + (‖w.1‖ + ‖w.2‖) / (2 * c) := by
      have h := hbase (-I) (by simp)
      simpa [tubePhase, sub_eq_add_neg, neg_mul] using h
    exact pow_le_pow_left₀ (norm_nonneg _) h1 n
  | negSucc n =>
    simp only [zpow_negSucc, Int.natAbs_negSucc, norm_inv, norm_pow, ← inv_pow]
    rw [← norm_inv, tubePhase_inv hc hw]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbase I (by simp)) (n + 1)

end

end SymmetryPhysics.QFT2D.Phi42D
