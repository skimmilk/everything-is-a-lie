/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BargmannHallWightmanNSL2C

/-!
# Streater–Wightman Overlap Path-Connectedness on `ForwardTube m`

Proves the geometric overlap connectedness theorem (Streater & Wightman, Theorem 2-11) for
arbitrary `m : ℕ` difference variables on `WightmanTube.ForwardTube m`:

1. **Diagonal & Parabolic Forward-Cone Paths:** `diagPath_stays_forwardCone` (using the secant
   concavity/convexity bounds for `√(p₊ p₋)` and `√(y₁² + y₂² + ε)`) and
   `parabPath_stays_forwardCone` (using exact concave quadratic identities).
2. **Streater–Wightman Theorem 2-11 (`bhw_overlap_path_connected`):** For any `m : ℕ`, any
   `z ∈ ForwardTube m`, and any `(A, B) ∈ SL(2, ℂ)²` with `Λ(A, B) · z ∈ ForwardTube m`, there
   is a continuous path `γ : Path (1, 1) (A, B)` keeping `Λ(γ t) · z ∈ ForwardTube m` for all
   `t ∈ [0, 1]`, together with its `ComplexLorentzGroup` projection
   `bhw_overlap_path_connected_lorentz`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix Filter Topology
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Diagonal and Parabolic Normal-Form Forward-Cone Paths -/

private lemma mem_forwardCone_iff_null (y : Fin 4 → ℝ) :
    y ∈ ForwardCone ↔ 0 < y 0 + y 3 ∧ 0 < y 0 - y 3 ∧ y 1 ^ 2 + y 2 ^ 2 < (y 0 + y 3) * (y 0 - y 3) := by
  constructor
  · rintro ⟨hy0, hyq⟩; simp only [minkowskiQuad] at hyq
    have : y 3 ^ 2 < y 0 ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hp, hm, hq⟩; exact ⟨by linarith, by simp only [minkowskiQuad]; nlinarith⟩

/-- Diagonal complex boost/rotation path components in `SL(2, ℂ)`. -/
def diagPathA (a θ t : ℝ) : SL2C := sl2cDiagExp (((t : ℂ) * (-(a : ℂ) + I * (θ : ℂ))) / 2)
def diagPathB (a θ t : ℝ) : SL2C := sl2cDiagExp (((t : ℂ) * ((a : ℂ) + I * (θ : ℂ))) / 2)

lemma complexMat_diagPath_mulVec (a θ t : ℝ) (z : Fin 4 → ℂ) :
    let w := (sl2cPairToComplexLorentz (diagPathA a θ t, diagPathB a θ t)).val *ᵥ z
    complexMat w 0 0 = Complex.exp (I * ((t * θ : ℝ) : ℂ)) * complexMat z 0 0 ∧
    complexMat w 1 1 = Complex.exp (-(I * ((t * θ : ℝ) : ℂ))) * complexMat z 1 1 ∧
    complexMat w 0 1 = Complex.exp (((-(t * a) : ℝ) : ℂ)) * complexMat z 0 1 ∧
    complexMat w 1 0 = Complex.exp ((t * a : ℝ) : ℂ) * complexMat z 1 0 := by
  intro w
  rw [show complexMat w = (diagPathA a θ t).1 * complexMat z * (diagPathB a θ t).1ᵀ from
    Spacetime.WightmanTube.complexMat_complexLorentzMat_mulVec _ _ z]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [diagPathA, diagPathB, sl2cDiagExp, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, mul_zero, add_zero, zero_add]
     rw [show ∀ x y u : ℂ, x * u * y = (x * y) * u by intros; ring, ← Complex.exp_add]
     congr 2; push_cast; ring)

private lemma arg_pos_and_lt_pi_of_im_pos {u : ℂ} (hu : 0 < u.im) : 0 < u.arg ∧ u.arg < Real.pi := by
  have hmem := Complex.arg_mem_Ioc u
  have hsin : 0 < Real.sin u.arg := by
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 => by simp [h0] at hu
    nlinarith [Complex.norm_mul_sin_arg u]
  exact ⟨by by_contra hle; push Not at hle; linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hmem.1.le],
    lt_of_le_of_ne hmem.2 fun hpi => by rw [hpi, Real.sin_pi] at hsin; linarith⟩

private lemma angle_in_Ioo_of_sin_pos {α φ : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) (hsin : 0 < Real.sin (α + φ)) : α + φ ∈ Set.Ioo 0 Real.pi :=
  ⟨by by_contra hle; push Not at hle; linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [hα.1, hφ.1])],
   by by_contra hge; push Not at hge
      have hneg : Real.sin (α + φ) = -Real.sin (α + φ - Real.pi) := by
        have := Real.sin_add_pi (α + φ - Real.pi); rw [sub_add_cancel] at this; linarith
      have hnn : 0 ≤ Real.sin (α + φ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα.2, hφ.2])
      linarith⟩

private lemma diagPath_stays_forwardCone {a θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    {z : Fin 4 → ℂ} (hz0 : imVec z ∈ ForwardCone)
    (hz1 : imVec ((sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)).val *ᵥ z) ∈ ForwardCone)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    imVec ((sl2cPairToComplexLorentz (diagPathA a θ t, diagPathB a θ t)).val *ᵥ z) ∈ ForwardCone := by
  let uP := complexMat z 0 0; let uM := complexMat z 1 1; let vM := complexMat z 0 1; let vP := complexMat z 1 0
  have hp_im (s : ℝ) :
      let y := imVec ((sl2cPairToComplexLorentz (diagPathA a θ s, diagPathB a θ s)).val *ᵥ z)
      y 0 + y 3 = ‖uP‖ * Real.sin (uP.arg + s * θ) ∧ y 0 - y 3 = ‖uM‖ * Real.sin (uM.arg - s * θ) ∧
      y 1 ^ 2 + y 2 ^ 2 = (1 / 4) * (‖vP‖ ^ 2 * Real.exp (2 * a * s) + ‖vM‖ ^ 2 * Real.exp (-2 * a * s) - 2 * (vP * vM).re) := by
    intro y; have hcm := complexMat_diagPath_mulVec a θ s z
    have hrot (u : ℂ) (φ : ℝ) : (Complex.exp (I * (φ : ℂ)) * u).im = ‖u‖ * Real.sin (u.arg + φ) := by
      have h1 : Complex.exp (I * (φ : ℂ)) * u = (‖u‖ : ℂ) * Complex.exp (((u.arg + φ : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
        calc Complex.exp (I * (φ : ℂ)) * ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * I))
            = (‖u‖ : ℂ) * (Complex.exp (I * (φ : ℂ)) * Complex.exp ((u.arg : ℂ) * I)) := by ring
          _ = (‖u‖ : ℂ) * Complex.exp (((u.arg + φ : ℝ) : ℂ) * I) := by rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos (u.arg + φ), ← Complex.ofReal_sin (u.arg + φ)]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have h00 : y 0 + y 3 = (complexMat ((sl2cPairToComplexLorentz (diagPathA a θ s, diagPathB a θ s)).val *ᵥ z) 0 0).im := by
      simp [y, imVec, complexMat]
    have h11 : y 0 - y 3 = (complexMat ((sl2cPairToComplexLorentz (diagPathA a θ s, diagPathB a θ s)).val *ᵥ z) 1 1).im := by
      simp [y, imVec, complexMat]
    refine ⟨by rw [h00, hcm.1]; exact hrot uP (s * θ),
      by rw [h11, hcm.2.1, show -(I * ((s * θ : ℝ) : ℂ)) = I * ((-(s * θ) : ℝ) : ℂ) by push_cast; ring]
         simpa [sub_eq_add_neg] using hrot uM (-(s * θ)), ?_⟩
    set w := (sl2cPairToComplexLorentz (diagPathA a θ s, diagPathB a θ s)).val *ᵥ z
    have h01 : w 1 - I * w 2 = Complex.exp (((-(s * a) : ℝ) : ℂ)) * vM := hcm.2.2.1
    have h10 : w 1 + I * w 2 = Complex.exp ((s * a : ℝ) : ℂ) * vP := hcm.2.2.2
    have h12 : 4 * (y 1 ^ 2 + y 2 ^ 2) = Complex.normSq (w 1 + I * w 2) +
        Complex.normSq (w 1 - I * w 2) - 2 * ((w 1 + I * w 2) * (w 1 - I * w 2)).re := by
      simp [y, imVec, Complex.normSq_apply, w]; ring
    have hprod : (w 1 + I * w 2) * (w 1 - I * w 2) = vP * vM := by
      rw [h10, h01, show Complex.exp ((s * a : ℝ) : ℂ) * vP * (Complex.exp (((-(s * a) : ℝ) : ℂ)) * vM) =
        (Complex.exp ((s * a : ℝ) : ℂ) * Complex.exp (((-(s * a) : ℝ) : ℂ))) * (vP * vM) by ring, ← Complex.exp_add]
      rw [show ((s * a : ℝ) : ℂ) + ((-(s * a) : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
    have hn1 : Complex.normSq (w 1 + I * w 2) = Real.exp (2 * a * s) * ‖vP‖ ^ 2 := by
      rw [h10, map_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← Real.exp_add]; congr 2; ring
    have hn2 : Complex.normSq (w 1 - I * w 2) = Real.exp (-2 * a * s) * ‖vM‖ ^ 2 := by
      rw [h01, map_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← Real.exp_add]; congr 2; ring
    rw [hprod, hn1, hn2] at h12; linarith
  have hnull0 := (mem_forwardCone_iff_null _).mp hz0; have hnull1 := (mem_forwardCone_iff_null _).mp hz1
  have huP_im : 0 < uP.im := by simpa [uP, complexMat, imVec] using hnull0.1
  have huM_im : 0 < uM.im := by simpa [uM, complexMat, imVec] using hnull0.2.1
  have huP_arg := arg_pos_and_lt_pi_of_im_pos huP_im; have huM_arg := arg_pos_and_lt_pi_of_im_pos huM_im
  have huP_norm : 0 < ‖uP‖ := norm_pos_iff.mpr fun h => by simp [h] at huP_im
  have huM_norm : 0 < ‖uM‖ := norm_pos_iff.mpr fun h => by simp [h] at huM_im
  have h1 := hp_im 1
  have hsinP1 : 0 < Real.sin (uP.arg + θ) := by
    have hpos : 0 < ‖uP‖ * Real.sin (uP.arg + θ) := by
      have := hnull1.1; rw [h1.1, one_mul] at this; exact this
    exact pos_of_mul_pos_right hpos huP_norm.le
  have hsinM1 : 0 < Real.sin (uM.arg - θ) := by
    have hpos : 0 < ‖uM‖ * Real.sin (uM.arg - θ) := by
      have := hnull1.2.1; rw [h1.2.1, one_mul] at this; exact this
    exact pos_of_mul_pos_right hpos huM_norm.le
  have huP_arg1 := angle_in_Ioo_of_sin_pos huP_arg hθ hsinP1
  have huM_arg1 : uM.arg - θ ∈ Set.Ioo 0 Real.pi := by
    simpa [sub_eq_add_neg] using angle_in_Ioo_of_sin_pos (φ := -θ) huM_arg ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      (by simpa [sub_eq_add_neg] using hsinM1)
  have hconv_Ioo {x y s : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (hy : y ∈ Set.Ioo 0 Real.pi) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (1 - s) * x + s * y ∈ Set.Ioo 0 Real.pi :=
    convex_Ioo 0 Real.pi hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hα_t : ∀ s ∈ Set.Icc (0 : ℝ) 1, uP.arg + s * θ ∈ Set.Ioo 0 Real.pi := fun s hs => by
    rw [show uP.arg + s * θ = (1 - s) * uP.arg + s * (uP.arg + θ) by ring]
    exact hconv_Ioo huP_arg huP_arg1 hs
  have hβ_t : ∀ s ∈ Set.Icc (0 : ℝ) 1, uM.arg - s * θ ∈ Set.Ioo 0 Real.pi := fun s hs => by
    rw [show uM.arg - s * θ = (1 - s) * uM.arg + s * (uM.arg - θ) by ring]
    exact hconv_Ioo huM_arg huM_arg1 hs
  rw [mem_forwardCone_iff_null]; have ht_im := hp_im t
  refine ⟨ht_im.1 ▸ mul_pos huP_norm (Real.sin_pos_of_pos_of_lt_pi (hα_t t ht).1 (hα_t t ht).2),
    ht_im.2.1 ▸ mul_pos huM_norm (Real.sin_pos_of_pos_of_lt_pi (hβ_t t ht).1 (hβ_t t ht).2), ?_⟩
  rw [ht_im.1, ht_im.2.1, ht_im.2.2]
  have h0_im := hp_im 0
  have h0_id : (sl2cPairToComplexLorentz (diagPathA a θ 0, diagPathB a θ 0)).val *ᵥ z = z := by
    have h11 : (diagPathA a θ 0, diagPathB a θ 0) = (1 : SL2C × SL2C) :=
      Prod.ext (by simp [diagPathA, sl2cDiagExp_zero]) (by simp [diagPathB, sl2cDiagExp_zero])
    rw [h11, map_one]; exact Matrix.one_mulVec z
  rw [h0_id] at h0_im
  let H : ℝ → ℝ := fun s => ‖vP‖ ^ 2 * Real.exp (2 * a * s) + ‖vM‖ ^ 2 * Real.exp (-2 * a * s) - 2 * (vP * vM).re
  let P : ℝ → ℝ := fun s => 4 * (‖uP‖ * Real.sin (uP.arg + s * θ)) * (‖uM‖ * Real.sin (uM.arg - s * θ))
  have hH0 : H 0 < P 0 := by have := hnull0.2.2; rw [h0_im.1, h0_im.2.1, h0_im.2.2] at this; dsimp only [H, P]; linarith
  have hH1 : H 1 < P 1 := by have := hnull1.2.2; rw [h1.1, h1.2.1, h1.2.2] at this; dsimp only [H, P]; linarith
  set ε : ℝ := min ((P 0 - H 0) / 2) ((P 1 - H 1) / 2); have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hCS : (vP * vM).re ^ 2 ≤ ‖vP‖ ^ 2 * ‖vM‖ ^ 2 := by
    calc (vP * vM).re ^ 2 ≤ ‖vP * vM‖ ^ 2 := by nlinarith [Complex.abs_re_le_norm (vP * vM), abs_nonneg (vP * vM).re, sq_abs (vP * vM).re]
      _ = ‖vP‖ ^ 2 * ‖vM‖ ^ 2 := by rw [norm_mul, mul_pow]
  have hH_le : Real.sqrt (H t + ε) ≤ (1 - t) * Real.sqrt (H 0 + ε) + t * Real.sqrt (H 1 + ε) := by
    simpa [H] using sqrt_cosh_eps_le_secant (a := a) (sq_nonneg ‖vP‖) (sq_nonneg ‖vM‖) hCS hε ht
  have hP_ge : (1 - t) * Real.sqrt (P 0) + t * Real.sqrt (P 1) ≤ Real.sqrt (P t) := by
    have hsc (s : ℝ) : Real.sqrt (P s) = Real.sqrt (4 * ‖uP‖ * ‖uM‖) * Real.sqrt (Real.sin (uP.arg + s * θ) * Real.sin (uM.arg - s * θ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; dsimp only [P]; ring
    rw [hsc 0, hsc 1, hsc t]
    have hsec : (1 - t) * Real.sqrt (Real.sin (uP.arg + 0 * θ) * Real.sin (uM.arg - 0 * θ)) +
        t * Real.sqrt (Real.sin (uP.arg + 1 * θ) * Real.sin (uM.arg - 1 * θ)) ≤
        Real.sqrt (Real.sin (uP.arg + t * θ) * Real.sin (uM.arg - t * θ)) := by
      simpa using sqrt_sin_mul_sin_secant_le hα_t hβ_t ht
    calc (1 - t) * (Real.sqrt (4 * ‖uP‖ * ‖uM‖) * Real.sqrt (Real.sin (uP.arg + 0 * θ) * Real.sin (uM.arg - 0 * θ))) +
          t * (Real.sqrt (4 * ‖uP‖ * ‖uM‖) * Real.sqrt (Real.sin (uP.arg + 1 * θ) * Real.sin (uM.arg - 1 * θ)))
        = Real.sqrt (4 * ‖uP‖ * ‖uM‖) * ((1 - t) * Real.sqrt (Real.sin (uP.arg + 0 * θ) * Real.sin (uM.arg - 0 * θ)) +
            t * Real.sqrt (Real.sin (uP.arg + 1 * θ) * Real.sin (uM.arg - 1 * θ))) := by ring
      _ ≤ Real.sqrt (4 * ‖uP‖ * ‖uM‖) * Real.sqrt (Real.sin (uP.arg + t * θ) * Real.sin (uM.arg - t * θ)) :=
          mul_le_mul_of_nonneg_left hsec (Real.sqrt_nonneg _)
  have hH0_nn : 0 ≤ H 0 := by have := h0_im.2.2; dsimp only [H]; linarith [sq_nonneg (imVec z 1), sq_nonneg (imVec z 2)]
  have hH1_nn : 0 ≤ H 1 := by
    have := h1.2.2; dsimp only [H]
    linarith [sq_nonneg (imVec ((sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)).val *ᵥ z) 1),
      sq_nonneg (imVec ((sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)).val *ᵥ z) 2)]
  have hlt0 : Real.sqrt (H 0 + ε) < Real.sqrt (P 0) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith [min_le_left ((P 0 - H 0) / 2) ((P 1 - H 1) / 2)])
  have hlt1 : Real.sqrt (H 1 + ε) < Real.sqrt (P 1) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith [min_le_right ((P 0 - H 0) / 2) ((P 1 - H 1) / 2)])
  have hstrict : (1 - t) * Real.sqrt (H 0 + ε) + t * Real.sqrt (H 1 + ε) < (1 - t) * Real.sqrt (P 0) + t * Real.sqrt (P 1) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hlt0
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hlt0.le (sub_nonneg.mpr ht.2)) (mul_lt_mul_of_pos_left hlt1 ht0)
  have hsqrt_lt : Real.sqrt (H t) < Real.sqrt (P t) :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith)) (lt_of_le_of_lt hH_le (lt_of_lt_of_le hstrict hP_ge))
  have hHt_lt : H t < P t := by by_contra hge; push Not at hge; exact not_lt_of_ge (Real.sqrt_le_sqrt hge) hsqrt_lt
  dsimp only [H, P] at hHt_lt; linarith

private def parabPath (t : ℝ) : SL2C := ⟨!![1, I * (t : ℂ); 0, 1], by rw [Matrix.det_fin_two]; simp⟩

private lemma parabPath_stays_forwardCone {z : Fin 4 → ℂ} (hz0 : imVec z ∈ ForwardCone)
    (hz1 : imVec ((sl2cPairToComplexLorentz (parabPath 1, parabPath 1)).val *ᵥ z) ∈ ForwardCone)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    imVec ((sl2cPairToComplexLorentz (parabPath t, parabPath t)).val *ᵥ z) ∈ ForwardCone := by
  have hcoords (s : ℝ) :
      let y := imVec ((sl2cPairToComplexLorentz (parabPath s, parabPath s)).val *ᵥ z)
      y 0 + y 3 = (imVec z 0 + imVec z 3) + 2 * s * reVec z 1 - s ^ 2 * (imVec z 0 - imVec z 3) ∧
      y 0 - y 3 = imVec z 0 - imVec z 3 ∧ y 1 = imVec z 1 + s * (reVec z 0 - reVec z 3) ∧ y 2 = imVec z 2 := by
    intro y
    set w := (sl2cPairToComplexLorentz (parabPath s, parabPath s)).val *ᵥ z
    have hcm : complexMat w = (parabPath s).1 * complexMat z * (parabPath s).1ᵀ :=
      Spacetime.WightmanTube.complexMat_complexLorentzMat_mulVec (parabPath s) (parabPath s) z
    have h00 := congr_arg Complex.im (congr_fun (congr_fun hcm 0) 0)
    have h11 := congr_arg Complex.im (congr_fun (congr_fun hcm 1) 1)
    have h01 := congr_fun (congr_fun hcm 0) 1; have h10 := congr_fun (congr_fun hcm 1) 0
    simp only [parabPath, complexMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01 h10
    have hy1 : y 1 = (((z 1 - I * z 2) + I * (s : ℂ) * (z 0 - z 3) + ((z 1 + I * z 2) + I * (s : ℂ) * (z 0 - z 3))) / 2).im := by
      have h := congr_arg Complex.im (congr_arg (fun u => u / 2) (congr_arg₂ (· + ·) h01 h10))
      rw [show (w 1 - I * w 2 + (w 1 + I * w 2)) / 2 = w 1 by ring] at h
      exact h.trans (congr_arg Complex.im (by ring))
    have hy2 : y 2 = (I * ((z 1 - I * z 2) + I * (s : ℂ) * (z 0 - z 3) - ((z 1 + I * z 2) + I * (s : ℂ) * (z 0 - z 3))) / 2).im := by
      have h := congr_arg Complex.im (congr_arg (fun u => I * u / 2) (congr_arg₂ (· - ·) h01 h10))
      rw [show I * (w 1 - I * w 2 - (w 1 + I * w 2)) / 2 = w 2 by linear_combination -w 2 * Complex.I_sq] at h
      exact h.trans (congr_arg Complex.im (by ring))
    refine ⟨?_, ?_, by rw [hy1]; simp [imVec, reVec]; ring, by rw [hy2]; simp [imVec]⟩
    · change (w 0).im + (w 3).im = _; simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re] at h00
      simp only [imVec, reVec]; linarith
    · change (w 0).im - (w 3).im = _; simpa [imVec] using h11
  have hnull0 := (mem_forwardCone_iff_null _).mp hz0; have hnull1 := (mem_forwardCone_iff_null _).mp hz1
  have hc1 := hcoords 1; have hct := hcoords t; rw [mem_forwardCone_iff_null]
  have hpos_comb {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < (1 - t) * u + t * v := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simpa using hu
    · nlinarith [sub_nonneg.mpr ht.2]
  have hp_id : (imVec z 0 + imVec z 3) + 2 * t * reVec z 1 - t ^ 2 * (imVec z 0 - imVec z 3) =
      (1 - t) * (imVec z 0 + imVec z 3) + t * ((imVec z 0 + imVec z 3) + 2 * 1 * reVec z 1 - 1 ^ 2 * (imVec z 0 - imVec z 3)) +
      t * (1 - t) * (imVec z 0 - imVec z 3) := by ring
  have hq_id : ((imVec z 0 + imVec z 3) + 2 * t * reVec z 1 - t ^ 2 * (imVec z 0 - imVec z 3)) * (imVec z 0 - imVec z 3) -
        ((imVec z 1 + t * (reVec z 0 - reVec z 3)) ^ 2 + imVec z 2 ^ 2) =
      (1 - t) * ((imVec z 0 + imVec z 3) * (imVec z 0 - imVec z 3) - (imVec z 1 ^ 2 + imVec z 2 ^ 2)) +
      t * (((imVec z 0 + imVec z 3) + 2 * 1 * reVec z 1 - 1 ^ 2 * (imVec z 0 - imVec z 3)) * (imVec z 0 - imVec z 3) -
        ((imVec z 1 + 1 * (reVec z 0 - reVec z 3)) ^ 2 + imVec z 2 ^ 2)) +
      t * (1 - t) * ((imVec z 0 - imVec z 3) ^ 2 + (reVec z 0 - reVec z 3) ^ 2) := by ring
  refine ⟨by rw [hct.1, hp_id]; linarith [hpos_comb hnull0.1 (hc1.1 ▸ hnull1.1),
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hnull0.2.1.le],
    hct.2.1 ▸ hnull0.2.1, ?_⟩
  rw [hct.1, hct.2.1, hct.2.2.1, hct.2.2.2]
  have hq0 : 0 < (imVec z 0 + imVec z 3) * (imVec z 0 - imVec z 3) - (imVec z 1 ^ 2 + imVec z 2 ^ 2) := by linarith [hnull0.2.2]
  have hq1 : 0 < ((imVec z 0 + imVec z 3) + 2 * 1 * reVec z 1 - 1 ^ 2 * (imVec z 0 - imVec z 3)) * (imVec z 0 - imVec z 3) -
      ((imVec z 1 + 1 * (reVec z 0 - reVec z 3)) ^ 2 + imVec z 2 ^ 2) := by
    rw [← hc1.1, ← hc1.2.1, ← hc1.2.2.1, ← hc1.2.2.2]; linarith [hnull1.2.2]
  nlinarith [hpos_comb hq0 hq1, hq_id, mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
    sq_nonneg (imVec z 0 - imVec z 3), sq_nonneg (reVec z 0 - reVec z 3)]

/-! ### Section 2: Streater–Wightman Overlap Connectedness (`bhw_overlap_path_connected`) -/

private lemma bhw_overlap_path_of_real_factors {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) {A B R₁ R₂ A₀ B₀ : SL2C}
    (hfac : (A, B) = (R₁, sl2cConj R₁) * (A₀, B₀) * (R₂, sl2cConj R₂))
    (γ₀ : Path ((1 : SL2C), (1 : SL2C)) (A₀, B₀))
    (hγ₀ : ∀ t : unitInterval,
      complexLorentzActConfig (sl2cPairToComplexLorentz (γ₀ t))
        (complexLorentzActConfig (sl2cPairToComplexLorentz (R₂, sl2cConj R₂)) z) ∈ Spacetime.WightmanTube.ForwardTube m) :
    ∃ γ : Path ((1 : SL2C), (1 : SL2C)) (A, B),
      ∀ t : unitInterval, complexLorentzActConfig (sl2cPairToComplexLorentz (γ t)) z ∈ Spacetime.WightmanTube.ForwardTube m := by
  obtain ⟨ρ₁⟩ := sl2c_path_from_one R₁; obtain ⟨ρ₂⟩ := sl2c_path_from_one R₂
  let γ₂ : Path ((1 : SL2C), (1 : SL2C)) (R₂, sl2cConj R₂) :=
    ⟨⟨fun t => (ρ₂ t, sl2cConj (ρ₂ t)), ρ₂.continuous.prodMk (continuous_sl2cConj.comp ρ₂.continuous)⟩,
      by simp [ρ₂.source], by simp [ρ₂.target]⟩
  let γm : Path (R₂, sl2cConj R₂) ((A₀, B₀) * (R₂, sl2cConj R₂)) :=
    ⟨⟨fun t => γ₀ t * (R₂, sl2cConj R₂), γ₀.continuous.mul continuous_const⟩, by simp [γ₀.source], by simp [γ₀.target]⟩
  let γ₁ : Path ((A₀, B₀) * (R₂, sl2cConj R₂)) (A, B) :=
    ⟨⟨fun t => (ρ₁ t, sl2cConj (ρ₁ t)) * ((A₀, B₀) * (R₂, sl2cConj R₂)),
      (ρ₁.continuous.prodMk (continuous_sl2cConj.comp ρ₁.continuous)).mul continuous_const⟩,
      by simp [ρ₁.source], by change (ρ₁ 1, sl2cConj (ρ₁ 1)) * ((A₀, B₀) * (R₂, sl2cConj R₂)) = (A, B)
                              rw [ρ₁.target, ← mul_assoc, ← hfac]⟩
  refine ⟨(γ₂.trans γm).trans γ₁, fun t => ?_⟩
  rcases Path.trans_range (γ₂.trans γm) γ₁ ▸ Set.mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    rcases Path.trans_range γ₂ γm ▸ Set.mem_range_self s with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]; exact forwardTube_n_real_sl2c_invariant (ρ₂ u) hz
    · rw [← hu]; change complexLorentzActConfig (sl2cPairToComplexLorentz (γ₀ u * (R₂, sl2cConj R₂))) z ∈ _
      rw [map_mul, complexLorentzActConfig_mul]; exact hγ₀ u
  · rw [← hs]
    change complexLorentzActConfig (sl2cPairToComplexLorentz ((ρ₁ s, sl2cConj (ρ₁ s)) * ((A₀, B₀) * (R₂, sl2cConj R₂)))) z ∈ _
    rw [map_mul, complexLorentzActConfig_mul]
    have hmid : complexLorentzActConfig (sl2cPairToComplexLorentz ((A₀, B₀) * (R₂, sl2cConj R₂))) z ∈
        Spacetime.WightmanTube.ForwardTube m := by rw [map_mul, complexLorentzActConfig_mul]; simpa [γ₀.target] using hγ₀ 1
    exact forwardTube_n_real_sl2c_invariant (ρ₁ s) hmid

/-- **Streater–Wightman Overlap Connectedness Lemma (Theorem 2-11, All `m : ℕ`):**
For any `z ∈ ForwardTube m` and `(A, B) ∈ SL(2, ℂ) × SL(2, ℂ)` with `Λ(A, B) · z ∈ ForwardTube m`,
there exists a continuous path `γ` in `SL(2, ℂ) × SL(2, ℂ)` from `(1, 1)` to `(A, B)` such that
`Λ(γ t) · z ∈ ForwardTube m` for every `t ∈ [0, 1]`. -/
theorem bhw_overlap_path_connected {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) {A B : SL2C}
    (hΛz : complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z ∈ Spacetime.WightmanTube.ForwardTube m) :
    ∃ γ : Path ((1 : SL2C), (1 : SL2C)) (A, B),
      ∀ t : unitInterval, complexLorentzActConfig (sl2cPairToComplexLorentz (γ t)) z ∈ Spacetime.WightmanTube.ForwardTube m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨γA⟩ := sl2c_path_from_one A; obtain ⟨γB⟩ := sl2c_path_from_one B
    exact ⟨⟨⟨fun t => (γA t, γB t), γA.continuous.prodMk γB.continuous⟩,
      by simp [γA.source, γB.source], by simp [γA.target, γB.target]⟩, fun _ k => Fin.elim0 k⟩
  · set M : SL2C := (sl2cConj A)⁻¹ * B
    have hAB_M : (A, B) = (A, sl2cConj A) * (1, M) := Prod.ext (by simp) (by simp [M])
    rcases sl2c_jordan_normal_form M with ⟨S, lam, hlam, hS⟩ | ⟨S, hS⟩ | ⟨S, c, hS⟩
    · set a : ℝ := Real.log ‖lam‖; set θ : ℝ := Complex.arg lam
      have hlam_eq : Complex.exp ((a : ℂ) + I * (θ : ℂ)) = lam := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hlam),
          mul_comm I, Complex.norm_mul_exp_arg_mul_I]
      have hdiag : S⁻¹ * M * S = sl2cDiagExp ((a : ℂ) + I * (θ : ℂ)) := Subtype.ext (by
        rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagExp, hlam_eq]
        rw [← hlam_eq, ← Complex.exp_neg]; congr 1; ring)
      set R_S : SL2C := sl2cConj S; set R₀ : SL2C := sl2cDiagExp (((a : ℂ) - I * (θ : ℂ)) / 2)
      have hconjR₀ : sl2cConj R₀ = sl2cDiagExp (((a : ℂ) + I * (θ : ℂ)) / 2) := Subtype.ext (by
        ext i j; change (R₀.1.map (starRingEnd ℂ)) i j = (sl2cDiagExp (((a : ℂ) + I * (θ : ℂ)) / 2)).1 i j
        fin_cases i <;> fin_cases j <;>
          simp [R₀, sl2cDiagExp, ← Complex.exp_conj, map_div₀, map_ofNat, sub_eq_add_neg])
      have hfac0 : (1, sl2cDiagExp ((a : ℂ) + I * (θ : ℂ))) = (R₀, sl2cConj R₀) * (diagPathA a θ 1, diagPathB a θ 1) := by
        apply Prod.ext
        · change (1 : SL2C) = R₀ * diagPathA a θ 1
          simp only [R₀, diagPathA, ← sl2cDiagExp_add, Complex.ofReal_one, one_mul]
          rw [show ((a : ℂ) - I * (θ : ℂ)) / 2 + (-(a : ℂ) + I * (θ : ℂ)) / 2 = 0 by ring, sl2cDiagExp_zero]
        · change sl2cDiagExp ((a : ℂ) + I * (θ : ℂ)) = sl2cConj R₀ * diagPathB a θ 1
          simp only [hconjR₀, diagPathB, ← sl2cDiagExp_add, Complex.ofReal_one, one_mul]
          congr 1; ring
      set R₁ : SL2C := A * R_S * R₀; set R₂ : SL2C := R_S⁻¹
      have hfac : (A, B) = (R₁, sl2cConj R₁) * (diagPathA a θ 1, diagPathB a θ 1) * (R₂, sl2cConj R₂) := by
        have hRS : sl2cConj R_S = S := sl2cConj_involutive S
        have h1 : (1, M) = (R_S, sl2cConj R_S) * (1, sl2cDiagExp ((a : ℂ) + I * (θ : ℂ))) * (R₂, sl2cConj R₂) :=
          Prod.ext (by simp [R₂]) (by simp [R₂, hRS, ← hdiag, mul_assoc])
        rw [hAB_M, h1, hfac0]; exact Prod.ext (by simp [R₁, mul_assoc]) (by simp [R₁, mul_assoc])
      set w := complexLorentzActConfig (sl2cPairToComplexLorentz (R₂, sl2cConj R₂)) z
      have hw : w ∈ Spacetime.WightmanTube.ForwardTube m := forwardTube_n_real_sl2c_invariant R₂ hz
      have hw1 : complexLorentzActConfig (sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)) w ∈
          Spacetime.WightmanTube.ForwardTube m := by
        have hrel : complexLorentzActConfig (sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)) w =
            complexLorentzActConfig (sl2cPairToComplexLorentz (R₁⁻¹, sl2cConj R₁⁻¹))
              (complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z) := by
          simp only [w, ← complexLorentzActConfig_mul, ← map_mul, hfac]
          congr 2; exact Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
        rw [hrel]; exact forwardTube_n_real_sl2c_invariant R₁⁻¹ hΛz
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
        have hmem := Complex.arg_mem_Ioc lam
        refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun hpi => ?_⟩
        let k₀ : Fin m := ⟨0, hm⟩; have hcm := (complexMat_diagPath_mulVec a θ 1 (w k₀)).1
        rw [one_mul, hpi, mul_comm I, Complex.exp_pi_mul_I] at hcm
        have h00_0 : 0 < (complexMat (w k₀) 0 0).im := by simpa [complexMat, imVec] using ((mem_forwardCone_iff_null _).mp (hw k₀)).1
        have h00_1 : 0 < (complexMat ((sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)).val *ᵥ w k₀) 0 0).im := by
          have hk := hw1 k₀; change imVec ((sl2cPairToComplexLorentz (diagPathA a θ 1, diagPathB a θ 1)).val *ᵥ w k₀) ∈ ForwardCone at hk
          simpa [complexMat, imVec] using ((mem_forwardCone_iff_null _).mp hk).1
        rw [hpi] at h00_1; rw [hcm] at h00_1; simp at h00_1; linarith
      let γ₀ : Path ((1 : SL2C), (1 : SL2C)) (diagPathA a θ 1, diagPathB a θ 1) :=
        ⟨⟨fun t => (diagPathA a θ (t : ℝ), diagPathB a θ (t : ℝ)),
          (Continuous.subtype_mk (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _).prodMk
          (Continuous.subtype_mk (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _)⟩,
          by simp [diagPathA, diagPathB, sl2cDiagExp_zero], by simp⟩
      exact bhw_overlap_path_of_real_factors hz hfac γ₀ fun t k => diagPath_stays_forwardCone hθ (hw k) (hw1 k) t.2
    · set R_S : SL2C := sl2cConj S; set R₀ : SL2C := parabPath (-1)
      have hconjR₀ : sl2cConj R₀ = parabPath 1 := Subtype.ext (by
        ext i j; change (R₀.1.map (starRingEnd ℂ)) i j = (parabPath 1).1 i j
        fin_cases i <;> fin_cases j <;> simp [R₀, parabPath])
      have hparab_mul (s₁ s₂ : ℝ) : parabPath s₁ * parabPath s₂ = parabPath (s₁ + s₂) := Subtype.ext (by
        change (parabPath s₁).1 * (parabPath s₂).1 = (parabPath (s₁ + s₂)).1
        ext i j; fin_cases i <;> fin_cases j <;> simp [parabPath, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      have hparab0 : parabPath 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [parabPath])
      have hSM : S⁻¹ * M * S = parabPath 2 := Subtype.ext (by rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [parabPath]; ring)
      set R₁ : SL2C := A * R_S * R₀; set R₂ : SL2C := R_S⁻¹
      have hfac : (A, B) = (R₁, sl2cConj R₁) * (parabPath 1, parabPath 1) * (R₂, sl2cConj R₂) := by
        have hRS : sl2cConj R_S = S := sl2cConj_involutive S
        have hfac0 : (1, parabPath 2) = (R₀, sl2cConj R₀) * (parabPath 1, parabPath 1) :=
          Prod.ext (by simp [R₀, hparab_mul, hparab0]) (by simp [hconjR₀, hparab_mul]; norm_num)
        have h1 : (1, M) = (R_S, sl2cConj R_S) * (1, parabPath 2) * (R₂, sl2cConj R₂) :=
          Prod.ext (by simp [R₂]) (by simp [R₂, hRS, ← hSM, mul_assoc])
        rw [hAB_M, h1, hfac0]; exact Prod.ext (by simp [R₁, mul_assoc]) (by simp [R₁, mul_assoc])
      set w := complexLorentzActConfig (sl2cPairToComplexLorentz (R₂, sl2cConj R₂)) z
      have hw : w ∈ Spacetime.WightmanTube.ForwardTube m := forwardTube_n_real_sl2c_invariant R₂ hz
      have hw1 : complexLorentzActConfig (sl2cPairToComplexLorentz (parabPath 1, parabPath 1)) w ∈
          Spacetime.WightmanTube.ForwardTube m := by
        have hrel : complexLorentzActConfig (sl2cPairToComplexLorentz (parabPath 1, parabPath 1)) w =
            complexLorentzActConfig (sl2cPairToComplexLorentz (R₁⁻¹, sl2cConj R₁⁻¹))
              (complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z) := by
          simp only [w, ← complexLorentzActConfig_mul, ← map_mul, hfac]
          congr 2; exact Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
        rw [hrel]; exact forwardTube_n_real_sl2c_invariant R₁⁻¹ hΛz
      let γ₀ : Path ((1 : SL2C), (1 : SL2C)) (parabPath 1, parabPath 1) :=
        ⟨⟨fun t => (parabPath (t : ℝ), parabPath (t : ℝ)),
          (Continuous.subtype_mk (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _).prodMk
          (Continuous.subtype_mk (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _)⟩,
          by simp [hparab0], by simp⟩
      exact bhw_overlap_path_of_real_factors hz hfac γ₀ fun t k => parabPath_stays_forwardCone (hw k) (hw1 k) t.2
    · exfalso; set R_S : SL2C := sl2cConj S; set k₀ : Fin m := ⟨0, hm⟩
      set w := complexLorentzActConfig (sl2cPairToComplexLorentz (R_S⁻¹, sl2cConj R_S⁻¹)) z
      have hw : w ∈ Spacetime.WightmanTube.ForwardTube m := forwardTube_n_real_sl2c_invariant R_S⁻¹ hz
      have hw1 : complexLorentzActConfig (sl2cPairToComplexLorentz (1, S⁻¹ * M * S)) w ∈ Spacetime.WightmanTube.ForwardTube m := by
        have hRS : sl2cConj R_S = S := sl2cConj_involutive S
        have hrel : complexLorentzActConfig (sl2cPairToComplexLorentz (1, S⁻¹ * M * S)) w =
            complexLorentzActConfig (sl2cPairToComplexLorentz ((A * R_S)⁻¹, sl2cConj (A * R_S)⁻¹))
              (complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z) := by
          simp only [w, ← complexLorentzActConfig_mul, ← map_mul, hAB_M]
          congr 2; exact Prod.ext (by simp [mul_assoc]) (by simp [hRS, mul_assoc])
        rw [hrel]; exact forwardTube_n_real_sl2c_invariant (A * R_S)⁻¹ hΛz
      have h11 : complexMat ((sl2cPairToComplexLorentz (1, S⁻¹ * M * S)).val *ᵥ w k₀) 1 1 = -complexMat (w k₀) 1 1 := by
        have hcm : complexMat ((sl2cPairToComplexLorentz (1, S⁻¹ * M * S)).val *ᵥ w k₀) =
            (1 : SL2C).1 * complexMat (w k₀) * (S⁻¹ * M * S).1ᵀ :=
          Spacetime.WightmanTube.complexMat_complexLorentzMat_mulVec 1 (S⁻¹ * M * S) (w k₀)
        rw [hcm, hS]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hpos0 : 0 < (complexMat (w k₀) 1 1).im := by simpa [complexMat, imVec] using ((mem_forwardCone_iff_null _).mp (hw k₀)).2.1
      have hpos1 : 0 < (complexMat ((sl2cPairToComplexLorentz (1, S⁻¹ * M * S)).val *ᵥ w k₀) 1 1).im := by
        have hk := hw1 k₀; change imVec ((sl2cPairToComplexLorentz (1, S⁻¹ * M * S)).val *ᵥ w k₀) ∈ ForwardCone at hk
        simpa [complexMat, imVec] using ((mem_forwardCone_iff_null _).mp hk).2.1
      rw [h11, Complex.neg_im] at hpos1; linarith

/-- Corollary in `ComplexLorentzGroup`: continuous path from `1` to `sl2cPairToComplexLorentz (A, B)`
keeping `z` inside `ForwardTube m`. -/
theorem bhw_overlap_path_connected_lorentz {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) {A B : SL2C}
    (hΛz : complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z ∈ Spacetime.WightmanTube.ForwardTube m) :
    ∃ γ : Path (1 : ComplexLorentzGroup) (sl2cPairToComplexLorentz (A, B)),
      ∀ t : unitInterval, complexLorentzActConfig (γ t) z ∈ Spacetime.WightmanTube.ForwardTube m := by
  obtain ⟨γ, hγ⟩ := bhw_overlap_path_connected hz hΛz
  exact ⟨(γ.map continuous_sl2cPairToComplexLorentz).cast sl2cPairToComplexLorentz.map_one.symm rfl, hγ⟩

end
end SymmetryPhysics.Spacetime.Wightman
