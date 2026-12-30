/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.TwistedSzegoKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# All-`n` Fay Trisecant / Frobenius–Stickelberger Determinant Identity on Rectangular Tori

Proves the exact all-`n` (`n : ℕ`) Fay trisecant / Frobenius–Stickelberger determinant identity on
any rectangular torus `T²(L₁, L₂)` (`ρ = L₂ / L₁ > 0`):

1. **All-`n` Fay Trisecant Identity (`fay_trisecant_det`):** proves by induction on `n : ℕ` and
   the twisted elliptic Liouville theorem (`quasiperiodic_eq_zero_of_zero_residues`) that for every
   `n : ℕ`, `u ∉ ℤ + iρ ℤ`, and `z_i - w_j ∉ ℤ + iρ ℤ`:
   `det_{i, j} (ϑ₁(z_i - w_j + u) / (ϑ₁(u) ϑ₁(z_i - w_j))) =
     (ϑ₁(u + ∑_k (z_k - w_k)) / ϑ₁(u)) · (∏_{i < j} ϑ₁(z_i - z_j) ϑ₁(w_j - w_i)) / (∏_{i, j} ϑ₁(z_i - w_j))`.
2. **Dimensionless Twisted Szegő Determinant (`det_twistedSzegoDimless_eq`):** extracts the
   exact gauge phase `e^{2π i α₁ ∑(z_k - w_k)}` and `η(iρ)^n` outside the determinant.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real BigOperators Matrix Topology
open Filter Metric Set Function
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Exact All-`n` Fay Trisecant Determinant Identity -/

/-- **All-`n` Fay Trisecant / Frobenius–Stickelberger Determinant Identity:**
for every `ρ > 0`, `u ∉ ℤ + iρ ℤ`, `n : ℕ`, and `z, w : Fin n → ℂ` with `z i - w j ∉ ℤ + iρ ℤ`:
`det_{i, j} (ϑ₁(z_i - w_j + u) / (ϑ₁(u) ϑ₁(z_i - w_j))) =
  (ϑ₁(u + ∑_k (z_k - w_k)) / ϑ₁(u)) · (∏_{i < j} ϑ₁(z_i - z_j) ϑ₁(w_j - w_i)) / (∏_{i, j} ϑ₁(z_i - w_j))`. -/
theorem fay_trisecant_det {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ} (hu : NotInComplexLattice ρ u) :
    ∀ {n : ℕ} (z w : Fin n → ℂ),
      (∀ i j : Fin n, NotInComplexLattice ρ (z i - w j)) →
      (Matrix.of fun i j : Fin n => cauchyThetaKernel ρ u (z i - w j)).det =
        (jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k)) / jacobiTheta1Rect ρ u) *
          ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
              (jacobiTheta1Rect ρ (z i - z j) * jacobiTheta1Rect ρ (w j - w i))) /
            (∏ i : Fin n, ∏ j : Fin n, jacobiTheta1Rect ρ (z i - w j))) := by
  intro n
  induction n with
  | zero =>
    intro z w _
    have hu_ne : jacobiTheta1Rect ρ u ≠ 0 := (jacobiTheta1Rect_ne_zero_iff hρ u).mpr hu
    simp [div_self hu_ne]
  | succ m ih =>
    intro z w hzw
    have hu_ne : jacobiTheta1Rect ρ u ≠ 0 := (jacobiTheta1Rect_ne_zero_iff hρ u).mpr hu
    by_cases hdw : ∀ a b : Fin (m + 1), a ≠ b → NotInComplexLattice ρ (w a - w b)
    · let S : Finset ℂ := Finset.univ.image w
      let z' : Fin m → ℂ := fun i => z i.succ
      let lhs : ℂ → ℂ := fun ζ =>
        (Matrix.of fun i j : Fin (m + 1) => cauchyThetaKernel ρ u (Fin.cases ζ z' i - w j)).det
      let rhs : ℂ → ℂ := fun ζ =>
        (jacobiTheta1Rect ρ (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ)) / jacobiTheta1Rect ρ u) *
          (((∏ j : Fin m, (jacobiTheta1Rect ρ (ζ - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0))) *
            (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i < j),
              (jacobiTheta1Rect ρ (z' i - z' j) * jacobiTheta1Rect ρ (w j.succ - w i.succ)))) /
          ((∏ j : Fin (m + 1), jacobiTheta1Rect ρ (ζ - w j)) *
            (∏ i : Fin m, ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (z' i - w j))))
      let h : ℂ → ℂ := fun ζ => lhs ζ - rhs ζ
      have hgood_w : ∀ ζ : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (ζ - a)) →
          ∀ j : Fin (m + 1), NotInComplexLattice ρ (ζ - w j) := fun ζ hζ j =>
        hζ (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j))
      have hdiff_h : ∀ ζ : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (ζ - a)) → DifferentiableAt ℂ h ζ := by
        intro ζ hζ
        have hζj := hgood_w ζ hζ
        have hdlhs : DifferentiableAt ℂ lhs ζ := by
          have : lhs = fun t => ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
              cauchyThetaKernel ρ u (t - w j) *
              (Matrix.of fun i k : Fin m => cauchyThetaKernel ρ u (z' i - w (j.succAbove k))).det :=
            funext fun t => by
              dsimp [lhs]; rw [Matrix.det_succ_row_zero]
              refine Finset.sum_congr rfl fun j _ => by simp [Matrix.submatrix]
          rw [this]
          refine DifferentiableAt.fun_sum fun j _ => ?_
          have hth : DifferentiableAt ℂ (fun t => cauchyThetaKernel ρ u (t - w j)) ζ := by
            unfold cauchyThetaKernel
            exact ((differentiable_jacobiTheta1Rect hρ _).comp ζ (by fun_prop)).div
              (differentiableAt_const _ |>.mul ((differentiable_jacobiTheta1Rect hρ _).comp ζ (by fun_prop)))
              (mul_ne_zero hu_ne ((jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hζj j)))
          exact ((differentiableAt_const _).mul hth).mul (differentiableAt_const _)
        have hdrhs : DifferentiableAt ℂ rhs ζ := by
          have hd1 : DifferentiableAt ℂ (fun t => jacobiTheta1Rect ρ (u + (t - w 0) + ∑ k : Fin m, (z' k - w k.succ)) /
              jacobiTheta1Rect ρ u) ζ :=
            ((differentiable_jacobiTheta1Rect hρ _).comp ζ (by fun_prop)).div_const _
          have hd2 : DifferentiableAt ℂ (fun t => ∏ j : Fin m, (jacobiTheta1Rect ρ (t - z' j) *
              jacobiTheta1Rect ρ (w j.succ - w 0))) ζ := by
            have h0 := DifferentiableAt.finsetProd (u := Finset.univ)
              (f := fun (j : Fin m) (t : ℂ) => jacobiTheta1Rect ρ (t - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0))
              fun j _ => ((differentiable_jacobiTheta1Rect hρ _).comp ζ (by fun_prop)).mul (differentiableAt_const _)
            exact h0.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Finset.prod_apply])
          have hd3 : DifferentiableAt ℂ (fun t => ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (t - w j)) ζ := by
            have h0 := DifferentiableAt.finsetProd (u := Finset.univ)
              (f := fun (j : Fin (m + 1)) (t : ℂ) => jacobiTheta1Rect ρ (t - w j))
              fun j _ => (differentiable_jacobiTheta1Rect hρ _).comp ζ (by fun_prop)
            exact h0.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Finset.prod_apply])
          have hden_ne : (∏ j : Fin (m + 1), jacobiTheta1Rect ρ (ζ - w j)) *
              (∏ i : Fin m, ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (z' i - w j)) ≠ 0 :=
            mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hζj j))
              (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
                (jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hzw i.succ j))
          exact hd1.mul ((hd2.mul (differentiableAt_const _)).div (hd3.mul (differentiableAt_const _)) hden_ne)
        exact hdlhs.sub hdrhs
      have hp1_h : ∀ ζ : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (ζ - a)) → h (ζ + 1) = h ζ := fun ζ _ => by
        dsimp [h, lhs, rhs]
        have hl : (Matrix.of fun i j : Fin (m + 1) => cauchyThetaKernel ρ u (Fin.cases (ζ + 1) z' i - w j)).det =
            (Matrix.of fun i j : Fin (m + 1) => cauchyThetaKernel ρ u (Fin.cases ζ z' i - w j)).det := by
          congr 1; ext i j; cases i using Fin.cases with
          | zero => simp [show ζ + 1 - w j = (ζ - w j) + 1 by ring, cauchyThetaKernel_add_one hρ]
          | succ k => simp
        have ha1 : jacobiTheta1Rect ρ (u + (ζ + 1 - w 0) + ∑ k : Fin m, (z' k - w k.succ)) =
            -jacobiTheta1Rect ρ (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ)) := by
          rw [show u + (ζ + 1 - w 0) + ∑ k : Fin m, (z' k - w k.succ) =
            (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ)) + 1 by ring, jacobiTheta1Rect_add_one hρ]
        have ha2 : (∏ j : Fin m, (jacobiTheta1Rect ρ (ζ + 1 - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0))) =
            (-1 : ℂ) ^ m * ∏ j : Fin m, (jacobiTheta1Rect ρ (ζ - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0)) := by
          rw [show (-1 : ℂ) ^ m = ∏ _ : Fin m, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by
            rw [show ζ + 1 - z' j = (ζ - z' j) + 1 by ring, jacobiTheta1Rect_add_one hρ]; ring
        have ha3 : (∏ j : Fin (m + 1), jacobiTheta1Rect ρ (ζ + 1 - w j)) =
            (-1 : ℂ) ^ (m + 1) * ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (ζ - w j) := by
          rw [show (-1 : ℂ) ^ (m + 1) = ∏ _ : Fin (m + 1), (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by
            rw [show ζ + 1 - w j = (ζ - w j) + 1 by ring, jacobiTheta1Rect_add_one hρ]; ring
        have hne1 : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        rw [hl, ha1, ha2, ha3, pow_succ]; field_simp [hne1]
      have hp2_h : ∀ ζ : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (ζ - a)) →
          h (ζ + Complex.I * (ρ : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * u) * h ζ := fun ζ _ => by
        dsimp [h, lhs, rhs]
        have hl : (Matrix.of fun i j : Fin (m + 1) =>
              cauchyThetaKernel ρ u (Fin.cases (ζ + Complex.I * (ρ : ℂ)) z' i - w j)).det =
            Complex.exp (-2 * Real.pi * Complex.I * u) *
              (Matrix.of fun i j : Fin (m + 1) => cauchyThetaKernel ρ u (Fin.cases ζ z' i - w j)).det := by
          rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : (Matrix.of fun i l : Fin (m + 1) =>
                cauchyThetaKernel ρ u (Fin.cases (ζ + Complex.I * (ρ : ℂ)) z' i - w l)).submatrix Fin.succ j.succAbove =
              (Matrix.of fun i l : Fin (m + 1) =>
                cauchyThetaKernel ρ u (Fin.cases ζ z' i - w l)).submatrix Fin.succ j.succAbove := by
            ext a b; simp
          simp only [Matrix.of_apply, Fin.cases_zero, hsub]
          rw [show ζ + Complex.I * (ρ : ℂ) - w j = (ζ - w j) + Complex.I * (ρ : ℂ) by ring,
            cauchyThetaKernel_add_I_mul hρ]; ring
        have ha1 : jacobiTheta1Rect ρ (u + (ζ + Complex.I * (ρ : ℂ) - w 0) + ∑ k : Fin m, (z' k - w k.succ)) =
            -Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ))) *
              jacobiTheta1Rect ρ (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ)) := by
          rw [show u + (ζ + Complex.I * (ρ : ℂ) - w 0) + ∑ k : Fin m, (z' k - w k.succ) =
            (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ)) + Complex.I * (ρ : ℂ) by ring,
            jacobiTheta1Rect_add_I_mul hρ]
        have ha2 : (∏ j : Fin m, (jacobiTheta1Rect ρ (ζ + Complex.I * (ρ : ℂ) - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0))) =
            ((-1 : ℂ) ^ m * Complex.exp (∑ j : Fin m, ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - z' j)))) *
              ∏ j : Fin m, (jacobiTheta1Rect ρ (ζ - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0)) := by
          rw [Complex.exp_sum, show (-1 : ℂ) ^ m = ∏ _ : Fin m, (-1 : ℂ) by simp,
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by
            rw [show ζ + Complex.I * (ρ : ℂ) - z' j = (ζ - z' j) + Complex.I * (ρ : ℂ) by ring,
              jacobiTheta1Rect_add_I_mul hρ]; ring
        have ha3 : (∏ j : Fin (m + 1), jacobiTheta1Rect ρ (ζ + Complex.I * (ρ : ℂ) - w j)) =
            ((-1 : ℂ) ^ (m + 1) * Complex.exp (∑ j : Fin (m + 1), ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - w j)))) *
              ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (ζ - w j) := by
          rw [Complex.exp_sum, show (-1 : ℂ) ^ (m + 1) = ∏ _ : Fin (m + 1), (-1 : ℂ) by simp,
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by
            rw [show ζ + Complex.I * (ρ : ℂ) - w j = (ζ - w j) + Complex.I * (ρ : ℂ) by ring,
              jacobiTheta1Rect_add_I_mul hρ]; ring
        have hexp_ratio : Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ))) *
            Complex.exp (∑ j : Fin m, ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - z' j))) /
            Complex.exp (∑ j : Fin (m + 1), ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - w j))) =
            Complex.exp (-2 * Real.pi * Complex.I * u) := by
          rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1
          rw [Fin.sum_univ_succ]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
        have hne1 : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have hne2 : Complex.exp (∑ j : Fin (m + 1), ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - w j))) ≠ 0 :=
          Complex.exp_ne_zero _
        rw [hl, ha1, ha2, ha3, pow_succ]
        set E1 := Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (u + (ζ - w 0) + ∑ k : Fin m, (z' k - w k.succ)))
        set E2 := Complex.exp (∑ j : Fin m, ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - z' j)))
        set E3 := Complex.exp (∑ j : Fin (m + 1), ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (ζ - w j)))
        have hrr : ∀ (N U P Q D1 D2 : ℂ),
            (-E1 * N / U) * (((-1 : ℂ) ^ m * E2 * P * Q) / (((-1 : ℂ) ^ m * (-1 : ℂ) * E3 * D1) * D2)) =
            (E1 * E2 / E3) * (N / U * (P * Q / (D1 * D2))) := fun N U P Q D1 D2 => by
          field_simp [hne1, hne2]
        rw [hrr, hexp_ratio]; ring
      have hres_h : ∀ a ∈ S, Tendsto (fun ζ : ℂ => (ζ - a) * h ζ) (𝓝[≠] a) (𝓝 0) := by
        intro a ha
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
        let w' : Fin m → ℂ := fun j => w (k.succAbove j)
        have hres_lhs : Tendsto (fun ζ : ℂ => (ζ - w k) * lhs ζ) (𝓝[≠] (w k))
            (𝓝 ((-1 : ℂ) ^ (k : ℕ) * (deriv (jacobiTheta1Rect ρ) 0)⁻¹ *
              (Matrix.of fun i j : Fin m => cauchyThetaKernel ρ u (z' i - w' j)).det)) := by
          have hlhs_exp : ∀ ζ : ℂ, (ζ - w k) * lhs ζ =
              ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
                ((ζ - w k) * cauchyThetaKernel ρ u (ζ - w j)) *
                (Matrix.of fun i l : Fin m => cauchyThetaKernel ρ u (z' i - w (j.succAbove l))).det := fun ζ => by
            dsimp [lhs]; rw [Matrix.det_succ_row_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [Matrix.submatrix]; ring
          simp_rw [hlhs_exp]
          have hsum_lim : Tendsto (fun ζ : ℂ => ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
                ((ζ - w k) * cauchyThetaKernel ρ u (ζ - w j)) *
                (Matrix.of fun i l : Fin m => cauchyThetaKernel ρ u (z' i - w (j.succAbove l))).det)
              (𝓝[≠] (w k))
              (𝓝 (∑ j : Fin (m + 1), if j = k then
                (-1 : ℂ) ^ (k : ℕ) * (deriv (jacobiTheta1Rect ρ) 0)⁻¹ *
                  (Matrix.of fun i l : Fin m => cauchyThetaKernel ρ u (z' i - w (k.succAbove l))).det
                else 0)) := by
            refine tendsto_finsetSum _ fun j _ => ?_
            by_cases hjk : j = k
            · subst hjk; rw [if_pos rfl]
              have hkc : Tendsto (fun ζ : ℂ => (ζ - w j) * cauchyThetaKernel ρ u (ζ - w j))
                  (𝓝[≠] (w j)) (𝓝 ((deriv (jacobiTheta1Rect ρ) 0)⁻¹)) := by
                have hnum : Tendsto (fun ζ : ℂ => jacobiTheta1Rect ρ (ζ - w j + u) / jacobiTheta1Rect ρ u)
                    (𝓝[≠] (w j)) (𝓝 1) := by
                  have hc : ContinuousAt (fun ζ : ℂ => jacobiTheta1Rect ρ (ζ - w j + u) / jacobiTheta1Rect ρ u) (w j) :=
                    ((differentiable_jacobiTheta1Rect hρ _).continuousAt.comp (by fun_prop)).div_const _
                  simpa [sub_self, zero_add, div_self hu_ne] using hc.tendsto.mono_left nhdsWithin_le_nhds
                have hprod := hnum.mul (tendsto_sub_div_jacobiTheta1Rect hρ (w j))
                rw [one_mul] at hprod
                exact hprod.congr fun ζ => by unfold cauchyThetaKernel; ring
              exact (tendsto_const_nhds.mul hkc).mul tendsto_const_nhds
            · rw [if_neg hjk]
              have hcont : ContinuousAt (fun ζ : ℂ => cauchyThetaKernel ρ u (ζ - w j)) (w k) := by
                unfold cauchyThetaKernel
                exact ((differentiable_jacobiTheta1Rect hρ _).continuousAt.comp (by fun_prop)).div
                  (continuousAt_const.mul ((differentiable_jacobiTheta1Rect hρ _).continuousAt.comp (by fun_prop)))
                  (mul_ne_zero hu_ne ((jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hdw k j (Ne.symm hjk))))
              have hsub : Tendsto (fun ζ : ℂ => ζ - w k) (𝓝[≠] (w k)) (𝓝 0) := by
                have hc : Continuous (fun ζ : ℂ => ζ - w k) := continuous_id.sub continuous_const
                simpa [sub_self] using (hc.continuousAt (x := w k)).tendsto.mono_left (nhdsWithin_le_nhds (s := {w k}ᶜ))
              have h0 : Tendsto (fun ζ : ℂ => (ζ - w k) * cauchyThetaKernel ρ u (ζ - w j)) (𝓝[≠] (w k)) (𝓝 0) := by
                simpa [zero_mul] using hsub.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
              simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
          simpa [w'] using hsum_lim
        have hres_rhs : Tendsto (fun ζ : ℂ => (ζ - w k) * rhs ζ) (𝓝[≠] (w k))
            (𝓝 ((-1 : ℂ) ^ (k : ℕ) * (deriv (jacobiTheta1Rect ρ) 0)⁻¹ *
              (Matrix.of fun i j : Fin m => cauchyThetaKernel ρ u (z' i - w' j)).det)) := by
          have hih := ih z' w' (fun i j => hzw i.succ (k.succAbove j))
          have hsum_eq : u + (w k - w 0) + ∑ j : Fin m, (z' j - w j.succ) =
              u + ∑ j : Fin m, (z' j - w' j) := by
            have hwsum : w 0 + ∑ j : Fin m, w j.succ = w k + ∑ j : Fin m, w' j := by
              rw [← Fin.sum_univ_succ, ← Fin.sum_univ_succAbove w k]
            simp only [Finset.sum_sub_distrib]; linear_combination -hwsum
          have hwk_ne : ∀ j : Fin m, jacobiTheta1Rect ρ (w k - w' j) ≠ 0 := fun j =>
            (jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hdw k (k.succAbove j) (Fin.succAbove_ne k j).symm)
          have hzw_ne : ∀ i : Fin m, jacobiTheta1Rect ρ (z' i - w k) ≠ 0 := fun i =>
            (jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hzw i.succ k)
          have hzw'_ne : ∀ i j : Fin m, jacobiTheta1Rect ρ (z' i - w' j) ≠ 0 := fun i j =>
            (jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hzw i.succ (k.succAbove j))
          let rest : ℂ → ℂ := fun ζ =>
            (jacobiTheta1Rect ρ (u + (ζ - w 0) + ∑ j : Fin m, (z' j - w j.succ)) / jacobiTheta1Rect ρ u) *
              (((∏ j : Fin m, (jacobiTheta1Rect ρ (ζ - z' j) * jacobiTheta1Rect ρ (w j.succ - w 0))) *
                (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i < j),
                  (jacobiTheta1Rect ρ (z' i - z' j) * jacobiTheta1Rect ρ (w j.succ - w i.succ)))) /
              ((∏ j : Fin m, jacobiTheta1Rect ρ (ζ - w' j)) *
                (∏ i : Fin m, ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (z' i - w j))))
          have hrew : ∀ ζ : ℂ, (ζ - w k) * rhs ζ =
              ((ζ - w k) / jacobiTheta1Rect ρ (ζ - w k)) * rest ζ := fun ζ => by
            dsimp [rhs, rest, w']
            rw [Fin.prod_univ_succAbove (fun j => jacobiTheta1Rect ρ (ζ - w j)) k]; ring
          have hrest_cont : ContinuousAt rest (w k) := by
            dsimp [rest]
            refine (((differentiable_jacobiTheta1Rect hρ _).continuousAt.comp (by fun_prop)).div_const _).mul ?_
            refine ((continuous_finsetProd _ fun j _ =>
                ((differentiable_jacobiTheta1Rect hρ).continuous.comp (by fun_prop)).mul continuous_const).continuousAt.mul
                continuousAt_const).div
              ((continuous_finsetProd _ fun j _ =>
                (differentiable_jacobiTheta1Rect hρ).continuous.comp (by fun_prop)).continuousAt.mul
                continuousAt_const) ?_
            exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hwk_ne j)
              (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
                (jacobiTheta1Rect_ne_zero_iff hρ _).mpr (hzw i.succ j))
          have hrest_val : rest (w k) = (-1 : ℂ) ^ (k : ℕ) *
              (Matrix.of fun i j : Fin m => cauchyThetaKernel ρ u (z' i - w' j)).det := by
            rw [hih]; dsimp only [rest]; rw [hsum_eq]
            have hw_vand : (∏ j : Fin m, jacobiTheta1Rect ρ (w j.succ - w 0)) *
                (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i < j), jacobiTheta1Rect ρ (w j.succ - w i.succ)) =
                (∏ a ∈ Finset.univ.filter (fun a => a < k), jacobiTheta1Rect ρ (w k - w a)) *
                (∏ b ∈ Finset.univ.filter (fun b => k < b), jacobiTheta1Rect ρ (w b - w k)) *
                (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i < j), jacobiTheta1Rect ρ (w' j - w' i)) := by
              rw [← prod_lt_succ (fun i j => jacobiTheta1Rect ρ (w j - w i)),
                prod_lt_remove k (fun i j => jacobiTheta1Rect ρ (w j - w i))]
            have hneg_z : (∏ j : Fin m, jacobiTheta1Rect ρ (w k - z' j)) =
                (-1 : ℂ) ^ m * ∏ i : Fin m, jacobiTheta1Rect ρ (z' i - w k) := by
              rw [show (-1 : ℂ) ^ m = ∏ _ : Fin m, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => by
                rw [show w k - z' j = -(z' j - w k) by ring, jacobiTheta1Rect_neg]; ring
            have hneg_w : (∏ a ∈ Finset.univ.filter (fun a => a < k), jacobiTheta1Rect ρ (w k - w a)) *
                (∏ b ∈ Finset.univ.filter (fun b => k < b), jacobiTheta1Rect ρ (w b - w k)) =
                (-1 : ℂ) ^ (m - (k : ℕ)) * ∏ j : Fin m, jacobiTheta1Rect ρ (w k - w' j) := by
              have hcard : (Finset.univ.filter (fun b : Fin (m + 1) => k < b)).card = m - (k : ℕ) := by
                have heq : Finset.univ.filter (fun b : Fin (m + 1) => k < b) =
                    (Finset.Ioc k (Fin.last m)) := by ext b; simp [Fin.le_last]
                rw [heq, Fin.card_Ioc]; simp
              have hflip : (∏ b ∈ Finset.univ.filter (fun b => k < b), jacobiTheta1Rect ρ (w b - w k)) =
                  (-1 : ℂ) ^ (m - (k : ℕ)) *
                    ∏ b ∈ Finset.univ.filter (fun b => k < b), jacobiTheta1Rect ρ (w k - w b) := by
                rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun b _ => by
                  rw [show w b - w k = -(w k - w b) by ring, jacobiTheta1Rect_neg]; ring
              have hsplit_w : (∏ a ∈ Finset.univ.filter (fun a => a < k), jacobiTheta1Rect ρ (w k - w a)) *
                  (∏ b ∈ Finset.univ.filter (fun b => k < b), jacobiTheta1Rect ρ (w k - w b)) =
                  ∏ j : Fin m, jacobiTheta1Rect ρ (w k - w' j) := by
                rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 =>
                  lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
                refine Finset.prod_bij (fun x hx => ?_) ?_ ?_ ?_ ?_
                · exact (Fin.exists_succAbove_eq (show x ≠ k by
                    rcases Finset.mem_union.mp hx with h | h
                    · exact ne_of_lt (Finset.mem_filter.mp h).2
                    · exact ne_of_gt (Finset.mem_filter.mp h).2)).choose
                · intro _ _; exact Finset.mem_univ _
                · intro x₁ hx₁ x₂ hx₂ heq
                  have h1 := (Fin.exists_succAbove_eq (show x₁ ≠ k by
                    rcases Finset.mem_union.mp hx₁ with h | h
                    · exact ne_of_lt (Finset.mem_filter.mp h).2
                    · exact ne_of_gt (Finset.mem_filter.mp h).2)).choose_spec
                  have h2 := (Fin.exists_succAbove_eq (show x₂ ≠ k by
                    rcases Finset.mem_union.mp hx₂ with h | h
                    · exact ne_of_lt (Finset.mem_filter.mp h).2
                    · exact ne_of_gt (Finset.mem_filter.mp h).2)).choose_spec
                  rw [← h1, ← h2, heq]
                · intro j _
                  refine ⟨k.succAbove j, ?_, ?_⟩
                  · rcases lt_or_gt_of_ne (Fin.succAbove_ne k j) with hlt | hgt
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
                  · exact Fin.succAbove_right_injective
                      (Fin.exists_succAbove_eq (Fin.succAbove_ne k j)).choose_spec
                · intro x hx
                  have h1 := (Fin.exists_succAbove_eq (show x ≠ k by
                    rcases Finset.mem_union.mp hx with h | h
                    · exact ne_of_lt (Finset.mem_filter.mp h).2
                    · exact ne_of_gt (Finset.mem_filter.mp h).2)).choose_spec
                  dsimp [w']; rw [h1]
              rw [hflip]; linear_combination (-1 : ℂ) ^ (m - (k : ℕ)) * hsplit_w
            have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - (k : ℕ)) = (-1 : ℂ) ^ (k : ℕ) := by
              rw [← pow_add, show m + (m - (k : ℕ)) = 2 * (m - (k : ℕ)) + (k : ℕ) by omega,
                pow_add, pow_mul]; norm_num
            have hden_split : (∏ i : Fin m, ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (z' i - w j)) =
                (∏ i : Fin m, jacobiTheta1Rect ρ (z' i - w k)) *
                  (∏ i : Fin m, ∏ j : Fin m, jacobiTheta1Rect ρ (z' i - w' j)) := by
              simp_rw [Fin.prod_univ_succAbove (fun j => jacobiTheta1Rect ρ (z' _ - w j)) k]
              exact Finset.prod_mul_distrib
            simp_rw [Finset.prod_mul_distrib]
            rw [mul_assoc (∏ j : Fin m, jacobiTheta1Rect ρ (w k - z' j)),
              mul_left_comm (∏ j : Fin m, jacobiTheta1Rect ρ (w j.succ - w 0)),
              hw_vand, hneg_z, hneg_w, hden_split]
            have hneA : (∏ j : Fin m, jacobiTheta1Rect ρ (w k - w' j)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ => hwk_ne j
            have hneB : (∏ i : Fin m, jacobiTheta1Rect ρ (z' i - w k)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ => hzw_ne i
            have hneC : (∏ i : Fin m, ∏ j : Fin m, jacobiTheta1Rect ρ (z' i - w' j)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hzw'_ne i j
            field_simp [hu_ne, hneA, hneB, hneC]
            linear_combination (jacobiTheta1Rect ρ (u + ∑ j : Fin m, (z' j - w' j)) *
              (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i < j), jacobiTheta1Rect ρ (z' i - z' j)) *
              (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i < j), jacobiTheta1Rect ρ (w' j - w' i))) * hsign
          simp_rw [hrew]
          have hlim := (tendsto_sub_div_jacobiTheta1Rect hρ (w k)).mul
            (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
          rw [hrest_val, show (deriv (jacobiTheta1Rect ρ) 0)⁻¹ * ((-1 : ℂ) ^ (k : ℕ) *
            (Matrix.of fun i j : Fin m => cauchyThetaKernel ρ u (z' i - w' j)).det) =
            (-1 : ℂ) ^ (k : ℕ) * (deriv (jacobiTheta1Rect ρ) 0)⁻¹ *
            (Matrix.of fun i j : Fin m => cauchyThetaKernel ρ u (z' i - w' j)).det by ring] at hlim
          exact hlim
        have hsub := hres_lhs.sub hres_rhs
        rw [sub_self] at hsub
        exact hsub.congr fun ζ => by dsimp [h]; ring
      have hzero := quasiperiodic_eq_zero_of_zero_residues hρ hu S hdiff_h hp1_h hp2_h hres_h (z 0) (by
        intro a ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha; exact hzw 0 j)
      have heq : lhs (z 0) = rhs (z 0) := sub_eq_zero.mp hzero
      have hl_eq : lhs (z 0) = (Matrix.of fun i j : Fin (m + 1) => cauchyThetaKernel ρ u (z i - w j)).det := by
        dsimp [lhs]; congr 1; ext i j; cases i using Fin.cases <;> rfl
      have hr_eq : rhs (z 0) = (jacobiTheta1Rect ρ (u + ∑ k : Fin (m + 1), (z k - w k)) / jacobiTheta1Rect ρ u) *
          ((∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j),
              (jacobiTheta1Rect ρ (z i - z j) * jacobiTheta1Rect ρ (w j - w i))) /
            (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (z i - w j))) := by
        dsimp [rhs, z']
        rw [Fin.sum_univ_succ, ← add_assoc,
          prod_lt_succ (fun i j => jacobiTheta1Rect ρ (z i - z j) * jacobiTheta1Rect ρ (w j - w i)),
          Fin.prod_univ_succ (fun i => ∏ j : Fin (m + 1), jacobiTheta1Rect ρ (z i - w j))]
      rw [← hl_eq, ← hr_eq, heq]
    · push Not at hdw
      obtain ⟨a, b, hab, hlat⟩ := hdw
      simp only [NotInComplexLattice, not_forall, not_ne_iff] at hlat
      obtain ⟨n₀, m₀, hwb⟩ := hlat
      set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j => cauchyThetaKernel ρ u (z i - w j)
      set c : ℂ := Complex.exp (-2 * Real.pi * Complex.I * u * (m₀ : ℂ))
      have hdet0 : M.det = 0 := by
        have hcol : ∀ i : Fin (m + 1), M i b = c * M i a := fun i => by
          dsimp [M, c]
          have : z i - w b = (z i - w a) + (n₀ : ℂ) + Complex.I * (ρ : ℂ) * (m₀ : ℂ) := by linear_combination hwb
          rw [this, cauchyThetaKernel_add_lattice hρ]
        have hM_eq : M = M.updateCol b (c • fun i => M i a) := by
          ext i j; by_cases hjb : j = b
          · subst hjb; simp [Matrix.updateCol_self, hcol i]
          · simp [Matrix.updateCol_ne hjb]
        rw [hM_eq, Matrix.det_updateCol_smul,
          Matrix.det_zero_of_column_eq hab (fun i => by simp [Matrix.updateCol_ne hab, Matrix.updateCol_self]),
          mul_zero]
      have hrhs0 : (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (jacobiTheta1Rect ρ (z i - z j) * jacobiTheta1Rect ρ (w j - w i))) = 0 := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩) ?_
          have h0 : jacobiTheta1Rect ρ (w b - w a) = 0 :=
            (jacobiTheta1Rect_eq_zero_iff hρ _).mpr ⟨-n₀, -m₀, by push_cast; linear_combination -hwb⟩
          rw [h0, mul_zero]
        · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
          refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩) ?_
          have h0 : jacobiTheta1Rect ρ (w a - w b) = 0 :=
            (jacobiTheta1Rect_eq_zero_iff hρ _).mpr ⟨n₀, m₀, hwb⟩
          rw [h0, mul_zero]
      rw [hdet0, hrhs0, zero_div, mul_zero]

/-- **Fay Trisecant Determinant Identity for the Dimensionless Twisted Szegő Kernel `K_α`:**
extracts the gauge phase `e^{2π i α₁ ∑(z_k - w_k)}` and `η(iρ)^n` outside the determinant. -/
theorem det_twistedSzegoDimless_eq {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ × ℝ}
    (hα : NotInComplexLattice ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)))
    {n : ℕ} (z w : Fin n → ℂ)
    (hzw : ∀ i j : Fin n, NotInComplexLattice ρ (z i - w j)) :
    (Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det =
      Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * ∑ k : Fin n, (z k - w k)) *
        (dedekindEtaRect ρ : ℂ) ^ n *
        (jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ) + ∑ k : Fin n, (z k - w k)) /
          jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            (jacobiTheta1Rect ρ (z i - z j) * jacobiTheta1Rect ρ (w j - w i))) /
          (∏ i : Fin n, ∏ j : Fin n, jacobiTheta1Rect ρ (z i - w j))) := by
  set u : ℂ := (α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)
  have hmat : (Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)) =
      Matrix.diagonal (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * z i) * (dedekindEtaRect ρ : ℂ)) *
        (Matrix.of fun i j : Fin n => cauchyThetaKernel ρ u (z i - w j)) *
        Matrix.diagonal (fun j : Fin n => Complex.exp (-(2 * Real.pi * Complex.I * (α.1 : ℂ) * w j))) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
      twistedSzegoDimless, u]
    rw [mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]; ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    fay_trisecant_det hρ hα z w hzw]
  have hdiag1 : (∏ i : Fin n, (Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * z i) * (dedekindEtaRect ρ : ℂ))) =
      Complex.exp (∑ i : Fin n, 2 * Real.pi * Complex.I * (α.1 : ℂ) * z i) * (dedekindEtaRect ρ : ℂ) ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
  have hdiag2 : (∏ j : Fin n, Complex.exp (-(2 * Real.pi * Complex.I * (α.1 : ℂ) * w j))) =
      Complex.exp (∑ j : Fin n, -(2 * Real.pi * Complex.I * (α.1 : ℂ) * w j)) := by
    rw [← Complex.exp_sum]
  rw [hdiag1, hdiag2]
  have hsum : (∑ x : Fin n, 2 * Real.pi * Complex.I * (α.1 : ℂ) * z x) +
      ∑ x : Fin n, -(2 * Real.pi * Complex.I * (α.1 : ℂ) * w x) =
      2 * Real.pi * Complex.I * (α.1 : ℂ) * ∑ k : Fin n, (z k - w k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hexp_mul : Complex.exp (∑ x : Fin n, 2 * Real.pi * Complex.I * (α.1 : ℂ) * z x) *
      Complex.exp (∑ x : Fin n, -(2 * Real.pi * Complex.I * (α.1 : ℂ) * w x)) =
      Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * ∑ k : Fin n, (z k - w k)) := by
    rw [← Complex.exp_add, hsum]
  linear_combination hexp_mul * ((dedekindEtaRect ρ : ℂ) ^ n *
    (jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k)) / jacobiTheta1Rect ρ u) *
    ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (jacobiTheta1Rect ρ (z i - z j) * jacobiTheta1Rect ρ (w j - w i))) /
      (∏ i : Fin n, ∏ j : Fin n, jacobiTheta1Rect ρ (z i - w j))))

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
