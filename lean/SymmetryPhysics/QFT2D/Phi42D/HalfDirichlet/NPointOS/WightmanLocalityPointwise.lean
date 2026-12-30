/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanLocalityBase

/-!
# Pointwise BHW Adjacent-Swap Identity for Spacelike Separations

Proves `bhwExtend2D_adjacent_swap_eq`: for EVERY `k : ℕ`, `j : Fin k`, real spacelike
`(Δt, Δx)` (`|Δt| < |Δx|`), and every `ζ : Fin k → ℂ × ℂ` with `ζ j = (I * Δt, Δx)` and
`ζ l ∈ euclidTube2D` for all `l ≠ j`,
`bhwExtend2D (uncondTube hm hlam k) (swapDiff j ζ) = bhwExtend2D (uncondTube hm hlam k) ζ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanLocalityPointwise

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- **Pointwise BHW Adjacent-Swap Identity for Spacelike Separations:**
for EVERY `k : ℕ`, `j : Fin k`, real spacelike `(Δt, Δx)` (`|Δt| < |Δx|`), and every
`ζ : Fin k → ℂ × ℂ` with `ζ j = (I * Δt, Δx)` and `ζ l ∈ euclidTube2D` for all `l ≠ j`,
`bhwExtend2D (uncondTube hm hlam k) (swapDiff j ζ) = bhwExtend2D (uncondTube hm hlam k) ζ`. -/
theorem bhwExtend2D_adjacent_swap_eq {k : ℕ} (j : Fin k) {Δt Δx : ℝ} (hsp : |Δt| < |Δx|)
    {ζ : Fin k → ℂ × ℂ} (hj : ζ j = (I * (Δt : ℂ), (Δx : ℂ)))
    (hrem : ∀ l : Fin k, l ≠ j → ζ l ∈ euclidTube2D) :
    bhwExtend2D (uncondTube hm hlam k) (swapDiff j ζ) =
      bhwExtend2D (uncondTube hm hlam k) ζ := by
  obtain ⟨s, hs_or, hsx⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |Δt| < s * Δx := by
    by_cases h : 0 < Δx
    · exact ⟨1, Or.inl rfl, by simpa [abs_of_pos h] using hsp⟩
    · have hneg : Δx < 0 := lt_of_le_of_ne (not_lt.mp h) fun h0 => by
        rw [h0, abs_zero] at hsp; linarith [abs_nonneg Δt]
      exact ⟨-1, Or.inr rfl, by simpa [abs_of_neg hneg] using hsp⟩
  let R : ℝ := |Δt| + |Δx| + 2
  have hR : 2 ≤ R := by dsimp only [R]; linarith [abs_nonneg Δt, abs_nonneg Δx]
  let θ₀ : ℝ := s * (Real.pi / 4)
  have hcos : Real.cos θ₀ = Real.sqrt 2 / 2 := by
    dsimp only [θ₀]; rcases hs_or with rfl | rfl <;> simp [Real.cos_pi_div_four]
  have hsin : Real.sin θ₀ = s * (Real.sqrt 2 / 2) := by
    dsimp only [θ₀]; rcases hs_or with rfl | rfl <;> simp [Real.sin_pi_div_four]
  have hs_sq : s * s = 1 := by rcases hs_or with rfl | rfl <;> norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := by positivity
  let w₀ : ℂ × ℂ := (I * (Δt : ℂ), (Δx : ℂ))
  -- Step 1: Agreement at `w₀` in slot `j` and any real `(τ_l, y_l)` in the open box `|τ_l - 10 R| < R, |y_l| < R`
  have hstep1 (τ_rem y_rem : Fin k → ℝ)
      (hrem_box : ∀ l : Fin k, l ≠ j → |τ_rem l - 10 * R| < R ∧ |y_rem l| < R) :
      let ζ_box : Fin k → ℂ × ℂ := Function.update (fun l => ((τ_rem l : ℂ), (y_rem l : ℂ))) j w₀
      bhwExtend2D (uncondTube hm hlam k) (swapDiff j ζ_box) =
        bhwExtend2D (uncondTube hm hlam k) ζ_box := by
    intro ζ_box
    let ins (u : LCIdx 1 → ℂ) : Fin k → ℂ × ℂ :=
      Function.update (fun l => ((τ_rem l : ℂ), (y_rem l : ℂ))) j (lcToTube u 0)
    have hins_diff : Differentiable ℂ ins :=
      differentiable_pi.mpr fun l => by
        dsimp only [ins]; by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self]; exact (differentiable_apply 0).comp (differentiable_lcToTube 1)
        · simp only [Function.update_of_ne hlj]; exact differentiable_const _
    let Ω_w : Set (LCIdx 1 → ℂ) :=
      (fun u => rot2DCVec k (-(θ₀ : ℂ)) (ins u)) ⁻¹' ForwardTube2D k ∩
      (fun u => rot2DCVec k (θ₀ : ℂ) (swapDiff j (ins u))) ⁻¹' ForwardTube2D k
    have hΩw_open : IsOpen Ω_w :=
      ((isOpen_forwardTube2D k).preimage ((rot2DCVec_differentiable_arg k _).comp hins_diff).continuous).inter
      ((isOpen_forwardTube2D k).preimage
        ((rot2DCVec_differentiable_arg k _).comp ((swapDiff_differentiable j).comp hins_diff)).continuous)
    have hFT_conv : Convex ℝ (ForwardTube2D k) := fun a ha b hb c d hc hd hcd l => by
      change |((c • a + d • b) l).2.im| < ((c • a + d • b) l).1.re
      simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      calc |c * (a l).2.im + d * (b l).2.im|
          ≤ |c * (a l).2.im| + |d * (b l).2.im| := abs_add_le _ _
        _ = c * |(a l).2.im| + d * |(b l).2.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
        _ < c * (a l).1.re + d * (b l).1.re := by
            rcases eq_or_lt_of_le hc with rfl | hc'
            · have hd1 : d = 1 := by linarith
              have hbl : |(b l).2.im| < (b l).1.re := hb l
              subst hd1; simpa using hbl
            · have h1 : c * |(a l).2.im| < c * (a l).1.re := mul_lt_mul_of_pos_left (ha l) hc'
              have h2 : d * |(b l).2.im| ≤ d * (b l).1.re := mul_le_mul_of_nonneg_left (hb l).le hd
              linarith
    have hΩw_conv : Convex ℝ Ω_w := by
      have hins_aff (u₁ u₂ : LCIdx 1 → ℂ) (a b : ℝ) (hab : a + b = 1) :
          ins (a • u₁ + b • u₂) = a • ins u₁ + b • ins u₂ := by
        funext l; dsimp only [ins, Pi.add_apply, Pi.smul_apply]
        by_cases hlj : l = j
        · subst hlj
          ext <;> simp [Function.update_self, lcToTube, Complex.real_smul] <;> ring
        · have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          ext
          · simp only [Function.update_of_ne hlj]
            calc (τ_rem l : ℂ) = ((a : ℂ) + (b : ℂ)) * (τ_rem l : ℂ) := by rw [habC, one_mul]
              _ = (a : ℂ) * (τ_rem l : ℂ) + (b : ℂ) * (τ_rem l : ℂ) := by ring
          · simp only [Function.update_of_ne hlj]
            calc (y_rem l : ℂ) = ((a : ℂ) + (b : ℂ)) * (y_rem l : ℂ) := by rw [habC, one_mul]
              _ = (a : ℂ) * (y_rem l : ℂ) + (b : ℂ) * (y_rem l : ℂ) := by ring
      refine Convex.inter (fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_) (fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_)
      · change rot2DCVec k (-(θ₀ : ℂ)) (ins (a • u₁ + b • u₂)) ∈ ForwardTube2D k
        rw [hins_aff u₁ u₂ a b hab]
        have hlin : rot2DCVec k (-(θ₀ : ℂ)) (a • ins u₁ + b • ins u₂) =
            a • rot2DCVec k (-(θ₀ : ℂ)) (ins u₁) + b • rot2DCVec k (-(θ₀ : ℂ)) (ins u₂) := by
          funext l; ext <;> simp [rot2DCVec, rot2DC, Complex.real_smul] <;> ring
        rw [hlin]; exact hFT_conv hu₁ hu₂ ha hb hab
      · change rot2DCVec k (θ₀ : ℂ) (swapDiff j (ins (a • u₁ + b • u₂))) ∈ ForwardTube2D k
        rw [hins_aff u₁ u₂ a b hab, swapDiff_add, swapDiff_smul, swapDiff_smul]
        have hlin : rot2DCVec k (θ₀ : ℂ) (a • swapDiff j (ins u₁) + b • swapDiff j (ins u₂)) =
            a • rot2DCVec k (θ₀ : ℂ) (swapDiff j (ins u₁)) + b • rot2DCVec k (θ₀ : ℂ) (swapDiff j (ins u₂)) := by
          funext l; ext <;> simp [rot2DCVec, rot2DC, Complex.real_smul] <;> ring
        rw [hlin]; exact hFT_conv hu₁ hu₂ ha hb hab
    let F₁ (u : LCIdx 1 → ℂ) : ℂ := bhwExtend2D (uncondTube hm hlam k) (swapDiff j (ins u))
    let F₂ (u : LCIdx 1 → ℂ) : ℂ := bhwExtend2D (uncondTube hm hlam k) (ins u)
    have hBHW := bhwExtend2D_differentiableOn (uncondTube_differentiableOn hm hlam k) (uncondTube_so2_invariant hm hlam k)
    have hF₁_diff : DifferentiableOn ℂ F₁ Ω_w :=
      hBHW.comp ((swapDiff_differentiable j).comp hins_diff).differentiableOn fun u hu => ⟨(θ₀ : ℂ), hu.2⟩
    have hF₂_diff : DifferentiableOn ℂ F₂ Ω_w :=
      hBHW.comp hins_diff.differentiableOn fun u hu => ⟨-(θ₀ : ℂ), hu.1⟩
    -- Check `u_E = tubeToLC ![(R / 4, s * R)] ∈ Ω_w` and `u_0 = tubeToLC ![w₀] ∈ Ω_w`
    have huE_mem : tubeToLC (fun _ : Fin 1 => (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ))) ∈ Ω_w := by
      have hinsE : ins (tubeToLC (fun _ : Fin 1 => (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ)))) =
          Function.update (fun l => ((τ_rem l : ℂ), (y_rem l : ℂ))) j (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ)) := by
        simp only [ins, lcToTube_tubeToLC]
      constructor
      · change rot2DCVec k (-(θ₀ : ℂ)) (ins _) ∈ ForwardTube2D k
        rw [hinsE]; intro l
        by_cases hlj : l = j
        · subst hlj; simp only [rot2DCVec, Function.update_self]
          change |(rot2DC (-(θ₀ : ℂ)) (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ))).2.im| <
            (rot2DC (-(θ₀ : ℂ)) (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ))).1.re
          simp only [rot2DC, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
          simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, Complex.neg_im,
            neg_zero, add_zero, abs_zero]
          rcases hs_or with rfl | rfl <;> nlinarith
        · simp only [rot2DCVec, Function.update_of_ne hlj]
          change |(rot2DC (-(θ₀ : ℂ)) ((τ_rem l : ℂ), (y_rem l : ℂ))).2.im| <
            (rot2DC (-(θ₀ : ℂ)) ((τ_rem l : ℂ), (y_rem l : ℂ))).1.re
          simp only [rot2DC, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
          simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, Complex.neg_im,
            neg_zero, add_zero, abs_zero]
          have h1 := (abs_lt.mp (hrem_box l hlj).1).1; have h2 := abs_lt.mp (hrem_box l hlj).2
          have hsy : -R < s * y_rem l := by rcases hs_or with rfl | rfl <;> linarith [h2.1, h2.2]
          nlinarith
      · change rot2DCVec k (θ₀ : ℂ) (swapDiff j (ins _)) ∈ ForwardTube2D k
        rw [hinsE]; intro l
        by_cases hlj : l = j
        · subst hlj; simp only [rot2DCVec, swapDiff, ↓reduceIte, Function.update_self]
          change |(rot2DC (θ₀ : ℂ) (-(((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ)))).2.im| <
            (rot2DC (θ₀ : ℂ) (-(((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ)))).1.re
          simp only [rot2DC, Prod.fst_neg, Prod.snd_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
          simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, Complex.neg_im,
            neg_zero, add_zero, abs_zero]
          rcases hs_or with rfl | rfl <;> nlinarith
        · simp only [rot2DCVec, swapDiff, hlj, ↓reduceIte, Function.update_self, Function.update_of_ne hlj]
          split_ifs
          · change |(rot2DC (θ₀ : ℂ) (((τ_rem l : ℂ), (y_rem l : ℂ)) + (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ)))).2.im| <
              (rot2DC (θ₀ : ℂ) (((τ_rem l : ℂ), (y_rem l : ℂ)) + (((R / 4 : ℝ) : ℂ), ((s * R : ℝ) : ℂ)))).1.re
            simp only [rot2DC, Prod.fst_add, Prod.snd_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
            simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, abs_zero]
            have h1 := (abs_lt.mp (hrem_box l hlj).1).1; have h2 := abs_lt.mp (hrem_box l hlj).2
            have hsy : s * y_rem l < R := by rcases hs_or with rfl | rfl <;> linarith [h2.1, h2.2]
            rcases hs_or with rfl | rfl <;> nlinarith
          · change |(rot2DC (θ₀ : ℂ) ((τ_rem l : ℂ), (y_rem l : ℂ))).2.im| <
              (rot2DC (θ₀ : ℂ) ((τ_rem l : ℂ), (y_rem l : ℂ))).1.re
            simp only [rot2DC, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
            simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, abs_zero]
            have h1 := (abs_lt.mp (hrem_box l hlj).1).1; have h2 := abs_lt.mp (hrem_box l hlj).2
            have hsy : s * y_rem l < R := by rcases hs_or with rfl | rfl <;> linarith [h2.1, h2.2]
            nlinarith
    have hu0_mem : tubeToLC (fun _ : Fin 1 => w₀) ∈ Ω_w := by
      have hins0 : ins (tubeToLC (fun _ : Fin 1 => w₀)) = ζ_box := by simp only [ins, lcToTube_tubeToLC, ζ_box]
      constructor
      · change rot2DCVec k (-(θ₀ : ℂ)) (ins _) ∈ ForwardTube2D k
        rw [hins0]; intro l
        by_cases hlj : l = j
        · subst hlj; simp only [rot2DCVec, ζ_box, Function.update_self, w₀]
          have hm := rot2DC_real_mink_margin (-θ₀) Δt Δx
          rw [show (-(θ₀ : ℂ)) = ((-θ₀ : ℝ) : ℂ) by simp]
          change |(rot2DC ((-θ₀ : ℝ) : ℂ) (I * (Δt : ℂ), (Δx : ℂ))).2.im| <
            (rot2DC ((-θ₀ : ℝ) : ℂ) (I * (Δt : ℂ), (Δx : ℂ))).1.re
          rw [hm.1, hm.2, Real.sin_neg, hsin, neg_neg, neg_mul, abs_neg, abs_mul, abs_mul,
            show |s| = 1 by rcases hs_or with rfl | rfl <;> norm_num, one_mul, abs_of_pos hsqrt_pos,
            show s * (Real.sqrt 2 / 2) * Δx = Real.sqrt 2 / 2 * (s * Δx) by ring]
          exact mul_lt_mul_of_pos_left hsx hsqrt_pos
        · simp only [rot2DCVec, ζ_box, Function.update_of_ne hlj]
          change |(rot2DC (-(θ₀ : ℂ)) ((τ_rem l : ℂ), (y_rem l : ℂ))).2.im| <
            (rot2DC (-(θ₀ : ℂ)) ((τ_rem l : ℂ), (y_rem l : ℂ))).1.re
          simp only [rot2DC, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
          simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, Complex.neg_im,
            neg_zero, add_zero, abs_zero]
          have h1 := (abs_lt.mp (hrem_box l hlj).1).1; have h2 := abs_lt.mp (hrem_box l hlj).2
          have hsy : -R < s * y_rem l := by rcases hs_or with rfl | rfl <;> linarith [h2.1, h2.2]
          nlinarith
      · change rot2DCVec k (θ₀ : ℂ) (swapDiff j (ins _)) ∈ ForwardTube2D k
        rw [hins0]; intro l
        by_cases hlj : l = j
        · subst hlj
          have hswj : swapDiff l ζ_box l = (I * ((-Δt : ℝ) : ℂ), ((-Δx : ℝ) : ℂ)) := by
            simp only [swapDiff, ↓reduceIte, ζ_box, Function.update_self, w₀]; ext <;> simp
          change |(rot2DC (θ₀ : ℂ) (swapDiff l ζ_box l)).2.im| < (rot2DC (θ₀ : ℂ) (swapDiff l ζ_box l)).1.re
          rw [hswj, (rot2DC_real_mink_margin θ₀ (-Δt) (-Δx)).1, (rot2DC_real_mink_margin θ₀ (-Δt) (-Δx)).2,
            hsin, mul_neg, abs_neg, abs_mul, abs_mul,
            show |s| = 1 by rcases hs_or with rfl | rfl <;> norm_num, one_mul, abs_of_pos hsqrt_pos,
            show -(s * (Real.sqrt 2 / 2)) * -Δx = Real.sqrt 2 / 2 * (s * Δx) by ring]
          exact mul_lt_mul_of_pos_left hsx hsqrt_pos
        · simp only [rot2DCVec, swapDiff, hlj, ↓reduceIte, ζ_box, Function.update_self, Function.update_of_ne hlj, w₀]
          split_ifs
          · change |(rot2DC (θ₀ : ℂ) (((τ_rem l : ℂ), (y_rem l : ℂ)) + (I * (Δt : ℂ), (Δx : ℂ)))).2.im| <
              (rot2DC (θ₀ : ℂ) (((τ_rem l : ℂ), (y_rem l : ℂ)) + (I * (Δt : ℂ), (Δx : ℂ)))).1.re
            simp only [rot2DC, Prod.fst_add, Prod.snd_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
            simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add,
              Complex.add_im, Complex.mul_im]
            have h1 := (abs_lt.mp (hrem_box l hlj).1).1; have h2 := abs_lt.mp (hrem_box l hlj).2
            have hsy : s * y_rem l < R := by rcases hs_or with rfl | rfl <;> linarith [h2.1, h2.2]
            have hdt : |s * (Real.sqrt 2 / 2) * Δt| ≤ Real.sqrt 2 / 2 * |Δt| := by
              rw [abs_mul, abs_mul, show |s| = 1 by rcases hs_or with rfl | rfl <;> norm_num, one_mul, abs_of_pos hsqrt_pos]
            have hdx : s * Δx ≤ |Δx| := by rcases hs_or with rfl | rfl <;> linarith [le_abs_self Δx, neg_le_abs Δx]
            nlinarith [show |Δt| + |Δx| < R by dsimp only [R]; linarith]
          · change |(rot2DC (θ₀ : ℂ) ((τ_rem l : ℂ), (y_rem l : ℂ))).2.im| <
              (rot2DC (θ₀ : ℂ) ((τ_rem l : ℂ), (y_rem l : ℂ))).1.re
            simp only [rot2DC, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
            simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, abs_zero]
            have h1 := (abs_lt.mp (hrem_box l hlj).1).1; have h2 := abs_lt.mp (hrem_box l hlj).2
            have hsy : s * y_rem l < R := by rcases hs_or with rfl | rfl <;> linarith [h2.1, h2.2]
            nlinarith
    have hbox_eq : ∀ τ y : Fin 1 → ℝ, (∀ r, |τ r - R / 4| < R / 8 ∧ |y r - s * R| < R / 8) →
        F₁ (tubeToLC (fun r => ((τ r : ℂ), (y r : ℂ)))) = F₂ (tubeToLC (fun r => ((τ r : ℂ), (y r : ℂ)))) := by
      intro τ y hty
      let τ_full : Fin k → ℝ := Function.update τ_rem j (τ 0)
      let y_full : Fin k → ℝ := Function.update y_rem j (y 0)
      have hins_eq : ins (tubeToLC (fun r => ((τ r : ℂ), (y r : ℂ)))) = fun l => ((τ_full l : ℂ), (y_full l : ℂ)) := by
        funext l; dsimp only [ins, τ_full, y_full]; rw [lcToTube_tubeToLC]
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj]
      dsimp only [F₁, F₂]; rw [hins_eq]
      exact bhwExtend2D_adjacent_swap_realBox hm hlam j hR hs_or τ_full y_full
        (by simpa [τ_full] using (hty 0).1) (by simpa [y_full] using (hty 0).2)
        (fun l hl => by simpa [τ_full, y_full, hl] using hrem_box l hl)
    have hEq := lc_eqOn_of_realBox hΩw_open hΩw_conv hF₁_diff hF₂_diff (by positivity : (0 : ℝ) < R / 8) huE_mem hbox_eq hu0_mem
    simpa only [F₁, F₂, ins, lcToTube_tubeToLC, ζ_box] using hEq
  -- Step 2: Extend in the remaining `k - 1` variables across `ForwardTube2D`
  cases k with
  | zero => exact Fin.elim0 j
  | succ r =>
    let insR (η : Fin r → ℂ × ℂ) : Fin (r + 1) → ℂ × ℂ := j.insertNth w₀ η
    have hinsR_diff : Differentiable ℂ insR :=
      differentiable_pi.mpr fun l => by
        by_cases hlj : l = j
        · subst hlj; simpa only [insR, Fin.insertNth_apply_same] using differentiable_const w₀
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hlj
          simpa only [insR, Fin.insertNth_apply_succAbove] using differentiable_apply a
    have hBHW := bhwExtend2D_differentiableOn (uncondTube_differentiableOn hm hlam (r + 1))
      (uncondTube_so2_invariant hm hlam (r + 1))
    let G₁ (u : LCIdx r → ℂ) : ℂ := bhwExtend2D (uncondTube hm hlam (r + 1)) (swapDiff j (insR (lcToTube u)))
    let G₂ (u : LCIdx r → ℂ) : ℂ := bhwExtend2D (uncondTube hm hlam (r + 1)) (insR (lcToTube u))
    have hmem_pair (u : LCIdx r → ℂ) (hu : u ∈ RightPolytube (LCIdx r)) :
        insR (lcToTube u) ∈ ExtendedTube2D (r + 1) ∧ swapDiff j (insR (lcToTube u)) ∈ ExtendedTube2D (r + 1) :=
      spacelike_mem_extendedTube2D_pair j hsp (by simp [insR, w₀]) fun l hl => by
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hl
        simpa [insR] using lcToTube_mem_forwardTube hu a
    have hG₁_diff : DifferentiableOn ℂ G₁ (RightPolytube (LCIdx r)) :=
      hBHW.comp ((swapDiff_differentiable j).comp (hinsR_diff.comp (differentiable_lcToTube r))).differentiableOn
        fun u hu => (hmem_pair u hu).2
    have hG₂_diff : DifferentiableOn ℂ G₂ (RightPolytube (LCIdx r)) :=
      hBHW.comp (hinsR_diff.comp (differentiable_lcToTube r)).differentiableOn
        fun u hu => (hmem_pair u hu).1
    have hRP_conv : Convex ℝ (RightPolytube (LCIdx r)) := fun a ha b hb c d hc hd hcd ι => by
      change 0 < ((c • a + d • b) ι).re
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hc with rfl | hc'
      · have hd1 : d = 1 := by linarith
        subst hd1; simpa using hb ι
      · linarith [mul_pos hc' (ha ι), mul_nonneg hd (hb ι).le]
    have hmem0 : tubeToLC (fun _ : Fin r => (((10 * R : ℝ) : ℂ), (0 : ℂ))) ∈ RightPolytube (LCIdx r) :=
      tubeToLC_mem_rightPolytube fun _ => by
        change |(0 : ℂ).im| < ((10 * R : ℝ) : ℂ).re; simp; linarith
    have hbox_r : ∀ τ y : Fin r → ℝ, (∀ a, |τ a - 10 * R| < R ∧ |y a - 0| < R) →
        G₁ (tubeToLC (fun a => ((τ a : ℂ), (y a : ℂ)))) = G₂ (tubeToLC (fun a => ((τ a : ℂ), (y a : ℂ)))) := by
      intro τ y hty
      let τ_ext : Fin (r + 1) → ℝ := j.insertNth 0 τ
      let y_ext : Fin (r + 1) → ℝ := j.insertNth 0 y
      have hins_eq : insR (lcToTube (tubeToLC (fun a => ((τ a : ℂ), (y a : ℂ))))) =
          Function.update (fun l => ((τ_ext l : ℂ), (y_ext l : ℂ))) j w₀ := by
        rw [lcToTube_tubeToLC]; funext l
        by_cases hlj : l = j
        · subst hlj; simp [insR]
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hlj
          simp [insR, τ_ext, y_ext, Fin.succAbove_ne]
      dsimp only [G₁, G₂]; rw [hins_eq]
      exact hstep1 τ_ext y_ext fun l hl => by
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hl
        simpa [τ_ext, y_ext] using hty a
    have hζ_rem : j.removeNth ζ ∈ ForwardTube2D r := fun a => hrem (j.succAbove a) (Fin.succAbove_ne j a)
    have hEq := lc_eqOn_of_realBox isOpen_rightPolytube hRP_conv hG₁_diff hG₂_diff (by linarith : 0 < R) hmem0 hbox_r
      (tubeToLC_mem_rightPolytube hζ_rem)
    have hζ_rec : insR (lcToTube (tubeToLC (j.removeNth ζ))) = ζ := by
      rw [lcToTube_tubeToLC]; dsimp only [insR, w₀]; rw [← hj, Fin.insertNth_self_removeNth]
    simpa only [G₁, G₂, hζ_rec] using hEq

end WightmanLocalityPointwise

end

end SymmetryPhysics.QFT2D.Phi42D
