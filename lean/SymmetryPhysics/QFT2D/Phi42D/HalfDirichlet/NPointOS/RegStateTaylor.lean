/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegStateShift
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegTubeBase
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.MultivarIdentity

/-!
# Local Multivariate Taylor Series and Real-Slice Agreement for Regularized OS States

Constructs the local multivariate lightcone power series `regStateTaylorAt` around every
Euclidean point `(τ₀, y₀) ∈ (0, ∞)^d × ℝ^d` and proves:

1. `regStateTaylorAt_differentiableOn_and_bound`: joint `ℂ`-Fréchet holomorphy and quantitative
   polydisc norm bound on `{w | ∀ j b, ‖w (j, b) - w₀ (j, b)‖ < τ₀ j / 2}`.
2. `regStateTaylorAt_eq_realBox`: exact agreement with `regStateVec` on an open real `(τ, y)`
   box around `(τ₀, y₀)` via 1D `taylor_mean_remainder_bound` along straight rays.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Filter Complex

noncomputable section

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Multi-index Taylor series for `regStateVec` centered at `(τ₀, y₀) ∈ (0, ∞)^d × ℝ^d`. -/
def regStateTaylorAt (d : ℕ) (ε : ℝ) (hε : 0 < ε) (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j)
    (y₀ : Fin d → ℝ) (w : LCIdx d → ℂ) :
    DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) :=
  let w₀ : LCIdx d → ℂ := tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ)))
  ∑' ν : LCIdx d → ℕ,
    (∏ ι : LCIdx d, (w ι - w₀ ι) ^ (ν ι)) •
      (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
        regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀)

/-- **Joint Holomorphy and Quantitative Norm Bound of `regStateTaylorAt`:**
for every `d : ℕ`, there exist `C_d ≥ 1` and `N_d, D_d : ℕ` (independent of `ε, τ₀, y₀`) such that
`regStateTaylorAt` is `ℂ`-differentiable on `{w | ∀ j b, ‖w (j, b) - w₀ (j, b)‖ < τ₀ j / 2}` with
the explicit quantitative norm bound. -/
theorem regStateTaylorAt_differentiableOn_and_bound (d : ℕ) :
    ∃ (C_d : ℝ) (N_d D_d : ℕ), 1 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j) (y₀ : Fin d → ℝ),
        let w₀ := tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ)))
        let r : LCIdx d → ℝ := fun ι => τ₀ ι.1 / 2
        DifferentiableOn ℂ (regStateTaylorAt hm hlam d ε hε τ₀ hτ₀ y₀) {w | ∀ ι, ‖w ι - w₀ ι‖ < r ι} ∧
        (∀ w : LCIdx d → ℂ, (∀ ι, ‖w ι - w₀ ι‖ < r ι) →
          Summable (fun ν : LCIdx d → ℕ =>
            (∏ ι : LCIdx d, (w ι - w₀ ι) ^ (ν ι)) •
              (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
                regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀)) ∧
          ‖regStateTaylorAt hm hlam d ε hε τ₀ hτ₀ y₀ w‖ ≤
            (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + τ₀ j) ^ d) *
              ∏ ι : LCIdx d, ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) * (1 - ‖w ι - w₀ ι‖ / r ι)⁻¹ ^ (D_d + 1))) := by
  obtain ⟨C_d, N_d, D_d, hCd1, hbd⟩ := norm_regStateVec_deriv_le hm hlam d
  refine ⟨C_d, N_d, D_d, hCd1, fun {ε} hε hε1 τ₀ hτ₀ y₀ => ?_⟩
  let w₀ := tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ)))
  let r : LCIdx d → ℝ := fun ι => τ₀ ι.1 / 2
  let M : ℝ := C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + τ₀ j) ^ d
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j]) _)
  have hc (ν : LCIdx d → ℕ) :
      ‖((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
          regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀‖ ≤
        M * (1 + (∑ ι : LCIdx d, (ν ι : ℝ))) ^ D_d * ∏ ι : LCIdx d, (r ι)⁻¹ ^ (ν ι) := by
    rw [norm_smul, norm_inv, norm_prod]
    have hfac_eq : ∏ ι : LCIdx d, ‖((ν ι).factorial : ℂ)‖ =
        ∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ)) := by
      simp only [Complex.norm_natCast, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    have hfac_pos : 0 < ∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ)) :=
      Finset.prod_pos fun j _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hsum_eq : (∑ ι : LCIdx d, (ν ι : ℝ)) = ∑ j : Fin d, ((ν (j, false) : ℝ) + (ν (j, true) : ℝ)) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
    have hprod_r : ∏ ι : LCIdx d, (r ι)⁻¹ ^ (ν ι) =
        ∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j) ^ (ν (j, false) + ν (j, true)) := by
      rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun j _ => by
        simp only [Fintype.prod_bool, r, inv_div, div_pow, pow_add]; ring
    have hst := hbd hε hε1 (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀
    rw [hfac_eq, hsum_eq, hprod_r]
    have hprod_split : (∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) *
          ((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ) / (τ₀ j) ^ (ν (j, false) + ν (j, true))) =
        (∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ))) *
          ∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j) ^ (ν (j, false) + ν (j, true)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => by ring
    change (∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ)))⁻¹ *
        ‖dirHDOSMkCLin hm hlam _‖ ≤ _
    refine (mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hfac_pos.le)).trans_eq ?_
    rw [hprod_split]
    dsimp only [M]
    field_simp [hfac_pos.ne']
  exact multiPowerSeries_differentiableOn_and_bound w₀ r (fun ι => half_pos (hτ₀ ι.1)) _ M hM_nn D_d hc

/-- **Local Real-Slice Taylor Agreement:**
for every `(τ₀, y₀) ∈ (0, ∞)^d × ℝ^d` and `ε ∈ (0, 1]`, there exists `δ > 0` such that on the
real box `|τ j - τ₀ j| < δ, |y j - y₀ j| < δ`, `regStateTaylorAt` agrees identically with `regStateVec`. -/
theorem regStateTaylorAt_eq_realBox (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j) (y₀ : Fin d → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (τ y : Fin d → ℝ), (∀ j, |τ j - τ₀ j| < δ ∧ |y j - y₀ j| < δ) →
        ∃ hτ : ∀ j, 0 < τ j,
          regStateTaylorAt hm hlam d ε hε τ₀ hτ₀ y₀ (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))) =
            regStateVec hm hlam d ε hε 0 0 τ hτ y := by
  obtain ⟨C_d, N_d, D_d, hCd1, hbd⟩ := norm_regStateVec_deriv_le hm hlam d
  obtain ⟨_, _, _, _, htd⟩ := regStateTaylorAt_differentiableOn_and_bound hm hlam d
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun τ y _ => ⟨fun j => j.elim0, ?_⟩⟩
    unfold regStateTaylorAt
    rw [tsum_fintype]
    have huniq : (Finset.univ : Finset (LCIdx 0 → ℕ)) = {0} := by
      ext ν; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext ⟨j, _⟩; exact j.elim0
    rw [huniq]; simp [regStateVec, regStatePoly]
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0))
    let τ_min : ℝ := Finset.univ.inf' hne τ₀
    have hτmin_pos : 0 < τ_min := (Finset.lt_inf'_iff _).mpr fun j _ => hτ₀ j
    let δ : ℝ := τ_min / (32 * (d : ℝ) + 32)
    have hδ : 0 < δ := div_pos hτmin_pos (by positivity)
    refine ⟨δ, hδ, fun τ y hbox => ?_⟩
    have hτmin_le (j : Fin d) : τ_min ≤ τ₀ j := Finset.inf'_le _ (Finset.mem_univ j)
    have hδ_lt_eighth (j : Fin d) : δ < τ₀ j / 8 := by
      calc δ = τ_min / (32 * (d : ℝ) + 32) := rfl
        _ < τ_min / 8 := div_lt_div_of_pos_left hτmin_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
        _ ≤ τ₀ j / 8 := by linarith [hτmin_le j]
    have hτ_pos (j : Fin d) : 0 < τ j := by
      have h1 := (abs_lt.mp (hbox j).1).1; linarith [hδ_lt_eighth j, hτ₀ j]
    refine ⟨hτ_pos, ?_⟩
    let Δτ : Fin d → ℝ := fun j => τ j - τ₀ j
    let Δy : Fin d → ℝ := fun j => y j - y₀ j
    let Δw : LCIdx d → ℂ := fun ι =>
      if ι.2 then ((Δτ ι.1 : ℂ) + I * (Δy ι.1 : ℂ)) / 2 else ((Δτ ι.1 : ℂ) - I * (Δy ι.1 : ℂ)) / 2
    have hΔw_eq : Δw = fun ι => tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ))) ι -
        tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ))) ι := by
      ext ⟨j, b⟩; cases b <;> simp only [Δw, Δτ, Δy, tubeToLC, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
    have hΔw_le (ι : LCIdx d) : ‖Δw ι‖ ≤ δ := by
      have h1 : |Δτ ι.1| < δ := (hbox ι.1).1
      have h2 : |Δy ι.1| < δ := (hbox ι.1).2
      cases hb : ι.2
      · simp only [Δw, hb, Bool.false_eq_true, ↓reduceIte, norm_div, Complex.norm_ofNat]
        calc ‖(Δτ ι.1 : ℂ) - I * (Δy ι.1 : ℂ)‖ / 2
            ≤ (‖(Δτ ι.1 : ℂ)‖ + ‖I * (Δy ι.1 : ℂ)‖) / 2 := div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
          _ = (|Δτ ι.1| + |Δy ι.1|) / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ δ := by linarith
      · simp only [Δw, hb, ↓reduceIte, norm_div, Complex.norm_ofNat]
        calc ‖(Δτ ι.1 : ℂ) + I * (Δy ι.1 : ℂ)‖ / 2
            ≤ (‖(Δτ ι.1 : ℂ)‖ + ‖I * (Δy ι.1 : ℂ)‖) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
          _ = (|Δτ ι.1| + |Δy ι.1|) / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ δ := by linarith
    have hw_in : ∀ ι : LCIdx d, ‖tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ))) ι -
        tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ))) ι‖ < τ₀ ι.1 / 2 := fun ι => by
      rw [← congr_fun hΔw_eq ι]
      calc ‖Δw ι‖ ≤ δ := hΔw_le ι
        _ < τ₀ ι.1 / 8 := hδ_lt_eighth ι.1
        _ < τ₀ ι.1 / 2 := by linarith [hτ₀ ι.1]
    have hsumm : Summable (fun ν : LCIdx d → ℕ =>
        (∏ ι : LCIdx d, (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ))) ι -
          tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ))) ι) ^ (ν ι)) •
          (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
            regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀)) :=
      ((htd hε hε1 τ₀ hτ₀ y₀).2 _ hw_in).1
    let sliceSet (N : ℕ) : Finset (LCIdx d → ℕ) :=
      (Fintype.piFinset fun _ : LCIdx d => Finset.range (N + 1)).filter fun ν => (∑ ι : LCIdx d, ν ι) = N
    have hmem_slice (N : ℕ) (ν : LCIdx d → ℕ) : ν ∈ sliceSet N ↔ (∑ ι : LCIdx d, ν ι) = N := by
      simp only [sliceSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
      intro hsum ι
      have hle : ν ι ≤ ∑ ι' : LCIdx d, ν ι' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ι)
      omega
    have hray_pos : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2), ∀ j : Fin d, τ₀ j / 2 < τ₀ j + s * Δτ j := fun s hs j => by
      have habs : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 : |s * Δτ j| < τ₀ j / 2 := by
        rw [abs_mul]
        calc |s| * |Δτ j| ≤ 2 * δ := mul_le_mul habs.le (hbox j).1.le (abs_nonneg _) zero_le_two
          _ < τ₀ j / 2 := by linarith [hδ_lt_eighth j]
      linarith [(abs_lt.mp h1).1]
    let g (N : ℕ) (s : ℝ) :
        DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) :=
      if h : ∀ j, 0 < τ₀ j + s * Δτ j then
        ∑ ν ∈ sliceSet N,
          (((N.factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
            regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true))
              (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j)
      else 0
    have hg_deriv (N : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2)) :
        HasDerivAt (g N) (g (N + 1) s) s := by
      have hs_pos : ∀ j, 0 < τ₀ j + s * Δτ j := fun j => lt_trans (half_pos (hτ₀ j)) (hray_pos s hs j)
      have hterm (ν : LCIdx d → ℕ) :
          HasDerivAt
            (fun t : ℝ => (((N.factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
              if h : ∀ j, 0 < τ₀ j + t * Δτ j then
                regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true))
                  (fun j => τ₀ j + t * Δτ j) h (fun j => y₀ j + t * Δy j)
              else 0)
            ((((N.factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
              ∑ ι : LCIdx d, Δw ι •
                regStateVec hm hlam d ε hε (fun j => (Function.update ν ι (ν ι + 1)) (j, false))
                  (fun j => (Function.update ν ι (ν ι + 1)) (j, true))
                  (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j)) s := by
        have hd := regStateVec_ray_hasDerivAt hm hlam ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ Δτ y₀ Δy hs_pos
        have hsum_lc : (∑ j : Fin d,
            ((((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) •
              regStateVec hm hlam d ε hε (Function.update (fun j => ν (j, false)) j (ν (j, false) + 1)) (fun j => ν (j, true))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j) +
             (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) •
              regStateVec hm hlam d ε hε (fun j => ν (j, false)) (Function.update (fun j => ν (j, true)) j (ν (j, true) + 1))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j))) =
            ∑ ι : LCIdx d, Δw ι •
              regStateVec hm hlam d ε hε (fun j => (Function.update ν ι (ν ι + 1)) (j, false))
                (fun j => (Function.update ν ι (ν ι + 1)) (j, true))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j) := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_bool, add_comm (Δw (j, true) • _)]
          refine congrArg₂ (· + ·) ?_ ?_
          · have hα : (fun j' : Fin d => Function.update ν (j, false) (ν (j, false) + 1) (j', false)) =
                Function.update (fun j' : Fin d => ν (j', false)) j (ν (j, false) + 1) := by
              ext j'; by_cases h : j' = j <;> simp [h]
            have hβ : (fun j' : Fin d => Function.update ν (j, false) (ν (j, false) + 1) (j', true)) =
                fun j' : Fin d => ν (j', true) := by
              ext j'; exact Function.update_of_ne (by simp) _ _
            rw [hα, hβ]; simp [Δw]
          · have hα : (fun j' : Fin d => Function.update ν (j, true) (ν (j, true) + 1) (j', false)) =
                fun j' : Fin d => ν (j', false) := by
              ext j'; exact Function.update_of_ne (by simp) _ _
            have hβ : (fun j' : Fin d => Function.update ν (j, true) (ν (j, true) + 1) (j', true)) =
                Function.update (fun j' : Fin d => ν (j', true)) j (ν (j, true) + 1) := by
              ext j'; by_cases h : j' = j <;> simp [h]
            rw [hα, hβ]; simp [Δw]
        rw [hsum_lc] at hd
        exact hd.const_smul (((N.factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι))
      have hsum_d := HasDerivAt.fun_sum fun ν (_ : ν ∈ sliceSet N) => hterm ν
      have hev : g N =ᶠ[𝓝 s] fun t => ∑ ν ∈ sliceSet N,
          (((N.factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
            if h : ∀ j, 0 < τ₀ j + t * Δτ j then
              regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true))
                (fun j => τ₀ j + t * Δτ j) h (fun j => y₀ j + t * Δy j)
            else 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        have ht_pos : ∀ j, 0 < τ₀ j + t * Δτ j := fun j => lt_trans (half_pos (hτ₀ j)) (hray_pos t ht j)
        simp only [g, dif_pos ht_pos]
      refine (hsum_d.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [g, dif_pos hs_pos, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hreidx (ι : LCIdx d) :
          ∑ ν ∈ sliceSet N,
            ((((N.factorial : ℂ) / ∏ ι' : LCIdx d, ((ν ι').factorial : ℂ)) * ∏ ι' : LCIdx d, (Δw ι') ^ (ν ι')) * Δw ι) •
              regStateVec hm hlam d ε hε (fun j => (Function.update ν ι (ν ι + 1)) (j, false))
                (fun j => (Function.update ν ι (ν ι + 1)) (j, true))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j) =
          ∑ μ ∈ sliceSet (N + 1),
            ((((N.factorial : ℂ) * (μ ι : ℂ)) / ∏ ι' : LCIdx d, ((μ ι').factorial : ℂ)) *
              ∏ ι' : LCIdx d, (Δw ι') ^ (μ ι')) •
              regStateVec hm hlam d ε hε (fun j => μ (j, false)) (fun j => μ (j, true))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j) := by
        rw [← Finset.sum_filter_add_sum_filter_not (sliceSet (N + 1)) (fun μ : LCIdx d → ℕ => 0 < μ ι)]
        have hzero_part : ∑ μ ∈ (sliceSet (N + 1)).filter (fun μ => ¬ 0 < μ ι),
            ((((N.factorial : ℂ) * (μ ι : ℂ)) / ∏ ι' : LCIdx d, ((μ ι').factorial : ℂ)) *
              ∏ ι' : LCIdx d, (Δw ι') ^ (μ ι')) •
              regStateVec hm hlam d ε hε (fun j => μ (j, false)) (fun j => μ (j, true))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j) = 0 :=
          Finset.sum_eq_zero fun μ hμ => by
            have h0 : μ ι = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hμ).2
            simp [h0]
        rw [hzero_part, add_zero]
        refine Finset.sum_nbij' (fun ν => Function.update ν ι (ν ι + 1))
          (fun μ => Function.update μ ι (μ ι - 1)) ?_ ?_ ?_ ?_ ?_
        · intro ν hν
          rw [Finset.mem_filter, hmem_slice]
          rw [hmem_slice] at hν
          refine ⟨?_, by simp⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ι), Function.update_self]
          have hr : ∑ x ∈ Finset.univ.erase ι, Function.update ν ι (ν ι + 1) x = ∑ x ∈ Finset.univ.erase ι, ν x :=
            Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          rw [hr, ← hν, ← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ ι)]; omega
        · intro μ hμ
          rcases Finset.mem_filter.mp hμ with ⟨hμS, hμpos⟩
          rw [hmem_slice] at hμS ⊢
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ι), Function.update_self]
          have hr : ∑ x ∈ Finset.univ.erase ι, Function.update μ ι (μ ι - 1) x = ∑ x ∈ Finset.univ.erase ι, μ x :=
            Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          rw [hr]
          have htot := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ ι)
          omega
        · intro ν _; ext ι'; by_cases h : ι' = ι <;> simp [h]
        · intro μ hμ
          have hμpos : 0 < μ ι := (Finset.mem_filter.mp hμ).2
          ext ι'; by_cases h : ι' = ι
          · subst h; simp; omega
          · simp [h]
        · intro ν _
          congr 1
          have hfac : (∏ ι' : LCIdx d, ((Function.update ν ι (ν ι + 1) ι').factorial : ℂ)) =
              ((ν ι + 1 : ℕ) : ℂ) * ∏ ι' : LCIdx d, ((ν ι').factorial : ℂ) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι),
                ← Finset.mul_prod_erase Finset.univ (fun ι' => ((ν ι').factorial : ℂ)) (Finset.mem_univ ι),
                Function.update_self, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
            congr 2; exact Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
          have hpow : (∏ ι' : LCIdx d, (Δw ι') ^ (Function.update ν ι (ν ι + 1) ι')) =
              (∏ ι' : LCIdx d, (Δw ι') ^ (ν ι')) * Δw ι := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι),
                ← Finset.mul_prod_erase Finset.univ (fun ι' => (Δw ι') ^ (ν ι')) (Finset.mem_univ ι),
                Function.update_self, pow_succ]
            have hr : ∏ x ∈ Finset.univ.erase ι, (Δw x) ^ (Function.update ν ι (ν ι + 1) x) =
                ∏ x ∈ Finset.univ.erase ι, (Δw x) ^ (ν x) :=
              Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
            rw [hr]; ring
          have hne1 : ((ν ι + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (ν ι)
          have hne2 : (∏ ι' : LCIdx d, ((ν ι').factorial : ℂ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun x _ => by exact_mod_cast (Nat.factorial_pos _).ne'
          simp only [Function.update_self, hfac, hpow]
          field_simp [hne1, hne2]
      simp_rw [hreidx]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hsumμ : (∑ ι : LCIdx d, (μ ι : ℂ)) = ((N + 1 : ℕ) : ℂ) := by
        rw [← Nat.cast_sum, (hmem_slice (N + 1) μ).mp hμ]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hsumμ, Nat.factorial_succ, Nat.cast_mul]; ring
    -- Apply `taylor_mean_remainder_bound` on `[0, 1]`
    have hchain := iteratedDerivWithin_Icc_of_chain g (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (1 : ℝ) < 3 / 2) hg_deriv
    have hrem (n : ℕ) :
        ‖g 0 1 - ∑ k ∈ Finset.range (n + 1),
            ∑ ν ∈ sliceSet k,
              (∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
                (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
                  regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀)‖ ≤
          (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
            ((1 + ((n + 1 : ℕ) : ℝ)) ^ (D_d + 1) * (1 / 2 : ℝ) ^ (n + 1)) := by
      let B_rem : ℝ := ((n + 1).factorial : ℝ) * (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
        (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (n + 1)
      have hC_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) (g 0) (Set.Icc 0 1) s‖ ≤ B_rem := by
        intro s hs
        rw [hchain.1 (n + 1) s hs]
        have hs_oo : s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hs_pos : ∀ j, 0 < τ₀ j + s * Δτ j := fun j => lt_trans (half_pos (hτ₀ j)) (hray_pos s hs_oo j)
        simp only [g, dif_pos hs_pos]
        refine (norm_sum_le _ _).trans ?_
        have hterm_bd (ν : LCIdx d → ℕ) (hν : ν ∈ sliceSet (n + 1)) :
            ‖((((n + 1).factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
              regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true))
                (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j)‖ ≤
            (((n + 1).factorial : ℝ) * (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
              (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d) * (∏ ι : LCIdx d, (4 * δ / τ₀ ι.1) ^ (ν ι)) := by
          rw [norm_smul, norm_mul, norm_div, norm_prod, norm_prod, Complex.norm_natCast]
          have hst := hbd hε hε1 (fun j => ν (j, false)) (fun j => ν (j, true))
            (fun j => τ₀ j + s * Δτ j) hs_pos (fun j => y₀ j + s * Δy j)
          have hsumν : ∑ j : Fin d, (ν (j, false) + ν (j, true)) = n + 1 := by
            have h1 := (hmem_slice (n + 1) ν).mp hν
            rw [Fintype.sum_prod_type] at h1
            convert h1 using 2; simp [add_comm]
          have hsum_r : (∑ j : Fin d, ((ν (j, false) : ℝ) + (ν (j, true) : ℝ))) = ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast hsumν
          have hfac_eq : ∏ ι : LCIdx d, ‖((ν ι).factorial : ℂ)‖ =
              ∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ)) := by
            simp only [Complex.norm_natCast, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
          have hfac_pos : 0 < ∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ)) :=
            Finset.prod_pos fun j _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
          have htau_le : ∏ j : Fin d, (1 + (τ₀ j + s * Δτ j)) ^ d ≤ ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d :=
            Finset.prod_le_prod (fun j _ => pow_nonneg (by linarith [hs_pos j]) _) fun j _ =>
              pow_le_pow_left₀ (by linarith [hs_pos j]) (by
                have h1 : |s * Δτ j| < τ₀ j / 2 := by
                  rw [abs_mul]
                  calc |s| * |Δτ j| ≤ 1 * δ := mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (hbox j).1.le (abs_nonneg _) zero_le_one
                    _ < τ₀ j / 2 := by linarith [hδ_lt_eighth j]
                linarith [(abs_lt.mp h1).2, hτ₀ j]) d
          have hprod_le : (∏ ι : LCIdx d, ‖(Δw ι) ^ (ν ι)‖) *
              (∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j + s * Δτ j) ^ (ν (j, false) + ν (j, true))) ≤
              ∏ ι : LCIdx d, (4 * δ / τ₀ ι.1) ^ (ν ι) := by
            have h1 : ∏ ι : LCIdx d, ‖(Δw ι) ^ (ν ι)‖ ≤ ∏ ι : LCIdx d, δ ^ (ν ι) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hΔw_le ι) _
            have h2 : ∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j + s * Δτ j) ^ (ν (j, false) + ν (j, true)) ≤
                ∏ ι : LCIdx d, (4 / τ₀ ι.1) ^ (ν ι) := by
              rw [Fintype.prod_prod_type]
              refine Finset.prod_le_prod (fun j _ => by have := hs_pos j; positivity) fun j _ => ?_
              simp only [Fintype.prod_bool, div_pow]
              rw [← mul_div_mul_comm, ← pow_add, ← pow_add, add_comm (ν (j, true))]
              have hlow := hray_pos s hs_oo j
              have heq4 : (4 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j) ^ (ν (j, false) + ν (j, true)) =
                  (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j / 2) ^ (ν (j, false) + ν (j, true)) := by
                rw [div_pow, div_div_eq_mul_div, ← mul_pow]; norm_num
              rw [heq4]
              exact div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos (hτ₀ j)) _)
                (pow_le_pow_left₀ (half_pos (hτ₀ j)).le hlow.le _)
            have hprod_mul : (∏ ι : LCIdx d, δ ^ (ν ι)) * (∏ ι : LCIdx d, (4 / τ₀ ι.1) ^ (ν ι)) =
                ∏ ι : LCIdx d, (4 * δ / τ₀ ι.1) ^ (ν ι) := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun ι _ => by
                rw [← mul_pow]; congr 1; ring
            rw [← hprod_mul]
            exact mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ => by have := hs_pos j; positivity)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hδ.le _)
          have hst_split : (∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) *
                ((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ) / (τ₀ j + s * Δτ j) ^ (ν (j, false) + ν (j, true))) =
              (∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ))) *
                ∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j + s * Δτ j) ^ (ν (j, false) + ν (j, true)) := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => by ring
          rw [hsum_r, hst_split] at hst
          rw [hfac_eq]
          have hpref_nn : 0 ≤ (((n + 1).factorial : ℝ) / ∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ))) *
              ∏ ι : LCIdx d, ‖(Δw ι) ^ (ν ι)‖ :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) hfac_pos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          have hstep1 := mul_le_mul_of_nonneg_left hst hpref_nn
          have hcancel : (((n + 1).factorial : ℝ) / ∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ))) *
              (∏ ι : LCIdx d, ‖(Δw ι) ^ (ν ι)‖) *
              (C_d * ε⁻¹ ^ N_d *
                ((∏ j : Fin d, (((ν (j, false)).factorial : ℝ) * ((ν (j, true)).factorial : ℝ))) *
                  ∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j + s * Δτ j) ^ (ν (j, false) + ν (j, true))) *
                (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d * ∏ j : Fin d, (1 + (τ₀ j + s * Δτ j)) ^ d) =
              (((n + 1).factorial : ℝ) * (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + (τ₀ j + s * Δτ j)) ^ d) *
                (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d) *
              ((∏ ι : LCIdx d, ‖(Δw ι) ^ (ν ι)‖) *
                ∏ j : Fin d, (2 : ℝ) ^ (ν (j, false) + ν (j, true)) / (τ₀ j + s * Δτ j) ^ (ν (j, false) + ν (j, true))) := by
            field_simp [hfac_pos.ne']
          rw [hcancel] at hstep1
          refine hstep1.trans ?_
          refine mul_le_mul ?_ hprod_le
            (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (Finset.prod_nonneg fun j _ => by have := hs_pos j; positivity))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j]) _))) (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htau_le (by positivity)) (Nat.cast_nonneg _)) (by positivity)
        refine (Finset.sum_le_sum hterm_bd).trans ?_
        rw [← Finset.mul_sum]
        have hslice_sum : ∑ ν ∈ sliceSet (n + 1), ∏ ι : LCIdx d, (4 * δ / τ₀ ι.1) ^ (ν ι) ≤
            (1 / 2 : ℝ) ^ (n + 1) := by
          have hmult := sum_sliceSet_prod_le (fun ι : LCIdx d => 4 * δ / τ₀ ι.1)
            (fun ι => div_nonneg (by positivity) (hτ₀ ι.1).le) (n + 1)
          refine (le_of_eq (Finset.sum_congr (by ext ν; simp [sliceSet]) fun _ _ => rfl)).trans
            (hmult.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun ι _ => div_nonneg (by positivity) (hτ₀ ι.1).le) ?_ _))
          have hsum_bd : ∑ ι : LCIdx d, (4 * δ / τ₀ ι.1) ≤ ∑ _ι : LCIdx d, (4 * δ / τ_min) :=
            Finset.sum_le_sum fun ι _ => div_le_div_of_nonneg_left (by positivity) hτmin_pos (hτmin_le ι.1)
          refine hsum_bd.trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          dsimp only [δ]
          have hne1 : τ_min ≠ 0 := hτmin_pos.ne'
          have hne2 : (32 * (d : ℝ) + 32 : ℝ) ≠ 0 := by positivity
          have hsimp : ((d * 2 : ℕ) : ℝ) * (4 * (τ_min / (32 * (d : ℝ) + 32)) / τ_min) =
              (8 * (d : ℝ)) / (32 * (d : ℝ) + 32) := by push_cast; field_simp [hne1, hne2]; ring
          rw [hsimp, div_le_iff₀ (by positivity)]; linarith
        have hpref0_nn : 0 ≤ ((n + 1).factorial : ℝ) * (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
            (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (inv_nonneg.mpr hε.le) _))
              (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j]) _)))
            (pow_nonneg (by positivity) _)
        exact mul_le_mul_of_nonneg_left hslice_sum hpref0_nn
      have hcd_n1 : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (g 0) (Set.Icc 0 1) := by
        have h0 := hchain.2 (n + 1)
        rwa [Nat.cast_add, Nat.cast_one] at h0
      have htay := taylor_mean_remainder_bound (f := g 0) (a := (0 : ℝ)) (b := 1) (x := 1) (n := n)
        zero_le_one hcd_n1 ⟨zero_le_one, le_rfl⟩ hC_bd
      have htay_eq : taylorWithinEval (g 0) n (Set.Icc 0 1) 0 1 =
          ∑ k ∈ Finset.range (n + 1),
            ∑ ν ∈ sliceSet k,
              (∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
                (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
                  regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀) := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hchain.1 k 0 ⟨le_rfl, zero_le_one⟩, sub_zero, one_pow, mul_one]
        have h0pos : ∀ j, 0 < τ₀ j + (0 : ℝ) * Δτ j := fun j => by simpa using hτ₀ j
        simp only [g, dif_pos h0pos, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [← smul_assoc, Complex.real_smul, smul_smul]
        have hne_k : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have heq_s : ((k.factorial : ℝ)⁻¹ : ℂ) *
            (((k.factorial : ℂ) / ∏ ι : LCIdx d, ((ν ι).factorial : ℂ)) * ∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) =
            (∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) * (∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹ := by
          simp only [Complex.ofReal_natCast]
          rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne_k, one_mul, mul_comm]
        rw [Complex.ofReal_inv, heq_s]
        congr 1; simp [regStateVec]
      rw [htay_eq] at htay
      refine htay.trans ?_
      dsimp only [B_rem]
      rw [sub_zero, one_pow, mul_one, Nat.factorial_succ, Nat.cast_mul]
      have hne_n : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
      have hcancel : (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
            (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (n + 1)) / (n.factorial : ℝ) =
          (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
            ((((n + 1 : ℕ) : ℝ) * (1 + ((n + 1 : ℕ) : ℝ)) ^ D_d) * (1 / 2 : ℝ) ^ (n + 1)) := by
        field_simp [hne_n]
      rw [hcancel]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j]) _))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    -- Pass to the limit `n → ∞`
    have hlim_zero : Tendsto (fun n : ℕ =>
        (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d) *
          ((1 + ((n + 1 : ℕ) : ℝ)) ^ (D_d + 1) * (1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
      have hs0 := (summable_and_tsum_one_add_pow_mul_pow_le (D_d + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).1.tendsto_atTop_zero
      simpa using (hs0.comp (tendsto_add_atTop_nat 1)).const_mul (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j) ^ d)
    have hlim_g0 : Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range (n + 1),
          ∑ ν ∈ sliceSet k,
            (∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
              (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
                regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀))
        atTop (𝓝 (g 0 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim_zero
      rw [norm_sub_rev]; exact hrem n
    have hlim_tsum : Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range (n + 1),
          ∑ ν ∈ sliceSet k,
            (∏ ι : LCIdx d, (Δw ι) ^ (ν ι)) •
              (((∏ ι : LCIdx d, ((ν ι).factorial : ℂ))⁻¹) •
                regStateVec hm hlam d ε hε (fun j => ν (j, false)) (fun j => ν (j, true)) τ₀ hτ₀ y₀))
        atTop (𝓝 (regStateTaylorAt hm hlam d ε hε τ₀ hτ₀ y₀ (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))))) := by
      unfold regStateTaylorAt; dsimp only
      have h1 := (tendsto_sum_degree_slices hsumm).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr (by ext ν; simp [sliceSet]) fun ν _ => ?_
      simp only [hΔw_eq]
    have huniq := tendsto_nhds_unique hlim_tsum hlim_g0
    rw [huniq]
    have h1pos : ∀ j, 0 < τ₀ j + (1 : ℝ) * Δτ j := fun j => by simpa [Δτ] using hτ_pos j
    have hs0 : sliceSet 0 = {0} := by
      ext ν; rw [hmem_slice, Finset.mem_singleton]
      constructor
      · intro h0; ext ι; exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ι)).trans h0.le)
      · intro h0; subst h0; simp
    simp only [g, dif_pos h1pos, hs0, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      Pi.zero_apply, pow_zero, Finset.prod_const_one, div_one, mul_one, one_smul]
    congr 1
    · ext j; simp [Δτ]
    · ext j; simp [Δy]

end

end SymmetryPhysics.QFT2D.Phi42D
