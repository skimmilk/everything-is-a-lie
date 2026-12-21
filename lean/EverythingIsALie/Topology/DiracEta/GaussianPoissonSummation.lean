/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.GaussianPoissonBounds

/-!
# Multidimensional Complex Gaussian Poisson Summation and Shifted Theta Limit

This module proves:

1. **Multidimensional Complex Gaussian Poisson Summation (`gaussian_poisson_summation`):**
   For any complex symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` whose real part is positive
   definite and any `b : Fin n → ℂ`, the lattice sum of `exp (-π xᵀ A x + 2π bᵀ x)` over `ℤⁿ`
   equals the lattice sum of its `n`-dimensional Fourier transform over `ℤⁿ`.
2. **Shifted 1D Theta-Series Limit (`tendsto_shifted_theta`):**
   For every `r : ℝ`, `s^(1/2) * ∑' k : ℤ, exp (-π s (k + r)²) → 1` as `s → 0⁺`.
-/

namespace EverythingIsALie.Topology.VanDerBlij

open Matrix Complex Real MeasureTheory Filter _root_.Topology
open scoped Matrix BigOperators Real

noncomputable section

lemma summable_fourier_gaussFn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hSymm : A.IsSymm) (hPos : (realPart A).PosDef) (b : Fin n → ℂ) :
    Summable (fun m : Fin n → ℤ =>
      ∫ x : Fin n → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) * gaussFn A b x) := by
  cases n with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ r =>
    have hcoord : ∀ k : Fin (r + 1), ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ m : Fin (r + 1) → ℝ,
        ‖∫ x : Fin (r + 1) → ℝ,
          Complex.exp (-2 * π * I * ∑ i : Fin (r + 1), (m i : ℂ) * (x i : ℂ)) * gaussFn A b x‖ ≤
          C * Real.exp (-c * (m k) ^ 2) := by
      intro k
      let bJ : Fin (r + 1) → ℂ := Fin.cons (-I * b k / splitPivot A k)
        (fun i => b (k.succAbove i) - b k / splitPivot A k * splitVec A k i)
      let C₀ : ℝ := ‖1 / (splitPivot A k) ^ (1 / 2 : ℂ) *
        Complex.exp (π * (b k) ^ 2 / splitPivot A k)‖
      obtain ⟨c, C₁, hc, _, hbd⟩ :=
        exp_neg_posDef_le_prod (realPart_jointMat_posDef hSymm hPos k) (fun i => 2 * π * (bJ i).re)
      let I_y : ℝ := ∫ y : Fin r → ℝ, ∏ i : Fin r, Real.exp (-c * (y i) ^ 2)
      have hIy_nonneg : 0 ≤ I_y :=
        MeasureTheory.integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      refine ⟨c, C₀ * C₁ * I_y, hc, by positivity, fun m => ?_⟩
      rw [fourier_gaussFn_fubini hPos b k m]
      have hint_rhs : Integrable (fun y : Fin r → ℝ =>
          (C₀ * C₁ * Real.exp (-c * (m k) ^ 2)) * ∏ i : Fin r, Real.exp (-c * (y i) ^ 2)) :=
        (Integrable.fintype_prod (f := fun (_ : Fin r) (u : ℝ) => Real.exp (-c * u ^ 2))
          (fun _ => integrable_exp_neg_mul_sq hc)).const_mul _
      have hnorm_le : ‖∫ y : Fin r → ℝ,
          Complex.exp (-2 * π * I * ∑ i : Fin r, (m (k.succAbove i) : ℂ) * (y i : ℂ)) *
            (∫ x₀ : ℝ, Complex.exp (-2 * π * I * (m k : ℂ) * (x₀ : ℂ)) *
              gaussFn A b (Fin.insertNth (α := fun _ => ℝ) k x₀ y))‖ ≤
          ∫ y : Fin r → ℝ,
            (C₀ * C₁ * Real.exp (-c * (m k) ^ 2)) * ∏ i : Fin r, Real.exp (-c * (y i) ^ 2) := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          hint_rhs (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [partial_fourier_gaussFn hSymm hPos b k (m k) y, norm_mul, norm_mul]
        have hexp1 : ‖Complex.exp (-2 * π * I *
            ∑ i : Fin r, (m (k.succAbove i) : ℂ) * (y i : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hsum : (∑ i : Fin r, (m (k.succAbove i) : ℂ) * (y i : ℂ)) =
              ((∑ i : Fin r, m (k.succAbove i) * y i : ℝ) : ℂ) := by push_cast; rfl
          rw [hsum]; simp [mul_assoc]
        rw [hexp1, one_mul, norm_gaussFn]
        let z : Fin (r + 1) → ℝ := Fin.cons (m k) y
        have hlin : 2 * π * ∑ i : Fin (r + 1), (bJ i).re * z i =
            ∑ i : Fin (r + 1), (2 * π * (bJ i).re) * z i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        change C₀ * Real.exp (-π * (z ⬝ᵥ (realPart (jointMat A k) *ᵥ z)) +
            2 * π * ∑ i : Fin (r + 1), (bJ i).re * z i) ≤ _
        rw [hlin]
        have h1 := hbd z
        rw [Fin.prod_univ_succ] at h1; simp only [z, Fin.cons_zero, Fin.cons_succ] at h1
        calc C₀ * Real.exp (-π * (z ⬝ᵥ (realPart (jointMat A k) *ᵥ z)) +
              ∑ i : Fin (r + 1), 2 * π * (bJ i).re * z i)
            ≤ C₀ * (C₁ * (Real.exp (-c * (m k) ^ 2) * ∏ i : Fin r, Real.exp (-c * (y i) ^ 2))) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = C₀ * C₁ * Real.exp (-c * (m k) ^ 2) * ∏ i : Fin r, Real.exp (-c * (y i) ^ 2) := by ring
      exact hnorm_le.trans (le_of_eq (by rw [MeasureTheory.integral_const_mul]; ring))
    choose c C hc hC hbd using hcoord
    let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
    let CMax : ℝ := Finset.univ.sup' Finset.univ_nonempty C
    have hcMin : 0 < cMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hc k
    have hCMax : 0 ≤ CMax := le_trans (hC 0) (Finset.le_sup' C (Finset.mem_univ 0))
    refine Summable.of_norm_bounded ((summable_prod_exp_neg_sq (by positivity : 0 < cMin / (r + 1 : ℝ))).mul_left CMax) fun m => ?_
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : Fin (r + 1) => ((m k : ℝ)) ^ 2)
      Finset.univ_nonempty
    have hsum_le : ∑ k : Fin (r + 1), ((m k : ℝ)) ^ 2 ≤ (r + 1 : ℝ) * ((m k₀ : ℝ)) ^ 2 := by
      calc ∑ k : Fin (r + 1), ((m k : ℝ)) ^ 2 ≤ ∑ _k : Fin (r + 1), ((m k₀ : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k _ => hk₀ k (Finset.mem_univ k)
        _ = (r + 1 : ℝ) * ((m k₀ : ℝ)) ^ 2 := by simp
    have hexp : Real.exp (-c k₀ * (m k₀ : ℝ) ^ 2) ≤
        ∏ k : Fin (r + 1), Real.exp (-(cMin / (r + 1 : ℝ)) * (m k : ℝ) ^ 2) := by
      rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_; rw [← Finset.mul_sum]
      have ha1 : cMin * (m k₀ : ℝ) ^ 2 ≤ c k₀ * (m k₀ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ k₀)) (sq_nonneg _)
      have ha2 : cMin / (r + 1 : ℝ) * ∑ k : Fin (r + 1), (m k : ℝ) ^ 2 ≤ cMin * (m k₀ : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < r + 1)]
        have := mul_le_mul_of_nonneg_left hsum_le hcMin.le; linarith
      linarith
    exact (hbd k₀ (fun i => (m i : ℝ))).trans
      (mul_le_mul (Finset.le_sup' C (Finset.mem_univ k₀)) hexp (Real.exp_pos _).le hCMax)

/-- **Multidimensional Complex Gaussian Poisson Summation.** -/
theorem gaussian_poisson_summation :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (_hSymm : A.IsSymm) (_hPos : (realPart A).PosDef)
      (b : Fin n → ℂ),
      (∑' k : Fin n → ℤ, gaussFn A b (fun i => (k i : ℝ))) =
        ∑' m : Fin n → ℤ,
          ∫ x : Fin n → ℝ,
            Complex.exp (-2 * π * I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) * gaussFn A b x
  | 0, A, _, _, b => by
    have h0 : ∀ x : Fin 0 → ℝ, gaussFn A b x = 1 := fun x => by simp [gaussFn, quadC, linC]
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      change (MeasureTheory.Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [MeasureTheory.Measure.pi_univ]; simp
    simp [h0, MeasureTheory.measureReal_def, hvol]
  | n + 1, A, hSymm, hPos, b => by
    let eZ := consEquivℤ n
    have hcons_eZ : ∀ (x₀ : ℤ) (y : Fin n → ℤ),
        (fun i : Fin (n + 1) => ((eZ (x₀, y) i : ℤ) : ℝ)) = Fin.cons (x₀ : ℝ) (fun i => (y i : ℝ)) := by
      intro x₀ y; ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hLHS_split :
        (∑' k : Fin (n + 1) → ℤ, gaussFn A b (fun i => (k i : ℝ))) =
          ∑' y : Fin n → ℤ, ∑' x₀ : ℤ, gaussFn A b (Fin.cons (x₀ : ℝ) (fun i => (y i : ℝ))) := by
      let F : (Fin (n + 1) → ℤ) → ℂ := fun k => gaussFn A b (fun i => (k i : ℝ))
      have hs : Summable (fun p : ℤ × (Fin n → ℤ) => F (eZ p)) :=
        (eZ.summable_iff (f := F)).mpr (summable_gaussFn hPos b)
      calc (∑' k : Fin (n + 1) → ℤ, F k) = ∑' p : ℤ × (Fin n → ℤ), F (eZ p) := (eZ.tsum_eq F).symm
        _ = ∑' x₀ : ℤ, ∑' y : Fin n → ℤ, F (eZ (x₀, y)) :=
            hs.tsum_prod' (fun x₀ => hs.comp_injective (Prod.mk_right_injective x₀))
        _ = ∑' y : Fin n → ℤ, ∑' x₀ : ℤ, F (eZ (x₀, y)) :=
            (Summable.tsum_comm (f := fun x₀ y => F (eZ (x₀, y))) hs).symm
        _ = ∑' y : Fin n → ℤ, ∑' x₀ : ℤ, gaussFn A b (Fin.cons (x₀ : ℝ) (fun i => (y i : ℝ))) :=
            tsum_congr fun y => tsum_congr fun x₀ => by dsimp only [F]; rw [hcons_eZ]
    let g : ℝ → (Fin n → ℝ) → ℂ := fun m₀ y =>
      ∫ x₀ : ℝ, Complex.exp (-2 * π * I * (m₀ : ℂ) * (x₀ : ℂ)) *
        gaussFn A b (Fin.insertNth (α := fun _ => ℝ) 0 x₀ y)
    have h1d_poisson : ∀ y : Fin n → ℤ,
        (∑' x₀ : ℤ, gaussFn A b (Fin.cons (x₀ : ℝ) (fun i => (y i : ℝ)))) =
          ∑' m₀ : ℤ, g (m₀ : ℝ) (fun i => (y i : ℝ)) := by
      intro y
      let yr : Fin n → ℝ := fun i => (y i : ℝ)
      let S : ℂ := ∑ i : Fin n, splitVec A 0 i * (yr i : ℂ)
      have ha : 0 < (splitPivot A 0).re := splitPivot_re_pos hPos 0
      have hsplit : ∀ x₀ : ℤ, gaussFn A b (Fin.cons (x₀ : ℝ) yr) =
          gaussFn (splitSub A 0) (fun i => b i.succ) yr *
            Complex.exp (-π * splitPivot A 0 * (x₀ : ℂ) ^ 2 + 2 * π * (b 0 - S) * (x₀ : ℂ)) := by
        intro x₀
        have hci : Fin.cons (x₀ : ℝ) yr = Fin.insertNth (α := fun _ => ℝ) 0 (x₀ : ℝ) yr := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hci, gaussFn_split hSymm b 0 (x₀ : ℝ) yr]
        simp only [Fin.succAbove_zero, Complex.ofReal_intCast, S]
      change (∑' x₀ : ℤ, gaussFn A b (Fin.cons (x₀ : ℝ) yr)) = ∑' m₀ : ℤ, g (m₀ : ℝ) yr
      simp_rw [hsplit, tsum_mul_left]
      rw [Complex.tsum_exp_neg_quadratic ha (b 0 - S), ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m₀ => ?_
      have hfg := congrFun (fourier_gaussian_pi' ha (b 0 - S)) (m₀ : ℝ)
      simp only [Complex.ofReal_intCast] at hfg
      have hg_eq : g (m₀ : ℝ) yr =
          gaussFn (splitSub A 0) (fun i => b i.succ) yr *
            (1 / (splitPivot A 0) ^ (1 / 2 : ℂ) *
              Complex.exp (-π / splitPivot A 0 * ((m₀ : ℂ) + I * (b 0 - S)) ^ 2)) := by
        dsimp only [g]; simp_rw [gaussFn_split hSymm b 0]
        rw [← hfg, Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
        simp only [smul_eq_mul, Complex.ofReal_intCast]
        congr 1 with x₀; simp only [Fin.succAbove_zero, S]; push_cast; rw [mul_left_comm]
        congr 3; ring
      rw [hg_eq]
    let C₀ : ℂ := 1 / (splitPivot A 0) ^ (1 / 2 : ℂ) * Complex.exp (π * (b 0) ^ 2 / splitPivot A 0)
    let bJ : Fin (n + 1) → ℂ := Fin.cons (-I * b 0 / splitPivot A 0)
      (fun i => b i.succ - b 0 / splitPivot A 0 * splitVec A 0 i)
    have hg_joint : ∀ (m₀ : ℝ) (y : Fin n → ℝ),
        g m₀ y = C₀ * gaussFn (jointMat A 0) bJ (Fin.cons m₀ y) :=
      fun m₀ y => partial_fourier_gaussFn hSymm hPos b 0 m₀ y
    have hs_g : Summable (fun p : (Fin n → ℤ) × ℤ => g (p.2 : ℝ) (fun i => (p.1 i : ℝ))) := by
      let GJ : (Fin (n + 1) → ℤ) → ℂ := fun k => C₀ * gaussFn (jointMat A 0) bJ (fun i => (k i : ℝ))
      have hsJ : Summable (fun p : ℤ × (Fin n → ℤ) => GJ (eZ p)) :=
        (eZ.summable_iff (f := GJ)).mpr
          ((summable_gaussFn (realPart_jointMat_posDef hSymm hPos 0) bJ).mul_left C₀)
      refine ((Equiv.prodComm (Fin n → ℤ) ℤ).summable_iff (f := fun p => GJ (eZ p))).mpr hsJ |>.congr fun p => ?_
      dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, GJ]
      rw [hcons_eZ, hg_joint]
    have hstep_ih : ∀ m₀ : ℤ,
        (∑' y : Fin n → ℤ, g (m₀ : ℝ) (fun i => (y i : ℝ))) =
          ∑' m' : Fin n → ℤ,
            ∫ y : Fin n → ℝ,
              Complex.exp (-2 * π * I * ∑ i : Fin n, (m' i : ℂ) * (y i : ℂ)) * g (m₀ : ℝ) y := by
      intro m₀
      let C_m : ℂ := C₀ * Complex.exp (-π * (splitPivot A 0)⁻¹ * (m₀ : ℂ) ^ 2 +
        2 * π * bJ 0 * (m₀ : ℂ))
      let b' : Fin n → ℂ := fun i => bJ i.succ + I * (splitPivot A 0)⁻¹ * (m₀ : ℂ) * splitVec A 0 i
      have hfactor : ∀ y : Fin n → ℝ, g (m₀ : ℝ) y = C_m * gaussFn (schurMat A 0) b' y := by
        intro y; rw [hg_joint, gaussFn, gaussFn]; dsimp only [C_m]
        rw [mul_assoc C₀, ← Complex.exp_add]; congr 2
        have hqJ : quadC (jointMat A 0) (Fin.cons (m₀ : ℝ) y) =
            (splitPivot A 0)⁻¹ * (m₀ : ℂ) ^ 2 -
              2 * I * (splitPivot A 0)⁻¹ * (m₀ : ℂ) * (∑ i : Fin n, splitVec A 0 i * (y i : ℂ)) +
              quadC (schurMat A 0) y := by
          unfold quadC; rw [Fin.sum_univ_succ]
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, jointMat, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, Complex.ofReal_intCast]
          have h1 : ∑ j : Fin n, -I * (splitPivot A 0)⁻¹ * splitVec A 0 j * (m₀ : ℂ) * (y j : ℂ) =
              -I * (splitPivot A 0)⁻¹ * (m₀ : ℂ) * ∑ j : Fin n, splitVec A 0 j * (y j : ℂ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ i : Fin n, -I * (splitPivot A 0)⁻¹ * splitVec A 0 i * (y i : ℂ) * (m₀ : ℂ) =
              -I * (splitPivot A 0)⁻¹ * (m₀ : ℂ) * ∑ i : Fin n, splitVec A 0 i * (y i : ℂ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1, h2]; ring
        have hlJ : linC bJ (Fin.cons (m₀ : ℝ) y) =
            bJ 0 * (m₀ : ℂ) + ∑ i : Fin n, bJ i.succ * (y i : ℂ) := by
          unfold linC; rw [Fin.sum_univ_succ]; simp
        have hlb' : linC b' y = (∑ i : Fin n, bJ i.succ * (y i : ℂ)) +
            I * (splitPivot A 0)⁻¹ * (m₀ : ℂ) * ∑ i : Fin n, splitVec A 0 i * (y i : ℂ) := by
          simp only [linC, b', add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hqJ, hlJ, hlb']; ring
      simp_rw [hfactor, tsum_mul_left]
      rw [gaussian_poisson_summation (schurMat A 0) (schurMat_isSymm hSymm 0)
        (realPart_schurMat_posDef hSymm hPos 0) b', ← tsum_mul_left]
      refine tsum_congr fun m' => ?_; rw [← MeasureTheory.integral_const_mul]; congr 1 with y; ring
    calc (∑' k : Fin (n + 1) → ℤ, gaussFn A b (fun i => (k i : ℝ)))
        = ∑' y : Fin n → ℤ, ∑' m₀ : ℤ, g (m₀ : ℝ) (fun i => (y i : ℝ)) := by
          rw [hLHS_split]; exact tsum_congr h1d_poisson
      _ = ∑' m₀ : ℤ, ∑' y : Fin n → ℤ, g (m₀ : ℝ) (fun i => (y i : ℝ)) :=
          (Summable.tsum_comm (f := fun (y : Fin n → ℤ) (m₀ : ℤ) => g (m₀ : ℝ) (fun i => (y i : ℝ))) hs_g).symm
      _ = ∑' m₀ : ℤ, ∑' m' : Fin n → ℤ,
            ∫ x : Fin (n + 1) → ℝ,
              Complex.exp (-2 * π * I * ∑ i : Fin (n + 1),
                ((eZ (m₀, m') i : ℤ) : ℂ) * (x i : ℂ)) * gaussFn A b x := by
          refine tsum_congr fun m₀ => ?_; rw [hstep_ih m₀]
          refine tsum_congr fun m' => ?_
          have hfub := (fourier_gaussFn_fubini hPos b 0 (fun i => ((eZ (m₀, m') i : ℤ) : ℝ))).symm
          simpa only [g, eZ, consEquivℤ, Equiv.coe_fn_mk, Fin.cons_zero, Fin.succAbove_zero,
            Fin.cons_succ, Complex.ofReal_intCast] using hfub
      _ = ∑' m : Fin (n + 1) → ℤ,
            ∫ x : Fin (n + 1) → ℝ,
              Complex.exp (-2 * π * I * ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ)) * gaussFn A b x := by
          let FH : (Fin (n + 1) → ℤ) → ℂ := fun m =>
            ∫ x : Fin (n + 1) → ℝ,
              Complex.exp (-2 * π * I * ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ)) * gaussFn A b x
          have hsF : Summable (fun p : ℤ × (Fin n → ℤ) => FH (eZ p)) :=
            (eZ.summable_iff (f := FH)).mpr (summable_fourier_gaussFn hSymm hPos b)
          exact (hsF.tsum_prod' (fun m₀ => hsF.comp_injective (Prod.mk_right_injective m₀))).symm.trans
            (eZ.tsum_eq FH)

/-- Elementary exponential perturbation bound `‖exp z - 1‖ ≤ ‖z‖ * exp (max 0 z.re)`. -/
lemma cexp_sub_one_norm_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp (max 0 z.re) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z))
      (Complex.exp ((s : ℂ) * z) * z) s := fun s =>
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z :
      HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s).cexp
  have hftc : (∫ s in (0 : ℝ)..1, Complex.exp ((s : ℂ) * z) * z) = Complex.exp z - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ * Real.exp (max 0 z.re)) (f := fun s : ℝ => Complex.exp ((s : ℂ) * z) * z)
    (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_mul, Complex.norm_exp, mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
      have hre : ((s : ℂ) * z).re = s * z.re := by simp
      rw [hre]
      by_cases hz : 0 ≤ z.re
      · exact (mul_le_mul_of_nonneg_right hs.2 hz).trans (by rw [one_mul]; exact le_max_right _ _)
      · push Not at hz
        exact (mul_nonpos_of_nonneg_of_nonpos hs.1.le hz.le).trans (le_max_left _ _))

/-- Summability of shifted 1D Gaussian terms `exp (-π s (k + r)²)` for `s > 0`. -/
lemma summable_shifted_exp_neg_sq {s : ℝ} (hs : 0 < s) (r : ℝ) :
    Summable (fun k : ℤ => Real.exp (-π * s * ((k : ℝ) + r) ^ 2)) := by
  have hc : 0 < π * s / 2 := by positivity
  let C : ℝ := Real.exp (π * s * r ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    ((summable_exp_neg_mul_int_sq hc).mul_left C)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ π * s / 2 * ((k : ℝ) + 2 * r) ^ 2 := by positivity
  linarith

/-- Shifted 1D theta-series limit `s^(1/2) * ∑' k : ℤ, exp (-π s (k + r)²) → 1` as `s → 0⁺`. -/
theorem tendsto_shifted_theta (r : ℝ) :
    Tendsto
      (fun s : ℝ =>
        (s : ℂ) ^ (1 / 2 : ℂ) *
          ∑' k : ℤ, Complex.exp (-π * (s : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have heq : ∀ s : ℝ, 0 < s →
      (s : ℂ) ^ (1 / 2 : ℂ) *
          (∑' k : ℤ, Complex.exp (-π * (s : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2)) =
        ∑' m : ℤ, Complex.exp (-π / (s : ℂ) * (m : ℂ) ^ 2 - 2 * π * I * (r : ℂ) * (m : ℂ)) := by
    intro s hs
    have ha : 0 < ((1 / s : ℝ) : ℂ).re := by simpa using one_div_pos.mpr hs
    have hq := Complex.tsum_exp_neg_quadratic ha (-I * (r : ℂ))
    have hpow : 1 / ((1 / s : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (s : ℂ) ^ (1 / 2 : ℂ) := by
      have h1 : ((1 / s : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((1 / s : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow (one_div_pos.mpr hs).le (1 / 2 : ℝ)).symm
      have h2 : (s : ℂ) ^ (1 / 2 : ℂ) = ((s ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow hs.le (1 / 2 : ℝ)).symm
      rw [h1, h2, ← Complex.ofReal_one, ← Complex.ofReal_div]; congr 1
      rw [Real.div_rpow zero_le_one hs.le, Real.one_rpow, one_div_one_div]
    rw [hpow] at hq
    calc (s : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * (s : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2)
        = (s : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ,
            Complex.exp (-π / ((1 / s : ℝ) : ℂ) * ((n : ℂ) + I * (-I * (r : ℂ))) ^ 2) := by
          refine congrArg ((s : ℂ) ^ (1 / 2 : ℂ) * ·) (tsum_congr fun k => ?_); congr 1
          have hI : I * (-I * (r : ℂ)) = (r : ℂ) := by
            calc I * (-I * (r : ℂ)) = -(I * I) * (r : ℂ) := by ring
              _ = (r : ℂ) := by rw [Complex.I_mul_I]; ring
          rw [hI]; push_cast; field_simp [hs.ne']
      _ = ∑' m : ℤ, Complex.exp (-π * ((1 / s : ℝ) : ℂ) * (m : ℂ) ^ 2 +
            2 * π * (-I * (r : ℂ)) * (m : ℂ)) := hq.symm
      _ = ∑' m : ℤ, Complex.exp (-π / (s : ℂ) * (m : ℂ) ^ 2 - 2 * π * I * (r : ℂ) * (m : ℂ)) :=
          tsum_congr fun m => by congr 1; push_cast; ring
  let eInt : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
    { toFun := fun o => match o with
        | Sum.inl (Sum.inl ()) => 0
        | Sum.inl (Sum.inr n) => (n + 1 : ℕ)
        | Sum.inr n => -(n + 1 : ℕ)
      invFun := fun m => match m with
        | Int.ofNat 0 => Sum.inl (Sum.inl ())
        | Int.ofNat (n + 1) => Sum.inl (Sum.inr n)
        | Int.negSucc n => Sum.inr n
      left_inv := fun o => by rcases o with (⟨⟩ | n) | n <;> rfl
      right_inv := fun m => by rcases m with (_ | n) | n <;> rfl }
  have htail_le : ∀ s : ℝ, 0 < s →
      ‖(∑' m : ℤ, Complex.exp (-π / (s : ℂ) * (m : ℂ) ^ 2 - 2 * π * I * (r : ℂ) * (m : ℂ))) - 1‖ ≤
        2 * (Real.exp (-π / s) / (1 - Real.exp (-π / s))) := by
    intro s hs
    let q : ℝ := Real.exp (-π / s)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos pi_pos hs))
    have hgeom : Summable (fun n : ℕ => q ^ (n + 1)) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt).comp_injective Nat.succ_injective
    have hgeom_sum : ∑' n : ℕ, q ^ (n + 1) = q / (1 - q) := by
      simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt, div_eq_mul_inv]
    let f : ℤ → ℂ := fun m => Complex.exp (-π / (s : ℂ) * (m : ℂ) ^ 2 - 2 * π * I * (r : ℂ) * (m : ℂ))
    have hf_norm : ∀ m : ℤ, ‖f m‖ = Real.exp (-π / s * (m : ℝ) ^ 2) := fun m => by
      dsimp only [f]; rw [Complex.norm_exp]; congr 1
      have h1 : (-π / (s : ℂ) * (m : ℂ) ^ 2).re = -π / s * (m : ℝ) ^ 2 := by
        have : (-π / (s : ℂ) * (m : ℂ) ^ 2) = ((-π / s * (m : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      have h2 : (2 * π * I * (r : ℂ) * (m : ℂ)).re = 0 := by
        have : (2 * π * I * (r : ℂ) * (m : ℂ)) = (((2 * π * r * m : ℝ) : ℂ) * I) := by push_cast; ring
        rw [this]; simp
      rw [Complex.sub_re, h1, h2, sub_zero]
    have hsf : Summable f :=
      Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (div_pos pi_pos hs)) fun m => by
        rw [hf_norm, neg_div]
    have hsplit_z : (∑' m : ℤ, f m) = f 0 + (∑' n : ℕ, f (n + 1 : ℕ)) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
      have hs1 : Summable (f ∘ eInt) := eInt.summable_iff.mpr hsf
      have hsL : Summable ((f ∘ eInt) ∘ Sum.inl) := hs1.comp_injective Sum.inl_injective
      have hsR : Summable ((f ∘ eInt) ∘ Sum.inr) := hs1.comp_injective Sum.inr_injective
      have hsL1 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inl) := hsL.comp_injective Sum.inl_injective
      have hsL2 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) := hsL.comp_injective Sum.inr_injective
      rw [← eInt.tsum_eq]
      change (∑' c : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ eInt) c) = _
      rw [hsL.tsum_sum hsR]
      change (∑' x : Unit ⊕ ℕ, ((f ∘ eInt) ∘ Sum.inl) x) + _ = _
      rw [hsL1.tsum_sum hsL2]
      simp [eInt]
    have hsub : (∑' m : ℤ, f m) - 1 = (∑' n : ℕ, f (n + 1 : ℕ)) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
      have hf0 : f 0 = 1 := by simp [f]
      rw [hsplit_z, hf0]; ring
    rw [hsub]
    have hterm_le : ∀ (m : ℤ) (n : ℕ), (n + 1 : ℝ) ≤ |(m : ℝ)| → ‖f m‖ ≤ q ^ (n + 1) := by
      intro m n hmn; rw [hf_norm]
      have hqpow : q ^ (n + 1) = Real.exp (-π / s * (n + 1 : ℝ)) := by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hqpow]; refine Real.exp_le_exp.mpr ?_
      have hsq : (n + 1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := le_trans (by linarith : (1 : ℝ) ≤ (n + 1 : ℝ)) hmn
        have h2 : |(m : ℝ)| ≤ |(m : ℝ)| ^ 2 := by nlinarith
        simpa [sq_abs] using hmn.trans h2
      have hpos_ps : 0 < π / s := div_pos pi_pos hs
      rw [neg_div]; nlinarith
    have hposInj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := fun a b h => by
      dsimp only at h; omega
    have hnegInj : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := fun a b h => by
      dsimp only at h; omega
    have hs_pos_n : Summable (fun n : ℕ => ‖f (n + 1 : ℕ)‖) := hsf.norm.comp_injective hposInj
    have hs_neg_n : Summable (fun n : ℕ => ‖f (-(n + 1 : ℕ))‖) := hsf.norm.comp_injective hnegInj
    have hpos_le : ‖∑' n : ℕ, f (n + 1 : ℕ)‖ ≤ q / (1 - q) := by
      rw [← hgeom_sum]
      refine (norm_tsum_le_tsum_norm hs_pos_n).trans ?_
      exact Summable.tsum_le_tsum (fun n => hterm_le (n + 1 : ℕ) n (by push_cast; exact le_abs_self _))
        hs_pos_n hgeom
    have hneg_le : ‖∑' n : ℕ, f (-(n + 1 : ℕ))‖ ≤ q / (1 - q) := by
      rw [← hgeom_sum]
      refine (norm_tsum_le_tsum_norm hs_neg_n).trans ?_
      exact Summable.tsum_le_tsum (fun n => hterm_le (-(n + 1 : ℕ)) n (by
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg]; push_cast; exact le_abs_self _))
        hs_neg_n hgeom
    calc ‖(∑' n : ℕ, f (n + 1 : ℕ)) + ∑' n : ℕ, f (-(n + 1 : ℕ))‖
        ≤ ‖∑' n : ℕ, f (n + 1 : ℕ)‖ + ‖∑' n : ℕ, f (-(n + 1 : ℕ))‖ := norm_add_le _ _
      _ ≤ q / (1 - q) + q / (1 - q) := add_le_add hpos_le hneg_le
      _ = 2 * (q / (1 - q)) := by ring
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim_exp : Tendsto (fun s : ℝ => Real.exp (-π / s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hdiv : Tendsto (fun s : ℝ => -π / s) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_inv_nhdsGT_zero).const_mul_atTop pi_pos |>.congr fun s => by rw [div_eq_mul_inv])
    exact Real.tendsto_exp_atBot.comp hdiv
  have hlim_bd : Tendsto (fun s : ℝ => 2 * (Real.exp (-π / s) / (1 - Real.exp (-π / s))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Pi.div_apply, sub_zero, div_one, mul_zero] using
      (hlim_exp.div (tendsto_const_nhds.sub hlim_exp) (by norm_num : (1 : ℝ) - 0 ≠ 0)).const_mul 2
  filter_upwards [self_mem_nhdsWithin, hlim_bd.eventually (gt_mem_nhds hε)] with s hs hbd
  rw [dist_eq_norm, heq s hs]
  exact (htail_le s hs).trans_lt hbd

end

end EverythingIsALie.Topology.VanDerBlij
