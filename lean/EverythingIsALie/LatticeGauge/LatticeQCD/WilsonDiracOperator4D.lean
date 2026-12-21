/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.WilsonDiracAlgebra4D
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# 4D Gauged Wilson Dirac Operator: Sharp Hopping Bound, Neumann Series, Positivity & Doubler Removal

Builds on `WilsonDiracAlgebra4D` to establish the spectral, analytic, and dispersion properties
of the 4D gauged Wilson Dirac operator `D_W(U, κ) = 1 - κ H_W(U)`:

1. **Sharp Volume-Uniform, Gauge-Field-Uniform Hopping Bound:**
   Uses orthogonality of `P_±(μ)` and unitarity of `SU(N)` link matrices to prove `‖H_μ(U)‖_op ≤ 2`
   and `‖H_W(U)‖_op ≤ 8` uniformly in volume `L`, rank `N`, and gauge field `U`.
2. **Convergent Neumann Hopping Series & Strict Determinant Positivity (`|κ| < 1/8`):**
   Proves invertibility `IsUnit (D_W(U, κ))`, convergence of `D_W(U, κ)⁻¹ = ∑' n, (κ H_W(U))^n`,
   the uniform resolvent bound `‖D_W(U, κ)⁻¹‖_op ≤ 1 / (1 - 8|κ|)`, and strict positivity of both
   the single-flavor determinant `(det D_W(U, κ)).re > 0` and two-flavor weight
   `(det D_W(U, κ)).re ^ 2 > 0`.
3. **Exact Free Bloch Symbol & Wilson Fermion Doubler Removal:**
   Proves that `D_W(1, κ)` acts on bulk plane waves by `freeWilsonDirac κ p`, verifies its exact
   dispersion `D_W(p)ᴴ D_W(p) = [(1 - 2κ ∑ cos p_μ)² + 4κ² ∑ sin² p_μ] I₄`, and proves that at
   `κ = 1/8` the physical mode `p = 0` is massless while all 15 Brillouin-zone doublers have
   strictly positive mass `k/2 ≥ 1/2`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Sharp Uniform Hopping Bound `‖H_W(U)‖_op ≤ 8` -/

private lemma unitary_mulVec_norm_sq {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : star U * U = 1) (w : Fin N → ℂ) :
    ∑ a : Fin N, ‖(U *ᵥ w) a‖ ^ 2 = ∑ a : Fin N, ‖w a‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot]; congr 1
  rw [dotProduct_star_mulVec]
  change dotProduct (star w) ((star U * U) *ᵥ w) = _
  rw [hU, Matrix.one_mulVec]

/-- Sharp single-direction `L²` hopping bound `‖H_μ(U) v‖₂² ≤ 4 ‖v‖₂²`. -/
theorem wilsonHoppingDir_norm_sq_le {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) (μ : Fin 4) (v : FermionIdx L N → ℂ) :
    ∑ i : FermionIdx L N, ‖(wilsonHoppingDir U μ *ᵥ v) i‖ ^ 2 ≤
      4 * ∑ i : FermionIdx L N, ‖v i‖ ^ 2 := by
  let fwd : Site4D L → Fin 4 → Fin N → ℂ := fun x α a =>
    if h : (x μ).1 < L μ then ∑ b : Fin N, (U (mkLink4D x μ h)).1 a b * v (step4D x μ h, α, b) else 0
  let bwd : Site4D L → Fin 4 → Fin N → ℂ := fun x α a =>
    ∑ y : Site4D L, if h : (y μ).1 < L μ then
      if x = step4D y μ h then ∑ b : Fin N, (star (U (mkLink4D y μ h)).1) a b * v (y, α, b) else 0 else 0
  have hmulVec : ∀ x α a, (wilsonHoppingDir U μ *ᵥ v) (x, α, a) =
      2 * (wilsonProjMinus μ *ᵥ (fun β => fwd x β a)) α +
      2 * (wilsonProjPlus μ *ᵥ (fun β => bwd x β a)) α := fun x α a => by
    simp only [Matrix.mulVec, dotProduct, wilsonHoppingDir, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases h : (x μ).1 < L μ
      · rw [Finset.sum_eq_single (step4D x μ h)]
        · simp only [h, ↓reduceDIte, ↓reduceIte, wilsonProjMinus, Matrix.smul_apply, smul_eq_mul, fwd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          change ∑ b : Fin N, ((1 - γE μ) α β * (U (mkLink4D x μ h)).1 a b) * v (step4D x μ h, β, b) =
            ∑ b : Fin N, 2 * ((1 / 2) * ((1 - γE μ) α β) * ((U (mkLink4D x μ h)).1 a b * v (step4D x μ h, β, b)))
          exact Finset.sum_congr rfl fun b _ => by ring
        · intro y _ hy; simp [h, hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [h, fwd]
    · simp only [wilsonProjPlus, Matrix.smul_apply, smul_eq_mul, bwd, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
      change ∑ y : Site4D L, ∑ b : Fin N, (if h : (y μ).1 < L μ then if x = step4D y μ h then
            ((1 + γE μ) α β * (star (U (mkLink4D y μ h)).1) a b) else 0 else 0) * v (y, β, b) =
          ∑ y : Site4D L, 2 * ((1 / 2) * ((1 + γE μ) α β) * if h : (y μ).1 < L μ then
            if x = step4D y μ h then ∑ b : Fin N, (star (U (mkLink4D y μ h)).1) a b * v (y, β, b) else 0 else 0)
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (y μ).1 < L μ
      · by_cases hx : x = step4D y μ h
        · simp only [h, ↓reduceDIte, hx, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        · simp [h, hx]
      · simp [h]
  have horth : ∀ x a, (∑ α : Fin 4, ‖(wilsonHoppingDir U μ *ᵥ v) (x, α, a)‖ ^ 2) =
      4 * (∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => fwd x β a)) α‖ ^ 2) +
      4 * (∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => bwd x β a)) α‖ ^ 2) := fun x a => by
    let pM : Fin 4 → ℂ := wilsonProjMinus μ *ᵥ (fun β => fwd x β a)
    let pP : Fin 4 → ℂ := wilsonProjPlus μ *ᵥ (fun β => bwd x β a)
    rw [show (∑ α : Fin 4, ‖(wilsonHoppingDir U μ *ᵥ v) (x, α, a)‖ ^ 2) =
        ∑ α : Fin 4, ‖2 * pM α + 2 * pP α‖ ^ 2 from Finset.sum_congr rfl fun α _ => by rw [hmulVec]]
    rw [sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot]
    have hcr : dotProduct (star pM) pP = 0 := by
      dsimp only [pM, pP]
      rw [dotProduct_star_mulVec, wilsonProjMinus_conjTranspose, wilsonProjMinus_mul_plus]; simp
    have hcr' : dotProduct (star pP) pM = 0 := by
      have h := congrArg star hcr
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, star_zero] at h
      rw [← h]; exact Finset.sum_congr rfl fun α _ => mul_comm _ _
    have hexp : dotProduct (star fun α => 2 * pM α + 2 * pP α) (fun α => 2 * pM α + 2 * pP α) =
        4 * dotProduct (star pM) pM + 4 * dotProduct (star pP) pP := by
      calc _ = 4 * dotProduct (star pM) pM + 4 * dotProduct (star pM) pP +
              4 * dotProduct (star pP) pM + 4 * dotProduct (star pP) pP := by
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun α _ => by simp only [star_add, star_mul', star_ofNat]; ring
        _ = _ := by rw [hcr, hcr']; ring
    rw [hexp, Complex.add_re]; simp; rfl
  have hstep_inj : ∀ {x₁ x₂ : Site4D L} (h₁ : (x₁ μ).1 < L μ) (h₂ : (x₂ μ).1 < L μ),
      step4D x₁ μ h₁ = step4D x₂ μ h₂ → x₁ = x₂ := fun h₁ h₂ heq => by
    funext ρ; by_cases hρ : ρ = μ
    · subst hρ; have h := congrArg Fin.val (congrFun heq ρ); simp only [step4D_apply_self] at h; exact Fin.ext (by omega)
    · simpa [step4D_apply_ne _ _ hρ] using congrFun heq ρ
  have hfwd_bound : (∑ x : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => fwd x β a)) α‖ ^ 2) ≤
      ∑ y : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => v (y, β, a))) α‖ ^ 2 := by
    have hsite : ∀ x : Site4D L, (∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => fwd x β a)) α‖ ^ 2) =
        ∑ y : Site4D L, if h : (x μ).1 < L μ then if y = step4D x μ h then
          ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => v (y, β, a))) α‖ ^ 2 else 0 else 0 := fun x => by
      by_cases h : (x μ).1 < L μ
      · rw [Finset.sum_eq_single (step4D x μ h)]
        · simp only [h, ↓reduceDIte, ↓reduceIte]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hcomm : ∀ a, (wilsonProjMinus μ *ᵥ (fun β => fwd x β a)) α =
              ((U (mkLink4D x μ h)).1 *ᵥ (fun b => (wilsonProjMinus μ *ᵥ (fun β => v (step4D x μ h, β, b))) α)) a := fun a => by
            simp only [Matrix.mulVec, dotProduct, fwd, h, ↓reduceDIte, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => by ring
          simp_rw [hcomm]; exact unitary_mulVec_norm_sq (U (mkLink4D x μ h)).1 (U (mkLink4D x μ h)).2.1.1 _
        · intro y _ hy; simp [h, hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun α _ => by simp [fwd, h, Matrix.mulVec, dotProduct]
    simp_rw [hsite]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hex : ∃ x : Site4D L, ∃ h : (x μ).1 < L μ, y = step4D x μ h
    · rcases hex with ⟨x₀, hx₀, rfl⟩
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀]
      · intro x _ hne; by_cases hx : (x μ).1 < L μ
        · simp only [hx, ↓reduceDIte]; rw [if_neg fun heq => hne (hstep_inj hx₀ hx heq).symm]
        · simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · push Not at hex
      rw [Finset.sum_eq_zero fun x _ => by by_cases h : (x μ).1 < L μ <;> simp [h, hex x]]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbwd_bound : (∑ x : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => bwd x β a)) α‖ ^ 2) ≤
      ∑ y : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => v (y, β, a))) α‖ ^ 2 := by
    have hsite : ∀ x : Site4D L, (∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => bwd x β a)) α‖ ^ 2) =
        ∑ y : Site4D L, if h : (y μ).1 < L μ then if x = step4D y μ h then
          ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => v (y, β, a))) α‖ ^ 2 else 0 else 0 := fun x => by
      by_cases hex : ∃ y : Site4D L, ∃ h : (y μ).1 < L μ, x = step4D y μ h
      · rcases hex with ⟨y₀, hy₀, rfl⟩
        rw [Finset.sum_eq_single y₀]
        · simp only [hy₀, ↓reduceDIte, ↓reduceIte]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hcomm : ∀ a, (wilsonProjPlus μ *ᵥ (fun β => bwd (step4D y₀ μ hy₀) β a)) α =
              ((star (U (mkLink4D y₀ μ hy₀)).1) *ᵥ (fun b => (wilsonProjPlus μ *ᵥ (fun β => v (y₀, β, b))) α)) a := fun a => by
            have hb : ∀ β, bwd (step4D y₀ μ hy₀) β a = ∑ b : Fin N, (star (U (mkLink4D y₀ μ hy₀)).1) a b * v (y₀, β, b) := fun β => by
              simp only [bwd]; rw [Finset.sum_eq_single y₀]
              · simp [hy₀]
              · intro y _ hne; by_cases hy : (y μ).1 < L μ
                · simp only [hy, ↓reduceDIte]; rw [if_neg fun heq => hne (hstep_inj hy₀ hy heq).symm]
                · simp [hy]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            simp only [Matrix.mulVec, dotProduct, hb, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => by ring
          simp_rw [hcomm]
          exact unitary_mulVec_norm_sq _ (by rw [star_star]; exact (U (mkLink4D y₀ μ hy₀)).2.1.2) _
        · intro y _ hne; by_cases hy : (y μ).1 < L μ
          · simp only [hy, ↓reduceDIte]; rw [if_neg fun heq => hne (hstep_inj hy₀ hy heq).symm]
          · simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · push Not at hex
        have hb0 : ∀ β a, bwd x β a = 0 := fun β a => Finset.sum_eq_zero fun y _ => by by_cases hy : (y μ).1 < L μ <;> simp [hy, hex y]
        rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun α _ => by simp [hb0, Matrix.mulVec, dotProduct]]
        symm; exact Finset.sum_eq_zero fun y _ => by by_cases hy : (y μ).1 < L μ <;> simp [hy, hex y]
    simp_rw [hsite]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : (y μ).1 < L μ
    · rw [Finset.sum_eq_single (step4D y μ hy)]
      · simp [hy]
      · intro x _ hx; simp [hy, hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hy, ↓reduceDIte, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLHS : (∑ i : FermionIdx L N, ‖(wilsonHoppingDir U μ *ᵥ v) i‖ ^ 2) =
      4 * (∑ x : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => fwd x β a)) α‖ ^ 2) +
      4 * (∑ x : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => bwd x β a)) α‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    trans ∑ x : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonHoppingDir U μ *ᵥ v) (x, α, a)‖ ^ 2
    · exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
    · simp_rw [horth, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hRHS : (∑ i : FermionIdx L N, ‖v i‖ ^ 2) =
      (∑ y : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ (fun β => v (y, β, a))) α‖ ^ 2) +
      (∑ y : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ (fun β => v (y, β, a))) α‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    trans ∑ y : Site4D L, ∑ a : Fin N, ∑ α : Fin 4, ‖v (y, α, a)‖ ^ 2
    · exact Finset.sum_congr rfl fun y _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
    · simp_rw [← wilsonProj_norm_sq_add μ (fun β => v (_, β, _)), Finset.sum_add_distrib]; ring
  linarith

/-- Sharp single-direction operator-norm bound `‖H_μ(U)‖_op ≤ 2`. -/
theorem wilsonHoppingDir_opNorm_le_two {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (μ : Fin 4) :
    ‖matOp (wilsonHoppingDir U μ)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hsq : ‖matOp (wilsonHoppingDir U μ) v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have h := wilsonHoppingDir_norm_sq_le U μ v.ofLp
    rw [EuclideanSpace.norm_sq_eq, show (2 * ‖v‖) ^ 2 = 4 * ‖v‖ ^ 2 by ring, EuclideanSpace.norm_sq_eq]
    simpa [matOp_apply] using h
  nlinarith [norm_nonneg (matOp (wilsonHoppingDir U μ) v), norm_nonneg v]

/-- **Sharp Volume-Uniform, Gauge-Field-Uniform Hopping Bound** `‖H_W(U)‖_op ≤ 8`. -/
theorem wilsonHopping_opNorm_le_eight {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) :
    ‖matOp (wilsonHopping U)‖ ≤ 8 := by
  rw [wilsonHopping, matOp_sum]
  calc ‖∑ μ : Fin 4, matOp (wilsonHoppingDir U μ)‖
      ≤ ∑ μ : Fin 4, ‖matOp (wilsonHoppingDir U μ)‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun μ _ => wilsonHoppingDir_opNorm_le_two U μ
    _ = 8 := by norm_num

theorem kappa_wilsonHopping_opNorm_le {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    ‖(κ : ℂ) • matOp (wilsonHopping U)‖ ≤ 8 * |κ| := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [wilsonHopping_opNorm_le_eight U, abs_nonneg κ]

/-! ### 2. Invertibility, Convergent Neumann Hopping Series & Strict Determinant Positivity -/

/-- Unconditional invertibility of `D_W(U, κ)` for all `|κ| < 1/8`. -/
theorem wilsonDirac_isUnit_of_abs_lt {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) : IsUnit (wilsonDirac U κ) := by
  have hdet : (wilsonDirac U κ).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let ve : EuclideanSpace ℂ (FermionIdx L N) := WithLp.toLp 2 v
    have hve0 : ve ≠ 0 := fun h => hv0 (by simpa [ve] using congrArg WithLp.ofLp h)
    have hfix : ((κ : ℂ) • matOp (wilsonHopping U)) ve = ve := by
      ext i; have hi := congrFun hvker i
      simp only [wilsonDirac, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at hi
      simpa [matOp_apply, ve] using hi.symm
    have hnorm : ‖ve‖ ≤ (8 * |κ|) * ‖ve‖ := by
      calc ‖ve‖ = ‖((κ : ℂ) • matOp (wilsonHopping U)) ve‖ := by rw [hfix]
        _ ≤ ‖(κ : ℂ) • matOp (wilsonHopping U)‖ * ‖ve‖ := ContinuousLinearMap.le_opNorm _ ve
        _ ≤ (8 * |κ|) * ‖ve‖ := mul_le_mul_of_nonneg_right (kappa_wilsonHopping_opNorm_le U κ) (norm_nonneg ve)
    nlinarith [norm_pos_iff.mpr hve0]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

private lemma clm_pow_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖T‖ ^ n
  | 0 => by
      simpa only [pow_zero] using
        (ContinuousLinearMap.opNorm_le_bound (1 : E →L[ℂ] E) zero_le_one fun v => by simp)
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (clm_pow_norm_le T n) le_rfl (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))

private lemma hasSum_neumann_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T S : E →L[ℂ] E) (hT : ‖T‖ < 1) (hST : S * (1 - T) = 1) :
    HasSum (fun n : ℕ => T ^ n) S := by
  have hgeom : Summable (fun n : ℕ => ‖T‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg _) hT
  have hsum : Summable (fun n : ℕ => T ^ n) :=
    Summable.of_norm_bounded (g := fun n => ‖T‖ ^ n) hgeom (clm_pow_norm_le T)
  have htele : (1 - T) * (∑' n : ℕ, T ^ n) = 1 := by
    have hmul : HasSum (fun n : ℕ => (1 - T) * T ^ n) ((1 - T) * ∑' n : ℕ, T ^ n) :=
      hsum.hasSum.mul_left (1 - T)
    have htend : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - T) * T ^ n)
        Filter.atTop (nhds 1) := by
      have htel : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 - T) * T ^ n) = 1 - T ^ N := fun N => by
        induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, sub_mul, one_mul, ← pow_succ']; abel
      simp_rw [htel]
      have h0 : Filter.Tendsto (fun N : ℕ => T ^ N) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _) (clm_pow_norm_le T)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hT)
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique hmul.tendsto_sum_nat htend
  have hS : ∑' n : ℕ, T ^ n = S := by
    calc ∑' n : ℕ, T ^ n = S * ((1 - T) * ∑' n : ℕ, T ^ n) := by rw [← mul_assoc, hST, one_mul]
      _ = S := by rw [htele, mul_one]
  exact hS ▸ hsum.hasSum

/-- **Convergent Neumann Hopping Series** `D_W(U, κ)⁻¹ = ∑' n, (κ H_W(U))^n` for `|κ| < 1/8`. -/
theorem wilsonDirac_inv_hasSum {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    HasSum (fun n : ℕ => ((κ : ℂ) • matOp (wilsonHopping U)) ^ n) (matOp (wilsonDirac U κ)⁻¹) := by
  refine hasSum_neumann_clm _ _ (lt_of_le_of_lt (kappa_wilsonHopping_opNorm_le U κ) (by linarith)) ?_
  rw [← matOp_one, ← matOp_smul, ← matOp_sub, ← wilsonDirac, ← matOp_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ)),
    matOp_one]

/-- **Uniform Resolvent Bound** `‖D_W(U, κ)⁻¹‖_op ≤ 1 / (1 - 8|κ|)` for all `|κ| < 1/8`. -/
theorem wilsonDirac_inv_opNorm_le {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    ‖matOp (wilsonDirac U κ)⁻¹‖ ≤ 1 / (1 - 8 * |κ|) := by
  set T := (κ : ℂ) • matOp (wilsonHopping U)
  have hsum := wilsonDirac_inv_hasSum U hκ
  have hgeom : HasSum (fun n : ℕ => (8 * |κ|) ^ n) (1 - 8 * |κ|)⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by linarith)
  have hle : ∀ n : ℕ, ‖T ^ n‖ ≤ (8 * |κ|) ^ n := fun n =>
    (clm_pow_norm_le T n).trans (pow_le_pow_left₀ (norm_nonneg _) (kappa_wilsonHopping_opNorm_le U κ) n)
  have hnorm_sum : ‖matOp (wilsonDirac U κ)⁻¹‖ ≤ ∑' n : ℕ, ‖T ^ n‖ := by
    rw [← hsum.tsum_eq]
    exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom.summable)
  have htsum_le : (∑' n : ℕ, ‖T ^ n‖) ≤ (1 - 8 * |κ|)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom.summable) hgeom.summable
  simpa [one_div] using hnorm_sum.trans htsum_le

theorem continuous_wilsonDirac_det_re {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) :
    Continuous (fun κ : ℝ => (wilsonDirac U κ).det.re) := by
  have hentry : ∀ i j, Continuous (fun κ : ℝ => wilsonDirac U κ i j) := fun i j => by
    simp only [wilsonDirac, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hdet : Continuous (fun κ : ℝ => (wilsonDirac U κ).det) := by
    simp_rw [Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.smul
      (continuous_finsetProd _ fun i _ => hentry (σ i) i)
  exact Complex.continuous_re.comp hdet

/-- **Strict Positivity of the Single-Flavor Wilson Determinant** `0 < (det D_W(U, κ)).re`
for all `|κ| < 1/8` and all `SU(N)` gauge configurations `U`. -/
theorem wilsonDirac_det_re_pos {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) : 0 < (wilsonDirac U κ).det.re := by
  have hne : ∀ t : ℝ, |t| < 1 / 8 → (wilsonDirac U t).det.re ≠ 0 := fun t ht h0 => by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U ht)
    exact isUnit_iff_ne_zero.mp hu (by rw [wilsonDirac_det_eq_ofReal, h0]; simp)
  have h0 : (wilsonDirac U 0).det.re = 1 := by simp [wilsonDirac]
  by_contra hle; push Not at hle
  have hlt : (wilsonDirac U κ).det.re < 0 := lt_of_le_of_ne hle (hne κ hκ)
  by_cases hκ0 : 0 ≤ κ
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hκ0 (continuous_wilsonDirac_det_re U).continuousOn
      ⟨hlt.le, by linarith⟩
    exact hne t (by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 (by rwa [abs_of_nonneg hκ0] at hκ)) hft
  · push Not at hκ0
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hκ0.le (continuous_wilsonDirac_det_re U).continuousOn
      ⟨hlt.le, by linarith⟩
    have hκ' : -κ < 1 / 8 := by rwa [abs_of_neg hκ0] at hκ
    exact hne t (by rw [abs_of_nonpos ht.2]; linarith [ht.1]) hft

/-- **Strict Positivity of the Two-Flavor (`N_f = 2`) Determinant** `0 < (det D_W(U, κ)).re ^ 2`. -/
theorem wilsonDirac_two_flavor_det_pos {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) : 0 < (wilsonDirac U κ).det.re ^ 2 :=
  sq_pos_of_pos (wilsonDirac_det_re_pos U hκ)

/-! ### 3. Exact Free-Field Bloch Symbol & Wilson Fermion Doubler Removal -/

/-- Momentum-space free Wilson Dirac matrix `D_W(p) = (1 - 2κ ∑ cos p_μ) I₄ + 2 i κ ∑ sin(p_μ) γE μ`. -/
def freeWilsonDirac (κ : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 - 2 * κ * ∑ μ : Fin 4, Real.cos (p μ) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    ∑ μ : Fin 4, (((2 * κ * Real.sin (p μ) : ℝ) : ℂ) * Complex.I) • γE μ

/-- Exact free Wilson dispersion `D_W(p)ᴴ D_W(p) = [(1 - 2κ ∑ cos p_μ)² + 4κ² ∑ sin² p_μ] I₄`. -/
theorem freeWilsonDirac_conjTranspose_mul (κ : ℝ) (p : Fin 4 → ℝ) :
    (freeWilsonDirac κ p)ᴴ * freeWilsonDirac κ p =
      ((((1 - 2 * κ * ∑ μ : Fin 4, Real.cos (p μ)) ^ 2 +
        4 * κ ^ 2 * ∑ μ : Fin 4, Real.sin (p μ) ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  set m : ℂ := ((1 - 2 * κ * ∑ μ : Fin 4, Real.cos (p μ) : ℝ) : ℂ)
  set s : Fin 4 → ℂ := fun μ => ((2 * κ * Real.sin (p μ) : ℝ) : ℂ)
  set S : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ : Fin 4, (s μ * Complex.I) • γE μ
  have hmstar : star m = m := Complex.conj_ofReal _
  have hsstar : ∀ μ, star (s μ * Complex.I) = -(s μ * Complex.I) := fun μ => by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  have hH : (freeWilsonDirac κ p)ᴴ = m • 1 - S := by
    change (m • (1 : Matrix (Fin 4) (Fin 4) ℂ) + S)ᴴ = m • 1 - S
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hmstar, sub_eq_add_neg]
    congr 1
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, γE_conjTranspose, hsstar,
      neg_smul, Finset.sum_neg_distrib]
  have hsq : S * S = (-(∑ μ : Fin 4, (s μ) ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hexp : S * S = ∑ μ : Fin 4, ∑ ν : Fin 4, (s μ * Complex.I * (s ν * Complex.I)) • (γE μ * γE ν) := by
      simp only [S, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hexp]
    have hsym : (∑ μ : Fin 4, ∑ ν : Fin 4, (s μ * Complex.I * (s ν * Complex.I)) • (γE μ * γE ν)) =
        (1 / 2 : ℂ) • ∑ μ : Fin 4, ∑ ν : Fin 4,
          (s μ * Complex.I * (s ν * Complex.I)) • (γE μ * γE ν + γE ν * γE μ) := by
      have hswap : (∑ μ : Fin 4, ∑ ν : Fin 4, (s μ * Complex.I * (s ν * Complex.I)) • (γE ν * γE μ)) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (s μ * Complex.I * (s ν * Complex.I)) • (γE μ * γE ν) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by congr 1; ring
      simp_rw [smul_add, Finset.sum_add_distrib, hswap]; ext i j; simp; ring
    rw [hsym]; simp_rw [γE_clifford]
    have hdiag : (∑ μ : Fin 4, ∑ ν : Fin 4, (s μ * Complex.I * (s ν * Complex.I)) •
        (if μ = ν then (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0)) =
        ∑ μ : Fin 4, (-(2 : ℂ) * (s μ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_eq_single μ]
      · simp only [↓reduceIte, smul_smul]; congr 1
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (2 * s μ * s μ) * hI
      · intro ν _ hν; simp [Ne.symm hν]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, ← Finset.sum_smul, smul_smul]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
  have hD : freeWilsonDirac κ p = m • 1 + S := rfl
  rw [hH, hD, sub_mul, mul_add, mul_add]
  have h1 : (m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (m • 1) = (m ^ 2) • 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  have h2 : (m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * S = m • S := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h3 : S * (m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = m • S := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h1, h2, h3, hsq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    m, s, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_ofNat]
  have hs4 : ∑ μ : Fin 4, (2 * (κ : ℂ) * ((Real.sin (p μ) : ℝ) : ℂ)) ^ 2 =
      4 * (κ : ℂ) ^ 2 * ∑ μ : Fin 4, ((Real.sin (p μ) : ℝ) : ℂ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
  rw [hs4]; ring

/-- Exact bulk plane-wave eigenvalue theorem for `D_W(1, κ)` at interior sites `x`. -/
theorem wilsonDirac_trivial_planeWave_bulk {N : ℕ} {L : Fin 4 → ℕ}
    (κ : ℝ) (p : Fin 4 → ℝ) (u : Fin 4 → ℂ) (c : Fin N → ℂ)
    (x : Site4D L) (hx_pos : ∀ μ : Fin 4, 0 < (x μ).1) (hx_lt : ∀ μ : Fin 4, (x μ).1 < L μ)
    (α : Fin 4) (a : Fin N) :
    let ψ : FermionIdx L N → ℂ := fun ⟨y, β, b⟩ =>
      Complex.exp (Complex.I * ∑ ρ : Fin 4, ((p ρ * (y ρ).1 : ℝ) : ℂ)) * u β * c b
    (wilsonDirac (fun _ : SU2Link4D L => (1 : CompactSU N)) κ *ᵥ ψ) (x, α, a) =
      Complex.exp (Complex.I * ∑ ρ : Fin 4, ((p ρ * (x ρ).1 : ℝ) : ℂ)) *
        (freeWilsonDirac κ p *ᵥ u) α * c a := by
  set phase : Site4D L → ℂ := fun y => Complex.exp (Complex.I * ∑ ρ : Fin 4, ((p ρ * (y ρ).1 : ℝ) : ℂ))
  let ψ : FermionIdx L N → ℂ := fun ⟨y, β, b⟩ => phase y * u β * c b
  change (wilsonDirac (fun _ : SU2Link4D L => (1 : CompactSU N)) κ *ᵥ ψ) (x, α, a) =
    phase x * (freeWilsonDirac κ p *ᵥ u) α * c a
  have hphase_step : ∀ (y : Site4D L) (μ : Fin 4) (hy : (y μ).1 < L μ),
      phase (step4D y μ hy) = phase y * Complex.exp (Complex.I * (p μ : ℂ)) := fun y μ hy => by
    simp only [phase, ← Complex.exp_add]; congr 1; rw [← mul_add]; congr 1
    have hterm : ∀ ρ : Fin 4, ((p ρ * (step4D y μ hy ρ).1 : ℝ) : ℂ) =
        ((p ρ * (y ρ).1 : ℝ) : ℂ) + if ρ = μ then (p μ : ℂ) else 0 := fun ρ => by
      by_cases hρ : ρ = μ
      · subst hρ; simp [step4D_apply_self]; ring
      · simp [step4D_apply_ne _ _ hρ, hρ]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hHdir : ∀ μ : Fin 4,
      (wilsonHoppingDir (fun _ : SU2Link4D L => (1 : CompactSU N)) μ *ᵥ ψ) (x, α, a) =
        phase x * (((((2 * Real.cos (p μ) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (((2 * Real.sin (p μ) : ℝ) : ℂ) * Complex.I) • γE μ) *ᵥ u) α) * c a := fun μ => by
    let xback : Site4D L := Function.update x μ ⟨(x μ).1 - 1, by have := (x μ).2; omega⟩
    have hxback_lt : (xback μ).1 < L μ := by
      have := hx_pos μ; have := hx_lt μ; simp only [xback, Function.update_self]; omega
    have hstep_back : step4D xback μ hxback_lt = x := by
      funext ρ; by_cases hρ : ρ = μ
      · subst hρ; apply Fin.ext; simp only [step4D_apply_self, xback, Function.update_self]; have := hx_pos ρ; omega
      · simp [step4D_apply_ne _ _ hρ, xback, Function.update_of_ne hρ]
    have hphase_back : phase xback = phase x * Complex.exp (-(Complex.I * (p μ : ℂ))) := by
      have h := hphase_step xback μ hxback_lt; rw [hstep_back] at h
      calc phase xback = phase xback * Complex.exp (Complex.I * (p μ : ℂ)) * Complex.exp (-(Complex.I * (p μ : ℂ))) := by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = phase x * Complex.exp (-(Complex.I * (p μ : ℂ))) := by rw [← h]
    have hstep_uniq : ∀ (y : Site4D L) (hy : (y μ).1 < L μ), x = step4D y μ hy → y = xback := fun y hy heq => by
      funext ρ; by_cases hρ : ρ = μ
      · subst hρ; apply Fin.ext; have h := congrArg Fin.val (congrFun heq ρ)
        simp only [step4D_apply_self] at h; simp only [xback, Function.update_self]; omega
      · simpa [step4D_apply_ne _ _ hρ, xback, Function.update_of_ne hρ] using (congrFun heq ρ).symm
    simp only [Matrix.mulVec, dotProduct, wilsonHoppingDir, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib]
    have hfwd : (∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N,
        (if h : (x μ).1 < L μ then if y = step4D x μ h then ((1 - γE μ) α β * (1 : Matrix (Fin N) (Fin N) ℂ) a b) else 0 else 0) * ψ (y, β, b)) =
        phase x * Complex.exp (Complex.I * (p μ : ℂ)) * ((1 - γE μ) *ᵥ u) α * c a := by
      rw [Finset.sum_eq_single (step4D x μ (hx_lt μ))]
      · simp only [hx_lt μ, ↓reduceDIte, ↓reduceIte, Matrix.one_apply, ψ, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, hphase_step x μ (hx_lt μ)]; ring
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro y _ hy; simp [hx_lt μ, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbwd : (∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N,
        (if h : (y μ).1 < L μ then if x = step4D y μ h then ((1 + γE μ) α β * (star (1 : Matrix (Fin N) (Fin N) ℂ)) a b) else 0 else 0) * ψ (y, β, b)) =
        phase x * Complex.exp (-(Complex.I * (p μ : ℂ))) * ((1 + γE μ) *ᵥ u) α * c a := by
      rw [Finset.sum_eq_single xback]
      · simp only [hxback_lt, ↓reduceDIte, hstep_back, ↓reduceIte, star_one, Matrix.one_apply, ψ,
          Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, hphase_back]; ring
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro y _ hne; by_cases hy : (y μ).1 < L μ
        · simp only [hy, ↓reduceDIte]
          have hneq : x ≠ step4D y μ hy := fun heq => hne (hstep_uniq y hy heq)
          simp [hneq]
        · simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ y, ∑ β, ∑ b, (if h : (x μ).1 < L μ then if y = step4D x μ h then ((1 - γE μ) α β * (1 : Matrix (Fin N) (Fin N) ℂ) a b) else 0 else 0) * ψ (y, β, b)) +
      (∑ y, ∑ β, ∑ b, (if h : (y μ).1 < L μ then if x = step4D y μ h then ((1 + γE μ) α β * (star (1 : Matrix (Fin N) (Fin N) ℂ)) a b) else 0 else 0) * ψ (y, β, b)) = _
    rw [hfwd, hbwd]
    have hcos : Complex.exp (Complex.I * (p μ : ℂ)) + Complex.exp (-(Complex.I * (p μ : ℂ))) =
        ((2 * Real.cos (p μ) : ℝ) : ℂ) := by
      rw [show Complex.I * (p μ : ℂ) = (p μ : ℂ) * Complex.I by ring,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, neg_mul]; ring
    have hsin : Complex.exp (Complex.I * (p μ : ℂ)) - Complex.exp (-(Complex.I * (p μ : ℂ))) =
        ((2 * Real.sin (p μ) : ℝ) : ℂ) * Complex.I := by
      rw [show Complex.I * (p μ : ℂ) = (p μ : ℂ) * Complex.I by ring,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin, neg_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Complex.exp (↑(p μ) * Complex.I) - Complex.exp (-(↑(p μ) * Complex.I))) * hI
    have hrhs : ((((2 * Real.cos (p μ) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (((2 * Real.sin (p μ) : ℝ) : ℂ) * Complex.I) • γE μ) *ᵥ u) α =
        ((2 * Real.cos (p μ) : ℝ) : ℂ) * u α - (((2 * Real.sin (p μ) : ℝ) : ℂ) * Complex.I) * (γE μ *ᵥ u) α := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hlhs1 : ((1 - γE μ) *ᵥ u) α = u α - (γE μ *ᵥ u) α := by simp [Matrix.sub_mulVec]
    have hlhs2 : ((1 + γE μ) *ᵥ u) α = u α + (γE μ *ᵥ u) α := by simp [Matrix.add_mulVec]
    change phase x * Complex.exp (Complex.I * ↑(p μ)) * ((1 - γE μ) *ᵥ u) α * c a +
        phase x * Complex.exp (-(Complex.I * ↑(p μ))) * ((1 + γE μ) *ᵥ u) α * c a =
      phase x * ((((2 * Real.cos (p μ) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (((2 * Real.sin (p μ) : ℝ) : ℂ) * Complex.I) • γE μ) *ᵥ u) α * c a
    rw [hlhs1, hlhs2, hrhs]
    linear_combination phase x * u α * c a * hcos - phase x * (γE μ *ᵥ u) α * c a * hsin
  simp only [wilsonDirac, wilsonHopping, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.sum_mulVec, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp_rw [hHdir]
  simp only [freeWilsonDirac, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, ψ, mul_sub, sub_mul, mul_add, add_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  have hA : (∑ i : Fin 4, ↑κ * (phase x * (2 * ↑(Real.cos (p i)) * u α) * c a)) =
      ∑ i : Fin 4, phase x * (2 * ↑κ * ↑(Real.cos (p i)) * u α) * c a :=
    Finset.sum_congr rfl fun i _ => by ring
  have hB : (∑ i : Fin 4, ↑κ * (phase x * (2 * ↑(Real.sin (p i)) * Complex.I * (γE i *ᵥ u) α) * c a)) =
      ∑ i : Fin 4, phase x * (2 * ↑κ * ↑(Real.sin (p i)) * Complex.I * (γE i *ᵥ u) α) * c a :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hA, hB]; ring

/-- The 16 corners of the 4D Brillouin zone `p ∈ {0, π}⁴`. -/
def brillouinCorner (c : Fin 4 → Bool) : Fin 4 → ℝ := fun μ => if c μ then Real.pi else 0

/-- Number of `π` momentum components at a Brillouin-zone corner (`0 ≤ k ≤ 4`). -/
def brillouinCornerWeight (c : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter (fun μ : Fin 4 => c μ = true)).card

/-- **Wilson Fermion Doubler-Removal Theorem (`κ = 1/8`):**
At `κ = 1/8`, the physical corner `p = 0` is massless while all 15 doubler corners have
strictly positive mass `k/2 ≥ 1/2 > 0` and invertible Dirac matrix. -/
theorem wilson_doubler_removal_at_critical_kappa (c : Fin 4 → Bool) :
    freeWilsonDirac (1 / 8) (brillouinCorner c) =
      (((brillouinCornerWeight c : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (c = (fun _ => false) → freeWilsonDirac (1 / 8) (brillouinCorner c) = 0) ∧
    (c ≠ (fun _ => false) →
      (1 / 2 : ℝ) ≤ (brillouinCornerWeight c : ℝ) / 2 ∧
      IsUnit (freeWilsonDirac (1 / 8) (brillouinCorner c))) := by
  have hsin : ∀ μ : Fin 4, Real.sin (brillouinCorner c μ) = 0 := fun μ => by
    unfold brillouinCorner; cases c μ <;> simp
  have hcos : ∑ μ : Fin 4, Real.cos (brillouinCorner c μ) = 4 - 2 * (brillouinCornerWeight c : ℝ) := by
    have hterm : ∀ μ : Fin 4, Real.cos (brillouinCorner c μ) =
        1 - if c μ = true then (2 : ℝ) else 0 := fun μ => by
      unfold brillouinCorner; cases c μ <;> simp; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    unfold brillouinCornerWeight; norm_num; ring
  have heq : freeWilsonDirac (1 / 8) (brillouinCorner c) =
      (((brillouinCornerWeight c : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simp only [freeWilsonDirac, hsin, mul_zero, Complex.ofReal_zero, zero_mul, zero_smul,
      Finset.sum_const_zero, add_zero, hcos]; congr 2; ring
  refine ⟨heq, fun hc0 => ?_, fun hcne => ?_⟩
  · subst hc0; have hw0 : brillouinCornerWeight (fun _ => false) = 0 := by decide
    rw [heq, hw0]; simp
  · have hwpos : 1 ≤ brillouinCornerWeight c := by
      have hex : ∃ μ : Fin 4, c μ = true := by
        by_contra h; push Not at h; exact hcne (funext fun μ => Bool.eq_false_iff.mpr (h μ))
      rcases hex with ⟨μ, hμ⟩
      exact Finset.card_pos.mpr ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ⟩⟩
    have hge : (1 / 2 : ℝ) ≤ (brillouinCornerWeight c : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (brillouinCornerWeight c : ℝ) := by exact_mod_cast hwpos
      linarith
    refine ⟨hge, ?_⟩; rw [heq]
    have hne0 : ((((brillouinCornerWeight c : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (show (brillouinCornerWeight c : ℝ) / 2 ≠ 0 by linarith)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero 4 hne0))

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
