/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingZeroTerm

/-!
# One-Step (`|Γ| = 1`) Graph Bound for Observable-Bulk Derivatives

Establishes the exact coordinate derivatives of `sqActionHD` and `(smearedField f)^(q+1)`
and proves the `(M, Λ₀)`-uniform single-edge observable-bulk graph bound
`abs_oneStep_obs_graph_le`, bounding
`|∑_{x ∈ Δ₀, y ∈ Δ} G(x, y) ∫ A * ∂_x(Φ^{q+1}) * ∂_y V_Δ ∂μ_C|`
by `B * oneStepObsConst q Mf * exp (-(m / 8) * gridDist Δ₀ Δ)` for any smooth
polynomial `A` with `∫ A² ∂μ_C ≤ B²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Exact Coordinate Derivatives of `sqActionHD` and `(smearedField f)^(q + 1)` -/

theorem coordDeriv_sqActionHD (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ)
    {y : ↥(unionUnitSquares M Λ₀)} (hy : sqOf M y.1 = Δ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv y (sqActionHD M m Λ₀ Δ) φ =
      ((M : ℝ)⁻¹) ^ 2 * wick4Deriv 1 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ y) := by
  unfold sqActionHD
  have hd_sum : DifferentiableAt ℝ
      (fun ψ : ↥(unionUnitSquares M Λ₀) → ℝ =>
        ∑ x, if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x) else 0) φ :=
    DifferentiableAt.fun_sum fun x _ => by
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]; exact differentiableAt_wick4Deriv_eval 0 _ x φ
      · simp_rw [if_neg hx]; exact differentiableAt_const 0
  rw [coordDeriv_const_mul hd_sum]
  rw [coordDeriv_finsetSum Finset.univ
    (F := fun (x : ↥(unionUnitSquares M Λ₀)) ψ =>
      if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x) else 0)
    (fun x _ => by
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]; exact differentiableAt_wick4Deriv_eval 0 _ x φ
      · simp_rw [if_neg hx]; exact differentiableAt_const 0)]
  congr 1
  rw [Finset.sum_eq_single y]
  · simp_rw [if_pos hy]
    change coordDeriv y (fun ψ => wick4Deriv 0 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ y)) φ = _
    rw [coordDeriv_wick4Deriv_eval, if_pos rfl]
  · intro x _ hne
    by_cases hx : sqOf M x.1 = Δ
    · simp_rw [if_pos hx]
      change coordDeriv y (fun ψ => wick4Deriv 0 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x)) φ = 0
      rw [coordDeriv_wick4Deriv_eval, if_neg (Ne.symm hne)]
    · simp_rw [if_neg hx, coordDeriv_const]
  · intro h; exact absurd (Finset.mem_univ y) h

theorem coordDeriv_smearedField_pow (M : ℕ) (Λ₀ : Finset (ℤ × ℤ))
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (q : ℕ)
    (x : ↥(unionUnitSquares M Λ₀)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv x (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ =
      ((q + 1 : ℕ) : ℝ) * (((M : ℝ)⁻¹) ^ 2 * f x) * (smearedField M Λ₀ f φ) ^ q := by
  induction q with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_one, one_mul, pow_zero, mul_one]
    exact coordDeriv_smearedField M Λ₀ f x φ
  | succ q ih =>
    have hpow : (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1 + 1)) =
        fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1) * smearedField M Λ₀ f ψ :=
      funext fun ψ => pow_succ _ _
    have hd1 : DifferentiableAt ℝ (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ :=
      (((isSmoothPoly_smearedField M Λ₀ f).pow (q + 1)).contDiff 1).differentiable (by decide) φ
    have hd2 : DifferentiableAt ℝ (smearedField M Λ₀ f) φ :=
      ((isSmoothPoly_smearedField M Λ₀ f).contDiff 1).differentiable (by decide) φ
    rw [hpow, coordDeriv_mul hd1 hd2, ih, coordDeriv_smearedField]
    push_cast; ring

/-! ### 2. Single-Edge Observable-Bulk Graph Bound -/

/-- Explicit `(M, Λ₀, m)`-free constant for the one-step observable-bulk graph sum. -/
def oneStepObsConst (q : ℕ) (Mf : ℝ) : ℝ :=
  48 * ((q + 1 : ℕ) : ℝ) * Mf ^ (q + 1) * bulkShiftL4Bound * freeGreenSqL4Const *
    ((q + 3 : ℕ) : ℝ) ^ (q + 3) * bulkWickLegBound ^ (q + 3)

theorem oneStepObsConst_nonneg (q : ℕ) {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 ≤ oneStepObsConst q Mf := by
  unfold oneStepObsConst
  have h1 := one_le_bulkShiftL4Bound
  have h2 := one_le_bulkWickLegBound
  have h3 := freeGreenSqL4Const_pos.le
  positivity

/-- Uniform `(M, Λ₀)` single-edge bound on
`∑_{x ∈ Δ₀, y ∈ Δ} G(x, y) ∫ A * ∂_x (Φ^{q+1}) * ∂_y V_Δ ∂μ_C`. -/
theorem abs_oneStep_obs_graph_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ Δ : ℤ × ℤ}
    (hΔ₀ : Δ₀ ∈ Λ₀) (hΔ : Δ ∈ Λ₀)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    {A : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hA_sp : IsSmoothPoly A)
    {B : ℝ} (hB : 0 ≤ B) (hA2_le : ∫ φ, (A φ) ^ 2 ∂gaussianMeasureOfCov C hC ≤ B ^ 2)
    (q : ℕ) (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    |∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
      if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
          ∫ φ, A φ * (coordDeriv x (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ *
            coordDeriv y (sqActionHD M m Λ₀ Δ) φ) ∂gaussianMeasureOfCov C hC
      else 0| ≤
      B * oneStepObsConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
  have hm1 : 1 ≤ m := by linarith
  let Ω := unionUnitSquares M Λ₀
  let h : ↥Ω → ℝ := fun x => latticeWickShift (M : ℝ)⁻¹ m Ω x.1
  let μ := gaussianMeasureOfCov C hC
  let Xb : Bool → (↥Ω → ℝ) → ℝ := fun b φ =>
    ∑ xs : Fin (q + 2) → ↥Ω,
      if ∀ v : Fin (q + 2), sqOf M (xs v).1 = (if v.1 < q + 1 then Δ₀ else Δ) then
        (∏ v : Fin (q + 2), ((M : ℝ)⁻¹) ^ 2 *
          (if v.1 < q + 1 then f (xs v) else (h (xs v)) ^ (shiftHPow 1 b))) *
        (latticeDirichletGreen (M : ℝ)⁻¹ m Ω (xs ⟨q, by omega⟩).1 (xs ⟨q + 1, by omega⟩).1) *
        (∏ v : Fin (q + 2), wickPoly
          (if v.1 < q then 1 else if v.1 = q then 0 else shiftWickDeg 1 b)
          (C (xs v) (xs v)) (φ (xs v)))
      else 0
  have hXb_sp : ∀ b : Bool, IsSmoothPoly (Xb b) := fun b =>
    IsSmoothPoly.finsetSum Finset.univ fun xs _ => by
      by_cases hc : ∀ v : Fin (q + 2), sqOf M (xs v).1 = (if v.1 < q + 1 then Δ₀ else Δ)
      · simp_rw [if_pos hc]
        exact (IsSmoothPoly.finsetProd Finset.univ fun v _ =>
          isSmoothPoly_wickPoly_eval _ (C (xs v) (xs v)) (xs v)).const_mul _
      · simp_rw [if_neg hc]; exact isSmoothPoly_const 0
  -- Rewrite the LHS sum as `(q + 1) * ∑ b : Bool, shiftCoeff 1 b * ∫ A * Xb b ∂μ`
  have hsum_eq :
      (∑ x : ↥Ω, ∑ y : ↥Ω,
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            ∫ φ, A φ * (coordDeriv x (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ *
              coordDeriv y (sqActionHD M m Λ₀ Δ) φ) ∂μ
        else 0) =
      ((q + 1 : ℕ) : ℝ) * ∑ b : Bool, shiftCoeff 1 b * ∫ φ, A φ * Xb b φ ∂μ := by
    have hpull_int : ∀ b : Bool,
        shiftCoeff 1 b * ∫ φ, A φ * Xb b φ ∂μ = ∫ φ, A φ * (shiftCoeff 1 b * Xb b φ) ∂μ := fun b => by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun φ => by ring)
    simp_rw [hpull_int]
    rw [← integral_finsetSum Finset.univ fun b _ =>
      HasPolyBound.integrable ((hA_sp.mul ((hXb_sp b).const_mul _)).contDiff 0).continuous
        (hA_sp.mul ((hXb_sp b).const_mul _)).hasPolyBound C hC, ← integral_const_mul]
    have hL_pull : (∑ x : ↥Ω, ∑ y : ↥Ω,
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            ∫ φ, A φ * (coordDeriv x (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ *
              coordDeriv y (sqActionHD M m Λ₀ Δ) φ) ∂μ
        else 0) =
      ∫ φ, ∑ x : ↥Ω, ∑ y : ↥Ω,
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            (A φ * (coordDeriv x (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ *
              coordDeriv y (sqActionHD M m Λ₀ Δ) φ))
        else 0 ∂μ := by
      have hint_xy : ∀ x y : ↥Ω, Integrable (fun φ =>
          if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
              (A φ * (coordDeriv x (fun ψ => (smearedField M Λ₀ f ψ) ^ (q + 1)) φ *
                coordDeriv y (sqActionHD M m Λ₀ Δ) φ))
          else 0) μ := fun x y => by
        by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
        · simp_rw [if_pos hxy]
          have hsp := (hA_sp.mul ((((isSmoothPoly_smearedField M Λ₀ f).pow (q + 1)).deriv x).mul
            ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y))).const_mul
            (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1)
          exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
        · simp_rw [if_neg hxy]; exact integrable_zero _ _ _
      rw [integral_finsetSum Finset.univ fun x _ => integrable_finsetSum Finset.univ fun y _ => hint_xy x y]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum Finset.univ fun y _ => hint_xy x y]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
      · simp_rw [if_pos hxy]; exact (integral_const_mul _ _).symm
      · simp_rw [if_neg hxy, integral_zero]
    rw [hL_pull]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    -- Pointwise equality inside the integral
    have hsf_pow : (smearedField M Λ₀ f φ) ^ q =
        ∑ xs : Fin q → ↥Ω, if ∀ v : Fin q, sqOf M (xs v).1 = Δ₀ then
          (∏ v : Fin q, ((M : ℝ)⁻¹) ^ 2 * f (xs v)) * (∏ v : Fin q, φ (xs v)) else 0 := by
      have hsf : smearedField M Λ₀ f φ =
          ∑ x : ↥Ω, if sqOf M x.1 = Δ₀ then ((M : ℝ)⁻¹) ^ 2 * f x * φ x else 0 := by
        unfold smearedField; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : sqOf M x.1 = Δ₀
        · rw [if_pos hx]; ring
        · rw [if_neg hx, hf_supp x hx, zero_mul, mul_zero]
      rw [show (smearedField M Λ₀ f φ) ^ q = ∏ _v : Fin q, smearedField M Λ₀ f φ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      simp_rw [hsf, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun xs _ => ?_
      by_cases hax : ∀ v : Fin q, sqOf M (xs v).1 = Δ₀
      · rw [if_pos hax, Finset.prod_congr rfl fun v _ => if_pos (hax v), Finset.prod_mul_distrib]
      · rw [if_neg hax]; push Not at hax; obtain ⟨v₀, hv₀⟩ := hax
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (if_neg hv₀)
    have hX_split : ∀ b : Bool, Xb b φ =
        ∑ x : ↥Ω, ∑ y : ↥Ω,
          if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
              (((M : ℝ)⁻¹) ^ 2 * f x) * (smearedField M Λ₀ f φ) ^ q *
              (((M : ℝ)⁻¹) ^ 2 * (h y) ^ (shiftHPow 1 b) * wickPoly (shiftWickDeg 1 b) (C y y) (φ y))
          else 0 := fun b => by
      dsimp only [Xb]
      let eSplit : (Fin (q + 2) → ↥Ω) ≃ (Fin q → ↥Ω) × ↥Ω × ↥Ω :=
        { toFun := fun xs => (fun i => xs ⟨i.1, by omega⟩, xs ⟨q, by omega⟩, xs ⟨q + 1, by omega⟩)
          invFun := fun p v =>
            if h1 : v.1 < q then p.1 ⟨v.1, h1⟩
            else if v.1 = q then p.2.1
            else p.2.2
          left_inv := fun xs => funext fun v => by
            by_cases h1 : v.1 < q
            · simp [h1]
            · by_cases h2 : v.1 = q
              · simp [h2]; congr 1; exact Fin.ext h2.symm
              · have h3 : v.1 = q + 1 := by omega
                simp [h1, h2]; congr 1; exact Fin.ext h3.symm
          right_inv := fun ⟨g, x, y⟩ =>
            Prod.ext (funext fun i => by simp [i.isLt]) (Prod.ext (by simp) (by simp)) }
      rw [Fintype.sum_equiv eSplit _ (fun p =>
          let xs := eSplit.symm p
          if ∀ v : Fin (q + 2), sqOf M (xs v).1 = (if v.1 < q + 1 then Δ₀ else Δ) then
            (∏ v : Fin (q + 2), ((M : ℝ)⁻¹) ^ 2 *
              (if v.1 < q + 1 then f (xs v) else (h (xs v)) ^ (shiftHPow 1 b))) *
            (latticeDirichletGreen (M : ℝ)⁻¹ m Ω (xs ⟨q, by omega⟩).1 (xs ⟨q + 1, by omega⟩).1) *
            (∏ v : Fin (q + 2), wickPoly
              (if v.1 < q then 1 else if v.1 = q then 0 else shiftWickDeg 1 b)
              (C (xs v) (xs v)) (φ (xs v)))
          else 0) (fun xs => by simp)]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hsf_pow]
      by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
      · rw [if_pos hxy]
        have hrew_r :
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * (((M : ℝ)⁻¹) ^ 2 * f x) *
              (∑ xs : Fin q → ↥Ω, if ∀ v : Fin q, sqOf M (xs v).1 = Δ₀ then
                (∏ v : Fin q, ((M : ℝ)⁻¹) ^ 2 * f (xs v)) * ∏ v : Fin q, φ (xs v) else 0) *
              (((M : ℝ)⁻¹) ^ 2 * h y ^ shiftHPow 1 b * wickPoly (shiftWickDeg 1 b) (C y y) (φ y)) =
            ∑ xs : Fin q → ↥Ω, if ∀ v : Fin q, sqOf M (xs v).1 = Δ₀ then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * (((M : ℝ)⁻¹) ^ 2 * f x) *
                ((∏ v : Fin q, ((M : ℝ)⁻¹) ^ 2 * f (xs v)) * ∏ v : Fin q, φ (xs v)) *
                (((M : ℝ)⁻¹) ^ 2 * h y ^ shiftHPow 1 b * wickPoly (shiftWickDeg 1 b) (C y y) (φ y))
            else 0 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xs _ => by split_ifs <;> ring
        rw [hrew_r]
        refine Finset.sum_congr rfl fun xs _ => ?_
        have hiff : (∀ v : Fin (q + 2), sqOf M (eSplit.symm (xs, x, y) v).1 =
            (if v.1 < q + 1 then Δ₀ else Δ)) ↔ ∀ v : Fin q, sqOf M (xs v).1 = Δ₀ := by
          constructor
          · intro hall v; have := hall ⟨v.1, by omega⟩; simp [eSplit, v.isLt, Nat.lt_succ_of_lt v.isLt] at this; exact this
          · intro hall v
            by_cases h1 : v.1 < q
            · simp [eSplit, h1, Nat.lt_succ_of_lt h1, hall ⟨v.1, h1⟩]
            · by_cases h2 : v.1 = q
              · simp [eSplit, h2, hxy.1]
              · have h3 : ¬ v.1 < q + 1 := by omega
                simp [eSplit, h1, h2, h3, hxy.2]
        by_cases hax : ∀ v : Fin q, sqOf M (xs v).1 = Δ₀
        · rw [if_pos (hiff.mpr hax), if_pos hax]
          have hpx : eSplit.symm (xs, x, y) ⟨q, by omega⟩ = x := by simp [eSplit]
          have hpy : eSplit.symm (xs, x, y) ⟨q + 1, by omega⟩ = y := by simp [eSplit]
          have hpx' : eSplit.symm (xs, x, y) (Fin.last q).castSucc = x := by simp [eSplit]
          have hpy' : eSplit.symm (xs, x, y) (Fin.last (q + 1)) = y := by simp [eSplit]
          rw [hpx, hpy, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
            Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hprod1 : (∏ i : Fin q, ((M : ℝ)⁻¹) ^ 2 *
              (if (i.castSucc.castSucc : Fin (q + 2)).1 < q + 1 then f (eSplit.symm (xs, x, y) i.castSucc.castSucc)
               else h (eSplit.symm (xs, x, y) i.castSucc.castSucc) ^ shiftHPow 1 b)) =
              ∏ v : Fin q, ((M : ℝ)⁻¹) ^ 2 * f (xs v) :=
            Finset.prod_congr rfl fun v _ => by simp [eSplit, v.isLt, Nat.lt_succ_of_lt v.isLt]
          have hprod2 : (∏ i : Fin q, wickPoly
              (if (i.castSucc.castSucc : Fin (q + 2)).1 < q then 1
               else if (i.castSucc.castSucc : Fin (q + 2)).1 = q then 0 else shiftWickDeg 1 b)
              (C (eSplit.symm (xs, x, y) i.castSucc.castSucc) (eSplit.symm (xs, x, y) i.castSucc.castSucc))
              (φ (eSplit.symm (xs, x, y) i.castSucc.castSucc))) = ∏ v : Fin q, φ (xs v) :=
            Finset.prod_congr rfl fun v _ => by simp [eSplit, v.isLt, wickPoly]
          rw [hprod1, hprod2, hpx', hpy']
          have hne_q : ¬ (q + 1 < q) := by omega
          simp only [Fin.val_last, Fin.val_castSucc, lt_self_iff_false, hne_q, ↓reduceIte,
            Nat.lt_add_one, Nat.add_eq_left, Nat.one_ne_zero, wickPoly]
          ring
        · rw [if_neg (mt hiff.mp hax), if_neg hax]
      · rw [if_neg hxy]
        refine Finset.sum_eq_zero fun xs _ => if_neg fun hall => hxy ⟨?_, ?_⟩
        · have h1 := hall ⟨q, by omega⟩; simp [eSplit] at h1; exact h1
        · have h2 := hall ⟨q + 1, by omega⟩; simp [eSplit] at h2; exact h2
    simp_rw [hX_split, Finset.mul_sum]
    have hrhs_comm :
        (∑ b : Bool, ∑ x : ↥Ω, ∑ y : ↥Ω,
          ((q + 1 : ℕ) : ℝ) * (A φ * (shiftCoeff 1 b *
            if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * (((M : ℝ)⁻¹) ^ 2 * f x) *
                (smearedField M Λ₀ f φ) ^ q *
                (((M : ℝ)⁻¹) ^ 2 * (h y) ^ (shiftHPow 1 b) * wickPoly (shiftWickDeg 1 b) (C y y) (φ y))
            else 0))) =
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Bool,
          ((q + 1 : ℕ) : ℝ) * (A φ * (shiftCoeff 1 b *
            if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * (((M : ℝ)⁻¹) ^ 2 * f x) *
                (smearedField M Λ₀ f φ) ^ q *
                (((M : ℝ)⁻¹) ^ 2 * (h y) ^ (shiftHPow 1 b) * wickPoly (shiftWickDeg 1 b) (C y y) (φ y))
            else 0)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hrhs_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
    · simp_rw [if_pos hxy]
      rw [coordDeriv_smearedField_pow, coordDeriv_sqActionHD M m Λ₀ Δ hxy.2]
      have hsh : freeLatticeGreen (M : ℝ)⁻¹ m 0 = C y y + h y := by
        rw [hC_diag y]; dsimp only [h]; unfold latticeWickShift; ring
      rw [hsh, wick4Deriv_shift_split (r := 1) le_rfl (by norm_num), Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · simp_rw [if_neg hxy, mul_zero, Finset.sum_const_zero]
  -- Bound each `b : Bool` via `abs_integral_mul_wick_graph_sum_le`
  have hXb_le : ∀ b : Bool,
      |∫ φ, A φ * Xb b φ ∂μ| ≤
        B * (Mf ^ (q + 1) * bulkShiftL4Bound * freeGreenSqL4Const *
          ((q + 3 : ℕ) : ℝ) ^ (q + 3) * bulkWickLegBound ^ (q + 3)) *
        Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := fun b => by
    let sqV : Fin (q + 2) → ℤ × ℤ := fun v => if v.1 < q + 1 then Δ₀ else Δ
    let uE : Fin 1 → Fin (q + 2) := fun _ => ⟨q, by omega⟩
    let wE : Fin 1 → Fin (q + 2) := fun _ => ⟨q + 1, by omega⟩
    let KE : Fin 1 → ↥Ω → ↥Ω → ℝ := fun _ x y => latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1
    let hasLoc : Fin (q + 2) → Bool := fun v =>
      if v.1 < q + 1 then true else decide (shiftHPow 1 b = 1)
    let locW : Fin (q + 2) → ↥Ω → ℝ := fun v x =>
      if v.1 < q + 1 then f x else (h x) ^ (shiftHPow 1 b)
    let nL : ℕ := q + shiftWickDeg 1 b
    let vert : Fin nL → Fin (q + 2) := fun a =>
      if ha : a.1 < q then ⟨a.1, by omega⟩ else ⟨q + 1, by omega⟩
    have hld : ∀ v : Fin (q + 2),
        legDeg vert v = (if v.1 < q then 1 else if v.1 = q then 0 else shiftWickDeg 1 b) := fun v => by
      unfold legDeg
      by_cases h1 : v.1 < q
      · rw [if_pos h1]
        have hflt : (Finset.univ.filter fun a : Fin nL => vert a = v) = {⟨v.1, by omega⟩} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, vert]
          constructor
          · intro ha; split_ifs at ha with haq
            · exact Fin.ext (by simpa using congrArg Fin.val ha)
            · exfalso; have := congrArg Fin.val ha; dsimp only at this; omega
          · rintro rfl; simp [h1]
        rw [hflt, Finset.card_singleton]
      · by_cases h2 : v.1 = q
        · rw [if_neg h1, if_pos h2]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _ ha; dsimp only [vert] at ha; split_ifs at ha with haq
          · have := congrArg Fin.val ha; dsimp only at this; omega
          · have := congrArg Fin.val ha; dsimp only at this; omega
        · rw [if_neg h1, if_neg h2]
          have h3 : v.1 = q + 1 := by omega
          have hcard : (Finset.univ.filter fun a : Fin nL => vert a = v).card =
              (Finset.univ : Finset (Fin (shiftWickDeg 1 b))).card :=
            Finset.card_bij (fun a ha => (⟨a.1 - q, by
                have hge : ¬ a.1 < q := fun hlt => by
                  have := (Finset.mem_filter.mp ha).2; simp [vert, hlt] at this
                  have := congrArg Fin.val this; dsimp only at this; omega
                have haLt : a.1 < q + shiftWickDeg 1 b := a.isLt; omega⟩ : Fin (shiftWickDeg 1 b)))
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ ha₁ a₂ ha₂ heq => by
                have hge1 : ¬ a₁.1 < q := fun hlt => by
                  have := (Finset.mem_filter.mp ha₁).2; simp [vert, hlt] at this
                  have := congrArg Fin.val this; dsimp only at this; omega
                have hge2 : ¬ a₂.1 < q := fun hlt => by
                  have := (Finset.mem_filter.mp ha₂).2; simp [vert, hlt] at this
                  have := congrArg Fin.val this; dsimp only at this; omega
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨q + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [vert, show ¬ (q + j.1 < q) by omega, ↓reduceDIte]; exact Fin.ext h3.symm⟩,
                Fin.ext (by simp)⟩)
          simpa using hcard
    have hdeg : ∀ v : Fin (q + 2),
        (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card +
          legDeg vert v + (if hasLoc v then 1 else 0) ≤ 4 := fun v => by
      rw [hld v]
      by_cases h1 : v.1 < q
      · have he0 : (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _ h; rcases h with h | h <;> (have := congrArg Fin.val h; dsimp [uE, wE] at this; omega)
        rw [he0, if_pos h1]; simp only [hasLoc, show v.1 < q + 1 by omega, ↓reduceIte]; omega
      · by_cases h2 : v.1 = q
        · have he1 : (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card ≤ 1 :=
            (Finset.card_le_univ _).trans_eq (by simp)
          rw [if_neg h1, if_pos h2]; simp only [hasLoc, show v.1 < q + 1 by omega, ↓reduceIte]; omega
        · have he1 : (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card ≤ 1 :=
            (Finset.card_le_univ _).trans_eq (by simp)
          rw [if_neg h1, if_neg h2]
          have hloc_eq : (if hasLoc v then 1 else 0) = shiftHPow 1 b := by
            have h3 : ¬ v.1 < q + 1 := by omega
            have hle := shiftHPow_le_one 1 b
            simp only [hasLoc, h3, ↓reduceIte, decide_eq_true_eq]; split_ifs <;> omega
          rw [hloc_eq]
          have htot := shift_total_deg_le_four (r := 1) le_rfl (by norm_num) b
          omega
    have hgraph := abs_integral_mul_wick_graph_sum_le hM hm8 hmδ Λ₀ C hC hC_entry hA_sp hB hA2_le
      sqV (fun v => by dsimp only [sqV]; split_ifs; exact hΔ₀; exact hΔ)
      uE wE (fun _ h => by have := congrArg Fin.val h; dsimp [uE, wE] at this; omega)
      KE hasLoc locW
      (fun v hv x => by
        dsimp only [hasLoc, locW] at hv ⊢
        by_cases h1 : v.1 < q + 1
        · rw [if_pos h1] at hv; cases hv
        · rw [if_neg h1] at hv ⊢
          have hle := shiftHPow_le_one 1 b
          have hne : shiftHPow 1 b ≠ 1 := by simpa using hv
          have h0 : shiftHPow 1 b = 0 := by omega
          simp [h0])
      vert hdeg
    have hXb_eq : Xb b = fun φ =>
        ∑ xs : Fin (q + 2) → ↥Ω,
          if ∀ v : Fin (q + 2), sqOf M (xs v).1 = sqV v then
            (∏ v : Fin (q + 2), ((M : ℝ)⁻¹) ^ 2 * locW v (xs v)) *
            (∏ e : Fin 1, KE e (xs (uE e)) (xs (wE e))) *
            (∏ v : Fin (q + 2), wickPoly (legDeg vert v) (C (xs v) (xs v)) (φ (xs v)))
          else 0 := funext fun φ => by
      dsimp only [Xb]
      refine Finset.sum_congr rfl fun xs _ => ?_
      split_ifs
      · simp only [Fin.prod_univ_one, hld]; rfl
      · rfl
    rw [hXb_eq]
    refine hgraph.trans ?_
    have hloc_le : (∏ v ∈ Finset.univ.filter (fun v : Fin (q + 2) => hasLoc v = true),
        sqLocL4 M Λ₀ (sqV v) (locW v)) ≤ Mf ^ (q + 1) * bulkShiftL4Bound := by
      have hprod_all : (∏ v ∈ Finset.univ.filter (fun v : Fin (q + 2) => hasLoc v = true),
          sqLocL4 M Λ₀ (sqV v) (locW v)) =
          ∏ v : Fin (q + 2), if hasLoc v = true then sqLocL4 M Λ₀ (sqV v) (locW v) else 1 := by
        rw [← Finset.prod_filter]
      rw [hprod_all, Fin.prod_univ_castSucc]
      have hfirst : (∏ i : Fin (q + 1), if hasLoc i.castSucc = true then
            sqLocL4 M Λ₀ (sqV i.castSucc) (locW i.castSucc) else 1) ≤ Mf ^ (q + 1) := by
        calc _ ≤ ∏ _i : Fin (q + 1), Mf := Finset.prod_le_prod (fun _ _ => by split_ifs <;> [exact sqLocL4_nonneg ..; exact zero_le_one]) fun i _ => by
              simp only [hasLoc, Fin.val_castSucc, i.isLt, ↓reduceIte, sqV, locW]
              exact sqLocL4_le_of_bound hM hΔ₀ (by linarith) hf_bd
          _ = Mf ^ (q + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hlast : (if hasLoc (Fin.last (q + 1)) = true then
            sqLocL4 M Λ₀ (sqV (Fin.last (q + 1))) (locW (Fin.last (q + 1))) else 1) ≤ bulkShiftL4Bound := by
        split_ifs with hl
        · have hhp : shiftHPow 1 b = 1 := by simpa [hasLoc] using hl
          have hlw : locW (Fin.last (q + 1)) = h := funext fun x => by simp [locW, hhp]
          have hsq : sqV (Fin.last (q + 1)) = Δ := by simp [sqV]
          rw [hlw, hsq]; exact sqLocL4_wickShift_le hM hm1 hmδ hΔ
        · exact one_le_bulkShiftL4Bound
      exact mul_le_mul hfirst hlast (by split_ifs <;> [exact sqLocL4_nonneg ..; exact zero_le_one])
        (pow_nonneg (by linarith) _)
    have hedge_le : (∏ e : Fin 1, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ≤
        freeGreenSqL4Const * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
      rw [Fin.prod_univ_one]
      have hsq1 : sqV (uE 0) = Δ₀ := by simp [sqV, uE]
      have hsq2 : sqV (wE 0) = Δ := by simp [sqV, wE]
      rw [hsq1, hsq2]
      refine (sqPairL4_dirichlet_le hM hm1 hmδ hΔ₀ hΔ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_self freeGreenSqL4Const_pos.le (Real.one_le_sqrt.mpr hm1)) (Real.exp_pos _).le
    have hnL_le : nL ≤ q + 3 := by dsimp only [nL]; have := shiftWickDeg_le_three 1 b; omega
    have hlegs_le : (∏ a : Fin nL,
        ((Finset.univ.filter fun a' : Fin nL => sqV (vert a') = sqV (vert a)).card : ℝ)) ≤
        ((q + 3 : ℕ) : ℝ) ^ (q + 3) := by
      calc _ ≤ ∏ _a : Fin nL, ((q + 3 : ℕ) : ℝ) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun _ _ => by
              exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin nL)).trans hnL_le
        _ = ((q + 3 : ℕ) : ℝ) ^ nL := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ((q + 3 : ℕ) : ℝ) ^ (q + 3) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q + 3)) hnL_le
    have hsqrt_le : (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nL ≤ bulkWickLegBound ^ (q + 3) := by
      have hb1 : Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m) ≤ bulkWickLegBound :=
        (Real.sqrt_le_sqrt (div_le_self (by positivity [freeGreenSqL4Const_pos.le]) (Real.one_le_sqrt.mpr hm1))).trans
          (le_max_right _ _)
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb1 nL).trans (pow_le_pow_right₀ one_le_bulkWickLegBound hnL_le)
    have hnn1 : 0 ≤ B * (Mf ^ (q + 1) * bulkShiftL4Bound) :=
      mul_nonneg hB (mul_nonneg (pow_nonneg (by linarith) _) (le_trans zero_le_one one_le_bulkShiftL4Bound))
    have h1 := mul_le_mul_of_nonneg_left hloc_le hB
    have h2 := mul_le_mul h1 hedge_le (Finset.prod_nonneg fun _ _ => sqPairL4_nonneg ..) hnn1
    have h3 := mul_le_mul h2 hlegs_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (mul_nonneg hnn1 (mul_nonneg freeGreenSqL4Const_pos.le (Real.exp_pos _).le))
    have h4 := mul_le_mul h3 hsqrt_le (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg (mul_nonneg hnn1 (mul_nonneg freeGreenSqL4Const_pos.le (Real.exp_pos _).le)) (by positivity))
    exact h4.trans_eq (by ring)
  rw [hsum_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc ((q + 1 : ℕ) : ℝ) * |∑ b : Bool, shiftCoeff 1 b * ∫ φ, A φ * Xb b φ ∂μ|
      ≤ ((q + 1 : ℕ) : ℝ) * ∑ b : Bool, |shiftCoeff 1 b| * |∫ φ, A φ * Xb b φ ∂μ| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by rw [abs_mul]))
          (Nat.cast_nonneg _)
    _ ≤ ((q + 1 : ℕ) : ℝ) * ∑ _b : Bool, (24 : ℝ) *
          (B * (Mf ^ (q + 1) * bulkShiftL4Bound * freeGreenSqL4Const *
            ((q + 3 : ℕ) : ℝ) ^ (q + 3) * bulkWickLegBound ^ (q + 3)) *
          Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
          mul_le_mul (abs_shiftCoeff_le 1 b) (hXb_le b) (abs_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
    _ = B * oneStepObsConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        unfold oneStepObsConst; push_cast; ring

end

end SymmetryPhysics.QFT2D.Phi42D
