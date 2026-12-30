/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingOneStepGraph

/-!
# One-Step (`|Γ| = 1`) Bulk-Bulk Graph Bound

Proves the `(M, Λ₀)`-uniform single-edge bulk-bulk graph bound
`abs_oneStep_bulk_graph_le`, bounding
`|∑_{x ∈ Δ₀, y ∈ Δ} G(x, y) ∫ A * Φ^p * ∂_x V_{Δ₀} * ∂_y V_Δ ∂μ_C|`
by `B * oneStepBulkConst p Mf * exp (-(m / 8) * gridDist Δ₀ Δ)` for any smooth
polynomial `A` with `∫ A² ∂μ_C ≤ B²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Explicit `(M, Λ₀, m)`-free constant for the one-step bulk-bulk graph sum. -/
def oneStepBulkConst (p : ℕ) (Mf : ℝ) : ℝ :=
  2304 * Mf ^ p * bulkShiftL4Bound ^ 2 * freeGreenSqL4Const *
    ((p + 6 : ℕ) : ℝ) ^ (p + 6) * bulkWickLegBound ^ (p + 6)

theorem oneStepBulkConst_nonneg (p : ℕ) {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 ≤ oneStepBulkConst p Mf := by
  unfold oneStepBulkConst
  have h1 := one_le_bulkShiftL4Bound
  have h2 := one_le_bulkWickLegBound
  have h3 := freeGreenSqL4Const_pos.le
  positivity

/-- Uniform `(M, Λ₀)` single-edge bound on
`∑_{x ∈ Δ₀, y ∈ Δ} G(x, y) ∫ A * Φ^p * ∂_x V_{Δ₀} * ∂_y V_Δ ∂μ_C`. -/
theorem abs_oneStep_bulk_graph_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ Δ : ℤ × ℤ}
    (hΔ₀ : Δ₀ ∈ Λ₀) (hΔ : Δ ∈ Λ₀)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    {A : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hA_sp : IsSmoothPoly A)
    {B : ℝ} (hB : 0 ≤ B) (hA2_le : ∫ φ, (A φ) ^ 2 ∂gaussianMeasureOfCov C hC ≤ B ^ 2)
    (p : ℕ) (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    |∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
      if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
          ∫ φ, A φ * ((smearedField M Λ₀ f φ) ^ p *
            coordDeriv x (sqActionHD M m Λ₀ Δ₀) φ *
            coordDeriv y (sqActionHD M m Λ₀ Δ) φ) ∂gaussianMeasureOfCov C hC
      else 0| ≤
      B * oneStepBulkConst p Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
  have hm1 : 1 ≤ m := by linarith
  let Ω := unionUnitSquares M Λ₀
  let h : ↥Ω → ℝ := fun x => latticeWickShift (M : ℝ)⁻¹ m Ω x.1
  let μ := gaussianMeasureOfCov C hC
  let Xb : Bool × Bool → (↥Ω → ℝ) → ℝ := fun bb φ =>
    ∑ xs : Fin (p + 2) → ↥Ω,
      if ∀ v : Fin (p + 2), sqOf M (xs v).1 = (if v.1 < p + 1 then Δ₀ else Δ) then
        (∏ v : Fin (p + 2), ((M : ℝ)⁻¹) ^ 2 *
          (if v.1 < p then f (xs v) else if v.1 = p then (h (xs v)) ^ (shiftHPow 1 bb.1)
           else (h (xs v)) ^ (shiftHPow 1 bb.2))) *
        (latticeDirichletGreen (M : ℝ)⁻¹ m Ω (xs ⟨p, by omega⟩).1 (xs ⟨p + 1, by omega⟩).1) *
        (∏ v : Fin (p + 2), wickPoly
          (if v.1 < p then 1 else if v.1 = p then shiftWickDeg 1 bb.1 else shiftWickDeg 1 bb.2)
          (C (xs v) (xs v)) (φ (xs v)))
      else 0
  have hXb_sp : ∀ bb : Bool × Bool, IsSmoothPoly (Xb bb) := fun bb =>
    IsSmoothPoly.finsetSum Finset.univ fun xs _ => by
      by_cases hc : ∀ v : Fin (p + 2), sqOf M (xs v).1 = (if v.1 < p + 1 then Δ₀ else Δ)
      · simp_rw [if_pos hc]
        exact (IsSmoothPoly.finsetProd Finset.univ fun v _ =>
          isSmoothPoly_wickPoly_eval _ (C (xs v) (xs v)) (xs v)).const_mul _
      · simp_rw [if_neg hc]; exact isSmoothPoly_const 0
  have hsum_eq :
      (∑ x : ↥Ω, ∑ y : ↥Ω,
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            ∫ φ, A φ * ((smearedField M Λ₀ f φ) ^ p *
              coordDeriv x (sqActionHD M m Λ₀ Δ₀) φ *
              coordDeriv y (sqActionHD M m Λ₀ Δ) φ) ∂μ
        else 0) =
      ∑ bb : Bool × Bool, (shiftCoeff 1 bb.1 * shiftCoeff 1 bb.2) * ∫ φ, A φ * Xb bb φ ∂μ := by
    have hpull_int : ∀ bb : Bool × Bool,
        (shiftCoeff 1 bb.1 * shiftCoeff 1 bb.2) * ∫ φ, A φ * Xb bb φ ∂μ =
          ∫ φ, A φ * ((shiftCoeff 1 bb.1 * shiftCoeff 1 bb.2) * Xb bb φ) ∂μ := fun bb => by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun φ => by ring)
    simp_rw [hpull_int]
    rw [← integral_finsetSum Finset.univ fun bb _ =>
      HasPolyBound.integrable ((hA_sp.mul ((hXb_sp bb).const_mul _)).contDiff 0).continuous
        (hA_sp.mul ((hXb_sp bb).const_mul _)).hasPolyBound C hC]
    have hL_pull : (∑ x : ↥Ω, ∑ y : ↥Ω,
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            ∫ φ, A φ * ((smearedField M Λ₀ f φ) ^ p *
              coordDeriv x (sqActionHD M m Λ₀ Δ₀) φ *
              coordDeriv y (sqActionHD M m Λ₀ Δ) φ) ∂μ
        else 0) =
      ∫ φ, ∑ x : ↥Ω, ∑ y : ↥Ω,
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            (A φ * ((smearedField M Λ₀ f φ) ^ p *
              coordDeriv x (sqActionHD M m Λ₀ Δ₀) φ *
              coordDeriv y (sqActionHD M m Λ₀ Δ) φ))
        else 0 ∂μ := by
      have hint_xy : ∀ x y : ↥Ω, Integrable (fun φ =>
          if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
              (A φ * ((smearedField M Λ₀ f φ) ^ p *
                coordDeriv x (sqActionHD M m Λ₀ Δ₀) φ *
                coordDeriv y (sqActionHD M m Λ₀ Δ) φ))
          else 0) μ := fun x y => by
        by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
        · simp_rw [if_pos hxy]
          have hsp := (hA_sp.mul ((((isSmoothPoly_smearedField M Λ₀ f).pow p).mul
            ((isSmoothPoly_sqActionHD M m Λ₀ Δ₀).deriv x)).mul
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
    have hsf_pow : (smearedField M Λ₀ f φ) ^ p =
        ∑ xs : Fin p → ↥Ω, if ∀ v : Fin p, sqOf M (xs v).1 = Δ₀ then
          (∏ v : Fin p, ((M : ℝ)⁻¹) ^ 2 * f (xs v)) * (∏ v : Fin p, φ (xs v)) else 0 := by
      have hsf : smearedField M Λ₀ f φ =
          ∑ x : ↥Ω, if sqOf M x.1 = Δ₀ then ((M : ℝ)⁻¹) ^ 2 * f x * φ x else 0 := by
        unfold smearedField; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : sqOf M x.1 = Δ₀
        · rw [if_pos hx]; ring
        · rw [if_neg hx, hf_supp x hx, zero_mul, mul_zero]
      rw [show (smearedField M Λ₀ f φ) ^ p = ∏ _v : Fin p, smearedField M Λ₀ f φ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      simp_rw [hsf, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun xs _ => ?_
      by_cases hax : ∀ v : Fin p, sqOf M (xs v).1 = Δ₀
      · rw [if_pos hax, Finset.prod_congr rfl fun v _ => if_pos (hax v), Finset.prod_mul_distrib]
      · rw [if_neg hax]; push Not at hax; obtain ⟨v₀, hv₀⟩ := hax
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (if_neg hv₀)
    have hX_split : ∀ bb : Bool × Bool, Xb bb φ =
        ∑ x : ↥Ω, ∑ y : ↥Ω,
          if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
              (smearedField M Λ₀ f φ) ^ p *
              (((M : ℝ)⁻¹) ^ 2 * (h x) ^ (shiftHPow 1 bb.1) * wickPoly (shiftWickDeg 1 bb.1) (C x x) (φ x)) *
              (((M : ℝ)⁻¹) ^ 2 * (h y) ^ (shiftHPow 1 bb.2) * wickPoly (shiftWickDeg 1 bb.2) (C y y) (φ y))
          else 0 := fun bb => by
      dsimp only [Xb]
      let eSplit : (Fin (p + 2) → ↥Ω) ≃ (Fin p → ↥Ω) × ↥Ω × ↥Ω :=
        { toFun := fun xs => (fun i => xs ⟨i.1, by omega⟩, xs ⟨p, by omega⟩, xs ⟨p + 1, by omega⟩)
          invFun := fun q' v =>
            if h1 : v.1 < p then q'.1 ⟨v.1, h1⟩
            else if v.1 = p then q'.2.1
            else q'.2.2
          left_inv := fun xs => funext fun v => by
            by_cases h1 : v.1 < p
            · simp [h1]
            · by_cases h2 : v.1 = p
              · simp [h2]; congr 1; exact Fin.ext h2.symm
              · have h3 : v.1 = p + 1 := by omega
                simp [h1, h2]; congr 1; exact Fin.ext h3.symm
          right_inv := fun ⟨g, x, y⟩ =>
            Prod.ext (funext fun i => by simp [i.isLt]) (Prod.ext (by simp) (by simp)) }
      rw [Fintype.sum_equiv eSplit _ (fun q' =>
          let xs := eSplit.symm q'
          if ∀ v : Fin (p + 2), sqOf M (xs v).1 = (if v.1 < p + 1 then Δ₀ else Δ) then
            (∏ v : Fin (p + 2), ((M : ℝ)⁻¹) ^ 2 *
              (if v.1 < p then f (xs v) else if v.1 = p then (h (xs v)) ^ (shiftHPow 1 bb.1)
               else (h (xs v)) ^ (shiftHPow 1 bb.2))) *
            (latticeDirichletGreen (M : ℝ)⁻¹ m Ω (xs ⟨p, by omega⟩).1 (xs ⟨p + 1, by omega⟩).1) *
            (∏ v : Fin (p + 2), wickPoly
              (if v.1 < p then 1 else if v.1 = p then shiftWickDeg 1 bb.1 else shiftWickDeg 1 bb.2)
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
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
              (∑ xs : Fin p → ↥Ω, if ∀ v : Fin p, sqOf M (xs v).1 = Δ₀ then
                (∏ v : Fin p, ((M : ℝ)⁻¹) ^ 2 * f (xs v)) * ∏ v : Fin p, φ (xs v) else 0) *
              (((M : ℝ)⁻¹) ^ 2 * h x ^ shiftHPow 1 bb.1 * wickPoly (shiftWickDeg 1 bb.1) (C x x) (φ x)) *
              (((M : ℝ)⁻¹) ^ 2 * h y ^ shiftHPow 1 bb.2 * wickPoly (shiftWickDeg 1 bb.2) (C y y) (φ y)) =
            ∑ xs : Fin p → ↥Ω, if ∀ v : Fin p, sqOf M (xs v).1 = Δ₀ then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
                ((∏ v : Fin p, ((M : ℝ)⁻¹) ^ 2 * f (xs v)) * ∏ v : Fin p, φ (xs v)) *
                (((M : ℝ)⁻¹) ^ 2 * h x ^ shiftHPow 1 bb.1 * wickPoly (shiftWickDeg 1 bb.1) (C x x) (φ x)) *
                (((M : ℝ)⁻¹) ^ 2 * h y ^ shiftHPow 1 bb.2 * wickPoly (shiftWickDeg 1 bb.2) (C y y) (φ y))
            else 0 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xs _ => by split_ifs <;> ring
        rw [hrew_r]
        refine Finset.sum_congr rfl fun xs _ => ?_
        have hiff : (∀ v : Fin (p + 2), sqOf M (eSplit.symm (xs, x, y) v).1 =
            (if v.1 < p + 1 then Δ₀ else Δ)) ↔ ∀ v : Fin p, sqOf M (xs v).1 = Δ₀ := by
          constructor
          · intro hall v; have := hall ⟨v.1, by omega⟩; simp [eSplit, v.isLt, Nat.lt_succ_of_lt v.isLt] at this; exact this
          · intro hall v
            by_cases h1 : v.1 < p
            · simp [eSplit, h1, Nat.lt_succ_of_lt h1, hall ⟨v.1, h1⟩]
            · by_cases h2 : v.1 = p
              · simp [eSplit, h2, hxy.1]
              · have h3 : ¬ v.1 < p + 1 := by omega
                simp [eSplit, h1, h2, h3, hxy.2]
        by_cases hax : ∀ v : Fin p, sqOf M (xs v).1 = Δ₀
        · rw [if_pos (hiff.mpr hax), if_pos hax]
          have hpx : eSplit.symm (xs, x, y) ⟨p, by omega⟩ = x := by simp [eSplit]
          have hpy : eSplit.symm (xs, x, y) ⟨p + 1, by omega⟩ = y := by simp [eSplit]
          have hpx' : eSplit.symm (xs, x, y) (Fin.last p).castSucc = x := by simp [eSplit]
          have hpy' : eSplit.symm (xs, x, y) (Fin.last (p + 1)) = y := by simp [eSplit]
          rw [hpx, hpy, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
            Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hprod1 : (∏ i : Fin p, ((M : ℝ)⁻¹) ^ 2 *
              (if (i.castSucc.castSucc : Fin (p + 2)).1 < p then f (eSplit.symm (xs, x, y) i.castSucc.castSucc)
               else if (i.castSucc.castSucc : Fin (p + 2)).1 = p then h (eSplit.symm (xs, x, y) i.castSucc.castSucc) ^ shiftHPow 1 bb.1
               else h (eSplit.symm (xs, x, y) i.castSucc.castSucc) ^ shiftHPow 1 bb.2)) =
              ∏ v : Fin p, ((M : ℝ)⁻¹) ^ 2 * f (xs v) :=
            Finset.prod_congr rfl fun v _ => by simp [eSplit, v.isLt]
          have hprod2 : (∏ i : Fin p, wickPoly
              (if (i.castSucc.castSucc : Fin (p + 2)).1 < p then 1
               else if (i.castSucc.castSucc : Fin (p + 2)).1 = p then shiftWickDeg 1 bb.1 else shiftWickDeg 1 bb.2)
              (C (eSplit.symm (xs, x, y) i.castSucc.castSucc) (eSplit.symm (xs, x, y) i.castSucc.castSucc))
              (φ (eSplit.symm (xs, x, y) i.castSucc.castSucc))) = ∏ v : Fin p, φ (xs v) :=
            Finset.prod_congr rfl fun v _ => by simp [eSplit, v.isLt, wickPoly]
          rw [hprod1, hprod2, hpx', hpy']
          have hne_p : ¬ (p + 1 < p) := by omega
          simp only [Fin.val_last, Fin.val_castSucc, lt_self_iff_false, hne_p, ↓reduceIte,
            Nat.add_eq_left, Nat.one_ne_zero]
          ring
        · rw [if_neg (mt hiff.mp hax), if_neg hax]
      · rw [if_neg hxy]
        refine Finset.sum_eq_zero fun xs _ => if_neg fun hall => hxy ⟨?_, ?_⟩
        · have h1 := hall ⟨p, by omega⟩; simp [eSplit] at h1; exact h1
        · have h2 := hall ⟨p + 1, by omega⟩; simp [eSplit] at h2; exact h2
    simp_rw [hX_split, Finset.mul_sum]
    have hrhs_comm :
        (∑ bb : Bool × Bool, ∑ x : ↥Ω, ∑ y : ↥Ω,
          A φ * ((shiftCoeff 1 bb.1 * shiftCoeff 1 bb.2) *
            if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * (smearedField M Λ₀ f φ) ^ p *
                (((M : ℝ)⁻¹) ^ 2 * (h x) ^ (shiftHPow 1 bb.1) * wickPoly (shiftWickDeg 1 bb.1) (C x x) (φ x)) *
                (((M : ℝ)⁻¹) ^ 2 * (h y) ^ (shiftHPow 1 bb.2) * wickPoly (shiftWickDeg 1 bb.2) (C y y) (φ y))
            else 0)) =
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ bb : Bool × Bool,
          A φ * ((shiftCoeff 1 bb.1 * shiftCoeff 1 bb.2) *
            if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * (smearedField M Λ₀ f φ) ^ p *
                (((M : ℝ)⁻¹) ^ 2 * (h x) ^ (shiftHPow 1 bb.1) * wickPoly (shiftWickDeg 1 bb.1) (C x x) (φ x)) *
                (((M : ℝ)⁻¹) ^ 2 * (h y) ^ (shiftHPow 1 bb.2) * wickPoly (shiftWickDeg 1 bb.2) (C y y) (φ y))
            else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hrhs_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
    · simp_rw [if_pos hxy]
      rw [coordDeriv_sqActionHD M m Λ₀ Δ₀ hxy.1, coordDeriv_sqActionHD M m Λ₀ Δ hxy.2]
      have hsh1 : freeLatticeGreen (M : ℝ)⁻¹ m 0 = C x x + h x := by
        rw [hC_diag x]; dsimp only [h]; unfold latticeWickShift; ring
      have hsh2 : freeLatticeGreen (M : ℝ)⁻¹ m 0 = C y y + h y := by
        rw [hC_diag y]; dsimp only [h]; unfold latticeWickShift; ring
      have hw1 : wick4Deriv 1 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) =
          ∑ b₁ : Bool, shiftCoeff 1 b₁ * h x ^ shiftHPow 1 b₁ * wickPoly (shiftWickDeg 1 b₁) (C x x) (φ x) := by
        rw [hsh1]; exact wick4Deriv_shift_split (r := 1) le_rfl (by norm_num) (C x x) (h x) (φ x)
      have hw2 : wick4Deriv 1 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ y) =
          ∑ b₂ : Bool, shiftCoeff 1 b₂ * h y ^ shiftHPow 1 b₂ * wickPoly (shiftWickDeg 1 b₂) (C y y) (φ y) := by
        rw [hsh2]; exact wick4Deriv_shift_split (r := 1) le_rfl (by norm_num) (C y y) (h y) (φ y)
      rw [hw1, hw2, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
    · simp_rw [if_neg hxy, mul_zero, Finset.sum_const_zero]
  -- Bound each `bb : Bool × Bool` via `abs_integral_mul_wick_graph_sum_le`
  have hXb_le : ∀ bb : Bool × Bool,
      |∫ φ, A φ * Xb bb φ ∂μ| ≤
        B * (Mf ^ p * bulkShiftL4Bound ^ 2 * freeGreenSqL4Const *
          ((p + 6 : ℕ) : ℝ) ^ (p + 6) * bulkWickLegBound ^ (p + 6)) *
        Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := fun bb => by
    let sqV : Fin (p + 2) → ℤ × ℤ := fun v => if v.1 < p + 1 then Δ₀ else Δ
    let uE : Fin 1 → Fin (p + 2) := fun _ => ⟨p, by omega⟩
    let wE : Fin 1 → Fin (p + 2) := fun _ => ⟨p + 1, by omega⟩
    let KE : Fin 1 → ↥Ω → ↥Ω → ℝ := fun _ x y => latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1
    let hasLoc : Fin (p + 2) → Bool := fun v =>
      if v.1 < p then true else if v.1 = p then decide (shiftHPow 1 bb.1 = 1)
      else decide (shiftHPow 1 bb.2 = 1)
    let locW : Fin (p + 2) → ↥Ω → ℝ := fun v x =>
      if v.1 < p then f x else if v.1 = p then (h x) ^ (shiftHPow 1 bb.1)
      else (h x) ^ (shiftHPow 1 bb.2)
    let d1 := shiftWickDeg 1 bb.1
    let d2 := shiftWickDeg 1 bb.2
    let nL : ℕ := p + d1 + d2
    let vert : Fin nL → Fin (p + 2) := fun a =>
      if ha : a.1 < p then ⟨a.1, by omega⟩
      else if a.1 < p + d1 then ⟨p, by omega⟩
      else ⟨p + 1, by omega⟩
    have hld : ∀ v : Fin (p + 2),
        legDeg vert v = (if v.1 < p then 1 else if v.1 = p then d1 else d2) := fun v => by
      unfold legDeg
      by_cases h1 : v.1 < p
      · rw [if_pos h1]
        have hflt : (Finset.univ.filter fun a : Fin nL => vert a = v) = {⟨v.1, by omega⟩} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, vert]
          constructor
          · intro ha; split_ifs at ha with ha1 ha2
            · exact Fin.ext (by simpa using congrArg Fin.val ha)
            · exfalso; have := congrArg Fin.val ha; dsimp only at this; omega
            · exfalso; have := congrArg Fin.val ha; dsimp only at this; omega
          · rintro rfl; simp [h1]
        rw [hflt, Finset.card_singleton]
      · by_cases h2 : v.1 = p
        · rw [if_neg h1, if_pos h2]
          have hcard : (Finset.univ.filter fun a : Fin nL => vert a = v).card =
              (Finset.univ : Finset (Fin d1)).card :=
            Finset.card_bij (fun a ha => (⟨a.1 - p, by
              have := (Finset.mem_filter.mp ha).2; dsimp only [vert] at this
              split_ifs at this with ha1 ha2
              · exfalso; have := congrArg Fin.val this; dsimp only at this; omega
              · omega
              · exfalso; have := congrArg Fin.val this; dsimp only at this; omega⟩ : Fin d1))
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ ha₁ a₂ ha₂ heq => by
                have hge1 : ¬ a₁.1 < p := fun hlt => by
                  have := (Finset.mem_filter.mp ha₁).2; simp [vert, hlt] at this
                  have := congrArg Fin.val this; dsimp only at this; omega
                have hge2 : ¬ a₂.1 < p := fun hlt => by
                  have := (Finset.mem_filter.mp ha₂).2; simp [vert, hlt] at this
                  have := congrArg Fin.val this; dsimp only at this; omega
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨p + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [vert, show ¬ (p + j.1 < p) by omega, show p + j.1 < p + d1 by omega, ↓reduceDIte, ↓reduceIte]
                exact Fin.ext h2.symm⟩, Fin.ext (by simp)⟩)
          simpa using hcard
        · rw [if_neg h1, if_neg h2]
          have h3 : v.1 = p + 1 := by omega
          have hcard : (Finset.univ.filter fun a : Fin nL => vert a = v).card =
              (Finset.univ : Finset (Fin d2)).card :=
            Finset.card_bij (fun a ha => (⟨a.1 - (p + d1), by
                have hge : ¬ a.1 < p + d1 := fun hlt => by
                  have := (Finset.mem_filter.mp ha).2; simp only [vert] at this
                  split_ifs at this with ha1
                  · have := congrArg Fin.val this; dsimp only at this; omega
                  · have := congrArg Fin.val this; dsimp only at this; omega
                have haLt : a.1 < p + d1 + d2 := a.isLt; omega⟩ : Fin d2))
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ ha₁ a₂ ha₂ heq => by
                have hge1 : ¬ a₁.1 < p + d1 := fun hlt => by
                  have := (Finset.mem_filter.mp ha₁).2; simp only [vert] at this
                  split_ifs at this with ha1
                  · have := congrArg Fin.val this; dsimp only at this; omega
                  · have := congrArg Fin.val this; dsimp only at this; omega
                have hge2 : ¬ a₂.1 < p + d1 := fun hlt => by
                  have := (Finset.mem_filter.mp ha₂).2; simp only [vert] at this
                  split_ifs at this with ha1
                  · have := congrArg Fin.val this; dsimp only at this; omega
                  · have := congrArg Fin.val this; dsimp only at this; omega
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨p + d1 + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [vert, show ¬ (p + d1 + j.1 < p) by omega, show ¬ (p + d1 + j.1 < p + d1) by omega,
                  ↓reduceDIte, ↓reduceIte]
                exact Fin.ext h3.symm⟩, Fin.ext (by simp)⟩)
          simpa using hcard
    have hdeg : ∀ v : Fin (p + 2),
        (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card +
          legDeg vert v + (if hasLoc v then 1 else 0) ≤ 4 := fun v => by
      rw [hld v]
      by_cases h1 : v.1 < p
      · have he0 : (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _ h; rcases h with h | h <;> (have := congrArg Fin.val h; dsimp [uE, wE] at this; omega)
        rw [he0, if_pos h1]; simp only [hasLoc, h1, ↓reduceIte]; omega
      · by_cases h2 : v.1 = p
        · have he1 : (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card ≤ 1 :=
            (Finset.card_le_univ _).trans_eq (by simp)
          rw [if_neg h1, if_pos h2]
          have hloc_eq : (if hasLoc v then 1 else 0) = shiftHPow 1 bb.1 := by
            have hle := shiftHPow_le_one 1 bb.1
            simp only [hasLoc, h2, lt_self_iff_false, ↓reduceIte, decide_eq_true_eq]; split_ifs <;> omega
          rw [hloc_eq]
          have htot := shift_total_deg_le_four (r := 1) le_rfl (by norm_num) bb.1
          dsimp only [d1]; omega
        · have he1 : (Finset.univ.filter fun e : Fin 1 => uE e = v ∨ wE e = v).card ≤ 1 :=
            (Finset.card_le_univ _).trans_eq (by simp)
          rw [if_neg h1, if_neg h2]
          have hloc_eq : (if hasLoc v then 1 else 0) = shiftHPow 1 bb.2 := by
            have hle := shiftHPow_le_one 1 bb.2
            simp only [hasLoc, h1, h2, ↓reduceIte]; simp only [decide_eq_true_eq]; split_ifs <;> omega
          rw [hloc_eq]
          have htot := shift_total_deg_le_four (r := 1) le_rfl (by norm_num) bb.2
          dsimp only [d2]; omega
    have hgraph := abs_integral_mul_wick_graph_sum_le hM hm8 hmδ Λ₀ C hC hC_entry hA_sp hB hA2_le
      sqV (fun v => by dsimp only [sqV]; split_ifs; exact hΔ₀; exact hΔ)
      uE wE (fun _ h => by have := congrArg Fin.val h; dsimp [uE, wE] at this; omega)
      KE hasLoc locW
      (fun v hv x => by
        dsimp only [hasLoc, locW] at hv ⊢
        by_cases h1 : v.1 < p
        · rw [if_pos h1] at hv; cases hv
        · by_cases h2 : v.1 = p
          · rw [if_neg h1, if_pos h2] at hv ⊢
            have hle := shiftHPow_le_one 1 bb.1
            have hne : shiftHPow 1 bb.1 ≠ 1 := by simpa using hv
            have h0 : shiftHPow 1 bb.1 = 0 := by omega
            simp [h0]
          · rw [if_neg h1, if_neg h2] at hv ⊢
            have hle := shiftHPow_le_one 1 bb.2
            have hne : shiftHPow 1 bb.2 ≠ 1 := by simpa using hv
            have h0 : shiftHPow 1 bb.2 = 0 := by omega
            simp [h0])
      vert hdeg
    have hXb_eq : Xb bb = fun φ =>
        ∑ xs : Fin (p + 2) → ↥Ω,
          if ∀ v : Fin (p + 2), sqOf M (xs v).1 = sqV v then
            (∏ v : Fin (p + 2), ((M : ℝ)⁻¹) ^ 2 * locW v (xs v)) *
            (∏ e : Fin 1, KE e (xs (uE e)) (xs (wE e))) *
            (∏ v : Fin (p + 2), wickPoly (legDeg vert v) (C (xs v) (xs v)) (φ (xs v)))
          else 0 := funext fun φ => by
      dsimp only [Xb]
      refine Finset.sum_congr rfl fun xs _ => ?_
      split_ifs
      · simp only [Fin.prod_univ_one, hld]; rfl
      · rfl
    rw [hXb_eq]
    refine hgraph.trans ?_
    have hloc_le : (∏ v ∈ Finset.univ.filter (fun v : Fin (p + 2) => hasLoc v = true),
        sqLocL4 M Λ₀ (sqV v) (locW v)) ≤ Mf ^ p * bulkShiftL4Bound ^ 2 := by
      have hprod_all : (∏ v ∈ Finset.univ.filter (fun v : Fin (p + 2) => hasLoc v = true),
          sqLocL4 M Λ₀ (sqV v) (locW v)) =
          ∏ v : Fin (p + 2), if hasLoc v = true then sqLocL4 M Λ₀ (sqV v) (locW v) else 1 := by
        rw [← Finset.prod_filter]
      rw [hprod_all, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hfirst : (∏ i : Fin p, if hasLoc i.castSucc.castSucc = true then
            sqLocL4 M Λ₀ (sqV i.castSucc.castSucc) (locW i.castSucc.castSucc) else 1) ≤ Mf ^ p := by
        calc _ ≤ ∏ _i : Fin p, Mf := Finset.prod_le_prod (fun _ _ => by split_ifs <;> [exact sqLocL4_nonneg ..; exact zero_le_one]) fun i _ => by
              simp only [hasLoc, Fin.val_castSucc, i.isLt, Nat.lt_succ_of_lt i.isLt, ↓reduceIte, sqV, locW]
              exact sqLocL4_le_of_bound hM hΔ₀ (by linarith) hf_bd
          _ = Mf ^ p := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmid : (if hasLoc (Fin.last p).castSucc = true then
            sqLocL4 M Λ₀ (sqV (Fin.last p).castSucc) (locW (Fin.last p).castSucc) else 1) ≤ bulkShiftL4Bound := by
        split_ifs with hl
        · have hhp : shiftHPow 1 bb.1 = 1 := by simpa [hasLoc] using hl
          have hlw : locW (Fin.last p).castSucc = h := funext fun x => by simp [locW, hhp]
          have hsq : sqV (Fin.last p).castSucc = Δ₀ := by simp [sqV]
          rw [hlw, hsq]; exact sqLocL4_wickShift_le hM hm1 hmδ hΔ₀
        · exact one_le_bulkShiftL4Bound
      have hlast : (if hasLoc (Fin.last (p + 1)) = true then
            sqLocL4 M Λ₀ (sqV (Fin.last (p + 1))) (locW (Fin.last (p + 1))) else 1) ≤ bulkShiftL4Bound := by
        split_ifs with hl
        · have hhp : shiftHPow 1 bb.2 = 1 := by
            have hne : ¬ (p + 1 < p) := by omega
            simpa [hasLoc, hne] using hl
          have hlw : locW (Fin.last (p + 1)) = h := funext fun x => by
            have hne : ¬ (p + 1 < p) := by omega
            simp [locW, hne, hhp]
          have hsq : sqV (Fin.last (p + 1)) = Δ := by simp [sqV]
          rw [hlw, hsq]; exact sqLocL4_wickShift_le hM hm1 hmδ hΔ
        · exact one_le_bulkShiftL4Bound
      have h12 := mul_le_mul hfirst hmid (by split_ifs <;> [exact sqLocL4_nonneg ..; exact zero_le_one])
        (pow_nonneg (by linarith) _)
      have h123 := mul_le_mul h12 hlast (by split_ifs <;> [exact sqLocL4_nonneg ..; exact zero_le_one])
        (mul_nonneg (pow_nonneg (by linarith) _) (le_trans zero_le_one one_le_bulkShiftL4Bound))
      exact h123.trans_eq (by ring)
    have hedge_le : (∏ e : Fin 1, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ≤
        freeGreenSqL4Const * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
      rw [Fin.prod_univ_one]
      have hsq1 : sqV (uE 0) = Δ₀ := by simp [sqV, uE]
      have hsq2 : sqV (wE 0) = Δ := by simp [sqV, wE]
      rw [hsq1, hsq2]
      refine (sqPairL4_dirichlet_le hM hm1 hmδ hΔ₀ hΔ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_self freeGreenSqL4Const_pos.le (Real.one_le_sqrt.mpr hm1)) (Real.exp_pos _).le
    have hnL_le : nL ≤ p + 6 := by
      dsimp only [nL, d1, d2]; have := shiftWickDeg_le_three 1 bb.1; have := shiftWickDeg_le_three 1 bb.2; omega
    have hlegs_le : (∏ a : Fin nL,
        ((Finset.univ.filter fun a' : Fin nL => sqV (vert a') = sqV (vert a)).card : ℝ)) ≤
        ((p + 6 : ℕ) : ℝ) ^ (p + 6) := by
      calc _ ≤ ∏ _a : Fin nL, ((p + 6 : ℕ) : ℝ) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun _ _ => by
              exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin nL)).trans hnL_le
        _ = ((p + 6 : ℕ) : ℝ) ^ nL := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ((p + 6 : ℕ) : ℝ) ^ (p + 6) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p + 6)) hnL_le
    have hsqrt_le : (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nL ≤ bulkWickLegBound ^ (p + 6) := by
      have hb1 : Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m) ≤ bulkWickLegBound :=
        (Real.sqrt_le_sqrt (div_le_self (by positivity [freeGreenSqL4Const_pos.le]) (Real.one_le_sqrt.mpr hm1))).trans
          (le_max_right _ _)
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb1 nL).trans (pow_le_pow_right₀ one_le_bulkWickLegBound hnL_le)
    have hnn1 : 0 ≤ B * (Mf ^ p * bulkShiftL4Bound ^ 2) :=
      mul_nonneg hB (mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hloc_le hB
    have h2 := mul_le_mul h1 hedge_le (Finset.prod_nonneg fun _ _ => sqPairL4_nonneg ..) hnn1
    have h3 := mul_le_mul h2 hlegs_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (mul_nonneg hnn1 (mul_nonneg freeGreenSqL4Const_pos.le (Real.exp_pos _).le))
    have h4 := mul_le_mul h3 hsqrt_le (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg (mul_nonneg hnn1 (mul_nonneg freeGreenSqL4Const_pos.le (Real.exp_pos _).le)) (by positivity))
    exact h4.trans_eq (by ring)
  rw [hsum_eq]
  calc |∑ bb : Bool × Bool, (shiftCoeff 1 bb.1 * shiftCoeff 1 bb.2) * ∫ φ, A φ * Xb bb φ ∂μ|
      ≤ ∑ bb : Bool × Bool, |shiftCoeff 1 bb.1| * |shiftCoeff 1 bb.2| * |∫ φ, A φ * Xb bb φ ∂μ| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun bb _ => by rw [abs_mul, abs_mul])
    _ ≤ ∑ _bb : Bool × Bool, (24 * 24 : ℝ) *
          (B * (Mf ^ p * bulkShiftL4Bound ^ 2 * freeGreenSqL4Const *
            ((p + 6 : ℕ) : ℝ) ^ (p + 6) * bulkWickLegBound ^ (p + 6)) *
          Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ))) :=
        Finset.sum_le_sum fun bb _ =>
          mul_le_mul (mul_le_mul (abs_shiftCoeff_le 1 bb.1) (abs_shiftCoeff_le 1 bb.2) (abs_nonneg _) (by norm_num))
            (hXb_le bb) (abs_nonneg _) (by norm_num)
    _ = B * oneStepBulkConst p Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        unfold oneStepBulkConst; push_cast; ring

end

end SymmetryPhysics.QFT2D.Phi42D
