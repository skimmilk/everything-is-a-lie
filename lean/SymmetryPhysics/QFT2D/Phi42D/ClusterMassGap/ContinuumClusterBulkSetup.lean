/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterDoubledGraph
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterTreeSlots

/-!
# Bulk Activity Constants, Square Bounds, and Graph-Integral Collapse

Defines the `(M, Λ₀, m, lam)`-free bulk polymer activity constants, proves the single-square
`L⁴` and `L²` bounds (`sqPairL4_dirichlet_le`, `sqLocL4_wickShift_le`, `blockBulkW_L2_le`),
and collapses a single `(P, b)` Faà di Bruno / Wick-shift sum `bulkTermSum` into a single
site-summed Wick-graph integral `bulkTermSum_eq_graphIntegral`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Explicit `(M, Λ₀, m, lam)`-Free Activity Constants and Square Bounds -/

/-- Uniform upper bound on the local Wick-shift `L⁴` norm for `m ≥ 1`. -/
def bulkShiftL4Bound : ℝ := max 1 (wickShiftL4Const ^ ((1 : ℝ) / 4))

/-- Uniform upper bound on the per-Wick-leg Hafnian factor for `m ≥ 1`. -/
def bulkWickLegBound : ℝ := max 1 (Real.sqrt (50 * freeGreenSqL4Const))

/-- Per-square degree base constant crushed by `deg_pow_mul_exp_sum_gridDist_le`. -/
def bulkDegBase : ℝ := max 1 (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27)

/-- Per-vertex constant combining degree crushing, `L²` stability, and `sqZ0⁻¹`. -/
def bulkVertConst : ℝ :=
  degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst) *
    Real.exp (3 * wickShiftL2Const)

/-- Explicit `(M, Λ₀, m, lam)`-free bulk tree-edge activity constant. -/
def bulkActConst : ℝ := freeGreenSqL4Const * bulkVertConst ^ 2

theorem one_le_bulkShiftL4Bound : 1 ≤ bulkShiftL4Bound := le_max_left _ _

theorem one_le_bulkWickLegBound : 1 ≤ bulkWickLegBound := le_max_left _ _

theorem one_le_bulkDegBase : 1 ≤ bulkDegBase := le_max_left _ _

theorem one_le_bulkVertConst : 1 ≤ bulkVertConst := by
  unfold bulkVertConst
  have h1 : 1 ≤ degCrushConst bulkDegBase (1 / 4) := one_le_degCrushConst one_le_bulkDegBase
  have h2 : 1 ≤ max 1 (Real.sqrt sqNeuStabConst) := le_max_left _ _
  have h3 : 1 ≤ Real.exp (3 * wickShiftL2Const) :=
    Real.one_le_exp (by positivity [wickShiftL2Const_pos.le])
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

theorem bulkActConst_pos : 0 < bulkActConst := by
  unfold bulkActConst
  have h1 := freeGreenSqL4Const_pos
  have h2 : (0 : ℝ) < bulkVertConst := lt_of_lt_of_le zero_lt_one one_le_bulkVertConst
  positivity

theorem shiftHPow_le_one (r : ℕ) (b : Bool) : shiftHPow r b ≤ 1 := by
  unfold shiftHPow; split <;> decide

theorem shiftWickDeg_le_three (r : ℕ) (b : Bool) : shiftWickDeg r b ≤ 3 := by
  unfold shiftWickDeg; split <;> decide

theorem prod_const_pow_eq_pow_sum {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℕ) :
    (∏ a ∈ s, c ^ (f a)) = c ^ (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

theorem sqPairL4_dirichlet_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) {Λ₀ : Finset (ℤ × ℤ)} {Δ₁ Δ₂ : ℤ × ℤ}
    (h1 : Δ₁ ∈ Λ₀) (h2 : Δ₂ ∈ Λ₀) :
    sqPairL4 M Λ₀ Δ₁ Δ₂
      (fun x y => latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1) ≤
      (freeGreenSqL4Const / Real.sqrt m) * Real.exp (-(m / 8) * (gridDist Δ₁ Δ₂ : ℝ)) := by
  have hδ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  unfold sqPairL4
  have hpt : ∀ p : ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
      |latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) p.1.1 p.2.1| ^ 4 ≤
        freeLatticeGreen (M : ℝ)⁻¹ m (p.1.1 - p.2.1) ^ 4 := fun p => by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    rw [abs_of_nonneg (latticeDirichletGreen_nonneg hδ hm _ _ _)]
    exact latticeDirichletGreen_le_free hδ hm _ _ _
  have : IsProbabilityMeasure (sqUnifMeasure M Λ₀ Δ₁) := isProbabilityMeasure_sqUnifMeasure hM h1
  have : IsProbabilityMeasure (sqUnifMeasure M Λ₀ Δ₂) := isProbabilityMeasure_sqUnifMeasure hM h2
  have hint := integral_mono
    (Integrable.of_finite (μ := (sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂)))
    (Integrable.of_finite (μ := (sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂))) hpt
  have hnn : 0 ≤ ∫ p : ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
      |latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) p.1.1 p.2.1| ^ 4
      ∂((sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂)) :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 4
  exact (Real.rpow_le_rpow hnn hint (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
    (freeLatticeGreen_sqUnif_l4_le hM hm1 hmδ h1 h2)

theorem sqLocL4_wickShift_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) {Λ₀ : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    sqLocL4 M Λ₀ Δ (fun x => latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ≤
      bulkShiftL4Bound := by
  have hm_ge : (1 : ℝ) ≤ m ^ ((1 : ℝ) / 4) := Real.one_le_rpow hm1 (by norm_num)
  calc sqLocL4 M Λ₀ Δ (fun x => latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1)
      ≤ wickShiftL4Const ^ ((1 : ℝ) / 4) / m ^ ((1 : ℝ) / 4) := wickShift_sqUnif_l4_le hM hm1 hmδ hΔ
    _ ≤ wickShiftL4Const ^ ((1 : ℝ) / 4) :=
        div_le_self (Real.rpow_nonneg wickShiftL4Const_pos.le _) hm_ge
    _ ≤ bulkShiftL4Bound := le_max_right _ _

theorem blockBulkW_L2_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {γ : Finset (ℤ × ℤ)} (hγ : γ ⊆ Λ₀)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) :
    ∫ φ, (blockBulkW M m Λ₀ lam γ φ) ^ 2 ∂gaussianMeasureOfCov C hC ≤
      ((max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card) ^ 2 := by
  have hsq : (fun φ => (blockBulkW M m Λ₀ lam γ φ) ^ 2) =
      fun φ => Real.exp (-(2 * lam) * ∑ Δ ∈ γ, sqActionHD M m Λ₀ Δ φ) := funext fun φ => by
    unfold blockBulkW bulkW
    rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Finset.mul_sum]
    congr 1; push_cast; ring
  rw [hsq]
  have hbd := (bkar_exp_action_le_stab_pow hM hm1 hmδ Λ₀ hγ
    (by linarith : (0 : ℝ) ≤ 2 * lam) (by linarith : 2 * lam ≤ 2) hC hC_le hC_diag).2
  calc ∫ φ, Real.exp (-(2 * lam) * ∑ Δ ∈ γ, sqActionHD M m Λ₀ Δ φ) ∂gaussianMeasureOfCov C hC
      ≤ sqNeuStabConst ^ γ.card := hbd
    _ = ((Real.sqrt sqNeuStabConst) ^ γ.card) ^ 2 := by
        rw [← pow_mul, mul_comm γ.card 2, pow_mul, Real.sq_sqrt sqNeuStabConst_pos.le]
    _ ≤ ((max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card) ^ 2 := by
        gcongr; exact le_max_right _ _

/-! ### 2. Named Single-`(P, b)` Term and Graph-Integral Collapse -/

/-- Single `(P, b)` Faà di Bruno / Wick-shift contribution to `treeExpect` on `toSingletons γ`. -/
def bulkTermSum (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (γ : Finset (ℤ × ℤ)) (Δ₀ : ℤ × ℤ)
    (p : ↥(toSingletons γ) → ↥(toSingletons γ))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (P : ∀ u : ↥(toSingletons γ), FaaPart (treeIncSlots (toSingletons γ) {Δ₀} p u).length)
    (b : ∀ u : ↥(toSingletons γ), Fin (P u).nVert → Bool) : ℝ :=
  ∑ edgeSites : ↥((toSingletons γ).erase {Δ₀}) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
    if ∀ e : ↥((toSingletons γ).erase {Δ₀}),
        sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
        sqOf M (edgeSites e).2.1 ∈ e.1 then
      (∏ e : ↥((toSingletons γ).erase {Δ₀}),
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
      ∫ φ, blockBulkW M m Λ₀ lam γ φ *
        (∏ u : ↥(toSingletons γ), ∏ v : Fin (P u).nVert,
          ∑ x : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 = singSq u ∧
                ∀ a : Fin (treeIncSlots (toSingletons γ) {Δ₀} p u).length, (P u).assign a = v →
                  (let s := (treeIncSlots (toSingletons γ) {Δ₀} p u).get a
                    if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
              ((-lam) * shiftCoeff ((P u).deg v) (b u v)) *
              (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
                (shiftHPow ((P u).deg v) (b u v))) *
              wickPoly (shiftWickDeg ((P u).deg v) (b u v)) (C x x) (φ x)
            else 0)
        ∂gaussianMeasureOfCov C hC
    else 0

/-- Collapses `bulkTermSum` into `coeff * ∫ φ, blockBulkW γ φ * X φ ∂μ_C` over unconstrained vertex sites. -/
theorem bulkTermSum_eq_graphIntegral {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)} {lam : ℝ} (hlam0 : 0 ≤ lam)
    {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ}
    (p : ↥(toSingletons γ) → ↥(toSingletons γ))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (P : ∀ u : ↥(toSingletons γ), FaaPart (treeIncSlots (toSingletons γ) {Δ₀} p u).length)
    (b : ∀ u : ↥(toSingletons γ), Fin (P u).nVert → Bool)
    {nV nE : ℕ}
    (eV : Fin nV ≃ Σ u : ↥(toSingletons γ), Fin (P u).nVert)
    (eE : Fin nE ≃ ↥((toSingletons γ).erase {Δ₀}))
    (wdegOf : Fin nV → ℕ)
    (hwdeg : ∀ w : Fin nV, wdegOf w = shiftWickDeg ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2)) :
    let V := toSingletons γ
    let B₀ : Finset (ℤ × ℤ) := {Δ₀}
    let slotVert : ↥(V.erase B₀) × Bool → Σ u : ↥V, Fin (P u).nVert := fun s =>
      let ia := (treeSlotEquiv V B₀ p).symm s
      ⟨ia.1, (P ia.1).assign ia.2⟩
    let uE : Fin nE → Fin nV := fun e => eV.symm (slotVert (eE e, true))
    let wE : Fin nE → Fin nV := fun e => eV.symm (slotVert (eE e, false))
    let locW : Fin nV → ↥(unionUnitSquares M Λ₀) → ℝ := fun w x =>
      (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
        (shiftHPow ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2))
    let coeff : ℝ := ∏ u : ↥V, ∏ v : Fin (P u).nVert, (-lam) * shiftCoeff ((P u).deg v) (b u v)
    bulkTermSum M m Λ₀ lam γ Δ₀ p C hC P b =
      coeff * ∫ φ, blockBulkW M m Λ₀ lam γ φ *
        (∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
          if ∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1 then
            (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
            (∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
              (x (uE e)).1 (x (wE e)).1) *
            (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
          else 0)
        ∂gaussianMeasureOfCov C hC := by
  intro V B₀ slotVert uE wE locW coeff
  unfold bulkTermSum
  rw [← integral_const_mul]
  have hsp_blk : IsSmoothPoly (blockBulkW M m Λ₀ lam γ) := isSmoothPoly_blockBulkW M m Λ₀ hlam0 γ
  have hint_es : ∀ edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
      Integrable (fun φ =>
        if ∀ e : ↥(V.erase B₀),
            sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
            sqOf M (edgeSites e).2.1 ∈ e.1 then
          (∏ e : ↥(V.erase B₀),
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
          (blockBulkW M m Λ₀ lam γ φ *
            (∏ u : ↥V, ∏ v : Fin (P u).nVert,
              ∑ x : ↥(unionUnitSquares M Λ₀),
                if sqOf M x.1 = singSq u ∧
                    ∀ a : Fin (treeIncSlots V B₀ p u).length, (P u).assign a = v →
                      (let s := (treeIncSlots V B₀ p u).get a
                        if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                  ((-lam) * shiftCoeff ((P u).deg v) (b u v)) *
                  (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
                    (shiftHPow ((P u).deg v) (b u v))) *
                  wickPoly (shiftWickDeg ((P u).deg v) (b u v)) (C x x) (φ x)
                else 0))
        else 0) (gaussianMeasureOfCov C hC) := fun edgeSites => by
    by_cases hc : ∀ e : ↥(V.erase B₀),
        sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
        sqOf M (edgeSites e).2.1 ∈ e.1
    · simp_rw [if_pos hc]
      have hsp : IsSmoothPoly (fun φ =>
          (∏ e : ↥(V.erase B₀),
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
          (blockBulkW M m Λ₀ lam γ φ *
            (∏ u : ↥V, ∏ v : Fin (P u).nVert,
              ∑ x : ↥(unionUnitSquares M Λ₀),
                if sqOf M x.1 = singSq u ∧
                    ∀ a : Fin (treeIncSlots V B₀ p u).length, (P u).assign a = v →
                      (let s := (treeIncSlots V B₀ p u).get a
                        if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                  ((-lam) * shiftCoeff ((P u).deg v) (b u v)) *
                  (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
                    (shiftHPow ((P u).deg v) (b u v))) *
                  wickPoly (shiftWickDeg ((P u).deg v) (b u v)) (C x x) (φ x)
                else 0))) :=
        (hsp_blk.mul (IsSmoothPoly.finsetProd Finset.univ fun u _ =>
          IsSmoothPoly.finsetProd Finset.univ fun v _ =>
            IsSmoothPoly.finsetSum Finset.univ fun x _ => by
              split_ifs
              · exact (isSmoothPoly_wickPoly_eval _ _ x).const_mul _
              · exact isSmoothPoly_const 0)).const_mul _
      exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
    · simp_rw [if_neg hc]; exact integrable_zero _ _ _
  have hpull : ∀ edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
      (if ∀ e : ↥(V.erase B₀),
          sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
          sqOf M (edgeSites e).2.1 ∈ e.1 then
        (∏ e : ↥(V.erase B₀),
          latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
        ∫ φ, blockBulkW M m Λ₀ lam γ φ *
          (∏ u : ↥V, ∏ v : Fin (P u).nVert,
            ∑ x : ↥(unionUnitSquares M Λ₀),
              if sqOf M x.1 = singSq u ∧
                  ∀ a : Fin (treeIncSlots V B₀ p u).length, (P u).assign a = v →
                    (let s := (treeIncSlots V B₀ p u).get a
                      if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                ((-lam) * shiftCoeff ((P u).deg v) (b u v)) *
                (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
                  (shiftHPow ((P u).deg v) (b u v))) *
                wickPoly (shiftWickDeg ((P u).deg v) (b u v)) (C x x) (φ x)
              else 0)
          ∂gaussianMeasureOfCov C hC
      else 0) =
      ∫ φ, (if ∀ e : ↥(V.erase B₀),
          sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
          sqOf M (edgeSites e).2.1 ∈ e.1 then
        (∏ e : ↥(V.erase B₀),
          latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
        (blockBulkW M m Λ₀ lam γ φ *
          (∏ u : ↥V, ∏ v : Fin (P u).nVert,
            ∑ x : ↥(unionUnitSquares M Λ₀),
              if sqOf M x.1 = singSq u ∧
                  ∀ a : Fin (treeIncSlots V B₀ p u).length, (P u).assign a = v →
                    (let s := (treeIncSlots V B₀ p u).get a
                      if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                ((-lam) * shiftCoeff ((P u).deg v) (b u v)) *
                (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
                  (shiftHPow ((P u).deg v) (b u v))) *
                wickPoly (shiftWickDeg ((P u).deg v) (b u v)) (C x x) (φ x)
              else 0))
      else 0) ∂gaussianMeasureOfCov C hC := fun edgeSites => by
    by_cases hc : ∀ e : ↥(V.erase B₀),
        sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
        sqOf M (edgeSites e).2.1 ∈ e.1
    · simp_rw [if_pos hc]; rw [integral_const_mul]
    · simp_rw [if_neg hc]; rw [integral_zero]
  rw [Finset.sum_congr rfl fun edgeSites _ => hpull edgeSites]
  rw [← integral_finsetSum Finset.univ fun edgeSites _ => hint_es edgeSites]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  have hprod_sum : ∀ edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
      (∏ u : ↥V, ∏ v : Fin (P u).nVert,
        ∑ x : ↥(unionUnitSquares M Λ₀),
          if sqOf M x.1 = singSq u ∧
              ∀ a : Fin (treeIncSlots V B₀ p u).length, (P u).assign a = v →
                (let s := (treeIncSlots V B₀ p u).get a
                  if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
            ((-lam) * shiftCoeff ((P u).deg v) (b u v)) *
            (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
              (shiftHPow ((P u).deg v) (b u v))) *
            wickPoly (shiftWickDeg ((P u).deg v) (b u v)) (C x x) (φ x)
          else 0) =
      coeff * ∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
        if (∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1) ∧
            (∀ e : ↥(V.erase B₀), (edgeSites e).1 = x (uE (eE.symm e)) ∧
              (edgeSites e).2 = x (wE (eE.symm e))) then
          (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
          (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
        else 0 := fun edgeSites => by
    let gVert : (Σ u : ↥V, Fin (P u).nVert) → ℝ := fun uv =>
      ∑ x : ↥(unionUnitSquares M Λ₀),
        if sqOf M x.1 = singSq uv.1 ∧
            ∀ a : Fin (treeIncSlots V B₀ p uv.1).length, (P uv.1).assign a = uv.2 →
              (let s := (treeIncSlots V B₀ p uv.1).get a
                if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
          ((-lam) * shiftCoeff ((P uv.1).deg uv.2) (b uv.1 uv.2)) *
          (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
            (shiftHPow ((P uv.1).deg uv.2) (b uv.1 uv.2))) *
          wickPoly (shiftWickDeg ((P uv.1).deg uv.2) (b uv.1 uv.2)) (C x x) (φ x)
        else 0
    have hreidx : (∏ u : ↥V, ∏ v : Fin (P u).nVert, gVert ⟨u, v⟩) = ∏ w : Fin nV, gVert (eV w) := by
      rw [← Fintype.prod_sigma (f := gVert)]
      exact (Fintype.prod_equiv eV (fun w => gVert (eV w)) gVert fun _ => rfl).symm
    change (∏ u : ↥V, ∏ v : Fin (P u).nVert, gVert ⟨u, v⟩) = _
    rw [hreidx]
    dsimp only [gVert]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcond : (∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1 ∧
        ∀ a : Fin (treeIncSlots V B₀ p (eV w).1).length, (P (eV w).1).assign a = (eV w).2 →
          (let s := (treeIncSlots V B₀ p (eV w).1).get a
            if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x w) ↔
        ((∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1) ∧
          ∀ e : ↥(V.erase B₀), (edgeSites e).1 = x (uE (eE.symm e)) ∧
            (edgeSites e).2 = x (wE (eE.symm e))) := by
      constructor
      · intro h
        refine ⟨fun w => (h w).1, fun e => ⟨?_, ?_⟩⟩
        · rcases hia : (treeSlotEquiv V B₀ p).symm (e, true) with ⟨u', a'⟩
          have hget : (treeIncSlots V B₀ p u').get a' = (e, true) := by
            have := (treeSlotEquiv V B₀ p).apply_symm_apply (e, true)
            simpa [treeSlotEquiv_apply, hia] using this
          set w0 : Fin nV := eV.symm ⟨u', (P u').assign a'⟩
          have hw0 : eV w0 = ⟨u', (P u').assign a'⟩ := eV.apply_symm_apply _
          have hstep : (let s := (treeIncSlots V B₀ p u').get a'
              if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x w0 := by
            have h2 := (h w0).2; rw [hw0] at h2; exact h2 a' rfl
          rw [hget] at hstep
          have huE : uE (eE.symm e) = w0 := by
            dsimp only [uE, slotVert, w0]; rw [eE.apply_symm_apply, hia]
          simpa [huE] using hstep
        · rcases hia : (treeSlotEquiv V B₀ p).symm (e, false) with ⟨u', a'⟩
          have hget : (treeIncSlots V B₀ p u').get a' = (e, false) := by
            have := (treeSlotEquiv V B₀ p).apply_symm_apply (e, false)
            simpa [treeSlotEquiv_apply, hia] using this
          set w0 : Fin nV := eV.symm ⟨u', (P u').assign a'⟩
          have hw0 : eV w0 = ⟨u', (P u').assign a'⟩ := eV.apply_symm_apply _
          have hstep : (let s := (treeIncSlots V B₀ p u').get a'
              if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x w0 := by
            have h2 := (h w0).2; rw [hw0] at h2; exact h2 a' rfl
          rw [hget] at hstep
          have hwE : wE (eE.symm e) = w0 := by
            dsimp only [wE, slotVert, w0]; rw [eE.apply_symm_apply, hia]
          simpa [hwE] using hstep
      · rintro ⟨hsq, hes⟩ w
        refine ⟨hsq w, fun a ha => ?_⟩
        set s := (treeIncSlots V B₀ p (eV w).1).get a
        have hsymm : (treeSlotEquiv V B₀ p).symm s = ⟨(eV w).1, a⟩ :=
          (treeSlotEquiv V B₀ p).symm_apply_apply ⟨(eV w).1, a⟩
        have hsv : slotVert s = eV w := by
          dsimp only [slotVert]; rw [hsymm]; exact Sigma.ext rfl (heq_of_eq ha)
        cases hb : s.2 with
        | true =>
          have hs_eq : s = (s.1, true) := Prod.ext rfl hb
          have h1 := (hes s.1).1
          simp only [hb, ↓reduceIte, uE, eE.apply_symm_apply, ← hs_eq, hsv, eV.symm_apply_apply] at h1 ⊢
          exact h1
        | false =>
          have hs_eq : s = (s.1, false) := Prod.ext rfl hb
          have h2 := (hes s.1).2
          simp only [hb, Bool.false_eq_true, ↓reduceIte, wE, eE.apply_symm_apply, ← hs_eq, hsv,
            eV.symm_apply_apply] at h2 ⊢
          exact h2
    by_cases hc : (∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1) ∧
        (∀ e : ↥(V.erase B₀), (edgeSites e).1 = x (uE (eE.symm e)) ∧
          (edgeSites e).2 = x (wE (eE.symm e)))
    · rw [if_pos hc]
      have hpt : ∀ w : Fin nV,
          (if sqOf M (x w).1 = singSq (eV w).1 ∧
              ∀ a : Fin (treeIncSlots V B₀ p (eV w).1).length, (P (eV w).1).assign a = (eV w).2 →
                (let s := (treeIncSlots V B₀ p (eV w).1).get a
                  if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x w then
            ((-lam) * shiftCoeff ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2)) *
            (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (x w).1) ^
              (shiftHPow ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2))) *
            wickPoly (shiftWickDeg ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2))
              (C (x w) (x w)) (φ (x w))
          else 0) =
          ((-lam) * shiftCoeff ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2)) *
          (((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
          wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)) := fun w => by
        rw [if_pos (hcond.mpr hc w), hwdeg w]
      rw [Finset.prod_congr rfl fun w _ => hpt w, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hcoeff_eq : (∏ w : Fin nV, (-lam) * shiftCoeff ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2)) =
          coeff := by
        dsimp only [coeff]
        rw [← Fintype.prod_sigma (f := fun uv : (Σ u : ↥V, Fin (P u).nVert) =>
          (-lam) * shiftCoeff ((P uv.1).deg uv.2) (b uv.1 uv.2))]
        exact Fintype.prod_equiv eV _ _ fun _ => rfl
      rw [hcoeff_eq, mul_assoc]
    · rw [if_neg hc, mul_zero]
      have hnot : ¬ ∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1 ∧
          ∀ a : Fin (treeIncSlots V B₀ p (eV w).1).length, (P (eV w).1).assign a = (eV w).2 →
            (let s := (treeIncSlots V B₀ p (eV w).1).get a
              if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x w := fun h => hc (hcond.mp h)
      push Not at hnot
      obtain ⟨w₀, hw₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ w₀) (if_neg fun h => by
        obtain ⟨a, ha1, ha2⟩ := hw₀ h.1; exact ha2 (h.2 a ha1))
  simp_rw [hprod_sum]
  have hswap : ∀ edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
      (if ∀ e : ↥(V.erase B₀),
          sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
          sqOf M (edgeSites e).2.1 ∈ e.1 then
        (∏ e : ↥(V.erase B₀),
          latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
        (blockBulkW M m Λ₀ lam γ φ *
          (coeff * ∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
            if (∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1) ∧
                (∀ e : ↥(V.erase B₀), (edgeSites e).1 = x (uE (eE.symm e)) ∧
                  (edgeSites e).2 = x (wE (eE.symm e))) then
              (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
              (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
            else 0))
      else 0) =
      ∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
        if (∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1) ∧
            edgeSites = (fun e => (x (uE (eE.symm e)), x (wE (eE.symm e)))) then
          coeff * (blockBulkW M m Λ₀ lam γ φ *
            ((∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
              (∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
                (x (uE e)).1 (x (wE e)).1) *
              (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))))
        else 0 := fun edgeSites => by
    by_cases hmem : ∀ e : ↥(V.erase B₀),
        sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
        sqOf M (edgeSites e).2.1 ∈ e.1
    · rw [if_pos hmem, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hfeq : (∀ e : ↥(V.erase B₀), (edgeSites e).1 = x (uE (eE.symm e)) ∧
          (edgeSites e).2 = x (wE (eE.symm e))) ↔
          edgeSites = fun e => (x (uE (eE.symm e)), x (wE (eE.symm e))) :=
        ⟨fun h => funext fun e => Prod.ext (h e).1 (h e).2,
          fun h e => by rw [h]; exact ⟨rfl, rfl⟩⟩
      by_cases hxe : (∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1) ∧
          edgeSites = fun e => (x (uE (eE.symm e)), x (wE (eE.symm e)))
      · rw [if_pos ⟨hxe.1, hfeq.mpr hxe.2⟩, if_pos hxe]
        have hG : (∏ e : ↥(V.erase B₀),
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
                (edgeSites e).1.1 (edgeSites e).2.1) =
            ∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
              (x (uE e)).1 (x (wE e)).1 := by
          rw [hxe.2]
          exact (Fintype.prod_equiv eE _ _ fun e => by simp).symm
        rw [hG]; ring
      · rw [if_neg (fun ⟨h1, h2⟩ => hxe ⟨h1, hfeq.mp h2⟩), if_neg hxe, mul_zero]
    · rw [if_neg hmem]; symm
      refine Finset.sum_eq_zero fun x _ => if_neg fun ⟨hsq, heq⟩ => hmem fun e => ?_
      rw [heq]; dsimp only
      constructor
      · rw [hsq (uE (eE.symm e))]
        have h1 : singSq (eV (uE (eE.symm e))).1 = singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩) := by
          dsimp only [uE, slotVert]; rw [eV.apply_symm_apply, eE.apply_symm_apply]
          congr 1; exact treeSlotEquiv_symm_fst_true V B₀ p e
        rw [h1, singSq_eq_block (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩)]; exact Finset.mem_singleton_self _
      · rw [hsq (wE (eE.symm e))]
        have h2 : singSq (eV (wE (eE.symm e))).1 = singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
          dsimp only [wE, slotVert]; rw [eV.apply_symm_apply, eE.apply_symm_apply]
          congr 1; exact treeSlotEquiv_symm_fst_false V B₀ p e
        have hb : (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : ↥V).1 =
            {singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩} :=
          singSq_eq_block ⟨e.1, Finset.mem_of_mem_erase e.2⟩
        change singSq (eV (wE (eE.symm e))).1 ∈ (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : ↥V).1
        rw [hb, h2]; exact Finset.mem_singleton_self _
  simp_rw [hswap]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hsq : ∀ w : Fin nV, sqOf M (x w).1 = singSq (eV w).1
  · rw [if_pos hsq]
    rw [Finset.sum_eq_single (fun e => (x (uE (eE.symm e)), x (wE (eE.symm e))))
      (fun _ _ hne => if_neg fun h => hne h.2) (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos ⟨hsq, rfl⟩]
  · rw [if_neg hsq, mul_zero, mul_zero]
    exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hsq h.1

end

end SymmetryPhysics.QFT2D.Phi42D
