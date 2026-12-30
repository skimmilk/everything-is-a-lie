/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.AdjSwap4D

/-!
# Adjacent-Point Swap Symmetry on an Open Euclidean Ball in `ExtendedTube`

Uses Euclidean `(E1)` `SO(4)` rotation invariance (`euclidRot03 (±π/8)`), `(E3)` adjacent-point
permutation invariance (`schwingerDiff4D_adjSwap_inv`), and `SL(2, ℂ) × SL(2, ℂ)` invariance of
`osWightmanExt4D` to establish exact equality:
`osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) ξ) = osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ))`
for every `ξ` in an open Euclidean ball around `localityBaseDiff k`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-- Basepoint Euclidean difference configuration `ξ₀` with `ξ₀ k = (0, 0, 0, 1)` and
`ξ₀ j = (10, 0, 0, 0)` for `j ≠ k`. -/
def localityBaseDiff {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) → Momentum :=
  fun j => if j = k then ![0, 0, 0, 1] else ![10, 0, 0, 0]

private lemma integrable_bump_mul_continuousOn {m : ℕ} {ξ : Fin m → Momentum}
    {ε : ℝ} (hε : 0 < ε) {g : (Fin m → Momentum) → ℂ}
    (hg : ContinuousOn g (Metric.closedBall ξ ε)) :
    Integrable (fun η : Fin m → Momentum =>
      prodSchwartz (fun j => euclidTransTestFn (ξ j) (gevreyBump4D ε hε)) η * g η) volume := by
  let ψ : SchwartzConfig m := prodSchwartz fun j => euclidTransTestFn (ξ j) (gevreyBump4D ε hε)
  let K : Set (Fin m → Momentum) := Metric.closedBall ξ ε
  have hK_comp : IsCompact K := isCompact_closedBall ξ ε
  have hcont : ContinuousOn (fun η => ψ η * g η) K := ψ.continuous.continuousOn.mul hg
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
  have hzero (η : Fin m → Momentum) (hη : η ∉ K) : ψ η = 0 := by
    by_contra hne0
    apply hη; rw [Metric.mem_closedBall, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hε.le).mpr fun j => by
      have hj : euclidTransTestFn (ξ j) (gevreyBump4D ε hε) (η j) ≠ 0 := fun h0 =>
        hne0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      rw [euclidTransTestFn_apply] at hj; by_contra hgt; push Not at hgt; rw [Pi.sub_apply] at hgt
      exact hj (gevreyBump4D_eq_zero_of_norm_ge hε (by linarith))
  have hind : (fun η => ψ η * g η) = K.indicator (fun η => ψ η * g η) := funext fun η => by
    by_cases hη : η ∈ K
    · rw [Set.indicator_of_mem hη]
    · rw [Set.indicator_of_notMem hη, hzero η hη, zero_mul]
  refine ((integrableOn_const (C := max M 0) (hs := hK_comp.measure_lt_top.ne)).integrable_indicator
    hK_comp.measurableSet).mono' ?_ (ae_of_all _ fun η => ?_)
  · change AEStronglyMeasurable (fun η => ψ η * g η) volume
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hK_comp.measurableSet).mpr
      (hcont.aestronglyMeasurable hK_comp.measurableSet)
  · by_cases hη : η ∈ K
    · rw [Set.indicator_of_mem hη]; exact (hM η hη).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hη, hzero η hη, zero_mul, norm_zero]

/-- On an open Euclidean ball around `localityBaseDiff k`, `osWightmanExt4D E (n + 1)` is invariant
under `adjSwapDiffC k`. -/
theorem osWightmanExt4D_eq_on_euclidBall (E : OS1975SchwingerSystem4D) {n : ℕ} (k : Fin (n + 1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ ξ ∈ Metric.ball (localityBaseDiff k) r₀,
        euclidWickOfDiff (n + 1) ξ ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) ∧
        adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ) ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) ∧
        osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) ξ) =
          osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ)) := by
  let θ₀ : ℝ := Real.pi / 8
  have hsin_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp [θ₀]; linarith [Real.pi_pos])
  have hcos_gt : 1 / 2 < Real.cos θ₀ := by
    have h1 : Real.cos (Real.pi / 3) < Real.cos θ₀ :=
      Real.strictAntiOn_cos ⟨by positivity, by dsimp [θ₀]; linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by dsimp [θ₀]; linarith [Real.pi_pos])
    rwa [Real.cos_pi_div_three] at h1
  have hsin_le1 : Real.sin θ₀ ≤ 1 := Real.sin_le_one θ₀
  have hbase1 (j : Fin (n + 1)) : 0 < (euclidRot03Mat (-θ₀) *ᵥ localityBaseDiff k j) 0 := by
    unfold localityBaseDiff; by_cases hjk : j = k
    · rw [if_pos hjk]
      simpa [euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.sin_neg] using hsin_pos
    · rw [if_neg hjk]
      have : (euclidRot03Mat (-θ₀) *ᵥ (![10, 0, 0, 0] : Momentum)) 0 = 10 * Real.cos θ₀ := by
        simp [euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cos_neg]; ring
      rw [this]; linarith
  have hbase2 (j : Fin (n + 1)) : 0 < (euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k (localityBaseDiff k) j)) 0 := by
    unfold adjSwapDiff localityBaseDiff
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos rfl]
      have : (euclidRot03Mat θ₀ *ᵥ -(![0, 0, 0, 1] : Momentum)) 0 = Real.sin θ₀ := by
        simp [euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [this]; exact hsin_pos
    · rw [if_neg hjk]
      by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1
      · rw [if_pos h2, if_neg hjk, if_pos rfl]
        have : (euclidRot03Mat θ₀ *ᵥ ((![10, 0, 0, 0] : Momentum) + ![0, 0, 0, 1])) 0 =
            10 * Real.cos θ₀ - Real.sin θ₀ := by
          simp [euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        rw [this]; linarith
      · rw [if_neg h2, if_neg hjk]
        have : (euclidRot03Mat θ₀ *ᵥ (![10, 0, 0, 0] : Momentum)) 0 = 10 * Real.cos θ₀ := by
          simp [euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        rw [this]; linarith
  let δ₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) =>
      min ((euclidRot03Mat (-θ₀) *ᵥ localityBaseDiff k j) 0)
        ((euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k (localityBaseDiff k) j)) 0)) / 2
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; apply half_pos
    rw [Finset.lt_inf'_iff]; intro j _; exact lt_min (hbase1 j) (hbase2 j)
  let U : Set (Fin (n + 1) → Momentum) :=
    (⋂ j : Fin (n + 1), {ξ | δ₀ < (euclidRot03Mat (-θ₀) *ᵥ ξ j) 0}) ∩
    (⋂ j : Fin (n + 1), {ξ | δ₀ < (euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k ξ j)) 0})
  have hU_open : IsOpen U := by
    refine (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_)
    · exact (continuous_apply 0).comp (((so4CLE (euclidRot03 (-θ₀))).continuous).comp (continuous_apply j))
    · exact (continuous_apply 0).comp (((so4CLE (euclidRot03 θ₀)).continuous).comp
        ((continuous_apply j).comp (adjSwapDiffCLE k).continuous))
  have hbase_mem : localityBaseDiff k ∈ U := by
    refine ⟨Set.mem_iInter.mpr fun j => ?_, Set.mem_iInter.mpr fun j => ?_⟩
    · change δ₀ < (euclidRot03Mat (-θ₀) *ᵥ localityBaseDiff k j) 0
      have hle : 2 * δ₀ ≤ min ((euclidRot03Mat (-θ₀) *ᵥ localityBaseDiff k j) 0)
          ((euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k (localityBaseDiff k) j)) 0) := by
        dsimp only [δ₀]; rw [mul_div_cancel₀ _ two_ne_zero]; exact Finset.inf'_le _ (Finset.mem_univ j)
      linarith [hle.trans (min_le_left _ _)]
    · change δ₀ < (euclidRot03Mat θ₀ *ᵥ adjSwapDiff k (localityBaseDiff k) j) 0
      have hle : 2 * δ₀ ≤ min ((euclidRot03Mat (-θ₀) *ᵥ localityBaseDiff k j) 0)
          ((euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k (localityBaseDiff k) j)) 0) := by
        dsimp only [δ₀]; rw [mul_div_cancel₀ _ two_ne_zero]; exact Finset.inf'_le _ (Finset.mem_univ j)
      linarith [hle.trans (min_le_right _ _)]
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (localityBaseDiff k) hbase_mem
  have hmem1 {ξ : Fin (n + 1) → Momentum} (hξ : ξ ∈ Metric.ball (localityBaseDiff k) r₀) :
      euclidWickOfDiff (n + 1) ξ ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) := by
    have hUξ := (hball_sub hξ).1
    refine ⟨complexBoost03SL2C (θ₀ : ℂ), complexBoost03SL2C (θ₀ : ℂ), ?_⟩
    have hact : complexLorentzActConfig (sl2cPairToComplexLorentz (complexBoost03SL2C (θ₀ : ℂ),
        complexBoost03SL2C (θ₀ : ℂ))) (euclidWickOfDiff (n + 1) ξ) =
        euclidWickOfDiff (n + 1) (fun j => euclidRot03Mat (-θ₀) *ᵥ ξ j) := by
      rw [← complexBoost03_euclidWickOfDiff (n + 1) θ₀ ξ]
      unfold sl2cPairActConfig complexBoost03Pair; rw [sl2cTransInv_complexBoost03]
    rw [hact]
    exact euclidWickOfDiff_mem_forwardTube fun j => lt_trans hδ₀_pos (Set.mem_iInter.mp hUξ j)
  have hmem2 {ξ : Fin (n + 1) → Momentum} (hξ : ξ ∈ Metric.ball (localityBaseDiff k) r₀) :
      adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ) ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) := by
    have hUξ := (hball_sub hξ).2
    refine ⟨complexBoost03SL2C ((-θ₀ : ℝ) : ℂ), complexBoost03SL2C ((-θ₀ : ℝ) : ℂ), ?_⟩
    have hact : complexLorentzActConfig (sl2cPairToComplexLorentz (complexBoost03SL2C ((-θ₀ : ℝ) : ℂ),
        complexBoost03SL2C ((-θ₀ : ℝ) : ℂ))) (adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ)) =
        euclidWickOfDiff (n + 1) (fun j => euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k ξ j)) := by
      rw [adjSwapDiffC_euclidWickOfDiff]
      have h1 := complexBoost03_euclidWickOfDiff (n + 1) (-θ₀) (adjSwapDiff k ξ)
      rw [neg_neg] at h1; rw [← h1]
      unfold sl2cPairActConfig complexBoost03Pair; rw [sl2cTransInv_complexBoost03]
    rw [hact]
    exact euclidWickOfDiff_mem_forwardTube fun j => lt_trans hδ₀_pos (Set.mem_iInter.mp hUξ j)
  have hint_eq (ψ : SchwartzConfig (n + 1)) (hsupp : ∀ ξ, ψ ξ ≠ 0 → ξ ∈ Metric.ball (localityBaseDiff k) r₀) :
      ∫ ξ : Fin (n + 1) → Momentum, ψ ξ * osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) ξ) =
      ∫ ξ : Fin (n + 1) → Momentum, ψ ξ * osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ)) := by
    let R₁ : SO4 := euclidRot03 (-θ₀)
    let R₂ : SO4 := euclidRot03 θ₀
    let M₁ : ℝ := ‖(so4ConfigCLE (n + 1) R₁).toContinuousLinearMap‖ + 1
    let M₂ : ℝ := ‖(so4ConfigCLE (n + 1) R₂).toContinuousLinearMap.comp (adjSwapDiffCLE k).toContinuousLinearMap‖ + 1
    let B : ℝ := ‖localityBaseDiff k‖ + r₀
    have hM₁_pos : 0 < M₁ := by positivity
    have hM₂_pos : 0 < M₂ := by positivity
    have hB_pos : 0 < B := by have := norm_nonneg (localityBaseDiff k); linarith
    have hball_norm {ξ : Fin (n + 1) → Momentum} (hξ : ξ ∈ Metric.ball (localityBaseDiff k) r₀) : ‖ξ‖ ≤ B := by
      have hd : ‖ξ - localityBaseDiff k‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
      have htri := norm_add_le (ξ - localityBaseDiff k) (localityBaseDiff k)
      rw [sub_add_cancel] at htri; dsimp only [B]; linarith
    have hψ1_pos : ∀ η, so4ConfigSchwartz (n + 1) R₁ ψ η ≠ 0 → ∀ j : Fin (n + 1), δ₀ ≤ η j 0 := fun η hne j => by
      have hξ := hsupp _ hne
      have hη_eq : η j = euclidRot03Mat (-θ₀) *ᵥ (R₁.1ᵀ *ᵥ η j) :=
        (congrFun ((so4ConfigCLE (n + 1) R₁).apply_symm_apply η) j).symm
      rw [hη_eq]; exact (Set.mem_iInter.mp (hball_sub hξ).1 j).le
    have hψ_s0 : ψ ∈ ZeroAtDiffCoincidences (n + 1) := by
      have h1 : so4ConfigSchwartz (n + 1) R₁ ψ ∈ ZeroAtDiffCoincidences (n + 1) :=
        mem_zeroAtDiffCoincidences_of_posTime fun η hne j => lt_of_lt_of_le hδ₀_pos (hψ1_pos η hne j)
      have h2 := so4ConfigSchwartz_mem_zeroAtDiffCoincidences R₂ h1
      have hinv : so4ConfigSchwartz (n + 1) R₂ (so4ConfigSchwartz (n + 1) R₁ ψ) = ψ := by
        ext ξ; rw [so4ConfigSchwartz_apply, so4ConfigSchwartz_apply]
        congr 1; funext j
        have hR : R₁.1ᵀ * R₂.1ᵀ = 1 := by
          have h12 : R₂.1 * R₁.1 = 1 := by
            dsimp only [R₁, R₂]; ext a b
            fin_cases a <;> fin_cases b <;>
              simp [euclidRot03, euclidRot03Mat, Matrix.mul_apply, Fin.sum_univ_four,
                Real.cos_neg, Real.sin_neg] <;> ring_nf <;> simp [Real.cos_sq_add_sin_sq]
          rw [← Matrix.transpose_mul, h12, Matrix.transpose_one]
        rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
      rwa [hinv] at h2
    have hside1 : schwingerDiff4D E (n + 1) ⟨ψ, hψ_s0⟩ =
        ∫ ξ : Fin (n + 1) → Momentum, ψ ξ * osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) ξ) := by
      rw [← schwingerDiff4D_so4_inv E (n + 1) R₁ ⟨ψ, hψ_s0⟩]
      have hψ1 := schwingerDiff4D_eq_integral_tubeLaplace_compact E (so4ConfigSchwartz (n + 1) R₁ ψ)
        (δ := δ₀) (R := M₁ * B) hδ₀_pos (by positivity)
        (fun η hne => by
          have hξ := hsupp _ hne
          have hη_eq : η = so4ConfigCLE (n + 1) R₁ (fun j => R₁.1ᵀ *ᵥ η j) :=
            ((so4ConfigCLE (n + 1) R₁).apply_symm_apply η).symm
          rw [hη_eq]
          exact (((so4ConfigCLE (n + 1) R₁).toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hball_norm hξ) hM₁_pos.le))
        hψ1_pos
      have hmp1 : MeasurePreserving (so4ConfigCLE (n + 1) R₁).toHomeomorph.toMeasurableEquiv volume volume :=
        measurePreserving_so4Config (n + 1) R₁
      rw [hψ1, ← hmp1.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      change so4ConfigSchwartz (n + 1) R₁ ψ (so4ConfigCLE (n + 1) R₁ ξ) *
        tubeLaplace (n + 1) (osWightmanDiff4D E (n + 1)) (euclidWickOfDiff (n + 1) (so4ConfigCLE (n + 1) R₁ ξ)) = _
      have hcancel : so4ConfigSchwartz (n + 1) R₁ ψ (so4ConfigCLE (n + 1) R₁ ξ) = ψ ξ := by
        rw [so4ConfigSchwartz_apply]; congr 1; exact (so4ConfigCLE (n + 1) R₁).symm_apply_apply ξ
      rw [hcancel]
      by_cases hψ0 : ψ ξ = 0
      · dsimp only; rw [hψ0, zero_mul, zero_mul]
      · have hξ := hsupp ξ hψ0
        congr 1
        have hft : euclidWickOfDiff (n + 1) (so4ConfigCLE (n + 1) R₁ ξ) ∈ Spacetime.WightmanTube.ForwardTube (n + 1) :=
          euclidWickOfDiff_mem_forwardTube fun j => lt_trans hδ₀_pos (Set.mem_iInter.mp (hball_sub hξ).1 j)
        rw [← osWightmanExt4D_eq_tubeLaplace E (n + 1) hft]
        change osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) (fun j => euclidRot03Mat (-θ₀) *ᵥ ξ j)) = _
        rw [← complexBoost03_euclidWickOfDiff, osWightmanExt4D_sl2cPair_inv E (n + 1) _ (hmem1 hξ)]
    have hside2 : schwingerDiff4D E (n + 1) ⟨ψ, hψ_s0⟩ =
        ∫ ξ : Fin (n + 1) → Momentum, ψ ξ * osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ)) := by
      rw [← schwingerDiff4D_adjSwap_inv E k ⟨ψ, hψ_s0⟩,
        ← schwingerDiff4D_so4_inv E (n + 1) R₂ ⟨adjSwapDiffSchwartz k ψ, adjSwapDiffSchwartz_mem_zeroAtDiffCoincidences k hψ_s0⟩]
      have hψ2 := schwingerDiff4D_eq_integral_tubeLaplace_compact E
        (so4ConfigSchwartz (n + 1) R₂ (adjSwapDiffSchwartz k ψ))
        (δ := δ₀) (R := M₂ * B) hδ₀_pos (by positivity)
        (fun η hne => by
          have hξ := hsupp _ hne
          have hη_eq : η = so4ConfigCLE (n + 1) R₂ (adjSwapDiff k (adjSwapDiff k (fun j => R₂.1ᵀ *ᵥ η j))) := by
            rw [adjSwapDiff_invol]; exact ((so4ConfigCLE (n + 1) R₂).apply_symm_apply η).symm
          rw [hη_eq]
          exact ((((so4ConfigCLE (n + 1) R₂).toContinuousLinearMap.comp (adjSwapDiffCLE k).toContinuousLinearMap).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (by dsimp [M₂]; linarith) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hball_norm hξ) hM₂_pos.le))
        (fun η hne j => by
          have hξ := hsupp _ hne
          have hη_eq : η j = euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k (adjSwapDiff k (fun i => R₂.1ᵀ *ᵥ η i)) j) := by
            rw [adjSwapDiff_invol]
            exact (congrFun ((so4ConfigCLE (n + 1) R₂).apply_symm_apply η) j).symm
          rw [hη_eq]; exact (Set.mem_iInter.mp (hball_sub hξ).2 j).le)
      let e₂ := (adjSwapDiffCLE k).trans (so4ConfigCLE (n + 1) R₂)
      have hmp₂ : MeasurePreserving e₂.toHomeomorph.toMeasurableEquiv volume volume :=
        (measurePreserving_so4Config (n + 1) R₂).comp (measurePreserving_adjSwapDiff k)
      rw [hψ2, ← hmp₂.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have hcancel : so4ConfigSchwartz (n + 1) R₂ (adjSwapDiffSchwartz k ψ) (e₂ ξ) = ψ ξ := by
        rw [so4ConfigSchwartz_apply, adjSwapDiffSchwartz_apply]
        change ψ (adjSwapDiff k ((so4ConfigCLE (n + 1) R₂).symm (so4ConfigCLE (n + 1) R₂ (adjSwapDiff k ξ)))) = ψ ξ
        rw [(so4ConfigCLE (n + 1) R₂).symm_apply_apply, adjSwapDiff_invol]
      change so4ConfigSchwartz (n + 1) R₂ (adjSwapDiffSchwartz k ψ) (e₂ ξ) *
        tubeLaplace (n + 1) (osWightmanDiff4D E (n + 1)) (euclidWickOfDiff (n + 1) (e₂ ξ)) = _
      rw [hcancel]
      by_cases hψ0 : ψ ξ = 0
      · dsimp only; rw [hψ0, zero_mul, zero_mul]
      · have hξ := hsupp ξ hψ0
        congr 1
        have hft : euclidWickOfDiff (n + 1) (e₂ ξ) ∈ Spacetime.WightmanTube.ForwardTube (n + 1) :=
          euclidWickOfDiff_mem_forwardTube fun j => lt_trans hδ₀_pos (Set.mem_iInter.mp (hball_sub hξ).2 j)
        rw [← osWightmanExt4D_eq_tubeLaplace E (n + 1) hft]
        change osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) (fun j => euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k ξ j))) = _
        have hrew : euclidWickOfDiff (n + 1) (fun j => euclidRot03Mat θ₀ *ᵥ (adjSwapDiff k ξ j)) =
            sl2cPairActConfig (complexBoost03Pair (-θ₀)) (adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ)) := by
          rw [adjSwapDiffC_euclidWickOfDiff, complexBoost03_euclidWickOfDiff, neg_neg]
        rw [hrew, osWightmanExt4D_sl2cPair_inv E (n + 1) _ (hmem2 hξ)]
    exact hside1.symm.trans hside2
  refine ⟨r₀, hr₀_pos, fun ξ hξ => ⟨hmem1 hξ, hmem2 hξ, ?_⟩⟩
  let diff : (Fin (n + 1) → Momentum) → ℂ := fun η =>
    osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) η) -
      osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) η))
  have hcont1 : ContinuousOn (fun η => osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) η))
      (Metric.ball (localityBaseDiff k) r₀) :=
    (osWightmanExt4D_differentiableOn E (n + 1)).continuousOn.comp
      (continuous_euclidWickOfDiff (n + 1)).continuousOn fun η hη => hmem1 hη
  have hcont2 : ContinuousOn (fun η => osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) η)))
      (Metric.ball (localityBaseDiff k) r₀) :=
    (osWightmanExt4D_differentiableOn E (n + 1)).continuousOn.comp
      ((adjSwapDiffC_differentiable k).continuous.comp (continuous_euclidWickOfDiff (n + 1))).continuousOn
      fun η hη => hmem2 hη
  have hdiff_cont : ContinuousOn diff (Metric.ball (localityBaseDiff k) r₀) := hcont1.sub hcont2
  by_contra hne
  have hdiff_ne : diff ξ ≠ 0 := sub_ne_zero.mpr hne
  let c : ℂ := star (diff ξ)
  have hre_pos : 0 < (c * diff ξ).re := by
    have hmul : c * diff ξ = ((‖diff ξ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
  have hca : ContinuousAt (fun η => (c * diff η).re) ξ :=
    (Complex.continuous_re.continuousOn.comp (continuousOn_const.mul hdiff_cont) (Set.mapsTo_univ _ _)).continuousAt
      (Metric.isOpen_ball.mem_nhds hξ)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hca ((c * diff ξ).re / 2) (half_pos hre_pos)
  obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ξ hξ
  let ε : ℝ := min ρ ρ' / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hK_sub : Metric.closedBall ξ ε ⊆ Metric.ball (localityBaseDiff k) r₀ := fun η hη =>
    hρ'_sub ((Metric.mem_closedBall.mp hη).trans_lt (by dsimp [ε]; linarith [min_le_right ρ ρ', lt_min hρ_pos hρ'_pos]))
  let ψ : SchwartzConfig (n + 1) := prodSchwartz fun j => euclidTransTestFn (ξ j) (gevreyBump4D ε hε_pos)
  have hψ_supp : ∀ η, ψ η ≠ 0 → η ∈ Metric.ball (localityBaseDiff k) r₀ ∧ η ∈ Metric.ball ξ ρ := fun η hη => by
    have hdist : dist η ξ < min ρ ρ' := by
      rw [dist_eq_norm]
      have hle : ‖η - ξ‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε_pos.le).mpr fun j => by
        have hj : euclidTransTestFn (ξ j) (gevreyBump4D ε hε_pos) (η j) ≠ 0 := fun h0 =>
          hη (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        rw [euclidTransTestFn_apply] at hj; by_contra hgt; push Not at hgt; rw [Pi.sub_apply] at hgt
        exact hj (gevreyBump4D_eq_zero_of_norm_ge hε_pos (by linarith))
      exact hle.trans_lt (by dsimp [ε]; linarith [lt_min hρ_pos hρ'_pos])
    exact ⟨hρ'_sub (lt_of_lt_of_le hdist (min_le_right _ _)), lt_of_lt_of_le hdist (min_le_left _ _)⟩
  have hint0 : ∫ η : Fin (n + 1) → Momentum, ψ η * diff η = 0 := by
    have hsub : (fun η => ψ η * diff η) = fun η =>
        ψ η * osWightmanExt4D E (n + 1) (euclidWickOfDiff (n + 1) η) -
        ψ η * osWightmanExt4D E (n + 1) (adjSwapDiffC k (euclidWickOfDiff (n + 1) η)) := funext fun η => by
      dsimp only [diff]; ring
    rw [hsub, integral_sub (integrable_bump_mul_continuousOn hε_pos (hcont1.mono hK_sub))
      (integrable_bump_mul_continuousOn hε_pos (hcont2.mono hK_sub)),
      hint_eq ψ (fun η hη => (hψ_supp η hη).1), sub_self]
  have hre0 : (c * ∫ η : Fin (n + 1) → Momentum, ψ η * diff η).re = 0 := by rw [hint0, mul_zero]; rfl
  let bR (η : Fin (n + 1) → Momentum) : ℝ := ∏ j : Fin (n + 1), ∏ μ : Fin 4, gevreyScaled1D ε ((η j - ξ j) μ)
  have hψ_real (η : Fin (n + 1) → Momentum) : ψ η = (bR η : ℂ) := by
    change (∏ j : Fin (n + 1), euclidTransTestFn (ξ j) (gevreyBump4D ε hε_pos) (η j)) = _
    simp_rw [euclidTransTestFn_apply, gevreyBump4D_apply]
    dsimp only [bR]; push_cast; rfl
  have hbR_nn (η : Fin (n + 1) → Momentum) : 0 ≤ bR η :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg hε_pos _
  have hbR0_int : Integrable (fun u : Fin (n + 1) → Momentum =>
      ∏ j : Fin (n + 1), ∏ μ : Fin 4, gevreyScaled1D ε (u j μ)) volume := by
    rw [volume_pi]
    refine Integrable.fintype_prod (f := fun _ (v : Momentum) => ∏ μ : Fin 4, gevreyScaled1D ε (v μ)) fun _ => ?_
    rw [volume_pi]; exact Integrable.fintype_prod (f := fun _ (t : ℝ) => gevreyScaled1D ε t) fun _ => integrable_gevreyScaled1D hε_pos
  have hbR_int : Integrable bR volume := hbR0_int.comp_sub_right ξ
  have hbR_eq : ∫ η, bR η = 1 := by
    have hsh : (∫ η : Fin (n + 1) → Momentum, bR η) =
        ∫ u : Fin (n + 1) → Momentum, ∏ j : Fin (n + 1), ∏ μ : Fin 4, gevreyScaled1D ε (u j μ) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun u : Fin (n + 1) → Momentum => ∏ j : Fin (n + 1), ∏ μ : Fin 4, gevreyScaled1D ε (u j μ)) ξ
    rw [hsh]
    have hC := integral_prod_gevreyBump4D (m := n) (fun _ => ε) (fun _ => hε_pos)
    have hcoe : (∫ u : Fin (n + 1) → Momentum, ∏ j : Fin (n + 1), gevreyBump4D ε hε_pos (u j)) =
        ((∫ u : Fin (n + 1) → Momentum, ∏ j : Fin (n + 1), ∏ μ : Fin 4, gevreyScaled1D ε (u j μ) : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM _
      rw [← Complex.ofRealCLM.integral_comp_comm hbR0_int]
      exact integral_congr_ae (ae_of_all _ fun u => by
        dsimp only [Complex.ofRealCLM_apply]; push_cast
        exact Finset.prod_congr rfl fun j _ => gevreyBump4D_apply hε_pos (u j))
    exact Complex.ofReal_injective (hcoe.symm.trans hC)
  have hint_cdiff : Integrable (fun η => c * (ψ η * diff η)) volume :=
    (integrable_bump_mul_continuousOn hε_pos (hdiff_cont.mono hK_sub)).const_mul c
  have hre_ge : ((c * diff ξ).re / 2) ≤ (c * ∫ η : Fin (n + 1) → Momentum, ψ η * diff η).re := by
    rw [← integral_const_mul]
    change _ ≤ Complex.reCLM (∫ η, c * (ψ η * diff η))
    rw [← Complex.reCLM.integral_comp_comm hint_cdiff]
    rw [show (c * diff ξ).re / 2 = ∫ η, ((c * diff ξ).re / 2) * bR η by rw [integral_const_mul, hbR_eq, mul_one]]
    refine integral_mono (hbR_int.const_mul _) (Complex.reCLM.integrable_comp hint_cdiff) fun η => ?_
    change ((c * diff ξ).re / 2) * bR η ≤ (c * (ψ η * diff η)).re
    rw [hψ_real η, show c * ((bR η : ℂ) * diff η) = (bR η : ℂ) * (c * diff η) by ring, Complex.re_ofReal_mul]
    by_cases hψ0 : ψ η = 0
    · have hb0 : bR η = 0 := Complex.ofReal_injective (by rw [← hψ_real η, hψ0]; rfl)
      rw [hb0, mul_zero, zero_mul]
    · have hd := hρ (hψ_supp η hψ0).2
      rw [Real.dist_eq, abs_lt] at hd; nlinarith [hbR_nn η]
  linarith

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
