/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBBFStep

/-!
# Rooted BBF Recursive Cluster Activity and Exact Polymer Factorization

Defines the recursive rooted Brydges–Battle–Federbush (BBF) cluster activity `bbfAct` (using
nested 1D `intervalIntegral`s over `[0, 1]`), proves its joint continuity in the chain parameters
`t : Fin k → ℝ` (`continuous_bbfAct`), and derives the exact polymer factorization:

`blockZ w (insert B₀ R) = ∑ Γ' ∈ R.powerset, bbfAct ... (fun _ => B₀) Fin.elim0 (w B₀) Γ' * blockZ w (R \ Γ')`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Recursive rooted BBF cluster activity `bbfAct` (defined by nested 1D `intervalIntegral`s
over `[0, 1]`, independent of the complement `R \ Γ'`). -/
def bbfAct {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    ∀ {k : ℕ}, (Fin (k + 1) → Finset (ℤ × ℤ)) → (Fin k → ℝ) →
      ((↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) → Finset (Finset (ℤ × ℤ)) → ℝ
  | _, blocks, t, Φ, Γ' =>
    if _hΓ : Γ' = ∅ then
      ∫ φ, Φ φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1
    else
      ∑ B' ∈ Γ'.attach, ∑ i : Fin (_ + 1), chainTailProd t i *
        ∫ u in (0 : ℝ)..(1 : ℝ),
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'.1 then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                bbfAct hM hm Λ₀ w (snocBlock blocks B'.1) (snocReal t u)
                  (fun φ => coordDeriv x Φ φ * coordDeriv y (w B'.1) φ) (Γ'.erase B'.1)
            else 0
termination_by _ _ _ _ Γ' => Γ'.card
decreasing_by
  exact Finset.card_erase_lt_of_mem B'.2

theorem bbfAct_empty {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    bbfAct hM hm Λ₀ w blocks t Φ ∅ =
      ∫ φ, Φ φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1 := by
  rw [bbfAct]; simp

theorem bbfAct_nonempty {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) {Γ' : Finset (Finset (ℤ × ℤ))} (hΓ : Γ' ≠ ∅) :
    bbfAct hM hm Λ₀ w blocks t Φ Γ' =
      ∑ B' ∈ Γ', ∑ i : Fin (k + 1), chainTailProd t i *
        ∫ u in (0 : ℝ)..(1 : ℝ),
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                  (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) (Γ'.erase B')
            else 0 := by
  rw [bbfAct, dif_neg hΓ]
  exact Finset.sum_attach Γ' (fun B' => ∑ i : Fin (k + 1), chainTailProd t i *
    ∫ u in (0 : ℝ)..(1 : ℝ),
      ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
        if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
          latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
            bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
              (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) (Γ'.erase B')
        else 0)

/-- Joint continuity of `t ↦ bbfAct ... blocks t Φ Γ'` on `Fin k → ℝ`. -/
theorem continuous_bbfAct {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    ∀ (n : ℕ) (Γ' : Finset (Finset (ℤ × ℤ))), Γ'.card = n →
      (∀ B ∈ Γ', IsSmoothPoly (w B)) →
      ∀ {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ))
        (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ), IsSmoothPoly Φ →
        Continuous (fun t : Fin k → ℝ => bbfAct hM hm Λ₀ w blocks t Φ Γ')
  | 0, Γ', hcard, _, _, blocks, Φ, hΦ => by
    have hΓ : Γ' = ∅ := Finset.card_eq_zero.mp hcard
    subst hΓ; simp_rw [bbfAct_empty]
    exact continuous_chainCov_expect hM hm Λ₀ blocks (hΦ.contDiff 0).continuous hΦ.hasPolyBound
  | n + 1, Γ', hcard, hw, k, blocks, Φ, hΦ => by
    have hΓ : Γ' ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hcard; omega
    simp_rw [bbfAct_nonempty hM hm Λ₀ w blocks _ Φ hΓ]
    refine continuous_finsetSum Γ' fun B' hB' => continuous_finsetSum Finset.univ fun i _ =>
      (continuous_chainTailProd i).mul ?_
    have hjoint : Continuous (fun p : (Fin k → ℝ) × ℝ =>
        ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
          if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
              bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal p.1 p.2)
                (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) (Γ'.erase B')
          else 0) := by
      refine continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ => ?_
      by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
      · simp only [hxy, and_self, ↓reduceIte]
        have hsnoc_c : Continuous (fun p : (Fin k → ℝ) × ℝ => snocReal p.1 p.2) :=
          continuous_pi fun j => by
            by_cases hj : j = Fin.last k
            · subst hj; simp only [snocReal_last]; exact continuous_snd
            · have hjlt : j.1 < k := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
              have hjeq : j = (⟨j.1, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hjeq]; simp only [snocReal_castSucc]
              exact (continuous_apply (⟨j.1, hjlt⟩ : Fin k)).comp continuous_fst
        have hih := continuous_bbfAct hM hm Λ₀ w n (Γ'.erase B')
          (by rw [Finset.card_erase_of_mem hB', hcard]; simp)
          (fun B hB => hw B (Finset.mem_of_mem_erase hB))
          (snocBlock blocks B') (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ)
          ((hΦ.deriv x).mul ((hw B' hB').deriv y))
        exact continuous_const.mul (hih.comp hsnoc_c)
      · simp only [hxy, ↓reduceIte]; exact continuous_const
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

/-- **Recursive BBF Cluster Expansion (`bbf_expansion_rec`):**
for any pairwise disjoint block sequence `blocks`, remaining block family `R` disjoint from
`blocksUnion blocks`, and smooth localized weights,
`∫ Φ * ∏_{B ∈ R} w B ∂μ_{C(1)} = ∑_{Γ' ⊆ R} bbfAct ... Γ' * blockZ w (R \ Γ')`. -/
theorem bbf_expansion_rec {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    ∀ (n : ℕ) (R : Finset (Finset (ℤ × ℤ))), R.card = n →
      DisjointBlockFamily R →
      (∀ B ∈ R, IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B)) →
      ∀ {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)), PairwiseDisjointBlocks blocks →
        ∀ (t : Fin k → ℝ) (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ),
        IsSmoothPoly Φ → DependsOnlyOn M Λ₀ (blocksUnion blocks) Φ →
        (∀ B ∈ R, Disjoint (blocksUnion blocks) B) →
        ∫ φ, Φ φ * (∏ B ∈ R, w B φ)
            ∂gaussianMeasureOfCov (chainCov M m Λ₀ (snocBlock blocks (R.biUnion id)) (snocReal t 1))
              (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1 =
          ∑ Γ' ∈ R.powerset, bbfAct hM hm Λ₀ w blocks t Φ Γ' * blockZ hM hm Λ₀ w (R \ Γ')
  | 0, R, hcard, hR_disj, hw, k, blocks, hdisj_b, t, Φ, hΦ_sp, hΦ_dep, hR_out => by
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    have hstep := bbf_one_step hM hm Λ₀ blocks hdisj_b t hΦ_sp hΦ_dep hR_disj hR_out hw
    simp [bbfAct_empty, blockZ_empty] at hstep ⊢
    exact hstep
  | n + 1, R, hcard, hR_disj, hw, k, blocks, hdisj_b, t, Φ, hΦ_sp, hΦ_dep, hR_out => by
    have hstep := bbf_one_step hM hm Λ₀ blocks hdisj_b t hΦ_sp hΦ_dep hR_disj hR_out hw
    rw [hstep]
    have hrec_term : ∀ B' ∈ R, ∀ i : Fin (k + 1),
        ∫ u in (0 : ℝ)..(1 : ℝ),
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                      (snocReal (snocReal t u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
            else 0) =
        ∑ Γ'' ∈ (R.erase B').powerset,
          (∫ u in (0 : ℝ)..(1 : ℝ),
            ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
              if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
                latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                  bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                    (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) Γ''
              else 0) * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') := fun B' hB' i => by
      have hdisj' : PairwiseDisjointBlocks (snocBlock blocks B') :=
        snocBlock_pairwiseDisjoint hdisj_b fun j =>
          Disjoint.mono_left (Finset.subset_biUnion_of_mem blocks (Finset.mem_univ j)) (hR_out B' hB')
      have hR'_out : ∀ B ∈ R.erase B', Disjoint (blocksUnion (snocBlock blocks B')) B := fun B hB =>
        Finset.disjoint_left.mpr fun Δ hΔu hΔB => by
          rcases mem_blocksUnion.mp hΔu with ⟨j, hΔj⟩
          by_cases hj : j = Fin.last (k + 1)
          · subst hj; rw [snocBlock_last] at hΔj
            exact Finset.disjoint_left.mp
              (hR_disj B' hB' B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm) hΔj hΔB
          · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
            have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hjeq, snocBlock_castSucc] at hΔj
            exact Finset.disjoint_left.mp (hR_out B (Finset.mem_of_mem_erase hB))
              (mem_blocksUnion.mpr ⟨⟨j.1, hjlt⟩, hΔj⟩) hΔB
      let fxy : Finset (Finset (ℤ × ℤ)) → ℝ → ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ :=
        fun Γ'' u x y =>
          if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
              bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) Γ''
          else 0
      have hpt : ∀ u : ℝ,
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                      (snocReal (snocReal t u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
            else 0) =
          ∑ Γ'' ∈ (R.erase B').powerset,
            (∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀), fxy Γ'' u x y) *
              blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') := fun u => by
        have hih_xy : ∀ x y : ↥(unionUnitSquares M Λ₀),
            (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                      (snocReal (snocReal t u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
            else 0) =
            ∑ Γ'' ∈ (R.erase B').powerset, fxy Γ'' u x y * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') := fun x y => by
          by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
          · simp only [fxy, hxy, and_self, ↓reduceIte]
            have hΦ'_dep : DependsOnlyOn M Λ₀ (blocksUnion (snocBlock blocks B'))
                (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) := by
              refine (dependsOnlyOn_mono (fun Δ hΔ => ?_) (hΦ_dep.deriv ((hΦ_sp.contDiff 1).differentiable (by decide)) x)).mul
                (dependsOnlyOn_mono (fun Δ hΔ => ?_) ((hw B' hB').2.deriv (((hw B' hB').1.contDiff 1).differentiable (by decide)) y))
              · rcases mem_blocksUnion.mp hΔ with ⟨j, hj⟩
                exact mem_blocksUnion.mpr ⟨j.castSucc, by rw [snocBlock_castSucc]; exact hj⟩
              · exact mem_blocksUnion.mpr ⟨Fin.last (k + 1), by rw [snocBlock_last]; exact hΔ⟩
            have hih := bbf_expansion_rec hM hm Λ₀ w n (R.erase B')
              (by rw [Finset.card_erase_of_mem hB', hcard]; simp)
              (fun B₁ h₁ B₂ h₂ => hR_disj B₁ (Finset.mem_of_mem_erase h₁) B₂ (Finset.mem_of_mem_erase h₂))
              (fun B hB => hw B (Finset.mem_of_mem_erase hB))
              (snocBlock blocks B') hdisj' (snocReal t u)
              (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ)
              ((hΦ_sp.deriv x).mul ((hw B' hB').1.deriv y)) hΦ'_dep hR'_out
            rw [hih, Finset.mul_sum]
            exact Finset.sum_congr rfl fun Γ'' _ => by ring
          · simp [fxy, hxy]
        simp_rw [hih_xy]
        calc ∑ x, ∑ y, ∑ Γ'' ∈ (R.erase B').powerset, fxy Γ'' u x y * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'')
            = ∑ x, ∑ Γ'' ∈ (R.erase B').powerset, ∑ y, fxy Γ'' u x y * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ Γ'' ∈ (R.erase B').powerset, ∑ x, ∑ y, fxy Γ'' u x y * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') :=
              Finset.sum_comm
          _ = ∑ Γ'' ∈ (R.erase B').powerset, (∑ x, ∑ y, fxy Γ'' u x y) * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') :=
              Finset.sum_congr rfl fun Γ'' _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      simp_rw [hpt]
      have hcont_Γ'' : ∀ Γ'' ∈ (R.erase B').powerset, Continuous fun u : ℝ =>
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀), fxy Γ'' u x y := fun Γ'' hΓ'' => by
        refine continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ => ?_
        dsimp only [fxy]
        by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
        · simp only [hxy, and_self, ↓reduceIte]
          have hsnoc_c : Continuous (fun u : ℝ => snocReal t u) := continuous_pi fun j => by
            by_cases hj : j = Fin.last k
            · subst hj; simp only [snocReal_last]; exact continuous_id
            · have hjlt : j.1 < k := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
              have hjeq : j = (⟨j.1, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hjeq]; simp only [snocReal_castSucc]; exact continuous_const
          have hcb := continuous_bbfAct hM hm Λ₀ w Γ''.card Γ'' rfl
            (fun B hB => (hw B (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hΓ'' hB))).1)
            (snocBlock blocks B') (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ)
            ((hΦ_sp.deriv x).mul ((hw B' hB').1.deriv y))
          exact continuous_const.mul (hcb.comp hsnoc_c)
        · simp only [hxy, ↓reduceIte]; exact continuous_const
      rw [intervalIntegral.integral_finsetSum
        (f := fun Γ'' u => (∑ x, ∑ y, fxy Γ'' u x y) * blockZ hM hm Λ₀ w ((R.erase B') \ Γ''))
        fun Γ'' hΓ'' => ((hcont_Γ'' Γ'' hΓ'').mul continuous_const).intervalIntegrable 0 1]
      exact Finset.sum_congr rfl fun Γ'' _ => intervalIntegral.integral_mul_const _ _
    have hterm2 :
        ∑ B' ∈ R, ∑ i : Fin (k + 1), chainTailProd t i *
          ∫ u in (0 : ℝ)..(1 : ℝ),
            ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
              (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
                latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                  ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                    ∂gaussianMeasureOfCov
                      (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                        (snocReal (snocReal t u) 1))
                      (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
              else 0) =
        ∑ Γ' ∈ R.powerset.erase ∅, bbfAct hM hm Λ₀ w blocks t Φ Γ' * blockZ hM hm Λ₀ w (R \ Γ') := by
      have h1 : ∀ B' ∈ R,
          ∑ i : Fin (k + 1), chainTailProd t i *
            ∫ u in (0 : ℝ)..(1 : ℝ),
              ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
                (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
                  latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                    ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                      ∂gaussianMeasureOfCov
                        (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                          (snocReal (snocReal t u) 1))
                        (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
                else 0) =
          ∑ Γ'' ∈ (R.erase B').powerset,
            (∑ i : Fin (k + 1), chainTailProd t i *
              ∫ u in (0 : ℝ)..(1 : ℝ),
                ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
                  if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
                    latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                      bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                        (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) Γ''
                  else 0) * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'') := fun B' hB' => by
        simp_rw [hrec_term B' hB', Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Γ'' _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl h1]
      let g : Finset (ℤ × ℤ) → Finset (Finset (ℤ × ℤ)) → ℝ := fun B' Γ'' =>
        (∑ i : Fin (k + 1), chainTailProd t i *
          ∫ u in (0 : ℝ)..(1 : ℝ),
            ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
              if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
                latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                  bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                    (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) Γ''
              else 0) * blockZ hM hm Λ₀ w ((R.erase B') \ Γ'')
      change ∑ B' ∈ R, ∑ Γ'' ∈ (R.erase B').powerset, g B' Γ'' = _
      have hsigma : ∑ B' ∈ R, ∑ Γ'' ∈ (R.erase B').powerset, g B' Γ'' =
          ∑ Γ' ∈ R.powerset.erase ∅, ∑ B' ∈ Γ', g B' (Γ'.erase B') := by
        rw [← Finset.sum_sigma (s := R) (t := fun B' => (R.erase B').powerset) (f := fun p => g p.1 p.2),
          ← Finset.sum_sigma (s := R.powerset.erase ∅) (t := fun Γ' => Γ') (f := fun p => g p.2 (p.1.erase p.2))]
        refine Finset.sum_bij (fun p _ => (⟨insert p.1 p.2, p.1⟩ : Sigma fun _ => Finset (ℤ × ℤ)))
          ?_ ?_ ?_ ?_
        · rintro ⟨B', Γ''⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hB', hΓ''⟩
          have hsub : insert B' Γ'' ⊆ R := Finset.insert_subset hB'
            ((Finset.mem_powerset.mp hΓ'').trans (Finset.erase_subset _ _))
          exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨Finset.insert_ne_empty _ _, Finset.mem_powerset.mpr hsub⟩,
            Finset.mem_insert_self _ _⟩
        · rintro ⟨B₁, Γ₁⟩ h₁ ⟨B₂, Γ₂⟩ h₂ hEq
          have hB : B₁ = B₂ := by simpa using congrArg Sigma.snd hEq
          subst hB
          have hI : insert B₁ Γ₁ = insert B₁ Γ₂ := by simpa using congrArg Sigma.fst hEq
          have hnot1 : B₁ ∉ Γ₁ := fun h => Finset.notMem_erase B₁ R (Finset.mem_powerset.mp (Finset.mem_sigma.mp h₁).2 h)
          have hnot2 : B₁ ∉ Γ₂ := fun h => Finset.notMem_erase B₁ R (Finset.mem_powerset.mp (Finset.mem_sigma.mp h₂).2 h)
          have hΓ : Γ₁ = Γ₂ := by
            have := congrArg (fun S => S.erase B₁) hI
            simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
          subst hΓ; rfl
        · rintro ⟨Γ', B'⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hΓ', hB'⟩
          rcases Finset.mem_erase.mp hΓ' with ⟨_, hΓ'R⟩
          have hB'R : B' ∈ R := Finset.mem_powerset.mp hΓ'R hB'
          refine ⟨⟨B', Γ'.erase B'⟩, Finset.mem_sigma.mpr ⟨hB'R, Finset.mem_powerset.mpr
            (Finset.erase_subset_erase B' (Finset.mem_powerset.mp hΓ'R))⟩, ?_⟩
          simp [Finset.insert_erase hB']
        · rintro ⟨B', Γ''⟩ hp
          have hnot : B' ∉ Γ'' := fun h => Finset.notMem_erase B' R (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2 h)
          simp [Finset.erase_insert hnot]
      rw [hsigma]
      refine Finset.sum_congr rfl fun Γ' hΓ' => ?_
      rcases Finset.mem_erase.mp hΓ' with ⟨hne, _⟩
      rw [bbfAct_nonempty hM hm Λ₀ w blocks t Φ hne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B' hB' => ?_
      dsimp only [g]
      have hsdiff : (R.erase B') \ (Γ'.erase B') = R \ Γ' := by
        ext B; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hEq : B = B' <;> simp [hEq, hB']
      rw [hsdiff]
    rw [hterm2]
    have hmem0 : (∅ : Finset (Finset (ℤ × ℤ))) ∈ R.powerset := Finset.empty_mem_powerset R
    rw [← Finset.add_sum_erase R.powerset _ hmem0, bbfAct_empty, Finset.sdiff_empty]

/-- **Rooted BBF Partition Function Expansion (`bbf_blockZ_expansion`):**
for any disjoint block family `insert B₀ R` (`B₀ ∉ R`) with smooth localized weights `w`:
`blockZ w (insert B₀ R) = ∑ Γ' ∈ R.powerset, bbfAct ... (fun _ => B₀) Fin.elim0 (w B₀) Γ' * blockZ w (R \ Γ')`. -/
theorem bbf_blockZ_expansion {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {B₀ : Finset (ℤ × ℤ)} {R : Finset (Finset (ℤ × ℤ))} (hB₀_not : B₀ ∉ R)
    (hdisj : DisjointBlockFamily (insert B₀ R))
    (hw : ∀ B ∈ insert B₀ R, IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B)) :
    blockZ hM hm Λ₀ w (insert B₀ R) =
      ∑ Γ' ∈ R.powerset,
        bbfAct hM hm Λ₀ w (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i) (w B₀) Γ' *
          blockZ hM hm Λ₀ w (R \ Γ') := by
  have hrec := bbf_expansion_rec hM hm Λ₀ w R.card R rfl
    (fun B₁ h₁ B₂ h₂ => hdisj B₁ (Finset.mem_insert_of_mem h₁) B₂ (Finset.mem_insert_of_mem h₂))
    (fun B hB => hw B (Finset.mem_insert_of_mem hB))
    (fun _ : Fin 1 => B₀) (fun i j h => (h (Fin.ext (by omega))).elim)
    (fun i : Fin 0 => Fin.elim0 i) (w B₀)
    (hw B₀ (Finset.mem_insert_self _ _)).1
    (by
      have hbu : blocksUnion (fun _ : Fin 1 => B₀) = B₀ := by ext Δ; simp [blocksUnion]
      rw [hbu]; exact (hw B₀ (Finset.mem_insert_self _ _)).2)
    (fun B hB => by
      have hbu : blocksUnion (fun _ : Fin 1 => B₀) = B₀ := by ext Δ; simp [blocksUnion]
      rw [hbu]; exact hdisj B₀ (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem hB)
        (fun h => hB₀_not (h ▸ hB)))
  rw [← hrec]; unfold blockZ
  have hprod : (fun φ => ∏ B ∈ insert B₀ R, w B φ) = fun φ => w B₀ φ * ∏ B ∈ R, w B φ :=
    funext fun φ => Finset.prod_insert hB₀_not
  have hcov_eq : subCov M m Λ₀ ((insert B₀ R).biUnion id) =
      chainCov M m Λ₀ (snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id))
        (snocReal (fun i : Fin 0 => Fin.elim0 i) 1) := by
    have hbi : (insert B₀ R).biUnion id = B₀ ∪ R.biUnion id := by simp
    rw [hbi]
    have hdisj2 : PairwiseDisjointBlocks (snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id)) :=
      snocBlock_pairwiseDisjoint (fun i j h => (h (Fin.ext (by omega))).elim) fun _ =>
        Finset.disjoint_left.mpr fun Δ hΔ₀ hΔR => by
          rcases Finset.mem_biUnion.mp hΔR with ⟨B, hBR, hΔB⟩
          exact Finset.disjoint_left.mp
            (hdisj B₀ (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem hBR) (fun h => hB₀_not (h ▸ hBR)))
            hΔ₀ hΔB
    ext x y
    simp only [subCov, chainCov, bkarCovMat, Matrix.of_apply]; congr 1
    set Δ₁ := sqOf M x.1; set Δ₂ := sqOf M y.1
    have hmem_iff : ∀ Δ, Δ ∈ B₀ ∪ R.biUnion id ↔ ∃ i : Fin 2, Δ ∈ snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id) i :=
      fun Δ => by
        simp only [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact ⟨(0 : Fin 1).castSucc, by rw [snocBlock_castSucc]; exact h⟩
          · exact ⟨Fin.last 1, by rw [snocBlock_last]; exact h⟩
        · rintro ⟨i, hi⟩
          by_cases hi0 : i = (0 : Fin 1).castSucc
          · subst hi0; left; rwa [snocBlock_castSucc] at hi
          · have hi1 : i = Fin.last 1 := Fin.ext (by
              have hne : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
              have hlt := i.isLt; simp only [Fin.val_last]; omega)
            subst hi1; right; rwa [snocBlock_last] at hi
    by_cases h1 : Δ₁ ∈ B₀ ∪ R.biUnion id
    · by_cases h2 : Δ₂ ∈ B₀ ∪ R.biUnion id
      · rcases (hmem_iff Δ₁).mp h1 with ⟨i, hi⟩
        rcases (hmem_iff Δ₂).mp h2 with ⟨j, hj⟩
        rw [chainCoupling_mem (fun a b h => (h (Fin.ext (by omega))).elim) _ (le_refl (0 : Fin 1)) h1 h2]
        have he0 : Finset.univ.filter (fun r : Fin 0 => (0 : Fin 1).1 ≤ r.1 ∧ r.1 < (0 : Fin 1).1) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun r _ => Fin.elim0 r
        rw [he0, Finset.prod_empty]
        have h1_rhs : chainCoupling (snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id))
            (snocReal (fun r : Fin 0 => Fin.elim0 r) 1) Δ₁ Δ₂ = 1 := by
          wlog hij : i ≤ j generalizing x y i j
          · rw [chainCoupling_symm]; exact this y x h2 h1 j hj i hi (le_of_not_ge hij)
          rw [chainCoupling_mem hdisj2 _ hij hi hj]
          refine Finset.prod_eq_one fun r _ => ?_
          have hr : r = Fin.last 0 := Fin.ext (by omega)
          rw [hr, snocReal_last, clamp01_eq_self zero_le_one le_rfl]
        exact h1_rhs.symm
      · have h2' : ∀ j, Δ₂ ∉ snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id) j := fun j hj =>
          h2 ((hmem_iff Δ₂).mpr ⟨j, hj⟩)
        rw [chainCoupling_symm (fun _ : Fin 1 => B₀ ∪ R.biUnion id), chainCoupling_not_mem_left _ _ (fun _ => h2),
          chainCoupling_symm (snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id)), chainCoupling_not_mem_left _ _ h2']
    · have h1' : ∀ i, Δ₁ ∉ snocBlock (fun _ : Fin 1 => B₀) (R.biUnion id) i := fun i hi =>
        h1 ((hmem_iff Δ₁).mpr ⟨i, hi⟩)
      rw [chainCoupling_not_mem_left _ _ (fun _ => h1), chainCoupling_not_mem_left _ _ h1']
  rw [hprod, gaussianMeasureOfCov_congr (subCov_psd_and_le_blockNeu hM hm Λ₀ _).1
    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1 hcov_eq]

end

end SymmetryPhysics.QFT2D.Phi42D
