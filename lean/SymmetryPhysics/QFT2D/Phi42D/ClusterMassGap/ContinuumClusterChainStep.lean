/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterChain

/-!
# BBF Chain-Covariance Interpolation, Decoupling, and Merging Identities

Proves the four exact algebraic identities governing one step of the rooted Brydges–Battle–Federbush
(BBF) decoupling recursion on `chainCov M m Λ₀ (snocBlock blocks U) (snocReal t u)`:

1. `chainCov_snoc_eq_interpCov`: exact linearity in `u` (`C(u) = interpCov C₀ C₁ u`).
2. `chainCov_snoc_zero_props`: exact decoupling of `blocksUnion blocks` from `U` at `u = 0`.
3. `chainCov_snoc_sub_entry`: exact entrywise difference `(C₁ - C₀)_{xy}` across the cut.
4. `chainCov_snoc_one_eq`: exact merging of a pulled block `B'` with the remaining tail `U'` at `u = 1`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

theorem snocBlock_last {n : ℕ} (blocks : Fin n → Finset (ℤ × ℤ)) (B : Finset (ℤ × ℤ)) :
    snocBlock blocks B (Fin.last n) = B := by simp [snocBlock]

theorem snocBlock_castSucc {n : ℕ} (blocks : Fin n → Finset (ℤ × ℤ)) (B : Finset (ℤ × ℤ)) (i : Fin n) :
    snocBlock blocks B i.castSucc = blocks i := by simp [snocBlock]

theorem snocReal_last {n : ℕ} (t : Fin n → ℝ) (u : ℝ) :
    snocReal t u (Fin.last n) = u := by simp [snocReal]

theorem snocReal_castSucc {n : ℕ} (t : Fin n → ℝ) (u : ℝ) (i : Fin n) :
    snocReal t u i.castSucc = t i := by simp [snocReal]

/-- **Exact Linearity of `chainCov` in the Last Parameter `u`:**
appending a super-block `U` with parameter `u` equals `interpCov C₀ C₁ u`. -/
theorem chainCov_snoc_eq_interpCov (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (U : Finset (ℤ × ℤ))
    (hdisj : PairwiseDisjointBlocks (snocBlock blocks U)) (t : Fin k → ℝ) (u : ℝ) :
    chainCov M m Λ₀ (snocBlock blocks U) (snocReal t u) =
      interpCov
        (chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 0))
        (chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 1)) u := by
  let B' := snocBlock blocks U
  ext x y
  simp only [chainCov, bkarCovMat, interpCov, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  suffices h : chainCoupling B' (snocReal t u) (sqOf M x.1) (sqOf M y.1) =
      (1 - clamp01 u) * chainCoupling B' (snocReal t 0) (sqOf M x.1) (sqOf M y.1) +
      clamp01 u * chainCoupling B' (snocReal t 1) (sqOf M x.1) (sqOf M y.1) by
    rw [h]; ring
  set Δ₁ := sqOf M x.1; set Δ₂ := sqOf M y.1
  by_cases h1 : ∃ i, Δ₁ ∈ B' i
  · by_cases h2 : ∃ j, Δ₂ ∈ B' j
    · rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩
      wlog hij : i ≤ j generalizing x y i j
      · rw [chainCoupling_symm, chainCoupling_symm B' (snocReal t 0), chainCoupling_symm B' (snocReal t 1)]
        exact this y x j hj i hi (le_of_not_ge hij)
      rw [chainCoupling_mem hdisj _ hij hi hj, chainCoupling_mem hdisj _ hij hi hj,
        chainCoupling_mem hdisj _ hij hi hj]
      by_cases hlast : j = Fin.last (k + 1)
      · by_cases hi_last : i = Fin.last (k + 1)
        · subst hi_last; subst hlast
          have he : Finset.univ.filter (fun r : Fin (k + 1) =>
              (Fin.last (k + 1)).1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1) = ∅ := by
            ext r; simp
          rw [he, Finset.prod_empty]; ring
        · subst hlast
          have hmem : Fin.last k ∈ Finset.univ.filter (fun r : Fin (k + 1) =>
              i.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
            have : i.1 < k + 1 := lt_of_le_of_ne (Fin.is_le i) (fun h => hi_last (Fin.ext h))
            omega
          have hsplit : ∀ v : ℝ,
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1),
                clamp01 (snocReal t v r) =
              clamp01 v * ∏ r ∈ (Finset.univ.filter (fun r : Fin (k + 1) =>
                  i.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1)).erase (Fin.last k),
                clamp01 (snocReal t v r) := fun v => by
            rw [← Finset.mul_prod_erase _ _ hmem, snocReal_last]
          have herase_eq : ∀ v₁ v₂ : ℝ,
              ∏ r ∈ (Finset.univ.filter (fun r : Fin (k + 1) =>
                  i.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1)).erase (Fin.last k),
                clamp01 (snocReal t v₁ r) =
              ∏ r ∈ (Finset.univ.filter (fun r : Fin (k + 1) =>
                  i.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1)).erase (Fin.last k),
                clamp01 (snocReal t v₂ r) := fun v₁ v₂ => Finset.prod_congr rfl fun r hr => by
            have hne : r ≠ Fin.last k := (Finset.mem_erase.mp hr).1
            have hlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => hne (Fin.ext h))
            have hr' : r = (⟨r.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
            rw [hr', snocReal_castSucc, snocReal_castSucc]
          rw [hsplit u, hsplit 0, hsplit 1, herase_eq 0 u, herase_eq 1 u]
          simp [clamp01]
      · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hlast (Fin.ext h))
        have hno : ∀ v₁ v₂ : ℝ,
            ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.1 ≤ r.1 ∧ r.1 < j.1), clamp01 (snocReal t v₁ r) =
            ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.1 ≤ r.1 ∧ r.1 < j.1), clamp01 (snocReal t v₂ r) :=
          fun v₁ v₂ => Finset.prod_congr rfl fun r hr => by
            have hlt : r.1 < k := by have := (Finset.mem_filter.mp hr).2.2; omega
            have hr' : r = (⟨r.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
            rw [hr', snocReal_castSucc, snocReal_castSucc]
        rw [hno 0 u, hno 1 u]; ring
    · push Not at h2
      rw [chainCoupling_symm, chainCoupling_not_mem_left _ _ h2,
        chainCoupling_symm B' (snocReal t 0), chainCoupling_not_mem_left _ _ h2,
        chainCoupling_symm B' (snocReal t 1), chainCoupling_not_mem_left _ _ h2]; ring
  · push Not at h1
    rw [chainCoupling_not_mem_left _ _ h1, chainCoupling_not_mem_left _ _ h1,
      chainCoupling_not_mem_left _ _ h1]; ring

/-- Union of all blocks in `blocks : Fin n → Finset (ℤ × ℤ)`. -/
def blocksUnion {n : ℕ} (blocks : Fin n → Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion blocks

theorem mem_blocksUnion {n : ℕ} {blocks : Fin n → Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} :
    Δ ∈ blocksUnion blocks ↔ ∃ i : Fin n, Δ ∈ blocks i := by
  simp [blocksUnion]

/-- At `u = 0`, `chainCov (snocBlock blocks U) (snocReal t 0)` decouples `blocksUnion blocks` from
its complement, agrees with `chainCov blocks t` on `blocksUnion blocks`, and agrees with
`subCov U` on `(blocksUnion blocks)ᶜ`. -/
theorem chainCov_snoc_zero_props (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (U : Finset (ℤ × ℤ))
    (hdisj : PairwiseDisjointBlocks (snocBlock blocks U)) (t : Fin k → ℝ) :
    let C0 := chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 0)
    (∀ x y : ↥(unionUnitSquares M Λ₀),
      sqOf M x.1 ∈ blocksUnion blocks → sqOf M y.1 ∉ blocksUnion blocks → C0 x y = 0) ∧
    (∀ x y : ↥(unionUnitSquares M Λ₀),
      sqOf M x.1 ∈ blocksUnion blocks → sqOf M y.1 ∈ blocksUnion blocks →
      C0 x y = chainCov M m Λ₀ blocks t x y) ∧
    (∀ x y : ↥(unionUnitSquares M Λ₀),
      sqOf M x.1 ∉ blocksUnion blocks → sqOf M y.1 ∉ blocksUnion blocks →
      C0 x y = subCov M m Λ₀ U x y) := by
  intro C0
  have hdisj_b : PairwiseDisjointBlocks blocks := fun i j hne => by
    have := hdisj i.castSucc j.castSucc (fun h => hne (Fin.castSucc_injective _ h))
    simpa [snocBlock] using this
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨i, hi⟩ := mem_blocksUnion.mp hx
    simp only [C0, chainCov, bkarCovMat, Matrix.of_apply]
    suffices h : chainCoupling (snocBlock blocks U) (snocReal t 0) (sqOf M x.1) (sqOf M y.1) = 0 by
      rw [h, zero_mul]
    by_cases hyU : sqOf M y.1 ∈ U
    · rw [chainCoupling_mem hdisj (snocReal t 0) (Fin.le_last i.castSucc)
        (by simpa [snocBlock] using hi) (by simpa [snocBlock] using hyU)]
      refine Finset.prod_eq_zero (i := Fin.last k) ?_ (by simp [snocReal, clamp01])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_last]
      exact ⟨Nat.le_of_lt_succ i.2, Nat.lt_succ_self k⟩
    · have hnot : ∀ j : Fin (k + 2), sqOf M y.1 ∉ snocBlock blocks U j := fun j hj => by
        by_cases hjl : j = Fin.last (k + 1)
        · subst hjl; exact hyU (by simpa [snocBlock] using hj)
        · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
          have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hjeq, show snocBlock blocks U _ = blocks ⟨j.1, hjlt⟩ from Fin.snoc_castSucc _ _ _] at hj
          exact hy (mem_blocksUnion.mpr ⟨⟨j.1, hjlt⟩, hj⟩)
      rw [chainCoupling_symm, chainCoupling_not_mem_left _ _ hnot, if_neg]
      intro hEq; exact hy (hEq ▸ hx)
  · intro x y hx hy
    obtain ⟨i, hi⟩ := mem_blocksUnion.mp hx
    obtain ⟨j, hj⟩ := mem_blocksUnion.mp hy
    simp only [C0, chainCov, bkarCovMat, Matrix.of_apply]; congr 1
    wlog hij : i ≤ j generalizing x y i j
    · rw [chainCoupling_symm (snocBlock blocks U), chainCoupling_symm blocks]
      exact this y x hy hx j hj i hi (le_of_not_ge hij)
    rw [chainCoupling_mem hdisj (snocReal t 0) (Fin.castSucc_le_castSucc_iff.mpr hij)
        (by simpa [snocBlock] using hi) (by simpa [snocBlock] using hj),
      chainCoupling_mem hdisj_b t hij hi hj]
    refine Finset.prod_bij (fun r hr => (⟨r.1, by
        have := (Finset.mem_filter.mp hr).2.2; simp only [Fin.val_castSucc] at this; omega⟩ : Fin k))
      ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, h1, h2⟩
      exact ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
    · intro r hr
      have hlt : r.1 < k := by have := (Finset.mem_filter.mp hr).2.2; simp only [Fin.val_castSucc] at this; omega
      have hr' : r = (⟨r.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      conv_lhs => rw [hr', show snocReal t 0 (⟨r.1, hlt⟩ : Fin k).castSucc = t ⟨r.1, hlt⟩ from Fin.snoc_castSucc _ _ _]
  · intro x y hx hy
    simp only [C0, subCov, chainCov, bkarCovMat, Matrix.of_apply]; congr 1
    by_cases hxU : sqOf M x.1 ∈ U
    · by_cases hyU : sqOf M y.1 ∈ U
      · rw [chainCoupling_mem hdisj (snocReal t 0) (le_refl (Fin.last (k + 1)))
          (by simpa [snocBlock] using hxU) (by simpa [snocBlock] using hyU),
          chainCoupling_mem (fun i j h => (h (Fin.ext (by omega))).elim) _ (le_refl (0 : Fin 1)) hxU hyU]
        have he1 : Finset.univ.filter (fun r : Fin (k + 1) =>
            (Fin.last (k + 1)).1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1) = ∅ := by ext r; simp
        have he2 : Finset.univ.filter (fun r : Fin 0 => (0 : Fin 1).1 ≤ r.1 ∧ r.1 < (0 : Fin 1).1) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun r _ => Fin.elim0 r
        rw [he1, he2, Finset.prod_empty, Finset.prod_empty]
      · have hnot : ∀ j : Fin (k + 2), sqOf M y.1 ∉ snocBlock blocks U j := fun j hj => by
          by_cases hjl : j = Fin.last (k + 1)
          · subst hjl; exact hyU (by simpa [snocBlock] using hj)
          · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
            have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hjeq, show snocBlock blocks U _ = blocks ⟨j.1, hjlt⟩ from Fin.snoc_castSucc _ _ _] at hj
            exact hy (mem_blocksUnion.mpr ⟨⟨j.1, hjlt⟩, hj⟩)
        rw [chainCoupling_symm (snocBlock blocks U), chainCoupling_not_mem_left _ _ hnot,
          chainCoupling_symm (fun _ : Fin 1 => U), chainCoupling_not_mem_left _ _ (fun _ => hyU)]
    · have hnot : ∀ j : Fin (k + 2), sqOf M x.1 ∉ snocBlock blocks U j := fun j hj => by
        by_cases hjl : j = Fin.last (k + 1)
        · subst hjl; exact hxU (by simpa [snocBlock] using hj)
        · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
          have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hjeq, show snocBlock blocks U _ = blocks ⟨j.1, hjlt⟩ from Fin.snoc_castSucc _ _ _] at hj
          exact hx (mem_blocksUnion.mpr ⟨⟨j.1, hjlt⟩, hj⟩)
      rw [chainCoupling_not_mem_left _ _ hnot, chainCoupling_not_mem_left _ _ (fun _ => hxU)]

/-- Entrywise difference `(C₁ - C₀)_{xy}` between `u = 1` and `u = 0` on `snocBlock blocks U`. -/
theorem chainCov_snoc_sub_entry (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (U : Finset (ℤ × ℤ))
    (hdisj : PairwiseDisjointBlocks (snocBlock blocks U)) (t : Fin k → ℝ)
    (x y : ↥(unionUnitSquares M Λ₀)) :
    chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 1) x y -
      chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 0) x y =
      ((∑ i : Fin (k + 1), if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ U then chainTailProd t i else 0) +
       (∑ i : Fin (k + 1), if sqOf M y.1 ∈ blocks i ∧ sqOf M x.1 ∈ U then chainTailProd t i else 0)) *
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 := by
  let B' := snocBlock blocks U
  simp only [chainCov, bkarCovMat, Matrix.of_apply, ← sub_mul]
  congr 1
  have htail : ∀ (i : Fin (k + 1)) (Δ₁ Δ₂ : ℤ × ℤ), Δ₁ ∈ blocks i → Δ₂ ∈ U →
      chainCoupling B' (snocReal t 1) Δ₁ Δ₂ - chainCoupling B' (snocReal t 0) Δ₁ Δ₂ =
        chainTailProd t i := fun i Δ₁ Δ₂ h₁ h₂ => by
    rw [chainCoupling_mem hdisj (snocReal t 1) (Fin.le_last i.castSucc)
        (by simpa [B', snocBlock] using h₁) (by simpa [B', snocBlock] using h₂),
      chainCoupling_mem hdisj (snocReal t 0) (Fin.le_last i.castSucc)
        (by simpa [B', snocBlock] using h₁) (by simpa [B', snocBlock] using h₂)]
    have hmem : Fin.last k ∈ Finset.univ.filter (fun r : Fin (k + 1) =>
        i.castSucc.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_last]
      exact ⟨Nat.le_of_lt_succ i.2, Nat.lt_succ_self k⟩
    have h0 : ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) =>
        i.castSucc.1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1), clamp01 (snocReal t 0 r) = 0 :=
      Finset.prod_eq_zero hmem (by simp [snocReal, clamp01])
    rw [h0, sub_zero, ← Finset.mul_prod_erase _ _ hmem,
      show snocReal t 1 (Fin.last k) = 1 from Fin.snoc_last _ _,
      clamp01_eq_self zero_le_one le_rfl, one_mul]
    unfold chainTailProd
    refine Finset.prod_bij (fun r hr => (⟨r.1, lt_of_le_of_ne (Fin.is_le r)
        (fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h))⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro r hr
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r hr
      have h1 := (Finset.mem_filter.mp hr).2
      refine ⟨r.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simp⟩⟩, Fin.ext rfl⟩
    · intro r hr
      have hlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h))
      have hr' : r = (⟨r.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      conv_lhs => rw [hr', show snocReal t 1 (⟨r.1, hlt⟩ : Fin k).castSucc = t ⟨r.1, hlt⟩ from Fin.snoc_castSucc _ _ _]
  have hdisj_b : PairwiseDisjointBlocks blocks := fun i j hne => by
    have := hdisj i.castSucc j.castSucc (fun h => hne (Fin.castSucc_injective _ h))
    simpa [snocBlock] using this
  have hdisj_U : ∀ i : Fin (k + 1), Disjoint (blocks i) U := fun i => by
    have := hdisj i.castSucc (Fin.last (k + 1)) (Fin.castSucc_ne_last i)
    simpa [snocBlock] using this
  by_cases hx : ∃ i, sqOf M x.1 ∈ blocks i
  · rcases hx with ⟨i, hxi⟩
    have hx_notU : sqOf M x.1 ∉ U := Finset.disjoint_left.mp (hdisj_U i) hxi
    by_cases hyU : sqOf M y.1 ∈ U
    · rw [htail i _ _ hxi hyU]
      have h2 : ∑ j : Fin (k + 1), (if sqOf M y.1 ∈ blocks j ∧ sqOf M x.1 ∈ U then chainTailProd t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hx_notU]
      rw [h2, add_zero, Finset.sum_eq_single i
        (fun j _ hj => if_neg fun h => Finset.disjoint_left.mp (hdisj_b j i hj) h.1 hxi)
        (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨hxi, hyU⟩]
    · have h1 : ∑ j : Fin (k + 1), (if sqOf M x.1 ∈ blocks j ∧ sqOf M y.1 ∈ U then chainTailProd t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hyU]
      have h2 : ∑ j : Fin (k + 1), (if sqOf M y.1 ∈ blocks j ∧ sqOf M x.1 ∈ U then chainTailProd t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hx_notU]
      rw [h1, h2, add_zero, sub_eq_zero]
      by_cases hy : ∃ j, sqOf M y.1 ∈ blocks j
      · rcases hy with ⟨j, hyj⟩
        wlog hij : i ≤ j generalizing x y i j
        · rw [chainCoupling_symm B' (snocReal t 1), chainCoupling_symm B' (snocReal t 0)]
          exact this y x j hyj (Finset.disjoint_left.mp (hdisj_U j) hyj)
            (Finset.disjoint_left.mp (hdisj_U i) hxi) (Finset.sum_eq_zero fun l _ => by simp [Finset.disjoint_left.mp (hdisj_U i) hxi])
            (Finset.sum_eq_zero fun l _ => by simp [Finset.disjoint_left.mp (hdisj_U j) hyj])
            i hxi (le_of_not_ge hij)
        rw [chainCoupling_mem hdisj (snocReal t 1) (Fin.castSucc_le_castSucc_iff.mpr hij)
            (by simpa [B', snocBlock] using hxi) (by simpa [B', snocBlock] using hyj),
          chainCoupling_mem hdisj (snocReal t 0) (Fin.castSucc_le_castSucc_iff.mpr hij)
            (by simpa [B', snocBlock] using hxi) (by simpa [B', snocBlock] using hyj)]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hlt : r.1 < k := by have := (Finset.mem_filter.mp hr).2.2; simp only [Fin.val_castSucc] at this; omega
        have hr' : r = (⟨r.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hr', snocReal_castSucc, snocReal_castSucc]
      · have hnot : ∀ j : Fin (k + 2), sqOf M y.1 ∉ B' j := fun j hj => by
          by_cases hjl : j = Fin.last (k + 1)
          · subst hjl; exact hyU (by simpa [B', snocBlock] using hj)
          · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
            have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hjeq, show B' _ = blocks ⟨j.1, hjlt⟩ from Fin.snoc_castSucc _ _ _] at hj
            exact hy ⟨⟨j.1, hjlt⟩, hj⟩
        rw [chainCoupling_symm B' (snocReal t 1), chainCoupling_not_mem_left _ _ hnot,
          chainCoupling_symm B' (snocReal t 0), chainCoupling_not_mem_left _ _ hnot]
  · by_cases hxU : sqOf M x.1 ∈ U
    · by_cases hy : ∃ i, sqOf M y.1 ∈ blocks i
      · rcases hy with ⟨i, hyi⟩
        have hy_notU : sqOf M y.1 ∉ U := Finset.disjoint_left.mp (hdisj_U i) hyi
        rw [chainCoupling_symm B' (snocReal t 1), chainCoupling_symm B' (snocReal t 0), htail i _ _ hyi hxU]
        have h1 : ∑ j : Fin (k + 1), (if sqOf M x.1 ∈ blocks j ∧ sqOf M y.1 ∈ U then chainTailProd t j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hy_notU]
        rw [h1, zero_add, Finset.sum_eq_single i
          (fun j _ hj => if_neg fun h => Finset.disjoint_left.mp (hdisj_b j i hj) h.1 hyi)
          (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨hyi, hxU⟩]
      · have h1 : ∑ j : Fin (k + 1), (if sqOf M x.1 ∈ blocks j ∧ sqOf M y.1 ∈ U then chainTailProd t j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [show sqOf M x.1 ∉ blocks j from fun h => hx ⟨j, h⟩]
        have h2 : ∑ j : Fin (k + 1), (if sqOf M y.1 ∈ blocks j ∧ sqOf M x.1 ∈ U then chainTailProd t j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [show sqOf M y.1 ∉ blocks j from fun h => hy ⟨j, h⟩]
        rw [h1, h2, add_zero, sub_eq_zero]
        by_cases hyU : sqOf M y.1 ∈ U
        · rw [chainCoupling_mem hdisj (snocReal t 1) (le_refl (Fin.last (k + 1)))
              (by simpa [B', snocBlock] using hxU) (by simpa [B', snocBlock] using hyU),
            chainCoupling_mem hdisj (snocReal t 0) (le_refl (Fin.last (k + 1)))
              (by simpa [B', snocBlock] using hxU) (by simpa [B', snocBlock] using hyU)]
          have he : Finset.univ.filter (fun r : Fin (k + 1) =>
              (Fin.last (k + 1)).1 ≤ r.1 ∧ r.1 < (Fin.last (k + 1)).1) = ∅ := by ext r; simp
          rw [he, Finset.prod_empty, Finset.prod_empty]
        · have hnot : ∀ j : Fin (k + 2), sqOf M y.1 ∉ B' j := fun j hj => by
            by_cases hjl : j = Fin.last (k + 1)
            · subst hjl; exact hyU (by simpa [B', snocBlock] using hj)
            · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
              have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              rw [hjeq, show B' _ = blocks ⟨j.1, hjlt⟩ from Fin.snoc_castSucc _ _ _] at hj
              exact hy ⟨⟨j.1, hjlt⟩, hj⟩
          rw [chainCoupling_symm B' (snocReal t 1), chainCoupling_not_mem_left _ _ hnot,
            chainCoupling_symm B' (snocReal t 0), chainCoupling_not_mem_left _ _ hnot]
    · have hnot : ∀ j : Fin (k + 2), sqOf M x.1 ∉ B' j := fun j hj => by
        by_cases hjl : j = Fin.last (k + 1)
        · subst hjl; exact hxU (by simpa [B', snocBlock] using hj)
        · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
          have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hjeq, show B' _ = blocks ⟨j.1, hjlt⟩ from Fin.snoc_castSucc _ _ _] at hj
          exact hx ⟨⟨j.1, hjlt⟩, hj⟩
      have h1 : ∑ j : Fin (k + 1), (if sqOf M x.1 ∈ blocks j ∧ sqOf M y.1 ∈ U then chainTailProd t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show sqOf M x.1 ∉ blocks j from fun h => hx ⟨j, h⟩]
      have h2 : ∑ j : Fin (k + 1), (if sqOf M y.1 ∈ blocks j ∧ sqOf M x.1 ∈ U then chainTailProd t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hxU]
      rw [h1, h2, add_zero, chainCoupling_not_mem_left _ _ hnot, chainCoupling_not_mem_left _ _ hnot, sub_self]

/-- **Exact Merging at `u = 1`:** pulling block `B'` out of `U = B' ∪ U'` with parameter `1`
between `B'` and `U'` leaves `chainCov` completely unchanged. -/
theorem chainCov_snoc_one_eq (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (B' U' : Finset (ℤ × ℤ))
    (hdisj2 : PairwiseDisjointBlocks (snocBlock (snocBlock blocks B') U')) (t : Fin k → ℝ) (u : ℝ) :
    chainCov M m Λ₀ (snocBlock (snocBlock blocks B') U') (snocReal (snocReal t u) 1) =
      chainCov M m Λ₀ (snocBlock blocks (B' ∪ U')) (snocReal t u) := by
  let B2 := snocBlock (snocBlock blocks B') U'
  let B1 := snocBlock blocks (B' ∪ U')
  let t2 := snocReal (snocReal t u) 1
  let t1 := snocReal t u
  have hdisj1 : PairwiseDisjointBlocks B1 := by
    intro i j hne
    refine Finset.disjoint_left.mpr fun Δ hΔi hΔj => ?_
    by_cases hi : i = Fin.last (k + 1)
    · subst hi; simp only [B1, snocBlock, Fin.snoc_last, Finset.mem_union] at hΔi
      have hj : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hne.symm (Fin.ext h))
      have hj' : j = (⟨j.1, hj⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
      rw [hj', show B1 _ = blocks ⟨j.1, hj⟩ from Fin.snoc_castSucc _ _ _] at hΔj
      rcases hΔi with hB' | hU'
      · have hd := hdisj2 (Fin.last (k + 1)).castSucc (⟨j.1, hj⟩ : Fin (k + 1)).castSucc.castSucc (by
          intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [snocBlock_castSucc, snocBlock_last, snocBlock_castSucc, snocBlock_castSucc] at hd
        exact Finset.disjoint_left.mp hd hB' hΔj
      · have hd := hdisj2 (Fin.last (k + 2)) (⟨j.1, hj⟩ : Fin (k + 1)).castSucc.castSucc (by
          intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [snocBlock_last, snocBlock_castSucc, snocBlock_castSucc] at hd
        exact Finset.disjoint_left.mp hd hU' hΔj
    · by_cases hj : j = Fin.last (k + 1)
      · subst hj; simp only [B1, snocBlock, Fin.snoc_last, Finset.mem_union] at hΔj
        have hi' : i.1 < k + 1 := lt_of_le_of_ne (Fin.is_le i) (fun h => hi (Fin.ext h))
        have hieq : i = (⟨i.1, hi'⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [hieq, show B1 _ = blocks ⟨i.1, hi'⟩ from Fin.snoc_castSucc _ _ _] at hΔi
        rcases hΔj with hB' | hU'
        · have hd := hdisj2 (⟨i.1, hi'⟩ : Fin (k + 1)).castSucc.castSucc (Fin.last (k + 1)).castSucc (by
            intro h; have := congrArg Fin.val h; simp at this; omega)
          rw [snocBlock_castSucc, snocBlock_castSucc, snocBlock_castSucc, snocBlock_last] at hd
          exact Finset.disjoint_left.mp hd hΔi hB'
        · have hd := hdisj2 (⟨i.1, hi'⟩ : Fin (k + 1)).castSucc.castSucc (Fin.last (k + 2)) (by
            intro h; have := congrArg Fin.val h; simp at this; omega)
          rw [snocBlock_castSucc, snocBlock_castSucc, snocBlock_last] at hd
          exact Finset.disjoint_left.mp hd hΔi hU'
      · have hi' : i.1 < k + 1 := lt_of_le_of_ne (Fin.is_le i) (fun h => hi (Fin.ext h))
        have hj' : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
        have hieq : i = (⟨i.1, hi'⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        have hjeq : j = (⟨j.1, hj'⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [hieq, show B1 _ = blocks ⟨i.1, hi'⟩ from Fin.snoc_castSucc _ _ _] at hΔi
        rw [hjeq, show B1 _ = blocks ⟨j.1, hj'⟩ from Fin.snoc_castSucc _ _ _] at hΔj
        have hd := hdisj2 (⟨i.1, hi'⟩ : Fin (k + 1)).castSucc.castSucc (⟨j.1, hj'⟩ : Fin (k + 1)).castSucc.castSucc (by
          intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; simpa using this)))
        rw [snocBlock_castSucc, snocBlock_castSucc, snocBlock_castSucc, snocBlock_castSucc] at hd
        exact Finset.disjoint_left.mp hd hΔi hΔj
  ext x y
  simp only [chainCov, bkarCovMat, Matrix.of_apply]; congr 1
  set Δ₁ := sqOf M x.1; set Δ₂ := sqOf M y.1
  have hmem_iff : ∀ Δ, (∃ i : Fin (k + 3), Δ ∈ B2 i) ↔ (∃ i : Fin (k + 2), Δ ∈ B1 i) := fun Δ => by
    constructor
    · rintro ⟨i, hi⟩
      by_cases h1 : i = Fin.last (k + 2)
      · subst h1; exact ⟨Fin.last (k + 1), by simp [B1, snocBlock, Finset.mem_union]; right; simpa [B2, snocBlock] using hi⟩
      · have hi1 : i.1 < k + 2 := lt_of_le_of_ne (Fin.is_le i) (fun h => h1 (Fin.ext h))
        by_cases h2 : i.1 = k + 1
        · exact ⟨Fin.last (k + 1), by
            simp only [B1, snocBlock, Fin.snoc_last, Finset.mem_union]; left
            have : i = (Fin.last (k + 1)).castSucc := Fin.ext h2
            rw [this] at hi; simpa [B2, snocBlock] using hi⟩
        · have hi0 : i.1 < k + 1 := by omega
          refine ⟨(⟨i.1, hi0⟩ : Fin (k + 1)).castSucc, ?_⟩
          have heqi : i = (⟨i.1, hi0⟩ : Fin (k + 1)).castSucc.castSucc := Fin.ext rfl
          dsimp only [B2] at hi; rw [heqi, snocBlock_castSucc, snocBlock_castSucc] at hi
          change Δ ∈ snocBlock blocks (B' ∪ U') (⟨i.1, hi0⟩ : Fin (k + 1)).castSucc
          rw [snocBlock_castSucc]; exact hi
    · rintro ⟨i, hi⟩
      by_cases h1 : i = Fin.last (k + 1)
      · subst h1; simp only [B1, snocBlock, Fin.snoc_last, Finset.mem_union] at hi
        rcases hi with hB' | hU'
        · exact ⟨(Fin.last (k + 1)).castSucc, by simp [B2, snocBlock, hB']⟩
        · exact ⟨Fin.last (k + 2), by simp [B2, snocBlock, hU']⟩
      · have hi0 : i.1 < k + 1 := lt_of_le_of_ne (Fin.is_le i) (fun h => h1 (Fin.ext h))
        have heqi : i = (⟨i.1, hi0⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        dsimp only [B1] at hi; rw [heqi, snocBlock_castSucc] at hi
        refine ⟨(⟨i.1, hi0⟩ : Fin (k + 1)).castSucc.castSucc, ?_⟩
        change Δ ∈ snocBlock (snocBlock blocks B') U' (⟨i.1, hi0⟩ : Fin (k + 1)).castSucc.castSucc
        rw [snocBlock_castSucc, snocBlock_castSucc]; exact hi
  by_cases hm1 : ∃ i, Δ₁ ∈ B2 i
  · by_cases hm2 : ∃ j, Δ₂ ∈ B2 j
    · rcases hm1 with ⟨i, hi⟩; rcases hm2 with ⟨j, hj⟩
      wlog hij : i ≤ j generalizing x y i j
      · rw [chainCoupling_symm B2, chainCoupling_symm B1]; exact this y x j hj i hi (le_of_not_ge hij)
      let clampIdx : Fin (k + 3) → Fin (k + 2) := fun r =>
        if hr : r.1 < k + 2 then ⟨r.1, hr⟩ else Fin.last (k + 1)
      have hmem1 : ∀ (r : Fin (k + 3)) (Δ : ℤ × ℤ), Δ ∈ B2 r → Δ ∈ B1 (clampIdx r) := fun r Δ hr => by
        dsimp only [clampIdx]; split_ifs with hlt
        · by_cases hEq : r.1 = k + 1
          · have hr1 : r = (Fin.last (k + 1)).castSucc := Fin.ext hEq
            have hci : (⟨r.1, hlt⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext hEq
            rw [hci]; rw [hr1] at hr; simp [B1, snocBlock, Finset.mem_union]; left; simpa [B2, snocBlock] using hr
          · have hr0 : r.1 < k + 1 := by omega
            have hr1 : r = (⟨r.1, hr0⟩ : Fin (k + 1)).castSucc.castSucc := Fin.ext rfl
            have hci : (⟨r.1, hlt⟩ : Fin (k + 2)) = (⟨r.1, hr0⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hci]; dsimp only [B2] at hr; rw [hr1, snocBlock_castSucc, snocBlock_castSucc] at hr
            change Δ ∈ snocBlock blocks (B' ∪ U') (⟨r.1, hr0⟩ : Fin (k + 1)).castSucc
            rw [snocBlock_castSucc]; exact hr
        · have hrlt := r.isLt
          have hr1 : r = Fin.last (k + 2) := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hr1] at hr; simp [B1, snocBlock, Finset.mem_union]; right; simpa [B2, snocBlock] using hr
      have hcle : clampIdx i ≤ clampIdx j := by
        dsimp only [clampIdx]; split_ifs <;> simp only [Fin.le_def, Fin.val_last] at hij ⊢ <;> omega
      rw [chainCoupling_mem hdisj2 t2 hij hi hj,
        chainCoupling_mem hdisj1 t1 hcle (hmem1 i Δ₁ hi) (hmem1 j Δ₂ hj)]
      let S2 := Finset.univ.filter (fun r : Fin (k + 2) => i.1 ≤ r.1 ∧ r.1 < j.1)
      have hprod_eq : ∏ r ∈ S2, clamp01 (t2 r) = ∏ r ∈ S2.erase (Fin.last (k + 1)), clamp01 (t2 r) := by
        by_cases hm : Fin.last (k + 1) ∈ S2
        · rw [← Finset.mul_prod_erase S2 _ hm, show t2 (Fin.last (k + 1)) = 1 from Fin.snoc_last _ _,
            clamp01_eq_self zero_le_one le_rfl, one_mul]
        · rw [Finset.erase_eq_of_notMem hm]
      rw [hprod_eq]
      refine Finset.prod_bij (fun r hr => (⟨r.1, lt_of_le_of_ne (Fin.is_le r)
          (fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h))⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_erase.mp hr with ⟨hne, hr2⟩
        rcases Finset.mem_filter.mp hr2 with ⟨_, h1, h2⟩
        have hrlt : r.1 < k + 1 := lt_of_le_of_ne (Fin.is_le r) (fun h => hne (Fin.ext h))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [clampIdx]; split_ifs <;> simp <;> omega
        · dsimp only [clampIdx]; split_ifs <;> simp <;> omega
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, h1, h2⟩
        refine ⟨r.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩, Fin.ext rfl⟩
        · dsimp only [clampIdx] at h1; split_ifs at h1 <;> simp at h1 ⊢ <;> omega
        · dsimp only [clampIdx] at h2; split_ifs at h2 <;> simp at h2 ⊢ <;> omega
      · intro r hr
        have hlt : r.1 < k + 1 := lt_of_le_of_ne (Fin.is_le r) (fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h))
        have hr' : r = (⟨r.1, hlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        conv_lhs => rw [hr', show t2 (⟨r.1, hlt⟩ : Fin (k + 1)).castSucc = t1 ⟨r.1, hlt⟩ from Fin.snoc_castSucc _ _ _]
    · have hm2' : ¬ ∃ j, Δ₂ ∈ B1 j := fun h => hm2 ((hmem_iff Δ₂).mpr h)
      push Not at hm2 hm2'
      rw [chainCoupling_symm B2, chainCoupling_not_mem_left B2 _ hm2,
        chainCoupling_symm B1, chainCoupling_not_mem_left B1 _ hm2']
  · have hm1' : ¬ ∃ i, Δ₁ ∈ B1 i := fun h => hm1 ((hmem_iff Δ₁).mpr h)
    push Not at hm1 hm1'
    rw [chainCoupling_not_mem_left B2 _ hm1, chainCoupling_not_mem_left B1 _ hm1']

end

end SymmetryPhysics.QFT2D.Phi42D
