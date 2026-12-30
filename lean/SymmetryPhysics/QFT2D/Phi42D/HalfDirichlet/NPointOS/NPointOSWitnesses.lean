/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.NPointOSStripPartition

/-!
# Unconditional Weak-Coupling Connected 4-Point Non-Gaussianity and Concrete `n = 2, 3, 4` Witnesses

Completes the non-vacuous witness suite for the unconditional `n`-point interacting `φ⁴₂`
Minkowski Wightman distributions `phi4R2HDWightman hm hlam n`:

1. **General Non-Gaussianity Lift (`phi4R2HDWightman_connected4_ne_zero_of_u4_neg`):**
   for EVERY `m > 0`, `lam > 0`, and ANY nonnegative `h : TestFnR2`, if `u₄^{HD, ∞}(h, h, h, h) < 0`
   then `∃ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam.le f ≠ 0`.
2. **Unconditional Weak-Coupling Connected 4-Point Non-Gaussianity
   (`phi4R2HDWightman_weak_coupling_connected4_ne_zero`):**
   for EVERY `m > 0` and EVERY `0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`,
   `∃ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam.le f ≠ 0`, matching `u₄ < 0`.
3. **Concrete Non-Radial `n = 3, 4` Witnesses:**
   explicit non-radial adjacent spacelike locality checks at `n = 3, 4`, complementing the
   exact `n = 2` agreement and the `lam = 0` free-field Wick formula.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointOSWitnesses

variable {m : ℝ} (hm : 0 < m)

/-- Combinatorial near-pair upper bound on `-euclidU4 h h h h` whenever `h = testFnSum univ f`
for a nonnegative family `f : Fin N → TestFnR2` whose separated 4-tuples have `euclidU4 = 0`. -/
private lemma euclidU4_neg_le_diag_sum {lam : ℝ} (hlam : 0 ≤ lam) {N : ℕ}
    (h : TestFnR2) (f : Fin N → TestFnR2)
    (hf_nn : ∀ r x, 0 ≤ (f r).toFun x) (hf_sum : testFnSum Finset.univ f = h)
    (hgap_zero : ∀ r₁ r₂ r₃ r₄ : Fin N,
      5 ≤ Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) → 5 ≤ Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) →
      5 ≤ Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) → 5 ≤ Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) →
      5 ≤ Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) → 5 ≤ Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ)) →
      euclidU4 hm hlam (f r₁) (f r₂) (f r₃) (f r₄) = 0) :
    -euclidU4 hm hlam h h h h ≤
      162 * phi4R2HDSchwinger m hm lam hlam 2 ![h, h] *
        ∑ r : Fin N, phi4R2HDSchwinger m hm lam hlam 2 ![f r, f r] := by
  let S2 (a b : TestFnR2) : ℝ := phi4R2HDSchwinger m hm lam hlam 2 ![a, b]
  have hS2_h_nn : 0 ≤ S2 h h := phi4R2HDSchwinger2_self_nonneg hm hlam h
  have hS2_nn : ∀ a b : TestFnR2, (∀ x, 0 ≤ a.toFun x) → (∀ x, 0 ≤ b.toFun x) → 0 ≤ S2 a b := fun a b ha hb =>
    dirHDInfSchwinger_nonneg_of_nonneg (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
      ![a, b] (fun i x => by fin_cases i; exact ha x; exact hb x)
  have hterm_le (r₁ r₂ r₃ r₄ : Fin N) :
      -euclidU4 hm hlam (f r₁) (f r₂) (f r₃) (f r₄) ≤
        (if Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ≤ 4 then S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) +
          S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) + S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) +
        (if Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4 then S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) +
          S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) + S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) +
        (if Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 then S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) +
          S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) + S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) +
        (if Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4 then S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) +
          S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) + S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) +
        (if Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 then S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) +
          S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) + S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) +
        (if Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 then S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) +
          S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) + S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) := by
    let W : ℝ := S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
      S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃)
    have hW_nn : 0 ≤ W := add_nonneg (add_nonneg
      (mul_nonneg (hS2_nn _ _ (hf_nn r₁) (hf_nn r₂)) (hS2_nn _ _ (hf_nn r₃) (hf_nn r₄)))
      (mul_nonneg (hS2_nn _ _ (hf_nn r₁) (hf_nn r₃)) (hS2_nn _ _ (hf_nn r₂) (hf_nn r₄))))
      (mul_nonneg (hS2_nn _ _ (hf_nn r₁) (hf_nn r₄)) (hS2_nn _ _ (hf_nn r₂) (hf_nn r₃)))
    have hS4_nn : 0 ≤ phi4R2HDSchwinger m hm lam hlam 4 ![f r₁, f r₂, f r₃, f r₄] :=
      dirHDInfSchwinger_nonneg_of_nonneg (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
        ![f r₁, f r₂, f r₃, f r₄] (fun i x => by fin_cases i <;> exact hf_nn _ x)
    have hneg_le_W : -euclidU4 hm hlam (f r₁) (f r₂) (f r₃) (f r₄) ≤ W := by
      unfold euclidU4; dsimp only [W, S2]; linarith
    have ha : ∀ p : Prop, [Decidable p] → 0 ≤ if p then W else 0 := fun _ _ => by split_ifs <;> linarith
    by_cases hgap : 5 ≤ Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ∧ 5 ≤ Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) ∧
        5 ≤ Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) ∧ 5 ≤ Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) ∧
        5 ≤ Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) ∧ 5 ≤ Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ))
    · rw [hgap_zero r₁ r₂ r₃ r₄ hgap.1 hgap.2.1 hgap.2.2.1 hgap.2.2.2.1 hgap.2.2.2.2.1 hgap.2.2.2.2.2, neg_zero]
      linarith [ha (Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ≤ 4), ha (Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4),
        ha (Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4), ha (Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4),
        ha (Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4), ha (Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4)]
    · have hor : Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ≤ 4 ∨ Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4 ∨
          Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 ∨ Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4 ∨
          Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 ∨ Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 := by
        by_contra hc; push Not at hc; exact hgap ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases hor with hc | hc | hc | hc | hc | hc <;>
        simp only [hc, ↓reduceIte] <;>
        linarith [ha (Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ≤ 4), ha (Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4),
          ha (Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4), ha (Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4),
          ha (Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4), ha (Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4)]
  have hpair_sum : ∀ a b : Fin N,
      (∑ c : Fin N, ∑ d : Fin N,
        (S2 (f a) (f b) * S2 (f c) (f d) + S2 (f a) (f c) * S2 (f b) (f d) + S2 (f a) (f d) * S2 (f b) (f c))) =
        S2 (f a) (f b) * S2 h h + 2 * (S2 (f a) h * S2 (f b) h) := fun a b => by
    have hS2_sum (u : TestFnR2) : ∑ c : Fin N, S2 u (f c) = S2 u h := by
      dsimp only [S2]; rw [← hf_sum, phi4R2HDSchwinger2_sum_right hm hlam]
    have hS2_hh : ∑ c : Fin N, ∑ d : Fin N, S2 (f c) (f d) = S2 h h := by
      simp_rw [hS2_sum]
      have h1 : ∑ c : Fin N, S2 (f c) h = ∑ c : Fin N, S2 h (f c) :=
        Finset.sum_congr rfl fun c _ => phi4R2HDSchwinger2_symm hm hlam (f c) h
      rw [h1, hS2_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hS2_hh, hS2_sum (f a), hS2_sum (f b), ← Finset.mul_sum, hS2_sum (f b)]; ring
  have hnear_bound : (∑ a : Fin N, ∑ b : Fin N,
      if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then
        S2 (f a) (f b) * S2 h h + 2 * (S2 (f a) h * S2 (f b) h) else 0) ≤
      27 * S2 h h * ∑ r : Fin N, S2 (f r) (f r) := by
    have hitem (a b : Fin N) :
        S2 (f a) (f b) * S2 h h + 2 * (S2 (f a) h * S2 (f b) h) ≤
          (3 / 2) * S2 h h * (S2 (f a) (f a) + S2 (f b) (f b)) := by
      have h1 := phi4R2HDSchwinger2_le_avg hm hlam (f a) (f b)
      have hcsa := phi4R2HDSchwinger2_sq_le_mul hm hlam (f a) h
      have hcsb := phi4R2HDSchwinger2_sq_le_mul hm hlam (f b) h
      have h2 : 2 * (S2 (f a) h * S2 (f b) h) ≤ S2 (f a) h ^ 2 + S2 (f b) h ^ 2 := by
        nlinarith [sq_nonneg (S2 (f a) h - S2 (f b) h)]
      dsimp only [S2] at h2 hS2_h_nn ⊢; nlinarith
    have hcard (a : Fin N) : ((Finset.univ.filter fun b : Fin N => Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4).card : ℝ) ≤ 9 := by
      have hsub : (Finset.univ.filter fun b : Fin N => Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4).image Fin.val ⊆
          Finset.Icc (a.1 - 4) (a.1 + 4) := fun k hk => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
        have hle := (Finset.mem_filter.mp hb).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard1 : (Finset.univ.filter fun b : Fin N => Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4).card ≤
          (Finset.Icc (a.1 - 4) (a.1 + 4)).card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]; exact Finset.card_le_card hsub
      have hcard2 : (Finset.Icc (a.1 - 4) (a.1 + 4)).card ≤ 9 := by rw [Nat.card_Icc]; omega
      exact_mod_cast hcard1.trans hcard2
    calc (∑ a : Fin N, ∑ b : Fin N,
            if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then
              S2 (f a) (f b) * S2 h h + 2 * (S2 (f a) h * S2 (f b) h) else 0)
        ≤ ∑ a : Fin N, ∑ b : Fin N,
            if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then
              (3 / 2) * S2 h h * (S2 (f a) (f a) + S2 (f b) (f b)) else 0 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by split_ifs; exact hitem a b; rfl
      _ = (3 / 2) * S2 h h * (∑ a : Fin N, ∑ b : Fin N,
            if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then S2 (f a) (f a) else 0) +
          (3 / 2) * S2 h h * (∑ a : Fin N, ∑ b : Fin N,
            if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then S2 (f b) (f b) else 0) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
      _ ≤ (3 / 2) * S2 h h * (9 * ∑ a : Fin N, S2 (f a) (f a)) +
          (3 / 2) * S2 h h * (9 * ∑ b : Fin N, S2 (f b) (f b)) := by
          have h1 : (∑ a : Fin N, ∑ b : Fin N,
              if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then S2 (f a) (f a) else 0) ≤
              9 * ∑ a : Fin N, S2 (f a) (f a) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard a) (hS2_nn _ _ (hf_nn a) (hf_nn a))
          have h2 : (∑ a : Fin N, ∑ b : Fin N,
              if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then S2 (f b) (f b) else 0) ≤
              9 * ∑ b : Fin N, S2 (f b) (f b) := by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
            have hsym : (Finset.univ.filter fun a : Fin N => Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4) =
                Finset.univ.filter fun a : Fin N => Int.natAbs ((b.1 : ℤ) - (a.1 : ℤ)) ≤ 4 := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [show ((a.1 : ℤ) - (b.1 : ℤ)) = -((b.1 : ℤ) - (a.1 : ℤ)) by ring, Int.natAbs_neg]
            rw [← Finset.sum_filter, hsym, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard b) (hS2_nn _ _ (hf_nn b) (hf_nn b))
          nlinarith [hS2_h_nn]
      _ = 27 * S2 h h * ∑ r : Fin N, S2 (f r) (f r) := by ring
  have hexp : -euclidU4 hm hlam h h h h =
      ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
        -euclidU4 hm hlam (f r₁) (f r₂) (f r₃) (f r₄) := by
    conv_lhs => rw [← hf_sum, euclidU4_sum_all hm hlam f]
    simp_rw [Finset.sum_neg_distrib]
  rw [hexp]
  have hle1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun r₁ _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun r₂ _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun r₃ _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun r₄ _ => hterm_le r₁ r₂ r₃ r₄
  let P (a b : Fin N) : ℝ :=
    if Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 4 then
      S2 (f a) (f b) * S2 h h + 2 * (S2 (f a) h * S2 (f b) h) else 0
  have hsum_P12 : (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
      if Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ≤ 4 then
        S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
          S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, P a b := by
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    by_cases hcond : Int.natAbs ((r₁.1 : ℤ) - (r₂.1 : ℤ)) ≤ 4
    · simp only [P, hcond, ↓reduceIte]; exact hpair_sum r₁ r₂
    · simp [P, hcond]
  have hS2_sym : ∀ u v : TestFnR2, S2 u v = S2 v u := fun u v => phi4R2HDSchwinger2_symm hm hlam u v
  have hsum_P13 : (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
      if Int.natAbs ((r₁.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4 then
        S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
          S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, P a b := by
    rw [← hsum_P12]; refine Finset.sum_congr rfl fun r₁ _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₄ _ => ?_
    split_ifs
    · simp only [hS2_sym (f r₃) (f r₂)]; ring
    · rfl
  have hsum_P14 : (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
      if Int.natAbs ((r₁.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 then
        S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
          S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, P a b := by
    rw [← hsum_P13]; refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₄ _ => Finset.sum_congr rfl fun r₃ _ => ?_
    split_ifs
    · simp only [hS2_sym (f r₄) (f r₃)]; ring
    · rfl
  have hsum_P23 : (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
      if Int.natAbs ((r₂.1 : ℤ) - (r₃.1 : ℤ)) ≤ 4 then
        S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
          S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, P a b := by
    rw [← hsum_P13, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ =>
      Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => ?_
    split_ifs
    · simp only [hS2_sym (f r₂) (f r₁)]; ring
    · rfl
  have hsum_P24 : (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
      if Int.natAbs ((r₂.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 then
        S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
          S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, P a b := by
    rw [← hsum_P14, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ =>
      Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => ?_
    split_ifs
    · simp only [hS2_sym (f r₂) (f r₁)]; ring
    · rfl
  have hsum_P34 : (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ r₄ : Fin N,
      if Int.natAbs ((r₃.1 : ℤ) - (r₄.1 : ℤ)) ≤ 4 then
        S2 (f r₁) (f r₂) * S2 (f r₃) (f r₄) + S2 (f r₁) (f r₃) * S2 (f r₂) (f r₄) +
          S2 (f r₁) (f r₄) * S2 (f r₂) (f r₃) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, P a b := by
    rw [← hsum_P24]; refine Finset.sum_congr rfl fun r₁ _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₄ _ => ?_
    split_ifs
    · simp only [hS2_sym (f r₃) (f r₂)]; ring
    · rfl
  simp only [Finset.sum_add_distrib] at hle1
  rw [hsum_P12, hsum_P13, hsum_P14, hsum_P23, hsum_P24, hsum_P34] at hle1
  change _ ≤ 162 * S2 h h * ∑ r : Fin N, S2 (f r) (f r)
  have hnb : ∑ a : Fin N, ∑ b : Fin N, P a b ≤ 27 * S2 h h * ∑ r : Fin N, S2 (f r) (f r) := hnear_bound
  linarith [hle1, hnb]

/-- **General Non-Gaussianity Lift (`u₄ < 0` ⇒ `W₄^c ≠ 0`):**
for EVERY `m > 0`, `lam > 0`, and EVERY nonnegative `h : TestFnR2`, if `u₄^{HD, ∞}(h, h, h, h) < 0`
then the connected 4-point Minkowski Wightman distribution `phi4R2HDWightman4Conn hm hlam.le` does
NOT vanish identically. -/
theorem phi4R2HDWightman_connected4_ne_zero_of_u4_neg {lam : ℝ} (hlam : 0 < lam)
    {h : TestFnR2} (hh_nn : ∀ x, 0 ≤ h.toFun x)
    (hu4 : phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
      3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) :
    ∃ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam.le f ≠ 0 := by
  by_contra hnot
  push Not at hnot
  let rad : ℕ := max 1 h.suppRadius
  have hrad : 1 ≤ rad := le_max_left _ _
  have hsupp : ∀ x, ((rad : ℝ) ≤ |x.1| ∨ (rad : ℝ) ≤ |x.2|) → h.toFun x = 0 := fun x hx => by
    refine h.eq_zero_of_suppRadius_le ?_
    have hrle : (h.suppRadius : ℝ) ≤ (rad : ℝ) := by exact_mod_cast le_max_right 1 h.suppRadius
    rcases hx with h1 | h2
    · exact (hrle.trans h1).trans (le_max_left _ _)
    · exact (hrle.trans h2).trans (le_max_right _ _)
  obtain ⟨C_strip, δ₀, hC_strip, hδ₀, _, hstrip_bd⟩ := phi4R2HDSchwinger2_strip_le hm hlam hrad
  let Mh : ℝ := max 1 h.supNorm
  have hMh_pos : 0 < Mh := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS2_h_nn : 0 ≤ phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h] :=
    phi4R2HDSchwinger2_self_nonneg hm hlam.le h
  have hu4_eq : euclidU4 hm hlam.le h h h h =
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 := by
    unfold euclidU4; ring
  have hneg : 0 < -euclidU4 hm hlam.le h h h h := by linarith
  let A : ℝ := 4 * ((rad : ℝ) + 2)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let C_tot : ℝ := 162 * phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h] * (Mh ^ 2 * C_strip * (2 * A ^ ((11 : ℝ) / 6)))
  have hbound_M : ∀ M : ℕ, 1 ≤ M → A / (M : ℝ) ≤ δ₀ →
      -euclidU4 hm hlam.le h h h h ≤ C_tot * (M : ℝ) ^ (-(5 / 6 : ℝ)) := by
    intro M hM hδ_le
    let f := stripPartition h (rad := rad) M hM
    let δ : ℝ := 2 * ((rad : ℝ) + 2) / (M : ℝ)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have h2δ_eq : 2 * δ = A / (M : ℝ) := by dsimp only [δ, A]; ring
    have hf_nn : ∀ r x, 0 ≤ (f r).toFun x := fun r x => stripPartition_nonneg hh_nn hM r x
    have hf_sum : testFnSum Finset.univ f = h := stripPartition_sum hsupp hM
    have hf_le_h : ∀ r x, (f r).toFun x ≤ h.toFun x := fun r x => stripPartition_le hh_nn hsupp hM r x
    have hS2_strip : ∀ r : Fin (M + 1),
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f r, f r] ≤ Mh ^ 2 * (C_strip * (2 * δ) ^ ((11 : ℝ) / 6)) := fun r => by
      let fr_sc : TestFnR2 := Mh⁻¹ • f r
      have hbd_sc := hstrip_bd (by positivity : 0 < 2 * δ) (h2δ_eq.trans_le hδ_le)
        (-((rad : ℝ) + 2) + (r : ℝ) * δ) fr_sc
        (fun x => mul_nonneg (inv_nonneg.mpr hMh_pos.le) (hf_nn r x))
        (fun x => by
          change Mh⁻¹ * (f r).toFun x ≤ 1
          rw [inv_mul_le_iff₀ hMh_pos, mul_one]
          exact (hf_le_h r x).trans (((le_abs_self _).trans (h.abs_le_supNorm x)).trans (le_max_right 1 _)))
        (fun x hx => by change Mh⁻¹ * (f r).toFun x = 0; rw [stripPartition_supp hsupp hM r x hx, mul_zero])
      have hsc_eq : phi4R2HDSchwinger m hm lam hlam.le 2 ![f r, f r] =
          Mh ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![fr_sc, fr_sc] := by
        have hf_eq : f r = Mh • fr_sc := by ext x; change (f r).toFun x = Mh * (Mh⁻¹ * (f r).toFun x); field_simp [hMh_pos.ne']
        conv_lhs => rw [hf_eq]
        rw [phi4R2HDSchwinger2_smul_left hm hlam.le, phi4R2HDSchwinger2_smul_right hm hlam.le]; ring
      rw [hsc_eq]; exact mul_le_mul_of_nonneg_left hbd_sc (sq_nonneg Mh)
    have h6_sum := euclidU4_neg_le_diag_sum hm hlam.le h f hf_nn hf_sum (fun r₁ r₂ r₃ r₄ h12 h13 h14 h23 h24 h34 =>
      euclidU4_eq_zero_of_gap hm hlam.le hnot f
        (fun a b hab u hu v hv => stripPartition_ordered hsupp hM a b hab hu hv) h12 h13 h14 h23 h24 h34)
    have hsum_strip : ∑ r : Fin (M + 1), phi4R2HDSchwinger m hm lam hlam.le 2 ![f r, f r] ≤
        Mh ^ 2 * C_strip * (2 * A ^ ((11 : ℝ) / 6)) * (M : ℝ) ^ (-(5 / 6 : ℝ)) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        push_cast; linarith
      calc ∑ r : Fin (M + 1), phi4R2HDSchwinger m hm lam hlam.le 2 ![f r, f r]
          ≤ ∑ _r : Fin (M + 1), Mh ^ 2 * (C_strip * (2 * δ) ^ ((11 : ℝ) / 6)) :=
            Finset.sum_le_sum fun r _ => hS2_strip r
        _ = ((M + 1 : ℕ) : ℝ) * (Mh ^ 2 * (C_strip * (A / (M : ℝ)) ^ ((11 : ℝ) / 6))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2δ_eq]
        _ ≤ (2 * (M : ℝ)) * (Mh ^ 2 * (C_strip * (A / (M : ℝ)) ^ ((11 : ℝ) / 6))) :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = Mh ^ 2 * C_strip * (2 * A ^ ((11 : ℝ) / 6)) * ((M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-((11 : ℝ) / 6))) := by
            rw [Real.div_rpow hA_pos.le hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, Real.rpow_one]; ring
        _ = Mh ^ 2 * C_strip * (2 * A ^ ((11 : ℝ) / 6)) * (M : ℝ) ^ (-(5 / 6 : ℝ)) := by
            rw [← Real.rpow_add hM_pos]; norm_num
    calc -euclidU4 hm hlam.le h h h h
        ≤ 162 * phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h] *
            ∑ r : Fin (M + 1), phi4R2HDSchwinger m hm lam hlam.le 2 ![f r, f r] := h6_sum
      _ ≤ 162 * phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h] *
            (Mh ^ 2 * C_strip * (2 * A ^ ((11 : ℝ) / 6)) * (M : ℝ) ^ (-(5 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_strip (by positivity)
      _ = C_tot * (M : ℝ) ^ (-(5 / 6 : ℝ)) := by dsimp only [C_tot]; ring
  have htend : Tendsto (fun M : ℕ => C_tot * (M : ℝ) ^ (-(5 / 6 : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(5 / 6 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using h0.const_mul C_tot
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (A / δ₀)
  have hev : ∀ᶠ M : ℕ in atTop, -euclidU4 hm hlam.le h h h h ≤ C_tot * (M : ℝ) ^ (-(5 / 6 : ℝ)) := by
    refine eventually_atTop.mpr ⟨max 1 M₀, fun M hM => hbound_M M (le_trans (le_max_left _ _) hM) ?_⟩
    have h1 : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast le_trans (le_max_left 1 M₀) hM
    rw [div_le_iff₀ hM_pos]
    have h2 := (div_lt_iff₀ hδ₀).mp (lt_of_lt_of_le hM₀ h1)
    linarith
  have hle0 : -euclidU4 hm hlam.le h h h h ≤ 0 := ge_of_tendsto htend hev
  linarith

/-- **Unconditional Weak-Coupling Connected 4-Point Non-Gaussianity (`W₄^c ≠ 0`):**
for EVERY `m > 0` and EVERY `0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`, the interacting
connected 4-point Minkowski Wightman distribution `phi4R2HDWightman4Conn hm hlam.le` is strictly
nonzero, matching `u₄ < 0`. -/
theorem phi4R2HDWightman_weak_coupling_connected4_ne_zero {lam : ℝ} (hlam : 0 < lam)
    (hweak : lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2) :
    ∃ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam.le f ≠ 0 := by
  let lam' : ℝ := lam * (mCluster0 / m) ^ 2
  have hlam'_pos : 0 < lam' := mul_pos hlam (pow_pos (div_pos mCluster0_pos hm) 2)
  have hlam'_le : lam' ≤ phi4R2RefNonGaussLam := by
    have h1 : lam ≤ (phi4R2RefNonGaussLam / mCluster0 ^ 2) * m ^ 2 :=
      hweak.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg m))
    have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (pow_nonneg mCluster0_pos.le 2) (pow_nonneg hm.le 2))
    have hcancel : phi4R2RefNonGaussLam / mCluster0 ^ 2 * m ^ 2 * (mCluster0 ^ 2 / m ^ 2) = phi4R2RefNonGaussLam := by
      field_simp [mCluster0_pos.ne', hm.ne']
    dsimp only [lam']; rw [div_pow]; linarith
  have hlam'_half : lam' ≤ 1 / 2 := hlam'_le.trans (min_le_left _ _)
  have hlam'_err : lam' * u4ErrorConst 1 < 12 * phi4R2NonGaussFreeS2 ^ 4 := by
    have h1 : lam' ≤ 12 * phi4R2NonGaussFreeS2 ^ 4 / (u4ErrorConst 1 + 1) := hlam'_le.trans (min_le_right _ _)
    have hden : 0 < u4ErrorConst 1 + 1 := by linarith [u4ErrorConst_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
    have h2 : lam' * (u4ErrorConst 1 + 1) ≤ 12 * phi4R2NonGaussFreeS2 ^ 4 := (le_div_iff₀ hden).mp h1
    linarith
  have href_neg :
      phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 4
          ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
        3 * (phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 2
          ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2 < 0 := by
    have hub := phi4R2HD_u4_upper_bound_ref hlam'_pos.le hlam'_half
    have hsq : lam' ^ 2 * u4ErrorConst 1 < 12 * lam' * phi4R2NonGaussFreeS2 ^ 4 := by
      calc lam' ^ 2 * u4ErrorConst 1 = lam' * (lam' * u4ErrorConst 1) := by ring
        _ < lam' * (12 * phi4R2NonGaussFreeS2 ^ 4) := mul_lt_mul_of_pos_left hlam'_err hlam'_pos
        _ = 12 * lam' * phi4R2NonGaussFreeS2 ^ 4 := by ring
    have hpos_lead : 0 < 12 * lam' * phi4R2NonGaussFreeS2 ^ 4 :=
      mul_pos (mul_pos (by norm_num) hlam'_pos) (pow_pos phi4R2NonGaussFreeS2_pos 4)
    linarith
  let h : TestFnR2 := phi4R2NonGaussBump.scale (mCluster0 / m) (div_pos mCluster0_pos hm)
  have hh_nn : ∀ x, 0 ≤ h.toFun x := fun x => by
    dsimp only [h, phi4R2NonGaussBump, TestFnR2.scale_toFun, TestFnR2.translate_toFun]
    exact TestFnR2.smoothBumpR2_nonneg 1 _
  have hu4 : phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
      3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0 := by
    have hresc : h.scale (m / mCluster0) (div_pos hm mCluster0_pos) = phi4R2NonGaussBump := by
      ext x; simp only [h, TestFnR2.scale_toFun]; congr 1; ext <;> field_simp [hm.ne', mCluster0_pos.ne']
    have h4 := phi4R2HDSchwinger_rescale_to_mass hm mCluster0_pos hlam.le 4 ![h, h, h, h]
    have h2 := phi4R2HDSchwinger_rescale_to_mass hm mCluster0_pos hlam.le 2 ![h, h]
    have hv4 : (fun i : Fin 4 => (![h, h, h, h] i).scale (m / mCluster0) (div_pos hm mCluster0_pos)) =
        ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] := by
      funext i; fin_cases i <;> exact hresc
    have hv2 : (fun i : Fin 2 => (![h, h] i).scale (m / mCluster0) (div_pos hm mCluster0_pos)) =
        ![phi4R2NonGaussBump, phi4R2NonGaussBump] := by
      funext i; fin_cases i <;> exact hresc
    rw [hv4] at h4; rw [hv2] at h2; rw [h4, h2]
    have hfac : (((mCluster0 / m) ^ 2) ^ 4) *
        (phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 4
            ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
          3 * (phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 2
            ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2) =
        ((mCluster0 / m) ^ 2) ^ 4 *
          phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 4
            ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
        3 * (((mCluster0 / m) ^ 2) ^ 2 *
          phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 2
            ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2 := by ring
    rw [← hfac]; exact mul_neg_of_pos_of_neg (pow_pos (pow_pos (div_pos mCluster0_pos hm) 2) 4) href_neg
  exact phi4R2HDWightman_connected4_ne_zero_of_u4_neg hm hlam hh_nn hu4

/-! ### Concrete Non-Radial Instances at `n = 3, 4` -/

/-- Concrete `n = 3` instantiation of adjacent spacelike locality on
`(nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast)` (note that odd-point functions vanish
under `φ → -φ` symmetry, so this is an instantiation rather than a nonzero-value witness). -/
theorem phi4R2HDWightman_three_nonradial_locality_witness {lam : ℝ} (hlam : 0 ≤ lam) :
    phi4R2HDWightman hm hlam 3 ![nonRadialBumpRight, nonRadialBumpLeft, nonRadialBumpPast] =
      phi4R2HDWightman hm hlam 3 ![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast] := by
  have hloc := phi4R2HDWightman_adjacent_spacelike_locality hm hlam (k := 2) (0 : Fin 2)
    ![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast] nonRadialBumps_spacelike_separated
  have heq : (![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast] ∘
      ⇑(Equiv.swap (Fin.castSucc (0 : Fin 2)) (Fin.succ (0 : Fin 2)))) =
      ![nonRadialBumpRight, nonRadialBumpLeft, nonRadialBumpPast] := by
    funext i; fin_cases i <;> rfl
  rw [heq] at hloc; exact hloc

/-- Reflection-asymmetric non-radial `n = 4` adjacent spacelike locality instance on
`(nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture)`:
shifting slot 2 off-axis to `(-3, 1)` breaks the `x ↦ -x` spatial reflection symmetry so the swap
of slots 0 and 1 does not coincide with a global reflection fixing slots 2 and 3. -/
theorem phi4R2HDWightman_four_nonradial_locality_witness {lam : ℝ} (hlam : 0 ≤ lam) :
    phi4R2HDWightman hm hlam 4
        ![nonRadialBumpRight, nonRadialBumpLeft, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture] =
      phi4R2HDWightman hm hlam 4
        ![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture] := by
  have hloc := phi4R2HDWightman_adjacent_spacelike_locality hm hlam (k := 3) (0 : Fin 3)
    ![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture]
    nonRadialBumps_spacelike_separated
  have heq : (![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture] ∘
      ⇑(Equiv.swap (Fin.castSucc (0 : Fin 3)) (Fin.succ (0 : Fin 3)))) =
      ![nonRadialBumpRight, nonRadialBumpLeft, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture] := by
    funext i; fin_cases i <;> rfl
  rw [heq] at hloc; exact hloc

end NPointOSWitnesses

end

end SymmetryPhysics.QFT2D.Phi42D
