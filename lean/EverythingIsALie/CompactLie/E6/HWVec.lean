/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.IrrepCarrier

/-!
# Explicit All-Weight Highest-Weight Vectors `e6HWVec lam` for Compact `E₆`

For EVERY dominant weight label `lam : Fin 6 → ℕ`, constructs the explicit antisymmetrized
highest-weight vector `e6HWVec lam ∈ E6TensorSpace lam` from the six fundamental highest-weight
blocks (`27`, `78`, `351 = Λ² 27`, `2925 = Λ³ 27`, `351̄ = Λ² 27̄`, and `27̄`), and proves
`e6HWVec_isHighestWeightVector`: `e6HWVec lam` is a nonzero highest-weight vector of exact weight
`e6LatWt (e6DomWeight lam)` via `H_ρ` height uniqueness.
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Top-Height Basis Indices, Antisymmetric Fundamental Vectors, and `e6HWVec lam` -/

/-- Top-height basis indices on `ℂ⁷⁸` (`ϖ₁`), `ℂ²⁷` (`ϖ₀, ϖ₂, ϖ₃`), and `ℂ²⁷̄` (`ϖ₅, ϖ₄`). -/
def e6IdxTop78 : Fin 78 := e6Idx78 (Sum.inr (Sum.inl 0))
def e6Idx27Top1 : Fin 27 := e6TriEquiv (0, 0, 0)
def e6Idx27Top2 : Fin 27 := e6TriEquiv (0, 0, 2)
def e6Idx27Top3 : Fin 27 := e6TriEquiv (2, 0, 1)
def e6Idx27BarTop1 : Fin 27 := e6TriEquiv (0, 1, 1)
def e6Idx27BarTop2 : Fin 27 := e6TriEquiv (2, 2, 0)

private lemma e6IdxTop_ne :
    (e6Idx27Top1 ≠ e6Idx27Top2 ∧ e6Idx27Top1 ≠ e6Idx27Top3 ∧ e6Idx27Top2 ≠ e6Idx27Top3) ∧
    e6Idx27BarTop1 ≠ e6Idx27BarTop2 := by
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;>
    (have h' := e6TriEquiv.injective h; simp at h')

/-- Explicit antisymmetric coordinate tensors on `(ℂ²⁷)^{⊗ 2}` (`ϖ₂`, `ϖ₄`) and `(ℂ²⁷)^{⊗ 3}` (`ϖ₃`). -/
def e6Alt2 (t1 t2 a b : Fin 27) : ℂ :=
  (if a = t1 ∧ b = t2 then 1 else 0) - (if a = t2 ∧ b = t1 then 1 else 0)
def e6Alt3 (a b c : Fin 27) : ℂ :=
  (if a = e6Idx27Top1 ∧ b = e6Idx27Top2 ∧ c = e6Idx27Top3 then 1 else 0) -
  (if a = e6Idx27Top1 ∧ b = e6Idx27Top3 ∧ c = e6Idx27Top2 then 1 else 0) -
  (if a = e6Idx27Top2 ∧ b = e6Idx27Top1 ∧ c = e6Idx27Top3 then 1 else 0) +
  (if a = e6Idx27Top2 ∧ b = e6Idx27Top3 ∧ c = e6Idx27Top1 then 1 else 0) +
  (if a = e6Idx27Top3 ∧ b = e6Idx27Top1 ∧ c = e6Idx27Top2 then 1 else 0) -
  (if a = e6Idx27Top3 ∧ b = e6Idx27Top2 ∧ c = e6Idx27Top1 then 1 else 0)

private def e6Idx1 {lam : Fin 6 → ℕ} (α : E6TensorIdx lam) (i : Fin (lam 1)) : Fin 78 := α (Sum.inl i)
private def e6Idx0 {lam : Fin 6 → ℕ} (α : E6TensorIdx lam) (i : Fin (lam 0)) : Fin 27 := α (Sum.inr (Sum.inl (Sum.inl i)))
private def e6Idx2 {lam : Fin 6 → ℕ} (α : E6TensorIdx lam) (i : Fin (lam 2)) (j : Fin 2) : Fin 27 := α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j)))))
private def e6Idx3 {lam : Fin 6 → ℕ} (α : E6TensorIdx lam) (i : Fin (lam 3)) (j : Fin 3) : Fin 27 := α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, j)))))
private def e6Idx4 {lam : Fin 6 → ℕ} (α : E6TensorIdx lam) (i : Fin (lam 4)) (j : Fin 2) : Fin 27 := α (Sum.inr (Sum.inr (Sum.inl (i, j))))
private def e6Idx5 {lam : Fin 6 → ℕ} (α : E6TensorIdx lam) (i : Fin (lam 5)) : Fin 27 := α (Sum.inr (Sum.inr (Sum.inr i)))

/-- Coordinates of the explicit highest-weight vector `e6HWVec lam ∈ E6TensorSpace lam`. -/
def e6HWCoord (lam : Fin 6 → ℕ) (α : E6TensorIdx lam) : ℂ :=
  (∏ i : Fin (lam 1), if e6Idx1 α i = e6IdxTop78 then (1 : ℂ) else 0) *
  (∏ i : Fin (lam 0), if e6Idx0 α i = e6Idx27Top1 then (1 : ℂ) else 0) *
  (∏ i : Fin (lam 2), e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 α i 0) (e6Idx2 α i 1)) *
  (∏ i : Fin (lam 3), e6Alt3 (e6Idx3 α i 0) (e6Idx3 α i 1) (e6Idx3 α i 2)) *
  (∏ i : Fin (lam 4), e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 α i 0) (e6Idx4 α i 1)) *
  (∏ i : Fin (lam 5), if e6Idx5 α i = e6Idx27BarTop1 then (1 : ℂ) else 0)

def e6HWVec (lam : Fin 6 → ℕ) : E6TensorSpace lam := WithLp.toLp 2 (e6HWCoord lam)

private def e6TopIdx (lam : Fin 6 → ℕ) : E6TensorIdx lam
  | Sum.inl _ => e6IdxTop78
  | Sum.inr (Sum.inl (Sum.inl _)) => e6Idx27Top1
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl (_, j)))) => (![e6Idx27Top1, e6Idx27Top2] : Fin 2 → Fin 27) j
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr (_, j)))) => (![e6Idx27Top1, e6Idx27Top2, e6Idx27Top3] : Fin 3 → Fin 27) j
  | Sum.inr (Sum.inr (Sum.inl (_, j))) => (![e6Idx27BarTop1, e6Idx27BarTop2] : Fin 2 → Fin 27) j
  | Sum.inr (Sum.inr (Sum.inr _)) => e6Idx27BarTop1

private lemma e6HWCoord_topIdx (lam : Fin 6 → ℕ) : e6HWCoord lam (e6TopIdx lam) = 1 := by
  have ⟨⟨h12, h13, h23⟩, hb12⟩ := e6IdxTop_ne
  simp [e6HWCoord, e6Idx0, e6Idx1, e6Idx2, e6Idx3, e6Idx4, e6Idx5, e6TopIdx, e6Alt2, e6Alt3,
    h12, h13, h23, h12.symm, h13.symm, h23.symm, hb12, hb12.symm]

private lemma e6HWVec_ne_zero (lam : Fin 6 → ℕ) : e6HWVec lam ≠ 0 := fun h0 => by
  have h1 := congrArg (fun v : E6TensorSpace lam => v.ofLp (e6TopIdx lam)) h0
  change e6HWCoord lam (e6TopIdx lam) = 0 at h1; rw [e6HWCoord_topIdx] at h1; exact one_ne_zero h1

/-! ### 2. Exact Weight and Positive-Root Annihilation via `H_ρ` Height Uniqueness -/

private def e6RhoHt : Fin 6 → ℤ := ![8, 11, 15, 21, 15, 8]
private def e6RhoVec : Fin 6 → ℝ := e6AngleToCartan fun i => (e6RhoHt i : ℝ)
private def e6RhoVecC : Fin 6 → ℂ := fun k => (e6RhoVec k : ℂ)
private def e6Hrho : e6CartanC := e6CartanH' e6RhoVecC

private lemma dotProduct_e6LatVecR_rho (c : Fin 6 → ℤ) :
    dotProduct (e6LatVecR c) e6RhoVec = ((c ⬝ᵥ e6RhoHt : ℤ) : ℝ) := by
  rw [e6RhoVec, dotProduct_e6LatVecR_eq_angle, e6CartanToAngle_e6AngleToCartan]; simp [dotProduct]

private lemma e6WtTopInt_vals :
    e6Wt78Int e6IdxTop78 = Pi.single 1 1 ∧
    e6Wt27Int e6Idx27Top1 = Pi.single 0 1 ∧
    e6Wt27Int e6Idx27Top1 + e6Wt27Int e6Idx27Top2 = Pi.single 2 1 ∧
    e6Wt27Int e6Idx27Top1 + e6Wt27Int e6Idx27Top2 + e6Wt27Int e6Idx27Top3 = Pi.single 3 1 ∧
    -(e6Wt27Int e6Idx27BarTop1 + e6Wt27Int e6Idx27BarTop2) = Pi.single 4 1 ∧
    -e6Wt27Int e6Idx27BarTop1 = Pi.single 5 1 := by
  have h78 : e6Wt78Int e6IdxTop78 = Pi.single 1 1 := by
    simp only [e6Wt78Int, e6RootDiff6, e6IdxTop78, Equiv.symm_apply_apply]; decide
  have h27 : e6Wt27Int e6Idx27Top1 = Pi.single 0 1 ∧
      e6Wt27Int e6Idx27Top1 + e6Wt27Int e6Idx27Top2 = Pi.single 2 1 ∧
      e6Wt27Int e6Idx27Top1 + e6Wt27Int e6Idx27Top2 + e6Wt27Int e6Idx27Top3 = Pi.single 3 1 ∧
      -(e6Wt27Int e6Idx27BarTop1 + e6Wt27Int e6Idx27BarTop2) = Pi.single 4 1 ∧
      -e6Wt27Int e6Idx27BarTop1 = Pi.single 5 1 := by
    simp only [e6Wt27Int, e6Idx27Top1, e6Idx27Top2, e6Idx27Top3, e6Idx27BarTop1, e6Idx27BarTop2, Equiv.symm_apply_apply]
    decide
  exact ⟨h78, h27⟩

private lemma e6TensorWt_of_hwCoord_ne_zero {lam : Fin 6 → ℕ} {α : E6TensorIdx lam} (hα : e6HWCoord lam α ≠ 0) :
    (fun k => (e6TensorWt lam α k : ℂ)) = e6LatVec (e6DomWeight lam) := by
  have ⟨h1, h0, h2, h3, h4, h5⟩ :
      (∀ i : Fin (lam 1), e6Idx1 α i = e6IdxTop78) ∧
      (∀ i : Fin (lam 0), e6Idx0 α i = e6Idx27Top1) ∧
      (∀ i : Fin (lam 2), e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 α i 0) (e6Idx2 α i 1) ≠ 0) ∧
      (∀ i : Fin (lam 3), e6Alt3 (e6Idx3 α i 0) (e6Idx3 α i 1) (e6Idx3 α i 2) ≠ 0) ∧
      (∀ i : Fin (lam 4), e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 α i 0) (e6Idx4 α i 1) ≠ 0) ∧
      (∀ i : Fin (lam 5), e6Idx5 α i = e6Idx27BarTop1) := by
    simp only [e6HWCoord, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists] at hα
    exact ⟨fun i => by by_contra hne; exact hα.1.1.1.1.1 i (if_neg hne),
      fun i => by by_contra hne; exact hα.1.1.1.1.2 i (if_neg hne),
      hα.1.1.1.2, hα.1.1.2, hα.1.2,
      fun i => by by_contra hne; exact hα.2 i (if_neg hne)⟩
  have hwt2 {t1 t2 a b : Fin 27} (hne : e6Alt2 t1 t2 a b ≠ 0) (k : Fin 6) :
      e6Wt27 a k + e6Wt27 b k = e6Wt27 t1 k + e6Wt27 t2 k := by
    by_contra hne'
    have hn {x y : Fin 27} (hxy : e6Wt27 x k + e6Wt27 y k = e6Wt27 t1 k + e6Wt27 t2 k) : ¬(a = x ∧ b = y) :=
      fun ⟨ha, hb⟩ => hne' (by subst ha; subst hb; exact hxy)
    apply hne; unfold e6Alt2; rw [if_neg (hn rfl), if_neg (hn (by ring))]; ring
  have hwt3 {a b c : Fin 27} (hne : e6Alt3 a b c ≠ 0) (k : Fin 6) :
      e6Wt27 a k + e6Wt27 b k + e6Wt27 c k = e6Wt27 e6Idx27Top1 k + e6Wt27 e6Idx27Top2 k + e6Wt27 e6Idx27Top3 k := by
    by_contra hne'
    have hn {x y z : Fin 27} (hxyz : e6Wt27 x k + e6Wt27 y k + e6Wt27 z k =
        e6Wt27 e6Idx27Top1 k + e6Wt27 e6Idx27Top2 k + e6Wt27 e6Idx27Top3 k) : ¬(a = x ∧ b = y ∧ c = z) :=
      fun ⟨ha, hb, hc⟩ => hne' (by subst ha; subst hb; subst hc; exact hxyz)
    apply hne; unfold e6Alt3
    rw [if_neg (hn rfl), if_neg (hn (by ring)), if_neg (hn (by ring)),
        if_neg (hn (by ring)), if_neg (hn (by ring)), if_neg (hn (by ring))]; ring
  have hlat (c : Fin 6 → ℤ) (k : Fin 6) : ((e6LatVecR c k : ℝ) : ℂ) = e6LatVec c k := rfl
  funext k
  have hsum : e6TensorWt lam α k =
      (lam 1 : ℝ) * e6Wt78 e6IdxTop78 k +
      (lam 0 : ℝ) * e6Wt27 e6Idx27Top1 k +
      (lam 2 : ℝ) * (e6Wt27 e6Idx27Top1 k + e6Wt27 e6Idx27Top2 k) +
      (lam 3 : ℝ) * (e6Wt27 e6Idx27Top1 k + e6Wt27 e6Idx27Top2 k + e6Wt27 e6Idx27Top3 k) +
      (lam 4 : ℝ) * (-(e6Wt27 e6Idx27BarTop1 k + e6Wt27 e6Idx27BarTop2 k)) +
      (lam 5 : ℝ) * (-e6Wt27 e6Idx27BarTop1 k) := by
    simp only [e6TensorWt, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, e6FactorWt,
      Fin.sum_univ_three, Fin.sum_univ_two, Pi.neg_apply]
    have h1' (i : Fin (lam 1)) : e6Wt78 (α (Sum.inl i)) k = e6Wt78 e6IdxTop78 k := by rw [← h1 i]; rfl
    have h0' (i : Fin (lam 0)) : e6Wt27 (α (Sum.inr (Sum.inl (Sum.inl i)))) k = e6Wt27 e6Idx27Top1 k := by rw [← h0 i]; rfl
    have h2' (i : Fin (lam 2)) : e6Wt27 (α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, 0)))))) k + e6Wt27 (α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, 1)))))) k = e6Wt27 e6Idx27Top1 k + e6Wt27 e6Idx27Top2 k := hwt2 (h2 i) k
    have h3' (i : Fin (lam 3)) : e6Wt27 (α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, 0)))))) k + e6Wt27 (α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, 1)))))) k + e6Wt27 (α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, 2)))))) k =
        e6Wt27 e6Idx27Top1 k + e6Wt27 e6Idx27Top2 k + e6Wt27 e6Idx27Top3 k := hwt3 (h3 i) k
    have h4' (i : Fin (lam 4)) : -e6Wt27 (α (Sum.inr (Sum.inr (Sum.inl (i, 0))))) k + -e6Wt27 (α (Sum.inr (Sum.inr (Sum.inl (i, 1))))) k = -(e6Wt27 e6Idx27BarTop1 k + e6Wt27 e6Idx27BarTop2 k) := by
      have := hwt2 (h4 i) k; dsimp only [e6Idx4] at this; linarith
    have h5' (i : Fin (lam 5)) : -e6Wt27 (α (Sum.inr (Sum.inr (Sum.inr i)))) k = -e6Wt27 e6Idx27BarTop1 k := by rw [← h5 i]; rfl
    simp_rw [h1', h0', h2', h3', h4', h5']; simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]; push_cast
  simp only [e6Wt78, e6Wt27, hlat]
  have hA := e6WtTopInt_vals
  rw [show e6LatVec (e6Wt27Int e6Idx27Top1) k + e6LatVec (e6Wt27Int e6Idx27Top2) k + e6LatVec (e6Wt27Int e6Idx27Top3) k = e6LatVec (Pi.single 3 1) k by
        rw [← Pi.add_apply, ← e6LatVec_add, ← Pi.add_apply, ← e6LatVec_add, hA.2.2.2.1],
      show e6LatVec (e6Wt27Int e6Idx27Top1) k + e6LatVec (e6Wt27Int e6Idx27Top2) k = e6LatVec (Pi.single 2 1) k by
        rw [← Pi.add_apply, ← e6LatVec_add, hA.2.2.1],
      show -(e6LatVec (e6Wt27Int e6Idx27BarTop1) k + e6LatVec (e6Wt27Int e6Idx27BarTop2) k) = e6LatVec (Pi.single 4 1) k by
        rw [← Pi.add_apply, ← e6LatVec_add, ← Pi.neg_apply, ← e6LatVec_neg, hA.2.2.2.2.1],
      show -e6LatVec (e6Wt27Int e6Idx27BarTop1) k = e6LatVec (Pi.single 5 1) k by
        rw [← Pi.neg_apply, ← e6LatVec_neg, hA.2.2.2.2.2],
      hA.1, hA.2.1]
  have hdec : e6DomWeight lam = ∑ i : Fin 6, (lam i : ℤ) • Pi.single i (1 : ℤ) := funext fun j => by
    simp [e6DomWeight, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdec]
  simp only [Fin.sum_univ_six, e6LatVec_add, e6LatVec_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]; ring

private lemma e6Height78_le (k : Fin 78) : dotProduct (e6Wt78 k) e6RhoVec ≤ 11 := by
  rw [e6Wt78, dotProduct_e6LatVecR_rho]
  have hZ : e6Wt78Int k ⬝ᵥ e6RhoHt ≤ 11 := by
    have hA : ∀ j : Fin 6, e6ToC (fun m => e6PairDiff6 e6TriA6 j m / 3) ⬝ᵥ e6RhoHt ≤ 11 := by decide
    have hB : ∀ j : Fin 6, e6ToC (fun m => e6PairDiff6 e6TriB6 j m / 3) ⬝ᵥ e6RhoHt ≤ 11 := by decide
    have hC : ∀ j : Fin 6, e6ToC (fun m => e6PairDiff6 e6TriC6 j m / 3) ⬝ᵥ e6RhoHt ≤ 11 := by decide
    have hT : ∀ j k l : Fin 3, ∀ p : Fin 2, e6ToC (fun m => ((if p = 0 then (1 : ℤ) else -1) * (e6TriA6 j m + e6TriB6 k m + e6TriC6 l m)) / 3) ⬝ᵥ e6RhoHt ≤ 11 := by decide
    unfold e6Wt78Int e6RootDiff6
    cases e6Idx78.symm k with
    | inl _ => dsimp only; decide
    | inr s => cases s with | inl j => exact hA j | inr s2 => cases s2 with | inl j => exact hB j | inr s3 => cases s3 with | inl j => exact hC j | inr p => rcases p with ⟨j, r, l, q⟩; exact hT j r l q
  exact_mod_cast hZ

private lemma e6Height27_bounds (k : Fin 27) :
    (dotProduct (e6Wt27 k) e6RhoVec ≤ 8 ∧
     (k ≠ e6Idx27Top1 → dotProduct (e6Wt27 k) e6RhoVec ≤ 7) ∧
     (k ≠ e6Idx27Top1 → k ≠ e6Idx27Top2 → dotProduct (e6Wt27 k) e6RhoVec ≤ 6)) ∧
    (dotProduct (-e6Wt27 k) e6RhoVec ≤ 8 ∧
     (k ≠ e6Idx27BarTop1 → dotProduct (-e6Wt27 k) e6RhoVec ≤ 7)) := by
  have hZ : ∀ p : Fin 3 × Fin 3 × Fin 3,
      let w := e6ToC fun m => e6TriDiff6 p m / 3
      (w ⬝ᵥ e6RhoHt ≤ 8 ∧ (p ≠ (0, 0, 0) → w ⬝ᵥ e6RhoHt ≤ 7) ∧ (p ≠ (0, 0, 0) → p ≠ (0, 0, 2) → w ⬝ᵥ e6RhoHt ≤ 6)) ∧
      (-(w ⬝ᵥ e6RhoHt) ≤ 8 ∧ (p ≠ (0, 1, 1) → -(w ⬝ᵥ e6RhoHt) ≤ 7)) := by decide
  have hp := hZ (e6TriEquiv.symm k)
  have h1 : k ≠ e6Idx27Top1 → e6TriEquiv.symm k ≠ (0, 0, 0) := fun h he => h (by rw [e6Idx27Top1, ← he, Equiv.apply_symm_apply])
  have h2 : k ≠ e6Idx27Top2 → e6TriEquiv.symm k ≠ (0, 0, 2) := fun h he => h (by rw [e6Idx27Top2, ← he, Equiv.apply_symm_apply])
  have hb1 : k ≠ e6Idx27BarTop1 → e6TriEquiv.symm k ≠ (0, 1, 1) := fun h he => h (by rw [e6Idx27BarTop1, ← he, Equiv.apply_symm_apply])
  have hdot : dotProduct (e6Wt27 k) e6RhoVec = ((e6Wt27Int k ⬝ᵥ e6RhoHt : ℤ) : ℝ) := dotProduct_e6LatVecR_rho (e6Wt27Int k)
  have hndot : dotProduct (-e6Wt27 k) e6RhoVec = -((e6Wt27Int k ⬝ᵥ e6RhoHt : ℤ) : ℝ) := by rw [neg_dotProduct, hdot]
  rw [hdot, hndot]
  exact ⟨⟨by exact_mod_cast hp.1.1, fun hk => by exact_mod_cast hp.1.2.1 (h1 hk), fun hk1 hk2 => by exact_mod_cast hp.1.2.2 (h1 hk1) (h2 hk2)⟩,
    ⟨by exact_mod_cast hp.2.1, fun hk => by exact_mod_cast hp.2.2 (hb1 hk)⟩⟩

private lemma e6HeightTop_eq :
    dotProduct (e6Wt78 e6IdxTop78) e6RhoVec = 11 ∧
    dotProduct (e6Wt27 e6Idx27Top1) e6RhoVec = 8 ∧
    dotProduct (e6Wt27 e6Idx27Top2) e6RhoVec = 7 ∧
    dotProduct (e6Wt27 e6Idx27Top3) e6RhoVec = 6 ∧
    dotProduct (-e6Wt27 e6Idx27BarTop1) e6RhoVec = 8 ∧
    dotProduct (-e6Wt27 e6Idx27BarTop2) e6RhoVec = 7 := by
  simp only [e6Wt78, e6Wt27, neg_dotProduct, dotProduct_e6LatVecR_rho,
    e6Wt78Int, e6RootDiff6, e6IdxTop78, e6Wt27Int, e6Idx27Top1, e6Idx27Top2, e6Idx27Top3, e6Idx27BarTop1, e6Idx27BarTop2,
    Equiv.symm_apply_apply]
  refine ⟨by exact_mod_cast (by decide : _ = (11 : ℤ)), by exact_mod_cast (by decide : _ = (8 : ℤ)),
    by exact_mod_cast (by decide : _ = (7 : ℤ)), by exact_mod_cast (by decide : _ = (6 : ℤ)),
    by exact_mod_cast (by decide : -(_ : ℤ) = 8), by exact_mod_cast (by decide : -(_ : ℤ) = 7)⟩

private lemma e6PosRoot_entry_zero {n : ℕ} {ρ : E6C → Matrix (Fin n) (Fin n) ℂ} {wt : Fin n → Fin 6 → ℝ}
    (hadd : ∀ Z W, ρ (Z + W) = ρ Z + ρ W) (hsmul : ∀ (c : ℂ) (Z : E6C), ρ (c • Z) = c • ρ Z)
    (hbr : ∀ Z W, ρ ⁅Z, W⁆ = ρ Z * ρ W - ρ W * ρ Z)
    (hcart : ρ (e6CartanH e6RhoVecC) = Matrix.diagonal fun m => dotProduct (fun k => (wt m k : ℂ)) e6RhoVecC)
    {α : e6CartanC.root} (hα : α ∈ e6PosBase.support) {X : E6C} (hX : X ∈ rootSpace e6CartanC α.1)
    {i l : Fin n} (hle : dotProduct (wt i) e6RhoVec ≤ dotProduct (wt l) e6RhoVec) : ρ X i l = 0 := by
  obtain ⟨j, _, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) e6SimpleRoot' Finset.univ α).mp hα
  let μ : ℂ := e6LatWt (e6SimpleRoot j) e6Hrho
  obtain ⟨N, hN⟩ := (mem_genWeightSpace _ _ _).mp hX e6Hrho
  have hμ1 : μ = 1 := by
    have hdot : dotProduct (e6LatVec (e6SimpleRoot j)) e6RhoVecC = ((dotProduct (e6LatVecR (e6SimpleRoot j)) e6RhoVec : ℝ) : ℂ) := by
      simp only [dotProduct, e6LatVec, e6RhoVecC, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [show μ = dotProduct (e6LatVec (e6SimpleRoot j)) e6RhoVecC from e6WtFun_cartanH' _ _, hdot, dotProduct_e6LatVecR_rho]
    exact_mod_cast (show e6SimpleRoot j ⬝ᵥ e6RhoHt = 1 by fin_cases j <;> decide)
  let T : Module.End ℂ E6C := LieModule.toEnd ℂ e6CartanC E6C e6Hrho - μ • (1 : Module.End ℂ E6C)
  have hT (Y : E6C) : ρ (T Y) i l =
      (dotProduct (fun k => (wt i k : ℂ)) e6RhoVecC - dotProduct (fun k => (wt l k : ℂ)) e6RhoVecC - μ) * ρ Y i l := by
    have h1 : T Y = ⁅(e6Hrho : E6C), Y⁆ + (-μ) • Y := by change ⁅(e6Hrho : E6C), Y⁆ - μ • Y = _; simp [sub_eq_add_neg]
    rw [h1, hadd, hsmul, hbr, show (e6Hrho : E6C) = e6CartanH e6RhoVecC from rfl, hcart]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hpow (m : ℕ) : ρ ((T ^ m) X) i l =
      (dotProduct (fun k => (wt i k : ℂ)) e6RhoVecC - dotProduct (fun k => (wt l k : ℂ)) e6RhoVecC - μ) ^ m * ρ X i l := by
    induction m with | zero => simp | succ m ih => rw [pow_succ', Module.End.mul_apply, hT, ih]; ring
  have h0 : (dotProduct (fun k => (wt i k : ℂ)) e6RhoVecC - dotProduct (fun k => (wt l k : ℂ)) e6RhoVecC - μ) ^ N * ρ X i l = 0 := by
    rw [← hpow N, show (T ^ N) X = 0 from hN, ← zero_smul ℂ (0 : E6C), hsmul]; simp
  have hne : dotProduct (fun k => (wt i k : ℂ)) e6RhoVecC - dotProduct (fun k => (wt l k : ℂ)) e6RhoVecC - μ ≠ 0 := by
    intro heq; have hre := congrArg Complex.re heq
    have hd (m : Fin n) : (dotProduct (fun k => (wt m k : ℂ)) e6RhoVecC).re = dotProduct (wt m) e6RhoVec := by simp [dotProduct, e6RhoVecC]
    rw [Complex.sub_re, Complex.sub_re, hd i, hd l, hμ1, Complex.one_re, Complex.zero_re] at hre; linarith
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N hne)

private lemma e6PosRoot_cols_zero {α : e6CartanC.root} (hα : α ∈ e6PosBase.support) {X : E6C} (hX : X ∈ rootSpace e6CartanC α.1) :
    (∀ i : Fin 78, e6StdLie78 X i e6IdxTop78 = 0) ∧
    (∀ i : Fin 27, e6StdLie27 X i e6Idx27Top1 = 0) ∧
    (∀ i : Fin 27, i ≠ e6Idx27Top1 → e6StdLie27 X i e6Idx27Top2 = 0) ∧
    (∀ i : Fin 27, i ≠ e6Idx27Top1 → i ≠ e6Idx27Top2 → e6StdLie27 X i e6Idx27Top3 = 0) ∧
    (∀ i : Fin 27, e6DualLie27 X i e6Idx27BarTop1 = 0) ∧
    (∀ i : Fin 27, i ≠ e6Idx27BarTop1 → e6DualLie27 X i e6Idx27BarTop2 = 0) :=
  have hd_cart : e6DualLie27 (e6CartanH e6RhoVecC) = Matrix.diagonal fun m => dotProduct (fun k => ((-e6Wt27 m) k : ℂ)) e6RhoVecC := by
    simpa [e6Wt27, e6LatVec] using e6DualLie27_cartanH e6RhoVecC
  ⟨fun i => e6PosRoot_entry_zero (wt := e6Wt78) e6StdLie78_add e6StdLie78_smul e6StdLie78_bracket (e6StdLie78_cartanH e6RhoVecC) hα hX
      (by rw [e6HeightTop_eq.1]; exact e6Height78_le i),
   fun i => e6PosRoot_entry_zero (wt := e6Wt27) e6StdLie27_add e6StdLie27_smul e6StdLie27_bracket (e6StdLie27_cartanH e6RhoVecC) hα hX
      (by rw [e6HeightTop_eq.2.1]; exact (e6Height27_bounds i).1.1),
   fun i hi1 => e6PosRoot_entry_zero (wt := e6Wt27) e6StdLie27_add e6StdLie27_smul e6StdLie27_bracket (e6StdLie27_cartanH e6RhoVecC) hα hX
      (by rw [e6HeightTop_eq.2.2.1]; exact (e6Height27_bounds i).1.2.1 hi1),
   fun i hi1 hi2 => e6PosRoot_entry_zero (wt := e6Wt27) e6StdLie27_add e6StdLie27_smul e6StdLie27_bracket (e6StdLie27_cartanH e6RhoVecC) hα hX
      (by rw [e6HeightTop_eq.2.2.2.1]; exact (e6Height27_bounds i).1.2.2 hi1 hi2),
   fun i => e6PosRoot_entry_zero e6DualLie27_add e6DualLie27_smul e6DualLie27_bracket hd_cart hα hX
      (by rw [e6HeightTop_eq.2.2.2.2.1]; exact (e6Height27_bounds i).2.1),
   fun i hi1 => e6PosRoot_entry_zero e6DualLie27_add e6DualLie27_smul e6DualLie27_bracket hd_cart hα hX
      (by rw [e6HeightTop_eq.2.2.2.2.2]; exact (e6Height27_bounds i).2.2 hi1)⟩

private lemma e6Alt2_kill {t1 t2 : Fin 27} (A : Mat27C) (h1 : ∀ i, A i t1 = 0) (h2 : ∀ i, i ≠ t1 → A i t2 = 0) (a b : Fin 27) :
    (∑ k : Fin 27, A a k * e6Alt2 t1 t2 k b) + (∑ k : Fin 27, A b k * e6Alt2 t1 t2 a k) = 0 := by
  have h1' : ∑ k : Fin 27, A a k * e6Alt2 t1 t2 k b = (if b = t2 then A a t1 else 0) - (if b = t1 then A a t2 else 0) := by
    simp only [e6Alt2, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and]; simp [Finset.sum_ite_eq']
  have h2' : ∑ k : Fin 27, A b k * e6Alt2 t1 t2 a k = (if a = t1 then A b t2 else 0) - (if a = t2 then A b t1 else 0) := by
    simp only [e6Alt2, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and]; simp [Finset.sum_ite_eq']
  rw [h1', h2', h1 a, h1 b]; by_cases ha : a = t1 <;> by_cases hb : b = t1
  · subst ha; subst hb; simp
  · subst ha; simp [hb, h2 b hb]
  · subst hb; simp [ha, h2 a ha]
  · simp [ha, hb]

private lemma e6Alt3_kill (A : Mat27C) (h1 : ∀ i, A i e6Idx27Top1 = 0)
    (h2 : ∀ i, i ≠ e6Idx27Top1 → A i e6Idx27Top2 = 0)
    (h3 : ∀ i, i ≠ e6Idx27Top1 → i ≠ e6Idx27Top2 → A i e6Idx27Top3 = 0) (a b c : Fin 27) :
    (∑ k : Fin 27, A a k * e6Alt3 k b c) + (∑ k : Fin 27, A b k * e6Alt3 a k c) +
      (∑ k : Fin 27, A c k * e6Alt3 a b k) = 0 := by
  have hA (x y : Fin 27) (p : Prop) [Decidable p] : ∑ k : Fin 27, A x k * (if k = y ∧ p then (1 : ℂ) else 0) = if p then A x y else 0 := by by_cases hp : p <;> simp [hp]
  have hA' (x y : Fin 27) (p q : Prop) [Decidable p] [Decidable q] : ∑ k : Fin 27, A x k * (if p ∧ k = y ∧ q then (1 : ℂ) else 0) = if p ∧ q then A x y else 0 := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hA'' (x y : Fin 27) (p q : Prop) [Decidable p] [Decidable q] : ∑ k : Fin 27, A x k * (if p ∧ q ∧ k = y then (1 : ℂ) else 0) = if p ∧ q then A x y else 0 := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have s1 : ∑ k : Fin 27, A a k * e6Alt3 k b c =
      -(if b = e6Idx27Top1 ∧ c = e6Idx27Top3 then A a e6Idx27Top2 else 0) + (if b = e6Idx27Top3 ∧ c = e6Idx27Top1 then A a e6Idx27Top2 else 0) +
       (if b = e6Idx27Top1 ∧ c = e6Idx27Top2 then A a e6Idx27Top3 else 0) - (if b = e6Idx27Top2 ∧ c = e6Idx27Top1 then A a e6Idx27Top3 else 0) := by
    simp only [e6Alt3, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, h1]; simp
  have s2 : ∑ k : Fin 27, A b k * e6Alt3 a k c =
       (if a = e6Idx27Top1 ∧ c = e6Idx27Top3 then A b e6Idx27Top2 else 0) - (if a = e6Idx27Top1 ∧ c = e6Idx27Top2 then A b e6Idx27Top3 else 0) +
       (if a = e6Idx27Top2 ∧ c = e6Idx27Top1 then A b e6Idx27Top3 else 0) - (if a = e6Idx27Top3 ∧ c = e6Idx27Top1 then A b e6Idx27Top2 else 0) := by
    simp only [e6Alt3, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA', h1]; simp
  have s3 : ∑ k : Fin 27, A c k * e6Alt3 a b k =
       (if a = e6Idx27Top1 ∧ b = e6Idx27Top2 then A c e6Idx27Top3 else 0) - (if a = e6Idx27Top1 ∧ b = e6Idx27Top3 then A c e6Idx27Top2 else 0) -
       (if a = e6Idx27Top2 ∧ b = e6Idx27Top1 then A c e6Idx27Top3 else 0) + (if a = e6Idx27Top3 ∧ b = e6Idx27Top1 then A c e6Idx27Top2 else 0) := by
    simp only [e6Alt3, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA'', h1]; simp
  let c12 : ℂ := A e6Idx27Top1 e6Idx27Top2; let c13 : ℂ := A e6Idx27Top1 e6Idx27Top3; let c23 : ℂ := A e6Idx27Top2 e6Idx27Top3
  have h2eq (x : Fin 27) : A x e6Idx27Top2 = (if x = e6Idx27Top1 then 1 else 0) * c12 := by
    by_cases hx : x = e6Idx27Top1; · subst hx; simp [c12]
    · simp [hx, h2 x hx]
  have h3eq (x : Fin 27) : A x e6Idx27Top3 = (if x = e6Idx27Top1 then 1 else 0) * c13 + (if x = e6Idx27Top2 then 1 else 0) * c23 := by
    have h12 := e6IdxTop_ne.1.1
    by_cases hx1 : x = e6Idx27Top1; · subst hx1; simp [h12, c13]
    · by_cases hx2 : x = e6Idx27Top2; · subst hx2; simp [hx1, c23]
      · simp [hx1, hx2, h3 x hx1 hx2]
  have hite1 (P Q : Prop) [Decidable P] [Decidable Q] (z : ℂ) : (if P then (if Q then (1 : ℂ) else 0) * z else 0) = (if P ∧ Q then 1 else 0) * z := by by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
  have hite2 (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (z w : ℂ) :
      (if P then (if Q then (1 : ℂ) else 0) * z + (if R then 1 else 0) * w else 0) = (if P ∧ Q then 1 else 0) * z + (if P ∧ R then 1 else 0) * w := by by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp [hp, hq, hr]
  have hperm {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : (if P then (1 : ℂ) else 0) = if Q then 1 else 0 := if_congr h rfl rfl
  rw [s1, s2, s3]; simp_rw [h2eq, h3eq, hite1, hite2]
  rw [hperm (show ((b = e6Idx27Top1 ∧ c = e6Idx27Top3) ∧ a = e6Idx27Top1) ↔ ((a = e6Idx27Top1 ∧ c = e6Idx27Top3) ∧ b = e6Idx27Top1) by tauto),
      hperm (show ((b = e6Idx27Top3 ∧ c = e6Idx27Top1) ∧ a = e6Idx27Top1) ↔ ((a = e6Idx27Top1 ∧ b = e6Idx27Top3) ∧ c = e6Idx27Top1) by tauto),
      hperm (show ((a = e6Idx27Top3 ∧ c = e6Idx27Top1) ∧ b = e6Idx27Top1) ↔ ((a = e6Idx27Top3 ∧ b = e6Idx27Top1) ∧ c = e6Idx27Top1) by tauto),
      hperm (show ((b = e6Idx27Top1 ∧ c = e6Idx27Top2) ∧ a = e6Idx27Top1) ↔ ((a = e6Idx27Top1 ∧ c = e6Idx27Top2) ∧ b = e6Idx27Top1) by tauto),
      hperm (show ((b = e6Idx27Top1 ∧ c = e6Idx27Top2) ∧ a = e6Idx27Top2) ↔ ((a = e6Idx27Top2 ∧ b = e6Idx27Top1) ∧ c = e6Idx27Top2) by tauto),
      hperm (show ((b = e6Idx27Top2 ∧ c = e6Idx27Top1) ∧ a = e6Idx27Top1) ↔ ((a = e6Idx27Top1 ∧ b = e6Idx27Top2) ∧ c = e6Idx27Top1) by tauto),
      hperm (show ((b = e6Idx27Top2 ∧ c = e6Idx27Top1) ∧ a = e6Idx27Top2) ↔ ((a = e6Idx27Top2 ∧ c = e6Idx27Top1) ∧ b = e6Idx27Top2) by tauto),
      hperm (show ((a = e6Idx27Top1 ∧ c = e6Idx27Top2) ∧ b = e6Idx27Top2) ↔ ((a = e6Idx27Top1 ∧ b = e6Idx27Top2) ∧ c = e6Idx27Top2) by tauto),
      hperm (show ((a = e6Idx27Top2 ∧ c = e6Idx27Top1) ∧ b = e6Idx27Top1) ↔ ((a = e6Idx27Top2 ∧ b = e6Idx27Top1) ∧ c = e6Idx27Top1) by tauto)]; ring

/-- **`e6HWVec lam` is a nonzero highest-weight vector of exact weight `e6LatWt (e6DomWeight lam)`.** -/
theorem e6HWVec_isHighestWeightVector (lam : Fin 6 → ℕ) :
    IsHighestWeightVector e6PosBase (e6HWVec lam) (e6LatWt (e6DomWeight lam)) := by
  rw [isHighestWeightVector_iff_simple]; refine ⟨e6HWVec_ne_zero lam, ?_, ?_⟩
  · intro H; obtain ⟨v, rfl⟩ := e6CartanEquiv.surjective H; rw [e6CartanEquiv_eq_H']
    apply WithLp.ofLp_injective; funext α
    change (e6TensorLieMat lam (e6CartanH v) *ᵥ e6HWCoord lam) α = e6LatWt (e6DomWeight lam) (e6CartanH' v) * e6HWCoord lam α
    rw [e6TensorLieMat_cartanH, Matrix.mulVec_diagonal]
    by_cases hα : e6HWCoord lam α = 0
    · simp [hα]
    · rw [e6TensorWt_of_hwCoord_ne_zero hα]; simp [e6LatWt]
  · intro r hr X hX
    obtain ⟨h78, h27_1, h27_2, h27_3, hb_1, hb_2⟩ := e6PosRoot_cols_zero hr hX
    apply WithLp.ofLp_injective; funext α
    change (e6TensorLieMat lam X *ᵥ e6HWCoord lam) α = 0
    have hmv : (e6TensorLieMat lam X *ᵥ e6HWCoord lam) α =
        ∑ r : E6FactorTag lam, ∑ k : E6FactorIdx lam r, e6FactorLieMat lam X r (α r) k * e6HWCoord lam (Function.update α r k) := by
      simp only [Matrix.mulVec, dotProduct, e6TensorLieMat, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      have hfilt (β : E6TensorIdx lam) : e6FactorLieMat lam X r (α r) (β r) * (∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0) * e6HWCoord lam β =
          if ∀ s ≠ r, β s = α s then e6FactorLieMat lam X r (α r) (β r) * e6HWCoord lam β else 0 := by
        by_cases hall : ∀ s ≠ r, β s = α s
        · rw [if_pos hall, Finset.prod_eq_one fun s hs => if_pos (hall s (Finset.mem_erase.mp hs).1).symm, mul_one]
        · rw [if_neg hall]; push Not at hall; obtain ⟨s, hsr, hsne⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (if_neg (Ne.symm hsne))]; ring
      have hsf : (∑ β : E6TensorIdx lam, if ∀ s ≠ r, β s = α s then e6FactorLieMat lam X r (α r) (β r) * e6HWCoord lam β else 0) =
          ∑ β ∈ Finset.univ.filter (fun β : E6TensorIdx lam => ∀ s ≠ r, β s = α s),
            e6FactorLieMat lam X r (α r) (β r) * e6HWCoord lam β := (Finset.sum_filter _ _).symm
      rw [Finset.sum_congr rfl fun β _ => hfilt β, hsf]
      exact Finset.sum_bij (fun β _ => β r) (fun _ _ => Finset.mem_univ _)
        (fun β₁ h₁ β₂ h₂ heq => funext fun s => by by_cases hsr : s = r; { subst hsr; exact heq }; { rw [(Finset.mem_filter.mp h₁).2 s hsr, (Finset.mem_filter.mp h₂).2 s hsr] })
        (fun k _ => ⟨Function.update α r k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hsr => Function.update_of_ne hsr _ _⟩, Function.update_self r k α⟩)
        (fun β hβ => by congr 1; exact congrArg (e6HWCoord lam) (funext fun s => by by_cases hsr : s = r; { subst hsr; exact (Function.update_self s (β s) α).symm }; { rw [Function.update_of_ne hsr, (Finset.mem_filter.mp hβ).2 s hsr] }))
    rw [hmv, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hg1 : ∑ i : Fin (lam 1), ∑ k : E6FactorIdx lam (Sum.inl i), e6FactorLieMat lam X (Sum.inl i) (α (Sum.inl i)) k * e6HWCoord lam (Function.update α (Sum.inl i) k) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        let k' : Fin 78 := k; change e6StdLie78 X (e6Idx1 α i) k' * e6HWCoord lam (Function.update α (Sum.inl i) k) = 0
        by_cases hk : k' = e6IdxTop78
        · rw [hk, h78, zero_mul]
        · have hi : e6Idx1 (Function.update α (Sum.inl i) k) i = k' := Function.update_self (Sum.inl i) k α
          rw [show e6HWCoord lam (Function.update α (Sum.inl i) k) = 0 by unfold e6HWCoord; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, if_neg hk])]; ring, mul_zero]
    have hg0 : ∑ i : Fin (lam 0), ∑ k : E6FactorIdx lam (Sum.inr (Sum.inl (Sum.inl i))), e6FactorLieMat lam X (Sum.inr (Sum.inl (Sum.inl i))) (α (Sum.inr (Sum.inl (Sum.inl i)))) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inl i))) k) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        let k' : Fin 27 := k; change e6StdLie27 X (e6Idx0 α i) k' * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inl i))) k) = 0
        by_cases hk : k' = e6Idx27Top1
        · rw [hk, h27_1, zero_mul]
        · have hi : e6Idx0 (Function.update α (Sum.inr (Sum.inl (Sum.inl i))) k) i = k' := Function.update_self (Sum.inr (Sum.inl (Sum.inl i))) k α
          rw [show e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inl i))) k) = 0 by unfold e6HWCoord; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, if_neg hk])]; ring, mul_zero]
    have hg5 : ∑ i : Fin (lam 5), ∑ k : E6FactorIdx lam (Sum.inr (Sum.inr (Sum.inr i))), e6FactorLieMat lam X (Sum.inr (Sum.inr (Sum.inr i))) (α (Sum.inr (Sum.inr (Sum.inr i)))) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inr i))) k) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        let k' : Fin 27 := k; change e6DualLie27 X (e6Idx5 α i) k' * e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inr i))) k) = 0
        by_cases hk : k' = e6Idx27BarTop1
        · rw [hk, hb_1, zero_mul]
        · have hi : e6Idx5 (Function.update α (Sum.inr (Sum.inr (Sum.inr i))) k) i = k' := Function.update_self (Sum.inr (Sum.inr (Sum.inr i))) k α
          rw [show e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inr i))) k) = 0 by unfold e6HWCoord; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, if_neg hk])]; ring, mul_zero]
    have hg2 : ∑ p : Fin (lam 2) × Fin 2, ∑ k : E6FactorIdx lam (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))),
        e6FactorLieMat lam X (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))) (α (Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))) k *
          e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))) k) = 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun i _ => ?_; rw [Fin.sum_univ_two]
      let rest : ℂ := (∏ m, if e6Idx1 α m = e6IdxTop78 then (1 : ℂ) else 0) * (∏ m, if e6Idx0 α m = e6Idx27Top1 then (1 : ℂ) else 0) *
        (∏ m ∈ Finset.univ.erase i, e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 α m 0) (e6Idx2 α m 1)) *
        (∏ m, e6Alt3 (e6Idx3 α m 0) (e6Idx3 α m 1) (e6Idx3 α m 2)) *
        (∏ m, e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 α m 0) (e6Idx4 α m 1)) * (∏ m, if e6Idx5 α m = e6Idx27BarTop1 then (1 : ℂ) else 0)
      have hfac (j : Fin 2) (k : Fin 27) : e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j))))) k) =
          rest * e6Alt2 e6Idx27Top1 e6Idx27Top2 (if j = 0 then k else e6Idx2 α i 0) (if j = 1 then k else e6Idx2 α i 1) := by
        let k' : E6FactorIdx lam (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j))))) := k
        let β := Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j))))) k'
        have hself (l : Fin 2) : e6Idx2 β i l = if j = l then k else e6Idx2 α i l := by
          by_cases hjl : j = l; · subst hjl; rw [if_pos rfl]; exact Function.update_self _ k' α
          · rw [if_neg hjl]; exact Function.update_of_ne (by simp [Ne.symm hjl]) k' α
        have hp := (Finset.mul_prod_erase Finset.univ (fun m => e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 β m 0) (e6Idx2 β m 1)) (Finset.mem_univ i)).symm
        have hpr : (∏ m ∈ Finset.univ.erase i, e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 β m 0) (e6Idx2 β m 1)) =
            ∏ m ∈ Finset.univ.erase i, e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 α m 0) (e6Idx2 α m 1) :=
          Finset.prod_congr rfl fun m hm => by
            have hm' := (Finset.mem_erase.mp hm).1
            rw [show e6Idx2 β m 0 = e6Idx2 α m 0 from Function.update_of_ne (by simp [hm']) k' α,
                show e6Idx2 β m 1 = e6Idx2 α m 1 from Function.update_of_ne (by simp [hm']) k' α]
        change e6HWCoord lam β = _; unfold e6HWCoord; rw [hp, hpr, hself 0, hself 1]
        have h1' (m) : e6Idx1 β m = e6Idx1 α m := Function.update_of_ne (by simp) k' α
        have h0' (m) : e6Idx0 β m = e6Idx0 α m := Function.update_of_ne (by simp) k' α
        have h3' (m l) : e6Idx3 β m l = e6Idx3 α m l := Function.update_of_ne (by simp) k' α
        have h4' (m l) : e6Idx4 β m l = e6Idx4 α m l := Function.update_of_ne (by simp) k' α
        have h5' (m) : e6Idx5 β m = e6Idx5 α m := Function.update_of_ne (by simp) k' α
        simp_rw [h1', h0', h3', h4', h5']; ring
      have hpull (a : Fin 27) (f : Fin 27 → ℂ) : (∑ k : Fin 27, e6StdLie27 X a k * (rest * f k)) = rest * ∑ k : Fin 27, e6StdLie27 X a k * f k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      change (∑ k : Fin 27, e6StdLie27 X (e6Idx2 α i 0) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, 0))))) k)) +
        (∑ k : Fin 27, e6StdLie27 X (e6Idx2 α i 1) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, 1))))) k)) = 0
      simp_rw [hfac 0, hfac 1]; simp only [Fin.reduceEq, ↓reduceIte]
      rw [hpull, hpull, ← mul_add, e6Alt2_kill (e6StdLie27 X) h27_1 h27_2, mul_zero]
    have hg4 : ∑ p : Fin (lam 4) × Fin 2, ∑ k : E6FactorIdx lam (Sum.inr (Sum.inr (Sum.inl p))),
        e6FactorLieMat lam X (Sum.inr (Sum.inr (Sum.inl p))) (α (Sum.inr (Sum.inr (Sum.inl p)))) k *
          e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inl p))) k) = 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun i _ => ?_; rw [Fin.sum_univ_two]
      let rest : ℂ := (∏ m, if e6Idx1 α m = e6IdxTop78 then (1 : ℂ) else 0) * (∏ m, if e6Idx0 α m = e6Idx27Top1 then (1 : ℂ) else 0) *
        (∏ m, e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 α m 0) (e6Idx2 α m 1)) *
        (∏ m, e6Alt3 (e6Idx3 α m 0) (e6Idx3 α m 1) (e6Idx3 α m 2)) *
        (∏ m ∈ Finset.univ.erase i, e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 α m 0) (e6Idx4 α m 1)) * (∏ m, if e6Idx5 α m = e6Idx27BarTop1 then (1 : ℂ) else 0)
      have hfac (j : Fin 2) (k : Fin 27) : e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inl (i, j)))) k) =
          rest * e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (if j = 0 then k else e6Idx4 α i 0) (if j = 1 then k else e6Idx4 α i 1) := by
        let k' : E6FactorIdx lam (Sum.inr (Sum.inr (Sum.inl (i, j)))) := k
        let β := Function.update α (Sum.inr (Sum.inr (Sum.inl (i, j)))) k'
        have hself (l : Fin 2) : e6Idx4 β i l = if j = l then k else e6Idx4 α i l := by
          by_cases hjl : j = l; · subst hjl; rw [if_pos rfl]; exact Function.update_self _ k' α
          · rw [if_neg hjl]; exact Function.update_of_ne (by simp [Ne.symm hjl]) k' α
        have hp := (Finset.mul_prod_erase Finset.univ (fun m => e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 β m 0) (e6Idx4 β m 1)) (Finset.mem_univ i)).symm
        have hpr : (∏ m ∈ Finset.univ.erase i, e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 β m 0) (e6Idx4 β m 1)) =
            ∏ m ∈ Finset.univ.erase i, e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 α m 0) (e6Idx4 α m 1) :=
          Finset.prod_congr rfl fun m hm => by
            have hm' := (Finset.mem_erase.mp hm).1
            rw [show e6Idx4 β m 0 = e6Idx4 α m 0 from Function.update_of_ne (by simp [hm']) k' α,
                show e6Idx4 β m 1 = e6Idx4 α m 1 from Function.update_of_ne (by simp [hm']) k' α]
        change e6HWCoord lam β = _; unfold e6HWCoord; rw [hp, hpr, hself 0, hself 1]
        have h1' (m) : e6Idx1 β m = e6Idx1 α m := Function.update_of_ne (by simp) k' α
        have h0' (m) : e6Idx0 β m = e6Idx0 α m := Function.update_of_ne (by simp) k' α
        have h2' (m l) : e6Idx2 β m l = e6Idx2 α m l := Function.update_of_ne (by simp) k' α
        have h3' (m l) : e6Idx3 β m l = e6Idx3 α m l := Function.update_of_ne (by simp) k' α
        have h5' (m) : e6Idx5 β m = e6Idx5 α m := Function.update_of_ne (by simp) k' α
        simp_rw [h1', h0', h2', h3', h5']; ring
      have hpull (a : Fin 27) (f : Fin 27 → ℂ) : (∑ k : Fin 27, e6DualLie27 X a k * (rest * f k)) = rest * ∑ k : Fin 27, e6DualLie27 X a k * f k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      change (∑ k : Fin 27, e6DualLie27 X (e6Idx4 α i 0) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inl (i, 0)))) k)) +
        (∑ k : Fin 27, e6DualLie27 X (e6Idx4 α i 1) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inr (Sum.inl (i, 1)))) k)) = 0
      simp_rw [hfac 0, hfac 1]; simp only [Fin.reduceEq, ↓reduceIte]
      rw [hpull, hpull, ← mul_add, e6Alt2_kill (e6DualLie27 X) hb_1 hb_2, mul_zero]
    have hg3 : ∑ p : Fin (lam 3) × Fin 3, ∑ k : E6FactorIdx lam (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))),
        e6FactorLieMat lam X (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))) (α (Sum.inr (Sum.inl (Sum.inr (Sum.inr p))))) k *
          e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))) k) = 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun i _ => ?_; rw [Fin.sum_univ_three]
      let rest : ℂ := (∏ m, if e6Idx1 α m = e6IdxTop78 then (1 : ℂ) else 0) * (∏ m, if e6Idx0 α m = e6Idx27Top1 then (1 : ℂ) else 0) *
        (∏ m, e6Alt2 e6Idx27Top1 e6Idx27Top2 (e6Idx2 α m 0) (e6Idx2 α m 1)) *
        (∏ m ∈ Finset.univ.erase i, e6Alt3 (e6Idx3 α m 0) (e6Idx3 α m 1) (e6Idx3 α m 2)) *
        (∏ m, e6Alt2 e6Idx27BarTop1 e6Idx27BarTop2 (e6Idx4 α m 0) (e6Idx4 α m 1)) * (∏ m, if e6Idx5 α m = e6Idx27BarTop1 then (1 : ℂ) else 0)
      have hfac (j : Fin 3) (k : Fin 27) : e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, j))))) k) =
          rest * e6Alt3 (if j = 0 then k else e6Idx3 α i 0) (if j = 1 then k else e6Idx3 α i 1) (if j = 2 then k else e6Idx3 α i 2) := by
        let k' : E6FactorIdx lam (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, j))))) := k
        let β := Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, j))))) k'
        have hself (l : Fin 3) : e6Idx3 β i l = if j = l then k else e6Idx3 α i l := by
          by_cases hjl : j = l; · subst hjl; rw [if_pos rfl]; exact Function.update_self _ k' α
          · rw [if_neg hjl]; exact Function.update_of_ne (by simp [Ne.symm hjl]) k' α
        have hp := (Finset.mul_prod_erase Finset.univ (fun m => e6Alt3 (e6Idx3 β m 0) (e6Idx3 β m 1) (e6Idx3 β m 2)) (Finset.mem_univ i)).symm
        have hpr : (∏ m ∈ Finset.univ.erase i, e6Alt3 (e6Idx3 β m 0) (e6Idx3 β m 1) (e6Idx3 β m 2)) =
            ∏ m ∈ Finset.univ.erase i, e6Alt3 (e6Idx3 α m 0) (e6Idx3 α m 1) (e6Idx3 α m 2) :=
          Finset.prod_congr rfl fun m hm => by
            have hm' := (Finset.mem_erase.mp hm).1
            rw [show e6Idx3 β m 0 = e6Idx3 α m 0 from Function.update_of_ne (by simp [hm']) k' α,
                show e6Idx3 β m 1 = e6Idx3 α m 1 from Function.update_of_ne (by simp [hm']) k' α,
                show e6Idx3 β m 2 = e6Idx3 α m 2 from Function.update_of_ne (by simp [hm']) k' α]
        change e6HWCoord lam β = _; unfold e6HWCoord; rw [hp, hpr, hself 0, hself 1, hself 2]
        have h1' (m) : e6Idx1 β m = e6Idx1 α m := Function.update_of_ne (by simp) k' α
        have h0' (m) : e6Idx0 β m = e6Idx0 α m := Function.update_of_ne (by simp) k' α
        have h2' (m l) : e6Idx2 β m l = e6Idx2 α m l := Function.update_of_ne (by simp) k' α
        have h4' (m l) : e6Idx4 β m l = e6Idx4 α m l := Function.update_of_ne (by simp) k' α
        have h5' (m) : e6Idx5 β m = e6Idx5 α m := Function.update_of_ne (by simp) k' α
        simp_rw [h1', h0', h2', h4', h5']; ring
      have hpull (a : Fin 27) (f : Fin 27 → ℂ) : (∑ k : Fin 27, e6StdLie27 X a k * (rest * f k)) = rest * ∑ k : Fin 27, e6StdLie27 X a k * f k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      change (∑ k : Fin 27, e6StdLie27 X (e6Idx3 α i 0) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, 0))))) k)) +
        (∑ k : Fin 27, e6StdLie27 X (e6Idx3 α i 1) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, 1))))) k)) +
        (∑ k : Fin 27, e6StdLie27 X (e6Idx3 α i 2) k * e6HWCoord lam (Function.update α (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, 2))))) k)) = 0
      simp_rw [hfac 0, hfac 1, hfac 2]; simp only [Fin.reduceEq, ↓reduceIte]
      rw [hpull, hpull, hpull, ← mul_add, ← mul_add, e6Alt3_kill (e6StdLie27 X) h27_1 h27_2 h27_3, mul_zero]
    rw [hg1, hg0, hg2, hg3, hg4, hg5]; ring


end
end EverythingIsALie.CompactLie.E6Haar
