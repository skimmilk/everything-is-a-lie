/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.LandauLadderPDE

/-!
# Spectral-Cutoff Landau-Level Matrix Representation of `diracOp2E` on `T²`

Constructs the `L²([0, 1]²)`-orthonormal spinor eigenbasis `landauBasisSpinor Q L` spanning the
spectral-cutoff (`-D_A² ≤ 4π |Q| L`) Landau subspace in every nonzero flux sector `Q ∈ ℤ \ {0}`,
and proves directly from `diracOp2E e (fluxGaugeField e Q)` and `landauMode_ladder_pdes` that:

1. **Exact `L²([0, 1]²)` Orthonormality (`landauBasisSpinor_orthonormal_L2`):**
   `∫₀¹ ∫₀¹ ⟨e_r(x), e_c(x)⟩ dx₁ dx₀ = δ_{r, c}` for all `r, c : LandauIdx Q L`.
2. **Exact Invariance & Matrix Identity (`diracOp2E_landauBasisSpinor_matrix_element`):**
   `diracOp2E e (fluxGaugeField e Q)` maps the `L`-cutoff Landau subspace strictly into itself,
   and its exact `L²([0, 1]²)` matrix elements `⟨e_r, diracOp2E e (fluxGaugeField e Q) e_c⟩`
   equal `landauDiracMat Q L r c` entry-for-entry.
3. **Algebraic Properties (`landauDiracMat_skew_and_chiral`, `landauDiracMat_index_and_zero_modes`,
   `neg_landauDiracMat_sq_pos_diag`):** skew-Hermiticity, `{γ₅, D_{Q, L}} = 0`, chirality index
   `dim H_+ - dim H_- = Q`, and exact Landau eigenvalues `4π |Q| n`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators Matrix ComplexConjugate
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-- Number of chirality-`(+)` Landau levels with `-D_A² ≤ 4π |Q| L` (`L + 1` for `Q > 0`, `L` for `Q < 0`). -/
def landauLevelsPlus (Q : ℤ) (L : ℕ) : ℕ := if 0 < Q then L + 1 else L

/-- Number of chirality-`(-)` Landau levels with `-D_A² ≤ 4π |Q| L` (`L` for `Q > 0`, `L + 1` for `Q < 0`). -/
def landauLevelsMinus (Q : ℤ) (L : ℕ) : ℕ := if 0 < Q then L else L + 1

/-- Mode index type of the spectral-cutoff Landau-level Dirac Hilbert space
`H_+^{(≤ L)} ⊕ H_-^{(≤ L)}` in flux sector `Q ≠ 0`. -/
abbrev LandauIdx (Q : ℤ) (L : ℕ) : Type :=
  (Fin (landauLevelsPlus Q L) × Fin Q.natAbs) ⊕ (Fin (landauLevelsMinus Q L) × Fin Q.natAbs)

/-- Chiral grading matrix `γ₅ = diag(1_{H_+}, -1_{H_-})` on `LandauIdx Q L`. -/
def landauGamma5 (Q : ℤ) (L : ℕ) : Matrix (LandauIdx Q L) (LandauIdx Q L) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Lower-left chiral block `D_+ : H_+^{(≤ L)} → H_-^{(≤ L)}` of `diracOp2E` in the Landau basis. -/
def landauDPlus (Q : ℤ) (L : ℕ) :
    Matrix (Fin (landauLevelsMinus Q L) × Fin Q.natAbs)
      (Fin (landauLevelsPlus Q L) × Fin Q.natAbs) ℂ :=
  Matrix.of fun r c =>
    if 0 < Q then
      if r.2 = c.2 ∧ c.1.1 = r.1.1 + 1 then
        ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((r.1.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0
    else
      if r.2 = c.2 ∧ r.1.1 = c.1.1 + 1 then
        ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((c.1.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0

/-- Upper-right chiral block `D_- = -D_+ᴴ : H_-^{(≤ L)} → H_+^{(≤ L)}`. -/
def landauDMinus (Q : ℤ) (L : ℕ) :
    Matrix (Fin (landauLevelsPlus Q L) × Fin Q.natAbs)
      (Fin (landauLevelsMinus Q L) × Fin Q.natAbs) ℂ :=
  -(landauDPlus Q L)ᴴ

/-- Spectral-cutoff (`-D_A² ≤ 4π |Q| L`) 2D Euclidean Dirac operator `D_{Q, L} = [[0, D_-], [D_+, 0]]`
in topological flux sector `Q ≠ 0`. -/
def landauDiracMat (Q : ℤ) (L : ℕ) : Matrix (LandauIdx Q L) (LandauIdx Q L) ℂ :=
  Matrix.fromBlocks 0 (landauDMinus Q L) (landauDPlus Q L) 0

/-- Reindexed `Fin`-typed spectral-cutoff Landau Dirac matrix for Berezin integration. -/
def landauDiracFinMat (Q : ℤ) (L : ℕ) :
    Matrix (Fin (Fintype.card (LandauIdx Q L))) (Fin (Fintype.card (LandauIdx Q L))) ℂ :=
  Matrix.reindex (Fintype.equivFin (LandauIdx Q L)) (Fintype.equivFin (LandauIdx Q L))
    (landauDiracMat Q L)

/-- Orthonormal Landau-level spinor basis `e_s(x)` on `T²` (`s : LandauIdx Q L`). -/
def landauBasisSpinor (Q : ℤ) (L : ℕ) : LandauIdx Q L → (Fin 2 → ℝ) → (Fin 2 → ℂ)
  | Sum.inl (n, j), x => ![landauMode Q n.1 j x, 0]
  | Sum.inr (m, j), x => if 0 < Q then ![0, landauMode Q m.1 j x] else ![0, -landauMode Q m.1 j x]

/-- Exact chirality and magnetic `T²`-quasiperiodicity of every Landau basis spinor. -/
theorem landauBasisSpinor_chiral_and_magnetic (Q : ℤ) (L : ℕ) (s : LandauIdx Q L) (x : Fin 2 → ℝ) :
    γ52E.mulVec (landauBasisSpinor Q L s x) =
      (match s with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) • landauBasisSpinor Q L s x ∧
    landauBasisSpinor Q L s (x + eBasis2D 1) = landauBasisSpinor Q L s x ∧
    landauBasisSpinor Q L s (x + eBasis2D 0) =
      fluxTransitionCocycle (Q : ℝ) (x 1) • landauBasisSpinor Q L s x := by
  refine ⟨?_, ?_, ?_⟩
  · rcases s with ⟨n, j⟩ | ⟨m, j⟩
    · rw [γ52E_eq]; ext i; fin_cases i <;>
        simp [landauBasisSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [γ52E_eq]; unfold landauBasisSpinor; split_ifs <;>
        (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · rcases s with ⟨n, j⟩ | ⟨m, j⟩
    · ext i; fin_cases i <;> simp [landauBasisSpinor, landauMode_periodic_x1]
    · unfold landauBasisSpinor; split_ifs <;>
        (ext i; fin_cases i <;> simp [landauMode_periodic_x1])
  · rcases s with ⟨n, j⟩ | ⟨m, j⟩
    · ext i; fin_cases i <;> simp [landauBasisSpinor, landauMode_magnetic_x0]
    · unfold landauBasisSpinor; split_ifs <;>
        (ext i; fin_cases i <;> simp [landauMode_magnetic_x0])

/-- **Exact `L²([0, 1]²)` Orthonormality of `landauBasisSpinor Q L`.** -/
theorem landauBasisSpinor_orthonormal_L2 {Q : ℤ} (hQ : Q ≠ 0) (L : ℕ) (r c : LandauIdx Q L) :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      ∑ α : Fin 2, conj (landauBasisSpinor Q L r ![x₀, x₁] α) * landauBasisSpinor Q L c ![x₀, x₁] α) =
      if r = c then 1 else 0 := by
  rcases r with ⟨n₁, j₁⟩ | ⟨m₁, j₁⟩ <;> rcases c with ⟨n₂, j₂⟩ | ⟨m₂, j₂⟩
  · simp only [Fin.sum_univ_two, landauBasisSpinor, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, mul_zero, add_zero, Sum.inl.injEq, Prod.mk.injEq]
    rw [landauMode_orthonormal_L2 hQ n₁.1 n₂.1 j₁ j₂]
    by_cases h : n₁ = n₂ ∧ j₁ = j₂
    · rw [if_pos ⟨congrArg Fin.val h.1, h.2⟩, if_pos h]
    · rw [if_neg (fun ⟨h1, h2⟩ => h ⟨Fin.ext h1, h2⟩), if_neg h]
  · by_cases hQpos : 0 < Q <;> simp [Fin.sum_univ_two, landauBasisSpinor, hQpos]
  · by_cases hQpos : 0 < Q <;> simp [Fin.sum_univ_two, landauBasisSpinor, hQpos]
  · simp only [Fin.sum_univ_two, landauBasisSpinor, Sum.inr.injEq, Prod.mk.injEq]
    by_cases hQpos : 0 < Q
    · simp only [hQpos, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, zero_add]
      rw [landauMode_orthonormal_L2 hQ m₁.1 m₂.1 j₁ j₂]
      by_cases h : m₁ = m₂ ∧ j₁ = j₂
      · rw [if_pos ⟨congrArg Fin.val h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun ⟨h1, h2⟩ => h ⟨Fin.ext h1, h2⟩), if_neg h]
    · simp only [hQpos, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, zero_add,
        map_neg, neg_mul_neg]
      rw [landauMode_orthonormal_L2 hQ m₁.1 m₂.1 j₁ j₂]
      by_cases h : m₁ = m₂ ∧ j₁ = j₂
      · rw [if_pos ⟨congrArg Fin.val h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun ⟨h1, h2⟩ => h ⟨Fin.ext h1, h2⟩), if_neg h]

private lemma pderiv2D_upper_spinor {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f x)
    (μ : Fin 2) :
    pderiv2D μ (fun y : Fin 2 → ℝ => (![f y, (0 : ℂ)] : Fin 2 → ℂ)) x = ![pderiv2D μ f x, 0] := by
  unfold pderiv2D
  have hpi : HasFDerivAt (fun y : Fin 2 → ℝ => (![f y, (0 : ℂ)] : Fin 2 → ℂ))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => fderiv ℝ f x | ⟨1, _⟩ => 0) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hf.hasFDerivAt
    · exact hasFDerivAt_const (0 : ℂ) x
  rw [hpi.fderiv]; ext i; fin_cases i <;> rfl

private lemma pderiv2D_lower_spinor {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f x)
    (μ : Fin 2) :
    pderiv2D μ (fun y : Fin 2 → ℝ => (![(0 : ℂ), f y] : Fin 2 → ℂ)) x = ![0, pderiv2D μ f x] := by
  unfold pderiv2D
  have hpi : HasFDerivAt (fun y : Fin 2 → ℝ => (![(0 : ℂ), f y] : Fin 2 → ℂ))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => fderiv ℝ f x) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hasFDerivAt_const (0 : ℂ) x
    · exact hf.hasFDerivAt
  rw [hpi.fderiv]; ext i; fin_cases i <;> rfl

/-- **Exact Continuum Action of `diracOp2E e (fluxGaugeField e Q)` on `landauBasisSpinor Q L`:**
every basis spinor is mapped strictly inside the `L`-cutoff Landau subspace with exact ladder
eigenvalues `±√(4π |Q| n)`. -/
theorem diracOp2E_landauBasisSpinor_action {e : ℝ} (he : e ≠ 0) {Q : ℤ} (hQ : Q ≠ 0) (L : ℕ)
    (c : LandauIdx Q L) (x : Fin 2 → ℝ) :
    diracOp2E e (fluxGaugeField e Q) (landauBasisSpinor Q L c) x =
      ∑ r : LandauIdx Q L, landauDiracMat Q L r c • landauBasisSpinor Q L r x := by
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have hcan : (e : ℂ) * (2 * (Real.pi : ℂ) * (Q : ℂ) / (e : ℂ) * (x 0 : ℂ)) =
      2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) := by field_simp [heC]
  have hdirac_up : ∀ (f : (Fin 2 → ℝ) → ℂ), DifferentiableAt ℝ f x →
      diracOp2E e (fluxGaugeField e Q) (fun y => ![f y, 0]) x =
        ![0, pderiv2D 0 f x + Complex.I * pderiv2D 1 f x + ((2 * Real.pi * (Q : ℝ) * x 0 : ℝ) : ℂ) * f x] := fun f hf => by
    ext i; fin_cases i
    · simp [diracOp2E, fluxGaugeField, γ2E, pderiv2D_upper_spinor hf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [diracOp2E, fluxGaugeField, γ2E, pderiv2D_upper_spinor hf, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', mul_zero]
      push_cast; rw [hcan]
      linear_combination -(2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) * f x) * Complex.I_mul_I
  have hdirac_lo : ∀ (f : (Fin 2 → ℝ) → ℂ), DifferentiableAt ℝ f x →
      diracOp2E e (fluxGaugeField e Q) (fun y => ![0, f y]) x =
        ![pderiv2D 0 f x - Complex.I * pderiv2D 1 f x - ((2 * Real.pi * (Q : ℝ) * x 0 : ℝ) : ℂ) * f x, 0] := fun f hf => by
    ext i; fin_cases i
    · simp only [diracOp2E, fluxGaugeField, γ2E, pderiv2D_lower_spinor hf, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', mul_zero]
      push_cast; rw [hcan]
      linear_combination (2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) * f x) * Complex.I_mul_I
    · simp [diracOp2E, fluxGaugeField, γ2E, pderiv2D_lower_spinor hf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hq_sign : (0 < Q → (Q : ℝ) = (Q.natAbs : ℝ) ∧ fluxSign Q = 1) ∧
      (¬ 0 < Q → (Q : ℝ) = -(Q.natAbs : ℝ) ∧ fluxSign Q = -1) := by
    have h1 := fluxSign_mul_natAbs Q
    constructor
    · intro hpos; have hf : fluxSign Q = 1 := if_pos hpos
      rw [hf, one_mul] at h1; exact ⟨h1.symm, hf⟩
    · intro hneg; have hf : fluxSign Q = -1 := if_neg hneg
      rw [hf, neg_one_mul] at h1; exact ⟨h1.symm, hf⟩
  rcases c with ⟨n, j⟩ | ⟨m, j⟩
  · -- Upper basis spinor `Sum.inl (n, j)`
    have hact := hdirac_up (landauMode Q n.1 j) (differentiableAt_landauMode hQ n.1 j x)
    have hlad := landauMode_ladder_pdes hQ n.1 j x
    by_cases hQpos : 0 < Q
    · obtain ⟨hQr, hfs⟩ := hq_sign.1 hQpos
      have hlow : pderiv2D 0 (landauMode Q n.1 j) x + Complex.I * pderiv2D 1 (landauMode Q n.1 j) x +
          ((2 * Real.pi * (Q : ℝ) * x 0 : ℝ) : ℂ) * landauMode Q n.1 j x =
          if n.1 = 0 then 0 else ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * (n.1 : ℝ)) : ℝ) : ℂ) *
            landauMode Q (n.1 - 1) j x := by
        rw [hQr]; have h1 := hlad.1; rw [hfs, Complex.ofReal_one, one_mul] at h1; exact h1
      change diracOp2E e (fluxGaugeField e Q) (fun y => ![landauMode Q n.1 j y, 0]) x = _
      rw [hact, hlow, Fintype.sum_sum_type]
      have hzero_l : (∑ r : Fin (landauLevelsPlus Q L) × Fin Q.natAbs,
          landauDiracMat Q L (Sum.inl r) (Sum.inl (n, j)) • landauBasisSpinor Q L (Sum.inl r) x) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [landauDiracMat]
      rw [hzero_l, zero_add]
      cases hn : n.1 with
      | zero =>
        rw [if_pos rfl]
        have hzr : (∑ r : Fin (landauLevelsMinus Q L) × Fin Q.natAbs,
            landauDiracMat Q L (Sum.inr r) (Sum.inl (n, j)) • landauBasisSpinor Q L (Sum.inr r) x) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have h0 : landauDPlus Q L r (n, j) = 0 := by
              unfold landauDPlus; rw [Matrix.of_apply, if_pos hQpos, if_neg (by rintro ⟨_, h⟩; dsimp at h; omega)]
            simp [landauDiracMat, h0]
        rw [hzr]; ext i; fin_cases i <;> rfl
      | succ k =>
        rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        have hk_lt : k < landauLevelsMinus Q L := by
          have := n.2; simp only [landauLevelsPlus, landauLevelsMinus, if_pos hQpos] at this ⊢; omega
        let r₀ : Fin (landauLevelsMinus Q L) × Fin Q.natAbs := (⟨k, hk_lt⟩, j)
        rw [Finset.sum_eq_single r₀ (fun r _ hr => by
            have h0 : landauDPlus Q L r (n, j) = 0 := by
              unfold landauDPlus; rw [Matrix.of_apply, if_pos hQpos, if_neg (by
                rintro ⟨h1, h2⟩; dsimp at h2; exact hr (Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h1))]
            simp [landauDiracMat, h0]) (fun h => (h (Finset.mem_univ r₀)).elim)]
        have hval : landauDiracMat Q L (Sum.inr r₀) (Sum.inl (n, j)) =
            ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
          change landauDPlus Q L r₀ (n, j) = _
          unfold landauDPlus; rw [Matrix.of_apply, if_pos hQpos, if_pos ⟨rfl, by dsimp [r₀]; omega⟩]
        rw [hval]; ext i; fin_cases i <;> simp [landauBasisSpinor, hQpos, r₀]
    · obtain ⟨hQr, hfs⟩ := hq_sign.2 hQpos
      have hrai := hlad.2; rw [hfs] at hrai
      have hrai' : pderiv2D 0 (landauMode Q n.1 j) x + Complex.I * pderiv2D 1 (landauMode Q n.1 j) x +
          ((2 * Real.pi * (Q : ℝ) * x 0 : ℝ) : ℂ) * landauMode Q n.1 j x =
          -(((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((n.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * landauMode Q (n.1 + 1) j x) := by
        rw [hQr]; push_cast at hrai ⊢; linear_combination hrai
      change diracOp2E e (fluxGaugeField e Q) (fun y => ![landauMode Q n.1 j y, 0]) x = _
      rw [hact, hrai', Fintype.sum_sum_type]
      have hzero_l : (∑ r : Fin (landauLevelsPlus Q L) × Fin Q.natAbs,
          landauDiracMat Q L (Sum.inl r) (Sum.inl (n, j)) • landauBasisSpinor Q L (Sum.inl r) x) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [landauDiracMat]
      rw [hzero_l, zero_add]
      have hn1_lt : n.1 + 1 < landauLevelsMinus Q L := by
        have := n.2; simp only [landauLevelsPlus, landauLevelsMinus, if_neg hQpos] at this ⊢; omega
      let r₀ : Fin (landauLevelsMinus Q L) × Fin Q.natAbs := (⟨n.1 + 1, hn1_lt⟩, j)
      rw [Finset.sum_eq_single r₀ (fun r _ hr => by
          have h0 : landauDPlus Q L r (n, j) = 0 := by
            unfold landauDPlus; rw [Matrix.of_apply, if_neg hQpos, if_neg (by
              rintro ⟨h1, h2⟩; dsimp at h2; exact hr (Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h1))]
          simp [landauDiracMat, h0]) (fun h => (h (Finset.mem_univ r₀)).elim)]
      have hval : landauDiracMat Q L (Sum.inr r₀) (Sum.inl (n, j)) =
          ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((n.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        change landauDPlus Q L r₀ (n, j) = _
        unfold landauDPlus; rw [Matrix.of_apply, if_neg hQpos, if_pos ⟨rfl, rfl⟩]
      rw [hval]; ext i; fin_cases i <;> simp [landauBasisSpinor, hQpos, r₀]
  · -- Lower basis spinor `Sum.inr (m, j)`
    have hlad := landauMode_ladder_pdes hQ m.1 j x
    by_cases hQpos : 0 < Q
    · obtain ⟨hQr, hfs⟩ := hq_sign.1 hQpos
      have hrai : pderiv2D 0 (landauMode Q m.1 j) x - Complex.I * pderiv2D 1 (landauMode Q m.1 j) x -
          ((2 * Real.pi * (Q : ℝ) * x 0 : ℝ) : ℂ) * landauMode Q m.1 j x =
          -(((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((m.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            landauMode Q (m.1 + 1) j x) := by
        rw [hQr]; have h1 := hlad.2; rw [hfs, Complex.ofReal_one, one_mul] at h1; exact h1
      have hact := hdirac_lo (landauMode Q m.1 j) (differentiableAt_landauMode hQ m.1 j x)
      have hfun : landauBasisSpinor Q L (Sum.inr (m, j)) = fun y => ![0, landauMode Q m.1 j y] :=
        funext fun y => by simp [landauBasisSpinor, hQpos]
      rw [hfun, hact, hrai, Fintype.sum_sum_type]
      have hzero_r : (∑ r : Fin (landauLevelsMinus Q L) × Fin Q.natAbs,
          landauDiracMat Q L (Sum.inr r) (Sum.inr (m, j)) • landauBasisSpinor Q L (Sum.inr r) x) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [landauDiracMat]
      rw [hzero_r, add_zero]
      have hm1_lt : m.1 + 1 < landauLevelsPlus Q L := by
        have := m.2; simp only [landauLevelsPlus, landauLevelsMinus, if_pos hQpos] at this ⊢; omega
      let r₀ : Fin (landauLevelsPlus Q L) × Fin Q.natAbs := (⟨m.1 + 1, hm1_lt⟩, j)
      rw [Finset.sum_eq_single r₀ (fun r _ hr => by
          have h0 : landauDMinus Q L r (m, j) = 0 := by
            unfold landauDMinus landauDPlus
            simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply, if_pos hQpos,
              neg_eq_zero, star_eq_zero]
            rw [if_neg (by rintro ⟨h1, h2⟩; exact hr (Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h1.symm))]
          simp [landauDiracMat, h0]) (fun h => (h (Finset.mem_univ r₀)).elim)]
      have hval : landauDiracMat Q L (Sum.inl r₀) (Sum.inr (m, j)) =
          -((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((m.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        change landauDMinus Q L r₀ (m, j) = _
        unfold landauDMinus landauDPlus
        simp [Matrix.conjTranspose_apply, if_pos hQpos, r₀]
      rw [hval]; ext i; fin_cases i <;> simp [landauBasisSpinor, r₀]
    · obtain ⟨hQr, hfs⟩ := hq_sign.2 hQpos
      have hlow := hlad.1; rw [hfs] at hlow
      have hneg_diff : DifferentiableAt ℝ (fun y => -landauMode Q m.1 j y) x :=
        (differentiableAt_landauMode hQ m.1 j x).neg
      have hpd_neg : ∀ μ : Fin 2, pderiv2D μ (fun y => -landauMode Q m.1 j y) x = -pderiv2D μ (landauMode Q m.1 j) x :=
        fun μ => by
          unfold pderiv2D
          have hfd := ((differentiableAt_landauMode hQ m.1 j x).hasFDerivAt.neg).fderiv
          change (fderiv ℝ (-landauMode Q m.1 j) x) (eBasis2D μ) = _
          rw [hfd]; rfl
      have hact := hdirac_lo (fun y => -landauMode Q m.1 j y) hneg_diff
      have hfun : landauBasisSpinor Q L (Sum.inr (m, j)) = fun y => ![0, -landauMode Q m.1 j y] :=
        funext fun y => by simp [landauBasisSpinor, hQpos]
      have hcomb : pderiv2D 0 (fun y => -landauMode Q m.1 j y) x -
          Complex.I * pderiv2D 1 (fun y => -landauMode Q m.1 j y) x -
          ((2 * Real.pi * (Q : ℝ) * x 0 : ℝ) : ℂ) * (-landauMode Q m.1 j x) =
          -(if m.1 = 0 then 0 else
            ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * (m.1 : ℝ)) : ℝ) : ℂ) * landauMode Q (m.1 - 1) j x) := by
        rw [hpd_neg 0, hpd_neg 1, hQr]; push_cast at hlow ⊢; linear_combination -hlow
      rw [hfun, hact, hcomb, Fintype.sum_sum_type]
      have hzero_r : (∑ r : Fin (landauLevelsMinus Q L) × Fin Q.natAbs,
          landauDiracMat Q L (Sum.inr r) (Sum.inr (m, j)) • landauBasisSpinor Q L (Sum.inr r) x) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [landauDiracMat]
      rw [hzero_r, add_zero]
      cases hm : m.1 with
      | zero =>
        rw [if_pos rfl, neg_zero]
        have hzl : (∑ r : Fin (landauLevelsPlus Q L) × Fin Q.natAbs,
            landauDiracMat Q L (Sum.inl r) (Sum.inr (m, j)) • landauBasisSpinor Q L (Sum.inl r) x) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have h0 : landauDMinus Q L r (m, j) = 0 := by
              unfold landauDMinus landauDPlus
              simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply, if_neg hQpos,
                neg_eq_zero, star_eq_zero]
              rw [if_neg (by rintro ⟨_, h⟩; omega)]
            simp [landauDiracMat, h0]
        rw [hzl]; ext i; fin_cases i <;> rfl
      | succ k =>
        rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        have hk_lt : k < landauLevelsPlus Q L := by
          have := m.2; simp only [landauLevelsPlus, landauLevelsMinus, if_neg hQpos] at this ⊢; omega
        let r₀ : Fin (landauLevelsPlus Q L) × Fin Q.natAbs := (⟨k, hk_lt⟩, j)
        rw [Finset.sum_eq_single r₀ (fun r _ hr => by
            have h0 : landauDMinus Q L r (m, j) = 0 := by
              unfold landauDMinus landauDPlus
              simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply, if_neg hQpos,
                neg_eq_zero, star_eq_zero]
              rw [if_neg (by rintro ⟨h1, h2⟩; exact hr (Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h1.symm))]
            simp [landauDiracMat, h0]) (fun h => (h (Finset.mem_univ r₀)).elim)]
        have hval : landauDiracMat Q L (Sum.inl r₀) (Sum.inr (m, j)) =
            -((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
          change landauDMinus Q L r₀ (m, j) = _
          unfold landauDMinus landauDPlus
          simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply, if_neg hQpos]
          rw [if_pos ⟨rfl, by dsimp [r₀]; omega⟩]; simp [r₀]
        rw [hval]; ext i; fin_cases i <;> simp [landauBasisSpinor, r₀]

/-- **Exact `L²([0, 1]²)` Matrix Representation Theorem for `diracOp2E`:**
for every `e ≠ 0`, `Q ≠ 0`, spectral cutoff `L : ℕ`, and all mode indices `r, c : LandauIdx Q L`,
the `L²([0, 1]²)` matrix element `⟨e_r, diracOp2E e (fluxGaugeField e Q) e_c⟩` of the continuum
Dirac operator equals `landauDiracMat Q L r c`. -/
theorem diracOp2E_landauBasisSpinor_matrix_element {e : ℝ} (he : e ≠ 0) {Q : ℤ} (hQ : Q ≠ 0)
    (L : ℕ) (r c : LandauIdx Q L) :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      ∑ α : Fin 2, conj (landauBasisSpinor Q L r ![x₀, x₁] α) *
        diracOp2E e (fluxGaugeField e Q) (landauBasisSpinor Q L c) ![x₀, x₁] α) =
      landauDiracMat Q L r c := by
  have hcont_mode : ∀ (n : ℕ) (j : Fin Q.natAbs), Continuous (fun p : ℝ × ℝ => landauMode Q n j ![p.1, p.2]) :=
    fun n j => (Differentiable.continuous (differentiableAt_landauMode hQ n j)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hcont_bs : ∀ (s : LandauIdx Q L) (α : Fin 2),
      Continuous (fun p : ℝ × ℝ => landauBasisSpinor Q L s ![p.1, p.2] α) := fun s α => by
    rcases s with ⟨n, j⟩ | ⟨m, j⟩
    · fin_cases α
      · simpa [landauBasisSpinor] using hcont_mode n j
      · simpa [landauBasisSpinor] using continuous_const
    · unfold landauBasisSpinor; split_ifs <;> fin_cases α
      · exact continuous_const
      · exact hcont_mode m j
      · exact continuous_const
      · exact (hcont_mode m j).neg
  have hcont_inner : ∀ s : LandauIdx Q L, Continuous (fun p : ℝ × ℝ =>
      ∑ α : Fin 2, conj (landauBasisSpinor Q L r ![p.1, p.2] α) * landauBasisSpinor Q L s ![p.1, p.2] α) :=
    fun s => continuous_finsetSum _ fun α _ =>
      (Complex.continuous_conj.comp (hcont_bs r α)).mul (hcont_bs s α)
  simp_rw [diracOp2E_landauBasisSpinor_action he hQ L c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  have hswap1 : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..1, ∑ α : Fin 2, ∑ s : LandauIdx Q L,
        conj (landauBasisSpinor Q L r ![x₀, x₁] α) *
          (landauDiracMat Q L s c * landauBasisSpinor Q L s ![x₀, x₁] α)) =
      ∑ s : LandauIdx Q L, landauDiracMat Q L s c *
        ∫ x₁ in (0 : ℝ)..1, ∑ α : Fin 2,
          conj (landauBasisSpinor Q L r ![x₀, x₁] α) * landauBasisSpinor Q L s ![x₀, x₁] α := fun x₀ => by
    have hcomm : ∀ x₁ : ℝ,
        (∑ α : Fin 2, ∑ s : LandauIdx Q L, conj (landauBasisSpinor Q L r ![x₀, x₁] α) *
          (landauDiracMat Q L s c * landauBasisSpinor Q L s ![x₀, x₁] α)) =
        ∑ s : LandauIdx Q L, landauDiracMat Q L s c *
          ∑ α : Fin 2, conj (landauBasisSpinor Q L r ![x₀, x₁] α) * landauBasisSpinor Q L s ![x₀, x₁] α := fun x₁ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hcomm]
    have hs_int : ∀ s ∈ (Finset.univ : Finset (LandauIdx Q L)),
        IntervalIntegrable (fun x₁ => landauDiracMat Q L s c *
          ∑ α : Fin 2, conj (landauBasisSpinor Q L r ![x₀, x₁] α) * landauBasisSpinor Q L s ![x₀, x₁] α)
          MeasureTheory.volume 0 1 := fun s _ =>
      (continuous_const.mul ((hcont_inner s).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hs_int]
    exact Finset.sum_congr rfl fun s _ => intervalIntegral.integral_const_mul _ _
  simp_rw [hswap1]
  rw [intervalIntegral.integral_finsetSum fun s _ => by
    have hc : Continuous (fun x₀ : ℝ => ∫ x₁ in (0 : ℝ)..1, ∑ α : Fin 2,
        conj (landauBasisSpinor Q L r ![x₀, x₁] α) * landauBasisSpinor Q L s ![x₀, x₁] α) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_inner s) 0 1
    exact (continuous_const.mul hc).intervalIntegrable 0 1]
  simp_rw [intervalIntegral.integral_const_mul, landauBasisSpinor_orthonormal_L2 hQ L r]
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [if_neg hs.symm, mul_zero])
    (fun h => (h (Finset.mem_univ r)).elim), if_pos rfl, mul_one]

/-- Skew-Hermiticity `D_{Q, L}ᴴ = -D_{Q, L}` and chiral anticommutation `{γ₅, D_{Q, L}} = 0`. -/
theorem landauDiracMat_skew_and_chiral (Q : ℤ) (L : ℕ) :
    (landauDiracMat Q L)ᴴ = -landauDiracMat Q L ∧
    landauGamma5 Q L * landauDiracMat Q L + landauDiracMat Q L * landauGamma5 Q L = 0 := by
  constructor
  · unfold landauDiracMat landauDMinus
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_neg]; simp
  · unfold landauGamma5 landauDiracMat
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp

/-- Exact chirality index `dim H_+ - dim H_- = Q` and lowest-Landau-level kernel of `landauDiracMat Q L`. -/
theorem landauDiracMat_index_and_zero_modes {Q : ℤ} (hQ : Q ≠ 0) (L : ℕ) :
    ((Fintype.card (Fin (landauLevelsPlus Q L) × Fin Q.natAbs) : ℤ) -
      (Fintype.card (Fin (landauLevelsMinus Q L) × Fin Q.natAbs) : ℤ)) = Q ∧
    (∀ (hpos : 0 < Q) (j : Fin Q.natAbs),
      (landauDiracMat Q L).mulVec
        (Pi.single (Sum.inl (⟨0, by simp [landauLevelsPlus, hpos]⟩, j)) 1) = 0) ∧
    (∀ (hneg : Q < 0) (j : Fin Q.natAbs),
      (landauDiracMat Q L).mulVec
        (Pi.single (Sum.inr (⟨0, by simp [landauLevelsMinus, not_lt.mpr hneg.le]⟩, j)) 1) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold landauLevelsPlus landauLevelsMinus
    split_ifs with hpos
    · push_cast; rw [abs_of_pos hpos]; ring
    · push_cast; rw [abs_of_neg (by omega : Q < 0)]; ring
  · intro hpos j; ext s; rw [Matrix.mulVec_single_one]
    cases s with
    | inl r => simp [landauDiracMat]
    | inr r =>
      change landauDPlus Q L r (⟨0, by simp [landauLevelsPlus, hpos]⟩, j) = 0
      unfold landauDPlus; rw [Matrix.of_apply, if_pos hpos, if_neg (by rintro ⟨_, h0⟩; simp at h0)]
  · intro hneg j
    have hnot : ¬ 0 < Q := not_lt.mpr hneg.le
    ext s; rw [Matrix.mulVec_single_one]
    cases s with
    | inl r =>
      change -(landauDPlus Q L)ᴴ r (⟨0, by simp [landauLevelsMinus, hnot]⟩, j) = 0
      simp only [Matrix.conjTranspose_apply, landauDPlus, Matrix.of_apply, if_neg hnot, neg_eq_zero]
      rw [if_neg (by rintro ⟨_, h0⟩; simp at h0), star_zero]
    | inr r => simp [landauDiracMat]

/-- Exact Landau-level eigenvalue formula for `-D_{Q, L}²` on every positive-chirality basis mode. -/
theorem neg_landauDiracMat_sq_pos_diag {Q : ℤ} (hpos : 0 < Q) (L : ℕ)
    (n : Fin (landauLevelsPlus Q L)) (j : Fin Q.natAbs) :
    (-(landauDiracMat Q L * landauDiracMat Q L)) (Sum.inl (n, j)) (Sum.inl (n, j)) =
      ((4 * Real.pi * (Q.natAbs : ℝ) * (n.1 : ℝ) : ℝ) : ℂ) := by
  have hblk : landauDiracMat Q L * landauDiracMat Q L =
      Matrix.fromBlocks (landauDMinus Q L * landauDPlus Q L) 0 0 (landauDPlus Q L * landauDMinus Q L) := by
    unfold landauDiracMat; rw [Matrix.fromBlocks_multiply]; simp
  rw [hblk, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Fintype.sum_prod_type]
  cases hn : n.1 with
  | zero =>
    have hzero : ∀ (m : Fin (landauLevelsMinus Q L)) (l : Fin Q.natAbs),
        landauDMinus Q L (n, j) (m, l) * landauDPlus Q L (m, l) (n, j) = 0 := fun m l => by
      have hp : landauDPlus Q L (m, l) (n, j) = 0 := by
        unfold landauDPlus; rw [Matrix.of_apply, if_pos hpos, if_neg (by rintro ⟨_, h⟩; dsimp at h; omega)]
      rw [hp, mul_zero]
    simp [hzero]
  | succ k =>
    have hk_lt : k < landauLevelsMinus Q L := by
      have := n.2; simp only [landauLevelsPlus, landauLevelsMinus, if_pos hpos] at this ⊢; omega
    let m₀ : Fin (landauLevelsMinus Q L) := ⟨k, hk_lt⟩
    rw [Finset.sum_eq_single m₀ (fun m _ hm => Finset.sum_eq_zero fun l _ => by
        have hp : landauDPlus Q L (m, l) (n, j) = 0 := by
          unfold landauDPlus; rw [Matrix.of_apply, if_pos hpos, if_neg (by
            rintro ⟨_, h⟩; dsimp at h; exact hm (Fin.ext (by dsimp [m₀]; omega)))]
        rw [hp, mul_zero]) (fun h => (h (Finset.mem_univ m₀)).elim),
      Finset.sum_eq_single j (fun l _ hl => by
        have hp : landauDPlus Q L (m₀, l) (n, j) = 0 := by
          unfold landauDPlus; rw [Matrix.of_apply, if_pos hpos, if_neg (by rintro ⟨h, _⟩; exact hl h)]
        rw [hp, mul_zero]) (fun h => (h (Finset.mem_univ j)).elim)]
    have hD : landauDPlus Q L (m₀, j) (n, j) =
        ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      unfold landauDPlus; rw [Matrix.of_apply, if_pos hpos, if_pos ⟨rfl, by dsimp [m₀]; omega⟩]
    have hDm : landauDMinus Q L (n, j) (m₀, j) = -landauDPlus Q L (m₀, j) (n, j) := by
      unfold landauDMinus; simp [hD]
    rw [hDm, hD, neg_mul, neg_neg, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
