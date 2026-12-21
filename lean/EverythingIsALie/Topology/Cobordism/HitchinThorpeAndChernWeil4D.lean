/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.Curvature4DDecomposition
import EverythingIsALie.Topology.DiracEta.VanDerBlijSpinCIndex

/-!
# 4D Chern–Weil Densities and the Pointwise & Integral Hitchin–Thorpe Inequality

First-principles derivation of the 4D Gauss–Bonnet–Chern Euler density `e₄`, Hirzebruch first
Pontryagin / signature densities `p₁` and `L₁ = (1/3) p₁`, and the Hitchin–Thorpe inequality:

1. **Exact Irreducible Block Formulas:**
   - `e₄(R) = (1 / (32 π²)) (|R|² - 4 |Ric|² + R_sc²) = (1 / (8 π²)) (|W⁺|² + |W⁻|² - (1/2) |Ric₀|² + R_sc² / 24)`.
   - `p₁(R) = (1 / (32 π²)) ∑ ε_{klpq} R_{ijkl} R_{ijpq} = (1 / (4 π²)) (|W⁺|² - |W⁻|²)`.
   - `L₁(R) = (1 / 3) p₁(R) = (1 / (12 π²)) (|W⁺|² - |W⁻|²)`.
2. **Pointwise Hitchin–Thorpe Inequality & Equality (`hitchin_thorpe_pointwise`):**
   For every Einstein 4D curvature tensor (`Ric₀ = 0`), `2 e₄(R) ≥ 3 |L₁(R)|`, with exact equality
   iff `R_sc = 0` and (`W⁺ = 0` or `W⁻ = 0`) (Ricci-flat half-flat / hyperkähler). Includes an
   explicit non-Einstein counterexample violating `2 e₄ ≥ 3 |L₁|`.
3. **Integrated Measure-Theoretic Hitchin–Thorpe Inequality (`hitchin_thorpe_einstein_inequality`):**
   For any measure space `(M, μ)` and integrable Einstein curvature field `R : M → AlgRiemann4D`,
   `3 |∫ L₁| ≤ 2 ∫ e₄`, with exact a.e. equality iff `(∀ᵐ x, R_sc = 0 ∧ W⁻ = 0)` or
   `(∀ᵐ x, R_sc = 0 ∧ W⁺ = 0)`.
4. **Topological Obstructions (`hitchin_thorpe_topological_obstructions`):**
   - `K3` (`χ = 24`, `σ = latticeSignature k3Form = -16`) saturates `2 χ = 3 |σ| = 48`, forcing
     any integrable Einstein curvature field with those integrals to satisfy `R_sc = 0 ∧ W⁺ = 0` a.e.
   - At `k = 4`, `(χ, σ) = (6, 4)` (`#_4 ℂℙ²`) hits the exact boundary equality `2 χ = 3 |σ| = 12`,
     forcing `R_sc = 0 ∧ W⁻ = 0` a.e. (the Lean theorem covers only the equality case; Hitchin's
     further topological argument ruling out `#_4 ℂℙ²` is not formalized here).
   - For every `k ≥ 5`, `(χ, σ) = (k + 2, k)` (`#_k ℂℙ²`) strictly violates `2 χ ≥ 3 |σ|`, so no
     integrable Einstein curvature field with Euler and signature integrals `(k + 2, k)` exists.
-/

noncomputable section

namespace EverythingIsALie.Topology.Curvature4D

open EverythingIsALie.Gauge.BPSTInstanton4D EverythingIsALie.Topology.VanDerBlij
open MeasureTheory Real Matrix
open scoped BigOperators Matrix

/-! ## Section 1: 4D Gauss–Bonnet–Chern Euler and Hirzebruch Pontryagin Densities -/

/-- 4D Gauss–Bonnet–Chern Euler density
`e₄(R) = (1 / (32 π²)) (|R|² - 4 |Ric|² + R_sc²)`. -/
def eulerDensity4D (R : AlgRiemann4D) : ℝ :=
  (1 / (32 * Real.pi ^ 2)) * (riemannNormSq R - 4 * ricciNormSq R + (scalarCurv R) ^ 2)

/-- 4D first Pontryagin Chern–Weil density
`p₁(R) = (1 / (32 π²)) ∑_{i,j,k,l,p,q} ε_{klpq} R_{ijkl} R_{ijpq}`
(matching `-(1 / (8 π²)) tr(Ω ∧ Ω)` in an oriented orthonormal frame). -/
def pontryagin1Density4D (R : AlgRiemann4D) : ℝ :=
  (1 / (32 * Real.pi ^ 2)) *
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
      eps4 k l p q * R.val i j k l * R.val i j p q

/-- 4D Hirzebruch signature density `L₁(R) = (1 / 3) p₁(R)`. -/
def signatureDensity4D (R : AlgRiemann4D) : ℝ :=
  (1 / 3 : ℝ) * pontryagin1Density4D R

/-- **4D Euler Density Block Identity:**
`e₄(R) = (1 / (8 π²)) (|W⁺|² + |W⁻|² - (1/2) |Ric₀|² + R_sc² / 24)`. -/
theorem eulerDensity4D_eq_decomp (R : AlgRiemann4D) :
    eulerDensity4D R =
      (1 / (8 * Real.pi ^ 2)) *
        (weylPlusNormSq R + weylMinusNormSq R - (1 / 2 : ℝ) * ricci0NormSq R +
          (scalarCurv R) ^ 2 / 24) := by
  unfold eulerDensity4D
  rw [riemannNormSq_eq_decomp R, ricciNormSq_eq R]
  field_simp [Real.pi_ne_zero]; ring

/-- Right-column Hodge-star weighting of a `6 × 6` bivector matrix: `(M⋆)_{pq} = M_{pq} · sgn(q)`. -/
private def rightStarMatrix (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun p q => M p q * bivSign q

private lemma eps4_right_mkBivectorTensor (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (i j k l : Fin 4) :
    ∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q * mkBivectorTensor M i j p q =
      2 * mkBivectorTensor (rightStarMatrix M) i j k l := by
  have h1 :
      ∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q * mkBivectorTensor M i j p q =
        2 * ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
          M r s * bivBasis r i j * (∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q * bivBasis s p q) := by
    have hpt : ∀ p q : Fin 4, eps4 k l p q * mkBivectorTensor M i j p q =
        2 * ∑ rs : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
          M rs.1 rs.2 * bivBasis rs.1 i j * (eps4 k l p q * bivBasis rs.2 p q) := fun p q => by
      simp only [mkBivectorTensor, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpt, ← Finset.mul_sum]; congr 1
    calc ∑ p : Fin 4, ∑ q : Fin 4, ∑ rs : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
            M rs.1 rs.2 * bivBasis rs.1 i j * (eps4 k l p q * bivBasis rs.2 p q)
        = ∑ pq : Fin 4 × Fin 4, ∑ rs : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
            M rs.1 rs.2 * bivBasis rs.1 i j * (eps4 k l pq.1 pq.2 * bivBasis rs.2 pq.1 pq.2) := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ rs : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3), ∑ pq : Fin 4 × Fin 4,
            M rs.1 rs.2 * bivBasis rs.1 i j * (eps4 k l pq.1 pq.2 * bivBasis rs.2 pq.1 pq.2) :=
            Finset.sum_comm
      _ = _ := by
            simp only [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              simp only [Finset.mul_sum]
  rw [h1]; simp_rw [eps4_contract_bivBasis]
  simp only [mkBivectorTensor, rightStarMatrix, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exact Levi-Civita quadratic contraction:
`∑_{i,j,k,l,p,q} ε_{klpq} R_{ijkl} R_{ijpq} = 8 (|W⁺|² - |W⁻|²)`. -/
theorem pontryagin1_sum_eq_decomp (R : AlgRiemann4D) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
      eps4 k l p q * R.val i j k l * R.val i j p q =
      8 * (weylPlusNormSq R - weylMinusNormSq R) := by
  have hinner :
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, eps4 k l p q * R.val i j k l * R.val i j p q =
        2 * ∑ i, ∑ j, ∑ k, ∑ l,
          mkBivectorTensor (bivectorMatrix R) i j k l *
            mkBivectorTensor (rightStarMatrix (bivectorMatrix R)) i j k l := by
    have hpt : ∀ i j k l : Fin 4,
        ∑ p, ∑ q, eps4 k l p q * R.val i j k l * R.val i j p q =
          2 * (mkBivectorTensor (bivectorMatrix R) i j k l *
            mkBivectorTensor (rightStarMatrix (bivectorMatrix R)) i j k l) := fun i j k l => by
      have hR : ∑ p, ∑ q, eps4 k l p q * R.val i j k l * R.val i j p q =
          R.val i j k l * ∑ p, ∑ q, eps4 k l p q * R.val i j p q := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hR]; simp_rw [riemann_eq_mkBivectorTensor R, eps4_right_mkBivectorTensor]; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hinner, mkBivectorTensor_inner]
  have hblocks :
      ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
        bivectorMatrix R r s * rightStarMatrix (bivectorMatrix R) r s =
      matNormSq (blockA R) - matNormSq (blockC R) := by
    simp only [Fintype.sum_sum_type, rightStarMatrix, Matrix.of_apply, bivSign, bivectorMatrix,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, matNormSq, sq, mul_one, mul_neg,
      Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hBT : ∑ a : Fin 3, ∑ b : Fin 3, blockB R b a * blockB R b a =
        ∑ a : Fin 3, ∑ b : Fin 3, blockB R a b * blockB R a b := Finset.sum_comm
    rw [hBT]; ring
  rw [hblocks]
  have hA : matNormSq (blockA R) = weylPlusNormSq R + 3 * (scalarBlock R) ^ 2 := by
    rw [blockA_eq_weylPlus_add, block_norm_decomp _ _ (weylPlus_trace R)]; rfl
  have hC : matNormSq (blockC R) = weylMinusNormSq R + 3 * (scalarBlock R) ^ 2 := by
    rw [blockC_eq_weylMinus_add, block_norm_decomp _ _ (weylMinus_trace R)]; rfl
  rw [hA, hC]; ring

/-- **4D Pontryagin Density Block Identity:**
`p₁(R) = (1 / (4 π²)) (|W⁺|² - |W⁻|²)`. -/
theorem pontryagin1Density4D_eq_decomp (R : AlgRiemann4D) :
    pontryagin1Density4D R =
      (1 / (4 * Real.pi ^ 2)) * (weylPlusNormSq R - weylMinusNormSq R) := by
  unfold pontryagin1Density4D
  rw [pontryagin1_sum_eq_decomp R]
  field_simp [Real.pi_ne_zero]; ring

/-- **4D Hirzebruch Signature Density Block Identity:**
`(1 / 3) p₁(R) = (1 / (12 π²)) (|W⁺|² - |W⁻|²)`. -/
theorem signatureDensity4D_eq_decomp (R : AlgRiemann4D) :
    signatureDensity4D R =
      (1 / (12 * Real.pi ^ 2)) * (weylPlusNormSq R - weylMinusNormSq R) := by
  unfold signatureDensity4D
  rw [pontryagin1Density4D_eq_decomp R]
  field_simp [Real.pi_ne_zero]; ring

/-! ## Section 2: Pointwise Hitchin–Thorpe Inequality, Equality, and Non-Einstein Counterexample -/

theorem two_euler_sub_three_sig (R : AlgRiemann4D) :
    2 * eulerDensity4D R - 3 * signatureDensity4D R =
      (1 / (4 * Real.pi ^ 2)) *
        (2 * weylMinusNormSq R - (1 / 2 : ℝ) * ricci0NormSq R + (scalarCurv R) ^ 2 / 24) := by
  rw [eulerDensity4D_eq_decomp R, signatureDensity4D_eq_decomp R]
  field_simp [Real.pi_ne_zero]; ring

theorem two_euler_add_three_sig (R : AlgRiemann4D) :
    2 * eulerDensity4D R + 3 * signatureDensity4D R =
      (1 / (4 * Real.pi ^ 2)) *
        (2 * weylPlusNormSq R - (1 / 2 : ℝ) * ricci0NormSq R + (scalarCurv R) ^ 2 / 24) := by
  rw [eulerDensity4D_eq_decomp R, signatureDensity4D_eq_decomp R]
  field_simp [Real.pi_ne_zero]; ring

/-- **Pointwise Hitchin–Thorpe Inequality:** For every 4D Einstein algebraic curvature tensor
(`Ric₀ = 0`), `2 e₄(R) - 3 |L₁(R)| ≥ 0`. -/
theorem hitchin_thorpe_pointwise {R : AlgRiemann4D} (hE : IsEinstein R) :
    0 ≤ 2 * eulerDensity4D R - 3 * |signatureDensity4D R| := by
  have hR0 : ricci0NormSq R = 0 := (isEinstein_iff_ricci0NormSq_eq_zero R).mp hE
  have hpi : 0 < 1 / (4 * Real.pi ^ 2) := by positivity
  have hsub : 0 ≤ 2 * eulerDensity4D R - 3 * signatureDensity4D R := by
    rw [two_euler_sub_three_sig, hR0]
    have hwm : 0 ≤ weylMinusNormSq R := matNormSq_nonneg _
    exact mul_nonneg hpi.le (by linarith [hwm, sq_nonneg (scalarCurv R)])
  have hadd : 0 ≤ 2 * eulerDensity4D R + 3 * signatureDensity4D R := by
    rw [two_euler_add_three_sig, hR0]
    have hwp : 0 ≤ weylPlusNormSq R := matNormSq_nonneg _
    exact mul_nonneg hpi.le (by linarith [hwp, sq_nonneg (scalarCurv R)])
  rcases le_or_gt 0 (signatureDensity4D R) with h | h
  · rw [abs_of_nonneg h]; exact hsub
  · rw [abs_of_neg h]; linarith

private lemma two_euler_sub_three_sig_eq_zero_iff {R : AlgRiemann4D} (hE : IsEinstein R) :
    2 * eulerDensity4D R - 3 * signatureDensity4D R = 0 ↔
      scalarCurv R = 0 ∧ weylMinus R = 0 := by
  have hR0 : ricci0NormSq R = 0 := (isEinstein_iff_ricci0NormSq_eq_zero R).mp hE
  have hpi : (1 / (4 * Real.pi ^ 2)) ≠ 0 := by positivity
  rw [two_euler_sub_three_sig, hR0, mul_eq_zero]
  simp only [hpi, false_or]
  have hwm : 0 ≤ weylMinusNormSq R := matNormSq_nonneg _
  have hsc : 0 ≤ (scalarCurv R) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have h1 : weylMinusNormSq R = 0 := by linarith
    have h2 : (scalarCurv R) ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp h2, (matNormSq_eq_zero_iff _).mp h1⟩
  · rintro ⟨h1, h2⟩
    have hwm0 : weylMinusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr h2
    rw [h1, hwm0]; norm_num

private lemma two_euler_add_three_sig_eq_zero_iff {R : AlgRiemann4D} (hE : IsEinstein R) :
    2 * eulerDensity4D R + 3 * signatureDensity4D R = 0 ↔
      scalarCurv R = 0 ∧ weylPlus R = 0 := by
  have hR0 : ricci0NormSq R = 0 := (isEinstein_iff_ricci0NormSq_eq_zero R).mp hE
  have hpi : (1 / (4 * Real.pi ^ 2)) ≠ 0 := by positivity
  rw [two_euler_add_three_sig, hR0, mul_eq_zero]
  simp only [hpi, false_or]
  have hwp : 0 ≤ weylPlusNormSq R := matNormSq_nonneg _
  have hsc : 0 ≤ (scalarCurv R) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have h1 : weylPlusNormSq R = 0 := by linarith
    have h2 : (scalarCurv R) ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp h2, (matNormSq_eq_zero_iff _).mp h1⟩
  · rintro ⟨h1, h2⟩
    have hwp0 : weylPlusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr h2
    rw [h1, hwp0]; norm_num

/-- **Pointwise Hitchin–Thorpe Equality Characterization:** For any Einstein 4D curvature tensor,
`2 e₄(R) = 3 |L₁(R)|` iff `R_sc = 0` and (`W⁺ = 0` or `W⁻ = 0`) (Ricci-flat half-flat). -/
theorem hitchin_thorpe_pointwise_eq_iff {R : AlgRiemann4D} (hE : IsEinstein R) :
    2 * eulerDensity4D R = 3 * |signatureDensity4D R| ↔
      scalarCurv R = 0 ∧ (weylPlus R = 0 ∨ weylMinus R = 0) := by
  constructor
  · intro heq
    rcases le_or_gt 0 (signatureDensity4D R) with h | h
    · rw [abs_of_nonneg h] at heq
      have ⟨hsc, hwm⟩ := (two_euler_sub_three_sig_eq_zero_iff hE).mp (by linarith)
      exact ⟨hsc, Or.inr hwm⟩
    · rw [abs_of_neg h] at heq
      have ⟨hsc, hwp⟩ := (two_euler_add_three_sig_eq_zero_iff hE).mp (by linarith)
      exact ⟨hsc, Or.inl hwp⟩
  · rintro ⟨hsc, hwp | hwm⟩
    · have hwp0 : weylPlusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hwp
      have hsig : signatureDensity4D R ≤ 0 := by
        rw [signatureDensity4D_eq_decomp, hwp0, zero_sub, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (matNormSq_nonneg _))
      rw [abs_of_nonpos hsig]
      have h0 := (two_euler_add_three_sig_eq_zero_iff hE).mpr ⟨hsc, hwp⟩
      linarith
    · have hwm0 : weylMinusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hwm
      have hsig : 0 ≤ signatureDensity4D R := by
        rw [signatureDensity4D_eq_decomp, hwm0, sub_zero]
        exact mul_nonneg (by positivity) (matNormSq_nonneg _)
      rw [abs_of_nonneg hsig]
      have h0 := (two_euler_sub_three_sig_eq_zero_iff hE).mpr ⟨hsc, hwm⟩
      linarith

/-- **Sanity Check (Counterexample without Einstein Hypothesis):** A pure traceless-Ricci 4D
curvature tensor (`W⁺ = W⁻ = 0`, `R_sc = 0`, `B = I₃`) satisfies all `AlgRiemann4D` axioms,
is non-Einstein, and strictly violates `2 e₄ ≥ 3 |L₁|` (`e₄ = -3 / (4 π²) < 0`, `L₁ = 0`). -/
theorem hitchin_thorpe_nonEinstein_counterexample :
    ∃ R : AlgRiemann4D,
      ¬ IsEinstein R ∧
      eulerDensity4D R = -3 / (4 * Real.pi ^ 2) ∧
      signatureDensity4D R = 0 ∧
      2 * eulerDensity4D R < 3 * |signatureDensity4D R| := by
  have h0S : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by simp [Matrix.IsSymm]
  have h0T : Matrix.trace (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp
  let R := mkFromBlocks 0 0 1 0 h0S h0T h0S h0T
  have ⟨hWp, hWm, hB, hsc⟩ := blocks_mkFromBlocks 0 0 1 0 h0S h0T h0S h0T
  have hB1 : blockBNormSq R = 3 := by
    rw [blockBNormSq, hB]; simp [matNormSq, Fin.sum_univ_three]; norm_num
  have hR0 : ricci0NormSq R = 12 := by linarith [ricci0NormSq_eq_four_blockBNormSq R, hB1]
  have hnotE : ¬ IsEinstein R := by
    rw [isEinstein_iff_ricci0NormSq_eq_zero, hR0]; norm_num
  have hWp0 : weylPlusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hWp
  have hWm0 : weylMinusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hWm
  have he : eulerDensity4D R = -3 / (4 * Real.pi ^ 2) := by
    rw [eulerDensity4D_eq_decomp, hWp0, hWm0, hR0, hsc]; field_simp [Real.pi_ne_zero]; ring
  have hs : signatureDensity4D R = 0 := by
    rw [signatureDensity4D_eq_decomp, hWp0, hWm0]; ring
  refine ⟨R, hnotE, he, hs, ?_⟩
  rw [he, hs, abs_zero, mul_zero]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have : 2 * (-3 / (4 * Real.pi ^ 2)) = -3 / (2 * Real.pi ^ 2) := by ring
  rw [this]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-! ## Section 3: Integrated Measure-Theoretic Hitchin–Thorpe Inequality & Rigidity -/

/-- **Integrated Hitchin–Thorpe Inequality:** For any measure space `(M, μ)` and integrable
everywhere-Einstein curvature field `R : M → AlgRiemann4D`,
`3 |∫ L₁(R) ∂μ| ≤ 2 ∫ e₄(R) ∂μ`. -/
theorem hitchin_thorpe_einstein_inequality {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (R : M → AlgRiemann4D) (hE : ∀ x, IsEinstein (R x))
    (he : Integrable (fun x => eulerDensity4D (R x)) μ)
    (hs : Integrable (fun x => signatureDensity4D (R x)) μ) :
    3 * |∫ x, signatureDensity4D (R x) ∂μ| ≤ 2 * ∫ x, eulerDensity4D (R x) ∂μ := by
  have hle1 : 3 * (∫ x, signatureDensity4D (R x) ∂μ) ≤ 2 * ∫ x, eulerDensity4D (R x) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hs.const_mul 3) (he.const_mul 2) fun x => ?_
    nlinarith [hitchin_thorpe_pointwise (hE x), le_abs_self (signatureDensity4D (R x))]
  have hle2 : -(3 * (∫ x, signatureDensity4D (R x) ∂μ)) ≤ 2 * ∫ x, eulerDensity4D (R x) ∂μ := by
    have hneg : -(3 * (∫ x, signatureDensity4D (R x) ∂μ)) =
        ∫ x, -(3 * signatureDensity4D (R x)) ∂μ := by rw [integral_neg, integral_const_mul]
    rw [hneg, ← integral_const_mul]
    refine integral_mono (hs.const_mul 3).neg (he.const_mul 2) fun x => ?_
    nlinarith [hitchin_thorpe_pointwise (hE x), neg_le_abs (signatureDensity4D (R x))]
  rcases le_or_gt 0 (∫ x, signatureDensity4D (R x) ∂μ) with h | h
  · rw [abs_of_nonneg h]; exact hle1
  · rw [abs_of_neg h]; linarith

/-- **Integrated Hitchin–Thorpe Equality / Rigidity Characterization:**
An integrable Einstein curvature field saturates `2 ∫ e₄ = 3 |∫ L₁|` iff it is almost everywhere
Ricci-flat and self-dual (`R_sc = 0 ∧ W⁻ = 0`) OR almost everywhere Ricci-flat and anti-self-dual
(`R_sc = 0 ∧ W⁺ = 0`). -/
theorem hitchin_thorpe_einstein_eq_iff {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (R : M → AlgRiemann4D) (hE : ∀ x, IsEinstein (R x))
    (he : Integrable (fun x => eulerDensity4D (R x)) μ)
    (hs : Integrable (fun x => signatureDensity4D (R x)) μ) :
    2 * (∫ x, eulerDensity4D (R x) ∂μ) = 3 * |∫ x, signatureDensity4D (R x) ∂μ| ↔
      (∀ᵐ x ∂μ, scalarCurv (R x) = 0 ∧ weylMinus (R x) = 0) ∨
      (∀ᵐ x ∂μ, scalarCurv (R x) = 0 ∧ weylPlus (R x) = 0) := by
  have hnonneg_sub : ∀ x, 0 ≤ 2 * eulerDensity4D (R x) - 3 * signatureDensity4D (R x) := fun x => by
    nlinarith [hitchin_thorpe_pointwise (hE x), le_abs_self (signatureDensity4D (R x))]
  have hnonneg_add : ∀ x, 0 ≤ 2 * eulerDensity4D (R x) + 3 * signatureDensity4D (R x) := fun x => by
    nlinarith [hitchin_thorpe_pointwise (hE x), neg_le_abs (signatureDensity4D (R x))]
  constructor
  · intro heq
    rcases le_or_gt 0 (∫ x, signatureDensity4D (R x) ∂μ) with h | h
    · left
      rw [abs_of_nonneg h] at heq
      have hint0 : ∫ x, (2 * eulerDensity4D (R x) - 3 * signatureDensity4D (R x)) ∂μ = 0 := by
        rw [integral_sub (he.const_mul 2) (hs.const_mul 3), integral_const_mul, integral_const_mul]
        linarith
      have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg_sub)
        ((he.const_mul 2).sub (hs.const_mul 3))).mp hint0
      exact hae.mono fun x hx => (two_euler_sub_three_sig_eq_zero_iff (hE x)).mp hx
    · right
      rw [abs_of_neg h] at heq
      have hint0 : ∫ x, (2 * eulerDensity4D (R x) + 3 * signatureDensity4D (R x)) ∂μ = 0 := by
        rw [integral_add (he.const_mul 2) (hs.const_mul 3), integral_const_mul, integral_const_mul]
        linarith
      have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg_add)
        ((he.const_mul 2).add (hs.const_mul 3))).mp hint0
      exact hae.mono fun x hx => (two_euler_add_three_sig_eq_zero_iff (hE x)).mp hx
  · rintro (hae | hae)
    · have hs_nonneg : 0 ≤ᵐ[μ] fun x => signatureDensity4D (R x) := hae.mono fun x ⟨_, hwm⟩ => by
        dsimp only [Pi.zero_apply]
        rw [signatureDensity4D_eq_decomp, weylMinusNormSq, (matNormSq_eq_zero_iff _).mpr hwm, sub_zero]
        exact mul_nonneg (by positivity) (matNormSq_nonneg _)
      have hs_int : 0 ≤ ∫ x, signatureDensity4D (R x) ∂μ := integral_nonneg_of_ae hs_nonneg
      have hdiff0 : (fun x => 2 * eulerDensity4D (R x) - 3 * signatureDensity4D (R x)) =ᵐ[μ] 0 :=
        hae.mono fun x hx => (two_euler_sub_three_sig_eq_zero_iff (hE x)).mpr hx
      have hint0 : ∫ x, (2 * eulerDensity4D (R x) - 3 * signatureDensity4D (R x)) ∂μ = 0 := by
        rw [integral_congr_ae hdiff0]; simp [integral_zero]
      rw [integral_sub (he.const_mul 2) (hs.const_mul 3), integral_const_mul, integral_const_mul] at hint0
      rw [abs_of_nonneg hs_int]; linarith
    · have hs_nonpos : (fun x => signatureDensity4D (R x)) ≤ᵐ[μ] 0 := hae.mono fun x ⟨_, hwp⟩ => by
        dsimp only [Pi.zero_apply]
        rw [signatureDensity4D_eq_decomp, weylPlusNormSq, (matNormSq_eq_zero_iff _).mpr hwp, zero_sub, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (matNormSq_nonneg _))
      have hs_int : ∫ x, signatureDensity4D (R x) ∂μ ≤ 0 := integral_nonpos_of_ae hs_nonpos
      have hsum0 : (fun x => 2 * eulerDensity4D (R x) + 3 * signatureDensity4D (R x)) =ᵐ[μ] 0 :=
        hae.mono fun x hx => (two_euler_add_three_sig_eq_zero_iff (hE x)).mpr hx
      have hint0 : ∫ x, (2 * eulerDensity4D (R x) + 3 * signatureDensity4D (R x)) ∂μ = 0 := by
        rw [integral_congr_ae hsum0]; simp [integral_zero]
      rw [integral_add (he.const_mul 2) (hs.const_mul 3), integral_const_mul, integral_const_mul] at hint0
      rw [abs_of_nonpos hs_int]; linarith

/-! ## Section 4: Topological Obstructions (`K3` Rigidity and `#_k ℂℙ²` Obstructions) -/

/-- **Hitchin–Thorpe Topological Obstructions:**
1. **`K3` Saturation (`χ = 24`, `σ = latticeSignature k3Form = -16`):** `2 χ = 3 |σ| = 48`,
   forcing any integrable Einstein curvature field with `K3` topological integrals to be almost
   everywhere Ricci-flat and anti-self-dual (`R_sc = 0 ∧ W⁺ = 0`).
2. **Boundary Case `#_4 ℂℙ²` (`χ = 6`, `σ = 4`):** `2 χ = 3 |σ| = 12`, forcing any integrable
   Einstein curvature field with `(χ, σ) = (6, 4)` to be almost everywhere Ricci-flat and
   self-dual (`R_sc = 0 ∧ W⁻ = 0`).
3. **Strict Nonexistence on `#_k ℂℙ²` (`k ≥ 5`):** Since `χ(#_k ℂℙ²) = k + 2` and `σ(#_k ℂℙ²) = k`,
   every `k ≥ 5` strictly violates `2 χ ≥ 3 |σ|` (`2(k + 2) < 3k`), so no integrable Einstein
   curvature field on any measure space can realize `(χ, σ) = (k + 2, k)`. -/
theorem hitchin_thorpe_topological_obstructions :
    (2 * (24 : ℤ) = 3 * |latticeSignature k3Form| ∧ 2 * (24 : ℤ) = 48) ∧
    (∀ {M : Type*} [MeasurableSpace M] {μ : Measure M} (R : M → AlgRiemann4D),
      (∀ x, IsEinstein (R x)) →
      Integrable (fun x => eulerDensity4D (R x)) μ →
      Integrable (fun x => signatureDensity4D (R x)) μ →
      (∫ x, eulerDensity4D (R x) ∂μ) = 24 →
      (∫ x, signatureDensity4D (R x) ∂μ) = (latticeSignature k3Form : ℝ) →
      ∀ᵐ x ∂μ, scalarCurv (R x) = 0 ∧ weylPlus (R x) = 0) ∧
    (2 * ((4 : ℤ) + 2) = 3 * |(4 : ℤ)| ∧
      ∀ {M : Type*} [MeasurableSpace M] {μ : Measure M} (R : M → AlgRiemann4D),
        (∀ x, IsEinstein (R x)) →
        Integrable (fun x => eulerDensity4D (R x)) μ →
        Integrable (fun x => signatureDensity4D (R x)) μ →
        (∫ x, eulerDensity4D (R x) ∂μ) = 6 →
        (∫ x, signatureDensity4D (R x) ∂μ) = 4 →
        ∀ᵐ x ∂μ, scalarCurv (R x) = 0 ∧ weylMinus (R x) = 0) ∧
    (∀ k : ℕ, 5 ≤ k → 2 * ((k : ℤ) + 2) < 3 * |(k : ℤ)|) ∧
    (∀ (k : ℕ), 5 ≤ k → ∀ {M : Type*} [MeasurableSpace M] {μ : Measure M}
      (R : M → AlgRiemann4D),
      (∀ x, IsEinstein (R x)) →
      Integrable (fun x => eulerDensity4D (R x)) μ →
      Integrable (fun x => signatureDensity4D (R x)) μ →
      (∫ x, eulerDensity4D (R x) ∂μ) = (k : ℝ) + 2 →
      (∫ x, signatureDensity4D (R x) ∂μ) = (k : ℝ) →
      False) := by
  refine ⟨⟨by rw [k3Form_signature]; norm_num, by norm_num⟩, ?_, ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro M _ μ R hE he hs hchi hsig
    rw [k3Form_signature] at hsig
    have heq : 2 * (∫ x, eulerDensity4D (R x) ∂μ) = 3 * |∫ x, signatureDensity4D (R x) ∂μ| := by
      rw [hchi, hsig]; norm_num
    rcases (hitchin_thorpe_einstein_eq_iff R hE he hs).mp heq with hsd | hasd
    · exfalso
      have hs_nonneg : 0 ≤ᵐ[μ] fun x => signatureDensity4D (R x) := hsd.mono fun x ⟨_, hwm⟩ => by
        dsimp only [Pi.zero_apply]
        rw [signatureDensity4D_eq_decomp, weylMinusNormSq, (matNormSq_eq_zero_iff _).mpr hwm, sub_zero]
        exact mul_nonneg (by positivity) (matNormSq_nonneg _)
      have hge := integral_nonneg_of_ae hs_nonneg
      rw [hsig] at hge; norm_num at hge
    · exact hasd
  · intro M _ μ R hE he hs hchi hsig
    have heq : 2 * (∫ x, eulerDensity4D (R x) ∂μ) = 3 * |∫ x, signatureDensity4D (R x) ∂μ| := by
      rw [hchi, hsig]; norm_num
    rcases (hitchin_thorpe_einstein_eq_iff R hE he hs).mp heq with hsd | hasd
    · exact hsd
    · exfalso
      have hs_nonpos : (fun x => signatureDensity4D (R x)) ≤ᵐ[μ] 0 := hasd.mono fun x ⟨_, hwp⟩ => by
        dsimp only [Pi.zero_apply]
        rw [signatureDensity4D_eq_decomp, weylPlusNormSq, (matNormSq_eq_zero_iff _).mpr hwp, zero_sub, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (matNormSq_nonneg _))
      have hle := integral_nonpos_of_ae hs_nonpos
      rw [hsig] at hle; norm_num at hle
  · intro k hk
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    rw [abs_of_nonneg hk0]; omega
  · intro k hk M _ μ R hE he hs hchi hsig
    have hineq := hitchin_thorpe_einstein_inequality R hE he hs
    rw [hchi, hsig, abs_of_nonneg (Nat.cast_nonneg k)] at hineq
    have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

end EverythingIsALie.Topology.Curvature4D
