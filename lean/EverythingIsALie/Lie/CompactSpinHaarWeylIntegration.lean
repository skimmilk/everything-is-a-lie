/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactSpinSpinorReps

/-!
# All-Rank Compact `Spin(n)` Spinor Haar-Measure Schur Orthogonality and Concrete Benchmarks

Builds on `CompactSpinHaarMeasure` and `CompactSpinSpinorReps` to prove unconditional
Haar-measure Schur orthonormality for genuine spinor representations in all ranks, together
with concrete physical benchmarks for `Spin(7)`, `Spin(8)` triality, and `Spin(10)` GUTs:

1. Exact determinant Weyl-alternant bridge `soOddWeylDenom * χ_S = spWeylAlt ρ` and all-rank
   (`k ≥ 1`) `Spin(2k + 1)` spinor Haar orthonormality `∫ |χ_S|² dμ = 1` plus spinor-vs-tensor
   orthogonality.
2. Exact determinant Weyl-alternant bridge `soEvenWeylDenom * χ_{S±} = soEvenAlt (2k - 1, …, ±1) (θ / 2)`,
   half-integer `D_k` alternant orthogonality, all-rank (`k ≥ 2`) `Spin(2k)` chiral half-spinor
   Haar Schur orthonormality (`⟨S⁺, S⁺⟩ = ⟨S⁻, S⁻⟩ = 1`, `⟨S⁺, S⁻⟩ = 0`), and the all-rank
   spinor-vector Pieri Haar invariant `∫ χ_{S⁺} · Tr(π(g)) · star(χ_{S⁻}) dμ = 1`.
3. Concrete Haar-orthonormality benchmarks for `Spin(7)` (`1, 7, 8`), `Spin(8)` (triality
   `8_v, 8_s, 8_c` and cubic invariant `⟨8_s ⊗ 8_v, 8_c⟩ = 1`), and `Spin(10)` (`10, 16, 16̄`
   and GUT Yukawa invariant `⟨16 ⊗ 16, 10⟩ = 1`), bundled in the master summary theorem.
-/

namespace EverythingIsALie.Lie.CompactSpinHaar

open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory TopologicalSpace
open CompactSpin (CompactSpin spinCoverHom spinNegOne)

noncomputable section

/-! ### 1. All-Rank `Spin(2k + 1)` Spinor Alternant Bridge and Haar Orthonormality -/

private lemma det_lowerTri_unit {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (hlow : ∀ i j : Fin k, i < j → M i j = 0) : M.det = ∏ i : Fin k, M i i := by
  rw [← Matrix.det_transpose]
  have hbt : Mᵀ.BlockTriangular id := fun i j hij => by simp only [Matrix.transpose_apply, id_eq] at hij ⊢; exact hlow j i hij
  rw [Matrix.BlockTriangular.det hbt, Finset.image_id]
  exact Finset.prod_congr rfl fun i _ => by let _ : Unique {a : Fin k // id a = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, ha⟩ => Subtype.ext ha⟩; rw [Matrix.det_unique]; rfl

private lemma spinOdd_weylDenom_mul_spinorChar (k : ℕ) (θ : Fin k → ℝ) :
    soOddWeylDenom k θ * spinOddSpinorChar k (spinOddTorus k θ) = spWeylAlt k (spRhoWeight k) θ := by
  rw [soOddWeylDenom, soOddWeylAlt, spAlt_eq_det, spWeylAlt, spAlt_eq_det, spinOddSpinorChar_torus]
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r c => if r = c then 1 else if r.1 = c.1 + 1 then 1 else 0
  have hU_det : U.det = 1 := by
    rw [det_lowerTri_unit U fun i j hij => by
      simp only [U, Matrix.of_apply, if_neg (Fin.ne_of_lt hij)]; exact if_neg (by have : i.1 < j.1 := hij; omega)]
    exact Finset.prod_eq_one fun i _ => by simp [U]
  have hmat : Matrix.diagonal (fun i : Fin k => eSO 1 (θ i / 2) + eSO (-1) (θ i / 2)) *
      Matrix.of (fun i j : Fin k => eSO (2 * (soOddRhoWeight k j : ℤ) + 1) (θ i / 2) - eSO (-(2 * (soOddRhoWeight k j : ℤ) + 1)) (θ i / 2)) =
      Matrix.of (fun i j : Fin k => eSO (spRhoWeight k j : ℤ) (θ i) - eSO (-(spRhoWeight k j : ℤ)) (θ i)) * U := by
    ext i c; rw [Matrix.diagonal_mul, Matrix.mul_apply]; simp only [Matrix.of_apply, U]
    have hhalf (m : ℤ) : eSO (2 * m) (θ i / 2) = eSO m (θ i) := by unfold eSO; congr 1; push_cast; ring
    have hlhs : (eSO 1 (θ i / 2) + eSO (-1) (θ i / 2)) * (eSO (2 * (soOddRhoWeight k c : ℤ) + 1) (θ i / 2) - eSO (-(2 * (soOddRhoWeight k c : ℤ) + 1)) (θ i / 2)) =
        (eSO ((k - c.1 : ℕ) : ℤ) (θ i) - eSO (-((k - c.1 : ℕ) : ℤ)) (θ i)) + (eSO ((k - 1 - c.1 : ℕ) : ℤ) (θ i) - eSO (-((k - 1 - c.1 : ℕ) : ℤ)) (θ i)) := by
      have hc := c.isLt; simp only [mul_sub, add_mul, eSO_mul, soOddRhoWeight]
      rw [show (1 : ℤ) + (2 * ((k - 1 - c.1 : ℕ) : ℤ) + 1) = 2 * ((k - c.1 : ℕ) : ℤ) by omega,
        show (-1 : ℤ) + (2 * ((k - 1 - c.1 : ℕ) : ℤ) + 1) = 2 * ((k - 1 - c.1 : ℕ) : ℤ) by omega,
        show (1 : ℤ) + -(2 * ((k - 1 - c.1 : ℕ) : ℤ) + 1) = 2 * (-((k - 1 - c.1 : ℕ) : ℤ)) by omega,
        show (-1 : ℤ) + -(2 * ((k - 1 - c.1 : ℕ) : ℤ) + 1) = 2 * (-((k - c.1 : ℕ) : ℤ)) by omega,
        hhalf, hhalf, hhalf, hhalf]; ring
    rw [hlhs]
    by_cases hlt : c.1 + 1 < k
    · let c1 : Fin k := ⟨c.1 + 1, hlt⟩
      have hne : c ≠ c1 := fun h => by have := congrArg Fin.val h; dsimp [c1] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({c, c1} : Finset (Fin k))) fun r _ hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [hr.1, show r.1 ≠ c.1 + 1 from fun h => hr.2 (Fin.ext h)], Finset.sum_pair hne]
      simp only [↓reduceIte, hne.symm, mul_one, spRhoWeight, c1]
      rw [show (k - (c.1 + 1) : ℕ) = k - 1 - c.1 by omega]
    · rw [Finset.sum_eq_single c (fun r _ hrc => by simp [hrc, show r.1 ≠ c.1 + 1 by omega]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [spRhoWeight, show k - 1 - c.1 = 0 by omega]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hU_det, mul_one, mul_comm] at hdet; exact hdet

/-- **All-Rank (`k ≥ 1`) `Spin(2k + 1)` Spinor Haar-Measure Orthonormality:** `∫ |χ_S|² dμ = 1`. -/
theorem compact_spinOdd_spinor_haar_norm_one {k : ℕ} (hk : 1 ≤ k) :
    ∫ g : CompactSpin (2 * k + 1), spinOddSpinorChar k g * star (spinOddSpinorChar k g)
      ∂(compactSpinHaarMeasure (2 * k + 1)) = 1 := by
  rw [compact_spinOdd_haar_weyl_integration_even hk (f := fun g => spinOddSpinorChar k g * star (spinOddSpinorChar k g))
    ((continuous_spinOddSpinorChar k).mul (continuous_star.comp (continuous_spinOddSpinorChar k)))
    (fun g h => by rw [spinOddSpinorChar_conj])
    (fun g => by rw [spinOddSpinorChar_neg_mul hk, star_neg, neg_mul_neg])]
  unfold soOddWeylHaar
  have hrew (θ : Fin k → ℝ) :
      spinOddSpinorChar k (spinOddTorus k θ) * star (spinOddSpinorChar k (spinOddTorus k θ)) * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) =
        spWeylAlt k (spRhoWeight k) θ * star (spWeylAlt k (spRhoWeight k) θ) := by
    rw [show ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = soOddWeylDenom k θ * star (soOddWeylDenom k θ) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← spinOdd_weylDenom_mul_spinorChar k θ, star_mul']; ring
  simp_rw [hrew]
  have hsa : StrictAnti (spRhoWeight k) := fun i j hij => by unfold spRhoWeight; have : i.1 < j.1 := hij; have := j.isLt; omega
  have hpos : ∀ i : Fin k, 1 ≤ spRhoWeight k i := fun i => by unfold spRhoWeight; have := i.isLt; omega
  simpa using sp_weylAlt_orthogonality k (spRhoWeight k) (spRhoWeight k) hsa hpos hsa hpos

/-- **All-Rank (`k ≥ 1`) `Spin(2k + 1)` Spinor-vs-Tensor Haar Orthogonality.** -/
theorem compact_spinOdd_spinor_haar_orth_tensor {k : ℕ} (hk : 1 ≤ k) (lam : Fin k → ℕ) :
    ∫ g : CompactSpin (2 * k + 1), spinOddSpinorChar k g * star (soOddClassChar k lam (spinCoverHom (2 * k + 1) g))
      ∂(compactSpinHaarMeasure (2 * k + 1)) = 0 :=
  spin_haar_orth_odd_even (by omega) _ _ (spinOddSpinorChar_neg_mul hk) fun g => by
    rw [map_mul, CompactSpin.spinCoverHom_spinNegOne, one_mul]

/-! ### 2. All-Rank `Spin(2k)` Chiral Spinor Alternant Bridge, Orthogonality, and Pieri Invariant -/

/-- Half-integer `D_k` spinor weights `u_± = (2k - 1, 2k - 3, …, 3, ±1)`. -/
def spinEvenHalfWeight (k : ℕ) (signPos : Bool) (j : Fin k) : ℤ :=
  if j.1 = k - 1 then (if signPos then 1 else -1) else 2 * ((k - 1 - j.1 : ℕ) : ℤ) + 1

private lemma spinEvenHalfWeight_odd (k : ℕ) (signPos : Bool) (j : Fin k) : Odd (spinEvenHalfWeight k signPos j) := by
  unfold spinEvenHalfWeight; split_ifs <;> [exact ⟨0, by norm_num⟩; exact ⟨-1, by norm_num⟩; exact ⟨((k - 1 - j.1 : ℕ) : ℤ), by ring⟩]

private lemma spinEvenHalfWeight_dom {k : ℕ} (hk : 1 ≤ k) (signPos : Bool) : IsDominantD k (spinEvenHalfWeight k signPos) := by
  intro i j hij; have hlt : i.1 < j.1 := hij; have hjk : j.1 < k := j.isLt
  unfold spinEvenHalfWeight; rw [if_neg (by omega : i.1 ≠ k - 1)]
  by_cases hj : j.1 = k - 1
  · rw [if_pos hj]; cases signPos <;> simp <;> omega
  · rw [if_neg hj, abs_of_nonneg (by omega)]; omega

private lemma spinEven_weylDenom_mul_chiralChar {k : ℕ} (hk : 1 ≤ k) (pos : Bool) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ * spinEvenChiralChar k pos (spinEvenTorus k θ) =
      soEvenAlt k (spinEvenHalfWeight k (pos == decide (Even k))) (fun i => θ i / 2) := by
  have hden2 : 2 * soEvenWeylDenom k θ =
      Matrix.det (Matrix.of fun i j : Fin k => eSO (soEvenRhoWeight k j) (θ i) + eSO (-soEvenRhoWeight k j) (θ i)) := by
    have h2 := two_mul_soEvenAlt_eq_det_add_det k (soEvenRhoWeight k) θ
    have hz : Matrix.det (Matrix.of fun i j : Fin k => eSO (soEvenRhoWeight k j) (θ i) - eSO (-soEvenRhoWeight k j) (θ i)) = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun i => by simp [soEvenRhoWeight]
    rw [soEvenWeylDenom, h2, hz, add_zero]
  have hdet_scale (sgn : ℂ) (hsgn : sgn = 1 ∨ sgn = -1) :
      (∏ i : Fin k, (eSO 1 (θ i / 2) + sgn * eSO (-1) (θ i / 2))) * (2 * soEvenWeylDenom k θ) =
        2 * Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) + sgn * eSO (-spinEvenHalfWeight k true j) (θ i / 2)) := by
    rw [hden2]
    let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r c => if r = c then (if c.1 = k - 1 then 2 else 1) else if r.1 = c.1 + 1 then sgn else 0
    have hU_det : U.det = 2 := by
      rw [det_lowerTri_unit U fun i j hij => by
        simp only [U, Matrix.of_apply, if_neg (Fin.ne_of_lt hij)]; exact if_neg (by have : i.1 < j.1 := hij; omega)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
      have hrest : ∏ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), U i i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [U, show i.1 ≠ k - 1 from fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)]
      rw [hrest, mul_one]; simp [U]
    have hmat : Matrix.diagonal (fun i : Fin k => eSO 1 (θ i / 2) + sgn * eSO (-1) (θ i / 2)) *
        Matrix.of (fun i j : Fin k => eSO (soEvenRhoWeight k j) (θ i) + eSO (-soEvenRhoWeight k j) (θ i)) =
        Matrix.of (fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) + sgn * eSO (-spinEvenHalfWeight k true j) (θ i / 2)) * U := by
      ext i c; rw [Matrix.diagonal_mul, Matrix.mul_apply]; simp only [Matrix.of_apply, U]
      have hhalf (m : ℤ) : eSO m (θ i) = eSO (2 * m) (θ i / 2) := by unfold eSO; congr 1; push_cast; ring
      have hu (j : Fin k) : spinEvenHalfWeight k true j = 2 * ((k - 1 - j.1 : ℕ) : ℤ) + 1 := by
        unfold spinEvenHalfWeight; by_cases h : j.1 = k - 1 <;> simp [h]
      rw [hhalf, hhalf]
      by_cases hlt : c.1 + 1 < k
      · let c1 : Fin k := ⟨c.1 + 1, hlt⟩
        have hne : c ≠ c1 := fun h => by have := congrArg Fin.val h; dsimp [c1] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({c, c1} : Finset (Fin k))) fun r _ hr => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [hr.1, show r.1 ≠ c.1 + 1 from fun h => hr.2 (Fin.ext h)], Finset.sum_pair hne]
        simp only [hne.symm, ↓reduceIte, show c.1 ≠ k - 1 by omega, show c1.1 = c.1 + 1 from rfl, mul_one, hu, soEvenRhoWeight]
        have hc := c.isLt; simp only [mul_add, add_mul, mul_assoc, eSO_mul]
        rw [show (1 : ℤ) + 2 * ((k - 1 - c.1 : ℕ) : ℤ) = 2 * ((k - 1 - c.1 : ℕ) : ℤ) + 1 by omega,
          show (-1 : ℤ) + 2 * -((k - 1 - c.1 : ℕ) : ℤ) = -(2 * ((k - 1 - c.1 : ℕ) : ℤ) + 1) by omega,
          show (1 : ℤ) + 2 * -((k - 1 - c.1 : ℕ) : ℤ) = -(2 * ((k - 1 - (c.1 + 1) : ℕ) : ℤ) + 1) by omega,
          show (-1 : ℤ) + 2 * ((k - 1 - c.1 : ℕ) : ℤ) = 2 * ((k - 1 - (c.1 + 1) : ℕ) : ℤ) + 1 by omega]
        rcases hsgn with rfl | rfl <;> ring
      · have hcl : c.1 = k - 1 := by omega
        rw [Finset.sum_eq_single c (fun r _ hrc => by simp [hrc, show r.1 ≠ c.1 + 1 by omega]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hcl, hu, soEvenRhoWeight, Nat.sub_self, Nat.cast_zero, mul_zero, neg_zero, zero_add]
        simp only [show eSO 0 (θ i / 2) = 1 by simp [eSO]]; ring
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hU_det, mul_comm _ (2 : ℂ)] at hdet; exact hdet
  have hp := hdet_scale 1 (Or.inl rfl)
  have hm := hdet_scale (-1) (Or.inr rfl)
  obtain ⟨hadd, hsub⟩ := spinEvenChiralChar_add_sub_torus k θ
  have hp' : 2 * soEvenWeylDenom k θ * (spinEvenChiralChar k true (spinEvenTorus k θ) + spinEvenChiralChar k false (spinEvenTorus k θ)) =
      2 * Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) + eSO (-spinEvenHalfWeight k true j) (θ i / 2)) := by
    rw [hadd] at *; simpa [mul_comm, mul_assoc, mul_left_comm] using hp
  have hm' : 2 * soEvenWeylDenom k θ * ((-1 : ℂ) ^ k * (spinEvenChiralChar k true (spinEvenTorus k θ) - spinEvenChiralChar k false (spinEvenTorus k θ))) =
      2 * Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) - eSO (-spinEvenHalfWeight k true j) (θ i / 2)) := by
    have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hsub' : ∏ j : Fin k, (eSO 1 (θ j / 2) + -1 * eSO (-1) (θ j / 2)) =
        (-1 : ℂ) ^ k * (spinEvenChiralChar k true (spinEvenTorus k θ) - spinEvenChiralChar k false (spinEvenTorus k θ)) := by
      rw [hsub, ← mul_assoc, hneg1, one_mul]; exact Finset.prod_congr rfl fun j _ => by ring
    have hmat_eq : (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) + (-1 : ℂ) * eSO (-spinEvenHalfWeight k true j) (θ i / 2)) =
        Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) - eSO (-spinEvenHalfWeight k true j) (θ i / 2) := by
      ext i j; simp [sub_eq_add_neg]
    rw [hsub', hmat_eq] at hm; linear_combination hm
  have hpos_det := two_mul_soEvenAlt_eq_det_add_det k (spinEvenHalfWeight k true) (fun i => θ i / 2)
  have hneg_det : 2 * soEvenAlt k (spinEvenHalfWeight k false) (fun i => θ i / 2) =
      Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) + eSO (-spinEvenHalfWeight k true j) (θ i / 2)) -
      Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) - eSO (-spinEvenHalfWeight k true j) (θ i / 2)) := by
    rw [two_mul_soEvenAlt_eq_det_add_det]
    have hcol_plus : Matrix.of (fun i j : Fin k => eSO (spinEvenHalfWeight k false j) (θ i / 2) + eSO (-spinEvenHalfWeight k false j) (θ i / 2)) =
        Matrix.of (fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) + eSO (-spinEvenHalfWeight k true j) (θ i / 2)) := by
      ext i j; simp only [Matrix.of_apply, spinEvenHalfWeight]; by_cases hj : j.1 = k - 1 <;> simp [hj, add_comm]
    have hcol_minus : Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k false j) (θ i / 2) - eSO (-spinEvenHalfWeight k false j) (θ i / 2)) =
        -Matrix.det (Matrix.of fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) - eSO (-spinEvenHalfWeight k true j) (θ i / 2)) := by
      let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun j : Fin k => if j.1 = k - 1 then (-1 : ℂ) else 1)
      have hD : D.det = -1 := by
        rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
        have h1 : ∏ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), (if j.1 = k - 1 then (-1 : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun j hj => if_neg fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        rw [h1, mul_one]; simp
      have hm_eq : Matrix.of (fun i j : Fin k => eSO (spinEvenHalfWeight k false j) (θ i / 2) - eSO (-spinEvenHalfWeight k false j) (θ i / 2)) =
          Matrix.of (fun i j : Fin k => eSO (spinEvenHalfWeight k true j) (θ i / 2) - eSO (-spinEvenHalfWeight k true j) (θ i / 2)) * D := by
        ext i j; rw [Matrix.mul_diagonal]; simp only [Matrix.of_apply, spinEvenHalfWeight]; by_cases hj : j.1 = k - 1 <;> simp [hj]
      rw [hm_eq, Matrix.det_mul, hD]; ring
    rw [hcol_plus, hcol_minus]; ring
  by_cases hev : Even k
  · rw [hev.neg_one_pow, one_mul] at hm'; cases pos <;> simp only [hev, decide_true, Bool.false_beq, Bool.not_true, Bool.true_beq] <;>
      [linear_combination (hp' - hm' - 2 * hneg_det) / 4; linear_combination (hp' + hm' - 2 * hpos_det) / 4]
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow] at hm'; cases pos <;> simp only [hev, decide_false, Bool.false_beq, Bool.not_false, Bool.true_beq] <;>
      [linear_combination (hp' + hm' - 2 * hpos_det) / 4; linear_combination (hp' - hm' - 2 * hneg_det) / 4]

private lemma torusInt_comp_div_two_spin : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ},
    Continuous f → (∀ (θ : Fin k → ℝ) (i : Fin k), f (Function.update θ i (θ i + Real.pi)) = f θ) →
      torusInt k (fun θ => f (fun i => θ i / 2)) = torusInt k f
  | 0, _, _, _ => by simp only [torusInt, torusIntegral]; congr 1; exact Subsingleton.elim _ _
  | k + 1, f, hf, hper => by
    have hfc : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
      continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    have hinner (t : ℝ) : torusInt k (fun v => f (fun i => (Fin.cons t v : Fin (k + 1) → ℝ) i / 2)) = torusInt k (fun v => f (Fin.cons (t / 2) v)) := by
      simp_rw [show ∀ v : Fin k → ℝ, (fun i : Fin (k + 1) => (Fin.cons t v : Fin (k + 1) → ℝ) i / 2) = Fin.cons (t / 2) (fun j => v j / 2) from fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i]
      exact torusInt_comp_div_two_spin k (f := fun v => f (Fin.cons (t / 2) v)) (hf.comp (hfc.comp (continuous_const.prodMk continuous_id))) fun v j => by
        rw [show (Fin.cons (t / 2) (Function.update v j (v j + Real.pi)) : Fin (k + 1) → ℝ) = Function.update (Fin.cons (t / 2) v) j.succ ((Fin.cons (t / 2) v : Fin (k + 1) → ℝ) j.succ + Real.pi) from funext fun i => Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun l => by by_cases h : l = j <;> simp [h]) i, hper]
    let H : ℝ → ℂ := fun u => torusInt k (fun v => f (Fin.cons u v)); have hHc : Continuous H := continuous_torusIntegral k (hf.comp hfc)
    have hHp (u : ℝ) : H (u + Real.pi) = H u := by simp only [H]; congr 1; funext v; rw [show (Fin.cons (u + Real.pi) v : Fin (k + 1) → ℝ) = Function.update (Fin.cons u v) 0 ((Fin.cons u v : Fin (k + 1) → ℝ) 0 + Real.pi) from funext fun i => Fin.cases (by simp) (fun _ => by simp) i, hper]
    have hsub : ∫ t in (0 : ℝ)..(2 * Real.pi), H (t / 2) = (2 : ℂ) * ∫ u in (0 : ℝ)..Real.pi, H u := by
      have h := intervalIntegral.integral_comp_div (f := H) (a := (0 : ℝ)) (b := 2 * Real.pi) (by norm_num : (2 : ℝ) ≠ 0)
      rw [zero_div, show (2 * Real.pi : ℝ) / 2 = Real.pi by ring, Complex.real_smul] at h; exact_mod_cast h
    have hshift : ∫ u in Real.pi..(2 * Real.pi), H u = ∫ u in (0 : ℝ)..Real.pi, H u := by
      have h := (intervalIntegral.integral_comp_add_right H Real.pi (a := (0 : ℝ)) (b := Real.pi)).symm
      rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h; simpa [hHp] using h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hHc.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi) (hHc.intervalIntegrable (μ := MeasureTheory.volume) Real.pi (2 * Real.pi))
    simp only [torusInt, torusIntegral]; change ∫ t in (0 : ℝ)..(2 * Real.pi), torusInt k _ = ∫ t in (0 : ℝ)..(2 * Real.pi), H t
    simp_rw [hinner]; change ∫ t in (0 : ℝ)..(2 * Real.pi), H (t / 2) = _; rw [hsub, ← hsplit, hshift]; ring

/-- Exact half-integer `D_k` Weyl alternant orthogonality for all-odd strictly dominant weights. -/
private lemma soEven_halfInt_weylAlt_orthogonality {k : ℕ} (hk : 1 ≤ k) (u₁ u₂ : Fin k → ℤ)
    (hd₁ : IsDominantD k u₁) (hd₂ : IsDominantD k u₂)
    (ho₁ : ∀ i, Odd (u₁ i)) (ho₂ : ∀ i, Odd (u₂ i)) :
    ((1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) *
      torusInt k (fun θ => soEvenAlt k u₁ (fun i => θ i / 2) * star (soEvenAlt k u₂ (fun i => θ i / 2))) =
        if u₁ = u₂ then 1 else 0 := by
  have hodd (u : Fin k → ℤ) (ho : ∀ j, Odd (u j)) (φ : Fin k → ℝ) (i : Fin k) :
      soEvenAlt k u (Function.update φ i (φ i + Real.pi)) = -soEvenAlt k u φ := by
    unfold soEvenAlt; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    have her : ∏ j ∈ Finset.univ.erase i, eSO (signedFreq k w.1 u j) (Function.update φ i (φ i + Real.pi) j) =
        ∏ j ∈ Finset.univ.erase i, eSO (signedFreq k w.1 u j) (φ j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hpi : eSO (signedFreq k w.1 u i) (φ i + Real.pi) = -eSO (signedFreq k w.1 u i) (φ i) := by
      unfold eSO
      rw [show (signedFreq k w.1 u i : ℂ) * ((φ i + Real.pi : ℝ) : ℂ) * Complex.I =
        (signedFreq k w.1 u i : ℂ) * (φ i : ℂ) * Complex.I + (signedFreq k w.1 u i : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have ho_sf : Odd (signedFreq k w.1 u i) := by
        unfold signedFreq; cases w.1.2 i
        · simpa using ho (w.1.1 i)
        · rcases ho (w.1.1 i) with ⟨m, hm⟩; exact ⟨-m - 1, by simp; omega⟩
      rcases ho_sf with ⟨m, hm⟩
      rw [hm, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]; ring
    change _ * (eSO (signedFreq k w.1 u i) (φ i + Real.pi) * _) = -(_ * (eSO (signedFreq k w.1 u i) (φ i) * _)); rw [her, hpi]; ring
  have hc (u : Fin k → ℤ) : Continuous (soEvenAlt k u) :=
    continuous_finsetSum _ fun w _ => continuous_const.mul <| continuous_finsetProd _ fun i _ =>
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))).mul continuous_const)
  rw [torusInt_comp_div_two_spin k (f := fun φ => soEvenAlt k u₁ φ * star (soEvenAlt k u₂ φ))
    ((hc u₁).mul (continuous_star.comp (hc u₂))) (fun φ i => by rw [hodd u₁ ho₁, hodd u₂ ho₂, star_neg]; ring)]
  exact soEven_weylAlt_orthogonality k hk u₁ u₂ hd₁ hd₂

/-- **All-Rank (`k ≥ 2`) `Spin(2k)` Chiral Half-Spinor Haar-Measure Schur Orthonormality:**
`⟨S⁺, S⁺⟩ = 1`, `⟨S⁻, S⁻⟩ = 1`, `⟨S⁺, S⁻⟩ = 0` under `compactSpinHaarMeasure (2 * k)`. -/
theorem compact_spinEven_chiral_haar_schur_orthogonality {k : ℕ} (hk : 2 ≤ k) (pos₁ pos₂ : Bool) :
    ∫ g : CompactSpin (2 * k), spinEvenChiralChar k pos₁ g * star (spinEvenChiralChar k pos₂ g)
      ∂(compactSpinHaarMeasure (2 * k)) = if pos₁ = pos₂ then 1 else 0 := by
  rw [compact_spinEven_haar_weyl_integration_even hk
    (f := fun g => spinEvenChiralChar k pos₁ g * star (spinEvenChiralChar k pos₂ g))
    ((continuous_spinEvenChiralChar k pos₁).mul (continuous_star.comp (continuous_spinEvenChiralChar k pos₂)))
    (fun g h => by rw [spinEvenChiralChar_conj, spinEvenChiralChar_conj])
    (fun g => by rw [spinEvenChiralChar_neg_mul (by omega), spinEvenChiralChar_neg_mul (by omega), star_neg, neg_mul_neg])]
  unfold soEvenWeylHaar
  have hrew (θ : Fin k → ℝ) :
      spinEvenChiralChar k pos₁ (spinEvenTorus k θ) * star (spinEvenChiralChar k pos₂ (spinEvenTorus k θ)) * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) =
        soEvenAlt k (spinEvenHalfWeight k (pos₁ == decide (Even k))) (fun i => θ i / 2) *
          star (soEvenAlt k (spinEvenHalfWeight k (pos₂ == decide (Even k))) (fun i => θ i / 2)) := by
    rw [show ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = soEvenWeylDenom k θ * star (soEvenWeylDenom k θ) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← spinEven_weylDenom_mul_chiralChar (by omega) pos₁ θ, ← spinEven_weylDenom_mul_chiralChar (by omega) pos₂ θ, star_mul']; ring
  simp_rw [hrew]
  rw [soEven_halfInt_weylAlt_orthogonality (by omega) _ _ (spinEvenHalfWeight_dom (by omega) _) (spinEvenHalfWeight_dom (by omega) _)
    (spinEvenHalfWeight_odd k _) (spinEvenHalfWeight_odd k _)]
  have hiff : spinEvenHalfWeight k (pos₁ == decide (Even k)) = spinEvenHalfWeight k (pos₂ == decide (Even k)) ↔ pos₁ = pos₂ := by
    constructor
    · intro h; have hl := congrFun h ⟨k - 1, by omega⟩; simp only [spinEvenHalfWeight, ↓reduceIte] at hl
      cases pos₁ <;> cases pos₂ <;> by_cases hev : Even k <;> simp [hev] at hl ⊢
    · rintro rfl; rfl
  simp [hiff]

/-- **All-Rank (`k ≥ 2`) `Spin(2k)` Spinor-vs-Tensor Haar Orthogonality.** -/
theorem compact_spinEven_chiral_haar_orth_tensor {k : ℕ} (hk : 2 ≤ k) (pos : Bool) (lam : Fin k → ℤ) :
    ∫ g : CompactSpin (2 * k), spinEvenChiralChar k pos g * star (soEvenClassChar k lam (spinCoverHom (2 * k) g))
      ∂(compactSpinHaarMeasure (2 * k)) = 0 :=
  spin_haar_orth_odd_even (by omega) _ _ (spinEvenChiralChar_neg_mul (by omega) pos) fun g => by
    rw [map_mul, CompactSpin.spinCoverHom_spinNegOne, one_mul]

private lemma soEvenAlt_update_eq_zero' {k : ℕ} {v : Fin k → ℤ} {r j : Fin k} {c : ℤ}
    (hne : j ≠ r) (habs : v j = c ∨ v j = -c) (φ : Fin k → ℝ) : soEvenAlt k (Function.update v r c) φ = 0 := by
  have h2 := two_mul_soEvenAlt_eq_det_add_det k (Function.update v r c) φ
  rcases habs with heq | hneg
  · rw [Matrix.det_zero_of_column_eq hne (fun i => by simp [Function.update_of_ne hne, heq]),
      Matrix.det_zero_of_column_eq hne (fun i => by simp [Function.update_of_ne hne, heq]), add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · have hd1 : Matrix.det (Matrix.of fun i l : Fin k => eSO (Function.update v r c l) (φ i) + eSO (-Function.update v r c l) (φ i)) = 0 :=
      Matrix.det_zero_of_column_eq hne fun i => by simp [Function.update_of_ne hne, hneg, add_comm]
    have hd2 : Matrix.det (Matrix.of fun i l : Fin k => eSO (Function.update v r c l) (φ i) - eSO (-Function.update v r c l) (φ i)) = 0 := by
      let M := Matrix.of fun i l : Fin k => eSO (Function.update v r c l) (φ i) - eSO (-Function.update v r c l) (φ i)
      have hcol : ∀ i : Fin k, M i j = -M i r := fun i => by simp [M, Function.update_of_ne hne, hneg]
      let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun l : Fin k => if l = j then (-1 : ℂ) else 1)
      have hD : D.det = -1 := by
        rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have h1 : ∏ l ∈ Finset.univ.erase j, (if l = j then (-1 : ℂ) else 1) = 1 := Finset.prod_eq_one fun l hl => if_neg (Finset.mem_erase.mp hl).1
        rw [h1, mul_one]; simp
      have hMD : (M * D).det = 0 := Matrix.det_zero_of_column_eq hne fun i => by simp [Matrix.mul_diagonal, D, hne.symm, hcol i]
      rw [Matrix.det_mul, hD] at hMD; exact neg_eq_zero.mp (by simpa using hMD)
    rw [hd1, hd2, add_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma soEvenAlt_mul_cosSum (k : ℕ) (p : ℤ) (v : Fin k → ℤ) (φ : Fin k → ℝ) :
    soEvenAlt k v φ * (∑ i : Fin k, (eSO p (φ i) + eSO (-p) (φ i))) =
      ∑ r : Fin k, (soEvenAlt k (Function.update v r (v r + p)) φ + soEvenAlt k (Function.update v r (v r - p)) φ) := by
  unfold soEvenAlt; rw [Finset.sum_mul]
  have hstep (w : EvenSignedPerm k) : (signedPermSign w.1 : ℂ) * (∏ j : Fin k, eSO (signedFreq k w.1 v j) (φ j)) *
      (∑ i : Fin k, (eSO p (φ i) + eSO (-p) (φ i))) =
      ∑ r : Fin k, (signedPermSign w.1 : ℂ) * ((∏ j : Fin k, eSO (signedFreq k w.1 (Function.update v r (v r + p)) j) (φ j)) +
        (∏ j : Fin k, eSO (signedFreq k w.1 (Function.update v r (v r - p)) j) (φ j))) := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv w.1.1 _ _ fun i => ?_
    let r : Fin k := w.1.1 i
    have hmul_upd (q : ℤ) : (∏ j : Fin k, eSO (signedFreq k w.1 v j) (φ j)) * eSO (if w.1.2 i then -q else q) (φ i) =
        ∏ j : Fin k, eSO (signedFreq k w.1 (Function.update v r (v r + q)) j) (φ j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_right_comm, eSO_mul]
      congr 1
      · unfold signedFreq; simp only [r, Function.update_self]; cases w.1.2 i <;> simp [add_comm]
      · refine Finset.prod_congr rfl fun j hj => by
          have hne : w.1.1 j ≠ r := fun h => (Finset.mem_erase.mp hj).1 (w.1.1.injective h)
          simp [signedFreq, Function.update_of_ne hne]
    have hsplit : eSO p (φ i) + eSO (-p) (φ i) = eSO (if w.1.2 i then -p else p) (φ i) + eSO (if w.1.2 i then -(-p) else (-p)) (φ i) := by
      cases w.1.2 i <;> simp [add_comm]
    rw [mul_assoc, hsplit, mul_add, hmul_upd p, hmul_upd (-p)]; simp only [sub_eq_add_neg]; rfl
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => by simp_rw [mul_add, Finset.sum_add_distrib]

private lemma continuous_spinCoverTrace (n : ℕ) :
    Continuous (fun g : CompactSpin n => ((spinCoverHom n g).1.1.trace : ℂ)) :=
  Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp ((continuous_compactSO_val n).comp (continuous_spinCoverHom n)))

private lemma spinCoverTrace_conj (n : ℕ) (g h : CompactSpin n) :
    ((spinCoverHom n (h * g * h⁻¹)).1.1.trace : ℂ) = ((spinCoverHom n g).1.1.trace : ℂ) := by
  rw [map_mul, map_mul, map_inv]
  change (((spinCoverHom n h).1.1 * (spinCoverHom n g).1.1 * (spinCoverHom n h).1.1ᵀ).trace : ℂ) = _
  rw [Matrix.trace_mul_cycle, orth_T_mul (spinCoverHom n h).1, Matrix.one_mul]

/-- **All-Rank (`k ≥ 2`) `Spin(2k)` Spinor-Vector Pieri Haar Invariant:**
`∫_{Spin(2k)} χ_{S⁺}(g) · Tr(π(g)) · star(χ_{S⁻}(g)) dμ = 1` (and symmetrically for `S⁻, S⁺`). -/
theorem compact_spinEven_spinor_vec_pieri_haar_one {k : ℕ} (hk : 2 ≤ k) (pos : Bool) :
    ∫ g : CompactSpin (2 * k),
      spinEvenChiralChar k pos g * ((spinCoverHom (2 * k) g).1.1.trace : ℂ) * star (spinEvenChiralChar k (!pos) g)
      ∂(compactSpinHaarMeasure (2 * k)) = 1 := by
  rw [compact_spinEven_haar_weyl_integration_even hk
    (f := fun g => spinEvenChiralChar k pos g * ((spinCoverHom (2 * k) g).1.1.trace : ℂ) * star (spinEvenChiralChar k (!pos) g))
    (((continuous_spinEvenChiralChar k pos).mul (continuous_spinCoverTrace (2 * k))).mul (continuous_star.comp (continuous_spinEvenChiralChar k (!pos))))
    (fun g h => by rw [spinEvenChiralChar_conj, spinEvenChiralChar_conj, spinCoverTrace_conj])
    (fun g => by rw [spinEvenChiralChar_neg_mul (by omega), spinEvenChiralChar_neg_mul (by omega), map_mul,
      CompactSpin.spinCoverHom_spinNegOne, one_mul, star_neg]; ring)]
  let s : Bool := pos == decide (Even k)
  let s' : Bool := (!pos) == decide (Even k)
  have hs' : s' = !s := by cases pos <;> by_cases hev : Even k <;> simp [s, s', hev]
  let uTop : Fin k → ℤ := Function.update (spinEvenHalfWeight k s) ⟨0, by omega⟩ (2 * (k : ℤ) + 1)
  have huTop_odd : ∀ i, Odd (uTop i) := fun i => by
    by_cases h0 : i = ⟨0, by omega⟩; · rw [h0]; exact ⟨(k : ℤ), by simp [uTop]⟩
    · simp only [uTop, Function.update_of_ne h0]; exact spinEvenHalfWeight_odd k s i
  have huTop_dom : IsDominantD k uTop := fun i j hij => by
    have hlt : i.1 < j.1 := hij; have hjk : j.1 < k := j.isLt
    by_cases hi0 : i = ⟨0, by omega⟩
    · rw [hi0]; have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [uTop, Function.update_self, Function.update_of_ne hj0, spinEvenHalfWeight]
      by_cases hjl : j.1 = k - 1
      · rw [if_pos hjl]; cases s <;> simp <;> omega
      · rw [if_neg hjl, abs_of_nonneg (by omega)]; omega
    · have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [uTop, Function.update_of_ne hi0, Function.update_of_ne hj0]; exact spinEvenHalfWeight_dom (by omega) s i j hij
  have huTop_ne : uTop ≠ spinEvenHalfWeight k s' := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩; simp only [uTop, Function.update_self, spinEvenHalfWeight, show (0 : ℕ) ≠ k - 1 by omega, ↓reduceIte] at h0; omega
  have hpieri (θ : Fin k → ℝ) :
      soEvenWeylDenom k θ * (spinEvenChiralChar k pos (spinEvenTorus k θ) * ((spinCoverHom (2 * k) (spinEvenTorus k θ)).1.1.trace : ℂ)) =
        soEvenAlt k uTop (fun i => θ i / 2) + soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2) := by
    rw [← mul_assoc, spinEven_weylDenom_mul_chiralChar (by omega) pos θ, spinCoverHom_spinEvenTorus]
    have htr := soEvenTorus_trace k θ; rw [char_soVecGroupRep] at htr; rw [htr]
    have hcos : ∑ i : Fin k, (eSO 1 (θ i) + eSO (-1) (θ i)) = ∑ i : Fin k, (eSO 2 (θ i / 2) + eSO (-2) (θ i / 2)) :=
      Finset.sum_congr rfl fun i _ => by congr 1 <;> (unfold eSO; congr 1; push_cast; ring)
    rw [hcos, soEvenAlt_mul_cosSum k 2, Finset.sum_add_distrib]
    let i0 : Fin k := ⟨0, by omega⟩; let il : Fin k := ⟨k - 1, by omega⟩
    have hp (r : Fin k) : soEvenAlt k (Function.update (spinEvenHalfWeight k s) r (spinEvenHalfWeight k s r + 2)) (fun i => θ i / 2) =
        if r = i0 then soEvenAlt k uTop (fun i => θ i / 2) else if r = il ∧ s = false then soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2) else 0 := by
      by_cases hr0 : r = i0
      · subst hr0; rw [if_pos rfl]; congr 1; funext j; by_cases hj : j = i0
        · subst hj; simp [uTop, spinEvenHalfWeight, i0, show (0 : ℕ) ≠ k - 1 by omega]; omega
        · simp [uTop, Function.update_of_ne hj, i0]
      · rw [if_neg hr0]; by_cases hrl : r = il
        · subst hrl; cases hs : s
          · rw [if_pos ⟨rfl, rfl⟩]; congr 1; funext j; by_cases hj : j = il
            · subst hj; simp [il, hs', hs, spinEvenHalfWeight]
            · simp [Function.update_of_ne hj, spinEvenHalfWeight, show j.1 ≠ k - 1 from fun h => hj (Fin.ext h)]
          · rw [if_neg (by simp)]
            exact soEvenAlt_update_eq_zero' (j := ⟨k - 2, by omega⟩) (by simp [Fin.ext_iff, il]; omega)
              (Or.inl (by simp [spinEvenHalfWeight, il, show k - 2 ≠ k - 1 by omega]; omega)) _
        · rw [if_neg (fun h => hrl h.1)]
          have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
          exact soEvenAlt_update_eq_zero' (j := ⟨r.1 - 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
            (Or.inl (by simp [spinEvenHalfWeight, show r.1 ≠ k - 1 from fun h => hrl (Fin.ext h), show r.1 - 1 ≠ k - 1 by omega]; omega)) _
    have hm (r : Fin k) : soEvenAlt k (Function.update (spinEvenHalfWeight k s) r (spinEvenHalfWeight k s r - 2)) (fun i => θ i / 2) =
        if r = il ∧ s = true then soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2) else 0 := by
      by_cases hrl : r = il
      · subst hrl; cases hs : s
        · rw [if_neg (by simp)]
          exact soEvenAlt_update_eq_zero' (j := ⟨k - 2, by omega⟩) (by simp [Fin.ext_iff, il]; omega)
            (Or.inr (by simp [spinEvenHalfWeight, il, show k - 2 ≠ k - 1 by omega]; omega)) _
        · rw [if_pos ⟨rfl, rfl⟩]; congr 1; funext j; by_cases hj : j = il
          · subst hj; simp [il, hs', hs, spinEvenHalfWeight]
          · simp [Function.update_of_ne hj, spinEvenHalfWeight, show j.1 ≠ k - 1 from fun h => hj (Fin.ext h)]
      · rw [if_neg (fun h => hrl h.1)]
        have hlt : r.1 + 1 < k := by have := r.isLt; have : r.1 ≠ k - 1 := fun h => hrl (Fin.ext h); omega
        by_cases hr2 : r.1 + 1 = k - 1
        · exact soEvenAlt_update_eq_zero' (j := ⟨r.1 + 1, hlt⟩) (by simp [Fin.ext_iff])
            (by cases hs : s <;> [exact Or.inr (by simp [spinEvenHalfWeight, hr2, show r.1 ≠ k - 1 by omega]; omega);
              exact Or.inl (by simp [spinEvenHalfWeight, hr2, show r.1 ≠ k - 1 by omega]; omega)]) _
        · exact soEvenAlt_update_eq_zero' (j := ⟨r.1 + 1, hlt⟩) (by simp [Fin.ext_iff])
            (Or.inl (by simp [spinEvenHalfWeight, hr2, show r.1 ≠ k - 1 by omega]; omega)) _
    rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_congr rfl fun r _ => hm r]
    have h0l : i0 ≠ il := fun h => by have := congrArg Fin.val h; dsimp [i0, il] at this; omega
    cases hs : s
    · simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, il} : Finset (Fin k))) fun r _ hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [hr.1, hr.2], Finset.sum_pair h0l]
      simp [h0l.symm]
    · simp
  unfold soEvenWeylHaar
  have hrew (θ : Fin k → ℝ) :
      spinEvenChiralChar k pos (spinEvenTorus k θ) * ((spinCoverHom (2 * k) (spinEvenTorus k θ)).1.1.trace : ℂ) *
        star (spinEvenChiralChar k (!pos) (spinEvenTorus k θ)) * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) =
      soEvenAlt k uTop (fun i => θ i / 2) * star (soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)) +
      soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2) * star (soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)) := by
    rw [show ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = soEvenWeylDenom k θ * star (soEvenWeylDenom k θ) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]]
    have h1 := hpieri θ; have h2 := spinEven_weylDenom_mul_chiralChar (by omega) (!pos) θ
    have hstar : star (soEvenWeylDenom k θ) * star (spinEvenChiralChar k (!pos) (spinEvenTorus k θ)) =
        star (soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)) := by rw [← star_mul', h2]
    calc _ = (soEvenWeylDenom k θ * (spinEvenChiralChar k pos (spinEvenTorus k θ) * ((spinCoverHom (2 * k) (spinEvenTorus k θ)).1.1.trace : ℂ))) *
            (star (soEvenWeylDenom k θ) * star (spinEvenChiralChar k (!pos) (spinEvenTorus k θ))) := by ring
      _ = (soEvenAlt k uTop (fun i => θ i / 2) + soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)) *
            star (soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)) := by rw [h1, hstar]
      _ = _ := add_mul _ _ _
  simp_rw [hrew]
  have hc_alt (v : Fin k → ℤ) : Continuous (fun θ : Fin k → ℝ => soEvenAlt k v (fun i => θ i / 2)) :=
    continuous_finsetSum _ fun w _ => continuous_const.mul <| continuous_finsetProd _ fun i _ =>
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).div_const 2))).mul continuous_const)
  rw [torusInt, torusIntegral_add k
    (f := fun θ => soEvenAlt k uTop (fun i => θ i / 2) * star (soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)))
    (g := fun θ => soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2) * star (soEvenAlt k (spinEvenHalfWeight k s') (fun i => θ i / 2)))
    ((hc_alt uTop).mul (continuous_star.comp (hc_alt _))) ((hc_alt _).mul (continuous_star.comp (hc_alt _))), mul_add]
  change ((1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k _ +
    ((1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k _ = 1
  rw [soEven_halfInt_weylAlt_orthogonality (by omega) uTop (spinEvenHalfWeight k s') huTop_dom (spinEvenHalfWeight_dom (by omega) s') huTop_odd (spinEvenHalfWeight_odd k s'),
    soEven_halfInt_weylAlt_orthogonality (by omega) (spinEvenHalfWeight k s') (spinEvenHalfWeight k s') (spinEvenHalfWeight_dom (by omega) s') (spinEvenHalfWeight_dom (by omega) s') (spinEvenHalfWeight_odd k s') (spinEvenHalfWeight_odd k s'),
    if_neg huTop_ne, if_pos rfl, zero_add]

/-! ### 3. Concrete `Spin(7)`, `Spin(8)` Triality, `Spin(10)` GUT Benchmarks, and Master Theorem -/

/-- **Concrete `Spin(7)` Haar Schur Orthonormality** for `1`, `7` (vector), and `8` (spinor). -/
theorem spin7_haar_orthonormality :
    spinOddSpinorChar 3 1 = 8 ∧
    (∫ g : CompactSpin 7, spinOddSpinorChar 3 g * star (spinOddSpinorChar 3 g) ∂(compactSpinHaarMeasure 7) = 1) ∧
    (∫ g : CompactSpin 7, ((spinCoverHom 7 g).1.1.trace : ℂ) * star (((spinCoverHom 7 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 7) = 1) ∧
    (∫ g : CompactSpin 7, spinOddSpinorChar 3 g * star (((spinCoverHom 7 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 7) = 0) ∧
    (∫ g : CompactSpin 7, spinOddSpinorChar 3 g ∂(compactSpinHaarMeasure 7) = 0) := by
  refine ⟨by norm_num [spinOddSpinorChar_one], compact_spinOdd_spinor_haar_norm_one (k := 3) (by omega), ?_, ?_,
    spin_haar_integral_eq_zero_of_odd (by omega) _ (spinOddSpinorChar_neg_mul (k := 3) (by omega))⟩
  · simp_rw [← soOddClassChar_vec (k := 3) (by omega)]
    rw [integral_comp_spinCoverHom (fun O => soOddClassChar 3 (soOddVecPart 3) O * star (soOddClassChar 3 (soOddVecPart 3) O))
      ((continuous_soOddClassChar 3 _).mul (continuous_star.comp (continuous_soOddClassChar 3 _))).aestronglyMeasurable]
    change ∫ O : CompactSO 7, _ ∂(soOddHaarMeasure 3) = 1
    have hanti : Antitone (soOddVecPart 3) := fun i j hij => by unfold soOddVecPart; have : i.1 ≤ j.1 := hij; split_ifs <;> omega
    simpa using compact_soOdd_haar_schur_orthogonality (k := 3) (by omega) hanti hanti
  · simp_rw [← soOddClassChar_vec (k := 3) (by omega)]
    exact compact_spinOdd_spinor_haar_orth_tensor (k := 3) (by omega) (soOddVecPart 3)

private lemma soEven_vec_haar_norm_one {k : ℕ} (hk : 2 ≤ k) :
    ∫ g : CompactSpin (2 * k), ((spinCoverHom (2 * k) g).1.1.trace : ℂ) * star (((spinCoverHom (2 * k) g).1.1.trace : ℂ))
      ∂(compactSpinHaarMeasure (2 * k)) = 1 := by
  simp_rw [← soEvenClassChar_vec hk]
  rw [integral_comp_spinCoverHom (fun O => soEvenClassChar k (soEvenVecLam k) O * star (soEvenClassChar k (soEvenVecLam k) O))
    ((continuous_soEvenClassChar k _).mul (continuous_star.comp (continuous_soEvenClassChar k _))).aestronglyMeasurable]
  change ∫ O : CompactSO (2 * k), _ ∂(soEvenHaarMeasure k) = 1
  simpa using compact_soEven_haar_schur_orthogonality hk (soEvenVecLam_dom k) (soEvenVecLam_dom k)

private lemma spinEven_pieri_weyl_eq {k : ℕ} (hk : 2 ≤ k) :
    soEvenWeylHaar k (fun θ => spinEvenChiralChar k true (spinEvenTorus k θ) * ((spinCoverHom (2 * k) (spinEvenTorus k θ)).1.1.trace : ℂ) *
      star (spinEvenChiralChar k false (spinEvenTorus k θ))) = 1 := by
  have h1 := compact_spinEven_spinor_vec_pieri_haar_one hk true; simp only [Bool.not_true] at h1
  rwa [compact_spinEven_haar_weyl_integration_even hk
    (f := fun g => spinEvenChiralChar k true g * ((spinCoverHom (2 * k) g).1.1.trace : ℂ) * star (spinEvenChiralChar k false g))
    (((continuous_spinEvenChiralChar k true).mul (continuous_spinCoverTrace (2 * k))).mul (continuous_star.comp (continuous_spinEvenChiralChar k false)))
    (fun g h => by rw [spinEvenChiralChar_conj, spinEvenChiralChar_conj, spinCoverTrace_conj])
    (fun g => by rw [spinEvenChiralChar_neg_mul (by omega), spinEvenChiralChar_neg_mul (by omega), map_mul,
      CompactSpin.spinCoverHom_spinNegOne, one_mul, star_neg]; ring)] at h1

/-- **Concrete `Spin(8)` Triality Haar Orthonormality and Cubic Invariant** for `8_v`, `8_s`, `8_c`. -/
theorem spin8_triality_haar_orthonormality :
    spinEvenChiralChar 4 true 1 = 8 ∧ spinEvenChiralChar 4 false 1 = 8 ∧
    (∫ g : CompactSpin 8, ((spinCoverHom 8 g).1.1.trace : ℂ) * star (((spinCoverHom 8 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 8) = 1) ∧
    (∫ g : CompactSpin 8, spinEvenChiralChar 4 true g * star (spinEvenChiralChar 4 true g) ∂(compactSpinHaarMeasure 8) = 1) ∧
    (∫ g : CompactSpin 8, spinEvenChiralChar 4 false g * star (spinEvenChiralChar 4 false g) ∂(compactSpinHaarMeasure 8) = 1) ∧
    (∫ g : CompactSpin 8, spinEvenChiralChar 4 true g * star (spinEvenChiralChar 4 false g) ∂(compactSpinHaarMeasure 8) = 0) ∧
    (∫ g : CompactSpin 8, spinEvenChiralChar 4 true g * star (((spinCoverHom 8 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 8) = 0) ∧
    (∫ g : CompactSpin 8, spinEvenChiralChar 4 false g * star (((spinCoverHom 8 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 8) = 0) ∧
    (∫ g : CompactSpin 8, spinEvenChiralChar 4 true g * ((spinCoverHom 8 g).1.1.trace : ℂ) * spinEvenChiralChar 4 false g ∂(compactSpinHaarMeasure 8) = 1) := by
  refine ⟨by norm_num [spinEvenChiralChar_one (k := 4) (by omega)], by norm_num [spinEvenChiralChar_one (k := 4) (by omega)],
    soEven_vec_haar_norm_one (k := 4) (by omega),
    by simpa using compact_spinEven_chiral_haar_schur_orthogonality (k := 4) (by omega) true true,
    by simpa using compact_spinEven_chiral_haar_schur_orthogonality (k := 4) (by omega) false false,
    by simpa using compact_spinEven_chiral_haar_schur_orthogonality (k := 4) (by omega) true false,
    by simp_rw [← soEvenClassChar_vec (k := 4) (by omega)]; exact compact_spinEven_chiral_haar_orth_tensor (k := 4) (by omega) true (soEvenVecLam 4),
    by simp_rw [← soEvenClassChar_vec (k := 4) (by omega)]; exact compact_spinEven_chiral_haar_orth_tensor (k := 4) (by omega) false (soEvenVecLam 4), ?_⟩
  rw [compact_spinEven_haar_weyl_integration_even (k := 4) (by omega)
    (f := fun g => spinEvenChiralChar 4 true g * ((spinCoverHom 8 g).1.1.trace : ℂ) * spinEvenChiralChar 4 false g)
    (((continuous_spinEvenChiralChar 4 true).mul (continuous_spinCoverTrace 8)).mul (continuous_spinEvenChiralChar 4 false))
    (fun g h => by rw [spinEvenChiralChar_conj, spinEvenChiralChar_conj, spinCoverTrace_conj])
    (fun g => by rw [spinEvenChiralChar_neg_mul (k := 4) (by omega), spinEvenChiralChar_neg_mul (k := 4) (by omega), map_mul,
      CompactSpin.spinCoverHom_spinNegOne, one_mul]; ring), ← spinEven_pieri_weyl_eq (k := 4) (by omega)]
  congr 1; funext θ; have hreal := star_spinEvenChiralChar_torus 4 false θ; rw [if_pos ⟨2, rfl⟩] at hreal; rw [hreal]

/-- **Concrete `Spin(10)` GUT Haar Orthonormality and Yukawa Invariant** for `10`, `16`, `16̄`. -/
theorem spin10_gut_haar_orthonormality :
    spinEvenChiralChar 5 true 1 = 16 ∧ spinEvenChiralChar 5 false 1 = 16 ∧
    (∫ g : CompactSpin 10, ((spinCoverHom 10 g).1.1.trace : ℂ) * star (((spinCoverHom 10 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 10) = 1) ∧
    (∫ g : CompactSpin 10, spinEvenChiralChar 5 true g * star (spinEvenChiralChar 5 true g) ∂(compactSpinHaarMeasure 10) = 1) ∧
    (∫ g : CompactSpin 10, spinEvenChiralChar 5 false g * star (spinEvenChiralChar 5 false g) ∂(compactSpinHaarMeasure 10) = 1) ∧
    (∫ g : CompactSpin 10, spinEvenChiralChar 5 true g * star (spinEvenChiralChar 5 false g) ∂(compactSpinHaarMeasure 10) = 0) ∧
    (∫ g : CompactSpin 10, spinEvenChiralChar 5 true g * star (((spinCoverHom 10 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 10) = 0) ∧
    (∫ g : CompactSpin 10, spinEvenChiralChar 5 true g * spinEvenChiralChar 5 true g * star (((spinCoverHom 10 g).1.1.trace : ℂ)) ∂(compactSpinHaarMeasure 10) = 1) := by
  refine ⟨by norm_num [spinEvenChiralChar_one (k := 5) (by omega)], by norm_num [spinEvenChiralChar_one (k := 5) (by omega)],
    soEven_vec_haar_norm_one (k := 5) (by omega),
    by simpa using compact_spinEven_chiral_haar_schur_orthogonality (k := 5) (by omega) true true,
    by simpa using compact_spinEven_chiral_haar_schur_orthogonality (k := 5) (by omega) false false,
    by simpa using compact_spinEven_chiral_haar_schur_orthogonality (k := 5) (by omega) true false,
    by simp_rw [← soEvenClassChar_vec (k := 5) (by omega)]; exact compact_spinEven_chiral_haar_orth_tensor (k := 5) (by omega) true (soEvenVecLam 5), ?_⟩
  rw [compact_spinEven_haar_weyl_integration_even (k := 5) (by omega)
    (f := fun g => spinEvenChiralChar 5 true g * spinEvenChiralChar 5 true g * star (((spinCoverHom 10 g).1.1.trace : ℂ)))
    (((continuous_spinEvenChiralChar 5 true).mul (continuous_spinEvenChiralChar 5 true)).mul (continuous_star.comp (continuous_spinCoverTrace 10)))
    (fun g h => by rw [spinEvenChiralChar_conj, spinCoverTrace_conj])
    (fun g => by rw [spinEvenChiralChar_neg_mul (k := 5) (by omega), map_mul, CompactSpin.spinCoverHom_spinNegOne, one_mul]; ring), ← spinEven_pieri_weyl_eq (k := 5) (by omega)]
  congr 1; funext θ; have hconj := star_spinEvenChiralChar_torus 5 false θ
  rw [if_neg (by decide : ¬ Even 5)] at hconj; simp only [Bool.not_false] at hconj; rw [hconj, Complex.star_def, Complex.conj_ofReal]; ring

/-- **All-Dimension Master Theorem for Compact `Spin(n)` Haar Measure, Weyl Integration, and Spinor
Schur Orthogonality.** -/
theorem compact_spin_haar_weyl_integration_master :
    (∀ n : ℕ, Continuous (spinCoverHom n) ∧ Measure.map (spinCoverHom n) (compactSpinHaarMeasure n) = compactSOHaarMeasure n) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (χ ψ : CompactSpin n → ℂ),
      (∀ g, χ (spinNegOne n hn * g) = -χ g) → (∀ g, ψ (spinNegOne n hn * g) = ψ g) →
      ∫ g : CompactSpin n, χ g * star (ψ g) ∂(compactSpinHaarMeasure n) = 0) ∧
    (∀ (k : ℕ) (_hk : 1 ≤ k) (f : CompactSpin (2 * k + 1) → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactSpin (2 * k + 1), f g ∂(compactSpinHaarMeasure (2 * k + 1)) =
        soOddWeylHaar k (fun θ => (1 / 2 : ℂ) * (f (spinOddTorus k θ) + f (spinNegOne (2 * k + 1) (by omega) * spinOddTorus k θ)))) ∧
    (∀ (k : ℕ) (_hk : 2 ≤ k) (f : CompactSpin (2 * k) → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactSpin (2 * k), f g ∂(compactSpinHaarMeasure (2 * k)) =
        soEvenWeylHaar k (fun θ => (1 / 2 : ℂ) * (f (spinEvenTorus k θ) + f (spinNegOne (2 * k) (by omega) * spinEvenTorus k θ)))) ∧
    (∀ (k : ℕ), 1 ≤ k →
      ∫ g : CompactSpin (2 * k + 1), spinOddSpinorChar k g * star (spinOddSpinorChar k g) ∂(compactSpinHaarMeasure (2 * k + 1)) = 1) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ pos₁ pos₂ : Bool,
      ∫ g : CompactSpin (2 * k), spinEvenChiralChar k pos₁ g * star (spinEvenChiralChar k pos₂ g) ∂(compactSpinHaarMeasure (2 * k)) =
        if pos₁ = pos₂ then 1 else 0) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ pos : Bool,
      ∫ g : CompactSpin (2 * k), spinEvenChiralChar k pos g * ((spinCoverHom (2 * k) g).1.1.trace : ℂ) *
        star (spinEvenChiralChar k (!pos) g) ∂(compactSpinHaarMeasure (2 * k)) = 1) :=
  ⟨fun n => ⟨continuous_spinCoverHom n, map_spinCoverHom_haarMeasure n⟩,
   fun _ hn χ ψ hχ hψ => spin_haar_orth_odd_even hn χ ψ hχ hψ,
   fun _ hk f hc hcl => compact_spinOdd_haar_weyl_integration hk f hc hcl,
   fun _ hk f hc hcl => compact_spinEven_haar_weyl_integration hk f hc hcl,
   fun _ hk => compact_spinOdd_spinor_haar_norm_one hk,
   fun _ hk => compact_spinEven_chiral_haar_schur_orthogonality hk,
   fun _ hk => compact_spinEven_spinor_vec_pieri_haar_one hk⟩

end
end EverythingIsALie.Lie.CompactSpinHaar
