/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import EverythingIsALie.Gauge.Predictivity.SMAndGUTJacobianRank
import EverythingIsALie.Data.PDG2024

/-!
# Exact `HasFDerivAt` + `Matrix.rank` Jacobian Predictivity: Quark/CKM & Fritzsch Texture

Quark/CKM sector of the Jacobian-rank predictivity library, computing prediction counts directly from
explicit observable maps via `sectorJacobianPredCount` and `ratJacobianCLM`
(`SMAndGUTJacobianRank.lean`):
1. **SM CKM (`4 → 4`) & Full Quark Sector (`10 → 10`):** `ckm_jacobian_rank_eq_four` (`rank = 4`,
   `predCount = 0`) and `smQuarkSector_jacobian_rank_eq_ten` (`rank = 10`, `predCount = 0`).
2. **2-Gen GST Cabibbo Texture (`2 → 3`):** `gst_cabibbo_jacobian_and_relation` (`sin²θ_C = m₁/(m₁+m₂)`,
   `tan²θ_C = m₁/m₂`, `rank = 2`, `predCount = +1`).
3. **3-Gen Fritzsch 6-Zero Texture (`8 → 10`):** `fritzsch_sixZero_jacobian_predCount_ge_two`
   (`rank ≤ 8`, `predCount ≥ +2`), `fritzsch_matrix_eigen_identities` (exact Vieta & unit-eigenvector
   identities), and `fritzsch_sixZero_falsified_by_pdg2024_vcb` (`|V_{cb}| ≥ 0.055 > 0.045` across
   the PDG 2024 `M_Z` running quark-mass-ratio box for all CP phases).
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix EverythingIsALie.Data

/-! ### 0. Reusable Rank, Derivative & Inequality Helpers -/

private lemma rank_eq_card_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) : M.rank = n := by
  have h1 : (M * M⁻¹).rank = n := by
    rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left M M⁻¹; have h3 : M.rank ≤ n := by simpa using Matrix.rank_le_card_height M
  omega

private lemma rank_eq_cols_of_left_inv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin m) ℚ) (hLJ : L * J = 1) : J.rank = n := by
  have h1 : (L * J).rank = n := by rw [hLJ, Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_right L J; have h3 : J.rank ≤ n := by simpa using Matrix.rank_le_card_width J
  omega

private lemma hasFDerivAt_sqrt_comp {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {g' : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ} (hg : HasFDerivAt g g' x) (hne : g x ≠ 0) :
    HasFDerivAt (fun y => Real.sqrt (g y)) ((1 / (2 * Real.sqrt (g x))) • g') x :=
  ((Real.hasDerivAt_sqrt hne).hasFDerivAt.comp x hg).congr_fderiv (by ext v; simp [mul_comm])

private lemma abs_ge_of_sq_ge {x c : ℝ} (h : c ^ 2 ≤ x ^ 2) : c ≤ |x| := by
  nlinarith only [show c ^ 2 ≤ |x| ^ 2 by simpa [sq_abs] using h, abs_nonneg x]

private lemma abs_le_of_sq_le {x c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : |x| ≤ c := by
  nlinarith only [show |x| ^ 2 ≤ c ^ 2 by simpa [sq_abs] using h, hc, abs_nonneg x]

private lemma ratJacobianCLM_eq_pi {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) :
    ratJacobianCLM J = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L ratJacobianCLM J) := by
  ext v i; rfl

/-! ### 1. Exact 3-Generation SM CKM & 10-Observable SM Quark Sector -/

/-- Exact 3-gen SM CKM map `(s₁₂, s₂₃, s₁₃, s_δ) ↦ (|V_{us}|², |V_{cb}|², |V_{ub}|², J_CP)`. -/
noncomputable def ckmObsMap (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 ^ 2 * (1 - p 2 ^ 2), p 1 ^ 2 * (1 - p 2 ^ 2), p 2 ^ 2,
    p 0 * Real.sqrt (1 - p 0 ^ 2) * p 1 * Real.sqrt (1 - p 1 ^ 2) * p 2 * (1 - p 2 ^ 2) * p 3]

/-- Interior Pythagorean CKM witness `(7/25, 3/5, 1/5, 4/5) ∈ (0, 1)^4` (`c₁₂=24/25`, `c₂₃=4/5`). -/
noncomputable def ckmWitness : Fin 4 → ℝ := ![7 / 25, 3 / 5, 1 / 5, 4 / 5]

/-- Exact `4 × 4` rational Jacobian of `ckmObsMap` evaluated at `ckmWitness`. -/
def ckmJacobian : Matrix (Fin 4) (Fin 4) ℚ :=
  !![336 / 625,      0,               -(98 / 3125),     0;
     0,              144 / 125,       -(18 / 125),      0;
     0,              0,               2 / 5,            0;
     25296 / 390625, 28224 / 1953125, 177408 / 1953125, 48384 / 1953125]

/-- **SM 3-Generation CKM Exact Fréchet Derivative, Rank `4`, and Zero Predictions:**
`det ckmJacobian = 4682022912/762939453125 ≠ 0`, `Matrix.rank = 4`, `sectorJacobianPredCount = 0`. -/
theorem ckm_jacobian_rank_eq_four :
    HasFDerivAt ckmObsMap (ratJacobianCLM ckmJacobian) ckmWitness ∧
    ckmJacobian.det = 4682022912 / 762939453125 ∧
    ckmJacobian.det ≠ 0 ∧ Matrix.rank ckmJacobian = 4 ∧ sectorJacobianPredCount ckmJacobian = 0 := by
  have hfderiv : HasFDerivAt ckmObsMap (ratJacobianCLM ckmJacobian) ckmWitness := by
    rw [ratJacobianCLM_eq_pi, hasFDerivAt_pi]; intro i
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    have h0 : HasFDerivAt (fun y : Fin 4 → ℝ => y 0) (pr 0) ckmWitness := (pr 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => y 1) (pr 1) ckmWitness := (pr 1).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => y 2) (pr 2) ckmWitness := (pr 2).hasFDerivAt
    have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => y 3) (pr 3) ckmWitness := (pr 3).hasFDerivAt
    have h0sq := h0.pow 2; have h1sq := h1.pow 2; have h2sq := h2.pow 2
    have hc13sq := (hasFDerivAt_const (1 : ℝ) ckmWitness).sub h2sq
    fin_cases i
    · refine (h0sq.mul hc13sq).congr_fderiv (by ext v; simp [pr, ratJacobianCLM, ckmJacobian,
        ckmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
    · refine (h1sq.mul hc13sq).congr_fderiv (by ext v; simp [pr, ratJacobianCLM, ckmJacobian,
        ckmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
    · refine h2sq.congr_fderiv (by ext v; simp [pr, ratJacobianCLM, ckmJacobian, ckmWitness,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]; left; trivial)
    · have hc12 := hasFDerivAt_sqrt_comp ((hasFDerivAt_const (1 : ℝ) ckmWitness).sub h0sq)
        (by simp [ckmWitness]; norm_num)
      have hc23 := hasFDerivAt_sqrt_comp ((hasFDerivAt_const (1 : ℝ) ckmWitness).sub h1sq)
        (by simp [ckmWitness]; norm_num)
      refine ((((((h0.mul hc12).mul h1).mul hc23).mul h2).mul hc13sq).mul h3).congr_fderiv ?_
      ext v; simp [pr, ratJacobianCLM, ckmJacobian, ckmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [show (1 : ℝ) - (7 / 25) ^ 2 = (24 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hdet : ckmJacobian.det = 4682022912 / 762939453125 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, ckmJacobian, Fin.succAbove]; norm_num
  have hdet_ne : ckmJacobian.det ≠ 0 := by rw [hdet]; norm_num
  have hrk := rank_eq_card_of_det_ne_zero _ hdet_ne
  exact ⟨hfderiv, hdet, hdet_ne, hrk, by simp [sectorJacobianPredCount, hrk]⟩

private abbrev fin64 : Fin 6 ⊕ Fin 4 ≃ Fin 10 := finSumFinEquiv

/-- Full 10-observable SM quark map: `6` diagonal quark masses + `4` independent CKM observables. -/
noncomputable def smQuarkSectorObsMap (p : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun i => if i.1 < 6 then p i
    else ckmObsMap (fun j : Fin 4 => p ⟨j.1 + 6, by omega⟩) ⟨i.1 - 6, by omega⟩

/-- Rational witness for the full 10-parameter SM quark sector (`M_Z` masses + `ckmWitness`). -/
noncomputable def smQuarkWitness : Fin 10 → ℝ :=
  fun i => if h : i.1 < 6 then
    (![127 / 100000, 619 / 1000, 1717 / 10, 267 / 100000, 5316 / 100000, 2855 / 1000] :
      Fin 6 → ℝ) ⟨i.1, h⟩
  else ckmWitness ⟨i.1 - 6, by omega⟩

/-- Exact `10 × 10` block-diagonal rational Jacobian `I₆ ⊕ ckmJacobian` of `smQuarkSectorObsMap`. -/
def smQuarkJacobian : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.reindex fin64 fin64 (Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) ℚ) 0 0 ckmJacobian)

/-- **Full 10-Observable SM Quark Sector (`6` Masses + `4` CKM) Exact Fréchet Derivative & Rank `10`:**
`Matrix.rank smQuarkJacobian = 10` and `sectorJacobianPredCount smQuarkJacobian = 0`. -/
theorem smQuarkSector_jacobian_rank_eq_ten :
    HasFDerivAt smQuarkSectorObsMap (ratJacobianCLM smQuarkJacobian) smQuarkWitness ∧
    smQuarkJacobian.det = ckmJacobian.det ∧ smQuarkJacobian.det ≠ 0 ∧
    Matrix.rank smQuarkJacobian = 10 ∧ sectorJacobianPredCount smQuarkJacobian = 0 := by
  have hckm := ckm_jacobian_rank_eq_four
  have hprojCKM : (fun j : Fin 4 => smQuarkWitness ⟨j.1 + 6, by omega⟩) = ckmWitness := by
    ext j; fin_cases j <;> simp [smQuarkWitness]
  have hfinL : ∀ (k : Fin 10) (hk : k.1 < 6), fin64.symm k = Sum.inl ⟨k.1, hk⟩ := fun k hk => by
    rw [Equiv.symm_apply_eq]; ext; simp [fin64, finSumFinEquiv, Fin.addCases]
  have hfinR : ∀ (k : Fin 10) (hk : ¬ k.1 < 6), fin64.symm k = Sum.inr ⟨k.1 - 6, by omega⟩ :=
    fun k hk => by rw [Equiv.symm_apply_eq]; ext; simp [fin64, finSumFinEquiv, Fin.addCases]; omega
  have hfderiv : HasFDerivAt smQuarkSectorObsMap (ratJacobianCLM smQuarkJacobian) smQuarkWitness := by
    rw [ratJacobianCLM_eq_pi, hasFDerivAt_pi]; intro i
    by_cases hi : i.1 < 6
    · rw [show (fun y : Fin 10 → ℝ => smQuarkSectorObsMap y i) = fun y => y i from
        funext fun y => by simp [smQuarkSectorObsMap, hi]]
      refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) i).hasFDerivAt.congr_fderiv ?_
      ext v
      have hrow : ∀ j : Fin 10, (smQuarkJacobian i j : ℝ) = if i = j then 1 else 0 := fun j => by
        by_cases hj : j.1 < 6
        · simp only [smQuarkJacobian, Matrix.reindex_apply, Matrix.submatrix_apply, hfinL i hi,
            hfinL j hj, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.ext_iff]
          split_ifs <;> norm_num
        · have hne : i ≠ j := fun h => hj (h ▸ hi)
          simp [smQuarkJacobian, Matrix.reindex_apply, Matrix.submatrix_apply, hfinL i hi, hfinR j hj, hne]
      simp [ratJacobianCLM, Matrix.mulVec, dotProduct, hrow]
    · let subCLM : (Fin 10 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi (fun j : Fin 4 =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨j.1 + 6, by omega⟩)
      have hComp := (by simpa [subCLM, hprojCKM] using hckm.1 :
        HasFDerivAt ckmObsMap (ratJacobianCLM ckmJacobian) (subCLM smQuarkWitness)).comp
        smQuarkWitness subCLM.hasFDerivAt
      have hCoord := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
        ⟨i.1 - 6, by omega⟩).hasFDerivAt.comp smQuarkWitness hComp
      rw [show (fun y : Fin 10 → ℝ => smQuarkSectorObsMap y i) =
        fun y => ckmObsMap (subCLM y) ⟨i.1 - 6, by omega⟩ from
        funext fun y => by simp [smQuarkSectorObsMap, hi, subCLM]]
      refine hCoord.congr_fderiv ?_; ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ratJacobianCLM,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        subCLM, ContinuousLinearMap.pi_apply, Matrix.map_apply]
      rw [← Equiv.sum_comp fin64, Fintype.sum_sum_type]
      have hL : ∑ x : Fin 6, (smQuarkJacobian i (fin64 (Sum.inl x)) : ℝ) *
          v (fin64 (Sum.inl x)) = 0 := Finset.sum_eq_zero fun x _ => by
        simp [smQuarkJacobian, Matrix.reindex_apply, Matrix.submatrix_apply, hfinR i hi]
      rw [hL, zero_add]; refine Finset.sum_congr rfl fun j _ => ?_
      have hjEq : fin64 (Sum.inr j) = (⟨j.1 + 6, by omega⟩ : Fin 10) := by
        ext; simp [fin64, finSumFinEquiv, Fin.addCases]; omega
      simp only [smQuarkJacobian, Matrix.reindex_apply, Matrix.submatrix_apply, hfinR i hi,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]; rw [hjEq]
  have hdet : smQuarkJacobian.det = ckmJacobian.det := by
    unfold smQuarkJacobian; rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet_ne : smQuarkJacobian.det ≠ 0 := by rw [hdet]; exact hckm.2.2.1
  have hrk := rank_eq_card_of_det_ne_zero _ hdet_ne
  exact ⟨hfderiv, hdet, hdet_ne, hrk, by simp [sectorJacobianPredCount, hrk]⟩

/-! ### 2. Exact 2-Generation Gatto–Sartori–Tonin (GST) Cabibbo Texture (`+1` Prediction) -/

/-- Symmetric 2-generation Gatto–Sartori–Tonin (GST) texture `M = !![0, a; a, b]`. -/
def gstMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, a; a, b]

/-- Exact 2-parameter → 3-observable GST map `(a, b) ↦ (m₁, m₂, sin²θ_C)`. -/
noncomputable def gstObsMap (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let D := Real.sqrt (p 1 ^ 2 + 4 * p 0 ^ 2)
  ![(D - p 1) / 2, (D + p 1) / 2, (D - p 1) / (2 * D)]

/-- Pythagorean GST witness `(a, b) = (4, 15)` (`D = 17`, `m₁ = 1`, `m₂ = 16`, `sin²θ_C = 1/17`). -/
def gstWitness : Fin 2 → ℝ := ![4, 15]

/-- Exact `3 × 2` rational Jacobian of `gstObsMap` evaluated at `gstWitness = ![4, 15]`. -/
def gstJacobian : Matrix (Fin 3) (Fin 2) ℚ :=
  !![8 / 17, -(1 / 17); 8 / 17, 16 / 17; 120 / 4913, -(32 / 4913)]

/-- **Exact 2-Generation GST Cabibbo Relation & `+1` Jacobian Prediction Count.** -/
theorem gst_cabibbo_jacobian_and_relation :
    (∀ a b : ℝ, 0 < a → 0 < b →
      let D := Real.sqrt (b ^ 2 + 4 * a ^ 2)
      let m₁ := (D - b) / 2; let m₂ := (D + b) / 2
      let c := Real.sqrt (m₂ / (m₁ + m₂)); let s := Real.sqrt (m₁ / (m₁ + m₂))
      0 < m₁ ∧ 0 < m₂ ∧ m₁ * m₂ = a ^ 2 ∧ m₂ - m₁ = b ∧
      gstMatrix a b *ᵥ ![c, -s] = (-m₁) • ![c, -s] ∧
      c ^ 2 + s ^ 2 = 1 ∧ s ^ 2 = m₁ / (m₁ + m₂) ∧ s ^ 2 / c ^ 2 = m₁ / m₂) ∧
    HasFDerivAt gstObsMap (ratJacobianCLM gstJacobian) gstWitness ∧
    Matrix.rank gstJacobian = 2 ∧ sectorJacobianPredCount gstJacobian = 1 := by
  have hrk : Matrix.rank gstJacobian = 2 := by
    let L : Matrix (Fin 2) (Fin 3) ℚ := !![2, 1 / 8, 0; -1, 1, 0]
    refine rank_eq_cols_of_left_inv gstJacobian L ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, gstJacobian, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨?_, ?_, hrk, by simp [sectorJacobianPredCount, hrk]⟩
  · intro a b ha hb; dsimp only
    set D := Real.sqrt (b ^ 2 + 4 * a ^ 2)
    have hDsq : D ^ 2 = b ^ 2 + 4 * a ^ 2 := Real.sq_sqrt (by positivity)
    have hDgt : b < D := by nlinarith [hDsq, Real.sqrt_nonneg (b ^ 2 + 4 * a ^ 2)]
    have hm1 : 0 < (D - b) / 2 := (by linarith); have hm2 : 0 < (D + b) / 2 := (by linarith)
    have hsum : (D - b) / 2 + (D + b) / 2 = D := (by ring); have hDne : D ≠ 0 := (by linarith)
    set c := Real.sqrt ((D + b) / 2 / ((D - b) / 2 + (D + b) / 2))
    set s := Real.sqrt ((D - b) / 2 / ((D - b) / 2 + (D + b) / 2))
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _; have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hcsq : c ^ 2 = (D + b) / 2 / ((D - b) / 2 + (D + b) / 2) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hm2) (by linarith))
    have hssq : s ^ 2 = (D - b) / 2 / ((D - b) / 2 + (D + b) / 2) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hm1) (by linarith))
    have hcs1 : a * s = (D - b) / 2 * c := by
      have hsq : (a * s) ^ 2 = ((D - b) / 2 * c) ^ 2 := by
        rw [mul_pow, mul_pow, hssq, hcsq, hsum]; field_simp [hDne]; nlinarith [hDsq]
      nlinarith only [hsq, mul_nonneg (le_of_lt ha) hs_nn, mul_nonneg (le_of_lt hm1) hc_nn]
    have hcs2 : a * c = (D + b) / 2 * s := by
      have hsq : (a * c) ^ 2 = ((D + b) / 2 * s) ^ 2 := by
        rw [mul_pow, mul_pow, hcsq, hssq, hsum]; field_simp [hDne]; nlinarith [hDsq]
      nlinarith only [hsq, mul_nonneg (le_of_lt ha) hc_nn, mul_nonneg (le_of_lt hm2) hs_nn]
    refine ⟨hm1, hm2, by nlinarith [hDsq], by ring, ?_,
      by rw [hcsq, hssq, hsum]; field_simp [hDne]; ring, hssq,
      by rw [hssq, hcsq, hsum]; field_simp [hDne, ne_of_gt hm2]⟩
    ext i; fin_cases i <;> simp [gstMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · rw [ratJacobianCLM_eq_pi, hasFDerivAt_pi]; intro i
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) (pr 0) gstWitness := (pr 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) (pr 1) gstWitness := (pr 1).hasFDerivAt
    have hD := hasFDerivAt_sqrt_comp ((h1.pow 2).add ((h0.pow 2).const_mul (4 : ℝ)))
      (by simp [gstWitness]; norm_num)
    have hDval : Real.sqrt (15 ^ 2 + 4 * 4 ^ 2) = 17 := by
      rw [show (15 : ℝ) ^ 2 + 4 * 4 ^ 2 = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i
    · change HasFDerivAt (fun y => gstObsMap y 0) _ gstWitness
      rw [show (fun y : Fin 2 → ℝ => gstObsMap y 0) = fun y => (1 / 2 : ℝ) *
        (Real.sqrt (y 1 ^ 2 + 4 * y 0 ^ 2) - y 1) from funext fun y => by simp [gstObsMap]; ring]
      refine ((hD.sub h1).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [pr, ratJacobianCLM,
        gstJacobian, gstWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; rw [hDval]; ring)
    · change HasFDerivAt (fun y => gstObsMap y 1) _ gstWitness
      rw [show (fun y : Fin 2 → ℝ => gstObsMap y 1) = fun y => (1 / 2 : ℝ) *
        (Real.sqrt (y 1 ^ 2 + 4 * y 0 ^ 2) + y 1) from funext fun y => by simp [gstObsMap]; ring]
      refine ((hD.add h1).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [pr, ratJacobianCLM,
        gstJacobian, gstWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; rw [hDval]; ring)
    · have hDne : Real.sqrt (gstWitness 1 ^ 2 + 4 * gstWitness 0 ^ 2) ≠ 0 := by
        simp only [gstWitness, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hDval]; norm_num
      have hInv := (hasFDerivAt_inv hDne).comp gstWitness hD
      change HasFDerivAt (fun y => gstObsMap y 2) _ gstWitness
      rw [show (fun y : Fin 2 → ℝ => gstObsMap y 2) = fun y => (1 / 2 : ℝ) *
        ((Real.sqrt (y 1 ^ 2 + 4 * y 0 ^ 2) - y 1) * (Real.sqrt (y 1 ^ 2 + 4 * y 0 ^ 2))⁻¹) from
        funext fun y => by simp [gstObsMap]; ring]
      refine (((hD.sub h1).mul hInv).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [pr,
        ratJacobianCLM, gstJacobian, gstWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; rw [hDval]; ring)

/-! ### 3. Fritzsch 6-Zero Quark Texture: `+2` Predictions & PDG 2024 `|V_{cb}|` Falsification -/

/-- Canonical Fritzsch 6-zero symmetric tridiagonal mass matrix `!![0, A, 0; A, 0, B; 0, B, C]`. -/
def fritzschMatrix (A B C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, A, 0; A, 0, B; 0, B, C]

/-- **Universal `+2` Jacobian Prediction Count Floor for the 8-Parameter Fritzsch 6-Zero Texture:**
Any `10 × 8` rational Jacobian `J` obeys `Matrix.rank J ≤ 8` and `sectorJacobianPredCount J ≥ +2`. -/
theorem fritzsch_sixZero_jacobian_predCount_ge_two (J : Matrix (Fin 10) (Fin 8) ℚ) :
    Matrix.rank J ≤ 8 ∧ (2 : ℤ) ≤ sectorJacobianPredCount J := by
  have hrk : Matrix.rank J ≤ 8 := by simpa using Matrix.rank_le_card_width J
  exact ⟨hrk, by unfold sectorJacobianPredCount; omega⟩

private lemma fritzsch_unit_eig_sq {A B C lam den : ℝ} {v : Fin 3 → ℝ}
    (hv : fritzschMatrix A B C *ᵥ v = lam • v) (hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    (hlam : lam ≠ 0) (hlC : lam - C ≠ 0) (hC : C ≠ 0) (hden : den ≠ 0)
    (hId : lam * (lam - C) * C * den =
      lam ^ 2 * (lam - C) ^ 2 * C + A ^ 2 * C * (lam - C) ^ 2 + B ^ 2 * C * lam ^ 2) :
    v 1 ^ 2 = lam * (lam - C) / den ∧
    v 0 ^ 2 = A ^ 2 * (lam - C) / (lam * den) ∧
    v 2 ^ 2 = B ^ 2 * lam / ((lam - C) * den) := by
  have hr0 : A * v 1 = lam * v 0 := by
    simpa [fritzschMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv 0
  have hr2 : B * v 1 = (lam - C) * v 2 := by
    have := congr_fun hv 2
    simp only [fritzschMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add] at this; linarith
  have hv0sq : lam ^ 2 * v 0 ^ 2 = A ^ 2 * v 1 ^ 2 := by
    linear_combination -(lam * v 0 + A * v 1) * hr0
  have hv2sq : (lam - C) ^ 2 * v 2 ^ 2 = B ^ 2 * v 1 ^ 2 := by
    linear_combination -((lam - C) * v 2 + B * v 1) * hr2
  have hKey : (lam * (lam - C) * C) * (den * v 1 ^ 2) =
      (lam * (lam - C) * C) * (lam * (lam - C)) := by
    calc (lam * (lam - C) * C) * (den * v 1 ^ 2)
        = C * (lam - C) ^ 2 * (A ^ 2 * v 1 ^ 2) + lam ^ 2 * (lam - C) ^ 2 * C * v 1 ^ 2 +
            C * lam ^ 2 * (B ^ 2 * v 1 ^ 2) := by rw [← mul_assoc, hId]; ring
      _ = (lam * (lam - C) * C) * (lam * (lam - C)) := by
            rw [← hv0sq, ← hv2sq]; linear_combination lam ^ 2 * (lam - C) ^ 2 * C * hnorm
  have hv1 : v 1 ^ 2 = lam * (lam - C) / den := by
    rw [eq_div_iff hden]; linarith [mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hlam hlC) hC) hKey]
  have hv0 : v 0 ^ 2 = A ^ 2 * (lam - C) / (lam * den) := by
    have h0s : v 0 ^ 2 = A ^ 2 * v 1 ^ 2 / lam ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 hlam)).mpr (by linarith [hv0sq])
    rw [h0s, hv1]; field_simp [hlam, hden]
  have hv2 : v 2 ^ 2 = B ^ 2 * lam / ((lam - C) * den) := by
    have h2s : v 2 ^ 2 = B ^ 2 * v 1 ^ 2 / (lam - C) ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 hlC)).mpr (by linarith [hv2sq])
    rw [h2s, hv1]; field_simp [hlC, hden]
  exact ⟨hv1, hv0, hv2⟩

/-- **Exact Characteristic-Polynomial, Vieta, Sign-Signature & Unit-Eigenvector Theorem for
Fritzsch 6-Zero Mass Matrices.** -/
theorem fritzsch_matrix_eigen_identities :
    (∀ A B C x : ℝ,
      (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix A B C).det =
        x ^ 3 - C * x ^ 2 - (A ^ 2 + B ^ 2) * x + A ^ 2 * C) ∧
    (∀ A B C m₁ m₂ m₃ : ℝ,
      0 < A → 0 < B → 0 < C → 0 < m₁ → m₁ < m₂ → m₂ < m₃ →
      (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix A B C).det =
        (x - m₁) * (x + m₂) * (x - m₃)) →
      C = m₃ - m₂ + m₁ ∧ A ^ 2 * C = m₁ * m₂ * m₃ ∧
      A ^ 2 + B ^ 2 = m₁ * m₂ + m₂ * m₃ - m₁ * m₃ ∧
      B ^ 2 * C = (m₃ - m₂) * (m₂ - m₁) * (m₃ + m₁) ∧
      (∀ v : Fin 3 → ℝ, fritzschMatrix A B C *ᵥ v = m₃ • v → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
        v 1 ^ 2 = m₃ * (m₂ - m₁) / ((m₃ - m₁) * (m₃ + m₂)) ∧
        v 0 ^ 2 = m₁ * m₂ * (m₂ - m₁) / (C * (m₃ - m₁) * (m₃ + m₂)) ∧
        v 2 ^ 2 = m₃ * (m₃ - m₂) * (m₃ + m₁) / (C * (m₃ - m₁) * (m₃ + m₂))) ∧
      (∀ v : Fin 3 → ℝ, fritzschMatrix A B C *ᵥ v = (-m₂) • v → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
        v 1 ^ 2 = m₂ * (m₃ + m₁) / ((m₂ + m₁) * (m₃ + m₂)) ∧
        v 0 ^ 2 = m₁ * m₃ * (m₃ + m₁) / (C * (m₂ + m₁) * (m₃ + m₂)) ∧
        v 2 ^ 2 = m₂ * (m₃ - m₂) * (m₂ - m₁) / (C * (m₂ + m₁) * (m₃ + m₂)))) ∧
    (∀ A B C m₁ m₂ m₃ : ℝ, 0 < m₁ → 2 * m₁ ≤ m₂ → m₂ < m₃ →
      ¬ (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix A B C).det =
        (x + m₁) * (x - m₂) * (x - m₃))) := by
  have hDet : ∀ A B C x : ℝ,
      (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix A B C).det =
        x ^ 3 - C * x ^ 2 - (A ^ 2 + B ^ 2) * x + A ^ 2 * C := fun A B C x => by
    rw [Matrix.det_fin_three]; simp [fritzschMatrix]; ring
  refine ⟨hDet, ?_, ?_⟩
  · intro A B C m₁ m₂ m₃ _ _ hC hm1 hm12 hm23 hChar
    have hm2 : 0 < m₂ := (by linarith); have hm3 : 0 < m₃ := (by linarith)
    have h21 : 0 < m₂ - m₁ := (by linarith); have h31 : 0 < m₃ - m₁ := (by linarith)
    have hPoly : ∀ x : ℝ, x ^ 3 - C * x ^ 2 - (A ^ 2 + B ^ 2) * x + A ^ 2 * C =
        (x - m₁) * (x + m₂) * (x - m₃) := fun x => by rw [← hDet A B C x, hChar x]
    have h0 := hPoly 0; have h1 := hPoly 1; have hn1 := hPoly (-1)
    have hCeq : C = m₃ - m₂ + m₁ := by linarith
    have hA2C : A ^ 2 * C = m₁ * m₂ * m₃ := by linarith
    have hAB : A ^ 2 + B ^ 2 = m₁ * m₂ + m₂ * m₃ - m₁ * m₃ := by linarith
    have hB2C : B ^ 2 * C = (m₃ - m₂) * (m₂ - m₁) * (m₃ + m₁) := by
      calc B ^ 2 * C = (A ^ 2 + B ^ 2) * C - A ^ 2 * C := by ring
        _ = (m₁ * m₂ + m₂ * m₃ - m₁ * m₃) * C - m₁ * m₂ * m₃ := by rw [hAB, hA2C]
        _ = (m₃ - m₂) * (m₂ - m₁) * (m₃ + m₁) := by rw [hCeq]; ring
    have hCne : C ≠ 0 := ne_of_gt hC
    have hA2 := (eq_div_iff hCne).mpr hA2C; have hB2 := (eq_div_iff hCne).mpr hB2C
    refine ⟨hCeq, hA2C, hAB, hB2C, ?_, ?_⟩
    · intro v hv hnorm
      have hd : (m₃ - m₁) * (m₃ + m₂) ≠ 0 := (by positivity); have hsub : m₃ - C = m₂ - m₁ := (by linarith [hCeq])
      rcases fritzsch_unit_eig_sq hv hnorm (ne_of_gt hm3) (by rw [hsub]; exact ne_of_gt h21)
        hCne hd (by rw [hA2C, hB2C, hCeq]; ring) with ⟨h1, h0, h2⟩
      exact ⟨by rw [h1, hsub], by rw [h0, hA2, hsub]; field_simp [ne_of_gt hm3, hCne, hd],
        by rw [h2, hB2, hsub]; field_simp [ne_of_gt h21, hCne, hd]⟩
    · intro v hv hnorm
      have hd : (m₂ + m₁) * (m₃ + m₂) ≠ 0 := (by positivity); have hsub : -m₂ - C = -(m₃ + m₁) := (by linarith [hCeq])
      rcases fritzsch_unit_eig_sq hv hnorm (by linarith) (by rw [hsub]; linarith)
        hCne hd (by rw [hA2C, hB2C, hCeq]; ring) with ⟨h1, h0, h2⟩
      exact ⟨by rw [h1, hsub]; ring, by rw [h0, hA2, hsub]; field_simp [ne_of_gt hm2, hCne, hd],
        by rw [h2, hB2, hsub]; field_simp [show m₃ + m₁ ≠ 0 by positivity, hCne, hd]⟩
  · intro A B C m₁ m₂ m₃ hm1 h21 h23 hChar
    have h1 := hChar 1; rw [hDet] at h1; have hn1 := hChar (-1); rw [hDet] at hn1
    have hAB : A ^ 2 + B ^ 2 = m₁ * m₂ + m₁ * m₃ - m₂ * m₃ := by linarith
    nlinarith only [hAB, hm1, h21, h23, sq_nonneg A, sq_nonneg B]

/-- **Unconditional PDG 2024 `|V_{cb}|` Falsification of the Fritzsch 6-Zero Quark Texture:**
For every positive Fritzsch pair `M_u, M_d` in `InPDG2024QuarkMassRatioBox`, unit eigenvectors
`u, d`, and unit CP phases `z₀, z₁, z₂ : ℂ`, `0.055 ≤ ‖V_{cb}‖` (`¬ (‖V_{cb}‖ ≤ 0.045)`). -/
theorem fritzsch_sixZero_falsified_by_pdg2024_vcb
    (Au Bu Cu Ad Bd Cd mu mc mt md ms mb : ℝ)
    (hAu : 0 < Au) (hBu : 0 < Bu) (hCu : 0 < Cu) (hAd : 0 < Ad) (hBd : 0 < Bd) (hCd : 0 < Cd)
    (hBox : InPDG2024QuarkMassRatioBox mu mc mt md ms mb)
    (hCharU : ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Au Bu Cu).det =
      (x - mu) * (x + mc) * (x - mt))
    (hCharD : ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Ad Bd Cd).det =
      (x - md) * (x + ms) * (x - mb))
    (u d : Fin 3 → ℝ) (huEig : fritzschMatrix Au Bu Cu *ᵥ u = (-mc) • u)
    (huNorm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hdEig : fritzschMatrix Ad Bd Cd *ᵥ d = mb • d)
    (hdNorm : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1)
    (z₀ z₁ z₂ : ℂ) (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    let V_cb : ℂ :=
      (u 0 : ℂ) * z₀ * (d 0 : ℂ) + (u 1 : ℂ) * z₁ * (d 1 : ℂ) + (u 2 : ℂ) * z₂ * (d 2 : ℂ)
    (55 / 1000 : ℝ) ≤ ‖V_cb‖ ∧ ¬ (‖V_cb‖ ≤ 45 / 1000) := by
  rcases hBox with ⟨hmu, hmuc, hmct, hmd, hmds, hmsb, hmu_hi, _, hmc_hi, _, hmd_hi, hms_lo, hms_hi⟩
  have hmc : 0 < mc := (by linarith); have hmt : 0 < mt := (by linarith)
  have hms : 0 < ms := (by linarith); have hmb : 0 < mb := (by linarith)
  have hmbd : 0 < mb - md := by linarith
  rcases fritzsch_matrix_eigen_identities.2.1 Au Bu Cu mu mc mt hAu hBu hCu hmu hmuc hmct hCharU
    with ⟨hCueq, _, _, _, _, huFn⟩
  rcases fritzsch_matrix_eigen_identities.2.1 Ad Bd Cd md ms mb hAd hBd hCd hmd hmds hmsb hCharD
    with ⟨hCdeq, _, _, _, hdFn, _⟩
  rcases huFn u huEig huNorm with ⟨hu1, hu0, hu2⟩; rcases hdFn d hdEig hdNorm with ⟨hd1, hd0, _⟩
  have hu1_lo : (1 : ℝ) / ((1003 / 1000) * (10045 / 10000)) ≤ u 1 ^ 2 := by
    rw [hu1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 := mul_le_mul (show mc + mu ≤ 1003 / 1000 * mc by linarith)
      (show mt + mc ≤ 10045 / 10000 * mt by linarith) (by positivity) (by positivity)
    nlinarith only [h1, hmu, hmc, hmt]
  have hd1_lo : ((94 / 100 : ℝ) * (17 / 1000)) / (1025 / 1000) ≤ d 1 ^ 2 := by
    rw [hd1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 := mul_le_mul (show mb - md ≤ mb by linarith)
      (show mb + ms ≤ 1025 / 1000 * mb by linarith) (by positivity) (le_of_lt hmb)
    nlinarith only [h1, hmd, hms, hmb, hmd_hi, hms_lo]
  have ht2 : (124 / 1000 : ℝ) ≤ |u 1 * d 1| := abs_ge_of_sq_ge (by
    rw [mul_pow]; linarith [mul_le_mul hu1_lo hd1_lo (by norm_num) (sq_nonneg _)])
  have hu2_hi : u 2 ^ 2 ≤ 45 / 10000 := by
    rw [hu2, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul (show mt - mc ≤ Cu by linarith [hCueq])
      (show mc - mu ≤ mc + mu by linarith) (by linarith) (le_of_lt hCu)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hmc)
    have hp : 0 < Cu * (mc + mu) := by positivity
    nlinarith only [h2, hmc_hi, hmc, hp]
  have ht3 : |u 2 * d 2| ≤ 68 / 1000 := abs_le_of_sq_le (by norm_num) (by
    rw [mul_pow]
    have hd2_hi : d 2 ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (d 0), sq_nonneg (d 1), hdNorm]
    linarith [mul_le_mul hu2_hi hd2_hi (sq_nonneg _) (by norm_num)])
  have hu0_hi : u 0 ^ 2 ≤ 6 / 1000 := by
    rw [hu0, div_le_iff₀ (by positivity)]
    have ha := mul_le_mul hmu_hi (show mt ≤ 2 * Cu by linarith [hCueq]) (le_of_lt hmt) (by positivity)
    have h1 := mul_le_mul ha (show mt + mu ≤ mt + mc by linarith) (by positivity) (by positivity)
    have hp : 0 < Cu * (mt + mc) := by positivity
    nlinarith only [h1, hmu, hp]
  have hd0_hi : d 0 ^ 2 ≤ 1 / 16000 := by
    rw [hd0, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul (show md ≤ 25 / 1000 * mb by linarith) hms_hi (le_of_lt hms) (by positivity)
    have hnum := mul_le_mul h1 (show ms - md ≤ 25 / 1000 * mb by linarith) (by linarith) (by positivity)
    have h2 := mul_le_mul (show mb / 2 ≤ Cd by linarith [hCdeq])
      (show mb / 2 ≤ mb - md by linarith) (by positivity) (le_of_lt hCd)
    have hden := mul_le_mul h2 (show mb ≤ mb + ms by linarith) (le_of_lt hmb) (by positivity)
    have hmb3 : 0 < mb ^ 3 := by positivity
    nlinarith only [hnum, hden, hmb3]
  have ht1 : |u 0 * d 0| ≤ 1 / 1000 := abs_le_of_sq_le (by norm_num) (by
    rw [mul_pow]; linarith [mul_le_mul hu0_hi hd0_hi (sq_nonneg _) (by norm_num)])
  dsimp only
  set t0 : ℂ := (u 0 : ℂ) * z₀ * (d 0 : ℂ); set t1 : ℂ := (u 1 : ℂ) * z₁ * (d 1 : ℂ)
  set t2 : ℂ := (u 2 : ℂ) * z₂ * (d 2 : ℂ)
  have hn0 : ‖t0‖ = |u 0 * d 0| := by simp [t0, hz₀, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hn1 : ‖t1‖ = |u 1 * d 1| := by simp [t1, hz₁, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hn2 : ‖t2‖ = |u 2 * d 2| := by simp [t2, hz₂, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have htri : ‖t1‖ ≤ ‖t0 + t1 + t2‖ + ‖t0‖ + ‖t2‖ := by
    calc ‖t1‖ = ‖(t0 + t1 + t2) + (-t0) + (-t2)‖ := by ring_nf
      _ ≤ ‖(t0 + t1 + t2) + (-t0)‖ + ‖-t2‖ := norm_add_le _ _
      _ ≤ ‖t0 + t1 + t2‖ + ‖-t0‖ + ‖-t2‖ := by gcongr; exact norm_add_le _ _
      _ = ‖t0 + t1 + t2‖ + ‖t0‖ + ‖t2‖ := by simp
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Master Quark/CKM Jacobian Predictivity Atlas -/

/-- **Master Quark/CKM Exact Jacobian Predictivity Atlas.** -/
theorem ckm_and_quark_jacobian_predictivity_atlas :
    (Matrix.rank ckmJacobian = 4 ∧ sectorJacobianPredCount ckmJacobian = 0) ∧
    (Matrix.rank smQuarkJacobian = 10 ∧ sectorJacobianPredCount smQuarkJacobian = 0) ∧
    (Matrix.rank gstJacobian = 2 ∧ sectorJacobianPredCount gstJacobian = 1) ∧
    (∀ J : Matrix (Fin 10) (Fin 8) ℚ,
      Matrix.rank J ≤ 8 ∧ (2 : ℤ) ≤ sectorJacobianPredCount J) ∧
    InPDG2024QuarkMassRatioBox (127 / 100000) (619 / 1000) (1717 / 10)
      (267 / 100000) (5316 / 100000) (2855 / 1000) := by
  have hCKM := ckm_jacobian_rank_eq_four; have hQ := smQuarkSector_jacobian_rank_eq_ten
  have hGST := gst_cabibbo_jacobian_and_relation
  exact ⟨⟨hCKM.2.2.2.1, hCKM.2.2.2.2⟩, ⟨hQ.2.2.2.1, hQ.2.2.2.2⟩, ⟨hGST.2.2.1, hGST.2.2.2⟩,
    fritzsch_sixZero_jacobian_predCount_ge_two, pdg2024_mz_quark_masses_in_box⟩

end EverythingIsALie.Gauge.Predictivity