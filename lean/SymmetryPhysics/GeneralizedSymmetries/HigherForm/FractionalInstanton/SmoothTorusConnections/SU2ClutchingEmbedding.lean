/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.SmoothTorusChargeInvariance
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.CompactHedgehogClutching

/-!
# Smooth `SU(2) ↪ SU(N)` 3-Face Clutching Embeddings and `x₀`-Interpolation Cutoff

This helper module provides the block-diagonal `SU(2) ↪ SU(N)` (`N ≥ 2`) embedding and smooth
`C²` interpolation ramp used in `SmoothBundleIntegerShift.lean`:

1. **`embedSU2InSUN` & `embedMat2Zero`:** Block-diagonal embedding of `SU(2)` into the top-left
   `2 × 2` block of `SU(N)` (`N ≥ 2`), preserving multiplication, adjoints, unit, determinant `1`,
   and commuting with `thooftTransition N n` and `fundCocharacter N` for `N ≥ 3`.
2. **`clutchCutoff`:** Smooth `C²` quintic ramp equal to `0` on `(-∞, 1/4]` and `1` on `[3/4, ∞)`.
3. **`clutchingMap4D`:** Globally `C³`, `SU(N)`-valued, `ℤ³`-periodic 4D clutching map
   `U_k(x) = embedSU2InSUN N hN (periodicHedgehog k (Fin.tail x))`, with exact coordinate
   derivatives and vanishing `su(2)` Maurer–Cartan trace `Tr((∂_j g) gᴴ) = 0`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real MeasureTheory Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise _root_.Topology

noncomputable section

/-! ### 1. Block-Diagonal Embedding `SU(2) ↪ SU(N)` (`N ≥ 2`) -/

/-- Block-diagonal embedding `SU(2) ↪ SU(N)` (`N ≥ 2`), placing `U ∈ SU(2)` in the top-left
`2 × 2` block and `1` on the remaining diagonal entries. -/
def embedSU2InSUN (N : ℕ) (_hN : 2 ≤ N) (U : Mat2C) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then U ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

/-- Embedding `Mat2C → Matrix (Fin N) (Fin N) ℂ` placing `M` in the top-left `2 × 2` block and
`0` elsewhere (for Lie algebra elements / derivatives of `embedSU2InSUN`). -/
def embedMat2Zero (N : ℕ) (_hN : 2 ≤ N) (M : Mat2C) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

lemma embedMat2Zero_neg {N : ℕ} (hN : 2 ≤ N) (M : Mat2C) :
    embedMat2Zero N hN (-M) = -embedMat2Zero N hN M := by
  ext i j; rw [Matrix.neg_apply]; unfold embedMat2Zero
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;> simp [hi, hj]

lemma embedSU2InSUN_mul {N : ℕ} (hN : 2 ≤ N) (U V : Mat2C) :
    embedSU2InSUN N hN (U * V) = embedSU2InSUN N hN U * embedSU2InSUN N hN V := by
  ext i j; rw [Matrix.mul_apply]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  by_cases hi : i.1 < 2
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, Finset.mem_univ i1⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
        embedSU2InSUN N hN U i k * embedSU2InSUN N hN V k j = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk0 : k ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        have hk1 : k ≠ i1 := Finset.ne_of_mem_erase hk
        have hk2 : ¬ (k.1 < 2) := fun hlt => by
          have : k.1 = 0 ∨ k.1 = 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        simp [embedSU2InSUN, hi, hk2]
    rw [hrest, add_zero]
    by_cases hj : j.1 < 2
    · simp [embedSU2InSUN, hi, hj, i0, i1, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [embedSU2InSUN, hi, hj, i0, i1]
  · rw [Finset.sum_eq_single i]
    · simp [embedSU2InSUN, hi]
    · intro k _ hki; simp [embedSU2InSUN, hi, hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma embedSU2InSUN_conjTranspose {N : ℕ} (hN : 2 ≤ N) (U : Mat2C) :
    (embedSU2InSUN N hN U)ᴴ = embedSU2InSUN N hN Uᴴ := by
  ext i j
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp [embedSU2InSUN, Matrix.conjTranspose_apply, hi, hj]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [embedSU2InSUN, Matrix.conjTranspose_apply, hi, hj, hij.symm]
  · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [embedSU2InSUN, Matrix.conjTranspose_apply, hi, hj, hij]
  · simp [embedSU2InSUN, Matrix.conjTranspose_apply, hi, hj, eq_comm]

lemma embedSU2InSUN_one {N : ℕ} (hN : 2 ≤ N) : embedSU2InSUN N hN 1 = 1 := by
  ext i j; by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp only [embedSU2InSUN, dif_pos hi, dif_pos hj, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have : (⟨i.1, hi⟩ : Fin 2) ≠ ⟨j.1, hj⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hij, this]
  · have : i ≠ j := fun h => hj (h ▸ hi)
    simp [embedSU2InSUN, hi, hj, this]
  · have : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [embedSU2InSUN, hi, this]
  · simp [embedSU2InSUN, hi, Matrix.one_apply]

lemma embedSU2InSUN_mem_SU {N : ℕ} (hN : 2 ≤ N) {U : Mat2C} (hU : IsSU2 U) :
    embedSU2InSUN N hN U ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, embedSU2InSUN_conjTranspose, ← embedSU2InSUN_mul,
      hU.mul_conjTranspose_self, embedSU2InSUN_one]
  · let e : Fin N ≃ Fin 2 ⊕ Fin (N - 2) :=
      (finCongr (by omega : N = 2 + (N - 2))).trans finSumFinEquiv.symm
    have hblk : Matrix.reindex e e (embedSU2InSUN N hN U) =
        Matrix.fromBlocks U 0 0 (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ) := by
      ext a b
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          simp [e, Matrix.reindex_apply, Matrix.submatrix_apply, embedSU2InSUN, finSumFinEquiv,
            a.2, b.2]
        | inr b =>
          have hge : ¬ (2 + b.1 < 2) := by omega
          simp [e, Matrix.reindex_apply, Matrix.submatrix_apply, embedSU2InSUN, finSumFinEquiv,
            a.2, hge]
      | inr a =>
        cases b with
        | inl b =>
          have hge : ¬ (2 + a.1 < 2) := by omega
          have hne : Fin.natAdd 2 a ≠ Fin.castAdd (N - 2) b := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [e, Matrix.reindex_apply, Matrix.submatrix_apply, embedSU2InSUN, finSumFinEquiv,
            hge, hne]
        | inr b =>
          have hge : ¬ (2 + a.1 < 2) := by omega
          simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
            Equiv.symm_symm, finSumFinEquiv_apply_right, finCongr_symm, finCongr_apply,
            embedSU2InSUN, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.val_cast,
            Fin.val_natAdd, dif_neg hge]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (Fin.cast (by omega : 2 + (N - 2) = N) (Fin.natAdd 2 a)) ≠
                (Fin.cast (by omega : 2 + (N - 2) = N) (Fin.natAdd 2 b)) := fun h =>
              hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [hab, hne]
    rw [← Matrix.det_reindex_self e (embedSU2InSUN N hN U), hblk,
      Matrix.det_fromBlocks_zero₁₂, hU.2, Matrix.det_one, mul_one]

lemma fundCocharacterDiag_eq_one_of_lt_two {N : ℕ} (hN : 3 ≤ N) {i : Fin N} (hi : i.1 < 2) :
    fundCocharacterDiag N i = 1 := by
  unfold fundCocharacterDiag; split_ifs with h <;> [omega; rfl]

lemma embedSU2InSUN_comm_thooft {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (μ : Fin 4)
    (x : Fin 4 → ℝ) (U : Mat2C) :
    thooftTransition N n μ x * embedSU2InSUN N (by omega) U =
      embedSU2InSUN N (by omega) U * thooftTransition N n μ x := by
  rw [thooftTransition_eq_diagonal]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, embedSU2InSUN]
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp only [dif_pos hi, dif_pos hj, fundCocharacterDiag_eq_one_of_lt_two hN hi,
      fundCocharacterDiag_eq_one_of_lt_two hN hj]
    ring
  · simp [hi, hj]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hij]
  · simp only [dif_neg hi, dif_neg hj]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]

lemma embedMat2Zero_comm_thooft {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (μ : Fin 4)
    (x : Fin 4 → ℝ) (M : Mat2C) :
    thooftTransition N n μ x * embedMat2Zero N (by omega) M =
      embedMat2Zero N (by omega) M * thooftTransition N n μ x := by
  rw [thooftTransition_eq_diagonal]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, embedMat2Zero]
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp only [dif_pos hi, dif_pos hj, fundCocharacterDiag_eq_one_of_lt_two hN hi,
      fundCocharacterDiag_eq_one_of_lt_two hN hj]
    ring
  · simp [hi, hj]
  · simp [hi]
  · simp [hi]

lemma fundCocharacter_mul_embedMat2Zero {N : ℕ} (hN : 3 ≤ N) (M : Mat2C) :
    fundCocharacter N * embedMat2Zero N (by omega) M = embedMat2Zero N (by omega) M ∧
    embedMat2Zero N (by omega) M * fundCocharacter N = embedMat2Zero N (by omega) M := by
  constructor <;> (ext i j; simp only [fundCocharacter, Matrix.diagonal_mul, Matrix.mul_diagonal,
    embedMat2Zero]; by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2)
  · simp [hi, hj, fundCocharacterDiag_eq_one_of_lt_two hN hi]
  · simp [hi, hj]
  · simp [hi]
  · simp [hi]
  · simp [hi, hj, fundCocharacterDiag_eq_one_of_lt_two hN hj]
  · simp [hi, hj]
  · simp [hi]
  · simp [hi]

lemma embedMat2Zero_mul {N : ℕ} (hN : 2 ≤ N) (A B : Mat2C) :
    embedMat2Zero N hN A * embedMat2Zero N hN B = embedMat2Zero N hN (A * B) := by
  ext i j; rw [Matrix.mul_apply]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  by_cases hi : i.1 < 2
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, Finset.mem_univ i1⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
        embedMat2Zero N hN A i k * embedMat2Zero N hN B k j = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk0 : k ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        have hk1 : k ≠ i1 := Finset.ne_of_mem_erase hk
        have hk2 : ¬ (k.1 < 2) := fun hlt => by
          have : k.1 = 0 ∨ k.1 = 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        simp [embedMat2Zero, hi, hk2]
    rw [hrest, add_zero]
    by_cases hj : j.1 < 2
    · simp [embedMat2Zero, hi, hj, i0, i1, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [embedMat2Zero, hi, hj, i0, i1]
  · simp [embedMat2Zero, hi]

lemma embedMat2Zero_mul_embedSU2 {N : ℕ} (hN : 2 ≤ N) (A U : Mat2C) :
    embedMat2Zero N hN A * embedSU2InSUN N hN U = embedMat2Zero N hN (A * U) := by
  ext i j; rw [Matrix.mul_apply]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  by_cases hi : i.1 < 2
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, Finset.mem_univ i1⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
        embedMat2Zero N hN A i k * embedSU2InSUN N hN U k j = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk0 : k ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        have hk1 : k ≠ i1 := Finset.ne_of_mem_erase hk
        have hk2 : ¬ (k.1 < 2) := fun hlt => by
          have : k.1 = 0 ∨ k.1 = 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        simp [embedMat2Zero, hi, hk2]
    rw [hrest, add_zero]
    by_cases hj : j.1 < 2
    · simp [embedMat2Zero, embedSU2InSUN, hi, hj, i0, i1, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [embedMat2Zero, embedSU2InSUN, hi, hj, i0, i1]
  · simp [embedMat2Zero, hi]

lemma trace_embedMat2Zero {N : ℕ} (hN : 2 ≤ N) (M : Mat2C) :
    Matrix.trace (embedMat2Zero N hN M) = Matrix.trace M := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  unfold Matrix.trace Matrix.diag
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, Finset.mem_univ i1⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, embedMat2Zero N hN M k k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hk0 : k ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hk1 : k ≠ i1 := Finset.ne_of_mem_erase hk
      have hk2 : ¬ (k.1 < 2) := fun hlt => by
        have : k.1 = 0 ∨ k.1 = 1 := by omega
        rcases this with h0 | h1
        · exact hk0 (Fin.ext h0)
        · exact hk1 (Fin.ext h1)
      simp [embedMat2Zero, hk2]
  rw [hrest, add_zero, Fin.sum_univ_two]
  simp [embedMat2Zero, i0, i1]

/-! ### 2. Smooth `C²` Quintic Ramp and 4D Embedded Clutching Map -/

/-- Smooth `C²` quintic transition ramp `χ(t)` equal to `0` for `t ≤ 1/4` and `1` for `t ≥ 3/4`. -/
def clutchCutoff (t : ℝ) : ℝ :=
  let s := 2 * (t - 1 / 4)
  if s < 0 then 0 else if s < 1 then s ^ 3 * (10 - 15 * s + 6 * s ^ 2) else 1

lemma clutchCutoff_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : clutchCutoff t = 0 := by
  unfold clutchCutoff
  by_cases h : 2 * (t - 1 / 4) < 0
  · simp only [if_pos h]
  · have heq : 2 * (t - 1 / 4) = 0 := by linarith
    simp only [heq, lt_irrefl, ↓reduceIte, show (0 : ℝ) < 1 by norm_num]; norm_num

lemma clutchCutoff_one_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : clutchCutoff t = 1 := by
  unfold clutchCutoff
  have h1 : ¬ (2 * (t - 1 / 4) < 0) := by linarith
  have h2 : ¬ (2 * (t - 1 / 4) < 1) := by linarith
  simp only [if_neg h1, if_neg h2]

theorem contDiff_clutchCutoff : ContDiff ℝ 2 clutchCutoff := by
  let ramp : ℝ → ℝ := fun s =>
    if s < 0 then 0 else if s < 1 then s ^ 3 * (10 - 15 * s + 6 * s ^ 2) else 1
  have hramp : ContDiff ℝ 2 ramp := by
    rw [contDiff_iff_contDiffAt]; intro s
    by_cases hs : s < 1
    · let gL : ℝ → ℝ := fun u =>
        if u < 1 then (1 - u) ^ (2 + 1) * (10 - 15 * (1 - u) + 6 * (1 - u) ^ 2) else 0
      have hgL : ContDiff ℝ 2 gL :=
        contDiff_pow_succ_mul_cutoff 2 (by fun_prop : ContDiff ℝ 2 (fun u : ℝ =>
          10 - 15 * (1 - u) + 6 * (1 - u) ^ 2)).contDiffOn
      have hEv : ramp =ᶠ[𝓝 s] fun t => gL (1 - t) := by
        filter_upwards [Iio_mem_nhds hs] with t (ht : t < 1)
        simp only [ramp, gL, if_pos ht]
        by_cases ht0 : t < 0
        · have hnot : ¬ (1 - t < 1) := by linarith
          simp [ht0, hnot]
        · rcases lt_or_eq_of_le (not_lt.mp ht0) with hpos | rfl
          · have hlt : 1 - t < 1 := by linarith
            simp [ht0, hlt]
          · simp
      exact (hgL.comp (contDiff_const.sub contDiff_id)).contDiffAt.congr_of_eventuallyEq hEv
    · have hs0 : 0 < s := by linarith
      let gR : ℝ → ℝ := fun t =>
        1 - (if t < 1 then (1 - t) ^ (2 + 1) * (1 + 3 * t + 6 * t ^ 2) else 0)
      have hgR : ContDiff ℝ 2 gR :=
        contDiff_const.sub (contDiff_pow_succ_mul_cutoff 2
          (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => 1 + 3 * t + 6 * t ^ 2)).contDiffOn)
      have hEv : ramp =ᶠ[𝓝 s] gR := by
        filter_upwards [Ioi_mem_nhds hs0] with t (ht : 0 < t)
        simp only [ramp, gR, if_neg (not_lt.mpr ht.le)]
        by_cases ht1 : t < 1
        · simp only [if_pos ht1]; ring
        · simp [ht1]
      exact hgR.contDiffAt.congr_of_eventuallyEq hEv
  exact hramp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Embedded `SU(2) ↪ SU(N)` clutching map `U_k(x) = embedSU2InSUN N hN (periodicHedgehog k (tail x))`
independent of `x₀` and strictly `ℤ³`-periodic in `(x₁, x₂, x₃)`. -/
def clutchingMap4D (N : ℕ) (hN : 2 ≤ N) (k : ℤ) (x : Fin 4 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  embedSU2InSUN N hN (periodicHedgehog k (Fin.tail x))

lemma clutchingMap4D_mem_SU {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (x : Fin 4 → ℝ) :
    clutchingMap4D N hN k x ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
  embedSU2InSUN_mem_SU hN (isSU2_periodicHedgehog k (Fin.tail x))

lemma contDiff_clutchingMap4D {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    ContDiff ℝ 3 (clutchingMap4D N hN k) := by
  have htail : ContDiff ℝ 3 (fun x : Fin 4 → ℝ => Fin.tail x) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  have hph : ContDiff ℝ 3 (fun x : Fin 4 → ℝ => periodicHedgehog k (Fin.tail x)) :=
    (contDiff_periodicHedgehog k).comp htail
  apply contDiff_matrix; intro i j
  unfold clutchingMap4D embedSU2InSUN
  by_cases hi : i.1 < 2
  · simp only [dif_pos hi]
    by_cases hj : j.1 < 2
    · simp only [dif_pos hj]
      exact (matEntryCLM4 2 ℂ ⟨i.1, hi⟩ ⟨j.1, hj⟩).contDiff.comp hph
    · simp only [dif_neg hj]; exact contDiff_const
  · simp only [dif_neg hi]; exact contDiff_const

lemma partialDeriv4_clutchingMap4D_zero {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (x : Fin 4 → ℝ) :
    partialDeriv4 (clutchingMap4D N hN k) 0 x = 0 := by
  rw [partialDeriv4_eq_coordDeriv ((contDiff_clutchingMap4D hN k).differentiable (by norm_num) x) 0]
  ext i j; unfold coordDeriv clutchingMap4D
  have hconst : (fun t : ℝ => embedSU2InSUN N hN
      (periodicHedgehog k (Fin.tail (Function.update x 0 (x 0 + t)))) i j) =
      fun _ => embedSU2InSUN N hN (periodicHedgehog k (Fin.tail x)) i j := by
    funext t
    have htail : Fin.tail (Function.update x 0 (x 0 + t)) = Fin.tail x := by
      ext a; simp [Fin.tail]
    rw [htail]
  rw [hconst, deriv_const]; rfl

lemma partialDeriv4_clutchingMap4D_succ {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (j : Fin 3)
    (x : Fin 4 → ℝ) :
    partialDeriv4 (clutchingMap4D N hN k) j.succ x =
      embedMat2Zero N hN (partialDeriv (periodicHedgehog k) j (Fin.tail x)) := by
  let htailL : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun a : Fin 3 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a.succ
  have hph_fd := ((contDiff_periodicHedgehog k).differentiable (by norm_num) (Fin.tail x)).hasFDerivAt
  have hcomp_fd : HasFDerivAt (fun z : Fin 4 → ℝ => periodicHedgehog k (Fin.tail z))
      ((fderiv ℝ (periodicHedgehog k) (Fin.tail x)).comp htailL) x :=
    hph_fd.comp x htailL.hasFDerivAt
  have htail_e : htailL (Pi.single j.succ (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    ext a; simp only [htailL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply]
    by_cases h : a = j
    · subst h; simp
    · have : a.succ ≠ j.succ := fun heq => h (Fin.succ_injective _ heq)
      simp [h, this]
  ext a b
  have hent : HasFDerivAt (fun z => clutchingMap4D N hN k z a b)
      ((matEntryCLM4 N ℂ a b).comp (fderiv ℝ (clutchingMap4D N hN k) x)) x :=
    (matEntryCLM4 N ℂ a b).hasFDerivAt.comp x
      ((contDiff_clutchingMap4D hN k).differentiable (by norm_num) x).hasFDerivAt
  change (fderiv ℝ (clutchingMap4D N hN k) x (Pi.single j.succ 1)) a b = _
  have h2 : (fderiv ℝ (clutchingMap4D N hN k) x (Pi.single j.succ 1)) a b =
      partialDeriv4 (fun z => clutchingMap4D N hN k z a b) j.succ x := by
    rw [partialDeriv4_of_hasFDerivAt hent j.succ]; rfl
  rw [h2]
  unfold clutchingMap4D embedSU2InSUN embedMat2Zero
  by_cases ha : a.1 < 2
  · simp only [dif_pos ha]
    by_cases hb : b.1 < 2
    · simp only [dif_pos hb]
      have h3 : HasFDerivAt (fun z => periodicHedgehog k (Fin.tail z) ⟨a.1, ha⟩ ⟨b.1, hb⟩)
          ((matEntryCLM4 2 ℂ ⟨a.1, ha⟩ ⟨b.1, hb⟩).comp
            ((fderiv ℝ (periodicHedgehog k) (Fin.tail x)).comp htailL)) x :=
        (matEntryCLM4 2 ℂ ⟨a.1, ha⟩ ⟨b.1, hb⟩).hasFDerivAt.comp x hcomp_fd
      rw [partialDeriv4_of_hasFDerivAt h3 j.succ]
      change (fderiv ℝ (periodicHedgehog k) (Fin.tail x) (htailL (Pi.single j.succ 1)))
        ⟨a.1, ha⟩ ⟨b.1, hb⟩ = _
      rw [htail_e]; rfl
    · simp only [dif_neg hb, partialDeriv4_const]
  · simp only [dif_neg ha, partialDeriv4_const]

lemma trace_mc_su2_eq_zero {g : (Fin 3 → ℝ) → Mat2C} {y : Fin 3 → ℝ}
    (hg_su : ∀ z, IsSU2 (g z)) (hg_d : DifferentiableAt ℝ g y) (j : Fin 3) :
    Matrix.trace (partialDeriv g j y * (g y)ᴴ) = 0 := by
  have hadj : (g y)ᴴ = !![g y 1 1, -g y 0 1; -g y 1 0, g y 0 0] := by
    have hinv : g y * !![g y 1 1, -g y 0 1; -g y 1 0, g y 0 0] = 1 := by
      have hdet : g y 0 0 * g y 1 1 - g y 0 1 * g y 1 0 = 1 := by
        have := (hg_su y).2; rwa [Matrix.det_fin_two] at this
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · exact hdet
      · ring
      · ring
      · linear_combination hdet
    have hL := (hg_su y).1
    calc (g y)ᴴ = (g y)ᴴ * (g y * !![g y 1 1, -g y 0 1; -g y 1 0, g y 0 0]) := by
            rw [hinv, Matrix.mul_one]
      _ = ((g y)ᴴ * g y) * !![g y 1 1, -g y 0 1; -g y 1 0, g y 0 0] := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.one_mul]
  have hdet_d : partialDeriv (fun z => g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0) j y = 0 := by
    have hconst : (fun z => g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0) = fun _ => (1 : ℂ) := by
      funext z; have := (hg_su z).2; rwa [Matrix.det_fin_two] at this
    rw [hconst]; simp [partialDeriv]
  have he : ∀ a b : Fin 2, DifferentiableAt ℝ (fun z => g z a b) y := fun a b =>
    ((matEntryCLM4 2 ℂ a b).hasFDerivAt.comp y hg_d.hasFDerivAt).differentiableAt
  have hpe : ∀ a b : Fin 2, partialDeriv (fun z => g z a b) j y = partialDeriv g j y a b := fun a b => by
    have h : HasFDerivAt (fun z => g z a b)
        ((matEntryCLM4 2 ℂ a b).comp (fderiv ℝ g y)) y :=
      (matEntryCLM4 2 ℂ a b).hasFDerivAt.comp y hg_d.hasFDerivAt
    rw [partialDeriv_of_hasFDerivAt h j]; rfl
  have hexp : partialDeriv (fun z => g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0) j y =
      partialDeriv g j y 0 0 * g y 1 1 + g y 0 0 * partialDeriv g j y 1 1 -
      (partialDeriv g j y 0 1 * g y 1 0 + g y 0 1 * partialDeriv g j y 1 0) := by
    have h1 : HasFDerivAt (fun z => g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0) _ y :=
      ((he 0 0).hasFDerivAt.mul (he 1 1).hasFDerivAt).fun_sub
        ((he 0 1).hasFDerivAt.mul (he 1 0).hasFDerivAt)
    rw [partialDeriv_of_hasFDerivAt h1 j]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hpe' : ∀ a b : Fin 2, fderiv ℝ (fun z => g z a b) y (Pi.single j 1) =
        partialDeriv g j y a b := hpe
    rw [hpe' 1 1, hpe' 0 0, hpe' 1 0, hpe' 0 1]
    ring
  rw [hadj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(hdet_d.symm.trans hexp)

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
