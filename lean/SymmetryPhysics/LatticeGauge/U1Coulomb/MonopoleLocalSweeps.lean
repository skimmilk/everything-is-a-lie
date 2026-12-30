/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopolePolymerGeometry

/-!
# Zero-Leakage Coordinate Sweeps on the Free-Boundary 4D Box `Λ_N`

Provides the exact downward (`sweepDown`, `projDown`) and upward (`sweepUp`) coordinate sweep
operators on 3-cochains of the free-boundary 4D box `Λ_N = [0, N - 1]^4` (`H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`),
together with their coboundary identities (`bd_sweepDown`, `bd_sweepUp`) and `L¹`/`L^∞` bounds
(`abs_sweepDown_le`, `abs_sweepUp_le`, `sum_abs_projDown_le`).
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

section CoordinateSweeps

/-- Insert direction `μ ∉ p.dir` into a 2-cell `p` at coordinate height `t` (`t + 1 < N`). -/
def boxInsert3At {N : ℕ} (p : BoxCell (isoL N) 2) (μ : Fin 4) (hμ : μ ∉ p.1.1.1)
    (t : ℕ) (ht : t + 1 < N) : BoxCell (isoL N) 3 :=
  ⟨(⟨insert μ p.1.1.1, card_insert_of_not_mem p.1.1.2 hμ⟩,
    Function.update p.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩),
    fun ν hν => by
      dsimp only [isoL] at hν ⊢
      rcases Finset.mem_insert.mp hν with rfl | hν'
      · simpa using ht
      · have hne : ν ≠ μ := fun h => hμ (h ▸ hν')
        simpa [Function.update_of_ne hne] using p.2 ν hν'⟩

/-- Shift coordinate `μ` of a 3-cell `c` to `t` (`t + 1 < N`). -/
def boxShift3At {N : ℕ} (c : BoxCell (isoL N) 3) (μ : Fin 4) (t : ℕ) (ht : t + 1 < N) :
    BoxCell (isoL N) 3 :=
  ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), fun ν hν => by
    dsimp only [isoL] at hν ⊢
    by_cases hEq : ν = μ
    · subst hEq; simpa using ht
    · simpa [Function.update_of_ne hEq] using c.2 ν hν⟩

private lemma orientSign_sweep_cancel (μ ν : Fin 4) (hne : ν ≠ μ) :
    orientSign ν (Finset.univ.erase μ) * (-orientSign μ (insert μ ((Finset.univ.erase μ).erase ν))) =
      orientSign μ Finset.univ * orientSign ν Finset.univ := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | decide

lemma orientSign_sq_eq_one (μ : Fin 4) (I : Finset (Fin 4)) :
    orientSign μ I * orientSign μ I = 1 := by
  unfold orientSign; rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num

/-- Parameterized downward sweep along coordinate `μ` from `hi` down to `lo`. -/
def sweepDown {N : ℕ} (μ : Fin 4) (lo hi : ℕ) (truncLo : Bool)
    (ρ : BCochain ℤ (isoL N) 3) : BCochain ℤ (isoL N) 2 := fun p =>
  if hμ : μ ∉ p.1.1.1 then
    if (if truncLo then lo < (p.1.2 μ).val else True) then
      -orientSign μ (insert μ p.1.1.1) *
        ∑ t ∈ Finset.Icc (p.1.2 μ).val hi, if ht : t + 1 < N then ρ (boxInsert3At p μ hμ t ht) else 0
    else 0
  else 0

/-- Residual 3-cochain on the `x_μ = lo` hyperplane after a truncated downward sweep. -/
def projDown {N : ℕ} (μ : Fin 4) (lo hi : ℕ) (ρ : BCochain ℤ (isoL N) 3) : BCochain ℤ (isoL N) 3 := fun c =>
  if μ ∈ c.1.1.1 ∧ (c.1.2 μ).val = lo then
    ∑ t ∈ Finset.Icc lo hi, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0
  else 0

/-- Exact coboundary identity for `sweepDown` on closed 3-cochains. -/
theorem bd_sweepDown {N : ℕ} (μ : Fin 4) (lo hi : ℕ) (truncLo : Bool)
    {ρ : BCochain ℤ (isoL N) 3} (hClosed : bd ℤ (isoL N) 3 ρ = 0)
    (hHi : hi + 1 < N)
    (hSuppIn : ∀ c : BoxCell (isoL N) 3, μ ∈ c.1.1.1 → ρ c ≠ 0 →
      (if truncLo then lo ≤ (c.1.2 μ).val else True) ∧ (c.1.2 μ).val ≤ hi)
    (hSuppOut : ∀ c : BoxCell (isoL N) 3, μ ∉ c.1.1.1 → ρ c ≠ 0 →
      (if truncLo then lo < (c.1.2 μ).val else True) ∧ (c.1.2 μ).val ≤ hi) :
    bd ℤ (isoL N) 2 (sweepDown μ lo hi truncLo ρ) =
      ρ - (if truncLo then projDown μ lo hi ρ else 0) := by
  ext c
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Int.cast_id]
  by_cases hμ : μ ∈ c.1.1.1
  · rw [Finset.sum_eq_single μ (fun ν _ hne => by
      by_cases hν : ν ∈ c.1.1.1
      · rw [dif_pos hν]
        have hInP : μ ∈ (boxFacePlus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨hne.symm, hμ⟩
        have hInM : μ ∈ (boxFaceMinus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨hne.symm, hμ⟩
        simp [sweepDown, hInP, hInM]
      · rw [dif_neg hν]) (fun h => absurd (Finset.mem_univ μ) h), dif_pos hμ]
    have hNotP : μ ∉ (boxFacePlus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
    have hNotM : μ ∉ (boxFaceMinus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
    have hIns : insert μ (c.1.1.1.erase μ) = c.1.1.1 := Finset.insert_erase hμ
    have hPval : ((boxFacePlus c μ hμ).1.2 μ).val = (c.1.2 μ).val + 1 := boxStep_self _ _ _
    have hMval : ((boxFaceMinus c μ hμ).1.2 μ).val = (c.1.2 μ).val := rfl
    have hEqBox : ∀ (t : ℕ) (ht : t + 1 < N),
        boxInsert3At (boxFacePlus c μ hμ) μ hNotP t ht = boxShift3At c μ t ht ∧
        boxInsert3At (boxFaceMinus c μ hμ) μ hNotM t ht = boxShift3At c μ t ht := fun t ht =>
      ⟨boxCell_ext hIns fun ν => by by_cases hν : ν = μ <;> simp [boxInsert3At, boxShift3At, boxFacePlus, boxStep, hν],
       boxCell_ext hIns fun ν => by by_cases hν : ν = μ <;> simp [boxInsert3At, boxShift3At, boxFaceMinus, hν]⟩
    have hSelf : boxShift3At c μ (c.1.2 μ).val (c.2 μ hμ) = c :=
      boxCell_ext rfl fun ν => if hν : ν = μ then hν ▸ by simp [boxShift3At] else by simp [boxShift3At]
    have hSplit : ∀ (a : ℕ), a ≤ hi →
        (∑ t ∈ Finset.Icc a hi, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0) =
        (if ha : a + 1 < N then ρ (boxShift3At c μ a ha) else 0) +
          ∑ t ∈ Finset.Icc (a + 1) hi, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 := fun a ha => by
      have hU : Finset.Icc a hi = insert a (Finset.Icc (a + 1) hi) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hU, Finset.sum_insert (by simp)]
    have hS1 : (∑ t ∈ Finset.Icc ((boxFacePlus c μ hμ).1.2 μ).val hi,
          if ht : t + 1 < N then ρ (boxInsert3At (boxFacePlus c μ hμ) μ hNotP t ht) else 0) =
        ∑ t ∈ Finset.Icc ((c.1.2 μ).val + 1) hi, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 := by
      rw [hPval]; exact Finset.sum_congr rfl fun t _ => by split_ifs with ht; (rw [(hEqBox t ht).1]); rfl
    have hS2 : (∑ t ∈ Finset.Icc ((boxFaceMinus c μ hμ).1.2 μ).val hi,
          if ht : t + 1 < N then ρ (boxInsert3At (boxFaceMinus c μ hμ) μ hNotM t ht) else 0) =
        ∑ t ∈ Finset.Icc (c.1.2 μ).val hi, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 := by
      rw [hMval]; exact Finset.sum_congr rfl fun t _ => by split_ifs with ht; (rw [(hEqBox t ht).2]); rfl
    have hDirP : insert μ (boxFacePlus c μ hμ).1.1.1 = c.1.1.1 := hIns
    have hDirM : insert μ (boxFaceMinus c μ hμ).1.1.1 = c.1.1.1 := hIns
    unfold sweepDown
    rw [dif_pos hNotP, dif_pos hNotM, hS1, hS2, hDirP, hDirM, hPval, hMval]
    cases truncLo
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, sub_zero]
      by_cases hLe : (c.1.2 μ).val ≤ hi
      · rw [hSplit (c.1.2 μ).val hLe, dif_pos (c.2 μ hμ), hSelf]
        have hSq := orientSign_sq_eq_one μ c.1.1.1; linear_combination ρ c * hSq
      · have hZero : ρ c = 0 := by by_contra hne; exact hLe (hSuppIn c hμ hne).2
        rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), hZero]; simp
    · simp only [↓reduceIte, projDown, hμ, true_and]
      by_cases hGt : lo < (c.1.2 μ).val
      · have hNeLo : (c.1.2 μ).val ≠ lo := by omega
        rw [if_pos (by omega), if_pos hGt, if_neg hNeLo, sub_zero]
        by_cases hLe : (c.1.2 μ).val ≤ hi
        · rw [hSplit (c.1.2 μ).val hLe, dif_pos (c.2 μ hμ), hSelf]
          have hSq := orientSign_sq_eq_one μ c.1.1.1; linear_combination ρ c * hSq
        · have hZero : ρ c = 0 := by by_contra hne; exact hLe (hSuppIn c hμ hne).2
          rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), hZero]; simp
      · by_cases hEqLo : (c.1.2 μ).val = lo
        · rw [if_pos (by omega), if_neg (by omega), if_pos hEqLo, sub_zero, hEqLo]
          by_cases hLoHi : lo ≤ hi
          · rw [hSplit lo hLoHi, dif_pos (by omega)]
            have hC0 : boxShift3At c μ lo (by omega) = c := by
              have h := hSelf; convert h using 2; exact hEqLo.symm
            rw [hC0]
            have hSq := orientSign_sq_eq_one μ c.1.1.1
            linear_combination -(∑ t ∈ Finset.Icc (lo + 1) hi, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0) * hSq
          · have hZero : ρ c = 0 := by by_contra hne; exact hLoHi (hEqLo ▸ (hSuppIn c hμ hne).2)
            rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), hZero]; simp
        · have hZero : ρ c = 0 := by by_contra hne; have := (hSuppIn c hμ hne).1; simp at this; omega
          rw [if_neg (by omega), if_neg (by omega), if_neg hEqLo, hZero]; simp
  · have hProj0 : (if truncLo then projDown μ lo hi ρ else 0) c = 0 := by
      cases truncLo <;> simp [projDown, hμ]
    rw [hProj0, sub_zero]
    have hDirEq : c.1.1.1 = Finset.univ.erase μ := by
      have hEqM : μ = missingDir c := by by_contra hne; exact hμ ((mem_dir_iff_ne_missingDir c μ).mpr hne)
      ext ν; simp [mem_dir_iff_ne_missingDir, hEqM]
    by_cases hActive : if truncLo then lo < (c.1.2 μ).val else True
    · have hTerm : ∀ ν : Fin 4, (if hν : ν ∈ c.1.1.1 then
          orientSign ν c.1.1.1 * (sweepDown μ lo hi truncLo ρ (boxFacePlus c ν hν) -
            sweepDown μ lo hi truncLo ρ (boxFaceMinus c ν hν)) else 0) =
          ∑ t ∈ Finset.Icc (c.1.2 μ).val hi, if ht : t + 1 < N then
            if hν : ν ∈ c.1.1.1 then
              orientSign ν c.1.1.1 * (-orientSign μ (insert μ (c.1.1.1.erase ν))) *
                (ρ (boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht) -
                 ρ (boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht))
            else 0 else 0 := fun ν => by
        by_cases hν : ν ∈ c.1.1.1
        · have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
          have hNotP : μ ∉ (boxFacePlus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
          have hNotM : μ ∉ (boxFaceMinus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
          have hPμ : ((boxFacePlus c ν hν).1.2 μ).val = (c.1.2 μ).val := by simp [boxFacePlus, boxStep_ne _ _ hne.symm]
          have hMμ : ((boxFaceMinus c ν hν).1.2 μ).val = (c.1.2 μ).val := rfl
          rw [dif_pos hν]; unfold sweepDown
          rw [dif_pos hNotP, dif_pos hNotM, hPμ, hMμ, if_pos hActive, if_pos hActive]
          change orientSign ν c.1.1.1 * ((-orientSign μ (insert μ (c.1.1.1.erase ν)) * _) -
            (-orientSign μ (insert μ (c.1.1.1.erase ν)) * _)) = _
          rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t + 1 < N
          · simp only [dif_pos ht, dif_pos hν]; ring
          · simp only [dif_neg ht, sub_self, mul_zero]
        · rw [dif_neg hν]; symm; exact Finset.sum_eq_zero fun t _ => by
            by_cases ht : t + 1 < N
            · rw [dif_pos ht, dif_neg hν]
            · rw [dif_neg ht]
      simp_rw [hTerm]; rw [Finset.sum_comm]
      let g : ℕ → ℤ := fun t => if ht : t < N then
        ρ ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; exact ht⟩), fun ν hν => by
          have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne] using c.2 ν hν⟩ else 0
      have hTele : ∀ t ∈ Finset.Icc (c.1.2 μ).val hi,
          (∑ ν : Fin 4, if ht : t + 1 < N then
            if hν : ν ∈ c.1.1.1 then
              orientSign ν c.1.1.1 * (-orientSign μ (insert μ (c.1.1.1.erase ν))) *
                (ρ (boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht) -
                 ρ (boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht))
            else 0 else 0) = g t - g (t + 1) := fun t htMem => by
        have ht : t + 1 < N := by have := (Finset.mem_Icc.mp htMem).2; omega
        let q : BoxCell (isoL N) 4 :=
          ⟨(⟨Finset.univ, by simp⟩, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), fun ν _ => by
            dsimp only [isoL]; by_cases hEq : ν = μ
            · subst hEq; simpa using ht
            · have hν : ν ∈ c.1.1.1 := by rw [hDirEq]; exact Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ ν⟩
              simpa [Function.update_of_ne hEq] using c.2 ν hν⟩
        have hBdQ := congrFun hClosed q
        simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hBdQ
        have hSignMul : ∀ ν : Fin 4, (if hν : ν ∈ c.1.1.1 then
            orientSign ν c.1.1.1 * (-orientSign μ (insert μ (c.1.1.1.erase ν))) *
              (ρ (boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht) -
               ρ (boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht)) else 0) =
            if ν = μ then 0 else orientSign μ Finset.univ *
              (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) := fun ν => by
          by_cases hEq : ν = μ
          · subst hEq; rw [dif_neg hμ, if_pos rfl]
          · have hν : ν ∈ c.1.1.1 := by rw [hDirEq]; exact Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ ν⟩
            rw [dif_pos hν, if_neg hEq]
            have hS := orientSign_sweep_cancel μ ν hEq
            have hFP : boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht =
                boxFacePlus q ν (Finset.mem_univ ν) :=
              boxCell_ext (by ext a; simp only [boxInsert3At, boxFacePlus, q, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, hDirEq]; by_cases ha : a = μ <;> by_cases hav : a = ν <;> simp [ha, hav, hEq, Ne.symm hEq])
                fun ρ' => by
                  by_cases h1 : ρ' = μ
                  · subst h1; simp [boxInsert3At, boxFacePlus, q, boxStep_ne _ _ (Ne.symm hEq)]
                  · by_cases h2 : ρ' = ν
                    · subst h2; simp [boxInsert3At, boxFacePlus, q, boxStep, h1]
                    · simp [boxInsert3At, boxFacePlus, q, boxStep, h1, h2]
            have hFM : boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht =
                boxFaceMinus q ν (Finset.mem_univ ν) :=
              boxCell_ext (by ext a; simp only [boxInsert3At, boxFaceMinus, q, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, hDirEq]; by_cases ha : a = μ <;> by_cases hav : a = ν <;> simp [ha, hav, hEq, Ne.symm hEq])
                fun ρ' => by by_cases h1 : ρ' = μ <;> simp [boxInsert3At, boxFaceMinus, q, h1]
            rw [hFP, hFM, hDirEq, hS]; change _ = orientSign μ Finset.univ * (orientSign ν Finset.univ * _); ring
        simp_rw [dif_pos ht, hSignMul]
        have hSum0 : (∑ ν : Fin 4, orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) = 0 := by
          simpa [q] using hBdQ
        have hSumSplit : (∑ ν : Fin 4, if ν = μ then 0 else orientSign μ Finset.univ *
            (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν))))) =
            orientSign μ Finset.univ * (∑ ν : Fin 4, orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) -
            orientSign μ Finset.univ * (orientSign μ q.1.1.1 * (ρ (boxFacePlus q μ (Finset.mem_univ μ)) - ρ (boxFaceMinus q μ (Finset.mem_univ μ)))) := by
          have hSub : (∑ ν : Fin 4, if ν = μ then 0 else orientSign μ Finset.univ *
              (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν))))) =
              ∑ ν ∈ Finset.univ.erase μ, orientSign μ Finset.univ *
                (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), if_pos rfl, zero_add]
            exact Finset.sum_congr rfl fun ν hν => if_neg (Finset.mem_erase.mp hν).1
          rw [hSub, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]; ring
        rw [hSumSplit, hSum0, mul_zero, zero_sub]
        have hFaceM : boxFaceMinus q μ (Finset.mem_univ μ) = ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), fun ν hν => by
            have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne] using c.2 ν hν⟩ :=
          boxCell_ext (by simp [boxFaceMinus, q, hDirEq]) fun _ => rfl
        have hFaceP : boxFacePlus q μ (Finset.mem_univ μ) = ⟨(c.1.1, Function.update c.1.2 μ ⟨t + 1, by dsimp only [isoL]; exact ht⟩), fun ν hν => by
            have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne] using c.2 ν hν⟩ :=
          boxCell_ext (by simp [boxFacePlus, q, hDirEq]) fun ρ' => by
            by_cases h1 : ρ' = μ <;> simp [boxFacePlus, q, boxStep, h1]
        rw [hFaceM, hFaceP]; dsimp only [g]; rw [dif_pos (show t < N by omega), dif_pos ht]
        have hSq := orientSign_sq_eq_one μ Finset.univ
        change -(orientSign μ Finset.univ * (orientSign μ Finset.univ * _)) = _
        linear_combination -(ρ ⟨(c.1.1, Function.update c.1.2 μ ⟨t + 1, by dsimp only [isoL]; exact ht⟩), _⟩ -
          ρ ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), _⟩) * hSq
      rw [Finset.sum_congr rfl hTele]
      by_cases hLe : (c.1.2 μ).val ≤ hi
      · have hTsum : ∀ k : ℕ, (∑ t ∈ Finset.Icc (c.1.2 μ).val ((c.1.2 μ).val + k), (g t - g (t + 1))) =
            g (c.1.2 μ).val - g ((c.1.2 μ).val + k + 1) := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            have hIcc : Finset.Icc (c.1.2 μ).val ((c.1.2 μ).val + (k + 1)) =
                insert ((c.1.2 μ).val + k + 1) (Finset.Icc (c.1.2 μ).val ((c.1.2 μ).val + k)) := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih, add_assoc]; ring
        have hEqK : hi = (c.1.2 μ).val + (hi - (c.1.2 μ).val) := by omega
        rw [hEqK, hTsum (hi - (c.1.2 μ).val), ← hEqK]
        have hTop0 : g (hi + 1) = 0 := by
          dsimp only [g]; rw [dif_pos hHi]; by_contra hne
          have h1 := (hSuppOut ⟨(c.1.1, Function.update c.1.2 μ ⟨hi + 1, by dsimp only [isoL]; exact hHi⟩), fun ν hν => by
            have hne' : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne'] using c.2 ν hν⟩ hμ hne).2
          simp at h1
        have hBot : g (c.1.2 μ).val = ρ c := by
          dsimp only [g]; rw [dif_pos (c.1.2 μ).isLt]
          congr 1; exact boxCell_ext rfl fun ν => by
            by_cases hν : ν = μ
            · subst hν; simp
            · simp [Function.update_of_ne hν]
        rw [hTop0, hBot, sub_zero]
      · have hZero : ρ c = 0 := by by_contra hne; exact hLe (hSuppOut c hμ hne).2
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hZero]
    · have hZero : ρ c = 0 := by by_contra hne; exact hActive (hSuppOut c hμ hne).1
      rw [hZero]; refine Finset.sum_eq_zero fun ν _ => ?_
      by_cases hν : ν ∈ c.1.1.1
      · have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
        have hNotP : μ ∉ (boxFacePlus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
        have hNotM : μ ∉ (boxFaceMinus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
        have hPμ : ((boxFacePlus c ν hν).1.2 μ).val = (c.1.2 μ).val := by simp [boxFacePlus, boxStep_ne _ _ hne.symm]
        have hMμ : ((boxFaceMinus c ν hν).1.2 μ).val = (c.1.2 μ).val := rfl
        rw [dif_pos hν]; unfold sweepDown
        rw [dif_pos hNotP, dif_pos hNotM, hPμ, hMμ, if_neg hActive, if_neg hActive, sub_self, mul_zero]
      · rw [dif_neg hν]

/-- Full upward sweep along coordinate `μ` from `lo` up to `N - 1`. -/
def sweepUp {N : ℕ} (μ : Fin 4) (lo : ℕ) (ρ : BCochain ℤ (isoL N) 3) : BCochain ℤ (isoL N) 2 := fun p =>
  if hμ : μ ∉ p.1.1.1 then
    if lo < (p.1.2 μ).val then
      orientSign μ (insert μ p.1.1.1) *
        ∑ t ∈ Finset.Ico lo (p.1.2 μ).val, if ht : t + 1 < N then ρ (boxInsert3At p μ hμ t ht) else 0
    else 0
  else 0

/-- Exact coboundary identity for `sweepUp` on closed 3-cochains. -/
theorem bd_sweepUp {N : ℕ} (μ : Fin 4) (lo : ℕ)
    {ρ : BCochain ℤ (isoL N) 3} (hClosed : bd ℤ (isoL N) 3 ρ = 0)
    (hSuppIn : ∀ c : BoxCell (isoL N) 3, μ ∈ c.1.1.1 → ρ c ≠ 0 → lo ≤ (c.1.2 μ).val)
    (hSuppOut : ∀ c : BoxCell (isoL N) 3, μ ∉ c.1.1.1 → ρ c ≠ 0 → lo < (c.1.2 μ).val) :
    bd ℤ (isoL N) 2 (sweepUp μ lo ρ) = ρ := by
  ext c; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_id]
  by_cases hμ : μ ∈ c.1.1.1
  · rw [Finset.sum_eq_single μ (fun ν _ hne => by
      by_cases hν : ν ∈ c.1.1.1
      · rw [dif_pos hν]
        have hInP : μ ∈ (boxFacePlus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨hne.symm, hμ⟩
        have hInM : μ ∈ (boxFaceMinus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨hne.symm, hμ⟩
        simp [sweepUp, hInP, hInM]
      · rw [dif_neg hν]) (fun h => absurd (Finset.mem_univ μ) h), dif_pos hμ]
    have hNotP : μ ∉ (boxFacePlus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
    have hNotM : μ ∉ (boxFaceMinus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
    have hIns : insert μ (c.1.1.1.erase μ) = c.1.1.1 := Finset.insert_erase hμ
    have hPval : ((boxFacePlus c μ hμ).1.2 μ).val = (c.1.2 μ).val + 1 := boxStep_self _ _ _
    have hMval : ((boxFaceMinus c μ hμ).1.2 μ).val = (c.1.2 μ).val := rfl
    have hEqBox : ∀ (t : ℕ) (ht : t + 1 < N),
        boxInsert3At (boxFacePlus c μ hμ) μ hNotP t ht = boxShift3At c μ t ht ∧
        boxInsert3At (boxFaceMinus c μ hμ) μ hNotM t ht = boxShift3At c μ t ht := fun t ht =>
      ⟨boxCell_ext hIns fun ν => by by_cases hν : ν = μ <;> simp [boxInsert3At, boxShift3At, boxFacePlus, boxStep, hν],
       boxCell_ext hIns fun ν => by by_cases hν : ν = μ <;> simp [boxInsert3At, boxShift3At, boxFaceMinus, hν]⟩
    have hSelf : boxShift3At c μ (c.1.2 μ).val (c.2 μ hμ) = c :=
      boxCell_ext rfl fun ν => if hν : ν = μ then hν ▸ by simp [boxShift3At] else by simp [boxShift3At]
    have hS1 : (∑ t ∈ Finset.Ico lo ((boxFacePlus c μ hμ).1.2 μ).val,
          if ht : t + 1 < N then ρ (boxInsert3At (boxFacePlus c μ hμ) μ hNotP t ht) else 0) =
        ∑ t ∈ Finset.Ico lo ((c.1.2 μ).val + 1), if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 := by
      rw [hPval]; exact Finset.sum_congr rfl fun t _ => by split_ifs with ht; (rw [(hEqBox t ht).1]); rfl
    have hS2 : (∑ t ∈ Finset.Ico lo ((boxFaceMinus c μ hμ).1.2 μ).val,
          if ht : t + 1 < N then ρ (boxInsert3At (boxFaceMinus c μ hμ) μ hNotM t ht) else 0) =
        ∑ t ∈ Finset.Ico lo (c.1.2 μ).val, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 := by
      rw [hMval]; exact Finset.sum_congr rfl fun t _ => by split_ifs with ht; (rw [(hEqBox t ht).2]); rfl
    have hDirP : insert μ (boxFacePlus c μ hμ).1.1.1 = c.1.1.1 := hIns
    have hDirM : insert μ (boxFaceMinus c μ hμ).1.1.1 = c.1.1.1 := hIns
    unfold sweepUp; rw [dif_pos hNotP, dif_pos hNotM, hS1, hS2, hDirP, hDirM, hPval, hMval]
    by_cases hGe : lo ≤ (c.1.2 μ).val
    · have hSplit : (∑ t ∈ Finset.Ico lo ((c.1.2 μ).val + 1), if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0) =
          ρ c + ∑ t ∈ Finset.Ico lo (c.1.2 μ).val, if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 := by
        have hU : Finset.Ico lo ((c.1.2 μ).val + 1) = insert (c.1.2 μ).val (Finset.Ico lo (c.1.2 μ).val) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hU, Finset.sum_insert (by simp), dif_pos (c.2 μ hμ), hSelf]
      rw [if_pos (by omega), hSplit]
      by_cases hGt : lo < (c.1.2 μ).val
      · rw [if_pos hGt]; have hSq := orientSign_sq_eq_one μ c.1.1.1; linear_combination ρ c * hSq
      · rw [if_neg hGt, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero, sub_zero]
        have hSq := orientSign_sq_eq_one μ c.1.1.1; linear_combination ρ c * hSq
    · have hZero : ρ c = 0 := by by_contra hne; exact hGe (hSuppIn c hμ hne)
      rw [if_neg (by omega), if_neg (by omega), hZero]; simp
  · have hDirEq : c.1.1.1 = Finset.univ.erase μ := by
      have hEqM : μ = missingDir c := by by_contra hne; exact hμ ((mem_dir_iff_ne_missingDir c μ).mpr hne)
      ext ν; simp [mem_dir_iff_ne_missingDir, hEqM]
    by_cases hGt : lo < (c.1.2 μ).val
    · have hTerm : ∀ ν : Fin 4, (if hν : ν ∈ c.1.1.1 then
          orientSign ν c.1.1.1 * (sweepUp μ lo ρ (boxFacePlus c ν hν) - sweepUp μ lo ρ (boxFaceMinus c ν hν)) else 0) =
          ∑ t ∈ Finset.Ico lo (c.1.2 μ).val, if ht : t + 1 < N then
            if hν : ν ∈ c.1.1.1 then
              orientSign ν c.1.1.1 * orientSign μ (insert μ (c.1.1.1.erase ν)) *
                (ρ (boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht) -
                 ρ (boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht))
            else 0 else 0 := fun ν => by
        by_cases hν : ν ∈ c.1.1.1
        · have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
          have hNotP : μ ∉ (boxFacePlus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
          have hNotM : μ ∉ (boxFaceMinus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
          have hPμ : ((boxFacePlus c ν hν).1.2 μ).val = (c.1.2 μ).val := by simp [boxFacePlus, boxStep_ne _ _ hne.symm]
          have hMμ : ((boxFaceMinus c ν hν).1.2 μ).val = (c.1.2 μ).val := rfl
          rw [dif_pos hν]; unfold sweepUp
          rw [dif_pos hNotP, dif_pos hNotM, hPμ, hMμ, if_pos hGt, if_pos hGt]
          change orientSign ν c.1.1.1 * ((orientSign μ (insert μ (c.1.1.1.erase ν)) * _) -
            (orientSign μ (insert μ (c.1.1.1.erase ν)) * _)) = _
          rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t + 1 < N
          · simp only [dif_pos ht, dif_pos hν]; ring
          · simp only [dif_neg ht, sub_self, mul_zero]
        · rw [dif_neg hν]; symm; exact Finset.sum_eq_zero fun t _ => by
            by_cases ht : t + 1 < N
            · rw [dif_pos ht, dif_neg hν]
            · rw [dif_neg ht]
      simp_rw [hTerm]; rw [Finset.sum_comm]
      let g : ℕ → ℤ := fun t => if ht : t < N then
        ρ ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; exact ht⟩), fun ν hν => by
          have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne] using c.2 ν hν⟩ else 0
      have hTele : ∀ t ∈ Finset.Ico lo (c.1.2 μ).val,
          (∑ ν : Fin 4, if ht : t + 1 < N then
            if hν : ν ∈ c.1.1.1 then
              orientSign ν c.1.1.1 * orientSign μ (insert μ (c.1.1.1.erase ν)) *
                (ρ (boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht) -
                 ρ (boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht))
            else 0 else 0) = g (t + 1) - g t := fun t htMem => by
        have ht : t + 1 < N := by have := (Finset.mem_Ico.mp htMem).2; have := (c.1.2 μ).isLt; dsimp only [isoL] at this; omega
        let q : BoxCell (isoL N) 4 :=
          ⟨(⟨Finset.univ, by simp⟩, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), fun ν _ => by
            dsimp only [isoL]; by_cases hEq : ν = μ
            · subst hEq; simpa using ht
            · have hν : ν ∈ c.1.1.1 := by rw [hDirEq]; exact Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ ν⟩
              simpa [Function.update_of_ne hEq] using c.2 ν hν⟩
        have hBdQ := congrFun hClosed q
        simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hBdQ
        have hSignMul : ∀ ν : Fin 4, (if hν : ν ∈ c.1.1.1 then
            orientSign ν c.1.1.1 * orientSign μ (insert μ (c.1.1.1.erase ν)) *
              (ρ (boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht) -
               ρ (boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht)) else 0) =
            if ν = μ then 0 else -orientSign μ Finset.univ *
              (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) := fun ν => by
          by_cases hEq : ν = μ
          · subst hEq; rw [dif_neg hμ, if_pos rfl]
          · have hν : ν ∈ c.1.1.1 := by rw [hDirEq]; exact Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ ν⟩
            rw [dif_pos hν, if_neg hEq]
            have hS := orientSign_sweep_cancel μ ν hEq
            have hFP : boxInsert3At (boxFacePlus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht =
                boxFacePlus q ν (Finset.mem_univ ν) :=
              boxCell_ext (by ext a; simp only [boxInsert3At, boxFacePlus, q, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, hDirEq]; by_cases ha : a = μ <;> by_cases hav : a = ν <;> simp [ha, hav, hEq, Ne.symm hEq])
                fun ρ' => by
                  by_cases h1 : ρ' = μ
                  · subst h1; simp [boxInsert3At, boxFacePlus, q, boxStep_ne _ _ (Ne.symm hEq)]
                  · by_cases h2 : ρ' = ν
                    · subst h2; simp [boxInsert3At, boxFacePlus, q, boxStep, h1]
                    · simp [boxInsert3At, boxFacePlus, q, boxStep, h1, h2]
            have hFM : boxInsert3At (boxFaceMinus c ν hν) μ (fun h => hμ (Finset.mem_of_mem_erase h)) t ht =
                boxFaceMinus q ν (Finset.mem_univ ν) :=
              boxCell_ext (by ext a; simp only [boxInsert3At, boxFaceMinus, q, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, hDirEq]; by_cases ha : a = μ <;> by_cases hav : a = ν <;> simp [ha, hav, hEq, Ne.symm hEq])
                fun ρ' => by by_cases h1 : ρ' = μ <;> simp [boxInsert3At, boxFaceMinus, q, h1]
            rw [hFP, hFM, hDirEq]; change _ = -orientSign μ Finset.univ * (orientSign ν Finset.univ * _)
            linear_combination -(ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν))) * hS
        simp_rw [dif_pos ht, hSignMul]
        have hSum0 : (∑ ν : Fin 4, orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) = 0 := by
          simpa [q] using hBdQ
        have hSumSplit : (∑ ν : Fin 4, if ν = μ then 0 else -orientSign μ Finset.univ *
            (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν))))) =
            -orientSign μ Finset.univ * (∑ ν : Fin 4, orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) +
            orientSign μ Finset.univ * (orientSign μ q.1.1.1 * (ρ (boxFacePlus q μ (Finset.mem_univ μ)) - ρ (boxFaceMinus q μ (Finset.mem_univ μ)))) := by
          have hSub : (∑ ν : Fin 4, if ν = μ then 0 else -orientSign μ Finset.univ *
              (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν))))) =
              ∑ ν ∈ Finset.univ.erase μ, -orientSign μ Finset.univ *
                (orientSign ν q.1.1.1 * (ρ (boxFacePlus q ν (Finset.mem_univ ν)) - ρ (boxFaceMinus q ν (Finset.mem_univ ν)))) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), if_pos rfl, zero_add]
            exact Finset.sum_congr rfl fun ν hν => if_neg (Finset.mem_erase.mp hν).1
          rw [hSub, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]; ring
        rw [hSumSplit, hSum0, mul_zero, zero_add]
        have hFaceM : boxFaceMinus q μ (Finset.mem_univ μ) = ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), fun ν hν => by
            have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne] using c.2 ν hν⟩ :=
          boxCell_ext (by simp [boxFaceMinus, q, hDirEq]) fun _ => rfl
        have hFaceP : boxFacePlus q μ (Finset.mem_univ μ) = ⟨(c.1.1, Function.update c.1.2 μ ⟨t + 1, by dsimp only [isoL]; exact ht⟩), fun ν hν => by
            have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne] using c.2 ν hν⟩ :=
          boxCell_ext (by simp [boxFacePlus, q, hDirEq]) fun ρ' => by
            by_cases h1 : ρ' = μ <;> simp [boxFacePlus, q, boxStep, h1]
        rw [hFaceM, hFaceP]; dsimp only [g]; rw [dif_pos ht, dif_pos (show t < N by omega)]
        have hSq := orientSign_sq_eq_one μ Finset.univ
        change orientSign μ Finset.univ * (orientSign μ Finset.univ * _) = _
        linear_combination (ρ ⟨(c.1.1, Function.update c.1.2 μ ⟨t + 1, by dsimp only [isoL]; exact ht⟩), _⟩ -
          ρ ⟨(c.1.1, Function.update c.1.2 μ ⟨t, by dsimp only [isoL]; omega⟩), _⟩) * hSq
      rw [Finset.sum_congr rfl hTele]
      have hTsum : ∀ k : ℕ, (∑ t ∈ Finset.Ico lo (lo + k), (g (t + 1) - g t)) = g (lo + k) - g lo := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
            ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih, add_assoc]; ring
      have hEqK : (c.1.2 μ).val = lo + ((c.1.2 μ).val - lo) := by omega
      rw [hEqK, hTsum ((c.1.2 μ).val - lo), ← hEqK]
      have hLo0 : g lo = 0 := by
        have hLoLt : lo < N := by have := (c.1.2 μ).isLt; dsimp only [isoL] at this; omega
        dsimp only [g]; rw [dif_pos hLoLt]; by_contra hne
        have h1 := hSuppOut ⟨(c.1.1, Function.update c.1.2 μ ⟨lo, by dsimp only [isoL]; exact hLoLt⟩), fun ν hν => by
          have hne' : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [Function.update_of_ne hne'] using c.2 ν hν⟩ hμ hne
        simp at h1
      have hTop : g (c.1.2 μ).val = ρ c := by
        dsimp only [g]; rw [dif_pos (c.1.2 μ).isLt]
        congr 1; exact boxCell_ext rfl fun ν => by
          by_cases hν : ν = μ
          · subst hν; simp
          · simp [Function.update_of_ne hν]
      rw [hLo0, hTop, sub_zero]
    · have hZero : ρ c = 0 := by by_contra hne; exact hGt (hSuppOut c hμ hne)
      rw [hZero]; refine Finset.sum_eq_zero fun ν _ => ?_
      by_cases hν : ν ∈ c.1.1.1
      · have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
        have hNotP : μ ∉ (boxFacePlus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
        have hNotM : μ ∉ (boxFaceMinus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
        have hPμ : ((boxFacePlus c ν hν).1.2 μ).val = (c.1.2 μ).val := by simp [boxFacePlus, boxStep_ne _ _ hne.symm]
        have hMμ : ((boxFaceMinus c ν hν).1.2 μ).val = (c.1.2 μ).val := rfl
        rw [dif_pos hν]; unfold sweepUp
        rw [dif_pos hNotP, dif_pos hNotM, hPμ, hMμ, if_neg hGt, if_neg hGt, sub_self, mul_zero]
      · rw [dif_neg hν]

private lemma sum_abs_insert_le {N : ℕ} (p : BoxCell (isoL N) 2) (μ : Fin 4) (hμ : μ ∉ p.1.1.1)
    (I : Finset ℕ) (ρ : BCochain ℤ (isoL N) 3) :
    (∑ t ∈ I, |((if ht : t + 1 < N then ρ (boxInsert3At p μ hμ t ht) else 0 : ℤ) : ℝ)|) ≤
      ∑ c : BoxCell (isoL N) 3, |(ρ c : ℝ)| := by
  let s := I.filter fun t => t + 1 < N
  have hFilt : (∑ t ∈ I, |((if ht : t + 1 < N then ρ (boxInsert3At p μ hμ t ht) else 0 : ℤ) : ℝ)|) =
      ∑ t ∈ s.attach, |(ρ (boxInsert3At p μ hμ t.1 (Finset.mem_filter.mp t.2).2) : ℝ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun t => t + 1 < N)]
    have h0 : ∑ t ∈ I.filter (fun t => ¬ t + 1 < N),
        |((if ht : t + 1 < N then ρ (boxInsert3At p μ hμ t ht) else 0 : ℤ) : ℝ)| = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
    rw [h0, add_zero, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun t _ => by simp [(Finset.mem_filter.mp t.2).2]
  rw [hFilt]
  let f : { t // t ∈ s } → BoxCell (isoL N) 3 := fun t => boxInsert3At p μ hμ t.1 (Finset.mem_filter.mp t.2).2
  have hInj : Function.Injective f := fun t₁ t₂ hEq => Subtype.ext (by
    have := congrArg (fun c : BoxCell (isoL N) 3 => (c.1.2 μ).val) hEq; simpa [f, boxInsert3At] using this)
  calc ∑ t ∈ s.attach, |(ρ (f t) : ℝ)|
      = ∑ c ∈ s.attach.image f, |(ρ c : ℝ)| :=
        (Finset.sum_image (f := fun c : BoxCell (isoL N) 3 => |(ρ c : ℝ)|) fun _ _ _ _ h => hInj h).symm
    _ ≤ ∑ c : BoxCell (isoL N) 3, |(ρ c : ℝ)| := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

lemma abs_sweepDown_le {N : ℕ} (μ : Fin 4) (lo hi : ℕ) (truncLo : Bool)
    (ρ : BCochain ℤ (isoL N) 3) (p : BoxCell (isoL N) 2) :
    |(sweepDown μ lo hi truncLo ρ p : ℝ)| ≤ ∑ c : BoxCell (isoL N) 3, |(ρ c : ℝ)| := by
  unfold sweepDown
  by_cases hμ : μ ∉ p.1.1.1
  · rw [dif_pos hμ]
    by_cases hAct : if truncLo then lo < (p.1.2 μ).val else True
    · rw [if_pos hAct]; push_cast
      rw [abs_mul, abs_neg, show |(orientSign μ (insert μ p.1.1.1) : ℝ)| = 1 by
        unfold orientSign; rw [← Int.cast_abs]; norm_cast; simp, one_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_insert_le p μ hμ _ ρ)
    · rw [if_neg hAct]; simp; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · rw [dif_neg hμ]; simp; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_sweepUp_le {N : ℕ} (μ : Fin 4) (lo : ℕ)
    (ρ : BCochain ℤ (isoL N) 3) (p : BoxCell (isoL N) 2) :
    |(sweepUp μ lo ρ p : ℝ)| ≤ ∑ c : BoxCell (isoL N) 3, |(ρ c : ℝ)| := by
  unfold sweepUp
  by_cases hμ : μ ∉ p.1.1.1
  · rw [dif_pos hμ]
    by_cases hAct : lo < (p.1.2 μ).val
    · rw [if_pos hAct]; push_cast
      rw [abs_mul, show |(orientSign μ (insert μ p.1.1.1) : ℝ)| = 1 by
        unfold orientSign; rw [← Int.cast_abs]; norm_cast; simp, one_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_insert_le p μ hμ _ ρ)
    · rw [if_neg hAct]; simp; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · rw [dif_neg hμ]; simp; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma sum_abs_projDown_le {N : ℕ} (μ : Fin 4) (lo hi : ℕ) (hLo : lo + 1 < N)
    (ρ : BCochain ℤ (isoL N) 3) :
    (∑ c : BoxCell (isoL N) 3, |(projDown μ lo hi ρ c : ℝ)|) ≤
      ∑ c : BoxCell (isoL N) 3, |(ρ c : ℝ)| := by
  let S0 := (Finset.univ : Finset (BoxCell (isoL N) 3)).filter fun c => μ ∈ c.1.1.1 ∧ (c.1.2 μ).val = lo
  have h1 : (∑ c : BoxCell (isoL N) 3, |(projDown μ lo hi ρ c : ℝ)|) ≤
      ∑ t ∈ Finset.Icc lo hi, ∑ c ∈ S0, |((if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 : ℤ) : ℝ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : BoxCell (isoL N) 3 => μ ∈ c.1.1.1 ∧ (c.1.2 μ).val = lo)]
    have h0 : ∑ c ∈ Finset.univ.filter (fun c : BoxCell (isoL N) 3 => ¬ (μ ∈ c.1.1.1 ∧ (c.1.2 μ).val = lo)),
        |(projDown μ lo hi ρ c : ℝ)| = 0 :=
      Finset.sum_eq_zero fun c hc => by simp [projDown, (Finset.mem_filter.mp hc).2]
    rw [h0, add_zero, Finset.sum_comm]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [projDown, if_pos (Finset.mem_filter.mp hc).2, Int.cast_sum]
    exact Finset.abs_sum_le_sum_abs _ _
  have hSlice : ∀ t ∈ Finset.Icc lo hi,
      (∑ c ∈ S0, |((if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 : ℤ) : ℝ)|) ≤
      ∑ d ∈ (Finset.univ : Finset (BoxCell (isoL N) 3)).filter (fun d => μ ∈ d.1.1.1 ∧ (d.1.2 μ).val = t), |(ρ d : ℝ)| := fun t _ => by
    by_cases ht : t + 1 < N
    · simp only [dif_pos ht]
      refine le_of_eq (Finset.sum_nbij' (fun c => boxShift3At c μ t ht) (fun d => boxShift3At d μ lo hLo) ?_ ?_ ?_ ?_ ?_)
      · intro c hc; have hP := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.1, by simp [boxShift3At]⟩
      · intro d hd; have hP := (Finset.mem_filter.mp hd).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.1, by simp [boxShift3At]⟩
      · intro c hc; have hP := (Finset.mem_filter.mp hc).2
        exact boxCell_ext rfl fun ν => if hν : ν = μ then by subst hν; simpa [boxShift3At] using hP.2.symm else by simp [boxShift3At, hν]
      · intro d hd; have hP := (Finset.mem_filter.mp hd).2
        exact boxCell_ext rfl fun ν => if hν : ν = μ then by subst hν; simpa [boxShift3At] using hP.2.symm else by simp [boxShift3At, hν]
      · intro _ _; rfl
    · simp only [dif_neg ht, Int.cast_zero, abs_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDisj : Set.PairwiseDisjoint (Finset.Icc lo hi : Set ℕ)
      (fun t => (Finset.univ : Finset (BoxCell (isoL N) 3)).filter fun d => μ ∈ d.1.1.1 ∧ (d.1.2 μ).val = t) :=
    fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun d h1 h2 =>
      hne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
  calc (∑ c : BoxCell (isoL N) 3, |(projDown μ lo hi ρ c : ℝ)|)
      ≤ ∑ t ∈ Finset.Icc lo hi, ∑ c ∈ S0, |((if ht : t + 1 < N then ρ (boxShift3At c μ t ht) else 0 : ℤ) : ℝ)| := h1
    _ ≤ ∑ t ∈ Finset.Icc lo hi, ∑ d ∈ (Finset.univ : Finset (BoxCell (isoL N) 3)).filter (fun d => μ ∈ d.1.1.1 ∧ (d.1.2 μ).val = t),
          |(ρ d : ℝ)| := Finset.sum_le_sum hSlice
    _ = ∑ d ∈ (Finset.Icc lo hi).biUnion (fun t => (Finset.univ : Finset (BoxCell (isoL N) 3)).filter fun d => μ ∈ d.1.1.1 ∧ (d.1.2 μ).val = t),
          |(ρ d : ℝ)| := (Finset.sum_biUnion hDisj).symm
    _ ≤ ∑ d : BoxCell (isoL N) 3, |(ρ d : ℝ)| := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

end CoordinateSweeps

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
