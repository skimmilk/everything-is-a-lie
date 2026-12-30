/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OSSemigroupHol4D

/-!
# OS Semigroup Time-Shift Differentiation and Sharp Single-Cut Cauchy Estimate

Identifies the `a`-th complex derivative of `osHolT E z` on `OrderedBorchersAlg` with
`osAlgDerivIter a` (`iteratedDeriv_osHolT_embed`) and establishes the sharp single-cut OS Cauchy
estimate `norm_inner_osAlgDerivIter_shift_le`:
`‖⟪u, osTimeT1975 E τ hτ.le (osSpaceU1975 E y (osEmbed1975 E (osAlgDerivIter a P)))⟫_ℂ‖ ≤ (a! / τ^a) * ‖u‖ * ‖osEmbed1975 E P‖`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
  SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

private def tailShiftSchwartz (uLen vLen : ℕ)
    (base : Fin (uLen + vLen) → TestFn4D) (ts : Fin vLen → ℝ) : SchwartzConfig (uLen + vLen) :=
  prodSchwartz fun i : Fin (uLen + vLen) =>
    if hi : i.1 < uLen then base i
    else euclidTransTestFn (euclidTimeVec (ts ⟨i.1 - uLen, by omega⟩)) (base i)

private def tailShiftDerivSchwartz (uLen vLen : ℕ)
    (base : Fin (uLen + vLen) → TestFn4D) (t₀ : ℝ) (r : Fin vLen) : SchwartzConfig (uLen + vLen) :=
  prodSchwartz fun i : Fin (uLen + vLen) =>
    if i.1 < uLen then base i
    else if i.1 - uLen = r.1 then
      -(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn (base i)))
    else euclidTransTestFn (euclidTimeVec t₀) (base i)

private lemma prodSchwartz_update_sub {n : ℕ} (g : Fin n → TestFn4D) (k : Fin n) (a b : TestFn4D) :
    prodSchwartz (Function.update g k (a - b)) =
      prodSchwartz (Function.update g k a) - prodSchwartz (Function.update g k b) := by
  ext x
  change (∏ i : Fin n, Function.update g k (a - b) i (x i)) =
    (∏ i : Fin n, Function.update g k a i (x i)) - (∏ i : Fin n, Function.update g k b i (x i))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self, Function.update_self, Function.update_self, sub_apply]
  have hrest (h : TestFn4D) :
      ∏ i ∈ Finset.univ.erase k, Function.update g k h i (x i) =
        ∏ i ∈ Finset.univ.erase k, g i (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest, hrest, hrest]; ring

private lemma prodSchwartz_update_smul' {n : ℕ} (g : Fin n → TestFn4D) (k : Fin n) (c : ℂ) (a : TestFn4D) :
    prodSchwartz (Function.update g k (c • a)) = c • prodSchwartz (Function.update g k a) := by
  ext x
  change (∏ i : Fin n, Function.update g k (c • a) i (x i)) =
    c * (∏ i : Fin n, Function.update g k a i (x i))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self, Function.update_self, smul_apply, smul_eq_mul]
  have hrest (h : TestFn4D) :
      ∏ i ∈ Finset.univ.erase k, Function.update g k h i (x i) =
        ∏ i ∈ Finset.univ.erase k, g i (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest, hrest]; ring

private lemma tendsto_slope_tailShift_step_schwartz (uLen vLen : ℕ)
    (base : Fin (uLen + vLen) → TestFn4D) (t₀ : ℝ) {m : ℕ} (hm : m < vLen) :
    Tendsto
      (fun t : ℝ => (((t - t₀)⁻¹ : ℝ) : ℂ) •
        (tailShiftSchwartz uLen vLen base (fun j => if j.1 < m + 1 then t else t₀) -
         tailShiftSchwartz uLen vLen base (fun j => if j.1 < m then t else t₀)))
      (𝓝[≠] t₀) (𝓝 (tailShiftDerivSchwartz uLen vLen base t₀ ⟨m, hm⟩)) := by
  let k₀ : Fin (uLen + vLen) := ⟨uLen + m, by omega⟩
  let g_t (t : ℝ) : Fin (uLen + vLen) → TestFn4D := fun i =>
    if i.1 < uLen then base i
    else euclidTransTestFn (euclidTimeVec (if i.1 - uLen < m then t else t₀)) (base i)
  have hval_diff (t : ℝ) :
      tailShiftSchwartz uLen vLen base (fun j => if j.1 < m + 1 then t else t₀) -
      tailShiftSchwartz uLen vLen base (fun j => if j.1 < m then t else t₀) =
        prodSchwartz (Function.update (g_t t) k₀
          (euclidTransTestFn (euclidTimeVec t) (base k₀) - euclidTransTestFn (euclidTimeVec t₀) (base k₀))) := by
    rw [prodSchwartz_update_sub]; unfold tailShiftSchwartz; congr 1
    · congr 1; funext i
      by_cases hik : i = k₀
      · subst hik; simp [k₀]
      · rw [Function.update_of_ne hik]
        by_cases hi : i.1 < uLen
        · simp [hi, g_t]
        · have hne : i.1 - uLen ≠ m := fun h => hik (Fin.ext (by dsimp [k₀]; omega))
          have hiff : (i.1 - uLen < m + 1) ↔ (i.1 - uLen < m) := by omega
          simp [hi, g_t, hiff]
    · congr 1; funext i
      by_cases hik : i = k₀
      · subst hik; simp [k₀]
      · rw [Function.update_of_ne hik]; by_cases hi : i.1 < uLen <;> simp [hi, g_t]
  have hjoint_cont : Continuous (fun p : ℝ × TestFn4D => prodSchwartz (Function.update (g_t p.1) k₀ p.2)) := by
    have hv : Continuous euclidTimeVec := continuous_pi fun μ => by
      fin_cases μ; exact continuous_id; all_goals exact continuous_const
    have hpi : Continuous fun p : ℝ × TestFn4D => Function.update (g_t p.1) k₀ p.2 :=
      continuous_pi fun i => by
        by_cases hik : i = k₀
        · subst hik; exact continuous_snd.congr fun p => (Function.update_self k₀ p.2 (g_t p.1)).symm
        · refine Continuous.congr ?_ fun p => (Function.update_of_ne hik p.2 (g_t p.1)).symm
          dsimp only [g_t]; split_ifs
          · exact continuous_const
          · exact ((continuous_poincareTrans_testFn (base i)).comp hv).comp continuous_fst
          · exact continuous_const
    exact continuous_prodSchwartz.comp hpi
  have hpair : Tendsto (fun t : ℝ => (t, ((t - t₀)⁻¹ : ℂ) •
      (euclidTransTestFn (euclidTimeVec t) (base k₀) - euclidTransTestFn (euclidTimeVec t₀) (base k₀))))
      (𝓝[≠] t₀) (𝓝 (t₀, -(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn (base k₀))))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_slope_euclidTrans_time (base k₀) t₀)
  have hlim := (hjoint_cont.tendsto _).comp hpair
  have hlim_eq : prodSchwartz (Function.update (g_t t₀) k₀
      (-(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn (base k₀))))) =
      tailShiftDerivSchwartz uLen vLen base t₀ ⟨m, hm⟩ := by
    congr 1; funext i
    by_cases hik : i = k₀
    · subst hik; simp [k₀]
    · rw [Function.update_of_ne hik]
      by_cases hi : i.1 < uLen
      · simp [hi, g_t]
      · have hne : i.1 - uLen ≠ m := fun h => hik (Fin.ext (by dsimp [k₀]; omega))
        simp [hi, g_t, hne]
  rw [← hlim_eq]
  refine hlim.congr fun t => ?_
  simp only [Function.comp_apply, hval_diff t, ← prodSchwartz_update_smul']
  congr 2; push_cast; rfl

private lemma tendsto_slope_tailShift_schwartz (uLen vLen : ℕ)
    (base : Fin (uLen + vLen) → TestFn4D) (t₀ : ℝ) :
    Tendsto
      (fun t : ℝ => (((t - t₀)⁻¹ : ℝ) : ℂ) •
        (tailShiftSchwartz uLen vLen base (fun _ => t) -
         tailShiftSchwartz uLen vLen base (fun _ => t₀)))
      (𝓝[≠] t₀) (𝓝 (∑ r : Fin vLen, tailShiftDerivSchwartz uLen vLen base t₀ r)) := by
  have htele (t : ℝ) :
      tailShiftSchwartz uLen vLen base (fun _ => t) - tailShiftSchwartz uLen vLen base (fun _ => t₀) =
        ∑ r : Fin vLen,
          (tailShiftSchwartz uLen vLen base (fun j => if j.1 < r.1 + 1 then t else t₀) -
           tailShiftSchwartz uLen vLen base (fun j => if j.1 < r.1 then t else t₀)) := by
    have hstep : ∀ m : ℕ, m ≤ vLen →
        tailShiftSchwartz uLen vLen base (fun j => if j.1 < m then t else t₀) -
        tailShiftSchwartz uLen vLen base (fun _ => t₀) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin vLen => r.1 < m),
            (tailShiftSchwartz uLen vLen base (fun j => if j.1 < r.1 + 1 then t else t₀) -
             tailShiftSchwartz uLen vLen base (fun j => if j.1 < r.1 then t else t₀)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : tailShiftSchwartz uLen vLen base (fun j => if j.1 < 0 then t else t₀) =
            tailShiftSchwartz uLen vLen base (fun _ => t₀) := congr_arg _ (funext fun j => by simp)
        rw [h0, sub_self]; simp
      | succ m ih =>
        intro hm
        let r₀ : Fin vLen := ⟨m, hm⟩
        have hfilt : Finset.univ.filter (fun r : Fin vLen => r.1 < m + 1) =
            insert r₀ (Finset.univ.filter (fun r : Fin vLen => r.1 < m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r₀]; omega
        have hnot : r₀ ∉ Finset.univ.filter (fun r : Fin vLen => r.1 < m) := by simp [r₀]
        rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]; abel
    have hres := hstep vLen le_rfl
    have hfn : tailShiftSchwartz uLen vLen base (fun j => if j.1 < vLen then t else t₀) =
        tailShiftSchwartz uLen vLen base (fun _ => t) :=
      congr_arg _ (funext fun j => if_pos j.isLt)
    rw [hfn, Finset.filter_true_of_mem fun r _ => r.isLt] at hres
    exact hres
  have hsum : Tendsto
      (fun t : ℝ => ∑ r : Fin vLen, (((t - t₀)⁻¹ : ℝ) : ℂ) •
        (tailShiftSchwartz uLen vLen base (fun j => if j.1 < r.1 + 1 then t else t₀) -
         tailShiftSchwartz uLen vLen base (fun j => if j.1 < r.1 then t else t₀)))
      (𝓝[≠] t₀) (𝓝 (∑ r : Fin vLen, tailShiftDerivSchwartz uLen vLen base t₀ r)) :=
    tendsto_finsetSum _ fun r _ => tendsto_slope_tailShift_step_schwartz uLen vLen base t₀ r.isLt
  refine hsum.congr fun t => ?_
  rw [htele t, Finset.smul_sum]

private lemma hasDerivAt_osInner_timeShift (E : OS1975SchwingerSystem4D) (x P : OrderedBorchersAlg)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => if h : 0 ≤ t then osInner1975 E x (osTimeAlgAct1975 t h P) else 0)
      (osInner1975 E x (osTimeAlgAct1975 t₀ ht₀.le (osAlgDeriv P))) t₀ := by
  induction x using Finsupp.induction_linear with
  | zero =>
    have heq : (fun t : ℝ => if h : 0 ≤ t then osInner1975 E 0 (osTimeAlgAct1975 t h P) else 0) = fun _ => 0 :=
      funext fun t => by split_ifs <;> simp [osInner1975_zero_left]
    rw [heq, osInner1975_zero_left]; exact hasDerivAt_const t₀ 0
  | add x₁ x₂ ih₁ ih₂ =>
    have heq : (fun t : ℝ => if h : 0 ≤ t then osInner1975 E (x₁ + x₂) (osTimeAlgAct1975 t h P) else 0) =
        fun t => (if h : 0 ≤ t then osInner1975 E x₁ (osTimeAlgAct1975 t h P) else 0) +
          (if h : 0 ≤ t then osInner1975 E x₂ (osTimeAlgAct1975 t h P) else 0) :=
      funext fun t => by split_ifs <;> simp [osInner1975_add_left]
    rw [heq, osInner1975_add_left]; exact ih₁.add ih₂
  | single u cu =>
    induction P using Finsupp.induction_linear with
    | zero =>
      have heq : (fun t : ℝ => if h : 0 ≤ t then osInner1975 E (Finsupp.single u cu) (osTimeAlgAct1975 t h 0) else 0) =
          fun _ => 0 := funext fun t => by split_ifs <;> simp [osInner1975_zero_right]
      rw [heq, map_zero, map_zero, osInner1975_zero_right]; exact hasDerivAt_const t₀ 0
    | add P₁ P₂ ih₁ ih₂ =>
      have heq : (fun t : ℝ => if h : 0 ≤ t then osInner1975 E (Finsupp.single u cu) (osTimeAlgAct1975 t h (P₁ + P₂)) else 0) =
          fun t => (if h : 0 ≤ t then osInner1975 E (Finsupp.single u cu) (osTimeAlgAct1975 t h P₁) else 0) +
            (if h : 0 ≤ t then osInner1975 E (Finsupp.single u cu) (osTimeAlgAct1975 t h P₂) else 0) :=
        funext fun t => by split_ifs <;> simp [map_add, osInner1975_add_right]
      rw [heq, map_add, map_add, osInner1975_add_right]; exact ih₁.add ih₂
    | single v cv =>
      let base : Fin (u.1.length + v.1.length) → TestFn4D := fun i =>
        if hi : i.1 < u.1.length then (osWordReflect u.1)[i.1]'(by simp [osWordReflect]; exact hi)
        else (v.1[i.1 - u.1.length]'(by omega)).1
      have hpt_t (t : ℝ) (ht : 0 ≤ t)
          (hlen : (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length =
            u.1.length + v.1.length)
          (i : Fin (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length) :
          (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val)[i.1] =
            (fun j : Fin (u.1.length + v.1.length) =>
              if j.1 < u.1.length then base j else euclidTransTestFn (euclidTimeVec t) (base j)) (i.cast hlen) := by
        dsimp only [Fin.cast]
        by_cases hi : i.1 < u.1.length
        · have hlu : i.1 < (osWordReflect u.1).length := by simp [osWordReflect]; exact hi
          rw [List.getElem_append_left hlu, if_pos hi]; simp [base, hi]
        · have hge : (osWordReflect u.1).length ≤ i.1 := by simp [osWordReflect]; omega
          have hlr : (osWordReflect u.1).length = u.1.length := by simp [osWordReflect]
          rw [List.getElem_append_right hge, if_neg hi]
          simp [base, hi, hlr, orderedShiftTime, posShiftTime]
      have hmem_t (t : ℝ) (ht : 0 ≤ t) :
          tailShiftSchwartz u.1.length v.1.length base (fun _ => t) ∈ ZeroAtCoincidences (u.1.length + v.1.length) := by
        have hlen : (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length =
            u.1.length + v.1.length := by simp [osWordReflect, orderedShiftTime]
        exact prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen
          (orderedReflectAppend_mem_zeroAtCoincidences u (orderedShiftTime t ht v)) (hpt_t t ht hlen)
      have hpt_deriv (r : Fin v.1.length)
          (hlen : (osWordReflect u.1 ++ (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)).1.map Subtype.val).length =
            u.1.length + v.1.length)
          (i : Fin (osWordReflect u.1 ++ (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)).1.map Subtype.val).length) :
          (osWordReflect u.1 ++ (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)).1.map Subtype.val)[i.1] =
            (fun j : Fin (u.1.length + v.1.length) =>
              if j.1 < u.1.length then base j
              else if j.1 - u.1.length = r.1 then -(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn (base j)))
              else euclidTransTestFn (euclidTimeVec t₀) (base j)) (i.cast hlen) := by
        dsimp only [Fin.cast]
        by_cases hi : i.1 < u.1.length
        · have hlu : i.1 < (osWordReflect u.1).length := by simp [osWordReflect]; exact hi
          rw [List.getElem_append_left hlu, if_pos hi]; simp [base, hi]
        · have hge : (osWordReflect u.1).length ≤ i.1 := by simp [osWordReflect]; omega
          have hlr : (osWordReflect u.1).length = u.1.length := by simp [osWordReflect]
          rw [List.getElem_append_right hge, if_neg hi]
          simp only [orderedShiftTime, orderedWordSetDeriv, List.getElem_map, hlr, base, dif_neg hi]
          by_cases hrm : i.1 - u.1.length = r.1
          · rw [if_pos hrm]; simp only [hrm, List.getElem_set_self]
            ext y; simp [posShiftTime, posTimeDeriv, euclidTransTestFn_apply]
          · rw [if_neg hrm, List.getElem_set_of_ne (Ne.symm hrm)]; rfl
      have hmem_deriv (r : Fin v.1.length) :
          tailShiftDerivSchwartz u.1.length v.1.length base t₀ r ∈ ZeroAtCoincidences (u.1.length + v.1.length) := by
        have hlen : (osWordReflect u.1 ++ (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)).1.map Subtype.val).length =
            u.1.length + v.1.length := by simp [osWordReflect, orderedShiftTime, orderedWordSetDeriv]
        exact prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen
          (orderedReflectAppend_mem_zeroAtCoincidences u (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)))
          (hpt_deriv r hlen)
      have heval_t (t : ℝ) (ht : 0 ≤ t) :
          evalOrderedPair E.S u (orderedShiftTime t ht v) =
            E.S (u.1.length + v.1.length) ⟨tailShiftSchwartz u.1.length v.1.length base (fun _ => t), hmem_t t ht⟩ := by
        unfold evalOrderedPair
        have hlen : (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length =
            u.1.length + v.1.length := by simp [osWordReflect, orderedShiftTime]
        exact evalS0List_eq_of_len_eq E.S hlen _ _ _ (hmem_t t ht) (hpt_t t ht hlen)
      have heval_deriv (r : Fin v.1.length) :
          evalOrderedPair E.S u (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)) =
            E.S (u.1.length + v.1.length) ⟨tailShiftDerivSchwartz u.1.length v.1.length base t₀ r, hmem_deriv r⟩ := by
        unfold evalOrderedPair
        have hlen : (osWordReflect u.1 ++ (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)).1.map Subtype.val).length =
            u.1.length + v.1.length := by simp [osWordReflect, orderedShiftTime, orderedWordSetDeriv]
        exact evalS0List_eq_of_len_eq E.S hlen _ _ _ (hmem_deriv r) (hpt_deriv r hlen)
      -- Lift the Schwartz-space slope limit into `S0Config (u.1.length + v.1.length)` and apply `E.S`.
      let limS0 : S0Config (u.1.length + v.1.length) :=
        ∑ r : Fin v.1.length, ⟨tailShiftDerivSchwartz u.1.length v.1.length base t₀ r, hmem_deriv r⟩
      let slopeS0 : ℝ → S0Config (u.1.length + v.1.length) := fun t =>
        if ht : 0 ≤ t then
          (((t - t₀)⁻¹ : ℝ) : ℂ) •
            (⟨tailShiftSchwartz u.1.length v.1.length base (fun _ => t), hmem_t t ht⟩ -
             ⟨tailShiftSchwartz u.1.length v.1.length base (fun _ => t₀), hmem_t t₀ ht₀.le⟩)
        else 0
      have hslope_S0 : Tendsto slopeS0 (𝓝[≠] t₀) (𝓝 limS0) := by
        rw [tendsto_subtype_rng]
        have hlim_val : limS0.1 = ∑ r : Fin v.1.length, tailShiftDerivSchwartz u.1.length v.1.length base t₀ r := by
          simp [limS0]
        rw [hlim_val]
        refine (tendsto_slope_tailShift_schwartz u.1.length v.1.length base t₀).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)] with t ht
        dsimp only [slopeS0]
        rw [dif_pos (le_of_lt ht)]; rfl
      have hderiv_pair : HasDerivAt
          (fun t : ℝ => if ht : 0 ≤ t then evalOrderedPair E.S u (orderedShiftTime t ht v) else 0)
          (∑ r : Fin v.1.length, evalOrderedPair E.S u (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r))) t₀ := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hcont_lim := ((E.S (u.1.length + v.1.length)).continuous.tendsto limS0).comp hslope_S0
        have hES_lim : E.S (u.1.length + v.1.length) limS0 =
            ∑ r : Fin v.1.length, evalOrderedPair E.S u (orderedShiftTime t₀ ht₀.le (orderedWordSetDeriv v r)) := by
          dsimp only [limS0]; rw [map_sum]
          exact Finset.sum_congr rfl fun r _ => (heval_deriv r).symm
        rw [hES_lim] at hcont_lim
        refine hcont_lim.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)] with t ht
        have ht_nn : 0 ≤ t := le_of_lt ht
        simp only [Function.comp_apply, slopeS0, dif_pos ht_nn, map_smul, map_sub,
          slope, vsub_eq_sub, dif_pos ht₀.le, heval_t t ht_nn, heval_t t₀ ht₀.le,
          smul_eq_mul, Complex.real_smul]
      have hev : (fun t : ℝ => if h : 0 ≤ t then
            osInner1975 E (Finsupp.single u cu) (osTimeAlgAct1975 t h (Finsupp.single v cv)) else 0) =
          fun t => (star cu * cv) * (if ht : 0 ≤ t then evalOrderedPair E.S u (orderedShiftTime t ht v) else 0) :=
        funext fun t => by
          by_cases ht : 0 ≤ t
          · simp [ht, osTimeAlgAct1975_single, osInner1975_single_single]
          · simp [ht]
      rw [hev]
      refine (hderiv_pair.const_mul (star cu * cv)).congr_deriv ?_
      rw [osAlgDeriv_single, map_smul, osInner1975_smul_right, osWordDeriv, map_sum]
      have hsum_in : osInner1975 E (Finsupp.single u cu)
          (∑ i : Fin v.1.length, osTimeAlgAct1975 t₀ ht₀.le (Finsupp.single (orderedWordSetDeriv v i) 1)) =
          ∑ i : Fin v.1.length, osInner1975 E (Finsupp.single u cu)
            (osTimeAlgAct1975 t₀ ht₀.le (Finsupp.single (orderedWordSetDeriv v i) 1)) := by
        classical
        generalize (Finset.univ : Finset (Fin v.1.length)) = s
        induction s using Finset.induction_on with
        | empty => simp [osInner1975_zero_right]
        | insert a s ha ih => rw [Finset.sum_insert ha, osInner1975_add_right, ih, Finset.sum_insert ha]
      rw [hsum_in, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [osTimeAlgAct1975_single, osInner1975_single_single, mul_one]; ring

/-- **Vector-Valued Complex Derivative Identity for `osHolT E`:**
for every `a : ℕ`, `P : OrderedBorchersAlg`, and `t > 0`,
`iteratedDeriv a (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (t : ℂ) = osTimeT1975 E t ht.le (osEmbed1975 E (osAlgDerivIter a P))`. -/
theorem iteratedDeriv_osHolT_embed (E : OS1975SchwingerSystem4D) (a : ℕ) (P : OrderedBorchersAlg) :
    ∀ {t : ℝ} (ht : 0 < t),
      iteratedDeriv a (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (t : ℂ) =
        osTimeT1975 E t ht.le (osEmbed1975 E (osAlgDerivIter a P)) := by
  induction a generalizing P with
  | zero => intro t ht; simp [osHolT_ofReal E ht, osAlgDerivIter]
  | succ a ih =>
    intro t ht
    rw [iteratedDeriv_succ']
    have hstep1 : ∀ {s : ℝ} (hs : 0 < s),
        deriv (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (s : ℂ) =
          osTimeT1975 E s hs.le (osEmbed1975 E (osAlgDeriv P)) := fun {s} hs => by
      have hdiff_z : DifferentiableAt ℂ (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (s : ℂ) :=
        ((osHolT_differentiableOn E).clm_apply (differentiableOn_const _)).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs))
      have hsub : ∀ x : OrderedBorchersAlg,
          ⟪osEmbed1975 E x, deriv (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (s : ℂ)⟫_ℂ =
            ⟪osEmbed1975 E x, osTimeT1975 E s hs.le (osEmbed1975 E (osAlgDeriv P))⟫_ℂ := fun x => by
        have hd1 : HasDerivAt (fun r : ℝ => ⟪osEmbed1975 E x, osHolT E (r : ℂ) (osEmbed1975 E P)⟫_ℂ)
            ⟪osEmbed1975 E x, deriv (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (s : ℂ)⟫_ℂ s :=
          ((InnerProductSpace.toDual ℂ (OSHilbert1975 E) (osEmbed1975 E x)).hasFDerivAt.comp_hasDerivAt (s : ℂ)
            hdiff_z.hasDerivAt).comp_ofReal
        have hev : (fun r : ℝ => if h : 0 ≤ r then osInner1975 E x (osTimeAlgAct1975 r h P) else 0) =ᶠ[𝓝 s]
            fun r => ⟪osEmbed1975 E x, osHolT E (r : ℂ) (osEmbed1975 E P)⟫_ℂ :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr => by
            dsimp only; rw [dif_pos (le_of_lt hr), osHolT_ofReal E hr, osTimeT1975_embed, osEmbed1975_inner]
        have hd2 := (hasDerivAt_osInner_timeShift E x P hs).congr_of_eventuallyEq hev.symm
        rw [hd1.unique hd2, osTimeT1975_embed, osEmbed1975_inner]
      have hzero : ∀ u : OSHilbert1975 E,
          ⟪u, deriv (fun z : ℂ => osHolT E z (osEmbed1975 E P)) (s : ℂ) -
            osTimeT1975 E s hs.le (osEmbed1975 E (osAlgDeriv P))⟫_ℂ = 0 := fun u =>
        (denseRange_osEmbed1975 E).induction_on u
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun x => by
            rw [inner_sub_right, hsub x, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero _))
    have hhol_eq : ∀ z : ℂ, 0 < z.re →
        deriv (fun w : ℂ => osHolT E w (osEmbed1975 E P)) z = osHolT E z (osEmbed1975 E (osAlgDeriv P)) := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hconn : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
      have hf1 : DifferentiableOn ℂ (deriv (fun w : ℂ => osHolT E w (osEmbed1975 E P))) {w : ℂ | 0 < w.re} := by
        have hcd : ContDiffOn ℂ (⊤ : ℕ∞) (fun w : ℂ => osHolT E w (osEmbed1975 E P)) {w : ℂ | 0 < w.re} :=
          ((osHolT_differentiableOn E).clm_apply (differentiableOn_const (osEmbed1975 E P))).contDiffOn hopen
        have hd := hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top 1) hopen.uniqueDiffOn
        exact hd.congr fun z hz => by
          rw [iteratedDerivWithin_of_isOpen hopen hz, iteratedDeriv_one]
      have hf2 : DifferentiableOn ℂ (fun w : ℂ => osHolT E w (osEmbed1975 E (osAlgDeriv P))) {w : ℂ | 0 < w.re} :=
        (osHolT_differentiableOn E).clm_apply (differentiableOn_const _)
      have hana := (hf1.sub hf2).analyticOnNhd hopen
      have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
          deriv (fun z : ℂ => osHolT E z (osEmbed1975 E P)) w - osHolT E w (osEmbed1975 E (osAlgDeriv P)) = 0 := by
        rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
        intro U hU
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        let s : ℝ := 1 + min (r / 2) (1 / 2)
        have hs : 0 < s := by dsimp [s]; positivity
        refine ⟨(s : ℂ), hball ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show (s : ℂ) - 1 = ((min (r / 2) (1 / 2) : ℝ) : ℂ) by
            dsimp [s]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_min (half_pos hr) (by norm_num))]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        · rw [hstep1 hs, osHolT_ofReal E hs, sub_self]
        · intro heq; have := congr_arg Complex.re heq; simp [s] at this
          linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 2)]
      intro z hz
      exact sub_eq_zero.mp (hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn (by simp) hfreq hz)
    have hev : deriv (fun w : ℂ => osHolT E w (osEmbed1975 E P)) =ᶠ[𝓝 (t : ℂ)]
        fun w => osHolT E w (osEmbed1975 E (osAlgDeriv P)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using ht))
        fun w hw => hhol_eq w hw
    rw [hev.iteratedDeriv_eq, ih (osAlgDeriv P) ht, ← osAlgDerivIter_succ_right]

private lemma clm_iteratedDeriv_comm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (L : H →L[ℂ] ℂ) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → H} (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    ∀ z ∈ U, L (iteratedDeriv n f z) = iteratedDeriv n (fun w => L (f w)) z := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn_diff : DifferentiableAt ℂ (iteratedDeriv n f) z := by
      have hcd : ContDiffOn ℂ (⊤ : ℕ∞) f U := hf.contDiffOn hU
      have hd := hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top n) hU.uniqueDiffOn
      exact (hd.congr fun w hw => (iteratedDerivWithin_of_isOpen hU hw).symm).differentiableAt (hU.mem_nhds hz)
    have hdL : HasDerivAt (fun w => L (iteratedDeriv n f w)) (L (deriv (iteratedDeriv n f) z)) z :=
      L.hasFDerivAt.comp_hasDerivAt z hfn_diff.hasDerivAt
    have hev : (fun w => L (iteratedDeriv n f w)) =ᶠ[𝓝 z] iteratedDeriv n (fun w => L (f w)) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => ih w hw
    exact (hdL.congr_of_eventuallyEq hev.symm).deriv.symm

/-- **Sharp Single-Cut OS Cauchy Estimate:**
for every `u : OSHilbert1975 E`, `a : ℕ`, `τ > 0`, `y : Fin 3 → ℝ`, and `P : OrderedBorchersAlg`:
`‖⟪u, osTimeT1975 E τ hτ.le (osSpaceU1975 E y (osEmbed1975 E (osAlgDerivIter a P)))⟫_ℂ‖ ≤ (a! / τ^a) * ‖u‖ * ‖osEmbed1975 E P‖`. -/
theorem norm_inner_osAlgDerivIter_shift_le (E : OS1975SchwingerSystem4D) (a : ℕ)
    (u : OSHilbert1975 E) (P : OrderedBorchersAlg) {τ : ℝ} (hτ : 0 < τ) (y : Fin 3 → ℝ) :
    ‖⟪u, osTimeT1975 E τ hτ.le (osSpaceU1975 E y (osEmbed1975 E (osAlgDerivIter a P)))⟫_ℂ‖ ≤
      ((a.factorial : ℝ) / τ ^ a) * ‖u‖ * ‖osEmbed1975 E P‖ := by
  have h1 : osSpaceU1975 E y (osEmbed1975 E (osAlgDerivIter a P)) =
      osEmbed1975 E (osAlgDerivIter a (osSpaceAlgAct1975 y P)) := by
    rw [osSpaceU1975_embed, osAlgDerivIter_spaceAct]
  rw [h1, ← iteratedDeriv_osHolT_embed E a (osSpaceAlgAct1975 y P) hτ]
  have hcomm := clm_iteratedDeriv_comm (InnerProductSpace.toDual ℂ (OSHilbert1975 E) u)
    (isOpen_lt continuous_const Complex.continuous_re)
    ((osHolT_differentiableOn E).clm_apply (differentiableOn_const (osEmbed1975 E (osSpaceAlgAct1975 y P))))
    a (τ : ℂ) (by simpa using hτ)
  change ‖InnerProductSpace.toDual ℂ (OSHilbert1975 E) u _‖ ≤ _
  rw [hcomm]
  have hbd := norm_iteratedDeriv_osHolT_inner_le E a u (osEmbed1975 E (osSpaceAlgAct1975 y P)) (z := (τ : ℂ)) (by simpa using hτ)
  have hnorm : ‖osEmbed1975 E (osSpaceAlgAct1975 y P)‖ = ‖osEmbed1975 E P‖ := by
    rw [← osSpaceU1975_embed E y P, (osSpaceU1975 E y).norm_map]
  simpa [hnorm] using hbd

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
