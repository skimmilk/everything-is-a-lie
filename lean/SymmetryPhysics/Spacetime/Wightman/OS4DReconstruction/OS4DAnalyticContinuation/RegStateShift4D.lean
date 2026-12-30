/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.RegStateShiftSpace4D

/-!
# Real-Ray Differentiation of `regStateVec4D`

Combines `RegStateShiftSpace4D`, `CumTimeShift4D`, and `OSSlotMultilinear4D` to prove
`hasDerivAt_regStateVec4D_ray`: exact 1D real-ray derivative of `regStateVec4D` along
`s ↦ τ₀ + s • Δτ` (with fixed spatial shifts `y`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators Classical

noncomputable section

private lemma err_tol_bound {C_n M_bound ε_tol : ℝ} {n : ℕ}
    (hCn : 0 ≤ C_n) (hM1 : 1 ≤ M_bound) (hε : 0 < ε_tol) :
    let err_tol := ε_tol / ((C_n + 1) * ((n : ℝ) + 1) ^ 2 * M_bound ^ n + 1)
    (n : ℝ) * (C_n * ((n : ℝ) + 1) * err_tol * M_bound ^ n) < ε_tol := by
  intro err_tol
  have hMnn : 0 ≤ M_bound ^ n := pow_nonneg (by linarith) n
  have herr_nn : 0 ≤ err_tol := div_nonneg hε.le (by positivity)
  have h1' : (n : ℝ) * C_n ≤ ((n : ℝ) + 1) * (C_n + 1) :=
    mul_le_mul (by linarith) (by linarith) hCn (by positivity)
  have h2' : (n : ℝ) * C_n * ((n : ℝ) + 1) ≤ (C_n + 1) * ((n : ℝ) + 1) ^ 2 :=
    (mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans_eq (by ring)
  have h1 : (n : ℝ) * (C_n * ((n : ℝ) + 1) * err_tol * M_bound ^ n) ≤
      ((C_n + 1) * ((n : ℝ) + 1) ^ 2 * M_bound ^ n) * err_tol := by
    have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2' hMnn) herr_nn
    exact (by ring : (n : ℝ) * (C_n * ((n : ℝ) + 1) * err_tol * M_bound ^ n) =
      (n : ℝ) * C_n * ((n : ℝ) + 1) * M_bound ^ n * err_tol).le.trans h3'
  set D : ℝ := (C_n + 1) * ((n : ℝ) + 1) ^ 2 * M_bound ^ n
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hMnn
  have h2 : D * err_tol < ε_tol := by
    dsimp only [err_tol]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < D + 1)]
    linarith [mul_lt_mul_of_pos_right (by linarith : D < D + 1) hε]
  exact h1.trans_lt h2

private lemma ring_add_mul (a b c : ℝ) (n : ℕ) :
    a * (b * c) + (n : ℝ) * (a * (b * c)) = a * ((n : ℝ) + 1) * b * c := by ring

private lemma hasDerivAt_osEmbed_cumTimeShiftWord4D {d : ℕ} (E : OS1975SchwingerSystem4D)
    (l : OrderedOSWord) (hlen_le : l.1.length ≤ d + 1)
    (τ₀ Δτ : Fin d → ℝ) {s₀ : ℝ} (hs₀ : ∀ j, 0 < τ₀ j + s₀ * Δτ j) :
    HasDerivAt
      (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
          osEmbed1975 E (Finsupp.single (cumTimeShiftWord4D (fun j => τ₀ j + s * Δτ j) h l) 1)
        else 0)
      (∑ j : Fin d, (Δτ j : ℂ) •
        osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
          (tailTimeDerivWord4D j l))) s₀ := by
  let n : ℕ := l.1.length
  obtain ⟨C_n, s_n, hCn_nn, hbd_n⟩ := norm_osEmbed_single_le_seminorms E n
  let t0 (k : Fin n) : ℝ := ∑ j : Fin d, if j.1 < k.1 then τ₀ j + s₀ * Δτ j else 0
  let c (k : Fin n) : ℝ := ∑ j : Fin d, if j.1 < k.1 then Δτ j else 0
  have ht0_nn (k : Fin n) : 0 ≤ t0 k :=
    Finset.sum_nonneg fun j _ => by split_ifs; exact (hs₀ j).le; exact le_rfl
  have ht0_mono : ∀ i j : Fin n, i < j → t0 i ≤ t0 j := fun i j hij =>
    Finset.sum_le_sum fun r _ => by split_ifs with h1 h2; exact le_rfl; omega; exact (hs₀ r).le; exact le_rfl
  let g (k : Fin n) : PosTestFn4D := posShiftTime (t0 k) (ht0_nn k) (l.1[k.1]'k.isLt)
  have hg_ord : IsOrderedPosWord (List.ofFn g) := isOrderedPosWord_of_slotShifts l t0 ht0_nn ht0_mono
  have hg_deriv_ord (k : Fin n) : IsOrderedPosWord ((List.ofFn g).set k.1 (posTimeDeriv (g k))) := by
    have h1 := isOrderedPosWord_set_posTimeDeriv ⟨List.ofFn g, hg_ord⟩ ⟨k.1, by simp [n]⟩
    simpa [List.getElem_ofFn] using h1
  have hderiv_eq :
      (∑ j : Fin d, (Δτ j : ℂ) •
        osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
          (tailTimeDerivWord4D j l))) =
      ∑ k : Fin n, (c k : ℂ) •
        osEmbed1975 E (Finsupp.single ⟨(List.ofFn g).set k.1 (posTimeDeriv (g k)), hg_deriv_ord k⟩ 1) := by
    have hterm (j : Fin d) :
        osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
          (tailTimeDerivWord4D j l)) =
        ∑ k : Fin n, if j.1 < k.1 then
          osEmbed1975 E (Finsupp.single ⟨(List.ofFn g).set k.1 (posTimeDeriv (g k)), hg_deriv_ord k⟩ 1) else 0 := by
      unfold tailTimeDerivWord4D; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hjk : j.1 < k.1
      · simp only [hjk, ↓reduceIte, cumTimeShift4D_single]
        congr 2; apply Subtype.ext
        apply List.ext_getElem
        · simp [cumTimeShiftWord4D, cumTimeShiftList4D, orderedWordSetDeriv, n]
        · intro m hm1 hm2
          by_cases hmk : m = k.1
          · subst hmk
            simp only [cumTimeShiftWord4D, cumTimeShiftList4D, orderedWordSetDeriv, List.getElem_mapIdx,
              List.getElem_set_self]
            exact (posTimeDeriv_posShiftTime _ _ _).symm
          · simp only [cumTimeShiftWord4D, cumTimeShiftList4D, orderedWordSetDeriv, List.getElem_mapIdx,
              List.getElem_set_of_ne (Ne.symm hmk), List.getElem_ofFn]
            rfl
      · simp [hjk]
    simp_rw [hterm, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hderiv_eq]
  let M_Δ : ℝ := 1 + ∑ j : Fin d, |Δτ j|
  have hMΔ_pos : 0 < M_Δ := by dsimp only [M_Δ]; positivity
  let δ : ℝ := if h : d = 0 then 1 else
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)))
      fun j : Fin d => (τ₀ j + s₀ * Δτ j) / (2 * M_Δ)
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with h0
    · exact zero_lt_one
    · rw [Finset.lt_inf'_iff]; intro j _; have := hs₀ j; positivity
  have hpos_near (s : ℝ) (hs : |s - s₀| < δ) (j : Fin d) : 0 < τ₀ j + s * Δτ j := by
    have hd_ne : d ≠ 0 := fun h => by subst h; exact j.elim0
    have hle : δ ≤ (τ₀ j + s₀ * Δτ j) / (2 * M_Δ) := by
      dsimp only [δ]; rw [dif_neg hd_ne]; exact Finset.inf'_le _ (Finset.mem_univ j)
    have hj_le : |Δτ j| < M_Δ := by
      have h1 : |Δτ j| ≤ ∑ r : Fin d, |Δτ r| :=
        Finset.single_le_sum (fun r _ => abs_nonneg (Δτ r)) (Finset.mem_univ j)
      dsimp only [M_Δ]; linarith
    have hdiff : |(s - s₀) * Δτ j| < (τ₀ j + s₀ * Δτ j) / 2 := by
      rw [abs_mul]
      calc |s - s₀| * |Δτ j| ≤ δ * |Δτ j| := mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
        _ ≤ ((τ₀ j + s₀ * Δτ j) / (2 * M_Δ)) * |Δτ j| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ < ((τ₀ j + s₀ * Δτ j) / (2 * M_Δ)) * M_Δ :=
            mul_lt_mul_of_pos_left hj_le (div_pos (hs₀ j) (by positivity))
        _ = (τ₀ j + s₀ * Δτ j) / 2 := by field_simp [hMΔ_pos.ne']
    have hge := (abs_lt.mp hdiff).1
    have : τ₀ j + s * Δτ j = (τ₀ j + s₀ * Δτ j) + (s - s₀) * Δτ j := by ring
    linarith [hs₀ j]
  -- For `|s - s₀| < δ`, every mixed shift `if k < m then t_s k else t0 k` is monotone in `k`!
  have hmix_mono (s : ℝ) (hs : |s - s₀| < δ) (m : ℕ) (k₁ k₂ : Fin n) (hk : k₁ < k₂) :
      (if k₁.1 < m then ∑ j : Fin d, if j.1 < k₁.1 then τ₀ j + s * Δτ j else 0 else t0 k₁) ≤
      (if k₂.1 < m then ∑ j : Fin d, if j.1 < k₂.1 then τ₀ j + s * Δτ j else 0 else t0 k₂) := by
    have ht_s_mono : (∑ j : Fin d, if j.1 < k₁.1 then τ₀ j + s * Δτ j else 0) ≤
        ∑ j : Fin d, if j.1 < k₂.1 then τ₀ j + s * Δτ j else 0 :=
      Finset.sum_le_sum fun j _ => by
        split_ifs with h1 h2; exact le_rfl; omega; exact (hpos_near s hs j).le; exact le_rfl
    split_ifs with hm1 hm2
    · exact ht_s_mono
    · -- `k₁ < m ≤ k₂`: `t0 k₂ - t_s k₁ = (t0 k₂ - t0 k₁) - (s - s₀) * c k₁ ≥ τ_{k₁} - δ * M_Δ > 0`.
      have hk1_lt : k₁.1 < d := by omega
      let j₁ : Fin d := ⟨k₁.1, hk1_lt⟩
      have hd_ne : d ≠ 0 := by omega
      have hgap : τ₀ j₁ + s₀ * Δτ j₁ ≤ t0 k₂ - t0 k₁ := by
        dsimp only [t0]; rw [← Finset.sum_sub_distrib]
        have hterm_nn (j : Fin d) :
            0 ≤ (if j.1 < k₂.1 then τ₀ j + s₀ * Δτ j else 0) - (if j.1 < k₁.1 then τ₀ j + s₀ * Δτ j else 0) := by
          split_ifs with h2 h1
          · linarith
          · exact sub_nonneg.mpr (hs₀ j).le
          · omega
          · linarith
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j₁))
        simp [j₁, hk]
      have hdiff_c : |((∑ j : Fin d, if j.1 < k₁.1 then τ₀ j + s * Δτ j else 0) - t0 k₁)| ≤
          |s - s₀| * ∑ j : Fin d, |Δτ j| := by
        have hsub : (∑ j : Fin d, if j.1 < k₁.1 then τ₀ j + s * Δτ j else 0) - t0 k₁ =
            (s - s₀) * ∑ j : Fin d, if j.1 < k₁.1 then Δτ j else 0 := by
          dsimp only [t0]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hsub, abs_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
        split_ifs <;> simp
      have hle : δ ≤ (τ₀ j₁ + s₀ * Δτ j₁) / (2 * M_Δ) := by
        dsimp only [δ]; rw [dif_neg hd_ne]; exact Finset.inf'_le _ (Finset.mem_univ j₁)
      have hsum_lt : (∑ j : Fin d, |Δτ j|) < M_Δ := by dsimp only [M_Δ]; linarith
      have hbd : |s - s₀| * ∑ j : Fin d, |Δτ j| < (τ₀ j₁ + s₀ * Δτ j₁) / 2 := by
        calc |s - s₀| * ∑ j : Fin d, |Δτ j|
            ≤ δ * ∑ j : Fin d, |Δτ j| := mul_le_mul_of_nonneg_right hs.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ ((τ₀ j₁ + s₀ * Δτ j₁) / (2 * M_Δ)) * ∑ j : Fin d, |Δτ j| :=
              mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ < ((τ₀ j₁ + s₀ * Δτ j₁) / (2 * M_Δ)) * M_Δ :=
              mul_lt_mul_of_pos_left hsum_lt (div_pos (hs₀ j₁) (by positivity))
          _ = (τ₀ j₁ + s₀ * Δτ j₁) / 2 := by field_simp [hMΔ_pos.ne']
      have hupper := (abs_le.mp (hdiff_c.trans hbd.le)).2
      linarith [hs₀ j₁]
    · omega
    · exact ht0_mono k₁ k₂ hk
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε_tol hε_tol
  let semSum (f : TestFn4D) : ℝ := ∑ p ∈ Finset.Iic s_n ×ˢ Finset.Iic s_n, SchwartzMap.seminorm ℂ p.1 p.2 f
  let shiftAt (s : ℝ) (h : ∀ j, 0 ≤ τ₀ j + s * Δτ j) (k : Fin n) : PosTestFn4D :=
    posShiftTime (∑ j : Fin d, if j.1 < k.1 then τ₀ j + s * Δτ j else 0)
      (Finset.sum_nonneg fun j _ => by split_ifs; exact h j; exact le_rfl) (l.1[k.1]'k.isLt)
  have hshift_eq (s : ℝ) (h : ∀ j, 0 ≤ τ₀ j + s * Δτ j) (k : Fin n) :
      (shiftAt s h k).1 = euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 := by
    change euclidTransTestFn (euclidTimeVec _) _ = _; congr 2
    simp only [t0, c, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hslope_tendsto (k : Fin n) :
      Tendsto (fun s : ℝ =>
        semSum (((s - s₀)⁻¹ : ℂ) • (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
          (c k : ℂ) • (posTimeDeriv (g k)).1)) (𝓝[≠] s₀) (𝓝 0) := by
    have hbase : Tendsto (fun s : ℝ =>
        ((s - s₀)⁻¹ : ℂ) • (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
          (c k : ℂ) • (posTimeDeriv (g k)).1) (𝓝[≠] s₀) (𝓝 0) := by
      by_cases hck : c k = 0
      · have h0 : ∀ s : ℝ, ((s - s₀)⁻¹ : ℂ) • (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
            (c k : ℂ) • (posTimeDeriv (g k)).1 = 0 := fun s => by simp [hck, g, posShiftTime]
        simp_rw [h0]; exact tendsto_const_nhds
      · have ht := tendsto_slope_euclidTrans_time (l.1[k.1]'k.isLt).1 (t0 k)
        have hcomp : Tendsto (fun s : ℝ => t0 k + (s - s₀) * c k) (𝓝[≠] s₀) (𝓝[≠] (t0 k)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using ((by fun_prop : Continuous fun s : ℝ => t0 k + (s - s₀) * c k).tendsto s₀).mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with s hs
          change t0 k + (s - s₀) * c k ≠ t0 k
          intro heq; exact hs (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (s - s₀) * c k = 0)).resolve_right hck))
        have hsub := ((ht.comp hcomp).const_smul (c k : ℂ)).sub_const
          ((c k : ℂ) • (-(euclidTransTestFn (euclidTimeVec (t0 k)) (timeDeriv1TestFn (l.1[k.1]'k.isLt).1))))
        rw [sub_self] at hsub
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        have hckC : (c k : ℂ) ≠ 0 := by exact_mod_cast hck
        have hsc : (c k : ℂ) * (((t0 k + (s - s₀) * c k : ℝ) : ℂ) - (t0 k : ℂ))⁻¹ = (((s : ℂ) - (s₀ : ℂ))⁻¹) := by
          push_cast; rw [add_sub_cancel_left, mul_inv]; field_simp [hckC]
        change (c k : ℂ) • ((((t0 k + (s - s₀) * c k : ℝ) : ℂ) - (t0 k : ℂ))⁻¹ • _) - _ = _
        rw [smul_smul, hsc]
        have hpd : (posTimeDeriv (g k)).1 = -(euclidTransTestFn (euclidTimeVec (t0 k)) (timeDeriv1TestFn (l.1[k.1]'k.isLt).1)) := by
          have h1 := congr_arg Subtype.val (posTimeDeriv_posShiftTime (t0 k) (ht0_nn k) (l.1[k.1]'k.isLt))
          ext x; simpa [g, posShiftTime, posTimeDeriv, euclidTransTestFn_apply] using congr_arg (fun f : TestFn4D => f x) h1
        rw [hpd]; rfl
    have hcont : Continuous semSum := continuous_finsetSum _ fun p _ => (schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm p
    simpa [Function.comp_def, semSum] using (hcont.tendsto 0).comp hbase
  have hshift_tendsto (k : Fin n) :
      Tendsto (fun s : ℝ => semSum (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1))
        (𝓝[≠] s₀) (𝓝 0) := by
    have hc1 : Continuous (fun s : ℝ => euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) :=
      ((continuous_euclidTransTestFn _).comp (continuous_pi fun μ => by
        fin_cases μ; · exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
        all_goals exact continuous_const)).sub continuous_const
    have hcont : Continuous semSum := continuous_finsetSum _ fun p _ => (schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm p
    have h0 : semSum (euclidTransTestFn (euclidTimeVec (t0 k)) (l.1[k.1]'k.isLt).1 - (g k).1) = 0 := by
      simp [semSum, g, posShiftTime]
    simpa [Function.comp_def, h0] using ((hcont.comp hc1).tendsto s₀).mono_left nhdsWithin_le_nhds
  let M_bound : ℝ := 1 + ∑ k : Fin n, (semSum (g k).1 + 1 + semSum (posTimeDeriv (g k)).1 * |c k|)
  have hM_ge1 : 1 ≤ M_bound := by
    have hnn : 0 ≤ ∑ k : Fin n, (semSum (g k).1 + 1 + semSum (posTimeDeriv (g k)).1 * |c k|) :=
      Finset.sum_nonneg fun k _ => by dsimp [semSum]; positivity
    dsimp only [M_bound]; linarith
  let err_tol : ℝ := ε_tol / ((C_n + 1) * ((n : ℝ) + 1) ^ 2 * M_bound ^ n + 1)
  have herr_pos : 0 < err_tol := div_pos hε_tol (by positivity)
  have hev_all : ∀ᶠ (s : ℝ) in 𝓝[≠] s₀,
      |s - s₀| < δ ∧
      (∀ k : Fin n, semSum ((((s : ℂ) - (s₀ : ℂ))⁻¹) • (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
          (c k : ℂ) • (posTimeDeriv (g k)).1) < err_tol) ∧
      (∀ k : Fin n, semSum (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) < min 1 err_tol) := by
    have h1 : ∀ᶠ (s : ℝ) in 𝓝[≠] s₀, |s - s₀| < δ :=
      Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ)) fun s hs => by
        simpa [Metric.mem_ball, Real.dist_eq] using hs
    have h2 : ∀ᶠ (s : ℝ) in 𝓝[≠] s₀, ∀ k : Fin n,
        semSum ((((s : ℂ) - (s₀ : ℂ))⁻¹) • (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
          (c k : ℂ) • (posTimeDeriv (g k)).1) < err_tol := by
      rw [Filter.eventually_all]; intro k
      exact (Metric.tendsto_nhds.mp (hslope_tendsto k) err_tol herr_pos).mono fun s hs => by
        have hnn : 0 ≤ semSum ((((s : ℂ) - (s₀ : ℂ))⁻¹) •
            (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
            (c k : ℂ) • (posTimeDeriv (g k)).1) :=
          Finset.sum_nonneg fun _ _ => apply_nonneg _ _
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hs
    have h3 : ∀ᶠ (s : ℝ) in 𝓝[≠] s₀, ∀ k : Fin n,
        semSum (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) < min 1 err_tol := by
      rw [Filter.eventually_all]; intro k
      exact (Metric.tendsto_nhds.mp (hshift_tendsto k) (min 1 err_tol) (lt_min zero_lt_one herr_pos)).mono fun s hs => by
        have hnn : 0 ≤ semSum (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) :=
          Finset.sum_nonneg fun _ _ => apply_nonneg _ _
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hs
    exact h1.and (h2.and h3)
  filter_upwards [hev_all, self_mem_nhdsWithin] with s ⟨hs_δ, hslope_s, hdiff_s⟩ _hs_ne
  have hpos_s : ∀ j, 0 ≤ τ₀ j + s * Δτ j := fun j => (hpos_near s hs_δ j).le
  have hpos_s0 : ∀ j, 0 ≤ τ₀ j + s₀ * Δτ j := fun j => (hs₀ j).le
  rw [dist_eq_norm, slope_def_module, dif_pos hpos_s, dif_pos hpos_s0]
  let wList (m : ℕ) : OSWord := List.ofFn fun k : Fin n => if k.1 < m then shiftAt s hpos_s k else g k
  have hw_ord (m : ℕ) : IsOrderedPosWord (wList m) := by
    let tm (k : Fin n) : ℝ := if k.1 < m then ∑ j : Fin d, if j.1 < k.1 then τ₀ j + s * Δτ j else 0 else t0 k
    have htm_nn (k : Fin n) : 0 ≤ tm k := by
      dsimp only [tm]; split_ifs
      · exact Finset.sum_nonneg fun j _ => by split_ifs; exact hpos_s j; exact le_rfl
      · exact ht0_nn k
    have h1 := isOrderedPosWord_of_slotShifts l tm htm_nn (hmix_mono s hs_δ m)
    have heq : (List.ofFn fun k : Fin n => posShiftTime (tm k) (htm_nn k) l.1[k.1]) = wList m := by
      apply List.ext_getElem; · simp [wList, n]
      · intro k hk1 hk2; simp only [wList, List.getElem_ofFn, tm]; split_ifs <;> rfl
    rwa [heq] at h1
  let w (m : ℕ) : OrderedOSWord := ⟨wList m, hw_ord m⟩
  have hw_len (m : ℕ) : (w m).1.length = n := List.length_ofFn
  have hw0 : w 0 = cumTimeShiftWord4D (fun j => τ₀ j + s₀ * Δτ j) hpos_s0 l := by
    apply Subtype.ext; apply List.ext_getElem; · simp [w, wList, cumTimeShiftWord4D, cumTimeShiftList4D, n]
    · intro k hk1 hk2; simp [w, wList, cumTimeShiftWord4D, cumTimeShiftList4D, g, t0]
  have hwn : w n = cumTimeShiftWord4D (fun j => τ₀ j + s * Δτ j) hpos_s l := by
    apply Subtype.ext; apply List.ext_getElem; · simp [w, wList, cumTimeShiftWord4D, cumTimeShiftList4D, n]
    · intro k hk1 hk2; simp [w, wList, cumTimeShiftWord4D, cumTimeShiftList4D, shiftAt]
  have htele : osEmbed1975 E (Finsupp.single (w n) 1) - osEmbed1975 E (Finsupp.single (w 0) 1) =
      ∑ k : Fin n, (osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1)) :=
    (sum_fin_sub (fun i => osEmbed1975 E (Finsupp.single (w i) 1)) n).symm
  rw [← hw0, ← hwn, htele, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hslot_le_M (k : Fin n) : semSum (g k).1 ≤ M_bound ∧ semSum (shiftAt s hpos_s k).1 ≤ M_bound ∧
      semSum ((c k : ℂ) • (posTimeDeriv (g k)).1) ≤ M_bound := by
    have hgk : semSum (g k).1 + 1 + semSum (posTimeDeriv (g k)).1 * |c k| ≤ M_bound := by
      have := Finset.single_le_sum (f := fun k' : Fin n => semSum (g k').1 + 1 + semSum (posTimeDeriv (g k')).1 * |c k'|)
        (fun k' _ => by dsimp [semSum]; positivity) (Finset.mem_univ k)
      dsimp only [M_bound]; linarith
    have hsk : semSum (shiftAt s hpos_s k).1 ≤ semSum (g k).1 + 1 := by
      have htri : semSum (shiftAt s hpos_s k).1 ≤ semSum ((shiftAt s hpos_s k).1 - (g k).1) + semSum (g k).1 := by
        dsimp only [semSum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => by
          simpa [sub_add_cancel] using map_add_le_add (SchwartzMap.seminorm ℂ p.1 p.2) ((shiftAt s hpos_s k).1 - (g k).1) (g k).1
      have hd1 : semSum ((shiftAt s hpos_s k).1 - (g k).1) < 1 := by
        rw [hshift_eq s hpos_s k]; exact (hdiff_s k).trans_le (min_le_left _ _)
      linarith
    have hck_smul : semSum ((c k : ℂ) • (posTimeDeriv (g k)).1) = semSum (posTimeDeriv (g k)).1 * |c k| := by
      dsimp only [semSum]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine ⟨by linarith [show 0 ≤ semSum (posTimeDeriv (g k)).1 * |c k| by dsimp [semSum]; positivity],
      by linarith [show 0 ≤ semSum (posTimeDeriv (g k)).1 * |c k| by dsimp [semSum]; positivity],
      by rw [hck_smul]; linarith [show 0 ≤ semSum (g k).1 by dsimp [semSum]; positivity]⟩
  have hterm_bd (k : Fin n) :
      ‖(s - s₀)⁻¹ • (osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1)) -
        (c k : ℂ) • osEmbed1975 E (Finsupp.single ⟨(List.ofFn g).set k.1 (posTimeDeriv (g k)), hg_deriv_ord k⟩ 1)‖ ≤
      C_n * ((n : ℝ) + 1) * err_tol * M_bound ^ n := by
    let slopeFn : PosTestFn4D := posSmul ((s - s₀)⁻¹ : ℂ) (posAdd (shiftAt s hpos_s k) (posSmul (-1) (g k)))
    let errFn : PosTestFn4D := posAdd slopeFn (posSmul (-1) (posSmul (c k : ℂ) (posTimeDeriv (g k))))
    have hlt : k.1 < (w k.1).1.length := by rw [hw_len]; exact k.isLt
    have hset1 : (w k.1).1.set k.1 (shiftAt s hpos_s k) = (w (k.1 + 1)).1 := by
      apply List.ext_getElem; · simp [w, wList]
      · intro m hm1 hm2
        by_cases hmk : m = k.1
        · subst hmk; simp [w, wList, List.getElem_set_self]
        · simp [w, wList, List.getElem_set_of_ne (Ne.symm hmk), le_iff_lt_or_eq, hmk]
    have hset0 : (w k.1).1.set k.1 (g k) = (w k.1).1 := by
      apply List.ext_getElem; · simp [w, wList]
      · intro m hm1 hm2
        by_cases hmk : m = k.1
        · subst hmk; simp [w, wList, List.getElem_set_self]
        · simp [w, wList, List.getElem_set_of_ne (Ne.symm hmk)]
    have hord1 : IsOrderedPosWord ((w k.1).1.set k.1 (shiftAt s hpos_s k)) := by rw [hset1]; exact (w (k.1 + 1)).2
    have hord0 : IsOrderedPosWord ((w k.1).1.set k.1 (g k)) := by rw [hset0]; exact (w k.1).2
    have hord_neg0 : IsOrderedPosWord ((w k.1).1.set k.1 (posSmul (-1) (g k))) :=
      isOrderedPosWord_set_posSmul _ k.1 hlt (-1) (g k) hord0
    have hord_diff : IsOrderedPosWord ((w k.1).1.set k.1 (posAdd (shiftAt s hpos_s k) (posSmul (-1) (g k)))) :=
      isOrderedPosWord_set_posAdd _ k.1 hlt _ _ hord1 hord_neg0
    have hord_slope : IsOrderedPosWord ((w k.1).1.set k.1 slopeFn) :=
      isOrderedPosWord_set_posSmul _ k.1 hlt _ _ hord_diff
    have hwk_diff : (s - s₀)⁻¹ • (osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1)) =
        osEmbed1975 E (Finsupp.single ⟨(w k.1).1.set k.1 slopeFn, hord_slope⟩ 1) := by
      have h1 := osEmbed_single_slot_smul E (w k.1).1 k.1 hlt ((s - s₀)⁻¹ : ℂ) _ hord_diff
      have h2 := osEmbed_single_slot_add E (w k.1).1 k.1 hlt _ _ hord1 hord_neg0
      have h3 := osEmbed_single_slot_smul E (w k.1).1 k.1 hlt (-1) (g k) hord0
      have hw1_eq : (⟨(w k.1).1.set k.1 (shiftAt s hpos_s k), hord1⟩ : OrderedOSWord) = w (k.1 + 1) := Subtype.ext hset1
      have hw0_eq : (⟨(w k.1).1.set k.1 (g k), hord0⟩ : OrderedOSWord) = w k.1 := Subtype.ext hset0
      rw [h1, h2, h3, hw1_eq, hw0_eq]
      have hcast : (((s - s₀)⁻¹ : ℝ) : ℂ) = ((s : ℂ) - (s₀ : ℂ))⁻¹ := by push_cast; rfl
      rw [← Complex.coe_smul, hcast]; simp [sub_eq_add_neg]
    have hw'_ord (m : ℕ) (hm : m ≤ k.1) :
        IsOrderedPosWord ((w m).1.set k.1 (posSmul (c k : ℂ) (posTimeDeriv (g k)))) := by
      have hk_slot : (w m).1[k.1]'(by rw [hw_len]; exact k.isLt) = g k := by
        simp [w, wList, show ¬ k.1 < m by omega]
      have hd : IsOrderedPosWord ((w m).1.set k.1 (posTimeDeriv (g k))) := by
        have h1 := isOrderedPosWord_set_posTimeDeriv (w m) ⟨k.1, by rw [hw_len]; exact k.isLt⟩
        rwa [hk_slot] at h1
      exact isOrderedPosWord_set_posSmul _ k.1 (by rw [hw_len]; exact k.isLt) (c k : ℂ) _ hd
    let w' (m : ℕ) (hm : m ≤ k.1) : OrderedOSWord :=
      ⟨(w m).1.set k.1 (posSmul (c k : ℂ) (posTimeDeriv (g k))), hw'_ord m hm⟩
    have hord_err : IsOrderedPosWord ((w k.1).1.set k.1 errFn) :=
      isOrderedPosWord_set_posAdd _ k.1 hlt _ _ hord_slope
        (isOrderedPosWord_set_posSmul _ k.1 hlt (-1) _ (hw'_ord k.1 le_rfl))
    have hpart1 : osEmbed1975 E (Finsupp.single ⟨(w k.1).1.set k.1 slopeFn, hord_slope⟩ 1) -
        osEmbed1975 E (Finsupp.single (w' k.1 le_rfl) 1) =
        osEmbed1975 E (Finsupp.single ⟨(w k.1).1.set k.1 errFn, hord_err⟩ 1) := by
      have h1 := osEmbed_single_slot_add E (w k.1).1 k.1 hlt slopeFn _ hord_slope
        (isOrderedPosWord_set_posSmul _ k.1 hlt (-1) _ (hw'_ord k.1 le_rfl))
      have h2 := osEmbed_single_slot_smul E (w k.1).1 k.1 hlt (-1) _ (hw'_ord k.1 le_rfl)
      rw [h1, h2]; simp [w', sub_eq_add_neg]
    have hpart2 : osEmbed1975 E (Finsupp.single (w' 0 (Nat.zero_le _)) 1) =
        (c k : ℂ) • osEmbed1975 E (Finsupp.single ⟨(List.ofFn g).set k.1 (posTimeDeriv (g k)), hg_deriv_ord k⟩ 1) := by
      have hw0' : (w 0).1 = List.ofFn g := by apply List.ext_getElem <;> simp [w, wList]
      have h1 := osEmbed_single_slot_smul E (List.ofFn g) k.1 (by simp [n]) (c k : ℂ) (posTimeDeriv (g k)) (hg_deriv_ord k)
      have heq : w' 0 (Nat.zero_le _) =
          ⟨(List.ofFn g).set k.1 (posSmul (c k : ℂ) (posTimeDeriv (g k))),
            isOrderedPosWord_set_posSmul _ k.1 (by simp [n]) _ _ (hg_deriv_ord k)⟩ := Subtype.ext (by simp [w', hw0'])
      rw [heq, h1]
    have hsplit : (s - s₀)⁻¹ • (osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1)) -
        (c k : ℂ) • osEmbed1975 E (Finsupp.single ⟨(List.ofFn g).set k.1 (posTimeDeriv (g k)), hg_deriv_ord k⟩ 1) =
        osEmbed1975 E (Finsupp.single ⟨(w k.1).1.set k.1 errFn, hord_err⟩ 1) +
        ∑ j : Fin k.1, (osEmbed1975 E (Finsupp.single (w' (j.1 + 1) j.isLt) 1) -
          osEmbed1975 E (Finsupp.single (w' j.1 j.isLt.le) 1)) := by
      let f_w' (i : ℕ) : OSHilbert1975 E :=
        if hi : i ≤ k.1 then osEmbed1975 E (Finsupp.single (w' i hi) 1) else 0
      have htele' := (sum_fin_sub f_w' k.1).symm
      have hsum_eq : ∑ j : Fin k.1, (f_w' (j.1 + 1) - f_w' j.1) =
          ∑ j : Fin k.1, (osEmbed1975 E (Finsupp.single (w' (j.1 + 1) j.isLt) 1) -
            osEmbed1975 E (Finsupp.single (w' j.1 j.isLt.le) 1)) :=
        Finset.sum_congr rfl fun j _ => by simp [f_w', j.isLt, j.isLt.le]
      simp only [f_w', le_rfl, Nat.zero_le, ↓reduceDIte, hsum_eq] at htele'
      rw [hwk_diff, ← hpart2, ← htele', ← hpart1]; abel
    rw [hsplit]
    have hb1 : ‖osEmbed1975 E (Finsupp.single ⟨(w k.1).1.set k.1 errFn, hord_err⟩ 1)‖ ≤ C_n * (err_tol * M_bound ^ n) := by
      have hlen_e : ((w k.1).1.set k.1 errFn).length = n := by simp [hw_len]
      refine (hbd_n _ hlen_e).trans (mul_le_mul_of_nonneg_left ?_ hCn_nn)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_err : semSum (((w k.1).1.set k.1 errFn)[k.1]'(hlen_e.symm ▸ k.isLt)).1 ≤ err_tol := by
        simp only [List.getElem_set_self]
        have heq : errFn.1 = (((s : ℂ) - (s₀ : ℂ))⁻¹) • (euclidTransTestFn (euclidTimeVec (t0 k + (s - s₀) * c k)) (l.1[k.1]'k.isLt).1 - (g k).1) -
            (c k : ℂ) • (posTimeDeriv (g k)).1 := by
          ext x; simp [errFn, slopeFn, posAdd, posSmul, hshift_eq s hpos_s k, sub_eq_add_neg]
        rw [heq]; exact (hslope_s k).le
      have hrest : (∏ i ∈ Finset.univ.erase k, semSum (((w k.1).1.set k.1 errFn)[i.1]'(hlen_e.symm ▸ i.isLt)).1) ≤
          M_bound ^ (n - 1) := by
        have hcard : (Finset.univ.erase k).card = n - 1 := by simp [Finset.card_erase_of_mem]
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun i hi => ?_
        have hne : k.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h.symm)
        simp only [List.getElem_set_of_ne hne, w, wList, List.getElem_ofFn]
        split_ifs
        · exact (hslot_le_M i).2.1
        · exact (hslot_le_M i).1
      calc _ ≤ err_tol * M_bound ^ (n - 1) := mul_le_mul hk_err hrest
              (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) herr_pos.le
        _ ≤ err_tol * M_bound ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM_ge1 (Nat.sub_le n 1)) herr_pos.le
    have hb2 : ‖∑ j : Fin k.1, (osEmbed1975 E (Finsupp.single (w' (j.1 + 1) j.isLt) 1) -
        osEmbed1975 E (Finsupp.single (w' j.1 j.isLt.le) 1))‖ ≤ (n : ℝ) * (C_n * (err_tol * M_bound ^ n)) := by
      refine (norm_sum_le _ _).trans ?_
      have hj_bd (j : Fin k.1) :
          ‖osEmbed1975 E (Finsupp.single (w' (j.1 + 1) j.isLt) 1) -
            osEmbed1975 E (Finsupp.single (w' j.1 j.isLt.le) 1)‖ ≤ C_n * (err_tol * M_bound ^ n) := by
        let jn : Fin n := ⟨j.1, j.isLt.trans k.isLt⟩
        let df : PosTestFn4D := posAdd (shiftAt s hpos_s jn) (posSmul (-1) (g jn))
        have hltj : j.1 < (w' j.1 j.isLt.le).1.length := by simp [w', hw_len]; omega
        have hset1' : (w' j.1 j.isLt.le).1.set j.1 (shiftAt s hpos_s jn) = (w' (j.1 + 1) j.isLt).1 := by
          apply List.ext_getElem; · simp [w', hw_len]
          · intro m hm1 hm2
            have hne_k : j.1 ≠ k.1 := Nat.ne_of_lt j.isLt
            by_cases hmj : m = j.1
            · subst hmj; simp [w', w, wList, List.getElem_set_self, List.getElem_set_of_ne hne_k.symm, jn]
            · by_cases hmk : m = k.1
              · subst hmk; simp [w', List.getElem_set_of_ne (Ne.symm hmj), List.getElem_set_self]
              · simp [w', w, wList, List.getElem_set_of_ne (Ne.symm hmj), List.getElem_set_of_ne (Ne.symm hmk),
                  le_iff_lt_or_eq, hmj]
        have hset0' : (w' j.1 j.isLt.le).1.set j.1 (g jn) = (w' j.1 j.isLt.le).1 := by
          apply List.ext_getElem; · simp [w', hw_len]
          · intro m hm1 hm2
            have hne_k : j.1 ≠ k.1 := Nat.ne_of_lt j.isLt
            by_cases hmj : m = j.1
            · subst hmj; simp [w', w, wList, List.getElem_set_self, List.getElem_set_of_ne hne_k.symm, jn]
            · simp [w', List.getElem_set_of_ne (Ne.symm hmj)]
        have hord1' : IsOrderedPosWord ((w' j.1 j.isLt.le).1.set j.1 (shiftAt s hpos_s jn)) := by
          rw [hset1']; exact (w' (j.1 + 1) j.isLt).2
        have hord0' : IsOrderedPosWord ((w' j.1 j.isLt.le).1.set j.1 (g jn)) := by
          rw [hset0']; exact (w' j.1 j.isLt.le).2
        have hord_neg' : IsOrderedPosWord ((w' j.1 j.isLt.le).1.set j.1 (posSmul (-1) (g jn))) :=
          isOrderedPosWord_set_posSmul _ j.1 hltj (-1) (g jn) hord0'
        have hord_df : IsOrderedPosWord ((w' j.1 j.isLt.le).1.set j.1 df) :=
          isOrderedPosWord_set_posAdd _ j.1 hltj _ _ hord1' hord_neg'
        have hdiff_eq : osEmbed1975 E (Finsupp.single (w' (j.1 + 1) j.isLt) 1) -
            osEmbed1975 E (Finsupp.single (w' j.1 j.isLt.le) 1) =
            osEmbed1975 E (Finsupp.single ⟨(w' j.1 j.isLt.le).1.set j.1 df, hord_df⟩ 1) := by
          have h1 := osEmbed_single_slot_add E (w' j.1 j.isLt.le).1 j.1 hltj _ _ hord1' hord_neg'
          have h2 := osEmbed_single_slot_smul E (w' j.1 j.isLt.le).1 j.1 hltj (-1) (g jn) hord0'
          have heq1 : (⟨(w' j.1 j.isLt.le).1.set j.1 (shiftAt s hpos_s jn), hord1'⟩ : OrderedOSWord) =
              w' (j.1 + 1) j.isLt := Subtype.ext hset1'
          have heq0 : (⟨(w' j.1 j.isLt.le).1.set j.1 (g jn), hord0'⟩ : OrderedOSWord) =
              w' j.1 j.isLt.le := Subtype.ext hset0'
          rw [h1, h2, heq1, heq0]; simp [sub_eq_add_neg]
        rw [hdiff_eq]
        have hlen_d : ((w' j.1 j.isLt.le).1.set j.1 df).length = n := by simp [w', hw_len]
        refine (hbd_n _ hlen_d).trans (mul_le_mul_of_nonneg_left ?_ hCn_nn)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jn)]
        have hj_err : semSum (((w' j.1 j.isLt.le).1.set j.1 df)[jn.1]'(hlen_d.symm ▸ jn.isLt)).1 ≤ err_tol := by
          simp only [jn, List.getElem_set_self]
          have heq : df.1 = euclidTransTestFn (euclidTimeVec (t0 jn + (s - s₀) * c jn)) (l.1[jn.1]'jn.isLt).1 - (g jn).1 := by
            ext x; simp [df, posAdd, posSmul, hshift_eq s hpos_s jn, sub_eq_add_neg]
          rw [heq]; exact ((hdiff_s jn).trans_le (min_le_right _ _)).le
        have hrest : (∏ i ∈ Finset.univ.erase jn, semSum (((w' j.1 j.isLt.le).1.set j.1 df)[i.1]'(hlen_d.symm ▸ i.isLt)).1) ≤
            M_bound ^ (n - 1) := by
          have hcard : (Finset.univ.erase jn).card = n - 1 := by simp [Finset.card_erase_of_mem]
          rw [← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun i hi => ?_
          have hne_j : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h.symm)
          simp only [List.getElem_set_of_ne hne_j, w']
          by_cases hik : k = i
          · subst hik; simp only [List.getElem_set_self]; exact (hslot_le_M k).2.2
          · have hne_k : k.1 ≠ i.1 := fun h => hik (Fin.ext h)
            simp only [List.getElem_set_of_ne hne_k, w, wList, List.getElem_ofFn]
            split_ifs
            · exact (hslot_le_M i).2.1
            · exact (hslot_le_M i).1
        calc _ ≤ err_tol * M_bound ^ (n - 1) := mul_le_mul hj_err hrest
                (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) herr_pos.le
          _ ≤ err_tol * M_bound ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM_ge1 (Nat.sub_le n 1)) herr_pos.le
      refine (Finset.sum_le_sum fun j _ => hj_bd j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le)
        (mul_nonneg hCn_nn (mul_nonneg herr_pos.le (pow_nonneg (by linarith [hM_ge1]) n)))
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (ring_add_mul C_n err_tol (M_bound ^ n) n))
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun k _ => hterm_bd k).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact err_tol_bound hCn_nn hM_ge1 hε_tol

/-- **Exact 1D Real-Ray Derivative of `regStateVec4D`:** along any straight positive-time ray
`s ↦ τ₀ + s • Δτ` (with fixed spatial shifts `y`), `regStateVec4D` is differentiable with
derivative `∑ j, (Δτ j : ℂ) • regStateVec4D ... (Function.update α j (α j + 1)) ...`. -/
theorem hasDerivAt_regStateVec4D_ray (E : OS1975SchwingerSystem4D) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (α : Fin d → ℕ) (τ₀ Δτ : Fin d → ℝ) (y : Fin d → Fin 3 → ℝ)
    {s₀ : ℝ} (hs₀ : ∀ j, 0 < τ₀ j + s₀ * Δτ j) :
    HasDerivAt
      (fun s : ℝ => if h : ∀ j, 0 < τ₀ j + s * Δτ j then
          regStateVec4D E d ε hε α (fun j => τ₀ j + s * Δτ j) h y
        else 0)
      (∑ j : Fin d, (Δτ j : ℂ) •
        regStateVec4D E d ε hε (Function.update α j (α j + 1))
          (fun j => τ₀ j + s₀ * Δτ j) hs₀ y) s₀ := by
  let P : OrderedBorchersAlg := regStateUnshifted4D ε hε d α y
  have hP_len : ∀ l ∈ P.support, l.1.length ≤ d + 1 := fun l hl =>
    (regStateUnshifted4D_support_length ε hε d α y l hl).le
  have hP_deriv : HasDerivAt
      (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
          osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s * Δτ j) h P)
        else 0)
      (∑ j : Fin d, (Δτ j : ℂ) •
        osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
          (tailTimeDeriv4D j P))) s₀ := by
    have hP_sum : P = ∑ l ∈ P.support, Finsupp.single l (P l) := (Finsupp.sum_single P).symm
    have hfin : ∀ (S : Finset OrderedOSWord), (∀ l ∈ S, l.1.length ≤ d + 1) →
        HasDerivAt
          (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
              osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s * Δτ j) h (∑ l ∈ S, Finsupp.single l (P l)))
            else 0)
          (∑ j : Fin d, (Δτ j : ℂ) •
            osEmbed1975 E (cumTimeShift4D (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
              (tailTimeDeriv4D j (∑ l ∈ S, Finsupp.single l (P l))))) s₀ := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty, map_zero, dite_eq_ite, ite_self, smul_zero, Finset.sum_const_zero]
        exact hasDerivAt_const s₀ 0
      | insert l S hl ih =>
        intro hS
        have hl_d := (hasDerivAt_osEmbed_cumTimeShiftWord4D E l (hS l (Finset.mem_insert_self _ _)) τ₀ Δτ hs₀).const_smul (P l)
        have hS_d := ih fun u hu => hS u (Finset.mem_insert_of_mem hu)
        refine ((hl_d.add hS_d).congr_of_eventuallyEq ?_).congr_deriv ?_
        · refine Filter.Eventually.of_forall fun s => ?_
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_insert hl]
          by_cases h : ∀ j, 0 ≤ τ₀ j + s * Δτ j
          · simp only [dif_pos h, map_add, cumTimeShift4D_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          · simp [dif_neg h]
        · simp only [Finset.sum_insert hl, map_add, tailTimeDeriv4D_single, map_smul, smul_add,
            Finset.sum_add_distrib, Finset.smul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => smul_comm (P l) (Δτ j : ℂ) _
    rw [hP_sum]; exact hfin P.support hP_len
  have hopen : IsOpen {s : ℝ | ∀ j : Fin d, 0 < τ₀ j + s * Δτ j} := by
    rw [show {s : ℝ | ∀ j : Fin d, 0 < τ₀ j + s * Δτ j} = ⋂ j : Fin d, {s : ℝ | 0 < τ₀ j + s * Δτ j} by ext s; simp]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  refine (hP_deriv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hopen.mem_nhds hs₀] with s hs
    have hs' : ∀ j, 0 ≤ τ₀ j + s * Δτ j := fun j => (hs j).le
    rw [dif_pos hs, dif_pos hs']
    exact congr_arg (osEmbed1975 E) (cumTimeShift4D_regStateUnshifted4D ε hε d α _ hs y).symm
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; dsimp only [regStateVec4D, P]
    rw [tailTimeDeriv4D_regStateUnshifted4D, cumTimeShift4D_regStateUnshifted4D]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
