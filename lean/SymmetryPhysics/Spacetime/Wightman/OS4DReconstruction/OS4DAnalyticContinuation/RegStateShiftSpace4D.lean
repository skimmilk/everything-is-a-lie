/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.CumTimeShift4D

/-!
# Ordered Slot-Shift Helpers and Spatial Continuity of `regStateVec4D`

Proves order-preservation of monotone slot time shifts and arbitrary slot spatial shifts, together
with spatial continuity `continuous_regStateVec4D_space` of `y ↦ regStateVec4D E d ε hε α τ hτ y`
in `OSHilbert1975 E`.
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

lemma sum_fin_sub {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    (∑ k : Fin n, (f (k.1 + 1) - f k.1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; abel

lemma isOrderedPosWord_of_slotShifts (l : OrderedOSWord) (t : Fin l.1.length → ℝ)
    (ht_nn : ∀ k, 0 ≤ t k) (ht_mono : ∀ i j : Fin l.1.length, i < j → t i ≤ t j) :
    IsOrderedPosWord (List.ofFn fun k : Fin l.1.length => posShiftTime (t k) (ht_nn k) l.1[k.1]) := by
  intro x hx
  have hlen : (List.ofFn fun k : Fin l.1.length => posShiftTime (t k) (ht_nn k) l.1[k.1]).length = l.1.length :=
    List.length_ofFn
  let x' : Fin l.1.length → Momentum := fun k => x (k.cast hlen.symm) - euclidTimeVec (t k)
  have hprod : prodSchwartz (fun k : Fin (List.ofFn fun r : Fin l.1.length =>
        posShiftTime (t r) (ht_nn r) l.1[r.1]).length =>
        ((List.ofFn fun r : Fin l.1.length => posShiftTime (t r) (ht_nn r) l.1[r.1])[k.1]).1) x =
      prodSchwartz (fun k : Fin l.1.length => (l.1[k.1]).1) x' := by
    change (∏ k : Fin (List.ofFn fun r : Fin l.1.length =>
        posShiftTime (t r) (ht_nn r) l.1[r.1]).length, _) = ∏ k : Fin l.1.length, _
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun k => by
      simp only [List.getElem_ofFn, posShiftTime, euclidTransTestFn_apply, x']; rfl
  rw [hprod]
  exact l.2 x' fun hord => hx ⟨fun i => by
    have hi := hord.1 (i.cast hlen)
    have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
    simp only [x', hci, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero] at hi
    linarith [ht_nn (i.cast hlen)],
    fun i j hij => by
      have hij' := hord.2 (i.cast hlen) (j.cast hlen) hij
      have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
      have hcj : Fin.cast hlen.symm (j.cast hlen) = j := Fin.ext rfl
      simp only [x', hci, hcj, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero] at hij'
      linarith [ht_mono (i.cast hlen) (j.cast hlen) hij]⟩

lemma isOrderedPosWord_of_spaceShifts (l : OrderedOSWord) (a : Fin l.1.length → Fin 3 → ℝ) :
    IsOrderedPosWord (List.ofFn fun k : Fin l.1.length => posShiftSpace (a k) l.1[k.1]) := by
  intro x hx
  have hlen : (List.ofFn fun k : Fin l.1.length => posShiftSpace (a k) l.1[k.1]).length = l.1.length :=
    List.length_ofFn
  let x' : Fin l.1.length → Momentum := fun k => x (k.cast hlen.symm) - euclidSpaceVec (a k)
  have hprod : prodSchwartz (fun k : Fin (List.ofFn fun r : Fin l.1.length =>
        posShiftSpace (a r) l.1[r.1]).length =>
        ((List.ofFn fun r : Fin l.1.length => posShiftSpace (a r) l.1[r.1])[k.1]).1) x =
      prodSchwartz (fun k : Fin l.1.length => (l.1[k.1]).1) x' := by
    change (∏ k : Fin (List.ofFn fun r : Fin l.1.length => posShiftSpace (a r) l.1[r.1]).length, _) =
      ∏ k : Fin l.1.length, _
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun k => by
      simp only [List.getElem_ofFn, posShiftSpace, euclidTransTestFn_apply, x']; rfl
  rw [hprod]
  exact l.2 x' fun hord => hx ⟨fun i => by
    have hi := hord.1 (i.cast hlen); have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
    simp only [x', hci, Pi.sub_apply, euclidSpaceVec, Matrix.cons_val_zero, sub_zero] at hi
    exact hi,
    fun i j hij => by
      have hij' := hord.2 (i.cast hlen) (j.cast hlen) hij
      have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
      have hcj : Fin.cast hlen.symm (j.cast hlen) = j := Fin.ext rfl
      simp only [x', hci, hcj, Pi.sub_apply, euclidSpaceVec, Matrix.cons_val_zero, sub_zero] at hij'
      exact hij'⟩

private lemma continuous_osEmbed_cumSpaceShiftWord4D {d : ℕ} (E : OS1975SchwingerSystem4D) (l : OrderedOSWord) :
    Continuous (fun y : Fin d → Fin 3 → ℝ => osEmbed1975 E (Finsupp.single (cumSpaceShiftWord4D y l) 1)) := by
  let n : ℕ := l.1.length
  obtain ⟨C_n, s_n, hCn_nn, hbd_n⟩ := norm_osEmbed_single_le_seminorms E n
  let semSum (f : TestFn4D) : ℝ := ∑ p ∈ Finset.Iic s_n ×ˢ Finset.Iic s_n, SchwartzMap.seminorm ℂ p.1 p.2 f
  rw [continuous_iff_continuousAt]; intro y₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε_tol hε_tol
  let g (k : Fin n) : PosTestFn4D := posShiftSpace (∑ j : Fin d, if j.1 < k.1 then y₀ j else 0) (l.1[k.1]'k.isLt)
  let hshift (y : Fin d → Fin 3 → ℝ) (k : Fin n) : PosTestFn4D :=
    posShiftSpace (∑ j : Fin d, if j.1 < k.1 then y j else 0) (l.1[k.1]'k.isLt)
  let M_bound : ℝ := 1 + ∑ k : Fin n, (semSum (g k).1 + 1)
  have hM_ge1 : 1 ≤ M_bound := by
    have hnn : 0 ≤ ∑ k : Fin n, (semSum (g k).1 + 1) := Finset.sum_nonneg fun k _ => by dsimp [semSum]; positivity
    dsimp only [M_bound]; linarith
  let err_tol : ℝ := ε_tol / ((C_n + 1) * ((n : ℝ) + 1) * M_bound ^ n + 1)
  have herr_pos : 0 < err_tol := div_pos hε_tol (by positivity)
  have hdiff_tendsto (k : Fin n) :
      Tendsto (fun y : Fin d → Fin 3 → ℝ => semSum ((hshift y k).1 - (g k).1)) (𝓝 y₀) (𝓝 0) := by
    have hsum_c : Continuous (fun y : Fin d → Fin 3 → ℝ => ∑ j : Fin d, if j.1 < k.1 then y j else 0) :=
      continuous_finsetSum _ fun j _ => by by_cases hjk : j.1 < k.1 <;> simp only [hjk, ↓reduceIte]; exact continuous_apply j; exact continuous_const
    have hev_cont : Continuous (euclidSpaceVec : (Fin 3 → ℝ) → Momentum) := continuous_pi fun μ => by
      fin_cases μ; exact (by simpa [euclidSpaceVec] using (continuous_const : Continuous fun _ : Fin 3 → ℝ => (0 : ℝ)))
      all_goals simpa [euclidSpaceVec] using (continuous_apply _)
    have hc1 : Continuous (fun y : Fin d → Fin 3 → ℝ => (hshift y k).1 - (g k).1) :=
      ((continuous_euclidTransTestFn _).comp (hev_cont.comp hsum_c)).sub continuous_const
    have hcont : Continuous semSum := continuous_finsetSum _ fun p _ => (schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm p
    have h0 : semSum ((hshift y₀ k).1 - (g k).1) = 0 := by simp [semSum, hshift, g]
    simpa [Function.comp_def, h0] using (hcont.comp hc1).tendsto y₀
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ k : Fin n, semSum ((hshift y k).1 - (g k).1) < min 1 err_tol := by
    rw [Filter.eventually_all]; intro k
    exact (Metric.tendsto_nhds.mp (hdiff_tendsto k) (min 1 err_tol) (lt_min zero_lt_one herr_pos)).mono fun y hy => by
      have hnn : 0 ≤ semSum ((hshift y k).1 - (g k).1) := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hy
  filter_upwards [hev] with y hy
  rw [dist_eq_norm]
  let wList (m : ℕ) : OSWord := List.ofFn fun k : Fin n => if k.1 < m then hshift y k else g k
  have hw_ord (m : ℕ) : IsOrderedPosWord (wList m) := by
    let am (k : Fin n) : Fin 3 → ℝ := if k.1 < m then ∑ j : Fin d, if j.1 < k.1 then y j else 0 else ∑ j : Fin d, if j.1 < k.1 then y₀ j else 0
    have h1 := isOrderedPosWord_of_spaceShifts l am
    have heq : (List.ofFn fun k : Fin n => posShiftSpace (am k) l.1[k.1]) = wList m := by
      apply List.ext_getElem; · simp [wList, n]
      · intro k hk1 hk2; simp only [wList, List.getElem_ofFn, am]; split_ifs <;> rfl
    rwa [heq] at h1
  let w (m : ℕ) : OrderedOSWord := ⟨wList m, hw_ord m⟩
  have hw_len (m : ℕ) : (w m).1.length = n := List.length_ofFn
  have hw0 : w 0 = cumSpaceShiftWord4D y₀ l := by
    apply Subtype.ext; apply List.ext_getElem; · simp [w, wList, cumSpaceShiftWord4D, cumSpaceShiftList4D, n]
    · intro k hk1 hk2; simp [w, wList, cumSpaceShiftWord4D, cumSpaceShiftList4D, g]
  have hwn : w n = cumSpaceShiftWord4D y l := by
    apply Subtype.ext; apply List.ext_getElem; · simp [w, wList, cumSpaceShiftWord4D, cumSpaceShiftList4D, n]
    · intro k hk1 hk2; simp [w, wList, cumSpaceShiftWord4D, cumSpaceShiftList4D, hshift]
  have htele : osEmbed1975 E (Finsupp.single (w n) 1) - osEmbed1975 E (Finsupp.single (w 0) 1) =
      ∑ k : Fin n, (osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1)) :=
    (sum_fin_sub (fun i => osEmbed1975 E (Finsupp.single (w i) 1)) n).symm
  rw [← hw0, ← hwn, htele]
  have hslot_le (k : Fin n) : semSum (g k).1 ≤ M_bound ∧ semSum (hshift y k).1 ≤ M_bound := by
    have hgk : semSum (g k).1 + 1 ≤ M_bound := by
      have := Finset.single_le_sum (f := fun k' : Fin n => semSum (g k').1 + 1)
        (fun k' _ => by dsimp [semSum]; positivity) (Finset.mem_univ k)
      dsimp only [M_bound]; linarith
    have htri : semSum (hshift y k).1 ≤ semSum ((hshift y k).1 - (g k).1) + semSum (g k).1 := by
      dsimp only [semSum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => by
        simpa [sub_add_cancel] using map_add_le_add (SchwartzMap.seminorm ℂ p.1 p.2) ((hshift y k).1 - (g k).1) (g k).1
    exact ⟨by linarith, by linarith [(hy k).trans_le (min_le_left _ _)]⟩
  have hterm (k : Fin n) :
      ‖osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1)‖ ≤
        C_n * (err_tol * M_bound ^ n) := by
    let df : PosTestFn4D := posAdd (hshift y k) (posSmul (-1) (g k))
    have hlt : k.1 < (w k.1).1.length := by rw [hw_len]; exact k.isLt
    have hset1 : (w k.1).1.set k.1 (hshift y k) = (w (k.1 + 1)).1 := by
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
    have hord1 : IsOrderedPosWord ((w k.1).1.set k.1 (hshift y k)) := by rw [hset1]; exact (w (k.1 + 1)).2
    have hord0 : IsOrderedPosWord ((w k.1).1.set k.1 (g k)) := by rw [hset0]; exact (w k.1).2
    have hord_neg : IsOrderedPosWord ((w k.1).1.set k.1 (posSmul (-1) (g k))) :=
      isOrderedPosWord_set_posSmul _ k.1 hlt (-1) (g k) hord0
    have hord_df : IsOrderedPosWord ((w k.1).1.set k.1 df) :=
      isOrderedPosWord_set_posAdd _ k.1 hlt _ _ hord1 hord_neg
    have heq : osEmbed1975 E (Finsupp.single (w (k.1 + 1)) 1) - osEmbed1975 E (Finsupp.single (w k.1) 1) =
        osEmbed1975 E (Finsupp.single ⟨(w k.1).1.set k.1 df, hord_df⟩ 1) := by
      have h1 := osEmbed_single_slot_add E (w k.1).1 k.1 hlt _ _ hord1 hord_neg
      have h2 := osEmbed_single_slot_smul E (w k.1).1 k.1 hlt (-1) (g k) hord0
      have heq1 : (⟨(w k.1).1.set k.1 (hshift y k), hord1⟩ : OrderedOSWord) = w (k.1 + 1) := Subtype.ext hset1
      have heq0 : (⟨(w k.1).1.set k.1 (g k), hord0⟩ : OrderedOSWord) = w k.1 := Subtype.ext hset0
      rw [h1, h2, heq1, heq0]; simp [sub_eq_add_neg]
    rw [heq]
    have hlen_d : ((w k.1).1.set k.1 df).length = n := by simp [hw_len]
    refine (hbd_n _ hlen_d).trans (mul_le_mul_of_nonneg_left ?_ hCn_nn)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_err : semSum (((w k.1).1.set k.1 df)[k.1]'(hlen_d.symm ▸ k.isLt)).1 ≤ err_tol := by
      simp only [List.getElem_set_self]
      have h1 : df.1 = (hshift y k).1 - (g k).1 := by ext x; simp [df, posAdd, posSmul, sub_eq_add_neg]
      rw [h1]; exact ((hy k).trans_le (min_le_right _ _)).le
    have hrest : (∏ i ∈ Finset.univ.erase k, semSum (((w k.1).1.set k.1 df)[i.1]'(hlen_d.symm ▸ i.isLt)).1) ≤
        M_bound ^ (n - 1) := by
      have hcard : (Finset.univ.erase k).card = n - 1 := by simp [Finset.card_erase_of_mem]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun i hi => ?_
      have hne : k.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h.symm)
      simp only [List.getElem_set_of_ne hne, w, wList, List.getElem_ofFn]
      split_ifs
      · exact (hslot_le i).2
      · exact (hslot_le i).1
    calc _ ≤ err_tol * M_bound ^ (n - 1) := mul_le_mul hk_err hrest
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) herr_pos.le
      _ ≤ err_tol * M_bound ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM_ge1 (Nat.sub_le n 1)) herr_pos.le
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun k _ => hterm k).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (n : ℝ) * (C_n * (err_tol * M_bound ^ n)) ≤ ((C_n + 1) * ((n : ℝ) + 1) * M_bound ^ n) * err_tol := by
    have hnn_M : 0 ≤ M_bound ^ n := pow_nonneg (by linarith [hM_ge1]) n
    have hnc : (n : ℝ) * C_n ≤ (C_n + 1) * ((n : ℝ) + 1) := by
      linarith [mul_le_mul (by linarith : C_n ≤ C_n + 1) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith)]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc hnn_M) herr_pos.le
    exact (by ring : (n : ℝ) * (C_n * (err_tol * M_bound ^ n)) = (n : ℝ) * C_n * M_bound ^ n * err_tol).le.trans h3
  have h2 : ((C_n + 1) * ((n : ℝ) + 1) * M_bound ^ n) * err_tol < ε_tol := by
    set D : ℝ := (C_n + 1) * ((n : ℝ) + 1) * M_bound ^ n
    have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (pow_nonneg (by linarith [hM_ge1]) n)
    dsimp only [err_tol]; rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < D + 1)]
    linarith [mul_lt_mul_of_pos_right (by linarith : D < D + 1) hε_tol]
  exact h1.trans_lt h2

/-- Spatial continuity of `regStateVec4D` in `y ∈ (ℝ³)^d`. -/
theorem continuous_regStateVec4D_space (E : OS1975SchwingerSystem4D) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (α : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) :
    Continuous (fun y : Fin d → Fin 3 → ℝ => regStateVec4D E d ε hε α τ hτ y) := by
  let P : OrderedBorchersAlg := regStatePoly4D ε hε d α τ hτ 0
  have heq : (fun y : Fin d → Fin 3 → ℝ => regStateVec4D E d ε hε α τ hτ y) =
      fun y => osEmbed1975 E (cumSpaceShift4D y P) :=
    funext fun y => congr_arg (osEmbed1975 E) (cumSpaceShift4D_regStatePoly4D_zero ε hε d α τ hτ y).symm
  rw [heq]; refine Finsupp.induction_linear P (by simpa using continuous_const) (fun P₁ P₂ h1 h2 => ?_) (fun l c => ?_)
  · exact (h1.add h2).congr fun y => by simp
  · exact ((continuous_osEmbed_cumSpaceShiftWord4D E l).const_smul c).congr fun y => by
      simp only [Pi.smul_apply, cumSpaceShift4D_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Shifted `(m + 1)`-tuple of Gevrey-2 bumps at separated Euclidean times. -/
def shiftedGevreyBumps4D (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (τ : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) : Fin (m + 1) → TestFn4D :=
  fun k => euclidTransTestFn
    (euclidTimeVec ((k.1 : ℝ) * ε + ∑ j : Fin m, if j.1 < k.1 then τ j else 0) +
     euclidSpaceVec (∑ j : Fin m, if j.1 < k.1 then y j else 0))
    (gevreyBump4D ε hε)

/-- The shifted Gevrey-2 bump product `prodSchwartz (shiftedGevreyBumps4D ...)` lies in
`ZeroAtCoincidences (m + 1)` whenever `∀ j, 0 < τ j`. -/
lemma shiftedGevreyBumps4D_mem_zeroAtCoincidences {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) (y : Fin m → Fin 3 → ℝ) :
    prodSchwartz (shiftedGevreyBumps4D ε hε m τ y) ∈ ZeroAtCoincidences (m + 1) := by
  refine mem_zeroAtCoincidences_of_strictlyTimeOrdered fun x hx => ?_
  by_contra hne
  have hall : ∀ k : Fin (m + 1), shiftedGevreyBumps4D ε hε m τ y k (x k) ≠ 0 := fun k hk =>
    hne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  apply hx; intro i j hij
  have hbd (k : Fin (m + 1)) :
      |x k 0 - ((k.1 : ℝ) * ε + ∑ r : Fin m, if r.1 < k.1 then τ r else 0)| < ε / 2 := by
    by_contra hge; push Not at hge
    apply hall k; unfold shiftedGevreyBumps4D; rw [euclidTransTestFn_apply]
    refine gevreyBump4D_eq_zero_of_norm_ge hε ?_
    have h0 : |x k 0 - ((k.1 : ℝ) * ε + ∑ r : Fin m, if r.1 < k.1 then τ r else 0)| =
        ‖(x k - (euclidTimeVec ((k.1 : ℝ) * ε + ∑ r : Fin m, if r.1 < k.1 then τ r else 0) +
          euclidSpaceVec (∑ r : Fin m, if r.1 < k.1 then y r else 0))) 0‖ := by
      simp [euclidTimeVec, euclidSpaceVec, Real.norm_eq_abs]
    exact hge.trans (h0 ▸ norm_le_pi_norm _ 0)
  have hsum_le : ∑ r : Fin m, (if r.1 < i.1 then τ r else 0) <
      ∑ r : Fin m, (if r.1 < j.1 then τ r else 0) :=
    Finset.sum_lt_sum (fun r _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact (hτ r).le
      · exact le_rfl)
      ⟨⟨i.1, by have : i.1 < j.1 := hij; omega⟩, Finset.mem_univ _, by
        have : i.1 < j.1 := hij; simp [this, hτ]⟩
  have hki : ((i.1 : ℝ) + 1) * ε ≤ (j.1 : ℝ) * ε := by
    have : i.1 + 1 ≤ j.1 := hij
    have h1 : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast this
    nlinarith
  have hi_u := (abs_lt.mp (hbd i)).2
  have hj_l := (abs_lt.mp (hbd j)).1
  linarith

/-- Exact cumulative-shift formula for the `α = 0` regularized word `regStatePoly4D ε hε m 0 τ hτ y`. -/
lemma regStatePoly4D_zero_eq_single (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin m → Fin 3 → ℝ) :
    ∃ w : OrderedOSWord, regStatePoly4D ε hε m 0 τ hτ y = Finsupp.single w 1 ∧
      w.1 = List.ofFn fun k : Fin (m + 1) =>
        posShiftTime ((k.1 : ℝ) * ε + ∑ j : Fin m, if j.1 < k.1 then τ j else 0)
          (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by split_ifs; exact (hτ j).le; exact le_rfl))
          (posShiftSpace (∑ j : Fin m, if j.1 < k.1 then y j else 0) (gevreyPosBump4D ε hε)) := by
  induction m with
  | zero => refine ⟨_, rfl, ?_⟩; simp [orderedSingle, posShiftTime_zero, posShiftSpace_zero]
  | succ m ih =>
    simp only [regStatePoly4D, Pi.zero_apply, osAlgDerivIter, LinearMap.id_apply]
    have h0 : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
    rw [h0]
    obtain ⟨w₀, hw₀_eq, hw₀_val⟩ := ih (fun j => τ j.succ) (fun j => hτ j.succ) (fun j => y j.succ)
    rw [hw₀_eq, osSpaceAlgAct1975_single, osTimeAlgAct1975_single, prependPrefix4D_single]
    refine ⟨_, rfl, ?_⟩
    apply List.ext_getElem
    · simp [prependPrefixWord4D, prefixList4D, orderedShiftTime, orderedShiftSpace, hw₀_val]
    · intro i hi1 hi2
      cases i with
      | zero =>
        simp only [prependPrefixWord4D, prefixList4D, List.ofFn_succ (n := 0), List.ofFn_zero,
          Fin.val_zero, Nat.cast_zero, zero_mul, posShiftTime_zero, List.singleton_append,
          List.getElem_cons_zero, List.getElem_ofFn, Nat.not_lt_zero, ↓reduceIte,
          Finset.sum_const_zero, add_zero, posShiftSpace_zero]
      | succ k =>
        simp only [prependPrefixWord4D, prefixList4D, List.ofFn_succ (n := 0), List.ofFn_zero,
          Fin.val_zero, Nat.cast_zero, zero_mul, posShiftTime_zero, List.singleton_append,
          List.getElem_cons_succ, orderedShiftTime, orderedShiftSpace, hw₀_val, List.getElem_map,
          List.getElem_ofFn, Nat.cast_one, one_mul]
        rw [posShiftTime_space_comm, posShiftTime_add, ← posShiftTime_space_comm, posShiftTime_add, posShiftSpace_add]
        have ht : ε + (τ 0 + ((k : ℝ) * ε + ∑ j : Fin m, if j.1 < k then τ j.succ else 0)) =
            ((k + 1 : ℕ) : ℝ) * ε + ∑ j : Fin (m + 1), if j.1 < k + 1 then τ j else 0 := by
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
            Fin.val_succ, Nat.succ_lt_succ_iff, Nat.cast_add, Nat.cast_one]; ring
        have hy : y 0 + ∑ j : Fin m, (if j.1 < k then y j.succ else 0) =
            ∑ j : Fin (m + 1), if j.1 < k + 1 then y j else 0 := by
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
            Fin.val_succ, Nat.succ_lt_succ_iff]
        rw [hy]
        exact Subtype.ext (by
          change euclidTransTestFn (euclidTimeVec _) _ = euclidTransTestFn (euclidTimeVec _) _
          rw [ht])

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
