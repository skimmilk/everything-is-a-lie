/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OSSlotMultilinear4D

/-!
# Cumulative Time/Space Shift Factorization of `regStatePoly4D`

Factors `regStatePoly4D ε hε d α τ hτ y` in `OrderedBorchersAlg` into:
1. `cumTimeShift4D τ hτ (regStateUnshifted4D ε hε d α y)` (separating all time shifts `τ` out
   of the recursive definition so `tailTimeDeriv4D j` matches `Function.update α j (α j + 1)`), and
2. `cumSpaceShift4D y (regStatePoly4D ε hε d α τ hτ 0)` (separating all spatial shifts
   `y` out for spatial continuity of `regStateVec4D`).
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

/-- Underlying list of cumulative time shifts: slot `k` is shifted by `∑_{j < k} τ j`. -/
def cumTimeShiftList4D {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j) (l : OSWord) : OSWord :=
  l.mapIdx fun k f =>
    posShiftTime (∑ j : Fin d, if j.1 < k then τ j else 0)
      (Finset.sum_nonneg fun j _ => by split_ifs; exact hτ j; exact le_rfl) f

private lemma isOrderedPosWord_cumTimeShiftList4D {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j)
    (l : OrderedOSWord) : IsOrderedPosWord (cumTimeShiftList4D τ hτ l.1) := by
  intro x hx
  have hlen : (cumTimeShiftList4D τ hτ l.1).length = l.1.length := List.length_mapIdx
  let t (k : ℕ) : ℝ := ∑ j : Fin d, if j.1 < k then τ j else 0
  have ht_nn (k : ℕ) : 0 ≤ t k := Finset.sum_nonneg fun j _ => by split_ifs; exact hτ j; exact le_rfl
  have ht_mono {a b : ℕ} (hab : a ≤ b) : t a ≤ t b :=
    Finset.sum_le_sum fun j _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact hτ j
      · exact le_rfl
  let x' : Fin l.1.length → Momentum := fun k => x (k.cast hlen.symm) - euclidTimeVec (t k.1)
  have hprod : prodSchwartz (fun k : Fin (cumTimeShiftList4D τ hτ l.1).length =>
        ((cumTimeShiftList4D τ hτ l.1)[k.1]).1) x =
      prodSchwartz (fun k : Fin l.1.length => (l.1[k.1]).1) x' := by
    change (∏ k : Fin (cumTimeShiftList4D τ hτ l.1).length, _) = ∏ k : Fin l.1.length, _
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun k => by
      simp only [cumTimeShiftList4D, List.getElem_mapIdx, posShiftTime, euclidTransTestFn_apply, x', t]
      rfl
  rw [hprod]
  exact l.2 x' fun hord => hx ⟨fun i => by
    have hi := hord.1 (i.cast hlen)
    have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
    simp only [x', hci, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero, Fin.val_cast] at hi
    linarith [ht_nn i.1],
    fun i j hij => by
      have hij' := hord.2 (i.cast hlen) (j.cast hlen) hij
      have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
      have hcj : Fin.cast hlen.symm (j.cast hlen) = j := Fin.ext rfl
      simp only [x', hci, hcj, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero, Fin.val_cast] at hij'
      have hm : t i.1 ≤ t j.1 := ht_mono hij.le
      linarith⟩

/-- Cumulative time shift on a strictly ordered word: slot `k` is shifted by `∑_{j < k} τ j`. -/
def cumTimeShiftWord4D {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j) (l : OrderedOSWord) : OrderedOSWord :=
  ⟨cumTimeShiftList4D τ hτ l.1, isOrderedPosWord_cumTimeShiftList4D τ hτ l⟩

/-- Linear extension of `cumTimeShiftWord4D` to `OrderedBorchersAlg`. -/
def cumTimeShift4D {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j) : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (cumTimeShiftWord4D τ hτ)

lemma cumTimeShift4D_single {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j) (l : OrderedOSWord) (c : ℂ) :
    cumTimeShift4D τ hτ (Finsupp.single l c) = Finsupp.single (cumTimeShiftWord4D τ hτ l) c := by
  simp [cumTimeShift4D]

/-- Underlying list of cumulative spatial shifts: slot `k` is shifted by `∑_{j < k} y j`. -/
def cumSpaceShiftList4D {d : ℕ} (y : Fin d → Fin 3 → ℝ) (l : OSWord) : OSWord :=
  l.mapIdx fun k f => posShiftSpace (∑ j : Fin d, if j.1 < k then y j else 0) f

private lemma isOrderedPosWord_cumSpaceShiftList4D {d : ℕ} (y : Fin d → Fin 3 → ℝ)
    (l : OrderedOSWord) : IsOrderedPosWord (cumSpaceShiftList4D y l.1) := by
  intro x hx
  have hlen : (cumSpaceShiftList4D y l.1).length = l.1.length := List.length_mapIdx
  let x' : Fin l.1.length → Momentum := fun k =>
    x (k.cast hlen.symm) - euclidSpaceVec (∑ j : Fin d, if j.1 < k.1 then y j else 0)
  have hprod : prodSchwartz (fun k : Fin (cumSpaceShiftList4D y l.1).length =>
        ((cumSpaceShiftList4D y l.1)[k.1]).1) x =
      prodSchwartz (fun k : Fin l.1.length => (l.1[k.1]).1) x' := by
    change (∏ k : Fin (cumSpaceShiftList4D y l.1).length, _) = ∏ k : Fin l.1.length, _
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun k => by
      simp only [cumSpaceShiftList4D, List.getElem_mapIdx, posShiftSpace, euclidTransTestFn_apply, x']
      rfl
  rw [hprod]
  exact l.2 x' fun hord => hx ⟨fun i => by
    have hi := hord.1 (i.cast hlen)
    have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
    simp only [x', hci, Pi.sub_apply, euclidSpaceVec, Matrix.cons_val_zero, sub_zero] at hi
    exact hi,
    fun i j hij => by
      have hij' := hord.2 (i.cast hlen) (j.cast hlen) hij
      have hci : Fin.cast hlen.symm (i.cast hlen) = i := Fin.ext rfl
      have hcj : Fin.cast hlen.symm (j.cast hlen) = j := Fin.ext rfl
      simp only [x', hci, hcj, Pi.sub_apply, euclidSpaceVec, Matrix.cons_val_zero, sub_zero] at hij'
      exact hij'⟩

/-- Cumulative spatial shift on a strictly ordered word: slot `k` is shifted by `∑_{j < k} y j`. -/
def cumSpaceShiftWord4D {d : ℕ} (y : Fin d → Fin 3 → ℝ) (l : OrderedOSWord) : OrderedOSWord :=
  ⟨cumSpaceShiftList4D y l.1, isOrderedPosWord_cumSpaceShiftList4D y l⟩

/-- Linear extension of `cumSpaceShiftWord4D` to `OrderedBorchersAlg`. -/
def cumSpaceShift4D {d : ℕ} (y : Fin d → Fin 3 → ℝ) : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (cumSpaceShiftWord4D y)

lemma cumSpaceShift4D_single {d : ℕ} (y : Fin d → Fin 3 → ℝ) (l : OrderedOSWord) (c : ℂ) :
    cumSpaceShift4D y (Finsupp.single l c) = Finsupp.single (cumSpaceShiftWord4D y l) c := by
  simp [cumSpaceShift4D]

/-- Tail time-derivative acting on slots `k > j.1` of a strictly ordered word. -/
def tailTimeDerivWord4D {d : ℕ} (j : Fin d) (l : OrderedOSWord) : OrderedBorchersAlg :=
  ∑ i : Fin l.1.length,
    if j.1 < i.1 then Finsupp.single (orderedWordSetDeriv l i) 1 else 0

/-- Linear extension of `tailTimeDerivWord4D` to `OrderedBorchersAlg`. -/
def tailTimeDeriv4D {d : ℕ} (j : Fin d) : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lift OrderedBorchersAlg ℂ OrderedOSWord (tailTimeDerivWord4D j)

lemma tailTimeDeriv4D_single {d : ℕ} (j : Fin d) (l : OrderedOSWord) (c : ℂ) :
    tailTimeDeriv4D j (Finsupp.single l c) = c • tailTimeDerivWord4D j l := by
  simp [tailTimeDeriv4D]

/-- Unshifted regularized state polynomial (all time shifts set to `0`, spatial shifts `y` kept). -/
def regStateUnshifted4D (ε : ℝ) (hε : 0 < ε) :
    (d : ℕ) → (Fin d → ℕ) → (Fin d → Fin 3 → ℝ) → OrderedBorchersAlg
  | 0, _, _ => Finsupp.single (orderedSingle (gevreyPosBump4D ε hε)) 1
  | d + 1, α, y =>
      prependPrefix4D ε hε 1
        (osSpaceAlgAct1975 (y 0)
          (osAlgDerivIter (α 0)
            (regStateUnshifted4D ε hε d (fun j => α j.succ) (fun j => y j.succ))))

/-- Every word in the support of `regStateUnshifted4D ε hε d α y` has length `d + 1`. -/
lemma regStateUnshifted4D_support_length (ε : ℝ) (hε : 0 < ε) :
    ∀ (d : ℕ) (α : Fin d → ℕ) (y : Fin d → Fin 3 → ℝ) (l : OrderedOSWord),
      l ∈ (regStateUnshifted4D ε hε d α y).support → l.1.length = d + 1
  | 0, _, _, l, hl => by
      simp only [regStateUnshifted4D, Finsupp.mem_support_iff] at hl
      by_cases h : l = orderedSingle (gevreyPosBump4D ε hε)
      · subst h; rfl
      · simp [h] at hl
  | d + 1, α, y, l, hl => by
      have ih := regStateUnshifted4D_support_length ε hε d (fun j => α j.succ) (fun j => y j.succ)
      have hderiv : ∀ (a : ℕ) (P : OrderedBorchersAlg),
          (∀ w ∈ P.support, w.1.length = d + 1) → ∀ w ∈ (osAlgDerivIter a P).support, w.1.length = d + 1 := by
        intro a; induction a with
        | zero => intro P hP; exact hP
        | succ a iha =>
          intro P hP w hw
          have h1 : ∀ u ∈ (osAlgDerivIter a P).support, u.1.length = d + 1 := iha P hP
          change w ∈ (osAlgDeriv (osAlgDerivIter a P)).support at hw
          have hstep : ∀ (Q : OrderedBorchersAlg), (∀ u ∈ Q.support, u.1.length = d + 1) →
              ∀ u ∈ (osAlgDeriv Q).support, u.1.length = d + 1 := by
            intro Q hQ u hu
            rw [Finsupp.mem_support_iff] at hu
            have hQ_eq : Q = ∑ v ∈ Q.support, Finsupp.single v (Q v) := (Finsupp.sum_single Q).symm
            rw [hQ_eq, map_sum, Finsupp.finsetSum_apply] at hu
            obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
            rw [osAlgDeriv_single, Finsupp.smul_apply, osWordDeriv, Finsupp.finsetSum_apply] at hne
            have hne' : (∑ i : Fin v.1.length, (Finsupp.single (orderedWordSetDeriv v i) (1 : ℂ)) u) ≠ 0 := by
              intro hz; rw [hz, smul_zero] at hne; exact hne rfl
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
            by_cases heq : u = orderedWordSetDeriv v i
            · subst heq; simp [orderedWordSetDeriv, hQ v hv]
            · simp [heq] at hi
          exact hstep _ h1 w hw
      have hsp : ∀ w ∈ (osSpaceAlgAct1975 (y 0) (osAlgDerivIter (α 0)
          (regStateUnshifted4D ε hε d (fun j => α j.succ) (fun j => y j.succ)))).support,
          w.1.length = d + 1 := by
        intro w hw
        have hdom := Finsupp.mapDomain_support hw
        rw [Finset.mem_image] at hdom
        rcases hdom with ⟨v, hv, rfl⟩
        simp [orderedShiftSpace, hderiv (α 0) _ ih v hv]
      simp only [regStateUnshifted4D] at hl
      have hdom := Finsupp.mapDomain_support hl
      rw [Finset.mem_image] at hdom
      rcases hdom with ⟨v, hv, rfl⟩
      simp [prependPrefixWord4D, prefixList4D, hsp v hv, add_comm]

private lemma prependPrefix4D_one_single (ε : ℝ) (hε : 0 < ε) (l : OrderedOSWord) (c : ℂ) :
    prependPrefix4D ε hε 1 (Finsupp.single l c) =
      Finsupp.single ⟨gevreyPosBump4D ε hε :: l.1.map (posShiftTime ((1 : ℕ) * ε) (by positivity)),
        (prependPrefixWord4D ε hε 1 l).2 |> fun h => by
          simpa [prependPrefixWord4D, prefixList4D, List.ofFn_succ, posShiftTime_zero] using h⟩ c := by
  rw [prependPrefix4D_single]
  congr 1; apply Subtype.ext
  simp [prependPrefixWord4D, prefixList4D, List.ofFn_succ, posShiftTime_zero]

private lemma cumTimeShiftList4D_map_time {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j)
    (t : ℝ) (ht : 0 ≤ t) (l : OSWord) :
    cumTimeShiftList4D τ hτ (l.map (posShiftTime t ht)) =
      (cumTimeShiftList4D τ hτ l).map (posShiftTime t ht) := by
  apply List.ext_getElem
  · simp [cumTimeShiftList4D]
  · intro i hi1 hi2
    simp only [cumTimeShiftList4D, List.getElem_mapIdx, List.getElem_map, posShiftTime_add]
    exact Subtype.ext (by
      change euclidTransTestFn (euclidTimeVec _) _ = euclidTransTestFn (euclidTimeVec _) _
      rw [add_comm])

private lemma cumTimeShiftList4D_cons {d : ℕ} (τ : Fin (d + 1) → ℝ) (hτ : ∀ j, 0 ≤ τ j)
    (f : PosTestFn4D) (l : OSWord) :
    cumTimeShiftList4D τ hτ (f :: l) =
      f :: (cumTimeShiftList4D (fun j : Fin d => τ j.succ) (fun j => hτ j.succ) l).map
        (posShiftTime (τ 0) (hτ 0)) := by
  apply List.ext_getElem
  · simp [cumTimeShiftList4D]
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp only [cumTimeShiftList4D, List.getElem_mapIdx, List.getElem_cons_zero, Nat.not_lt_zero,
        ↓reduceIte, Finset.sum_const_zero, posShiftTime_zero]
    | succ k =>
      simp only [cumTimeShiftList4D, List.getElem_mapIdx, List.getElem_cons_succ, List.getElem_map,
        posShiftTime_add]
      have hsum : (∑ j : Fin (d + 1), if j.1 < k + 1 then τ j else 0) =
          τ 0 + ∑ j : Fin d, if j.1 < k then τ j.succ else 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ, Nat.succ_lt_succ_iff]
      exact Subtype.ext (by change euclidTransTestFn (euclidTimeVec _) _ = euclidTransTestFn (euclidTimeVec _) _; rw [hsum])

private lemma prefixList4D_one_val (ε : ℝ) (hε : 0 < ε) :
    (prefixList4D ε hε 1).1 = [gevreyPosBump4D ε hε] := by
  apply List.ext_getElem
  · simp [prefixList4D]
  · intro i hi1 _
    have hi0 : i = 0 := by simp [prefixList4D] at hi1; omega
    subst hi0
    simp only [prefixList4D, List.getElem_ofFn, Nat.cast_zero, zero_mul, posShiftTime_zero,
      List.getElem_cons_zero]

private lemma cumTimeShift4D_prependPrefix1 {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (τ : Fin (d + 1) → ℝ) (hτ : ∀ j, 0 ≤ τ j) (P : OrderedBorchersAlg) :
    cumTimeShift4D τ hτ (prependPrefix4D ε hε 1 P) =
      prependPrefix4D ε hε 1
        (osTimeAlgAct1975 (τ 0) (hτ 0)
          (cumTimeShift4D (fun j : Fin d => τ j.succ) (fun j => hτ j.succ) P)) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [prependPrefix4D_single, cumTimeShift4D_single, cumTimeShift4D_single,
    osTimeAlgAct1975_single, prependPrefix4D_single]
  have h1 : (cumTimeShiftWord4D τ hτ (prependPrefixWord4D ε hε 1 l)).1 =
      (prependPrefixWord4D ε hε 1 (orderedShiftTime (τ 0) (hτ 0)
        (cumTimeShiftWord4D (fun j : Fin d => τ j.succ) (fun j => hτ j.succ) l))).1 := by
    dsimp only [cumTimeShiftWord4D, prependPrefixWord4D, orderedShiftTime]
    rw [prefixList4D_one_val ε hε, List.singleton_append, List.singleton_append, cumTimeShiftList4D_cons,
      cumTimeShiftList4D_map_time, List.map_map, List.map_map]
    exact congrArg (gevreyPosBump4D ε hε :: ·) (List.map_congr_left fun f _ => by
      simp only [Function.comp_apply, posShiftTime_add]
      exact Subtype.ext (by change euclidTransTestFn (euclidTimeVec _) _ = euclidTransTestFn (euclidTimeVec _) _; rw [add_comm]))
  congr 1; exact Subtype.ext h1

private lemma cumTimeShift4D_comm_space {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j)
    (a : Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    cumTimeShift4D τ hτ (osSpaceAlgAct1975 a P) = osSpaceAlgAct1975 a (cumTimeShift4D τ hτ P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osSpaceAlgAct1975_single, cumTimeShift4D_single, cumTimeShift4D_single, osSpaceAlgAct1975_single]
  congr 1; apply Subtype.ext
  apply List.ext_getElem
  · simp [cumTimeShiftWord4D, cumTimeShiftList4D, orderedShiftSpace]
  · intro i hi1 hi2
    simp only [cumTimeShiftWord4D, cumTimeShiftList4D, orderedShiftSpace, List.getElem_mapIdx, List.getElem_map]
    exact posShiftTime_space_comm _ _ a _

private lemma cumTimeShift4D_comm_deriv {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j)
    (P : OrderedBorchersAlg) :
    cumTimeShift4D τ hτ (osAlgDeriv P) = osAlgDeriv (cumTimeShift4D τ hτ P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osAlgDeriv_single, cumTimeShift4D_single, osAlgDeriv_single, map_smul]
  congr 1
  simp only [osWordDeriv, map_sum, cumTimeShift4D_single]
  have hlen : (cumTimeShiftWord4D τ hτ l).1.length = l.1.length := by simp [cumTimeShiftWord4D, cumTimeShiftList4D]
  refine (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_)
  congr 1; apply Subtype.ext
  have hlhs : (cumTimeShiftWord4D τ hτ (orderedWordSetDeriv l i)).1 =
      cumTimeShiftList4D τ hτ (l.1.set i.1 (posTimeDeriv l.1[i.1])) := rfl
  have hrhs : (orderedWordSetDeriv (cumTimeShiftWord4D τ hτ l) ((finCongr hlen.symm) i)).1 =
      (cumTimeShiftList4D τ hτ l.1).set i.1
        (posTimeDeriv ((cumTimeShiftList4D τ hτ l.1)[i.1]'(hlen.symm ▸ i.isLt))) := rfl
  rw [hlhs, hrhs]
  apply List.ext_getElem
  · simp [cumTimeShiftList4D]
  · intro k hk1 hk2
    rw [List.getElem_set]
    by_cases hki : k = i.1
    · subst hki
      rw [if_pos rfl]
      simp only [cumTimeShiftList4D, List.getElem_mapIdx, List.getElem_set_self]
      exact (posTimeDeriv_posShiftTime _ _ _).symm
    · rw [if_neg (Ne.symm hki)]
      simp [cumTimeShiftList4D, List.getElem_mapIdx, List.getElem_set_of_ne (Ne.symm hki)]

private lemma cumTimeShift4D_comm_derivIter {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j)
    (a : ℕ) (P : OrderedBorchersAlg) :
    cumTimeShift4D τ hτ (osAlgDerivIter a P) = osAlgDerivIter a (cumTimeShift4D τ hτ P) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [osAlgDerivIter, LinearMap.comp_apply, cumTimeShift4D_comm_deriv, ih]

lemma cumTimeShift4D_regStateUnshifted4D (ε : ℝ) (hε : 0 < ε) (d : ℕ)
    (α : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ) :
    cumTimeShift4D τ (fun j => (hτ j).le) (regStateUnshifted4D ε hε d α y) =
      regStatePoly4D ε hε d α τ hτ y := by
  induction d with
  | zero =>
    simp only [regStateUnshifted4D, regStatePoly4D, cumTimeShift4D_single]
    congr 1; apply Subtype.ext; simp [cumTimeShiftWord4D, cumTimeShiftList4D, orderedSingle, posShiftTime_zero]
  | succ d ih =>
    simp only [regStateUnshifted4D, regStatePoly4D]
    rw [cumTimeShift4D_prependPrefix1, cumTimeShift4D_comm_space, cumTimeShift4D_comm_derivIter, ih]

private lemma cumSpaceShiftList4D_map_time {d : ℕ} (y : Fin d → Fin 3 → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (l : OSWord) :
    cumSpaceShiftList4D y (l.map (posShiftTime t ht)) =
      (cumSpaceShiftList4D y l).map (posShiftTime t ht) := by
  apply List.ext_getElem
  · simp [cumSpaceShiftList4D]
  · intro i hi1 hi2
    simp only [cumSpaceShiftList4D, List.getElem_mapIdx, List.getElem_map]
    exact (posShiftTime_space_comm t ht _ _).symm

private lemma cumSpaceShiftList4D_cons {d : ℕ} (y : Fin (d + 1) → Fin 3 → ℝ)
    (f : PosTestFn4D) (l : OSWord) :
    cumSpaceShiftList4D y (f :: l) =
      f :: (cumSpaceShiftList4D (fun j : Fin d => y j.succ) l).map (posShiftSpace (y 0)) := by
  apply List.ext_getElem
  · simp [cumSpaceShiftList4D]
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp only [cumSpaceShiftList4D, List.getElem_mapIdx, List.getElem_cons_zero, Nat.not_lt_zero,
        ↓reduceIte, Finset.sum_const_zero, posShiftSpace_zero]
    | succ k =>
      simp only [cumSpaceShiftList4D, List.getElem_mapIdx, List.getElem_cons_succ, List.getElem_map,
        posShiftSpace_add]
      have hsum : (∑ j : Fin (d + 1), if j.1 < k + 1 then y j else 0) =
          y 0 + ∑ j : Fin d, if j.1 < k then y j.succ else 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [hsum]

private lemma cumSpaceShift4D_prependPrefix1 {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (y : Fin (d + 1) → Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    cumSpaceShift4D y (prependPrefix4D ε hε 1 P) =
      prependPrefix4D ε hε 1
        (osSpaceAlgAct1975 (y 0) (cumSpaceShift4D (fun j : Fin d => y j.succ) P)) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [prependPrefix4D_single, cumSpaceShift4D_single, cumSpaceShift4D_single,
    osSpaceAlgAct1975_single, prependPrefix4D_single]
  have h1 : (cumSpaceShiftWord4D y (prependPrefixWord4D ε hε 1 l)).1 =
      (prependPrefixWord4D ε hε 1 (orderedShiftSpace (y 0)
        (cumSpaceShiftWord4D (fun j : Fin d => y j.succ) l))).1 := by
    dsimp only [cumSpaceShiftWord4D, prependPrefixWord4D, orderedShiftSpace]
    rw [prefixList4D_one_val ε hε, List.singleton_append, List.singleton_append, cumSpaceShiftList4D_cons,
      cumSpaceShiftList4D_map_time, List.map_map, List.map_map]
    exact congrArg (gevreyPosBump4D ε hε :: ·) (List.map_congr_left fun f _ => by
      simp only [Function.comp_apply]; exact (posShiftTime_space_comm _ _ (y 0) f).symm)
  congr 1; exact Subtype.ext h1

private lemma cumSpaceShift4D_comm_time {d : ℕ} (y : Fin d → Fin 3 → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (P : OrderedBorchersAlg) :
    cumSpaceShift4D y (osTimeAlgAct1975 t ht P) = osTimeAlgAct1975 t ht (cumSpaceShift4D y P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osTimeAlgAct1975_single, cumSpaceShift4D_single, cumSpaceShift4D_single, osTimeAlgAct1975_single]
  congr 1; apply Subtype.ext
  exact cumSpaceShiftList4D_map_time y t ht l.1

private lemma cumSpaceShift4D_comm_deriv {d : ℕ} (y : Fin d → Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    cumSpaceShift4D y (osAlgDeriv P) = osAlgDeriv (cumSpaceShift4D y P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osAlgDeriv_single, cumSpaceShift4D_single, osAlgDeriv_single, map_smul]
  congr 1
  simp only [osWordDeriv, map_sum, cumSpaceShift4D_single]
  have hlen : (cumSpaceShiftWord4D y l).1.length = l.1.length := by simp [cumSpaceShiftWord4D, cumSpaceShiftList4D]
  refine (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_)
  congr 1; apply Subtype.ext
  have hlhs : (cumSpaceShiftWord4D y (orderedWordSetDeriv l i)).1 =
      cumSpaceShiftList4D y (l.1.set i.1 (posTimeDeriv l.1[i.1])) := rfl
  have hrhs : (orderedWordSetDeriv (cumSpaceShiftWord4D y l) ((finCongr hlen.symm) i)).1 =
      (cumSpaceShiftList4D y l.1).set i.1
        (posTimeDeriv ((cumSpaceShiftList4D y l.1)[i.1]'(hlen.symm ▸ i.isLt))) := rfl
  rw [hlhs, hrhs]
  apply List.ext_getElem
  · simp [cumSpaceShiftList4D]
  · intro k hk1 hk2
    rw [List.getElem_set]
    by_cases hki : k = i.1
    · subst hki
      rw [if_pos rfl]
      simp only [cumSpaceShiftList4D, List.getElem_mapIdx, List.getElem_set_self]
      exact (posTimeDeriv_posShiftSpace _ _).symm
    · rw [if_neg (Ne.symm hki)]
      simp [cumSpaceShiftList4D, List.getElem_mapIdx, List.getElem_set_of_ne (Ne.symm hki)]

private lemma cumSpaceShift4D_comm_derivIter {d : ℕ} (y : Fin d → Fin 3 → ℝ) (a : ℕ) (P : OrderedBorchersAlg) :
    cumSpaceShift4D y (osAlgDerivIter a P) = osAlgDerivIter a (cumSpaceShift4D y P) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [osAlgDerivIter, LinearMap.comp_apply, cumSpaceShift4D_comm_deriv, ih]

private lemma osTimeAlgAct1975_comm_space (t : ℝ) (ht : 0 ≤ t) (a : Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    osSpaceAlgAct1975 a (osTimeAlgAct1975 t ht P) = osTimeAlgAct1975 t ht (osSpaceAlgAct1975 a P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osTimeAlgAct1975_single, osSpaceAlgAct1975_single, osSpaceAlgAct1975_single, osTimeAlgAct1975_single]
  congr 1; apply Subtype.ext
  simp only [orderedShiftSpace, orderedShiftTime, List.map_map]
  exact List.map_congr_left fun f _ => by
    simp only [Function.comp_apply]; exact (posShiftTime_space_comm t ht a f).symm

private lemma osSpaceAlgAct1975_zero (P : OrderedBorchersAlg) : osSpaceAlgAct1975 0 P = P := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osSpaceAlgAct1975_single]; congr 1; apply Subtype.ext
  exact List.map_id'' (fun f => posShiftSpace_zero f) l.1

lemma cumSpaceShift4D_regStatePoly4D_zero (ε : ℝ) (hε : 0 < ε) (d : ℕ)
    (α : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ) :
    cumSpaceShift4D y (regStatePoly4D ε hε d α τ hτ 0) = regStatePoly4D ε hε d α τ hτ y := by
  induction d with
  | zero =>
    simp only [regStatePoly4D, cumSpaceShift4D_single]
    congr 1; apply Subtype.ext; simp [cumSpaceShiftWord4D, cumSpaceShiftList4D, orderedSingle, posShiftSpace_zero]
  | succ d ih =>
    simp only [regStatePoly4D, Pi.zero_apply, osSpaceAlgAct1975_zero]
    rw [cumSpaceShift4D_prependPrefix1, cumSpaceShift4D_comm_time, cumSpaceShift4D_comm_derivIter,
      osTimeAlgAct1975_comm_space]
    have h0 : (fun _ : Fin d => (0 : Fin 3 → ℝ)) = 0 := rfl
    rw [h0, ih]

private lemma tailTimeDeriv4D_zero_prependPrefix1 {d : ℕ} (ε : ℝ) (hε : 0 < ε) (P : OrderedBorchersAlg) :
    tailTimeDeriv4D (d := d + 1) 0 (prependPrefix4D ε hε 1 P) =
      prependPrefix4D ε hε 1 (osAlgDeriv P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [prependPrefix4D_single, tailTimeDeriv4D_single, osAlgDeriv_single, map_smul]
  congr 1
  simp only [tailTimeDerivWord4D, osWordDeriv, map_sum, prependPrefix4D_single]
  set w : OrderedOSWord := prependPrefixWord4D ε hε 1 l
  have hw_eq : w.1 = gevreyPosBump4D ε hε :: l.1.map (posShiftTime ((1 : ℕ) * ε) (by positivity)) := by
    simp [w, prependPrefixWord4D, prefixList4D, List.ofFn_succ, posShiftTime_zero]
  have hlen : w.1.length = l.1.length + 1 := by rw [hw_eq]; simp
  refine (Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (l.1.length + 1) =>
      if (0 : Fin (d + 1)).1 < i.1 then
        Finsupp.single (orderedWordSetDeriv w (i.cast hlen.symm)) 1
      else 0) (fun i => by simp only [finCongr_apply, Fin.val_cast]; rfl)).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.zero_lt_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; apply Subtype.ext
  change (w.1.set (i.1 + 1) (posTimeDeriv (w.1[i.1 + 1]'(by omega)))) =
    (prefixList4D ε hε 1).1 ++ (l.1.set i.1 (posTimeDeriv l.1[i.1])).map (posShiftTime ((1 : ℕ) * ε) (by positivity))
  have hp1 : (prefixList4D ε hε 1).1 = [gevreyPosBump4D ε hε] := by
    simp [prefixList4D, List.ofFn_succ, posShiftTime_zero]
  rw [hp1, List.singleton_append]
  simp only [hw_eq, List.getElem_cons_succ, List.set_cons_succ, List.getElem_map]
  rw [List.map_set, posTimeDeriv_posShiftTime]

private lemma tailTimeDeriv4D_succ_prependPrefix1 {d : ℕ} (ε : ℝ) (hε : 0 < ε) (j : Fin d)
    (P : OrderedBorchersAlg) :
    tailTimeDeriv4D j.succ (prependPrefix4D ε hε 1 P) =
      prependPrefix4D ε hε 1 (tailTimeDeriv4D j P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [prependPrefix4D_single, tailTimeDeriv4D_single, tailTimeDeriv4D_single, map_smul]
  congr 1
  simp only [tailTimeDerivWord4D, map_sum]
  set w : OrderedOSWord := prependPrefixWord4D ε hε 1 l
  have hw_eq : w.1 = gevreyPosBump4D ε hε :: l.1.map (posShiftTime ((1 : ℕ) * ε) (by positivity)) := by
    simp [w, prependPrefixWord4D, prefixList4D, List.ofFn_succ, posShiftTime_zero]
  have hlen : w.1.length = l.1.length + 1 := by rw [hw_eq]; simp
  refine (Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (l.1.length + 1) =>
      if j.succ.1 < i.1 then
        Finsupp.single (orderedWordSetDeriv w (i.cast hlen.symm)) 1
      else 0) (fun i => by simp only [finCongr_apply, Fin.val_cast]; rfl)).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_lt_succ_iff]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : j.1 < i.1
  · simp only [hlt, ↓reduceIte, prependPrefix4D_single]
    congr 1; apply Subtype.ext
    change (w.1.set (i.1 + 1) (posTimeDeriv (w.1[i.1 + 1]'(by omega)))) =
      (prefixList4D ε hε 1).1 ++ (l.1.set i.1 (posTimeDeriv l.1[i.1])).map (posShiftTime ((1 : ℕ) * ε) (by positivity))
    have hp1 : (prefixList4D ε hε 1).1 = [gevreyPosBump4D ε hε] := by
      simp [prefixList4D, List.ofFn_succ, posShiftTime_zero]
    rw [hp1, List.singleton_append]
    simp only [hw_eq, List.getElem_cons_succ, List.set_cons_succ, List.getElem_map]
    rw [List.map_set, posTimeDeriv_posShiftTime]
  · simp [hlt]

private lemma tailTimeDeriv4D_comm_space {d : ℕ} (j : Fin d) (a : Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    tailTimeDeriv4D j (osSpaceAlgAct1975 a P) = osSpaceAlgAct1975 a (tailTimeDeriv4D j P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osSpaceAlgAct1975_single, tailTimeDeriv4D_single, tailTimeDeriv4D_single, map_smul]
  congr 1
  simp only [tailTimeDerivWord4D, map_sum]
  have hlen : (orderedShiftSpace a l).1.length = l.1.length := List.length_map _
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
  have hval : ((finCongr hlen) i).1 = i.1 := rfl
  by_cases hlt : j.1 < i.1
  · simp only [hval, hlt, ↓reduceIte, osSpaceAlgAct1975_single]
    congr 1; apply Subtype.ext
    have hlhs : (orderedWordSetDeriv (orderedShiftSpace a l) i).1 =
        (l.1.map (posShiftSpace a)).set i.1
          (posTimeDeriv ((l.1.map (posShiftSpace a))[i.1]'(by simpa [orderedShiftSpace] using i.isLt))) := rfl
    have hrhs : (orderedShiftSpace a (orderedWordSetDeriv l ((finCongr hlen) i))).1 =
        (l.1.set i.1 (posTimeDeriv (l.1[i.1]'(hlen ▸ i.isLt)))).map (posShiftSpace a) := rfl
    rw [hlhs, hrhs, List.map_set, List.getElem_map, posTimeDeriv_posShiftSpace]
  · simp [hlt]

private lemma tailTimeDeriv4D_comm_deriv {d : ℕ} (j : Fin d) (P : OrderedBorchersAlg) :
    tailTimeDeriv4D j (osAlgDeriv P) = osAlgDeriv (tailTimeDeriv4D j P) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by simp [h1, h2]) (fun l c => ?_)
  rw [osAlgDeriv_single, tailTimeDeriv4D_single, map_smul, map_smul]
  congr 1
  simp only [osWordDeriv, tailTimeDerivWord4D, map_sum, tailTimeDeriv4D_single, one_smul]
  have hinner (x : Fin l.1.length) :
      (∑ i : Fin (orderedWordSetDeriv l x).1.length,
        if j.1 < i.1 then Finsupp.single (orderedWordSetDeriv (orderedWordSetDeriv l x) i) (1 : ℂ) else 0) =
      ∑ i : Fin l.1.length,
        if j.1 < i.1 then Finsupp.single (orderedWordSetDeriv (orderedWordSetDeriv l x)
          (i.cast List.length_set.symm)) (1 : ℂ) else 0 :=
    Fintype.sum_equiv (finCongr List.length_set) _ _ fun i => by simp only [finCongr_apply, Fin.val_cast]; rfl
  refine (Finset.sum_congr rfl fun x _ => hinner x).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  by_cases h1 : j.1 < i₁.1
  · simp only [h1, ↓reduceIte, osAlgDeriv_single, one_smul, osWordDeriv]
    have hlen1 : (orderedWordSetDeriv l i₁).1.length = l.1.length := List.length_set
    refine Fintype.sum_equiv (finCongr hlen1.symm) _ _ fun i₂ => ?_
    congr 1; apply Subtype.ext
    change ((l.1.set i₂.1 (posTimeDeriv l.1[i₂.1])).set i₁.1
        (posTimeDeriv ((l.1.set i₂.1 (posTimeDeriv l.1[i₂.1]))[i₁.1]'(by simp)))) =
      ((l.1.set i₁.1 (posTimeDeriv l.1[i₁.1])).set i₂.1
        (posTimeDeriv ((l.1.set i₁.1 (posTimeDeriv l.1[i₁.1]))[i₂.1]'(by simp))))
    by_cases h2 : i₁.1 = i₂.1
    · have heq : i₁ = i₂ := Fin.ext h2
      subst heq; simp only [List.getElem_set_self, List.set_set]
    · simp only [List.getElem_set_of_ne (Ne.symm h2), List.getElem_set_of_ne h2]
      exact List.set_comm _ _ (Ne.symm h2)
  · simp only [h1, ↓reduceIte, map_zero]
    refine Finset.sum_eq_zero fun i₂ _ => by simp

lemma tailTimeDeriv4D_regStateUnshifted4D (ε : ℝ) (hε : 0 < ε) (d : ℕ)
    (α : Fin d → ℕ) (y : Fin d → Fin 3 → ℝ) (j : Fin d) :
    tailTimeDeriv4D j (regStateUnshifted4D ε hε d α y) =
      regStateUnshifted4D ε hε d (Function.update α j (α j + 1)) y := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [regStateUnshifted4D, tailTimeDeriv4D_zero_prependPrefix1,
        osAlgDeriv_spaceAct, Function.update_self]
      have hsucc : (fun k : Fin d => Function.update α 0 (α 0 + 1) k.succ) = fun k => α k.succ := by
        ext k; exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
      rw [hsucc]; simp [osAlgDerivIter]
    · intro j'
      simp only [regStateUnshifted4D, tailTimeDeriv4D_succ_prependPrefix1,
        tailTimeDeriv4D_comm_space]
      have hcomm (a : ℕ) (Q : OrderedBorchersAlg) :
          tailTimeDeriv4D j' (osAlgDerivIter a Q) = osAlgDerivIter a (tailTimeDeriv4D j' Q) := by
        induction a with
        | zero => rfl
        | succ a iha => simp only [osAlgDerivIter, LinearMap.comp_apply, tailTimeDeriv4D_comm_deriv, iha]
      rw [hcomm, ih]
      have h0 : Function.update α j'.succ (α j'.succ + 1) 0 = α 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j').symm _ _
      have hsucc : (fun k : Fin d => Function.update α j'.succ (α j'.succ + 1) k.succ) =
          Function.update (fun k : Fin d => α k.succ) j' (α j'.succ + 1) := by
        ext k; by_cases hk : k = j' <;> simp [hk]
      rw [h0, hsucc]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
