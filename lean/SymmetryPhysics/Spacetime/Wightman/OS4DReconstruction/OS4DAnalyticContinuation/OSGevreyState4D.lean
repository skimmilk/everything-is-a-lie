/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OSShiftDeriv4D

/-!
# 4D Regularized Multi-Cut State Polynomials, Shift-and-Reflect Identity, and Gevrey Structure

Constructs the recursive `d`-cut time-differentiated state polynomials `regStatePoly4D` in
`OrderedBorchersAlg` together with:

1. `evalS0List_of_perm`: list-permutation invariance of `evalS0List E`.
2. `prefixList4D`, `prependPrefix4D`, and `inner_prependPrefix4D_eq`: exact Euclidean
   shift-and-reflect identity
   `⟪osEmbed1975 E (prependPrefix4D ε hε N P), osEmbed1975 E (prependPrefix4D ε hε N Q)⟫_ℂ = ⟪osEmbed1975 E (prependPrefix4D ε hε (2 * N) P), osEmbed1975 E Q⟫_ℂ`.
3. `regStatePoly4D` and `HasGevreyBound4D`: structural Gevrey-2 monomial decomposition tracking
   length `n`, total time-derivative order `deg`, shift radius `rad`, and `ℓ¹` coefficient weight,
   with closure under time/space shifts, `prependPrefix4D`, `osAlgDerivIter`, and `regStatePoly4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Section 1: List-Permutation Invariance and Shift-and-Reflect Identity -/

private lemma exists_finEquiv_of_perm {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁[i.1] = L₂[(σ i).1] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    refine ⟨{
      toFun := Fin.cases 0 (fun i => (σ i).succ)
      invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
      left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }, fun i => ?_⟩
    exact Fin.cases rfl (fun j => by simpa using hσ j) i
  | swap x y l =>
    let e : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 ⟨1, by omega⟩
    refine ⟨e, fun i => ?_⟩
    by_cases h0 : i = 0
    · subst h0; simp [e]
    · by_cases h1 : i = ⟨1, by omega⟩
      · rw [h1]; simp [e]
      · have he : e i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
        have hi2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        rcases Nat.exists_eq_add_of_le' hi2 with ⟨k, hk⟩
        simp only [he, hk]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, h₁⟩; rcases ih₂ with ⟨σ₂, h₂⟩
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

/-- List-permutation invariance of `evalS0List E.S`. -/
theorem evalS0List_of_perm (E : OS1975SchwingerSystem4D) {L₁ L₂ : List TestFn4D} (h : L₁.Perm L₂)
    (h₁ : prodSchwartz (fun k : Fin L₁.length => L₁[k.1]) ∈ ZeroAtCoincidences L₁.length)
    (h₂ : prodSchwartz (fun k : Fin L₂.length => L₂[k.1]) ∈ ZeroAtCoincidences L₂.length) :
    evalS0List E.S L₁ h₁ = evalS0List E.S L₂ h₂ := by
  obtain ⟨σ, hσ⟩ := exists_finEquiv_of_perm h
  unfold evalS0List
  have hlen : L₁.length = L₂.length := h.length_eq
  let τ : Equiv.Perm (Fin L₁.length) := σ.trans (finCongr hlen.symm)
  let Φ₁ : S0Config L₁.length := ⟨prodSchwartz (fun k : Fin L₁.length => L₁[k.1]), h₁⟩
  have hperm_val : (permS0Config L₁.length τ Φ₁).1 =
      prodSchwartz (fun k : Fin L₁.length => L₁[(τ.symm k).1]) := by
    change permConfigSchwartz L₁.length τ (prodSchwartz _) = _
    exact permConfigSchwartz_prodSchwartz τ _
  have hp := E.perm_inv L₁.length τ Φ₁
  rw [← hp]
  have hmem_perm : prodSchwartz (fun k : Fin L₁.length => L₁[(τ.symm k).1]) ∈ ZeroAtCoincidences L₁.length :=
    hperm_val ▸ (permS0Config L₁.length τ Φ₁).2
  have h1 : E.S L₁.length (permS0Config L₁.length τ Φ₁) =
      E.S L₁.length ⟨prodSchwartz (fun k : Fin L₁.length => L₁[(τ.symm k).1]), hmem_perm⟩ :=
    congr_arg (E.S L₁.length) (Subtype.ext hperm_val)
  rw [h1]
  refine (evalS0List_eq_of_len_eq E.S hlen.symm _ (fun k => L₁[(τ.symm k).1]) h₂ hmem_perm fun i => ?_).symm
  rw [hσ (τ.symm (i.cast hlen.symm))]
  congr 1
  change i.1 = (σ (σ.symm ((finCongr hlen) (i.cast hlen.symm)))).1
  simp

private lemma gevreyPosBump4D_eq_zero_of_time_ge {ε : ℝ} (hε : 0 < ε) {x : Momentum} (hx : ε ≤ x 0) :
    (gevreyPosBump4D ε hε).1 x = 0 := by
  change euclidTransTestFn (euclidTimeVec (ε / 2)) (gevreyBump4D ε hε) x = 0
  rw [euclidTransTestFn_apply]
  refine gevreyBump4D_eq_zero_of_norm_ge hε ?_
  have h0 : ε / 2 ≤ |(x - euclidTimeVec (ε / 2)) 0| := by
    have hv : (x - euclidTimeVec (ε / 2)) 0 = x 0 - ε / 2 := by simp [euclidTimeVec]
    rw [hv, abs_of_nonneg (by linarith)]
    linarith
  exact h0.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - euclidTimeVec (ε / 2)) 0)

private lemma isOrderedPosWord_prefixList4D (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    IsOrderedPosWord (List.ofFn fun r : Fin N => posShiftTime ((r.1 : ℝ) * ε) (by positivity) (gevreyPosBump4D ε hε)) := by
  set L : OSWord := List.ofFn fun r : Fin N => posShiftTime ((r.1 : ℝ) * ε) (by positivity) (gevreyPosBump4D ε hε)
  intro x hx
  have hnot : (∃ i : Fin L.length, x i 0 ≤ 0) ∨ (∃ i j : Fin L.length, i < j ∧ x j 0 ≤ x i 0) := by
    by_contra h; push Not at h; exact hx ⟨fun i => h.1 i, fun i j hij => h.2 i j hij⟩
  change (∏ k : Fin L.length, (L[k.1]).1 (x k)) = 0
  rcases hnot with ⟨i, hi⟩ | ⟨i, j, hij, hji⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((L[i.1]).2 (x i) hi)
  · by_cases hge : ((i.1 : ℝ) + 1) * ε ≤ x i 0
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [L, List.getElem_ofFn, posShiftTime, euclidTransTestFn_apply]
      refine gevreyPosBump4D_eq_zero_of_time_ge hε ?_
      simp only [Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]; linarith
    · push Not at hge
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [L, List.getElem_ofFn, posShiftTime, euclidTransTestFn_apply]
      refine (gevreyPosBump4D ε hε).2 _ ?_
      have hij_r : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast hij
      simp only [Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]
      nlinarith

/-- Prefix list of `N` strictly time-ordered positive-time 4D Gevrey-2 bumps at times `0, ε, ..., (N - 1) ε`. -/
def prefixList4D (ε : ℝ) (hε : 0 < ε) (N : ℕ) : OrderedOSWord :=
  ⟨List.ofFn fun r : Fin N => posShiftTime ((r.1 : ℝ) * ε) (by positivity) (gevreyPosBump4D ε hε),
   isOrderedPosWord_prefixList4D ε hε N⟩

private lemma isOrderedPosWord_prependPrefix (ε : ℝ) (hε : 0 < ε) (N : ℕ) (l : OrderedOSWord) :
    IsOrderedPosWord ((prefixList4D ε hε N).1 ++ l.1.map (posShiftTime ((N : ℝ) * ε) (by positivity))) := by
  set L : OSWord := (prefixList4D ε hε N).1 ++ l.1.map (posShiftTime ((N : ℝ) * ε) (by positivity))
  intro x hx
  have hlen : L.length = N + l.1.length := by simp [L, prefixList4D]
  have hnot : (∃ i : Fin L.length, x i 0 ≤ 0) ∨ (∃ i j : Fin L.length, i < j ∧ x j 0 ≤ x i 0) := by
    by_contra h; push Not at h; exact hx ⟨fun i => h.1 i, fun i j hij => h.2 i j hij⟩
  change (∏ k : Fin L.length, (L[k.1]).1 (x k)) = 0
  rcases hnot with ⟨i, hi⟩ | ⟨i, j, hij, hji⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((L[i.1]).2 (x i) hi)
  · by_cases hiN : i.1 < N
    · by_cases hge : ((i.1 : ℝ) + 1) * ε ≤ x i 0
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hli : i.1 < (prefixList4D ε hε N).1.length := by simp [prefixList4D]; exact hiN
        dsimp only [L]; rw [List.getElem_append_left hli]
        simp only [prefixList4D, List.getElem_ofFn, posShiftTime, euclidTransTestFn_apply]
        refine gevreyPosBump4D_eq_zero_of_time_ge hε ?_
        simp only [Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]; linarith
      · push Not at hge
        by_cases hjN : j.1 < N
        · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have hlj : j.1 < (prefixList4D ε hε N).1.length := by simp [prefixList4D]; exact hjN
          dsimp only [L]; rw [List.getElem_append_left hlj]
          simp only [prefixList4D, List.getElem_ofFn, posShiftTime, euclidTransTestFn_apply]
          refine (gevreyPosBump4D ε hε).2 _ ?_
          have hij_r : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast hij
          simp only [Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]; nlinarith
        · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have hlj : (prefixList4D ε hε N).1.length ≤ j.1 := by simp [prefixList4D]; omega
          simp only [L, List.getElem_append_right hlj, List.getElem_map, posShiftTime, euclidTransTestFn_apply]
          refine (l.1[j.1 - (prefixList4D ε hε N).1.length]'(by simp [prefixList4D] at hlj ⊢; omega)).2 _ ?_
          have hiN_r : ((i.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hiN
          simp only [Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]; nlinarith
    · have hprod_split : (∏ k : Fin L.length, (L[k.1]).1 (x k)) =
          (∏ k : Fin N, ((prefixList4D ε hε N).1[k.1]'(by simp [prefixList4D])).1
            (x ((Fin.castAdd l.1.length k).cast hlen.symm))) *
          (∏ k : Fin l.1.length, ((orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1[k.1]'(by simp [orderedShiftTime])).1
            (x ((Fin.natAdd N k).cast hlen.symm))) := by
        rw [Fintype.prod_equiv (finCongr hlen) _ (fun k : Fin (N + l.1.length) =>
            (L[k.1]'(hlen.symm ▸ k.isLt)).1 (x (k.cast hlen.symm))) (fun k => by simp [finCongr_apply]),
          Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => ?_
          have hlk : k.1 < (prefixList4D ε hε N).1.length := by simp [prefixList4D]
          simp [L, List.getElem_append_left hlk]
        · refine Finset.prod_congr rfl fun k _ => ?_
          simp [L, prefixList4D, orderedShiftTime]
      rw [hprod_split]
      have htail0 : (∏ k : Fin l.1.length, ((orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1[k.1]'(by simp [orderedShiftTime])).1
          (x ((Fin.natAdd N k).cast hlen.symm))) = 0 := by
        let x_tail : Fin (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1.length → Momentum :=
          fun k => x ((Fin.natAdd N (k.cast (by simp [orderedShiftTime]))).cast hlen.symm)
        have hlen_t : (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1.length = l.1.length := by
          simp [orderedShiftTime]
        have h0 : prodSchwartz (fun k : Fin (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1.length =>
            ((orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1[k.1]).1) x_tail = 0 := by
          refine (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).2 x_tail fun hord => ?_
          have hi' : i.1 - N < (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1.length := by omega
          have hj' : j.1 - N < (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1.length := by omega
          have hlt := hord.2 ⟨i.1 - N, hi'⟩ ⟨j.1 - N, hj'⟩ (by show i.1 - N < j.1 - N; omega)
          have hxi : x_tail ⟨i.1 - N, hi'⟩ = x i := congr_arg x (Fin.ext (by dsimp [x_tail]; omega))
          have hxj : x_tail ⟨j.1 - N, hj'⟩ = x j := congr_arg x (Fin.ext (by dsimp [x_tail]; omega))
          rw [hxi, hxj] at hlt; linarith
        change (∏ k : Fin (orderedShiftTime ((N : ℝ) * ε) (by positivity) l).1.length, _) = 0 at h0
        exact (Fintype.prod_equiv (finCongr hlen_t) _ _ fun k => by simp [finCongr_apply, x_tail]).symm.trans h0
      rw [htail0, mul_zero]

/-- Prepends `prefixList4D ε hε N` to a strictly time-ordered word `l` shifted forward by `N * ε`. -/
def prependPrefixWord4D (ε : ℝ) (hε : 0 < ε) (N : ℕ) (l : OrderedOSWord) : OrderedOSWord :=
  ⟨(prefixList4D ε hε N).1 ++ l.1.map (posShiftTime ((N : ℝ) * ε) (by positivity)),
   isOrderedPosWord_prependPrefix ε hε N l⟩

/-- Prepends `prefixList4D ε hε N` and shifts all monomials in `P` forward by `N * ε` in time. -/
def prependPrefix4D (ε : ℝ) (hε : 0 < ε) (N : ℕ) : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (prependPrefixWord4D ε hε N)

lemma prependPrefix4D_single (ε : ℝ) (hε : 0 < ε) (N : ℕ) (w : OrderedOSWord) (c : ℂ) :
    prependPrefix4D ε hε N (Finsupp.single w c) =
      Finsupp.single (prependPrefixWord4D ε hε N w) c :=
  Finsupp.mapDomain_single

private lemma euclidTrans_time_add (a b : ℝ) (f : TestFn4D) :
    euclidTransTestFn (euclidTimeVec a) (euclidTransTestFn (euclidTimeVec b) f) =
      euclidTransTestFn (euclidTimeVec (a + b)) f := by
  rw [euclidTransTestFn_add]; congr 1; ext μ; fin_cases μ <;> simp [euclidTimeVec]

private lemma thetaTestFn_trans_gevreyBump4D {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    thetaTestFn (euclidTransTestFn (euclidTimeVec c) (gevreyBump4D ε hε)) =
      euclidTransTestFn (euclidTimeVec (-c)) (gevreyBump4D ε hε) := by
  rw [thetaTestFn_euclidTrans, timeReflect4D_euclidTimeVec, thetaTestFn_gevreyBump4D hε]

private lemma norm_euclidTimeVec_le {t : ℝ} (ht : 0 ≤ t) : ‖euclidTimeVec t‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg ht).mpr fun μ => by
    fin_cases μ <;> simp [euclidTimeVec, abs_of_nonneg ht, ht]

private lemma prefixList4D_shift_perm (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ((osWordReflect (prefixList4D ε hε N).1).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) ++
     ((prefixList4D ε hε N).1.map Subtype.val).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε))))).Perm
    (osWordReflect (prefixList4D ε hε (2 * N)).1) := by
  let B : ℕ → TestFn4D := fun r =>
    euclidTransTestFn (euclidTimeVec (-((r : ℝ) * ε + ε / 2))) (gevreyBump4D ε hε)
  have h1 : (osWordReflect (prefixList4D ε hε N).1).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) =
      (List.ofFn fun r : Fin N => B (N + r.1)).reverse := by
    refine List.ext_getElem (by simp [osWordReflect, prefixList4D]) fun j hj1 hj2 => ?_
    simp only [osWordReflect, prefixList4D, List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    change euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))
      (thetaTestFn (euclidTransTestFn (euclidTimeVec (((N - 1 - j : ℕ) : ℝ) * ε))
        (euclidTransTestFn (euclidTimeVec (ε / 2)) (gevreyBump4D ε hε)))) = B (N + (N - 1 - j))
    rw [euclidTrans_time_add, thetaTestFn_trans_gevreyBump4D hε, euclidTrans_time_add]
    dsimp only [B]; congr 2; push_cast; ring
  have h2 : ((prefixList4D ε hε N).1.map Subtype.val).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) =
      (List.ofFn fun r : Fin N => B r.1).reverse := by
    refine List.ext_getElem (by simp [prefixList4D]) fun j hj1 hj2 => ?_
    simp only [prefixList4D, List.getElem_map, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    change euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))
      (euclidTransTestFn (euclidTimeVec ((j : ℝ) * ε))
        (euclidTransTestFn (euclidTimeVec (ε / 2)) (gevreyBump4D ε hε))) = B (N - 1 - j)
    rw [euclidTrans_time_add, euclidTrans_time_add]
    dsimp only [B]; congr 2
    have hjN : j + 1 ≤ N := by simp [prefixList4D] at hj1; omega
    have hsub : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]; ring
  have h3 : osWordReflect (prefixList4D ε hε (2 * N)).1 =
      (List.ofFn fun r : Fin (2 * N) => B r.1).reverse := by
    refine List.ext_getElem (by simp [osWordReflect, prefixList4D]) fun j hj1 hj2 => ?_
    simp only [osWordReflect, prefixList4D, List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    change thetaTestFn (euclidTransTestFn (euclidTimeVec (((2 * N - 1 - j : ℕ) : ℝ) * ε))
      (euclidTransTestFn (euclidTimeVec (ε / 2)) (gevreyBump4D ε hε))) = B (2 * N - 1 - j)
    rw [euclidTrans_time_add, thetaTestFn_trans_gevreyBump4D hε]
  rw [h1, h2, h3, ← List.reverse_append]
  have hcat : (List.ofFn fun r : Fin N => B r.1) ++ (List.ofFn fun r : Fin N => B (N + r.1)) =
      List.ofFn fun r : Fin (2 * N) => B r.1 := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    by_cases hj : j < N
    · rw [List.getElem_append_left (by simp; exact hj)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; omega
  rw [hcat]

/-- **Exact Shift-and-Reflect Inner-Product Identity:**
`⟪osEmbed1975 E (prependPrefix4D ε hε N P), osEmbed1975 E (prependPrefix4D ε hε N Q)⟫_ℂ = ⟪osEmbed1975 E (prependPrefix4D ε hε (2 * N) P), osEmbed1975 E Q⟫_ℂ`. -/
theorem inner_prependPrefix4D_eq (E : OS1975SchwingerSystem4D) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (P Q : OrderedBorchersAlg) :
    ⟪osEmbed1975 E (prependPrefix4D ε hε N P), osEmbed1975 E (prependPrefix4D ε hε N Q)⟫_ℂ =
      ⟪osEmbed1975 E (prependPrefix4D ε hε (2 * N) P), osEmbed1975 E Q⟫_ℂ := by
  rw [osEmbed1975_inner, osEmbed1975_inner]
  induction P using Finsupp.induction_linear with
  | zero => simp [osInner1975_zero_left]
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, osInner1975_add_left, ih₁, ih₂]
  | single l₁ c₁ =>
    induction Q using Finsupp.induction_linear with
    | zero => simp [osInner1975_zero_right]
    | add Q₁ Q₂ ih₁ ih₂ => simp only [map_add, osInner1975_add_right, ih₁, ih₂]
    | single l₂ c₂ =>
      simp only [prependPrefix4D_single, osInner1975_single_single]
      congr 1
      unfold evalOrderedPair
      have htrans_mem : prodSchwartz (fun k : Fin ((osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
          (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε))))).length =>
          ((osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
            (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))))[k.1]) ∈
          ZeroAtCoincidences _ := by
        have hlen : ((osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
            (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε))))).length =
            (osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
              (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).length := List.length_map _
        have h1 : prodSchwartz (fun k : Fin (osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
              (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).length =>
            euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))
              ((osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
                (prependPrefixWord4D ε hε N l₂).1.map Subtype.val)[k.1])) ∈ ZeroAtCoincidences _ := by
          have hprod : prodSchwartz (fun k : Fin (osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
                (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).length =>
              euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))
                ((osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
                  (prependPrefixWord4D ε hε N l₂).1.map Subtype.val)[k.1])) =
              transConfigSchwartz _ (euclidTimeVec (-((N : ℝ) * ε)))
                (prodSchwartz fun k : Fin (osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
                  (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).length =>
                  (osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
                    (prependPrefixWord4D ε hε N l₂).1.map Subtype.val)[k.1]) := by
            ext x; rw [transConfigSchwartz_apply]
            change (∏ k : Fin _, _) = ∏ k : Fin _, _
            exact Finset.prod_congr rfl fun k _ => euclidTransTestFn_apply _ _ _
          rw [hprod]
          exact transConfigSchwartz_mem_zeroAtCoincidences _
            (orderedReflectAppend_mem_zeroAtCoincidences (prependPrefixWord4D ε hε N l₁)
              (prependPrefixWord4D ε hε N l₂))
        exact prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen.symm h1 fun k => by
          dsimp only [Fin.cast]; rw [List.getElem_map]
      change evalS0List E.S _ _ = evalS0List E.S _ _
      rw [← E.evalS0List_trans (euclidTimeVec (-((N : ℝ) * ε))) _
        (orderedReflectAppend_mem_zeroAtCoincidences (prependPrefixWord4D ε hε N l₁) (prependPrefixWord4D ε hε N l₂))
        htrans_mem]
      refine evalS0List_of_perm E ?_ htrans_mem
        (orderedReflectAppend_mem_zeroAtCoincidences (prependPrefixWord4D ε hε (2 * N) l₁) l₂)
      have hl₁_eq :
          (osWordReflect (l₁.1.map (posShiftTime ((N : ℝ) * ε) (by positivity)))).map
            (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) =
          osWordReflect (l₁.1.map (posShiftTime (((2 * N : ℕ) : ℝ) * ε) (by positivity))) := by
        simp only [osWordReflect, List.map_reverse, List.map_map]
        congr 1; refine List.map_congr_left fun f _ => ?_
        change euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))
            (thetaTestFn (euclidTransTestFn (euclidTimeVec ((N : ℝ) * ε)) f.1)) =
          thetaTestFn (euclidTransTestFn (euclidTimeVec (((2 * N : ℕ) : ℝ) * ε)) f.1)
        rw [thetaTestFn_euclidTrans, thetaTestFn_euclidTrans, timeReflect4D_euclidTimeVec,
          timeReflect4D_euclidTimeVec, euclidTrans_time_add]
        congr 2; push_cast; ring
      have hl₂_eq :
          ((l₂.1.map (posShiftTime ((N : ℝ) * ε) (by positivity))).map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) =
          l₂.1.map Subtype.val := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun f _ => ?_
        change euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))
          (euclidTransTestFn (euclidTimeVec ((N : ℝ) * ε)) f.1) = f.1
        rw [euclidTrans_time_add, neg_add_cancel,
          show euclidTimeVec 0 = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec], euclidTransTestFn_zero]
      have hlhs :
          (osWordReflect (prependPrefixWord4D ε hε N l₁).1 ++
           (prependPrefixWord4D ε hε N l₂).1.map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) =
          (osWordReflect (l₁.1.map (posShiftTime ((N : ℝ) * ε) (by positivity)))).map
            (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) ++
          ((osWordReflect (prefixList4D ε hε N).1).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) ++
           ((prefixList4D ε hε N).1.map Subtype.val).map (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε))))) ++
          ((l₂.1.map (posShiftTime ((N : ℝ) * ε) (by positivity))).map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec (-((N : ℝ) * ε)))) := by
        simp only [prependPrefixWord4D, osWordReflect, List.reverse_append, List.map_append, List.append_assoc]
      have hrhs :
          osWordReflect (prependPrefixWord4D ε hε (2 * N) l₁).1 ++ l₂.1.map Subtype.val =
          osWordReflect (l₁.1.map (posShiftTime (((2 * N : ℕ) : ℝ) * ε) (by positivity))) ++
          osWordReflect (prefixList4D ε hε (2 * N)).1 ++ l₂.1.map Subtype.val := by
        simp only [prependPrefixWord4D, osWordReflect, List.reverse_append, List.map_append, List.append_assoc]
      rw [hlhs, hrhs, hl₁_eq, hl₂_eq]
      exact (List.Perm.append_left _ (prefixList4D_shift_perm ε hε N)).append_right _

/-! ### Section 2: Recursive `d`-Cut State Polynomials and Structural Gevrey-2 Bound -/

/-- Recursive `d`-cut time-differentiated state polynomial in `OrderedBorchersAlg`. -/
def regStatePoly4D (ε : ℝ) (hε : 0 < ε) :
    (d : ℕ) → (Fin d → ℕ) → (τ : Fin d → ℝ) → (∀ j, 0 < τ j) → (Fin d → Fin 3 → ℝ) → OrderedBorchersAlg
  | 0, _, _, _, _ => Finsupp.single (orderedSingle (gevreyPosBump4D ε hε)) 1
  | d + 1, α, τ, hτ, y =>
      prependPrefix4D ε hε 1
        (osTimeAlgAct1975 (τ 0) (hτ 0).le
          (osSpaceAlgAct1975 (y 0)
            (osAlgDerivIter (α 0)
              (regStatePoly4D ε hε d (fun j => α j.succ) (fun j => τ j.succ) (fun j => hτ j.succ) (fun j => y j.succ)))))

/-- Structural Gevrey-2 monomial bound for `P : OrderedBorchersAlg`:
`P` is a finite linear combination of length-`n` strictly time-ordered words of translated
time-derivatives of `gevreyBump4D ε hε`, with total derivative order `deg`, shift norms `≤ rad`,
and `ℓ¹` weight `≤ weight`. -/
def HasGevreyBound4D (ε : ℝ) (hε : 0 < ε) (n deg : ℕ) (rad weight : ℝ) (P : OrderedBorchersAlg) : Prop :=
  ∃ (K : ℕ) (c : Fin K → ℂ) (l : Fin K → OrderedOSWord),
    P = ∑ k : Fin K, Finsupp.single (l k) (c k) ∧
    (∑ k : Fin K, ‖c k‖) ≤ weight ∧
    ∀ k : Fin K, ∃ hlen : (l k).1.length = n,
      ∃ (a : Fin n → ℕ) (p : Fin n → Momentum),
        (∑ i : Fin n, a i) = deg ∧
        (∀ i : Fin n, ‖p i‖ ≤ rad) ∧
        ∀ i : Fin n, ((l k).1[i.1]'(hlen.symm ▸ i.isLt)).1 =
          ((-1 : ℂ) ^ a i) • euclidTransTestFn (p i) (timeDerivTestFn (a i) (gevreyBump4D ε hε))

lemma hasGevreyBound4D_base (ε : ℝ) (hε : 0 < ε) :
    HasGevreyBound4D ε hε 1 0 (ε / 2) 1 (Finsupp.single (orderedSingle (gevreyPosBump4D ε hε)) 1) := by
  refine ⟨1, fun _ => 1, fun _ => orderedSingle (gevreyPosBump4D ε hε), by simp, by simp,
    fun _ => ⟨rfl, fun _ => 0, fun _ => euclidTimeVec (ε / 2), by simp,
      fun _ => norm_euclidTimeVec_le (half_pos hε).le, fun i => ?_⟩⟩
  fin_cases i; simp [orderedSingle, gevreyPosBump4D, timeDerivTestFn]

lemma hasGevreyBound4D_timeShift {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {rad weight : ℝ} {P : OrderedBorchersAlg}
    (hP : HasGevreyBound4D ε hε n deg rad weight P) {t : ℝ} (ht : 0 ≤ t) :
    HasGevreyBound4D ε hε n deg (rad + t) weight (osTimeAlgAct1975 t ht P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  refine ⟨K, c, fun k => orderedShiftTime t ht (l k), by simp [map_sum, osTimeAlgAct1975_single], hcw, fun k => ?_⟩
  rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
  refine ⟨by simp [orderedShiftTime, hlen], a, fun i => euclidTimeVec t + p i, hsum, fun i => ?_, fun i => ?_⟩
  · calc ‖euclidTimeVec t + p i‖ ≤ ‖euclidTimeVec t‖ + ‖p i‖ := norm_add_le _ _
      _ ≤ t + rad := add_le_add (norm_euclidTimeVec_le ht) (hrad i)
      _ = rad + t := add_comm _ _
  · simp only [orderedShiftTime, List.getElem_map, posShiftTime, hget i]
    ext x; simp [euclidTransTestFn_apply, sub_sub]

lemma hasGevreyBound4D_spaceShift {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {rad weight : ℝ} {P : OrderedBorchersAlg}
    (hP : HasGevreyBound4D ε hε n deg rad weight P) (y : Fin 3 → ℝ) :
    HasGevreyBound4D ε hε n deg (rad + ‖y‖) weight (osSpaceAlgAct1975 y P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  refine ⟨K, c, fun k => orderedShiftSpace y (l k), by simp [map_sum, osSpaceAlgAct1975_single], hcw, fun k => ?_⟩
  rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
  refine ⟨by simp [orderedShiftSpace, hlen], a, fun i => euclidSpaceVec y + p i, hsum, fun i => ?_, fun i => ?_⟩
  · have hy : ‖euclidSpaceVec y‖ ≤ ‖y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun μ => by
        fin_cases μ
        · simp [euclidSpaceVec]
        · simpa [euclidSpaceVec] using norm_le_pi_norm y 0
        · simpa [euclidSpaceVec] using norm_le_pi_norm y 1
        · simpa [euclidSpaceVec] using norm_le_pi_norm y 2
    calc ‖euclidSpaceVec y + p i‖ ≤ ‖euclidSpaceVec y‖ + ‖p i‖ := norm_add_le _ _
      _ ≤ ‖y‖ + rad := add_le_add hy (hrad i)
      _ = rad + ‖y‖ := add_comm _ _
  · simp only [orderedShiftSpace, List.getElem_map, posShiftSpace, hget i]
    ext x; simp [euclidTransTestFn_apply, sub_sub]

lemma hasGevreyBound4D_osAlgDeriv {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {rad weight : ℝ} {P : OrderedBorchersAlg}
    (hP : HasGevreyBound4D ε hε n deg rad weight P) :
    HasGevreyBound4D ε hε n (deg + 1) rad ((n : ℝ) * weight) (osAlgDeriv P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  let e : Fin (K * n) ≃ Fin K × Fin n := finProdFinEquiv.symm
  let c' : Fin (K * n) → ℂ := fun idx => c (e idx).1
  let l' : Fin (K * n) → OrderedOSWord := fun idx =>
    orderedWordSetDeriv (l (e idx).1) ⟨(e idx).2.1, by have := (hl (e idx).1).choose; omega⟩
  refine ⟨K * n, c', l', ?_, ?_, fun idx => ?_⟩
  · rw [map_sum]
    have hsum1 : ∑ k : Fin K, osAlgDeriv (Finsupp.single (l k) (c k)) =
        ∑ k : Fin K, ∑ j : Fin n, Finsupp.single (orderedWordSetDeriv (l k) ⟨j.1, by have := (hl k).choose; omega⟩) (c k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [osAlgDeriv_single, osWordDeriv, Finset.smul_sum]
      refine Fintype.sum_equiv (finCongr (hl k).choose) _ _ fun i => ?_
      simp [Finsupp.smul_single]
    rw [hsum1, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · have hsum_n : ∑ idx : Fin (K * n), ‖c' idx‖ = ∑ k : Fin K, ∑ _j : Fin n, ‖c k‖ := by
      rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum_n]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcw (Nat.cast_nonneg n)
  · set k := (e idx).1; set j := (e idx).2
    rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
    refine ⟨by simp [l', orderedWordSetDeriv, k, hlen], fun i => if i = j then a i + 1 else a i, p, ?_, hrad, fun i => ?_⟩
    · have : ∑ i : Fin n, (if i = j then a i + 1 else a i) = (∑ i : Fin n, a i) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ Finset.univ.erase j, (if i = j then a i + 1 else a i) =
            ∑ i ∈ Finset.univ.erase j, a i :=
          Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
        rw [hrest]; ring
      rw [this, hsum]
    · by_cases hij : i = j
      · subst hij
        change ((List.set (l k).1 j.1 (posTimeDeriv ((l k).1[j.1]'(hlen.symm ▸ j.isLt))))[j.1]'(by simp [hlen])).1 = _
        rw [List.getElem_set_self]; dsimp only; rw [if_pos rfl]
        change -(timeDeriv1TestFn ((l k).1[j.1]'(hlen.symm ▸ j.isLt)).1) = _
        rw [hget j, timeDeriv1TestFn_smul, timeDeriv1TestFn_euclidTrans, pow_succ]
        ext x; simp [timeDerivTestFn]
      · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        change ((List.set (l k).1 j.1 (posTimeDeriv ((l k).1[j.1]'(hlen.symm ▸ j.isLt))))[i.1]'(by simp [hlen])).1 = _
        rw [List.getElem_set_ne hne]; dsimp only; rw [if_neg hij]; exact hget i

lemma hasGevreyBound4D_osAlgDerivIter {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {rad weight : ℝ} {P : OrderedBorchersAlg}
    (hP : HasGevreyBound4D ε hε n deg rad weight P) (m : ℕ) :
    HasGevreyBound4D ε hε n (deg + m) rad ((n : ℝ) ^ m * weight) (osAlgDerivIter m P) := by
  induction m with
  | zero => simpa [osAlgDerivIter] using hP
  | succ m ih =>
    have h1 := hasGevreyBound4D_osAlgDeriv ih
    simpa only [osAlgDerivIter, LinearMap.comp_apply, add_assoc, pow_succ', mul_assoc] using h1

lemma hasGevreyBound4D_prependPrefix4D {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {rad weight : ℝ} {P : OrderedBorchersAlg}
    (hrad_nn : 0 ≤ rad) (hP : HasGevreyBound4D ε hε n deg rad weight P) (N : ℕ) :
    HasGevreyBound4D ε hε (N + n) deg (rad + (N : ℝ) * ε + ε / 2) weight (prependPrefix4D ε hε N P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  refine ⟨K, c, fun k => prependPrefixWord4D ε hε N (l k),
    by simp [map_sum, prependPrefix4D_single], hcw, fun k => ?_⟩
  rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
  let a' : Fin (N + n) → ℕ := fun i => if hi : i.1 < N then 0 else a ⟨i.1 - N, by omega⟩
  let p' : Fin (N + n) → Momentum := fun i =>
    if hi : i.1 < N then euclidTimeVec ((i.1 : ℝ) * ε + ε / 2)
    else euclidTimeVec ((N : ℝ) * ε) + p ⟨i.1 - N, by omega⟩
  refine ⟨by simp [prependPrefixWord4D, prefixList4D, hlen], a', p', ?_, fun i => ?_, fun i => ?_⟩
  · rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin N, a' (Fin.castAdd n j) = 0 := Finset.sum_eq_zero fun j _ => by simp [a', j.isLt]
    have h2 : ∑ j : Fin n, a' (Fin.natAdd N j) = ∑ j : Fin n, a j :=
      Finset.sum_congr rfl fun j _ => by simp [a']
    rw [h1, zero_add, h2, hsum]
  · dsimp only [p']; split_ifs with hi
    · have hnn : 0 ≤ (i.1 : ℝ) * ε + ε / 2 := by positivity
      have hiN : (i.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
      exact (norm_euclidTimeVec_le hnn).trans (by nlinarith [hε, hrad_nn])
    · have hN : ‖euclidTimeVec ((N : ℝ) * ε)‖ ≤ (N : ℝ) * ε := norm_euclidTimeVec_le (by positivity)
      calc ‖euclidTimeVec ((N : ℝ) * ε) + p ⟨i.1 - N, by omega⟩‖
          ≤ ‖euclidTimeVec ((N : ℝ) * ε)‖ + ‖p ⟨i.1 - N, by omega⟩‖ := norm_add_le _ _
        _ ≤ (N : ℝ) * ε + rad := add_le_add hN (hrad _)
        _ ≤ rad + (N : ℝ) * ε + ε / 2 := by linarith [half_pos hε]
  · by_cases hi : i.1 < N
    · change ((prependPrefixWord4D ε hε N (l k)).1[i.1]'(by simp [prependPrefixWord4D, prefixList4D, hlen])).1 = _
      simp only [prependPrefixWord4D]
      rw [List.getElem_append_left (by simp [prefixList4D]; exact hi)]
      simp only [prefixList4D, List.getElem_ofFn, a', p', dif_pos hi, pow_zero, one_smul, timeDerivTestFn,
        posShiftTime, gevreyPosBump4D, euclidTrans_time_add]
    · change ((prependPrefixWord4D ε hε N (l k)).1[i.1]'(by simp [prependPrefixWord4D, prefixList4D, hlen])).1 = _
      simp only [prependPrefixWord4D]
      rw [List.getElem_append_right (by simp [prefixList4D]; omega)]
      simp only [prefixList4D, List.length_ofFn, List.getElem_map, posShiftTime, a', p', dif_neg hi, hget ⟨i.1 - N, by omega⟩]
      ext x; simp [euclidTransTestFn_apply, sub_sub]

lemma hasGevreyBound4D_regStatePoly4D (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ (d : ℕ) (α : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ),
      HasGevreyBound4D ε hε (d + 1) (∑ j : Fin d, α j)
        ((2 * d + 1 : ℝ) + ∑ j : Fin d, (τ j + ‖y j‖))
        (((d + 1 : ℕ) : ℝ) ^ (∑ j : Fin d, α j))
        (regStatePoly4D ε hε d α τ hτ y)
  | 0, _, _, _, _ => by
      have h0 := hasGevreyBound4D_base ε hε
      rcases h0 with ⟨K, c, l, hP, hcw, hl⟩
      refine ⟨K, c, l, hP, by simpa using hcw, fun k => ?_⟩
      rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
      exact ⟨hlen, a, p, by simpa using hsum, fun i => (hrad i).trans (by simp; linarith), hget⟩
  | d + 1, α, τ, hτ, y => by
      have ih := hasGevreyBound4D_regStatePoly4D ε hε hε1 d
        (fun j => α j.succ) (fun j => τ j.succ) (fun j => hτ j.succ) (fun j => y j.succ)
      have h1 := hasGevreyBound4D_osAlgDerivIter ih (α 0)
      have h2 := hasGevreyBound4D_spaceShift h1 (y 0)
      have h3 := hasGevreyBound4D_timeShift h2 (hτ 0).le
      have hrad_nn : 0 ≤ (2 * (d : ℝ) + 1) + (∑ j : Fin d, (τ j.succ + ‖y j.succ‖)) + ‖y 0‖ + τ 0 := by
        have hsum_nn : 0 ≤ ∑ j : Fin d, (τ j.succ + ‖y j.succ‖) :=
          Finset.sum_nonneg fun j _ => add_nonneg (hτ j.succ).le (norm_nonneg _)
        linarith [hτ 0, norm_nonneg (y 0)]
      have h4 := hasGevreyBound4D_prependPrefix4D hrad_nn h3 1
      rcases h4 with ⟨K, c, l, hP, hcw, hl⟩
      have hdeg_eq : (∑ j : Fin d, α j.succ) + α 0 = ∑ j : Fin (d + 1), α j := by
        rw [Fin.sum_univ_succ, add_comm]
      have hrad_le : (2 * (d : ℝ) + 1) + (∑ j : Fin d, (τ j.succ + ‖y j.succ‖)) + ‖y 0‖ + τ 0 + (1 : ℕ) * ε + ε / 2 ≤
          (2 * ((d + 1 : ℕ) : ℝ) + 1) + ∑ j : Fin (d + 1), (τ j + ‖y j‖) := by
        rw [Fin.sum_univ_succ]; push_cast; linarith
      have hw_le : ((d + 1 : ℕ) : ℝ) ^ α 0 * ((d + 1 : ℕ) : ℝ) ^ (∑ j : Fin d, α j.succ) ≤
          ((d + 2 : ℕ) : ℝ) ^ (∑ j : Fin (d + 1), α j) := by
        rw [← pow_add, ← Fin.sum_univ_succ]
        exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
      refine ⟨K, c, l, ?_, hcw.trans hw_le, fun k => ?_⟩
      · simpa only [regStatePoly4D] using hP
      · rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
        have hlen' : (l k).1.length = d + 1 + 1 := by omega
        refine ⟨hlen', fun i => a (i.cast (by omega)), fun i => p (i.cast (by omega)), ?_,
          fun i => (hrad _).trans hrad_le, fun i => hget (i.cast (by omega))⟩
        have hs : (∑ i : Fin (d + 1 + 1), a (i.cast (by omega))) = ∑ i : Fin (1 + (d + 1)), a i :=
          Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
        rw [hs, hsum, hdeg_eq]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
