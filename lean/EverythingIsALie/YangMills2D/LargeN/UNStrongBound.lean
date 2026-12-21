/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.UNChamberPaths
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact All-N U(N) Strong-Coupling Upper Bound via [D, U] = P_0

Using the Cauchy–Binet chamber-path representation from `YangMills2DUNChamberPaths`,
this module proves the exact lattice commutator identity
`stepDown (stepUp f) m = stepUp (stepDown f) m + (if m 0 = 0 then f m else 0)`
on strictly increasing tuples in `ℕ^N`, yielding `∑_m (chamberPaths N k m)^2 ≤ k!`
for all `k` and strict integer gap `+ 1 ≤ (N + 1)!` at `k = N + 1`.

## Main results

- `uNPlaqPartition_add_gap_le_exp`:
  `uNPlaqPartition N β + (β / 2)^(2 * (N + 1)) / ((N + 1)!)^2 ≤ Real.exp (β^2 / 4)`.
- `uNPlaqPartition_le_exp_sq_div_four` & `uNPlaqPartition_lt_exp_sq_div_four`:
  `Z_{U(N)}(β) ≤ exp (β^2 / 4)` for all `N ≥ 1, β : ℝ`, strictly `<` for `β ≠ 0`.
- `uNPlaqPartition_strong_free_energy_lt`:
  `(1 / N^2) * log Z_{U(N)}(2 N / λ) < 1 / λ^2` for all `N ≥ 1, λ > 0`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open scoped BigOperators Matrix Real
open Filter Topology

noncomputable section

private lemma chamberPaths_succ (N k : ℕ) :
    chamberPaths N (k + 1) = stepUp N (chamberPaths N k) := rfl

/-! ### Section 1: Exact Lattice Commutator `[D, U] = P_0` -/

private lemma stepDown_stepUp_eq {N : ℕ} (hN : 1 ≤ N) {f : (Fin N → ℕ) → ℕ}
    (hf : ∀ m, ¬ StrictMono m → f m = 0) {m : Fin N → ℕ} (hm : StrictMono m) :
    stepDown N (stepUp N f) m =
      stepUp N (stepDown N f) m + if m ⟨0, hN⟩ = 0 then f m else 0 := by
  have hsplitL : stepDown N (stepUp N f) m =
      (∑ i : Fin N, if StrictMono (Function.update m i (m i + 1)) then f m else 0) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        if StrictMono (Function.update m i (m i + 1)) ∧ 0 < m j
        then f (Function.update (Function.update m i (m i + 1)) j (m j - 1)) else 0) := by
    simp only [stepDown, stepUp, hm, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hsm : StrictMono (Function.update m i (m i + 1))
    · simp only [hsm, ↓reduceIte, true_and]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [Function.update_self, Function.update_idem]
      · exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · simp [hsm]
  have hsplitR : stepUp N (stepDown N f) m =
      (∑ j : Fin N, if 0 < m j ∧ StrictMono (Function.update m j (m j - 1)) then f m else 0) +
      (∑ j : Fin N, ∑ i ∈ Finset.univ.erase j,
        if 0 < m j ∧ StrictMono (Function.update m j (m j - 1))
        then f (Function.update (Function.update m j (m j - 1)) i (m i + 1)) else 0) := by
    simp only [stepUp, stepDown, hm, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hpos : 0 < m j
    · by_cases hsm : StrictMono (Function.update m j (m j - 1))
      · simp only [hpos, hsm, ↓reduceIte, and_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        · simp [Function.update_self, Nat.sub_add_cancel hpos, Function.update_idem]
        · exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      · simp [hpos, hsm]
    · simp [hpos]
  have hoff : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      if StrictMono (Function.update m i (m i + 1)) ∧ 0 < m j
      then f (Function.update (Function.update m i (m i + 1)) j (m j - 1)) else 0) =
      (∑ j : Fin N, ∑ i ∈ Finset.univ.erase j,
      if 0 < m j ∧ StrictMono (Function.update m j (m j - 1))
      then f (Function.update (Function.update m j (m j - 1)) i (m i + 1)) else 0) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp ⊢
      exact ⟨Ne.symm hp.1, trivial⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hq
      exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨Ne.symm hq.1, Finset.mem_univ _⟩⟩, rfl⟩
    · intro ⟨i, j⟩ hp
      have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
      have hcomm : Function.update (Function.update m i (m i + 1)) j (m j - 1) =
          Function.update (Function.update m j (m j - 1)) i (m i + 1) :=
        Function.update_comm hne.symm (m i + 1) (m j - 1) m
      rw [hcomm]
      by_cases hsm_both : StrictMono (Function.update (Function.update m j (m j - 1)) i (m i + 1))
      · by_cases hpos : 0 < m j
        · have h1 : StrictMono (Function.update m i (m i + 1)) := by
            intro a b hab
            by_cases ha : a = i
            · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']
              have hlt := hsm_both hab; rw [Function.update_self] at hlt
              by_cases hb : b = j
              · subst hb; rw [Function.update_of_ne hne, Function.update_self] at hlt; omega
              · rw [Function.update_of_ne hab.ne', Function.update_of_ne hb] at hlt; omega
            · rw [Function.update_of_ne ha]
              by_cases hb : b = i
              · subst hb; rw [Function.update_self]; have := hm hab; omega
              · rw [Function.update_of_ne hb]; exact hm hab
          have h2 : StrictMono (Function.update m j (m j - 1)) := by
            intro a b hab
            by_cases hb : b = j
            · subst hb; rw [Function.update_self, Function.update_of_ne hab.ne]
              have hlt := hsm_both hab; rw [Function.update_of_ne hne, Function.update_self] at hlt
              by_cases ha : a = i
              · subst ha; rw [Function.update_self] at hlt; omega
              · rw [Function.update_of_ne ha, Function.update_of_ne hab.ne] at hlt; omega
            · rw [Function.update_of_ne hb]
              by_cases ha : a = j
              · subst ha; rw [Function.update_self]; have := hm hab; omega
              · rw [Function.update_of_ne ha]; exact hm hab
          simp [hpos, h1, h2]
        · simp [hpos]
      · simp [hf _ hsm_both]
  have hdiag : (∑ i : Fin N, if StrictMono (Function.update m i (m i + 1)) then f m else 0) =
      (∑ j : Fin N, if 0 < m j ∧ StrictMono (Function.update m j (m j - 1)) then f m else 0) +
        if m ⟨0, hN⟩ = 0 then f m else 0 := by
    let last : Fin N := ⟨N - 1, by omega⟩
    let first : Fin N := ⟨0, hN⟩
    have hcountL : (∑ i : Fin N, if StrictMono (Function.update m i (m i + 1)) then 1 else 0) =
        1 + ∑ k : Fin (N - 1), if m ⟨k.1, by omega⟩ + 1 < m ⟨k.1 + 1, by omega⟩ then 1 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hlast : StrictMono (Function.update m last (m last + 1)) := by
        intro a b hab
        have ha : a ≠ last := fun h => by
          have hv : a.1 = N - 1 := congrArg Fin.val h
          have : a.1 < b.1 := hab; have := b.isLt; omega
        rw [Function.update_of_ne ha]
        by_cases hb : b = last
        · rw [hb, Function.update_self]; have := hm hab; rw [← hb]; omega
        · rw [Function.update_of_ne hb]; exact hm hab
      rw [if_pos hlast]; congr 1
      refine Finset.sum_bij (fun i hi => ⟨i.1, by
          have hv : i.1 ≠ N - 1 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
          have := i.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (show a.1 = b.1 from congrArg (Fin.val : Fin (N - 1) → ℕ) h))
        (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h => by have hv : k.1 = N - 1 := congrArg Fin.val h; have := k.isLt; omega,
           Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => ?_)
      have hlt : i.1 < N - 1 := by
        have hv : i.1 ≠ N - 1 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        have := i.isLt; omega
      have hiff : StrictMono (Function.update m i (m i + 1)) ↔
          m ⟨i.1, by omega⟩ + 1 < m ⟨i.1 + 1, by omega⟩ := by
        constructor
        · intro hsm
          have hstep := hsm (show i < ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def])
          have hne_next : (⟨i.1 + 1, by omega⟩ : Fin N) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_self, Function.update_of_ne hne_next] at hstep
          simpa using hstep
        · intro hgap a b hab
          by_cases ha : a = i
          · rw [ha, Function.update_self, Function.update_of_ne (by rw [← ha]; exact hab.ne')]
            have hle : (⟨i.1 + 1, by omega⟩ : Fin N) ≤ b := by
              have : i.1 < b.1 := by rw [← ha]; exact hab
              simp [Fin.le_def]; omega
            exact lt_of_lt_of_le (by simpa using hgap) (hm.monotone hle)
          · rw [Function.update_of_ne ha]
            by_cases hb : b = i
            · rw [hb, Function.update_self]; have := hm hab; rw [← hb]; omega
            · rw [Function.update_of_ne hb]; exact hm hab
      simp [hiff]
    have hcountR : (∑ j : Fin N, if 0 < m j ∧ StrictMono (Function.update m j (m j - 1)) then 1 else 0) =
        (if 0 < m first then 1 else 0) +
          ∑ k : Fin (N - 1), if m ⟨k.1, by omega⟩ + 1 < m ⟨k.1 + 1, by omega⟩ then 1 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ first)]
      have hfirst : StrictMono (Function.update m first (m first - 1)) := by
        intro a b hab
        have hb : b ≠ first := fun h => by
          have hv : b.1 = 0 := congrArg Fin.val h
          have : a.1 < b.1 := hab; omega
        rw [Function.update_of_ne hb]
        by_cases ha : a = first
        · rw [ha, Function.update_self]; have := hm hab; rw [← ha]; omega
        · rw [Function.update_of_ne ha]; exact hm hab
      simp only [hfirst, and_true]; congr 1
      refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by
          have hv : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
          have := j.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha0 : a.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase ha (Fin.ext h0)
          have hb0 : b.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hb (Fin.ext h0)
          have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun k _ => ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h => by have hv : k.1 + 1 = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩,
          Fin.ext (by simp)⟩)
        (fun j hj => ?_)
      have hj0 : 0 < j.1 := by
        have hv : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h); omega
      have hpos_j : 0 < m j :=
        lt_of_le_of_lt (Nat.zero_le _) (hm (show first < j by simp [first, Fin.lt_def, hj0]))
      have hiff : (0 < m j ∧ StrictMono (Function.update m j (m j - 1))) ↔
          m ⟨j.1 - 1, by omega⟩ + 1 < m ⟨j.1 - 1 + 1, by omega⟩ := by
        have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        constructor
        · rintro ⟨_, hsm⟩
          have hlt := hsm (show ⟨j.1 - 1, by omega⟩ < j by simp [Fin.lt_def]; omega)
          have hne_prev : (⟨j.1 - 1, by omega⟩ : Fin N) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_self, Function.update_of_ne hne_prev] at hlt; omega
        · intro hgap
          refine ⟨hpos_j, fun a b hab => ?_⟩
          by_cases hb : b = j
          · rw [hb, Function.update_self, Function.update_of_ne (by rw [← hb]; exact hab.ne)]
            have hle : a ≤ ⟨j.1 - 1, by omega⟩ := by
              have : a.1 < j.1 := by rw [← hb]; exact hab
              simp [Fin.le_def]; omega
            have := hm.monotone hle; omega
          · rw [Function.update_of_ne hb]
            by_cases ha : a = j
            · rw [ha, Function.update_self]; have := hm hab; rw [← ha]; omega
            · rw [Function.update_of_ne ha]; exact hm hab
      simp [hiff]
    have hmul : ∀ (P : Fin N → Prop) [DecidablePred P],
        (∑ i : Fin N, if P i then f m else 0) = (∑ i : Fin N, if P i then 1 else 0) * f m := by
      intro P _; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hmul, hmul, hcountL, hcountR]
    by_cases h0 : m ⟨0, hN⟩ = 0
    · simp [first, h0]; ring
    · have hp : 0 < m first := by simp only [first]; omega
      simp [first, h0, hp]
  rw [hsplitL, hsplitR, hoff, hdiag]; omega

/-! ### Section 2: Path-Norm Bounds and Strict Gap at `k = N + 1` -/

private lemma stepDown_chamberPaths_le {N : ℕ} (hN : 1 ≤ N) :
    ∀ k m, stepDown N (chamberPaths N (k + 1)) m ≤ (k + 1) * chamberPaths N k m
  | 0, m => by
    by_cases hm : StrictMono m
    · rw [chamberPaths_succ, stepDown_stepUp_eq hN (fun x hx => by
        by_contra hne; exact hx (chamberPaths_support 0 x hne).1) hm]
      have hD0 : stepDown N (chamberPaths N 0) = fun _ => 0 := by
        funext x; unfold stepDown; split_ifs with hx
        · refine Finset.sum_eq_zero fun i _ => ?_
          by_contra hne
          have h1 := (chamberPaths_support 0 _ hne).2.1
          have hidx := strictMono_ge_idx hx
          have : ∑ j : Fin N, (Function.update x i (x i + 1) j - j.1) ≥ 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
            have := hidx i; omega
          omega
        · rfl
      rw [hD0, show stepUp N (fun _ => 0) m = 0 by simp [stepUp], zero_add, zero_add, one_mul]
      split_ifs <;> omega
    · simp [stepDown, hm]
  | k + 1, m => by
    by_cases hm : StrictMono m
    · rw [chamberPaths_succ, stepDown_stepUp_eq hN (fun x hx => by
        by_contra hne; exact hx (chamberPaths_support (k + 1) x hne).1) hm]
      have hmono : stepUp N (stepDown N (chamberPaths N (k + 1))) m ≤
          (k + 1) * stepUp N (chamberPaths N k) m := by
        simp only [stepUp, hm, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact stepDown_chamberPaths_le hN k _
        · simp
      have hif : (if m ⟨0, hN⟩ = 0 then chamberPaths N (k + 1) m else 0) ≤ chamberPaths N (k + 1) m := by
        split_ifs <;> omega
      rw [chamberPaths_succ] at hmono hif ⊢
      linarith
    · simp [stepDown, hm]

private lemma chamberPaths_adjoint {N : ℕ} (k B : ℕ) (hB : N + k + 2 ≤ B) :
    (∑ m : Fin N → Fin B, chamberPaths N (k + 1) (fun i => (m i).1) ^ 2) =
      ∑ m : Fin N → Fin B,
        chamberPaths N k (fun i => (m i).1) * stepDown N (chamberPaths N (k + 1)) (fun i => (m i).1) := by
  have h1 : ∀ m : Fin N → Fin B,
      chamberPaths N (k + 1) (fun i => (m i).1) ^ 2 =
        ∑ i : Fin N, if 0 < (m i).1 then
          chamberPaths N k (Function.update (fun r => (m r).1) i ((m i).1 - 1)) *
            chamberPaths N (k + 1) (fun r => (m r).1) else 0 := by
    intro m; rw [pow_two]; conv_lhs => arg 1; rw [chamberPaths_succ, stepUp]
    by_cases hm : StrictMono (fun r => (m r).1)
    · simp only [hm, ↓reduceIte, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · have h0 : chamberPaths N (k + 1) (fun r => (m r).1) = 0 :=
        by_contra fun hne => hm (chamberPaths_support (k + 1) _ hne).1
      simp [hm, h0]
  have h2 : ∀ m : Fin N → Fin B,
      chamberPaths N k (fun r => (m r).1) * stepDown N (chamberPaths N (k + 1)) (fun r => (m r).1) =
        ∑ i : Fin N, chamberPaths N k (fun r => (m r).1) *
          chamberPaths N (k + 1) (Function.update (fun r => (m r).1) i ((m i).1 + 1)) := by
    intro m; unfold stepDown
    by_cases hm : StrictMono (fun r => (m r).1)
    · simp only [hm, ↓reduceIte, Finset.mul_sum]
    · have h0 : chamberPaths N k (fun r => (m r).1) = 0 :=
        by_contra fun hne => hm (chamberPaths_support k _ hne).1
      simp [hm, h0]
  simp_rw [h1, h2]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hfiltR : (∑ m : Fin N → Fin B, chamberPaths N k (fun r => (m r).1) *
        chamberPaths N (k + 1) (Function.update (fun r => (m r).1) i ((m i).1 + 1))) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N → Fin B => (m i).1 + 1 < B),
        chamberPaths N k (fun r => (m r).1) *
          chamberPaths N (k + 1) (Function.update (fun r => (m r).1) i ((m i).1 + 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hlt : (m i).1 + 1 < B
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hcp : chamberPaths N k (fun r => (m r).1) = 0
      · simp [hcp]
      · exfalso; have := (chamberPaths_support k _ hcp).2.2 i; omega
  rw [hfiltR]
  refine Finset.sum_bij (fun m hm => Function.update m i ⟨(m i).1 - 1, by
      have := (Finset.mem_filter.mp hm).2; omega⟩) ?_ ?_ ?_ ?_
  · intro m hm; have hpos := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; dsimp; omega
  · intro m₁ hm₁ m₂ hm₂ heq
    have hp₁ := (Finset.mem_filter.mp hm₁).2; have hp₂ := (Finset.mem_filter.mp hm₂).2
    funext r; by_cases hr : r = i
    · rw [hr]; have hval := congrArg Fin.val (congrFun heq i)
      simp only [Function.update_self] at hval; exact Fin.ext (by omega)
    · have := congrFun heq r; rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
  · intro m hm; have hlt := (Finset.mem_filter.mp hm).2
    refine ⟨Function.update m i ⟨(m i).1 + 1, hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Function.update_self]; dsimp; omega⟩, ?_⟩
    funext r; by_cases hr : r = i
    · rw [hr, Function.update_self]; apply Fin.ext; simp [Function.update_self]
    · rw [Function.update_of_ne hr, Function.update_of_ne hr]
  · intro m hm; have hpos := (Finset.mem_filter.mp hm).2
    have hupd1 : (fun r => (Function.update m i ⟨(m i).1 - 1, by omega⟩ r).1) =
        Function.update (fun r => (m r).1) i ((m i).1 - 1) := by
      funext r; by_cases hr : r = i
      · rw [hr, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]
    have hupd2 : Function.update (fun r => (Function.update m i ⟨(m i).1 - 1, by omega⟩ r).1) i
        ((Function.update m i ⟨(m i).1 - 1, by omega⟩ i).1 + 1) = fun r => (m r).1 := by
      funext r; by_cases hr : r = i
      · rw [hr, Function.update_self, Function.update_self]; dsimp; omega
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]
    rw [hupd2, hupd1]

private lemma sum_sq_chamberPaths_le {N : ℕ} (hN : 1 ≤ N) :
    ∀ k B, N + k + 2 ≤ B →
      (∑ m : Fin N → Fin B, chamberPaths N k (fun i => (m i).1) ^ 2) ≤ k.factorial
  | 0, B, hB => by
    let m0 : Fin N → Fin B := fun i => ⟨i.1, by omega⟩
    rw [Finset.sum_eq_single m0]
    · simp [chamberPaths, m0]
    · intro m _ hne
      have : (fun i : Fin N => (m i).1) ≠ fun i : Fin N => i.1 := fun h =>
        hne (funext fun i => Fin.ext (congrFun h i))
      simp [chamberPaths, this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | k + 1, B, hB => by
    rw [chamberPaths_adjoint k B (by omega)]
    calc
      ∑ m : Fin N → Fin B, chamberPaths N k (fun i => (m i).1) *
          stepDown N (chamberPaths N (k + 1)) (fun i => (m i).1)
          ≤ ∑ m : Fin N → Fin B, chamberPaths N k (fun i => (m i).1) *
              ((k + 1) * chamberPaths N k (fun i => (m i).1)) :=
            Finset.sum_le_sum fun m _ => Nat.mul_le_mul_left _ (stepDown_chamberPaths_le hN k _)
      _ = (k + 1) * ∑ m : Fin N → Fin B, chamberPaths N k (fun i => (m i).1) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_left _ (sum_sq_chamberPaths_le hN k B (by omega))
      _ = (k + 1).factorial := (Nat.factorial_succ k).symm

private lemma chamberPaths_shift_pos {N : ℕ} :
    ∀ t, t ≤ N → 1 ≤ chamberPaths N t (fun i : Fin N => if N - t ≤ i.1 then i.1 + 1 else i.1)
  | 0, _ => by
    have heq : (fun i : Fin N => if N - 0 ≤ i.1 then i.1 + 1 else i.1) = fun i : Fin N => i.1 := by
      funext i; simp
    rw [heq]; simp [chamberPaths]
  | t + 1, ht => by
    have hsm : StrictMono (fun i : Fin N => if N - (t + 1) ≤ i.1 then i.1 + 1 else i.1) := by
      intro a b hab; dsimp only; have hlt : a.1 < b.1 := Fin.lt_def.mp hab; split_ifs <;> omega
    rw [chamberPaths_succ, stepUp, if_pos hsm]
    let it : Fin N := ⟨N - (t + 1), by omega⟩
    let g : Fin N → ℕ := fun i =>
      if 0 < (if N - (t + 1) ≤ i.1 then i.1 + 1 else i.1) then
        chamberPaths N t (Function.update (fun r : Fin N => if N - (t + 1) ≤ r.1 then r.1 + 1 else r.1)
          i ((if N - (t + 1) ≤ i.1 then i.1 + 1 else i.1) - 1)) else 0
    have hterm : chamberPaths N t (fun i : Fin N => if N - t ≤ i.1 then i.1 + 1 else i.1) = g it := by
      dsimp only [g]
      have hle : N - (t + 1) ≤ it.1 := by simp [it]
      simp only [hle, ↓reduceIte, Nat.succ_pos, Nat.add_sub_cancel]
      congr 1; funext i
      by_cases hi : i = it
      · rw [hi, Function.update_self]; simp only [it]; rw [if_neg (by omega)]
      · rw [Function.update_of_ne hi]
        have hne : i.1 ≠ N - (t + 1) := fun h => hi (Fin.ext h)
        by_cases h1 : N - t ≤ i.1 <;> by_cases h2 : N - (t + 1) ≤ i.1 <;> simp [h1, h2] <;> omega
    calc
      1 ≤ chamberPaths N t (fun i : Fin N => if N - t ≤ i.1 then i.1 + 1 else i.1) :=
        chamberPaths_shift_pos t (by omega)
      _ = g it := hterm
      _ ≤ ∑ i : Fin N, g i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ it)

private lemma sum_sq_chamberPaths_strict {N : ℕ} (hN : 1 ≤ N) (B : ℕ) (hB : 2 * N + 3 ≤ B) :
    (∑ m : Fin N → Fin B, chamberPaths N (N + 1) (fun i => (m i).1) ^ 2) + 1 ≤ (N + 1).factorial := by
  let mstar : Fin N → Fin B := fun i => ⟨i.1 + 1, by omega⟩
  have hmstar_sm : StrictMono (fun i : Fin N => (mstar i).1) := fun a b hab => by
    simp only [mstar]; exact Nat.add_lt_add_right hab 1
  have hpos_star : 1 ≤ chamberPaths N N (fun i => (mstar i).1) := by
    have h := chamberPaths_shift_pos (N := N) N le_rfl
    have heq : (fun i : Fin N => (mstar i).1) = fun i : Fin N => if N - N ≤ i.1 then i.1 + 1 else i.1 := by
      funext i; simp [mstar]
    rwa [heq]
  have hD_star : stepDown N (chamberPaths N (N + 1)) (fun i => (mstar i).1) ≤
      N * chamberPaths N N (fun i => (mstar i).1) := by
    rw [chamberPaths_succ, stepDown_stepUp_eq hN (fun x hx => by
      by_contra hne; exact hx (chamberPaths_support N x hne).1) hmstar_sm]
    have hne0 : (mstar ⟨0, hN⟩).1 ≠ 0 := by simp [mstar]
    rw [if_neg hne0, add_zero]
    cases N with
    | zero => omega
    | succ N' =>
      rw [chamberPaths_succ]; simp only [stepUp, hmstar_sm, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact stepDown_chamberPaths_le hN N' _
      · simp
  rw [chamberPaths_adjoint N B (by omega)]
  have hsum_add : (∑ m : Fin N → Fin B, chamberPaths N N (fun i => (m i).1) *
      stepDown N (chamberPaths N (N + 1)) (fun i => (m i).1)) +
      chamberPaths N N (fun i => (mstar i).1) ^ 2 ≤
      (N + 1) * ∑ m : Fin N → Fin B, chamberPaths N N (fun i => (m i).1) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ mstar),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ mstar)]
    have hrest : ∑ m ∈ Finset.univ.erase mstar,
        chamberPaths N N (fun i => (m i).1) * stepDown N (chamberPaths N (N + 1)) (fun i => (m i).1) ≤
        ∑ m ∈ Finset.univ.erase mstar, (N + 1) * chamberPaths N N (fun i => (m i).1) ^ 2 := by
      refine Finset.sum_le_sum fun m _ => ?_
      calc
        chamberPaths N N (fun i => (m i).1) * stepDown N (chamberPaths N (N + 1)) (fun i => (m i).1)
            ≤ chamberPaths N N (fun i => (m i).1) * ((N + 1) * chamberPaths N N (fun i => (m i).1)) :=
              Nat.mul_le_mul_left _ (stepDown_chamberPaths_le hN N _)
        _ = (N + 1) * chamberPaths N N (fun i => (m i).1) ^ 2 := by ring
    have hstar_term : chamberPaths N N (fun i => (mstar i).1) *
        stepDown N (chamberPaths N (N + 1)) (fun i => (mstar i).1) +
        chamberPaths N N (fun i => (mstar i).1) ^ 2 ≤
        (N + 1) * chamberPaths N N (fun i => (mstar i).1) ^ 2 := by
      have h1 := Nat.mul_le_mul_left (chamberPaths N N (fun i => (mstar i).1)) hD_star
      nlinarith
    omega
  have hsq1 : 1 ≤ chamberPaths N N (fun i => (mstar i).1) ^ 2 := by nlinarith
  have hfac := Nat.mul_le_mul_left (N + 1) (sum_sq_chamberPaths_le hN N B (by omega))
  rw [← Nat.factorial_succ] at hfac
  omega

/-! ### Section 3: Main All-N U(N) Strong-Coupling Upper Bounds -/

/-- Exact quantitative finite-`N` `U(N)` strong-coupling upper bound for all `N ≥ 1` and `β : ℝ`:
    `Z_{U(N)}(β) + (β / 2)^(2 * (N + 1)) / ((N + 1)!)^2 ≤ exp (β^2 / 4)`. -/
theorem uNPlaqPartition_add_gap_le_exp {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    uNPlaqPartition N β + (β / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℕ) : ℝ) ^ 2 ≤
      Real.exp (β ^ 2 / 4) := by
  rw [uNPlaqPartition_eq_det_besselIZ hN]
  have hbound : ∀ M : ℕ, 2 * N + 3 ≤ M →
      (besselGramMat N M β * (besselGramMat N M β).transpose).det +
        (β / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℕ) : ℝ) ^ 2 ≤
      Real.exp (β ^ 2 / 4) := by
    intro M hM
    rw [det_gram_eq_sum_strictMono]
    let K : ℕ := N * M + 2
    have hK_gt : N + 1 < K := by
      have h1 : 1 * (2 * N + 3) ≤ N * M := Nat.mul_le_mul hN hM
      dsimp only [K]; omega
    have hdeg_lt : ∀ m : Fin N → Fin M, (∑ i : Fin N, ((m i).1 - i.1)) < K := fun m => by
      have hle : ∑ i : Fin N, ((m i).1 - i.1) ≤ ∑ _i : Fin N, M :=
        Finset.sum_le_sum fun i _ => by omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      dsimp only [K]; omega
    have hgroup : (∑ m ∈ Finset.univ.filter (fun m : Fin N → Fin M => StrictMono m),
        ((besselGramMat N M β).submatrix id m).det ^ 2) ≤
        ∑ k ∈ Finset.range K,
          ((β / 2) ^ (2 * k) / ((k.factorial : ℕ) : ℝ) ^ 2) *
            ((∑ m : Fin N → Fin (max M (N + k + 2)),
              chamberPaths N k (fun i => (m i).1) ^ 2 : ℕ) : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin N → Fin M => ∑ i : Fin N, ((m i).1 - i.1))
        (fun m _ => Finset.mem_range.mpr (hdeg_lt m))]
      refine Finset.sum_le_sum fun k _ => ?_
      have hrew : ∀ m ∈ (Finset.univ.filter (fun m : Fin N → Fin M => StrictMono m)).filter
          (fun m => (∑ i : Fin N, ((m i).1 - i.1)) = k),
          ((besselGramMat N M β).submatrix id m).det ^ 2 =
          ((β / 2) ^ (2 * k) / ((k.factorial : ℕ) : ℝ) ^ 2) *
            ((chamberPaths N k (fun i => (m i).1) ^ 2 : ℕ) : ℝ) := by
        intro m hm
        have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hdeg := (Finset.mem_filter.mp hm).2
        rw [det_besselGram_submatrix β hm1, hdeg, mul_pow, ← pow_mul, mul_comm k 2, div_pow]
        push_cast; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      have hcoef : 0 ≤ (β / 2) ^ (2 * k) / ((k.factorial : ℕ) : ℝ) ^ 2 := by
        rw [pow_mul]; positivity
      refine mul_le_mul_of_nonneg_left ?_ hcoef
      norm_cast
      let emb : (Fin N → Fin M) → (Fin N → Fin (max M (N + k + 2))) :=
        fun m i => ⟨(m i).1, lt_of_lt_of_le (m i).isLt (le_max_left _ _)⟩
      have hinj : Function.Injective emb := fun a b h =>
        funext fun i => Fin.ext (show (a i).1 = (b i).1 from
          congrArg (Fin.val : Fin (max M (N + k + 2)) → ℕ) (congrFun h i))
      calc
        ∑ m ∈ (Finset.univ.filter (fun m : Fin N → Fin M => StrictMono m)).filter
            (fun m => (∑ i : Fin N, ((m i).1 - i.1)) = k), chamberPaths N k (fun i => (m i).1) ^ 2
            ≤ ∑ m : Fin N → Fin M, chamberPaths N k (fun i => (m i).1) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ m ∈ Finset.univ.image emb, chamberPaths N k (fun i => (m i).1) ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        _ ≤ ∑ m : Fin N → Fin (max M (N + k + 2)), chamberPaths N k (fun i => (m i).1) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hterm_le : ∀ k ∈ Finset.range K,
        ((β / 2) ^ (2 * k) / ((k.factorial : ℕ) : ℝ) ^ 2) *
          ((∑ m : Fin N → Fin (max M (N + k + 2)),
            chamberPaths N k (fun i => (m i).1) ^ 2 : ℕ) : ℝ) ≤
        (β ^ 2 / 4) ^ k / (k.factorial : ℝ) -
          if k = N + 1 then (β / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℕ) : ℝ) ^ 2 else 0 := by
      intro k _
      have hpow : (β / 2) ^ (2 * k) = (β ^ 2 / 4) ^ k := by rw [pow_mul]; congr 1; ring
      have hfac_ne : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hcoef : 0 ≤ (β / 2) ^ (2 * k) / ((k.factorial : ℕ) : ℝ) ^ 2 := by rw [hpow]; positivity
      have hrhs : (β / 2) ^ (2 * k) / ((k.factorial : ℕ) : ℝ) ^ 2 * ((k.factorial : ℕ) : ℝ) =
          (β ^ 2 / 4) ^ k / (k.factorial : ℝ) := by rw [hpow]; field_simp [hfac_ne]
      by_cases hk : k = N + 1
      · subst hk; simp only [↓reduceIte]
        have hst : ((∑ m : Fin N → Fin (max M (N + (N + 1) + 2)),
            chamberPaths N (N + 1) (fun i => (m i).1) ^ 2 : ℕ) : ℝ) + 1 ≤
            (((N + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast sum_sq_chamberPaths_strict hN (max M (N + (N + 1) + 2))
            (le_trans (by omega) (le_max_right M _))
        have hmul := mul_le_mul_of_nonneg_left hst hcoef
        rw [mul_add, mul_one] at hmul; linarith
      · simp only [hk, ↓reduceIte, sub_zero]
        have hle : ((∑ m : Fin N → Fin (max M (N + k + 2)),
            chamberPaths N k (fun i => (m i).1) ^ 2 : ℕ) : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by
          exact_mod_cast sum_sq_chamberPaths_le hN k (max M (N + k + 2)) (le_max_right M _)
        linarith [mul_le_mul_of_nonneg_left hle hcoef]
    have hsum_le := hgroup.trans (Finset.sum_le_sum hterm_le)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range K) (N + 1),
      if_pos (Finset.mem_range.mpr hK_gt)] at hsum_le
    linarith [Real.sum_le_exp_of_nonneg (show 0 ≤ β ^ 2 / 4 by positivity) K]
  exact le_of_tendsto ((tendsto_det_besselGramMat N β).add tendsto_const_nhds)
    (eventually_atTop.mpr ⟨2 * N + 3, hbound⟩)

/-- All-`N` (`N ≥ 1`) strong-coupling upper bound `Z_{U(N)}(β) ≤ exp (β^2 / 4)`. -/
theorem uNPlaqPartition_le_exp_sq_div_four {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    uNPlaqPartition N β ≤ Real.exp (β ^ 2 / 4) := by
  have hgap : 0 ≤ (β / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℕ) : ℝ) ^ 2 := by rw [pow_mul]; positivity
  linarith [uNPlaqPartition_add_gap_le_exp hN β]

/-- Strict all-`N` (`N ≥ 1`) strong-coupling upper bound `Z_{U(N)}(β) < exp (β^2 / 4)` for `β ≠ 0`. -/
theorem uNPlaqPartition_lt_exp_sq_div_four {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0) :
    uNPlaqPartition N β < Real.exp (β ^ 2 / 4) := by
  have hsq : 0 < (β / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hβ two_ne_zero)
  have hgap : 0 < (β / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℕ) : ℝ) ^ 2 := by rw [pow_mul]; positivity
  linarith [uNPlaqPartition_add_gap_le_exp hN β]

/-- Strict finite-`N` free-energy upper bound at 't Hooft coupling `β = 2 N / λ` (`λ > 0`):
    `(1 / N^2) * log Z_{U(N)}(2 N / λ) < 1 / λ^2`. -/
theorem uNPlaqPartition_strong_free_energy_lt {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) < 1 / lam ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) < (2 * (N : ℝ) / lam) ^ 2 / 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (uNPlaqPartition_pos N _)
      (uNPlaqPartition_lt_exp_sq_div_four hN (by positivity : 2 * (N : ℝ) / lam ≠ 0))
  have halg : (1 / (N : ℝ) ^ 2) * ((2 * (N : ℝ) / lam) ^ 2 / 4) = 1 / lam ^ 2 := by
    field_simp [hNpos.ne', hlam.ne']; ring
  rw [← halg]; exact mul_lt_mul_of_pos_left hlog (by positivity)

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
