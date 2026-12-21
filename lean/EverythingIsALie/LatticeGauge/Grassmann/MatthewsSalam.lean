/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Grassmann.BerezinIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matthews–Salam Determinant Theorem and All-`k` Fermionic Wick's Theorem

Builds on `GrassmannBerezinIntegral.lean` to formalize paired complex Grassmann variables
`(ψ̄_i, ψ_i)` inside `Grassmann (2 * n)` and prove:

1. **Paired complex fermions:** `psiBar i := gen ⟨2 * i, _⟩`, `psi i := gen ⟨2 * i + 1, _⟩`,
   the ordered-pair top-form identity `finProd (fun i => psiBar i * psi i) = monomial univ`,
   and the even quadratic action `fermionAction M := ∑ i, ∑ j, M i j • (psiBar i * psi j)`.
2. **Matthews–Salam Determinant Theorem (`berezinInt_exp_fermionAction`):**
   `berezinInt (gExp (fermionAction M)) = M.det` and
   `berezinInt (gExp (-fermionAction M)) = (-1) ^ n * M.det` for every `M : Matrix (Fin n) (Fin n) ℂ`.
3. **Weinstein–Aronszajn identity (`det_one_add_mul_comm`) & All-`k` Fermionic Wick's Theorem:**
   For every invertible `M : Matrix (Fin n) (Fin n) ℂ` (`M.det ≠ 0`) and any `I J : Fin k → Fin n`,
   `berezinInt (finProd (fun r => psi (I r) * psiBar (J r)) * gExp (-fermionAction M)) /
     berezinInt (gExp (-fermionAction M)) = (Matrix.of fun r s => M⁻¹ (I r) (J s)).det`,
   plus the `k = 1` and `k = 2` propagator corollaries.
-/

namespace EverythingIsALie.LatticeGauge.Grassmann

open scoped BigOperators Matrix

/-! ### 1. Paired complex Grassmann variables and quadratic fermion action -/

/-- Index `2 * i` in `Fin (2 * n)` assigned to the conjugate generator `ψ̄_i`. -/
def psiBarIdx {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.1, by omega⟩

/-- Index `2 * i + 1` in `Fin (2 * n)` assigned to the generator `ψ_i`. -/
def psiIdx {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.1 + 1, by omega⟩

/-- Conjugate Grassmann generator `ψ̄_i := θ_{2i}` in `Grassmann (2 * n)`. -/
def psiBar {n : ℕ} (i : Fin n) : Grassmann (2 * n) := gen (psiBarIdx i)

/-- Grassmann generator `ψ_i := θ_{2i+1}` in `Grassmann (2 * n)`. -/
def psi {n : ℕ} (i : Fin n) : Grassmann (2 * n) := gen (psiIdx i)

/-- Quadratic fermion action `∑_{i, j} M_{ij} ψ̄_i ψ_j` in `Grassmann (2 * n)`. -/
def fermionAction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Grassmann (2 * n) :=
  ∑ i : Fin n, ∑ j : Fin n, M i j • (psiBar i * psi j)

section PairedFermions

variable {n : ℕ}

@[simp] theorem psiBar_mul_self (i : Fin n) : psiBar i * psiBar i = 0 := gen_mul_self _
@[simp] theorem psi_mul_self (i : Fin n) : psi i * psi i = 0 := gen_mul_self _
theorem psi_mul_comm (i j : Fin n) : psi i * psi j = -(psi j * psi i) := gen_mul_comm _ _

theorem isOdd_psiBar (i : Fin n) : IsOdd (psiBar i) := isOdd_gen _
theorem isOdd_psi (i : Fin n) : IsOdd (psi i) := isOdd_gen _
theorem isEven_psiBar_mul_psi (i j : Fin n) : IsEven (psiBar i * psi j) := isEven_gen_mul_gen _ _
theorem isEven_psi_mul_psiBar (i j : Fin n) : IsEven (psi i * psiBar j) := isEven_gen_mul_gen _ _

theorem psiBar_mul_psi_empty (i j : Fin n) : (psiBar i * psi j) ∅ = 0 :=
  mul_apply_empty (gen_apply_empty _)

theorem psi_mul_psiBar_empty (i j : Fin n) : (psi i * psiBar j) ∅ = 0 :=
  mul_apply_empty (gen_apply_empty _)

theorem psi_mul_psiBar_eq_neg (i j : Fin n) : psi i * psiBar j = -(psiBar j * psi i) :=
  gen_mul_comm _ _

theorem isEven_fermionAction (M : Matrix (Fin n) (Fin n) ℂ) : IsEven (fermionAction M) :=
  IsEven.sum fun i _ => IsEven.sum fun j _ => (isEven_psiBar_mul_psi i j).smul _

theorem fermionAction_apply_empty (M : Matrix (Fin n) (Fin n) ℂ) : fermionAction M ∅ = 0 := by
  simp [fermionAction, psiBar_mul_psi_empty]

theorem fermionAction_add (M N : Matrix (Fin n) (Fin n) ℂ) :
    fermionAction (M + N) = fermionAction M + fermionAction N := by
  simp only [fermionAction, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem fermionAction_neg (M : Matrix (Fin n) (Fin n) ℂ) :
    fermionAction (-M) = -fermionAction M := by
  simp only [fermionAction, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem fermionAction_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    fermionAction (c • M) = c • fermionAction M := by
  simp only [fermionAction, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem flatMap_finRange_pair :
    ∀ k : ℕ, (List.finRange k).flatMap (fun i => [psiBarIdx i, psiIdx i]) = List.finRange (2 * k)
  | 0 => rfl
  | k + 1 => by
    have hrhs : List.finRange (2 * (k + 1)) =
        ⟨0, by omega⟩ :: ⟨1, by omega⟩ ::
          (List.finRange (2 * k)).map
            (fun j : Fin (2 * k) => (⟨j.1 + 2, by omega⟩ : Fin (2 * (k + 1)))) := by
      have h1 : List.finRange (2 * (k + 1)) =
          0 :: (List.finRange (2 * k + 1)).map Fin.succ := by
        simpa [Nat.mul_succ] using (List.finRange_succ (n := 2 * k + 1))
      have h2 : List.finRange (2 * k + 1) =
          0 :: (List.finRange (2 * k)).map Fin.succ := List.finRange_succ (n := 2 * k)
      rw [h1, h2, List.map_cons, List.map_map]
      rfl
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, hrhs]
    simp only [List.cons_append, List.nil_append]
    refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl ?_)
    rw [← flatMap_finRange_pair k, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    simp only [List.map_cons, List.map_nil]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
    · ext; simp [psiBarIdx]; omega
    · ext; simp [psiIdx]; omega

/-- The ordered product of all pairs `ψ̄_i * ψ_i` equals `monomial univ` with sign `+1`. -/
theorem finProd_psiBar_mul_psi :
    finProd (fun i : Fin n => psiBar i * psi i) = monomial Finset.univ := by
  have hflat : ((List.finRange n).map (fun i => psiBar i * psi i)).prod =
      (((List.finRange n).flatMap (fun i => [psiBarIdx i, psiIdx i])).map gen).prod := by
    have haux : ∀ (L : List (Fin n)),
        (L.map (fun i => psiBar i * psi i)).prod =
          ((L.flatMap (fun i => [psiBarIdx i, psiIdx i])).map gen).prod := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
          List.prod_append]
        simp [psiBar, psi, mul_assoc]
    exact haux (List.finRange n)
  rw [finProd, hflat, flatMap_finRange_pair, ← finProd, finProd_gen]

/-! ### 2. Matthews–Salam Determinant Theorem -/

/-- **Matthews–Salam Determinant Theorem:**
`∫ exp(ψ̄ M ψ) dψ̄ dψ = det M` for every `n × n` complex matrix `M`. -/
theorem berezinInt_exp_fermionAction (M : Matrix (Fin n) (Fin n) ℂ) :
    berezinInt (gExp (fermionAction M)) = M.det := by
  let y : Fin n → Grassmann (2 * n) := fun i => ∑ j : Fin n, M i j • psi j
  let P : Fin n → Grassmann (2 * n) := fun i => psiBar i * y i
  have hy_odd : ∀ i, IsOdd (y i) := fun i => IsOdd.sum fun j _ => (isOdd_psi j).smul _
  have hP_even : ∀ i, IsEven (P i) := fun i => (isOdd_psiBar i).mul_isOdd_isEven (hy_odd i)
  have hP_empty : ∀ i, P i ∅ = 0 := fun i => mul_apply_empty (gen_apply_empty _)
  have hP_sq : ∀ i, P i * P i = 0 := fun i => by
    dsimp only [P]
    calc
      (psiBar i * y i) * (psiBar i * y i)
          = psiBar i * ((y i * psiBar i) * y i) := by simp [mul_assoc]
      _ = psiBar i * ((-(psiBar i * y i)) * y i) := by
            rw [(hy_odd i).mul_comm_neg (isOdd_psiBar i)]
      _ = 0 := by
            rw [neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, psiBar_mul_self, zero_mul, zero_mul,
              neg_zero]
  have hact : fermionAction M = ∑ i : Fin n, P i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, y, Finset.mul_sum, mul_smul_comm]
  rw [hact, gExp_sum_even P (fun i => ⟨hP_even i, hP_empty i⟩)]
  have hexp : finProd (fun i : Fin n => gExp (P i)) = finProd (fun i : Fin n => 1 + P i) := by
    congr 1; funext i; exact gExp_of_sq_zero (hP_sq i)
  rw [hexp, finProd_one_add, map_sum]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · have hsort : ((Finset.univ : Finset (Fin n)).sort (· ≤ ·)) = List.finRange n := by
      have hp : (List.finRange n).Pairwise (· ≤ ·) := (List.pairwise_lt_finRange n).imp le_of_lt
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Finset.univ.pairwise_sort (· ≤ ·)) hp
        ((List.perm_ext_iff_of_nodup (Finset.univ.sort_nodup (· ≤ ·)) (List.nodup_finRange n)).mpr
          fun x => by simp)
    rw [hsort, ← finProd]
    have hP_prod : finProd P = M.det • monomial Finset.univ := by
      rw [finProd_mul_interleave n psiBar y isOdd_psiBar hy_odd]
      let embPsi : Grassmann n →ₐ[ℂ] Grassmann (2 * n) :=
        evalOdd psi psi_mul_self psi_mul_comm
      have hy_prod : finProd y = M.det • finProd psi := by
        have h1 : finProd y = embPsi (finProd fun i : Fin n => ∑ j : Fin n, M i j • gen j) := by
          have hmap : ∀ L : List (Fin n),
              (L.map y).prod = embPsi ((L.map fun i => ∑ j : Fin n, M i j • gen j).prod) := by
            intro L
            induction L with
            | nil => simp
            | cons a t ih =>
              simp only [List.map_cons, List.prod_cons, map_mul, ih]
              congr 1
              simp [y, embPsi, map_sum, map_smul, evalOdd_gen]
          exact hmap (List.finRange n)
        rw [h1, finProd_linear_gen, map_smul]
        dsimp only [embPsi]
        rw [evalOdd_monomial_univ]
      rw [hy_prod, mul_smul_comm, smul_smul,
        mul_comm ((-1 : ℂ) ^ (n * (n - 1) / 2)) M.det, ← smul_smul,
        ← finProd_mul_interleave n psiBar psi isOdd_psiBar isOdd_psi, finProd_psiBar_mul_psi]
    rw [hP_prod, map_smul, berezinInt_monomial_univ, smul_eq_mul, mul_one]
  · intro S _ hS
    have hP_deg : ∀ i, HasMaxDeg 2 (P i) := fun i =>
      (hasMaxDeg_gen _).mul (HasMaxDeg.sum fun j _ => (hasMaxDeg_gen _).smul _)
    have hmd : HasMaxDeg (S.card * 2) (((S.sort (· ≤ ·)).map P).prod) := by
      have h1 := hasMaxDeg_list_prod ((S.sort (· ≤ ·)).map P) fun x hx => by
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        exact hP_deg i
      simpa using h1
    have hlt : S.card * 2 < 2 * n := by
      have hcard : S.card < n := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
      omega
    exact berezinInt_eq_zero_of_hasMaxDeg hmd hlt
  · intro h; simp at h

theorem berezinInt_exp_neg_fermionAction (M : Matrix (Fin n) (Fin n) ℂ) :
    berezinInt (gExp (-fermionAction M)) = (-1 : ℂ) ^ n * M.det := by
  rw [← fermionAction_neg, berezinInt_exp_fermionAction, Matrix.det_neg, Fintype.card_fin]

/-! ### 3. All-`k` Fermionic Wick's Theorem -/

/-- **Weinstein–Aronszajn (Sylvester) determinant identity:**
`det(1 + A * B) = det(1 + B * A)` for rectangular complex matrices. -/
theorem det_one_add_mul_comm {k : ℕ}
    (A : Matrix (Fin n) (Fin k) ℂ) (B : Matrix (Fin k) (Fin n) ℂ) :
    (1 + A * B).det = (1 + B * A).det := by
  have hL : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) A 0 1 *
      Matrix.fromBlocks 1 (-A) B 1) =
      Matrix.fromBlocks (1 + A * B) 0 B 1 := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hR : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (-A) B 1 *
      Matrix.fromBlocks 1 A 0 1) =
      Matrix.fromBlocks 1 0 B (1 + B * A) := by
    rw [Matrix.fromBlocks_multiply]; simp [add_comm]
  have h1 : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) A 0 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hdL : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (-A) B 1).det =
      (1 + A * B).det := by
    have := congr_arg Matrix.det hL
    rw [Matrix.det_mul, h1, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at this
    exact this
  have hdR : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (-A) B 1).det =
      (1 + B * A).det := by
    have := congr_arg Matrix.det hR
    rw [Matrix.det_mul, h1, mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at this
    exact this
  rw [← hdL, hdR]

/-- Row-multilinearity expansion of a determinant over a subset `T` of perturbed rows. -/
private theorem det_row_add_ite {k : ℕ} (F₁ : Fin k → Fin k → ℂ) :
    ∀ (T : Finset (Fin k)) (F₀ : Fin k → Fin k → ℂ),
      (Matrix.of fun r : Fin k => if r ∈ T then F₀ r + F₁ r else F₀ r).det =
        ∑ S ∈ T.powerset, (Matrix.of fun r : Fin k => if r ∈ S then F₁ r else F₀ r).det := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro F₀; simp
  | insert a T ha ih =>
    intro F₀
    let Mbase : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.of fun r => if r ∈ T then F₀ r + F₁ r else F₀ r
    have hupd : (Matrix.of fun r : Fin k => if r ∈ insert a T then F₀ r + F₁ r else F₀ r) =
        Mbase.updateRow a (F₀ a + F₁ a) := by
      ext r s
      by_cases hra : r = a
      · subst hra; simp
      · simp [Mbase, hra]
    have hupd0 : Mbase.updateRow a (F₀ a) = Mbase := by
      ext r s
      by_cases hra : r = a
      · subst hra; simp [Mbase, ha]
      · simp [Mbase, hra]
    rw [hupd, Matrix.det_updateRow_add, hupd0, ih F₀]
    let F₀' : Fin k → Fin k → ℂ := Function.update F₀ a (F₁ a)
    have hEq : Mbase.updateRow a (F₁ a) =
        Matrix.of fun r => if r ∈ T then F₀' r + F₁ r else F₀' r := by
      ext r s
      by_cases hra : r = a
      · subst hra; simp [F₀', ha]
      · simp [Mbase, F₀', hra]
    have hupd1 : (Mbase.updateRow a (F₁ a)).det =
        ∑ S ∈ T.powerset,
          (Matrix.of fun r : Fin k => if r ∈ insert a S then F₁ r else F₀ r).det := by
      rw [hEq, ih F₀']
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1; ext r s
      by_cases hra : r = a
      · subst hra; simp [F₀']
      · simp [F₀', hra]
    rw [hupd1, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      intro S₁ hS₁ S₂ hS₂ hEq'
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have := congr_arg (fun U => U.erase a) hEq'
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      rcases Finset.mem_image.mp hU₂ with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a S))

/-- Boolean-lattice Möbius uniqueness: functions with identical subset sums are equal. -/
private theorem eq_of_sum_powerset_eq {k : ℕ} {c₁ c₂ : Finset (Fin k) → ℂ}
    (h : ∀ T : Finset (Fin k), ∑ S ∈ T.powerset, c₁ S = ∑ S ∈ T.powerset, c₂ S) :
    ∀ T : Finset (Fin k), c₁ T = c₂ T := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    have hT := h T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T),
      ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T)] at hT
    have hrest : ∑ S ∈ T.powerset.erase T, c₁ S = ∑ S ∈ T.powerset.erase T, c₂ S := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rcases Finset.mem_erase.mp hS with ⟨hne, hmem⟩
      exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hmem, hne⟩)
    rw [hrest] at hT
    exact add_right_cancel hT

/-- **Unnormalized All-`k` Fermionic Wick's Theorem:**
`∫ (∏_{r < k} ψ_{I r} ψ̄_{J r}) exp(-ψ̄ M ψ) = (-1)^n det(M) det[(M⁻¹)_{I r, J s}]`. -/
theorem berezinInt_wick_unnormalized {k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0)
    (I J : Fin k → Fin n) :
    berezinInt (finProd (fun r : Fin k => psi (I r) * psiBar (J r)) * gExp (-fermionAction M)) =
      (-1 : ℂ) ^ n * M.det * (Matrix.of fun r s : Fin k => M⁻¹ (I r) (J s)).det := by
  let X : Fin k → Grassmann (2 * n) := fun r => psi (I r) * psiBar (J r)
  let G : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r s => M⁻¹ (I r) (J s)
  let F₀ : Fin k → Fin k → ℂ := fun r s => (1 : Matrix (Fin k) (Fin k) ℂ) r s
  let F₁ : Fin k → Fin k → ℂ := fun r s => G r s
  let c₁ : Finset (Fin k) → ℂ := fun S =>
    berezinInt (((S.sort (· ≤ ·)).map X).prod * gExp (-fermionAction M))
  let c₂ : Finset (Fin k) → ℂ := fun S =>
    (-1 : ℂ) ^ n * M.det * (Matrix.of fun r : Fin k => if r ∈ S then F₁ r else F₀ r).det
  have hpowerset : ∀ T : Finset (Fin k), ∑ S ∈ T.powerset, c₁ S = ∑ S ∈ T.powerset, c₂ S := by
    intro T
    let E : Fin k → Matrix (Fin n) (Fin n) ℂ := fun r =>
      Matrix.of fun a b => if a = J r ∧ b = I r then 1 else 0
    let M_T : Matrix (Fin n) (Fin n) ℂ := M + ∑ r ∈ T, E r
    have hE_act : ∀ r : Fin k, -fermionAction (E r) = X r := fun r => by
      have h1 : fermionAction (E r) = psiBar (J r) * psi (I r) := by
        unfold fermionAction
        rw [Finset.sum_eq_single (J r)]
        · rw [Finset.sum_eq_single (I r)]
          · simp [E]
          · intro b _ hb; simp [E, hb]
          · intro h; simp at h
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [E, ha]
        · intro h; simp at h
      rw [h1]
      exact (psi_mul_psiBar_eq_neg (I r) (J r)).symm
    have hMT_act : -fermionAction M_T =
        (∑ r : Fin k, if r ∈ T then X r else 0) + (-fermionAction M) := by
      have hsum : fermionAction (∑ r ∈ T, E r) = ∑ r ∈ T, fermionAction (E r) := by
        induction T using Finset.induction_on with
        | empty => simp [fermionAction]
        | insert a s ha ih => simp [Finset.sum_insert ha, fermionAction_add, ih]
      rw [fermionAction_add, hsum, neg_add, add_comm, ← Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun r _ => hE_act r
    have hX_sq : ∀ r : Fin k, X r * X r = 0 := fun r => by
      dsimp only [X]
      calc
        (psi (I r) * psiBar (J r)) * (psi (I r) * psiBar (J r))
            = psi (I r) * ((psiBar (J r) * psi (I r)) * psiBar (J r)) := by simp [mul_assoc]
        _ = psi (I r) * ((-(psi (I r) * psiBar (J r))) * psiBar (J r)) := by
              rw [(isOdd_psiBar _).mul_comm_neg (isOdd_psi _)]
        _ = -((psi (I r) * psi (I r)) * (psiBar (J r) * psiBar (J r))) := by simp [mul_assoc]
        _ = 0 := by rw [psi_mul_self, zero_mul, neg_zero]
    have hX_even : ∀ r : Fin k, IsEven (if r ∈ T then X r else 0) ∧
        (if r ∈ T then X r else 0) ∅ = 0 := fun r => by
      split_ifs
      · exact ⟨isEven_psi_mul_psiBar _ _, psi_mul_psiBar_empty _ _⟩
      · exact ⟨isEven_zero, rfl⟩
    have hsum_even : IsEven (∑ r : Fin k, if r ∈ T then X r else 0) :=
      IsEven.sum fun r _ => (hX_even r).1
    have hsum_empty : (∑ r : Fin k, if r ∈ T then X r else 0) ∅ = 0 := by
      rw [sum_apply]
      exact Finset.sum_eq_zero fun r _ => (hX_even r).2
    have hLHS : berezinInt (gExp (-fermionAction M_T)) = ∑ S ∈ T.powerset, c₁ S := by
      rw [hMT_act, gExp_add hsum_empty (by simp [fermionAction_apply_empty]) (hsum_even.mul_comm _),
        gExp_sum_even _ hX_even]
      have hprod : finProd (fun r : Fin k => gExp (if r ∈ T then X r else 0)) =
          finProd (fun r : Fin k => if r ∈ T then 1 + X r else 1) := by
        congr 1; funext r
        split_ifs
        · exact gExp_of_sq_zero (hX_sq r)
        · exact gExp_zero
      rw [hprod, finProd_one_add_ite, Finset.sum_mul, map_sum]
    have hRHS : berezinInt (gExp (-fermionAction M_T)) = ∑ S ∈ T.powerset, c₂ S := by
      rw [berezinInt_exp_neg_fermionAction]
      let A : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun a r => M⁻¹ a (J r)
      let B : Matrix (Fin k) (Fin n) ℂ := Matrix.of fun r b => if r ∈ T ∧ b = I r then 1 else 0
      have hAB : M⁻¹ * (∑ r ∈ T, E r) = A * B := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.sum_apply, A, B, E, Matrix.of_apply]
        calc
          ∑ x : Fin n, M⁻¹ a x * ∑ r ∈ T, (if x = J r ∧ b = I r then (1 : ℂ) else 0)
              = ∑ r ∈ T, ∑ x : Fin n,
                  M⁻¹ a x * (if x = J r ∧ b = I r then (1 : ℂ) else 0) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          _ = ∑ r ∈ T, (if b = I r then M⁻¹ a (J r) else 0) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_eq_single (J r)]
                · by_cases hb : b = I r <;> simp [hb]
                · intro x _ hx; simp [hx]
                · intro h; simp at h
          _ = ∑ r : Fin k, M⁻¹ a (J r) * (if r ∈ T ∧ b = I r then 1 else 0) := by
                symm
                trans ∑ r ∈ T, M⁻¹ a (J r) * (if r ∈ T ∧ b = I r then 1 else 0)
                · symm
                  refine Finset.sum_subset (Finset.subset_univ T) fun r _ hr => by simp [hr]
                · refine Finset.sum_congr rfl fun r hr => by
                    by_cases hb : b = I r <;> simp [hr, hb]
      have hBA : (1 + B * A : Matrix (Fin k) (Fin k) ℂ) =
          Matrix.of fun r : Fin k => if r ∈ T then F₀ r + F₁ r else F₀ r := by
        ext r s
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, A, B, F₀, F₁, G]
        have hsum : (∑ x : Fin n, (if r ∈ T ∧ x = I r then (1 : ℂ) else 0) * M⁻¹ x (J s)) =
            if r ∈ T then M⁻¹ (I r) (J s) else 0 := by
          rw [Finset.sum_eq_single (I r)]
          · by_cases hr : r ∈ T <;> simp [hr]
          · intro x _ hx; simp [hx]
          · intro h; simp at h
        rw [hsum]
        by_cases hr : r ∈ T <;> simp [hr]
      have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
      have hfact : M_T = M * (1 + A * B) := by
        rw [mul_add, mul_one, ← hAB, ← Matrix.mul_assoc, hM_inv, one_mul]
      rw [hfact, Matrix.det_mul, det_one_add_mul_comm, hBA, det_row_add_ite F₁ T F₀,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by simp [c₂, mul_assoc]
    rw [← hLHS, hRHS]
  have huniv := eq_of_sum_powerset_eq hpowerset Finset.univ
  have hsort : ((Finset.univ : Finset (Fin k)).sort (· ≤ ·)) = List.finRange k := by
    have hp : (List.finRange k).Pairwise (· ≤ ·) := (List.pairwise_lt_finRange k).imp le_of_lt
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.univ.pairwise_sort (· ≤ ·)) hp
      ((List.perm_ext_iff_of_nodup (Finset.univ.sort_nodup (· ≤ ·)) (List.nodup_finRange k)).mpr
        fun x => by simp)
  have hG : (Matrix.of fun r : Fin k => if r ∈ (Finset.univ : Finset (Fin k)) then F₁ r
      else F₀ r) = G := by
    ext r s; simp [F₁]
  dsimp only [c₁, c₂] at huniv
  rw [hsort, hG] at huniv
  exact huniv

/-- **All-`k` Fermionic Wick's Theorem:**
Normalized `2k`-point fermionic expectation equals the `k × k` determinant of `M⁻¹`. -/
theorem fermionicExpect_wick {k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0)
    (I J : Fin k → Fin n) :
    berezinInt (finProd (fun r : Fin k => psi (I r) * psiBar (J r)) * gExp (-fermionAction M)) /
        berezinInt (gExp (-fermionAction M)) =
      (Matrix.of fun r s : Fin k => M⁻¹ (I r) (J s)).det := by
  rw [berezinInt_wick_unnormalized M hM I J, berezinInt_exp_neg_fermionAction]
  have hdenom : (-1 : ℂ) ^ n * M.det ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hM
  exact mul_div_cancel_left₀ _ hdenom

/-- Single-propagator Wick identity (`k = 1`, `-fermionAction M`). -/
theorem berezinInt_wick_one (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) (a b : Fin n) :
    berezinInt (psi a * psiBar b * gExp (-fermionAction M)) = (-1 : ℂ) ^ n * M.det * M⁻¹ a b := by
  have h := berezinInt_wick_unnormalized (k := 1) M hM ![a] ![b]
  have hp : finProd (fun r : Fin 1 => psi (![a] r) * psiBar (![b] r)) = psi a * psiBar b := by
    simp [finProd]
  rw [hp, Matrix.det_fin_one] at h
  simpa using h

/-- Single-propagator normalized Wick expectation: `⟨ψ_a ψ̄_b⟩ = (M⁻¹)_{a b}`. -/
theorem fermionicExpect_wick_one (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) (a b : Fin n) :
    berezinInt (psi a * psiBar b * gExp (-fermionAction M)) /
        berezinInt (gExp (-fermionAction M)) = M⁻¹ a b := by
  have h := fermionicExpect_wick (k := 1) M hM ![a] ![b]
  have hp : finProd (fun r : Fin 1 => psi (![a] r) * psiBar (![b] r)) = psi a * psiBar b := by
    simp [finProd]
  rw [hp, Matrix.det_fin_one] at h
  simpa using h

/-- Single-propagator identity for `+fermionAction M`: `∫ ψ_a ψ̄_b exp(ψ̄ M ψ) = -det(M) (M⁻¹)_{ab}`. -/
theorem berezinInt_wick_one_pos (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) (a b : Fin n) :
    berezinInt (psi a * psiBar b * gExp (fermionAction M)) = -(M.det * M⁻¹ a b) := by
  have hneg : (-M).det ≠ 0 := by
    rw [Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hM
  have hinv_neg : (-M)⁻¹ = -M⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
  have h := berezinInt_wick_one (-M) hneg a b
  rw [fermionAction_neg, neg_neg, Matrix.det_neg, Fintype.card_fin, hinv_neg] at h
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    berezinInt (psi a * psiBar b * gExp (fermionAction M))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (-(M.det * M⁻¹ a b)) := by
          rw [h, Matrix.neg_apply]; ring
    _ = -(M.det * M⁻¹ a b) := by rw [hsq, one_mul]

/-- Two-propagator (`k = 2`) fermionic Wick's theorem with exact antisymmetrization. -/
theorem fermionicExpect_wick_two (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0)
    (a₁ a₂ b₁ b₂ : Fin n) :
    berezinInt ((psi a₁ * psiBar b₁) * (psi a₂ * psiBar b₂) * gExp (-fermionAction M)) /
        berezinInt (gExp (-fermionAction M)) =
      M⁻¹ a₁ b₁ * M⁻¹ a₂ b₂ - M⁻¹ a₁ b₂ * M⁻¹ a₂ b₁ := by
  have h := fermionicExpect_wick (k := 2) M hM ![a₁, a₂] ![b₁, b₂]
  have hp : finProd (fun r : Fin 2 => psi (![a₁, a₂] r) * psiBar (![b₁, b₂] r)) =
      (psi a₁ * psiBar b₁) * (psi a₂ * psiBar b₂) := by
    rw [finProd, show List.finRange 2 = [0, 1] by decide]
    simp
  rw [hp, Matrix.det_fin_two] at h
  simpa using h

end PairedFermions

end EverythingIsALie.LatticeGauge.Grassmann
