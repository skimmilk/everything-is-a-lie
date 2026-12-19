/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.BigOperators

/-!
# Frobenius Symmetric-Group Dimensions, Vandermonde Branching Identity, and Zero-Padding Invariance

Establishes the exact Frobenius formula for symmetric-group irreducible dimensions `symRepDim`:

1. **Zero-padding `padPart`:**
   embeds any antitone tuple `lam : Fin n → ℕ` into `Fin N → ℕ` while preserving antitone order,
   box sums, and sums/products of functions vanishing at zero.
2. **Exact Vandermonde branching identity (`vandermondeQ_branching`):**
   proved via Lagrange interpolation (`Lagrange.coeff_eq_sum`), showing
   `∑ k, x_k * Δ(x - e_k) = (∑ k, x_k - N(N - 1)/2) * Δ(x)` for every injective `x : Fin N → ℚ`.
3. **Exact Frobenius divisibility, positivity, and padding invariance (`symRepDim : ℕ`):**
   for every `Antitone lam : Fin N → ℕ` with shifted row lengths `h_i = lam_i + N - 1 - i`,
   proves `∏_i h_i! ∣ (∑_i lam_i)! * ∏_{i < j} (h_i - h_j)`, `0 < symRepDim lam`,
   `(symRepDim lam : ℚ) = symRepDimRat N lam`, and `symRepDim (padPart N lam) = symRepDim lam`.
-/

namespace EverythingIsALie.Bridge.YangMills2DGrossTaylor

open scoped BigOperators Polynomial

noncomputable section

/-! ### 1. Zero-Padding Helpers -/

/-- Zero-pad a tuple `lam : Fin n → ℕ` to length `N`. -/
def padPart {n : ℕ} (N : ℕ) (lam : Fin n → ℕ) : Fin N → ℕ :=
  fun i => if hi : i.1 < n then lam ⟨i.1, hi⟩ else 0

lemma padPart_antitone {n N : ℕ} {lam : Fin n → ℕ} (hanti : Antitone lam) :
    Antitone (padPart N lam) := fun i j hij => by
  unfold padPart; have hle : i.1 ≤ j.1 := Fin.le_def.mp hij
  split_ifs with hj hi hi
  · exact hanti (Fin.le_def.mpr hle)
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma sum_padPart_of_zero {α : Type*} [AddCommMonoid α] {n N : ℕ} (h : n ≤ N)
    (lam : Fin n → ℕ) (f : ℕ → ℕ → α) (hf0 : ∀ i, f i 0 = 0) :
    ∑ i : Fin N, f i.1 (padPart N lam i) = ∑ i : Fin n, f i.1 (lam i) := by
  have hfilt : ∑ i : Fin N, f i.1 (padPart N lam i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n), f i.1 (padPart N lam i) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by
      unfold padPart; split_ifs with hi <;> [rfl; exact hf0 i.1]
  rw [hfilt]
  refine Finset.sum_bij (fun (i : Fin N) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := n)) heq))
    (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun i hi => by simp [padPart, (Finset.mem_filter.mp hi).2])

lemma prod_padPart_of_one {α : Type*} [CommMonoid α] {n N : ℕ} (h : n ≤ N)
    (lam : Fin n → ℕ) (f : ℕ → ℕ → α) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i : Fin N, f i.1 (padPart N lam i) = ∏ i : Fin n, f i.1 (lam i) := by
  have hfilt : ∏ i : Fin N, f i.1 (padPart N lam i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n), f i.1 (padPart N lam i) := by
    rw [Finset.prod_filter]; exact Finset.prod_congr rfl fun i _ => by
      unfold padPart; split_ifs with hi <;> [rfl; exact hf0 i.1]
  rw [hfilt]
  refine Finset.prod_bij (fun (i : Fin N) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := n)) heq))
    (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun i hi => by simp [padPart, (Finset.mem_filter.mp hi).2])

lemma sum_padPart {n N : ℕ} (h : n ≤ N) (lam : Fin n → ℕ) :
    ∑ i : Fin N, padPart N lam i = ∑ i : Fin n, lam i :=
  sum_padPart_of_zero h lam (fun _ x => x) (fun _ => rfl)

/-! ### 2. Exact Vandermonde Branching Identity via Lagrange Interpolation -/

private lemma coeff_X_sub_one_pow_of_lt {d k : ℕ} (h : d < k) :
    ((Polynomial.X - 1 : ℚ[X]) ^ d).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by
    calc ((Polynomial.X - 1 : ℚ[X]) ^ d).natDegree
        ≤ d * (Polynomial.X - 1 : ℚ[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d * 1 := Nat.mul_le_mul_left d
          (le_trans (Polynomial.natDegree_sub_le _ _) (by simp))
      _ = d := mul_one d) h)

private lemma coeff_X_sub_one_pow_self (d : ℕ) : ((Polynomial.X - 1 : ℚ[X]) ^ d).coeff d = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X, ih,
      coeff_X_sub_one_pow_of_lt (Nat.lt_succ_self d), sub_zero]

private lemma coeff_X_sub_one_pow_pred (d : ℕ) :
    ((Polynomial.X - 1 : ℚ[X]) ^ (d + 1)).coeff d = -((d + 1 : ℕ) : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X, ih,
      coeff_X_sub_one_pow_self]; push_cast; ring

private lemma coeff_X_sub_one_pow_pred2 (d : ℕ) :
    ((Polynomial.X - 1 : ℚ[X]) ^ (d + 2)).coeff d = ((d + 2 : ℕ) * (d + 1 : ℕ) : ℚ) / 2 := by
  induction d with
  | zero => rw [show (0 + 2 : ℕ) = 2 from rfl, sq, mul_sub, sub_mul, one_mul, mul_one]; simp
  | succ d ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X, ih,
      coeff_X_sub_one_pow_pred]; push_cast; ring

private lemma nodal_coeff_top {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ) :
    (Lagrange.nodal s x).natDegree = s.card ∧
      (Lagrange.nodal s x).coeff s.card = 1 ∧
      (1 ≤ s.card → (Lagrange.nodal s x).coeff (s.card - 1) = -∑ j ∈ s, x j) := by
  induction s using Finset.induction with
  | empty => simp [Lagrange.nodal]
  | @insert a s ha ih =>
    have hnodal : Lagrange.nodal (insert a s) x =
        (Polynomial.X - Polynomial.C (x a)) * Lagrange.nodal s x := by
      simp [Lagrange.nodal, Finset.prod_insert ha]
    have hdeg : (Lagrange.nodal (insert a s) x).natDegree = (insert a s).card :=
      Lagrange.natDegree_nodal
    have htop : (Lagrange.nodal (insert a s) x).coeff (insert a s).card = 1 := by
      rw [← hdeg]; exact Lagrange.nodal_monic.leadingCoeff
    refine ⟨hdeg, htop, fun _ => ?_⟩
    rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, hnodal, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih.2.1, Finset.sum_insert ha]
    rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
    · have hse := Finset.card_eq_zero.mp hs0; subst hse; simp [Lagrange.nodal]
    · have hX : (Polynomial.X * Lagrange.nodal s x).coeff s.card =
          (Lagrange.nodal s x).coeff (s.card - 1) := by
        cases hc : s.card with | zero => omega | succ m => rw [Polynomial.coeff_X_mul]; rfl
      rw [hX, ih.2.2 hspos]; ring

private lemma comp_X_sub_one_coeff (P : ℚ[X]) (N : ℕ) (hdeg : P.natDegree ≤ N) (k : ℕ) :
    (P.comp (Polynomial.X - 1)).coeff k =
      ∑ d ∈ Finset.range (N + 1), P.coeff d * ((Polynomial.X - 1 : ℚ[X]) ^ d).coeff k := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (n := N + 1) P (Nat.lt_succ_of_le hdeg)]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun d _ => by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]

/-- Vandermonde product `∏_{i < j} (x_i - x_j)` over `ℚ`. -/
def vandermondeQ {N : ℕ} (x : Fin N → ℚ) : ℚ :=
  ∏ i : Fin N, ∏ j : Fin N, if i < j then x i - x j else 1

private lemma vandermondeQ_update_eq {N : ℕ} (x : Fin N → ℚ) (k : Fin N) (y : ℚ)
    (hinj : Function.Injective x) :
    vandermondeQ (Function.update x k y) * ∏ j ∈ Finset.univ.erase k, (x k - x j) =
      vandermondeQ x * ∏ j ∈ Finset.univ.erase k, (y - x j) := by
  let x' := Function.update x k y
  have hprod_ne : ∏ j ∈ Finset.univ.erase k, (x k - x j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj).symm (hinj h))
  have hVne : vandermondeQ x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by
      split_ifs with h
      · exact sub_ne_zero.mpr fun heq => ne_of_lt h (hinj heq)
      · exact one_ne_zero
  have hratio : vandermondeQ x' / vandermondeQ x =
      (∏ j ∈ Finset.univ.erase k, (y - x j)) / (∏ j ∈ Finset.univ.erase k, (x k - x j)) := by
    unfold vandermondeQ
    rw [← Finset.prod_div_distrib]; simp_rw [← Finset.prod_div_distrib]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have h1 : (∏ j : Fin N, (if k < j then x' k - x' j else 1) / (if k < j then x k - x j else 1)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin N => k < j), (y - x j) / (x k - x j) := by
      rw [Finset.prod_filter]; exact Finset.prod_congr rfl fun j _ => by
        split_ifs with h <;> [simp [x', ne_of_gt h]; simp]
    have h2 : (∏ i ∈ Finset.univ.erase k, ∏ j : Fin N,
          (if i < j then x' i - x' j else 1) / (if i < j then x i - x j else 1)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin N => i < k), (y - x i) / (x k - x i) := by
      have hinner : ∀ i ∈ Finset.univ.erase k,
          (∏ j : Fin N, (if i < j then x' i - x' j else 1) / (if i < j then x i - x j else 1)) =
            if i < k then (y - x i) / (x k - x i) else 1 := fun i hi => by
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        rw [Finset.prod_eq_single k]
        · split_ifs with h
          · simp only [x', Function.update_self, Function.update_of_ne hik]
            have hne1 : x k - x i ≠ 0 := sub_ne_zero.mpr fun h0 => hik.symm (hinj h0)
            have hne2 : x i - x k ≠ 0 := sub_ne_zero.mpr fun h0 => hik (hinj h0)
            field_simp [hne1, hne2]; ring
          · simp
        · intro j _ hjk; split_ifs with h
          · simp [x', hik, hjk, div_self (sub_ne_zero.mpr fun h0 => ne_of_lt h (hinj h0))]
          · simp
        · intro hk; exact absurd (Finset.mem_univ _) hk
      rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
    rw [h1, h2, ← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ a b => lt_asymm a b)]
    have hunion : Finset.univ.filter (fun j : Fin N => k < j) ∪
        Finset.univ.filter (fun i : Fin N => i < k) = Finset.univ.erase k := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h.symm⟩
    rw [hunion, Finset.prod_div_distrib]
  rw [div_eq_div_iff hVne hprod_ne] at hratio
  linarith

/-- **Exact Vandermonde branching identity (via Lagrange interpolation):**
`∑ k, x k * Δ(x - e_k) = (∑ k, x k - N(N - 1)/2) * Δ(x)`. -/
theorem vandermondeQ_branching {N : ℕ} {x : Fin N → ℚ} (hinj : Function.Injective x) :
    ∑ k : Fin N, x k * vandermondeQ (Function.update x k (x k - 1)) =
      ((∑ k : Fin N, x k) - (N : ℚ) * ((N : ℚ) - 1) / 2) * vandermondeQ x := by
  cases N with
  | zero => simp [vandermondeQ]
  | succ m =>
    let P : ℚ[X] := Lagrange.nodal Finset.univ x
    let Q : ℚ[X] := P.comp (Polynomial.X - 1)
    let G : ℚ[X] := -(Polynomial.X * (Q - P)) - Polynomial.C ((m + 1 : ℕ) : ℚ) * P
    have hnodal := nodal_coeff_top (Finset.univ : Finset (Fin (m + 1))) x
    simp only [Finset.card_univ, Fintype.card_fin] at hnodal
    have hPdeg : P.natDegree = m + 1 := hnodal.1
    have hPtop : P.coeff (m + 1) = 1 := hnodal.2.1
    have hPsub : P.coeff m = -∑ j : Fin (m + 1), x j := by
      simpa using hnodal.2.2 (Nat.succ_pos m)
    have hQP_ge : ∀ k, m + 1 ≤ k → (Q - P).coeff k = 0 := fun k hk => by
      rw [Polynomial.coeff_sub, comp_X_sub_one_coeff P (m + 1) hPdeg.le k]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [Finset.sum_eq_single (m + 1)
          (fun d hd hdN => by rw [coeff_X_sub_one_pow_of_lt (by have := Finset.mem_range.mp hd; omega), mul_zero])
          (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
          coeff_X_sub_one_pow_self, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        exact Finset.sum_eq_zero fun d hd => by
          rw [coeff_X_sub_one_pow_of_lt (by have := Finset.mem_range.mp hd; omega), mul_zero]
    have hQP_m : (Q - P).coeff m = -((m + 1 : ℕ) : ℚ) := by
      rw [Polynomial.coeff_sub, comp_X_sub_one_coeff P (m + 1) hPdeg.le m,
        Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun d hd => by rw [coeff_X_sub_one_pow_of_lt (Finset.mem_range.mp hd), mul_zero]),
        zero_add, coeff_X_sub_one_pow_self, coeff_X_sub_one_pow_pred, hPtop]; ring
    have hG_ge : ∀ k, m + 1 ≤ k → G.coeff k = 0 := fun k hk => by
      simp only [G, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [Polynomial.coeff_X_mul, hQP_m, hPtop]; ring
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Polynomial.coeff_X_mul, hQP_ge k' (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    have hGdeg : G.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      by_cases hG0 : G = 0
      · rw [hG0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hG0]
        exact WithBot.coe_lt_coe.mpr (by
          by_contra hle; push Not at hle
          exact Polynomial.leadingCoeff_ne_zero.mpr hG0 (hG_ge G.natDegree hle))
    have hGcoeff : G.coeff m = (∑ k : Fin (m + 1), x k) - ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1) / 2 := by
      cases m with
      | zero =>
        simp only [G, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, hPsub]; norm_num
      | succ r =>
        have hQP_r : (Q - P).coeff r =
            -((r + 1 : ℕ) : ℚ) * P.coeff (r + 1) + (((r + 2 : ℕ) * (r + 1 : ℕ) : ℚ) / 2) := by
          rw [Polynomial.coeff_sub, comp_X_sub_one_coeff P (r + 2) hPdeg.le r,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_eq_zero (fun d hd => by rw [coeff_X_sub_one_pow_of_lt (Finset.mem_range.mp hd), mul_zero]),
            zero_add, coeff_X_sub_one_pow_self, coeff_X_sub_one_pow_pred,
            coeff_X_sub_one_pow_pred2, hPtop]; ring
        dsimp only [G]
        rw [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, hQP_r, hPsub]; push_cast; ring
    have hlag := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin (m + 1)))) (v := x)
      (P := G) hinj.injOn hGdeg
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hlag
    rw [hGcoeff] at hlag
    have hGeval : ∀ k : Fin (m + 1), G.eval (x k) = x k * ∏ j ∈ Finset.univ.erase k, (x k - 1 - x j) := fun k => by
      have hPk : P.eval (x k) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ k)
      have hQk : Q.eval (x k) = ∏ j : Fin (m + 1), (x k - 1 - x j) := by
        simp [Q, P, Lagrange.nodal, Polynomial.eval_comp, Polynomial.eval_prod]
      simp only [G, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, hPk, sub_zero, mul_zero]
      rw [hQk, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; ring
    rw [hlag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod_ne : ∏ j ∈ Finset.univ.erase k, (x k - x j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj).symm (hinj h))
    rw [hGeval k]
    have hupd := congrArg (x k * ·) (vandermondeQ_update_eq x k (x k - 1) hinj)
    field_simp [hprod_ne]; linarith

/-! ### 3. Frobenius Symmetric-Group Dimension `symRepDim` and Divisibility -/

/-- Shifted row length (Frobenius hook coordinate) `h_i = lam_i + N - 1 - i`. -/
def shiftedRow (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : ℕ := lam i + (N - 1 - i.1)

/-- Natural-number Vandermonde product `∏_{i < j} (h_i - h_j)`. -/
def vandermondeNat (N : ℕ) (lam : Fin N → ℕ) : ℕ :=
  ∏ i : Fin N, ∏ j : Fin N, if i < j then shiftedRow N lam i - shiftedRow N lam j else 1

/-- Product of shifted-row factorials `∏_i h_i!`. -/
def shiftedFactProd (N : ℕ) (lam : Fin N → ℕ) : ℕ :=
  ∏ i : Fin N, (shiftedRow N lam i).factorial

/-- Rational Frobenius symmetric-group dimension `n! * ∏_{i < j} (h_i - h_j) / ∏_i h_i!`. -/
def symRepDimRat (N : ℕ) (lam : Fin N → ℕ) : ℚ :=
  (((∑ i : Fin N, lam i).factorial * vandermondeNat N lam : ℕ) : ℚ) / (shiftedFactProd N lam : ℚ)

/-- Natural-number symmetric-group irreducible dimension `d_R` (via Frobenius's formula). -/
def symRepDim {N : ℕ} (lam : Fin N → ℕ) : ℕ :=
  ((∑ i : Fin N, lam i).factorial * vandermondeNat N lam) / shiftedFactProd N lam

lemma shiftedRow_strictAnti {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    StrictAnti (shiftedRow N lam) := fun i j hij => by
  unfold shiftedRow; have := hanti hij.le; have : i.1 < j.1 := hij; have := j.isLt; omega

private lemma vandermondeQ_shiftedRow {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    vandermondeQ (fun i : Fin N => (shiftedRow N lam i : ℚ)) = (vandermondeNat N lam : ℚ) := by
  unfold vandermondeQ vandermondeNat; push_cast
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
    split_ifs with h <;> [exact (Nat.cast_sub (shiftedRow_strictAnti hanti h).le).symm; rfl]

lemma prod_lt_sub_eq_fact (N : ℕ) :
    ∏ i : Fin N, ∏ j : Fin N, (if i < j then j.1 - i.1 else 1) =
      ∏ i : Fin N, (N - 1 - i.1).factorial := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, ← Finset.prod_range_add_one_eq_factorial]
  refine Finset.prod_bij (fun (j : Fin N) _ => j.1 - i.1 - 1)
    (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
    (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
    (fun r hr => ⟨⟨r + i.1 + 1, by have := Finset.mem_range.mp hr; have := i.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.1 < r + i.1 + 1 by omega⟩, by dsimp; omega⟩)
    (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)

private lemma two_mul_sum_range_rat (N : ℕ) :
    2 * ∑ r ∈ Finset.range N, (r : ℚ) = (N : ℚ) * ((N : ℚ) - 1) := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

private lemma sum_shiftedRow_eq (N : ℕ) (lam : Fin N → ℕ) :
    (∑ i : Fin N, (shiftedRow N lam i : ℚ)) - (N : ℚ) * ((N : ℚ) - 1) / 2 =
      ((∑ i : Fin N, lam i : ℕ) : ℚ) := by
  have hbij : (∑ i : Fin N, ((N - 1 - i.1 : ℕ) : ℚ)) = ∑ r ∈ Finset.range N, (r : ℚ) :=
    Finset.sum_bij (fun (i : Fin N) _ => N - 1 - i.1)
      (fun i _ => Finset.mem_range.mpr (by have := i.isLt; omega))
      (fun i₁ _ i₂ _ h => Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
      (fun r hr => ⟨⟨N - 1 - r, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_range.mp hr; dsimp; omega⟩)
      (fun _ _ => rfl)
  simp only [shiftedRow, Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum, hbij]
  linarith [two_mul_sum_range_rat N]

private lemma corner_update_props {N n : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam)
    (hsum : ∑ i : Fin N, lam i = n + 1) {k : Fin N}
    (hk1 : 0 < lam k) (hk2 : ∀ h : k.1 + 1 < N, lam ⟨k.1 + 1, h⟩ < lam k) :
    Antitone (Function.update lam k (lam k - 1)) ∧
      ∑ i : Fin N, Function.update lam k (lam k - 1) i = n := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik; subst hjk; simp
    · subst hik; simp only [Function.update_self, Function.update_of_ne hjk]
      have hlt : i.1 < j.1 := lt_of_le_of_ne (Fin.le_def.mp hij) (fun h => hjk (Fin.ext h).symm)
      have hstep := hanti (show (⟨i.1 + 1, by have := j.isLt; omega⟩ : Fin N) ≤ j from Fin.le_def.mpr (by dsimp; omega))
      have := hk2 (by have := j.isLt; omega); omega
    · subst hjk; simp only [Function.update_self, Function.update_of_ne hik]
      exact le_trans (Nat.sub_le _ _) (hanti hij)
    · simp only [Function.update_of_ne hik, Function.update_of_ne hjk]; exact hanti hij
  · have h1 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ k)
    have h2 := Finset.add_sum_erase Finset.univ (Function.update lam k (lam k - 1)) (Finset.mem_univ k)
    have her : ∑ i ∈ Finset.univ.erase k, Function.update lam k (lam k - 1) i =
        ∑ i ∈ Finset.univ.erase k, lam i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    simp only [Function.update_self] at h2; omega

private lemma exists_pos_nat_eq_symRepDimRat {N : ℕ} :
    ∀ (n : ℕ) (lam : Fin N → ℕ), Antitone lam → ∑ i : Fin N, lam i = n →
      ∃ d : ℕ, 0 < d ∧ (d : ℚ) = symRepDimRat N lam := by
  intro n
  induction n with
  | zero =>
    intro lam _ hsum
    have hlam0 : lam = 0 := funext fun i => Nat.eq_zero_of_le_zero
      (hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    subst hlam0
    refine ⟨1, Nat.one_pos, ?_⟩
    have hv : vandermondeNat N 0 = shiftedFactProd N 0 := by
      unfold vandermondeNat shiftedFactProd shiftedRow
      simp only [Pi.zero_apply, zero_add]
      rw [← prod_lt_sub_eq_fact]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
        split_ifs with h <;> [ (have : i.1 < j.1 := h; have := j.isLt; omega); rfl ]
    have hpos : (shiftedFactProd N 0 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
    unfold symRepDimRat; rw [hsum, Nat.factorial_zero, one_mul, hv, div_self hpos, Nat.cast_one]
  | succ n ih =>
    intro lam hanti hsum
    let x : Fin N → ℚ := fun i => (shiftedRow N lam i : ℚ)
    have hinj : Function.Injective x := fun i j h =>
      (shiftedRow_strictAnti hanti).injective (Nat.cast_injective h)
    have hbr := vandermondeQ_branching hinj
    rw [vandermondeQ_shiftedRow hanti, sum_shiftedRow_eq, hsum] at hbr
    let isCorner : Fin N → Prop := fun k =>
      0 < lam k ∧ ∀ h : k.1 + 1 < N, lam ⟨k.1 + 1, h⟩ < lam k
    classical
    have hterm : ∀ k : Fin N,
        ((n.factorial : ℚ) * (x k * vandermondeQ (Function.update x k (x k - 1)))) /
          (shiftedFactProd N lam : ℚ) =
        if isCorner k then symRepDimRat N (Function.update lam k (lam k - 1)) else 0 := fun k => by
      by_cases hc : isCorner k
      · rw [if_pos hc]
        have ⟨hanti', hsum'⟩ := corner_update_props hanti hsum hc.1 hc.2
        have hsh_eq : (fun i : Fin N => (shiftedRow N (Function.update lam k (lam k - 1)) i : ℚ)) =
            Function.update x k (x k - 1) := by
          ext i; by_cases hik : i = k
          · subst hik; simp only [x, shiftedRow, Function.update_self]
            have h1 : 1 ≤ lam i := hc.1
            have : lam i - 1 + (N - 1 - i.1) = lam i + (N - 1 - i.1) - 1 := by omega
            rw [this, Nat.cast_sub (by omega)]; push_cast; ring
          · simp only [x, shiftedRow, Function.update_of_ne hik]
        have hv' : vandermondeQ (Function.update x k (x k - 1)) =
            (vandermondeNat N (Function.update lam k (lam k - 1)) : ℚ) := by
          rw [← hsh_eq, vandermondeQ_shiftedRow hanti']
        have hfac' : (shiftedFactProd N lam : ℚ) =
            (shiftedRow N lam k : ℚ) * (shiftedFactProd N (Function.update lam k (lam k - 1)) : ℚ) := by
          unfold shiftedFactProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have her : ∏ i ∈ Finset.univ.erase k, (shiftedRow N (Function.update lam k (lam k - 1)) i).factorial =
              ∏ i ∈ Finset.univ.erase k, (shiftedRow N lam i).factorial :=
            Finset.prod_congr rfl fun i hi => by
              simp [shiftedRow, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          have hk1 : shiftedRow N lam k = shiftedRow N (Function.update lam k (lam k - 1)) k + 1 := by
            simp only [shiftedRow, Function.update_self]; have := hc.1; omega
          rw [her, hk1, Nat.factorial_succ]; push_cast; ring
        have hxne : (shiftedRow N lam k : ℚ) ≠ 0 := by have := hc.1; unfold shiftedRow; positivity
        have hfac'_ne : (shiftedFactProd N (Function.update lam k (lam k - 1)) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
        unfold symRepDimRat; rw [hsum', hv', hfac']; simp only [x]; push_cast
        field_simp [hxne, hfac'_ne]
      · rw [if_neg hc]
        have hzero : x k * vandermondeQ (Function.update x k (x k - 1)) = 0 := by
          by_cases hk1 : k.1 + 1 < N
          · have hge : lam k ≤ lam ⟨k.1 + 1, hk1⟩ := by
              by_contra hlt; push Not at hlt; exact hc ⟨by omega, fun _ => hlt⟩
            have heq : lam k = lam ⟨k.1 + 1, hk1⟩ :=
              le_antisymm hge (hanti (Fin.le_def.mpr (by dsimp; omega)))
            let k' : Fin N := ⟨k.1 + 1, hk1⟩
            have hkk' : k < k' := by show k.1 < k.1 + 1; omega
            have hV0 : vandermondeQ (Function.update x k (x k - 1)) = 0 := by
              unfold vandermondeQ
              refine Finset.prod_eq_zero (Finset.mem_univ k) (Finset.prod_eq_zero (Finset.mem_univ k') ?_)
              rw [if_pos hkk', Function.update_self, Function.update_of_ne (ne_of_gt hkk')]
              simp only [x, shiftedRow]
              have : lam k + (N - 1 - k.1) = lam k' + (N - 1 - k'.1) + 1 := by
                dsimp [k'] at heq ⊢; omega
              rw [this]; push_cast; ring
            rw [hV0, mul_zero]
          · have hk0 : lam k = 0 := by
              by_contra hne; exact hc ⟨Nat.pos_of_ne_zero hne, fun h => absurd h hk1⟩
            have hxk0 : x k = 0 := by
              have := k.isLt; simp only [x, shiftedRow, hk0, show N - 1 - k.1 = 0 by omega]; simp
            rw [hxk0, zero_mul]
        rw [hzero, mul_zero, zero_div]
    have hbranch : symRepDimRat N lam =
        ∑ k ∈ Finset.univ.filter isCorner, symRepDimRat N (Function.update lam k (lam k - 1)) := by
      have hlhs : symRepDimRat N lam =
          ((n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * (vandermondeNat N lam : ℚ))) /
            (shiftedFactProd N lam : ℚ) := by
        unfold symRepDimRat; rw [hsum, Nat.factorial_succ]; push_cast; ring
      rw [hlhs, ← hbr, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by rw [← div_eq_mul_inv, hterm k]
    have hex_d : ∀ k ∈ Finset.univ.filter isCorner,
        ∃ d : ℕ, 0 < d ∧ (d : ℚ) = symRepDimRat N (Function.update lam k (lam k - 1)) := fun k hk =>
      have hc := (Finset.mem_filter.mp hk).2
      have ⟨hanti', hsum'⟩ := corner_update_props hanti hsum hc.1 hc.2
      ih _ hanti' hsum'
    choose df hdf using hex_d
    let C := Finset.univ.filter isCorner
    have hCne : C.Nonempty := by
      let S := Finset.univ.filter (fun i : Fin N => 0 < lam i)
      have hSne : S.Nonempty := by
        by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe
        have : ∑ i : Fin N, lam i = 0 := Finset.sum_eq_zero fun i _ => by
          by_contra hne; have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hSe] at this; exact Finset.notMem_empty i this
        omega
      let k := S.max' hSne
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun hk1 => ?_⟩⟩
      have hnot : (⟨k.1 + 1, hk1⟩ : Fin N) ∉ S := fun hm => by
        have : k.1 + 1 ≤ k.1 := Fin.le_def.mp (Finset.le_max' S _ hm); omega
      have hz : lam ⟨k.1 + 1, hk1⟩ = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
      have hkpos : 0 < lam k := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      rw [hz]; exact hkpos
    refine ⟨∑ k ∈ C.attach, df k.1 k.2, ?_, ?_⟩
    · rcases hCne with ⟨k₀, hk₀⟩
      exact lt_of_lt_of_le (hdf k₀ hk₀).1
        (Finset.single_le_sum (f := fun k : {k // k ∈ C} => df k.1 k.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_attach C ⟨k₀, hk₀⟩))
    · rw [hbranch, Nat.cast_sum, ← Finset.sum_attach C]
      exact Finset.sum_congr rfl fun k _ => (hdf k.1 k.2).2

/-- Exact Frobenius divisibility: `∏_i h_i! ∣ n! * ∏_{i < j} (h_i - h_j)`. -/
theorem shiftedFactProd_dvd_symRepDim_num {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    shiftedFactProd N lam ∣ (∑ i : Fin N, lam i).factorial * vandermondeNat N lam := by
  obtain ⟨d, _, hd⟩ := exists_pos_nat_eq_symRepDimRat (∑ i : Fin N, lam i) lam hanti rfl
  have hfac_ne : (shiftedFactProd N lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  unfold symRepDimRat at hd
  have hnat : d * shiftedFactProd N lam = (∑ i : Fin N, lam i).factorial * vandermondeNat N lam := by
    exact_mod_cast (by rw [hd, div_mul_cancel₀ _ hfac_ne] :
      (d : ℚ) * (shiftedFactProd N lam : ℚ) =
        (((∑ i : Fin N, lam i).factorial * vandermondeNat N lam : ℕ) : ℚ))
  exact ⟨d, by linarith [mul_comm d (shiftedFactProd N lam)]⟩

theorem symRepDim_cast_eq_rat {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    (symRepDim lam : ℚ) = symRepDimRat N lam := by
  unfold symRepDim symRepDimRat
  have hfac_ne : (shiftedFactProd N lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  rw [eq_div_iff hfac_ne]
  exact_mod_cast Nat.div_mul_cancel (shiftedFactProd_dvd_symRepDim_num hanti)

theorem symRepDim_pos {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) : 0 < symRepDim lam := by
  obtain ⟨d, hpos, hd⟩ := exists_pos_nat_eq_symRepDimRat (∑ i : Fin N, lam i) lam hanti rfl
  have heq : symRepDim lam = d := Nat.cast_injective (R := ℚ) ((symRepDim_cast_eq_rat hanti).trans hd.symm)
  omega

private lemma symRepDim_pad_succ {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    symRepDim (padPart (N + 1) lam) = symRepDim lam := by
  apply Nat.cast_injective (R := ℚ)
  rw [symRepDim_cast_eq_rat (padPart_antitone hanti), symRepDim_cast_eq_rat hanti]
  unfold symRepDimRat
  have hsum := sum_padPart (Nat.le_succ N) lam
  have hsh_lt : ∀ i : Fin N, shiftedRow (N + 1) (padPart (N + 1) lam) i.castSucc =
      shiftedRow N lam i + 1 := fun i => by
    unfold shiftedRow padPart; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]; have := i.isLt; omega
  have hsh_last : shiftedRow (N + 1) (padPart (N + 1) lam) (Fin.last N) = 0 := by
    unfold shiftedRow padPart; simp
  have hfac : shiftedFactProd (N + 1) (padPart (N + 1) lam) =
      shiftedFactProd N lam * ∏ i : Fin N, (shiftedRow N lam i + 1) := by
    unfold shiftedFactProd
    rw [Fin.prod_univ_castSucc, hsh_last, Nat.factorial_zero, mul_one, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hsh_lt i, Nat.factorial_succ, mul_comm]
  have hv : vandermondeNat (N + 1) (padPart (N + 1) lam) =
      vandermondeNat N lam * ∏ i : Fin N, (shiftedRow N lam i + 1) := by
    unfold vandermondeNat
    have hlast : (∏ j : Fin (N + 1), if Fin.last N < j then
        shiftedRow (N + 1) (padPart (N + 1) lam) (Fin.last N) -
          shiftedRow (N + 1) (padPart (N + 1) lam) j else 1) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [if_neg (not_lt.mpr (Fin.le_last j))]
    rw [Fin.prod_univ_castSucc, hlast, mul_one, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with h1 h2 h2
      · rw [hsh_lt i, hsh_lt j]; omega
      · exact absurd (Fin.castSucc_lt_castSucc_iff.mp h1) h2
      · exact absurd (Fin.castSucc_lt_castSucc_iff.mpr h2) h1
      · rfl
    · rw [if_pos (Fin.castSucc_lt_last i), hsh_lt i, hsh_last, Nat.sub_zero]
  have hPne : ((∏ i : Fin N, (shiftedRow N lam i + 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero _)
  have hFne : (shiftedFactProd N lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  rw [hsum, hv, hfac]; push_cast; field_simp [hPne, hFne]

/-- Zero-padding invariance of `symRepDim`: `d_R` depends only on the Young diagram. -/
theorem symRepDim_padPart {n N : ℕ} (h : n ≤ N) {lam : Fin n → ℕ} (hanti : Antitone lam) :
    symRepDim (padPart N lam) = symRepDim lam := by
  induction N, h using Nat.le_induction with
  | base =>
    have heq : padPart n lam = lam := funext fun i => by simp [padPart, i.isLt]
    rw [heq]
  | succ k hk ih =>
    have hcomp : padPart (k + 1) lam = padPart (k + 1) (padPart k lam) := funext fun i => by
      unfold padPart; by_cases hi : i.1 < k
      · simp [hi]
      · simp [hi, show ¬(i.1 < n) by omega]
    rw [hcomp, symRepDim_pad_succ (padPart_antitone hanti), ih]

end
end EverythingIsALie.Bridge.YangMills2DGrossTaylor
