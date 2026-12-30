/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNGinibreMonotonicity

/-!
# Small-`β` `ℤ_N` Character Expansion for 4D Finite-Temperature Wilson LGT

Establishes the exact discrete Fourier character expansion on `ZMod N` (`N ≥ 2`, `N_τ ≥ 1`):
1. `znPlaqCoeff`, `znPlaqWeight_eq_sum_znChar`, `znPlaqCoeff_zero_ge_one`, `znPlaqRatio`,
   `abs_znPlaqRatio_le_exp_sub_one`: `|r_k(β)| ≤ exp β - 1` for every `k ≠ 0` and `β ≥ 0`.
2. `abstract_char_expansion`: exact link-integration orthogonality projection onto `∂κ + J = 0`.
3. Exact instantiations for all three spatial boundary conditions:
   - `freeExpect_polyakovTwoPt_char_expansion`,
   - `coldExpect_polyakovLoop_zero_char_expansion`,
   - `perExpect_polyakovTwoPt_char_expansion`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real

noncomputable section

/-! ### 1. Single-Plaquette `ℤ_N` Discrete Fourier Expansion -/

section SinglePlaqFourier

/-- Exact real `ℤ_N` character coefficient of the single-plaquette Wilson weight `exp(β cos(2π a/N))`. -/
def znPlaqCoeff (N : ℕ) [NeZero N] (β : ℝ) (k : ZMod N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ a : ZMod N, znPlaqWeight N β a * znCos N (k * a)

/-- Exact complex character expansion of `znPlaqWeight N β a`. -/
theorem znPlaqWeight_eq_sum_znChar {N : ℕ} [NeZero N] (β : ℝ) (a : ZMod N) :
    (znPlaqWeight N β a : ℂ) = ∑ k : ZMod N, (znPlaqCoeff N β k : ℂ) * znChar N (k * a) := by
  have hCoeffC : ∀ k : ZMod N, (znPlaqCoeff N β k : ℂ) =
      ((N : ℂ)⁻¹) * ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * znChar N (-(k * b)) := fun k => by
    have hNegSum : ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * znChar N (-(k * b)) =
        ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * znChar N (k * b) := by
      refine (Finset.sum_congr rfl fun b _ => ?_).trans
        (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun b => (znPlaqWeight N β b : ℂ) * znChar N (k * b)))
      simp [znPlaqWeight_neg]
    have hAvg : ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * znChar N (-(k * b)) =
        ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * (znCos N (k * b) : ℂ) := by
      have h2 : (2 : ℂ) * ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * znChar N (-(k * b)) =
          (2 : ℂ) * ∑ b : ZMod N, (znPlaqWeight N β b : ℂ) * (znCos N (k * b) : ℂ) := by
        rw [two_mul, Finset.mul_sum]
        conv_lhs => arg 1; rw [hNegSum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hCos : znChar N (k * b) + znChar N (-(k * b)) = 2 * (znCos N (k * b) : ℂ) := by
          rw [znChar_neg]; apply Complex.ext
          · simp [znChar_re, two_mul]
          · simp [znChar_im]
        linear_combination (znPlaqWeight N β b : ℂ) * hCos
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    unfold znPlaqCoeff; rw [hAvg]; push_cast; rfl
  simp_rw [hCoeffC, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hInner : ∀ b : ZMod N,
      (∑ k : ZMod N, (znPlaqWeight N β b : ℂ) * znChar N (-(k * b)) * znChar N (k * a)) =
        if a = b then (N : ℂ) * (znPlaqWeight N β b : ℂ) else 0 := fun b => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hExp : ∀ k : ZMod N, znChar N (-(k * b)) * znChar N (k * a) = znChar N (k * (a - b)) := fun k => by
      rw [← znChar_add]; congr 1; ring
    simp_rw [hExp]
    have hOrth : ∑ k : ZMod N, znChar N (k * (a - b)) = if a - b = 0 then (N : ℂ) else 0 := by
      have hS := sum_znChar_mul (N := N) (a - b)
      simpa [mul_comm] using hS
    rw [hOrth]
    by_cases h : a = b
    · subst h; rw [sub_self, if_pos rfl, if_pos rfl, mul_comm]
    · have hne : a - b ≠ 0 := sub_ne_zero.mpr h
      rw [if_neg hne, if_neg h, mul_zero]
  simp_rw [hInner]
  rw [Finset.sum_ite_eq Finset.univ a (fun b => (N : ℂ) * (znPlaqWeight N β b : ℂ)),
    if_pos (Finset.mem_univ a), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

lemma znPlaqCoeff_zero_ge_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ) :
    1 ≤ znPlaqCoeff N β 0 := by
  unfold znPlaqCoeff
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTerm : ∀ a : ZMod N, 1 + β * znCos N a ≤ znPlaqWeight N β a * znCos N (0 * a) := fun a => by
    rw [zero_mul, znCos_zero, mul_one]; unfold znPlaqWeight
    linarith [Real.add_one_le_exp (β * znCos N a)]
  have hSumCos : ∑ a : ZMod N, znCos N a = 0 := by
    have h := sum_znChar_mul (N := N) (1 : ZMod N)
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
    have h1 : (1 : ZMod N) ≠ 0 := one_ne_zero
    rw [if_neg h1] at h
    have hRe := congrArg Complex.re h
    simpa [znChar_re, mul_one] using hRe
  have hSum : (N : ℝ) ≤ ∑ a : ZMod N, znPlaqWeight N β a * znCos N (0 * a) := by
    calc (N : ℝ) = ∑ a : ZMod N, (1 + β * znCos N a) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum, hSumCos, mul_zero, add_zero]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hTerm a
  calc (1 : ℝ) = (N : ℝ)⁻¹ * (N : ℝ) := (inv_mul_cancel₀ hNpos.ne').symm
    _ ≤ (N : ℝ)⁻¹ * ∑ a : ZMod N, znPlaqWeight N β a * znCos N (0 * a) :=
        mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hNpos.le)

/-- Normalized character ratio `r_k(β) = c_k(β) / c_0(β)` (`r_0 = 1`). -/
def znPlaqRatio (N : ℕ) [NeZero N] (β : ℝ) (k : ZMod N) : ℝ :=
  znPlaqCoeff N β k / znPlaqCoeff N β 0

lemma znPlaqRatio_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ) :
    znPlaqRatio N β 0 = 1 :=
  div_self (lt_of_lt_of_le zero_lt_one (znPlaqCoeff_zero_ge_one hN β)).ne'

/-- **Exact Small-`β` Character Ratio Bound (`∀ N ≥ 2, β ≥ 0, k ≠ 0`):**
`|znPlaqRatio N β k| ≤ exp β - 1`. -/
theorem abs_znPlaqRatio_le_exp_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) {k : ZMod N} (hk : k ≠ 0) :
    |znPlaqRatio N β k| ≤ Real.exp β - 1 := by
  have hc0 : 1 ≤ znPlaqCoeff N β 0 := znPlaqCoeff_zero_ge_one hN β
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSumCos0 : ∑ a : ZMod N, znCos N (k * a) = 0 := by
    have h := sum_znChar_mul (N := N) k
    rw [if_neg hk] at h
    have hRe := congrArg Complex.re h
    simpa [znChar_re, mul_comm] using hRe
  have hCoeffSub : znPlaqCoeff N β k =
      (N : ℝ)⁻¹ * ∑ a : ZMod N, (znPlaqWeight N β a - 1) * znCos N (k * a) := by
    unfold znPlaqCoeff; congr 1
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hSumCos0, sub_zero]
  have hEach : ∀ a : ZMod N, |(znPlaqWeight N β a - 1) * znCos N (k * a)| ≤ Real.exp β - 1 := fun a => by
    rw [abs_mul]
    have hCos1 : |znCos N (k * a)| ≤ 1 := Real.abs_cos_le_one _
    have hWabs : |znPlaqWeight N β a - 1| ≤ Real.exp β - 1 := by
      unfold znPlaqWeight znCos
      have hCosB := abs_le.mp (Real.abs_cos_le_one (znAngle N a))
      have hHi : Real.exp (β * Real.cos (znAngle N a)) ≤ Real.exp β :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hLo : Real.exp (-β) ≤ Real.exp (β * Real.cos (znAngle N a)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hExpSym : 1 - Real.exp (-β) ≤ Real.exp β - 1 := by
        have hProd : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hGe1 : 1 ≤ Real.exp β := Real.one_le_exp hβ
        have hLe1 : Real.exp (-β) ≤ 1 := by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ hGe1
        nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |znPlaqWeight N β a - 1| * |znCos N (k * a)|
        ≤ (Real.exp β - 1) * 1 := mul_le_mul hWabs hCos1 (abs_nonneg _) (by linarith [Real.one_le_exp hβ])
      _ = Real.exp β - 1 := mul_one _
  have hCoeffAbs : |znPlaqCoeff N β k| ≤ Real.exp β - 1 := by
    rw [hCoeffSub, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * |∑ a : ZMod N, (znPlaqWeight N β a - 1) * znCos N (k * a)|
        ≤ (N : ℝ)⁻¹ * ∑ a : ZMod N, |(znPlaqWeight N β a - 1) * znCos N (k * a)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _a : ZMod N, (Real.exp β - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hEach a) (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * (Real.exp β - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = Real.exp β - 1 := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  unfold znPlaqRatio
  rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hc0)]
  exact (div_le_self (abs_nonneg _) hc0).trans hCoeffAbs

end SinglePlaqFourier

/-! ### 2. Unified Character-Orthogonality Expansion & Instantiations -/

section CharacterExpansion

/-- Exact character-orthogonality expansion for any finite linear `ℤ_N` gauge system:
integrating out free links `Lfree` projects plaquette charges `κ : Pset → ZMod N` onto
`∂κ + J = 0` on `Lfree`. -/
theorem abstract_char_expansion {Link Plaq : Type*} [DecidableEq Link] [DecidableEq Plaq]
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ)
    (Lfree : Finset Link) (Pset : Finset Plaq) (inc : Plaq → Link → ℤ) (J : Link → ZMod N) :
    (∑ A : { e // e ∈ Lfree } → ZMod N,
        (∏ p ∈ Pset, (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p e.1 : ZMod N) * A e) : ℂ)) *
        (∏ e : { e // e ∈ Lfree }, znChar N (J e.1 * A e))) /
    (∑ A : { e // e ∈ Lfree } → ZMod N,
        (∏ p ∈ Pset, (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p e.1 : ZMod N) * A e) : ℂ))) =
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
          (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J e = 0),
        ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) /
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
          (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) = 0),
        ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) := by
  have hc0 : (znPlaqCoeff N β 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (znPlaqCoeff_zero_ge_one hN β)).ne'
  have hFactor : ∀ (J' : Link → ZMod N),
      (∑ A : { e // e ∈ Lfree } → ZMod N,
          (∏ p ∈ Pset, (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p e.1 : ZMod N) * A e) : ℂ)) *
          (∏ e : { e // e ∈ Lfree }, znChar N (J' e.1 * A e))) =
      ((znPlaqCoeff N β 0 : ℂ) ^ Pset.card * (N : ℂ) ^ Lfree.card) *
        ∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
            (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J' e = 0),
          ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ) := by
    intro J'
    have hProdExp : ∀ A : { e // e ∈ Lfree } → ZMod N,
        (∏ p ∈ Pset, (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p e.1 : ZMod N) * A e) : ℂ)) =
        (znPlaqCoeff N β 0 : ℂ) ^ Pset.card *
          ∑ κ : { p // p ∈ Pset } → ZMod N,
            (∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) *
            ∏ e : { e // e ∈ Lfree }, znChar N ((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) * A e) := by
      intro A
      have hW : ∀ p : { p // p ∈ Pset },
          (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p.1 e.1 : ZMod N) * A e) : ℂ) =
          (znPlaqCoeff N β 0 : ℂ) *
            ∑ k : ZMod N, (znPlaqRatio N β k : ℂ) *
              znChar N (k * ∑ e : { e // e ∈ Lfree }, (inc p.1 e.1 : ZMod N) * A e) := fun p => by
        rw [znPlaqWeight_eq_sum_znChar, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold znPlaqRatio; push_cast; rw [← mul_assoc, mul_div_cancel₀ _ hc0]
      rw [← Finset.prod_coe_sort Pset (fun p => (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p e.1 : ZMod N) * A e) : ℂ))]
      simp_rw [hW, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hCharProd : ∀ (s : Finset { p // p ∈ Pset }) (f : { p // p ∈ Pset } → ZMod N),
          ∏ p ∈ s, znChar N (f p) = znChar N (∑ p ∈ s, f p) := fun s f => by
        induction s using Finset.cons_induction with
        | empty => simp [znChar_zero]
        | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, znChar_add, ih]
      have hCharProdE : ∀ (s : Finset { e // e ∈ Lfree }) (f : { e // e ∈ Lfree } → ZMod N),
          ∏ e ∈ s, znChar N (f e) = znChar N (∑ e ∈ s, f e) := fun s f => by
        induction s using Finset.cons_induction with
        | empty => simp [znChar_zero]
        | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, znChar_add, ih]
      rw [hCharProd, hCharProdE]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => by ring
    have hRewriteA : ∀ A : { e // e ∈ Lfree } → ZMod N,
        (∏ p ∈ Pset, (znPlaqWeight N β (∑ e : { e // e ∈ Lfree }, (inc p e.1 : ZMod N) * A e) : ℂ)) *
          (∏ e : { e // e ∈ Lfree }, znChar N (J' e.1 * A e)) =
        ∑ κ : { p // p ∈ Pset } → ZMod N,
          ((znPlaqCoeff N β 0 : ℂ) ^ Pset.card * ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) *
            ∏ e : { e // e ∈ Lfree }, znChar N (((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1) * A e) := by
      intro A
      rw [hProdExp A, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      have hCombine : (∏ e : { e // e ∈ Lfree }, znChar N ((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) * A e)) *
          (∏ e : { e // e ∈ Lfree }, znChar N (J' e.1 * A e)) =
          ∏ e : { e // e ∈ Lfree }, znChar N (((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1) * A e) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => by rw [← znChar_add]; congr 1; ring
      rw [← hCombine]; ring
    simp_rw [hRewriteA]
    rw [Finset.sum_comm]
    have hSwap : ∀ κ : { p // p ∈ Pset } → ZMod N,
        (∑ A : { e // e ∈ Lfree } → ZMod N,
          ((znPlaqCoeff N β 0 : ℂ) ^ Pset.card * ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) *
            ∏ e : { e // e ∈ Lfree }, znChar N (((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1) * A e)) =
        ((znPlaqCoeff N β 0 : ℂ) ^ Pset.card * (N : ℂ) ^ Lfree.card) *
          (if ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J' e = 0 then
            ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ) else 0) := fun κ => by
      rw [← Finset.mul_sum]
      have hPS := (Fintype.prod_sum (fun (e : { e // e ∈ Lfree }) (a : ZMod N) =>
        znChar N (((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1) * a))).symm
      rw [hPS]
      have hEachE : ∀ e : { e // e ∈ Lfree },
          (∑ a : ZMod N, znChar N (((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1) * a)) =
          if (∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1 = 0 then (N : ℂ) else 0 := fun e => by
        simpa [mul_comm] using sum_znChar_mul (N := N) ((∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1)
      simp_rw [hEachE]
      by_cases hAll : ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J' e = 0
      · rw [if_pos hAll]
        have hProdN : (∏ e : { e // e ∈ Lfree },
            (if (∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1 = 0 then (N : ℂ) else 0)) =
            (N : ℂ) ^ Lfree.card := by
          rw [Finset.prod_congr rfl fun e _ => if_pos (hAll e.1 e.2), Finset.prod_const,
            Finset.card_univ, Fintype.card_coe]
        rw [hProdN]; ring
      · rw [if_neg hAll, mul_zero]
        push Not at hAll; rcases hAll with ⟨e₀, he₀, hne⟩
        have hZero : (∏ e : { e // e ∈ Lfree },
            (if (∑ p : { p // p ∈ Pset }, (inc p.1 e.1 : ZMod N) * κ p) + J' e.1 = 0 then (N : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨e₀, he₀⟩) (if_neg hne)
        rw [hZero, mul_zero]
    simp_rw [hSwap, ← Finset.mul_sum, ← Finset.sum_filter]
  have hNum := hFactor J
  have hDen := hFactor (fun _ => 0)
  simp only [zero_mul, znChar_zero, Finset.prod_const_one, mul_one, add_zero] at hDen
  have hPrefNe : (znPlaqCoeff N β 0 : ℂ) ^ Pset.card * (N : ℂ) ^ Lfree.card ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  rw [hNum, hDen, mul_div_mul_left _ _ hPrefNe]

/-- Character-orthogonality expansion of `freeExpect Nτ L N β (P x * P y†)`. -/
theorem freeExpect_polyakovTwoPt_char_expansion {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (β : ℝ) (x y : SpatialSite) :
    freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y)) =
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ boxPlaqs Nτ L } → ZMod N)).filter
          (fun κ => ∀ e ∈ freeBoxLinks Nτ L,
            (∑ p : { p // p ∈ boxPlaqs Nτ L }, (plaqCoeff p.1 e : ZMod N) * κ p) +
              ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N) = 0),
        ∏ p : { p // p ∈ boxPlaqs Nτ L }, (znPlaqRatio N β (κ p) : ℂ)) /
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ boxPlaqs Nτ L } → ZMod N)).filter
          (fun κ => ∀ e ∈ freeBoxLinks Nτ L,
            (∑ p : { p // p ∈ boxPlaqs Nτ L }, (plaqCoeff p.1 e : ZMod N) * κ p) = 0),
        ∏ p : { p // p ∈ boxPlaqs Nτ L }, (znPlaqRatio N β (κ p) : ℂ)) := by
  have hCharProd : ∀ (A : FreeConfig Nτ L N),
      (∏ e : { e // e ∈ freeBoxLinks Nτ L }, znChar N (((polyakovCoeff x e.1 - polyakovCoeff y e.1 : ℤ) : ZMod N) * A e)) =
      polyakovLoop (extendFree A) x * starRingEnd ℂ (polyakovLoop (extendFree A) y) := fun A => by
    have hP : ∀ (s : Finset { e // e ∈ freeBoxLinks Nτ L }) (f : { e // e ∈ freeBoxLinks Nτ L } → ZMod N),
        ∏ e ∈ s, znChar N (f e) = znChar N (∑ e ∈ s, f e) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp [znChar_zero]
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, znChar_add, ih]
    rw [hP]
    have hRHS : polyakovLoop (extendFree A) x * starRingEnd ℂ (polyakovLoop (extendFree A) y) =
        znChar N (polyakovPhase (extendFree A) x - polyakovPhase (extendFree A) y) := by
      unfold polyakovLoop; rw [← znChar_neg, ← znChar_add, sub_eq_add_neg]
    rw [hRHS]; congr 1
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_polyakovCoeff_on_subset]
    rfl
  have hW : ∀ A : FreeConfig Nτ L N,
      (isoWeight (boxPlaqs Nτ L) β (extendFree A) : ℂ) =
      ∏ p ∈ boxPlaqs Nτ L, (znPlaqWeight N β (∑ e : { e // e ∈ freeBoxLinks Nτ L }, (plaqCoeff p e.1 : ZMod N) * A e) : ℂ) := by
    intro A; unfold isoWeight anisoWeight; push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [sum_plaqCoeff_on_subset]; cases p <;> rfl
  unfold freeExpect freeZ
  have hAb := abstract_char_expansion hN β (freeBoxLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff
    (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N))
  rw [Complex.ofReal_sum, ← hAb]
  congr 1
  · refine Finset.sum_congr rfl fun A _ => by rw [hW A, hCharProd A]
  · refine Finset.sum_congr rfl fun A _ => hW A

/-- Character-orthogonality expansion of `coldExpect Nτ L N β 0 (P x)` (`k = 0`). -/
theorem coldExpect_polyakovLoop_zero_char_expansion {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (β : ℝ) (x : SpatialSite) :
    coldExpect Nτ L N β 0 (fun A => polyakovLoop A x) =
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ boxPlaqs Nτ L } → ZMod N)).filter
          (fun κ => ∀ e ∈ coldFreeLinks Nτ L,
            (∑ p : { p // p ∈ boxPlaqs Nτ L }, (plaqCoeff p.1 e : ZMod N) * κ p) +
              (polyakovCoeff x e : ZMod N) = 0),
        ∏ p : { p // p ∈ boxPlaqs Nτ L }, (znPlaqRatio N β (κ p) : ℂ)) /
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ boxPlaqs Nτ L } → ZMod N)).filter
          (fun κ => ∀ e ∈ coldFreeLinks Nτ L,
            (∑ p : { p // p ∈ boxPlaqs Nτ L }, (plaqCoeff p.1 e : ZMod N) * κ p) = 0),
        ∏ p : { p // p ∈ boxPlaqs Nτ L }, (znPlaqRatio N β (κ p) : ℂ)) := by
  have hCharProd : ∀ (A : ColdConfig Nτ L N),
      (∏ e : { e // e ∈ coldFreeLinks Nτ L }, znChar N ((polyakovCoeff x e.1 : ZMod N) * A e)) =
      polyakovLoop (extendCold 0 A) x := fun A => by
    have hP : ∀ (s : Finset { e // e ∈ coldFreeLinks Nτ L }) (f : { e // e ∈ coldFreeLinks Nτ L } → ZMod N),
        ∏ e ∈ s, znChar N (f e) = znChar N (∑ e ∈ s, f e) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp [znChar_zero]
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, znChar_add, ih]
    rw [hP]; unfold polyakovLoop
    rw [extendCold_zero_eq_extendZero, sum_polyakovCoeff_on_subset]
  have hW : ∀ A : ColdConfig Nτ L N,
      (isoWeight (boxPlaqs Nτ L) β (extendCold 0 A) : ℂ) =
      ∏ p ∈ boxPlaqs Nτ L, (znPlaqWeight N β (∑ e : { e // e ∈ coldFreeLinks Nτ L }, (plaqCoeff p e.1 : ZMod N) * A e) : ℂ) := by
    intro A; unfold isoWeight anisoWeight; push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [sum_plaqCoeff_on_subset, ← extendCold_zero_eq_extendZero]; cases p <;> rfl
  unfold coldExpect coldZ
  have hAb := abstract_char_expansion hN β (coldFreeLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff
    (fun e => (polyakovCoeff x e : ZMod N))
  rw [← hAb]; push_cast
  congr 1
  · refine Finset.sum_congr rfl fun A _ => by rw [hW A, hCharProd A]
  · refine Finset.sum_congr rfl fun A _ => hW A

/-- Character-orthogonality expansion of `perExpect Nτ L N β (P x * P y†)`. -/
theorem perExpect_polyakovTwoPt_char_expansion {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hN : 2 ≤ N) (β : ℝ) (x y : TorusSite L) :
    perExpect Nτ L N β (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y)) =
    (∑ κ ∈ (Finset.univ : Finset (TorusPlaq Nτ L → ZMod N)).filter
          (fun κ => ∀ e : TorusLink Nτ L,
            (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ p) +
              ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N) = 0),
        ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ p) : ℂ)) /
    (∑ κ ∈ (Finset.univ : Finset (TorusPlaq Nτ L → ZMod N)).filter
          (fun κ => ∀ e : TorusLink Nτ L,
            (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ p) = 0),
        ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ p) : ℂ)) := by
  have hAbs := abstract_char_expansion (N := N) hN β
    (Finset.univ : Finset (TorusLink Nτ L)) (Finset.univ : Finset (TorusPlaq Nτ L))
    torusPlaqCoeff (fun e => ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N))
  have hA : ∀ g : TorusConfig Nτ L N → ℂ,
      (∑ A : { e : TorusLink Nτ L // e ∈ Finset.univ } → ZMod N, g (fun e => A ⟨e, Finset.mem_univ e⟩)) =
      ∑ A : TorusConfig Nτ L N, g A := fun g =>
    Finset.sum_bij (fun A _ e => A ⟨e, Finset.mem_univ e⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => funext fun ⟨e, _⟩ => congrFun h e)
      (fun A _ => ⟨fun e => A e.1, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hK : ∀ (P : (TorusPlaq Nτ L → ZMod N) → Prop) [DecidablePred P] (g : (TorusPlaq Nτ L → ZMod N) → ℂ),
      (∑ κ ∈ (Finset.univ : Finset ({ p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N)).filter
          (fun κ => P (fun p => κ ⟨p, Finset.mem_univ p⟩)), g (fun p => κ ⟨p, Finset.mem_univ p⟩)) =
      ∑ κ ∈ (Finset.univ : Finset (TorusPlaq Nτ L → ZMod N)).filter P, g κ := fun P _ g =>
    Finset.sum_bij (fun κ _ p => κ ⟨p, Finset.mem_univ p⟩)
      (fun κ hκ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hκ).2⟩)
      (fun _ _ _ _ h => funext fun ⟨p, _⟩ => congrFun h p)
      (fun κ hκ => ⟨fun p => κ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hκ).2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hObs : ∀ A : TorusConfig Nτ L N,
      (∏ e : { e : TorusLink Nτ L // e ∈ Finset.univ },
          znChar N (((torusPolyakovCoeff x e.1 - torusPolyakovCoeff y e.1 : ℤ) : ZMod N) * A e.1)) =
      torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y) := fun A => by
    have hP : ∀ (s : Finset { e : TorusLink Nτ L // e ∈ Finset.univ })
        (f : { e : TorusLink Nτ L // e ∈ Finset.univ } → ZMod N),
        ∏ e ∈ s, znChar N (f e) = znChar N (∑ e ∈ s, f e) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp [znChar_zero]
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, znChar_add, ih]
    rw [hP]
    have hRHS : torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y) =
        znChar N (torusPolyakovPhase A x - torusPolyakovPhase A y) := by
      unfold torusPolyakovLoop; rw [← znChar_neg, ← znChar_add, sub_eq_add_neg]
    rw [hRHS]; congr 1
    rw [← sum_torusPolyakovCoeff A x, ← sum_torusPolyakovCoeff A y, ← Finset.sum_sub_distrib]
    exact Finset.sum_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h) (fun e _ => ⟨⟨e, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ => by simp [sub_mul])
  have hWt : ∀ A : TorusConfig Nτ L N,
      (∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ L)),
          (znPlaqWeight N β (∑ e : { e : TorusLink Nτ L // e ∈ Finset.univ },
            (torusPlaqCoeff p e.1 : ZMod N) * A e.1) : ℂ)) =
      (torusWeight β A : ℂ) := fun A => by
    unfold torusWeight; push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    congr 2; rw [← sum_torusPlaqCoeff A p]
    exact Finset.sum_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h) (fun e _ => ⟨⟨e, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  unfold perExpect perZ; push_cast
  rw [← hA (fun A => (torusWeight β A : ℂ) * (torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))),
    ← hA (fun A => (torusWeight β A : ℂ))]
  simp_rw [← hObs, ← hWt]
  rw [hAbs]
  have hSubSum : ∀ (κ : { p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N) (e : TorusLink Nτ L),
      (∑ p : { p : TorusPlaq Nτ L // p ∈ Finset.univ }, (torusPlaqCoeff p.1 e : ZMod N) * κ p) =
      ∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ ⟨p, Finset.mem_univ p⟩ := fun κ e =>
    Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h) (fun p _ => ⟨⟨p, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hSubProd : ∀ (κ : { p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N),
      (∏ p : { p : TorusPlaq Nτ L // p ∈ Finset.univ }, (znPlaqRatio N β (κ p) : ℂ)) =
      ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ ⟨p, Finset.mem_univ p⟩) : ℂ) := fun κ =>
    Finset.prod_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h) (fun p _ => ⟨⟨p, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [hSubSum, hSubProd, Finset.mem_univ, forall_true_left]
  rw [hK (fun κ => ∀ e : TorusLink Nτ L,
        (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ p) +
          ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N) = 0)
        (fun κ => ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ p) : ℂ)),
      hK (fun κ => ∀ e : TorusLink Nτ L,
        (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ p) = 0)
        (fun κ => ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ p) : ℂ))]
  simp only [Int.cast_sub]

end CharacterExpansion

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
