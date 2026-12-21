/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenPfaffian
import EverythingIsALie.CompactLie.Classical.SOOddWeylSeparation

/-!
# All-Rank Compact `SO(2k)` Haar Measure, `W(D_k)` Conjugators, and Conjugacy Separation

Establishes the Haar measure, Weyl conjugator, and exact conjugacy-class separation layer for
`CompactSO (2 * k)`:
1. Normalized bi-invariant Haar probability measure `soEvenHaarMeasure k := compactSOHaarMeasure (2 * k)`.
2. Explicit `W(D_k)` (`EvenSignedPerm k`) Weyl conjugators `soEvenWeylPerm`, `soEvenWeylFlips`,
   and `soEvenWeylConj` inside `CompactSO (2 * k)`.
3. Exact conjugacy separation `soEven_conj_iff_charpoly_and_pfaffian_eq`: two elements of
   `CompactSO (2 * k)` are conjugate iff they have the same characteristic polynomial and Pfaffian.
4. Real-valued elementary symmetric class functions `soEvenElemSymm k r` and `soEvenElemSymmNat k`,
   palindromicity, and `soEven_conj_iff_elemSymm_and_pfaffian_eq`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section

/-! ### 1. Bi-Invariant Haar Probability Measure on `CompactSO (2 * k)` -/

/-- The unique normalized bi-invariant Haar probability measure on `CompactSO (2 * k)`. -/
abbrev soEvenHaarMeasure (k : ℕ) : Measure (CompactSO (2 * k)) := compactSOHaarMeasure (2 * k)

theorem soEvenHaarMeasure_unique (k : ℕ) (μ : Measure (CompactSO (2 * k)))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = soEvenHaarMeasure k :=
  compactSOHaarMeasure_unique (2 * k) μ

theorem soEvenHaarMeasure_map_mul_left (k : ℕ) (h : CompactSO (2 * k)) :
    Measure.map (h * ·) (soEvenHaarMeasure k) = soEvenHaarMeasure k :=
  Measure.IsMulLeftInvariant.map_mul_left_eq_self h

theorem soEvenHaarMeasure_map_mul_right (k : ℕ) (h : CompactSO (2 * k)) :
    Measure.map (· * h) (soEvenHaarMeasure k) = soEvenHaarMeasure k :=
  Measure.IsMulRightInvariant.map_mul_right_eq_self h

theorem soEvenHaarMeasure_map_conj (k : ℕ) (h : CompactSO (2 * k)) :
    Measure.map (fun g => h * g * h⁻¹) (soEvenHaarMeasure k) = soEvenHaarMeasure k := by
  have hc : (fun g : CompactSO (2 * k) => h * g * h⁻¹) = (· * h⁻¹) ∘ (h * ·) := funext fun _ => rfl
  rw [hc, ← Measure.map_map (continuous_mul_const h⁻¹).measurable (continuous_const_mul h).measurable,
    soEvenHaarMeasure_map_mul_left k h, soEvenHaarMeasure_map_mul_right k h⁻¹]

/-! ### 2. Explicit `W(D_k)` Weyl Conjugators in `CompactSO (2 * k)` -/

private def soEvenBlockPermEquiv (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) where
  toFun a := ⟨2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2, by omega⟩
  invFun a := ⟨2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2, by omega⟩
  left_inv a := Fin.ext <| by
    dsimp
    have hd : (⟨(2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2, by omega⟩ : Fin k) = σ ⟨a.1 / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hm : (2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
    rw [hd, Equiv.symm_apply_apply, hm]; dsimp; omega
  right_inv a := Fin.ext <| by
    dsimp
    have hd : (⟨(2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2, by omega⟩ : Fin k) = σ.symm ⟨a.1 / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hm : (2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
    rw [hd, Equiv.apply_symm_apply, hm]; dsimp; omega

private lemma soEvenBlockPermEquiv_sign (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (soEvenBlockPermEquiv k σ) = 1 := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun a => (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨i, r⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun a => Fin.ext (by dsimp; omega) }
  let τ : Equiv.Perm (Fin k × Fin 2) := Equiv.prodCongr σ 1
  have hconj : soEvenBlockPermEquiv k σ = Equiv.permCongr e τ := by
    ext a; simp [soEvenBlockPermEquiv, e, τ]
  let σ0 : Equiv.Perm (Fin k × Fin 2) :=
    { toFun := fun p => if p.2 = 0 then (σ p.1, p.2) else p
      invFun := fun p => if p.2 = 0 then (σ.symm p.1, p.2) else p
      left_inv := fun ⟨i, r⟩ => by fin_cases r <;> simp
      right_inv := fun ⟨i, r⟩ => by fin_cases r <;> simp }
  let σ1 : Equiv.Perm (Fin k × Fin 2) :=
    { toFun := fun p => if p.2 = 1 then (σ p.1, p.2) else p
      invFun := fun p => if p.2 = 1 then (σ.symm p.1, p.2) else p
      left_inv := fun ⟨i, r⟩ => by fin_cases r <;> simp
      right_inv := fun ⟨i, r⟩ => by fin_cases r <;> simp }
  let sw : Equiv.Perm (Fin k × Fin 2) := Equiv.prodCongr 1 (Equiv.swap (0 : Fin 2) 1)
  have hmul : τ = σ0 * σ1 := Equiv.ext fun ⟨i, r⟩ => by fin_cases r <;> rfl
  have hsw : σ1 = sw * σ0 * sw⁻¹ := Equiv.ext fun ⟨i, r⟩ => by fin_cases r <;> rfl
  rw [hconj, Equiv.Perm.sign_permCongr, hmul, map_mul, hsw, map_mul, map_mul, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign sw) with hs | hs <;> simp [h0, hs]

/-- Explicit block-permutation conjugator in `CompactSO (2 * k)` implementing `θ ↦ θ ∘ σ`. -/
def soEvenWeylPerm (k : ℕ) (σ : Equiv.Perm (Fin k)) : CompactSO (2 * k) :=
  let π := soEvenBlockPermEquiv k σ
  let P : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ).submatrix π id
  ⟨⟨P, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have ht (l : Fin (2 * k)) : (if π i = l then (1 : ℝ) else 0) * (if π j = l then 1 else 0) =
        if l = π i then (if i = j then 1 else 0) else 0 := by
      by_cases h1 : l = π i
      · subst h1; by_cases h2 : i = j
        · subst h2; simp
        · simp [h2, show π j ≠ π i from fun h => h2 (π.injective h).symm]
      · simp [Ne.symm h1, h1]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩,
   by rw [show P.det = ((Equiv.Perm.sign π : ℤ) : ℝ) by simp [P, Matrix.det_permute], soEvenBlockPermEquiv_sign k σ]; simp⟩

/-- Explicit even sign-flip conjugator in `CompactSO (2 * k)` flipping an even number of `2 × 2` blocks. -/
def soEvenWeylFlips (k : ℕ) (ε : Fin k → Bool)
    (hε : Even (Finset.univ.filter (fun i : Fin k => ε i = true)).card) : CompactSO (2 * k) :=
  let d : Fin (2 * k) → ℝ := fun a => if a.1 % 2 = 1 ∧ ε ⟨a.1 / 2, by omega⟩ = true then -1 else 1
  ⟨⟨Matrix.diagonal d, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [show (fun a => d a * d a) = fun _ => 1 from funext fun a => by dsimp [d]; split_ifs <;> norm_num,
      Matrix.diagonal_one]⟩,
   by
    let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun a => (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
        left_inv := fun ⟨i, r⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun a => Fin.ext (by dsimp; omega) }
    rw [Matrix.det_diagonal, ← Equiv.prod_comp e, Fintype.prod_prod_type]
    have hblk (i : Fin k) : ∏ r : Fin 2, d (e (i, r)) = if ε i then (-1 : ℝ) else 1 := by
      simp only [Fin.prod_univ_two, e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero, d,
        show (2 * i.1) % 2 = 0 by omega, show (2 * i.1 + 1) % 2 = 1 by omega, zero_ne_one, false_and, ↓reduceIte,
        one_mul, true_and, show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
    simp_rw [hblk]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => ε i = true),
      Finset.prod_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2] : ∀ x ∈ _, _ = (-1 : ℝ)),
      Finset.prod_const, Finset.prod_eq_one (fun x hx => by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2]),
      mul_one, Even.neg_one_pow hε]⟩

/-- Full `W(D_k)` (`EvenSignedPerm k`) Weyl conjugator inside `CompactSO (2 * k)`. -/
def soEvenWeylConj (k : ℕ) (w : EvenSignedPerm k) : CompactSO (2 * k) :=
  soEvenWeylFlips k w.1.2 w.2 * soEvenWeylPerm k w.1.1

theorem soEvenWeylPerm_conj (k : ℕ) (σ : Equiv.Perm (Fin k)) (θ : Fin k → ℝ) :
    soEvenWeylPerm k σ * soEvenTorus k θ * (soEvenWeylPerm k σ)⁻¹ = soEvenTorus k (θ ∘ σ) :=
  Subtype.ext <| Subtype.ext <| by
    let π := soEvenBlockPermEquiv k σ
    change ((1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ).submatrix π id) * (soEvenTorus k θ).1.1 *
      ((1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ).submatrix π id)ᵀ = (soEvenTorus k (θ ∘ σ)).1.1
    ext a b; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hs (l : Fin (2 * k)) : ∑ m : Fin (2 * k), (if π a = m then (1 : ℝ) else 0) * (soEvenTorus k θ).1.1 m l =
        (soEvenTorus k θ).1.1 (π a) l := by
      rw [Finset.sum_eq_single (π a) (fun m _ hm => by rw [if_neg hm.symm, zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, one_mul]
    simp_rw [hs]
    rw [Finset.sum_eq_single (π b) (fun l _ hl => by rw [if_neg hl.symm, mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, mul_one]
    simp only [soEvenTorus_apply, π, soEvenBlockPermEquiv, Equiv.coe_fn_mk]
    have hda : (2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2 = (σ ⟨a.1 / 2, by omega⟩).1 := by omega
    have hdb : (2 * (σ ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) / 2 = (σ ⟨b.1 / 2, by omega⟩).1 := by omega
    have hma : (2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
    have hmb : (2 * (σ ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) % 2 = b.1 % 2 := by omega
    have hiff : (σ ⟨a.1 / 2, by omega⟩).1 = (σ ⟨b.1 / 2, by omega⟩).1 ↔ a.1 / 2 = b.1 / 2 :=
      ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => congrArg (fun x => (σ x).1) (Fin.ext h)⟩
    simp only [hda, hdb, hma, hmb, hiff, Function.comp_apply]

theorem soEvenWeylFlips_conj (k : ℕ) (ε : Fin k → Bool)
    (hε : Even (Finset.univ.filter (fun i : Fin k => ε i = true)).card) (θ : Fin k → ℝ) :
    soEvenWeylFlips k ε hε * soEvenTorus k θ * (soEvenWeylFlips k ε hε)⁻¹ =
      soEvenTorus k (fun i => if ε i then -θ i else θ i) :=
  Subtype.ext <| Subtype.ext <| by
    let d : Fin (2 * k) → ℝ := fun a => if a.1 % 2 = 1 ∧ ε ⟨a.1 / 2, by omega⟩ = true then -1 else 1
    change Matrix.diagonal d * (soEvenTorus k θ).1.1 * (Matrix.diagonal d)ᵀ = _
    rw [Matrix.diagonal_transpose]; ext a b; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, soEvenTorus_apply]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · rw [if_pos hdiv, if_pos hdiv]; set i : Fin k := ⟨a.1 / 2, by omega⟩
      have hadiv : (⟨a.1 / 2, by omega⟩ : Fin k) = i := rfl
      have hbdiv : (⟨b.1 / 2, by omega⟩ : Fin k) = i := Fin.ext hdiv.symm
      cases hεi : ε i
      · simp only [d, hadiv, hbdiv, hεi, Bool.false_eq_true, and_false, ↓reduceIte, one_mul, mul_one]
      · simp only [d, hadiv, hbdiv, hεi, and_true, ↓reduceIte]
        have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
        have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2, rot2SO, Real.cos_neg, Real.sin_neg]
    · simp [hdiv]

theorem soEvenWeylConj_conj (k : ℕ) (w : EvenSignedPerm k) (θ : Fin k → ℝ) :
    soEvenWeylConj k w * soEvenTorus k θ * (soEvenWeylConj k w)⁻¹ =
      soEvenTorus k (fun i => if w.1.2 i then -(θ (w.1.1 i)) else θ (w.1.1 i)) := by
  calc soEvenWeylConj k w * soEvenTorus k θ * (soEvenWeylConj k w)⁻¹
      = soEvenWeylFlips k w.1.2 w.2 * (soEvenWeylPerm k w.1.1 * soEvenTorus k θ * (soEvenWeylPerm k w.1.1)⁻¹) *
          (soEvenWeylFlips k w.1.2 w.2)⁻¹ := by simp only [soEvenWeylConj]; group
    _ = soEvenTorus k (fun i => if w.1.2 i then -(θ (w.1.1 i)) else θ (w.1.1 i)) := by
        rw [soEvenWeylPerm_conj, soEvenWeylFlips_conj]; rfl

/-! ### 3. Exact `SO(2k)` Conjugacy Separation via `charpoly` and `soEvenPfaffian` -/

lemma soEvenTorus_charpoly_map_complex (k : ℕ) (θ : Fin k → ℝ) :
    (soEvenTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSO 1 (θ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ i)))) := by
  rw [soEvenTorus_charpoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  have hsum : eSO 1 (θ i) + eSO (-1) (θ i) = algebraMap ℝ ℂ (2 * Real.cos (θ i)) := by
    change eSO 1 (θ i) + eSO (-1) (θ i) = ((2 * Real.cos (θ i) : ℝ) : ℂ); rw [eSO_add_inv_eq_cos]; push_cast; ring
  have hprod : eSO 1 (θ i) * eSO (-1) (θ i) = 1 := by rw [eSO_mul]; simp [eSO]
  rw [← hsum, map_add]
  have hcm : Polynomial.C (eSO 1 (θ i)) * Polynomial.C (eSO (-1) (θ i)) = 1 := by rw [← map_mul, hprod, map_one]
  linear_combination -hcm

private lemma soEven_exists_perm_cos_of_prod_eq :
    ∀ {k : ℕ} (θ φ : Fin k → ℝ),
      (∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSO 1 (θ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ i))))) =
      (∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSO 1 (φ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (φ i))))) →
      ∃ σ : Equiv.Perm (Fin k), ∀ i, Real.cos (φ i) = Real.cos (θ (σ i))
  | 0, _, _, _ => ⟨1, fun i => i.elim0⟩
  | k + 1, θ, φ, h => by
    have heval := congrArg (Polynomial.eval (eSO 1 (φ 0))) h
    simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [show (∏ i : Fin (k + 1), ((eSO 1 (φ 0) - eSO 1 (φ i)) * (eSO 1 (φ 0) - eSO (-1) (φ i)))) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ 0) (by simp), Finset.prod_eq_zero_iff] at heval
    obtain ⟨j, _, hj⟩ := heval
    have hpair : eSO 1 (φ 0) = eSO 1 (θ j) ∨ eSO 1 (φ 0) = eSO (-1) (θ j) := by
      rcases mul_eq_zero.mp hj with h1 | h1; exacts [Or.inl (sub_eq_zero.mp h1), Or.inr (sub_eq_zero.mp h1)]
    have hcos0 : Real.cos (φ 0) = Real.cos (θ j) := by
      have hre (t : ℝ) : (eSO 1 t).re = Real.cos t ∧ (eSO (-1) t).re = Real.cos t :=
        ⟨by rw [show eSO 1 t = Complex.exp ((t : ℂ) * Complex.I) by unfold eSO; simp, Complex.exp_mul_I]
            simp [← Complex.ofReal_cos, ← Complex.ofReal_sin],
         by rw [show eSO (-1) t = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) by unfold eSO; simp, Complex.exp_mul_I]
            simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]⟩
      rcases hpair with h1 | h1
      · have := congrArg Complex.re h1; rwa [(hre (φ 0)).1, (hre (θ j)).1] at this
      · have := congrArg Complex.re h1; rwa [(hre (φ 0)).1, (hre (θ j)).2] at this
    have hfac : (Polynomial.X - Polynomial.C (eSO 1 (θ j))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ j))) =
        (Polynomial.X - Polynomial.C (eSO 1 (φ 0))) * (Polynomial.X - Polynomial.C (eSO (-1) (φ 0))) := by
      rcases hpair with h1 | h1
      · rw [h1, show eSO (-1) (φ 0) = eSO (-1) (θ j) by rw [← star_eSO 1, ← star_eSO 1, h1]]
      · rw [← h1, ← show eSO (-1) (φ 0) = eSO 1 (θ j) by have hs := congrArg star h1; simpa [star_eSO] using hs, mul_comm]
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
    have hreidx : (∏ i : Fin (k + 1), ((Polynomial.X - Polynomial.C (eSO 1 (θ (τ i)))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ (τ i)))))) =
        ∏ i : Fin (k + 1), ((Polynomial.X - Polynomial.C (eSO 1 (φ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (φ i)))) := by
      rw [Equiv.prod_comp τ (fun i => (Polynomial.X - Polynomial.C (eSO 1 (θ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ i))))]; exact h
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show τ 0 = j by simp [τ], hfac] at hreidx
    obtain ⟨σ', hσ'⟩ := soEven_exists_perm_cos_of_prod_eq (fun i : Fin k => θ (τ i.succ)) (fun i => φ i.succ)
      (mul_left_cancel₀ (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)) hreidx)
    let lift : Equiv.Perm (Fin (k + 1)) := ⟨Fin.cases 0 (fun i => (σ' i).succ), Fin.cases 0 (fun i => (σ'.symm i).succ),
      fun i => Fin.cases rfl (fun l => by simp) i, fun i => Fin.cases rfl (fun l => by simp) i⟩
    exact ⟨lift.trans τ, fun i => Fin.cases (by simp [lift, τ, hcos0]) (fun l => by simpa [lift] using hσ' l) i⟩

/-- **Exact Conjugacy Separation for `CompactSO (2 * k)`:**
two elements `g₁, g₂ ∈ CompactSO (2 * k)` are conjugate iff they share both characteristic
polynomial and Pfaffian `soEvenPfaffian k`. -/
theorem soEven_conj_iff_charpoly_and_pfaffian_eq (k : ℕ) (g₁ g₂ : CompactSO (2 * k)) :
    (∃ h : CompactSO (2 * k), h * g₁ * h⁻¹ = g₂) ↔
      g₁.1.1.charpoly = g₂.1.1.charpoly ∧ soEvenPfaffian k g₁ = soEvenPfaffian k g₂ := by
  refine ⟨by rintro ⟨h, rfl⟩; exact ⟨(compactSO_charpoly_conj (2 * k) h g₁).symm, (soEvenPfaffian_conj k h g₁).symm⟩,
    fun ⟨hcp, hpf⟩ => ?_⟩
  obtain ⟨h₁, θ, hh₁⟩ := soEven_exists_conj_torus k g₁
  obtain ⟨h₂, φ, hh₂⟩ := soEven_exists_conj_torus k g₂
  have hT_cp : (soEvenTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ) =
      (soEvenTorus k φ).1.1.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← hh₁, ← hh₂, compactSO_charpoly_conj, compactSO_charpoly_conj, hcp]
  rw [soEvenTorus_charpoly_map_complex, soEvenTorus_charpoly_map_complex] at hT_cp
  obtain ⟨σ, hσ⟩ := soEven_exists_perm_cos_of_prod_eq θ φ hT_cp
  have hT_pf : soEvenPfaffian k (soEvenTorus k θ) = soEvenPfaffian k (soEvenTorus k φ) := by
    rw [← hh₁, ← hh₂, soEvenPfaffian_conj, soEvenPfaffian_conj, hpf]
  classical
  let ε₀ : Fin k → Bool := fun i => decide (Real.sin (θ (σ i)) ≠ Real.sin (φ i))
  have hsin_eq (i : Fin k) : Real.sin (if ε₀ i then -θ (σ i) else θ (σ i)) = Real.sin (φ i) := by
    have hc : Real.cos (θ (σ i)) = Real.cos (φ i) := (hσ i).symm
    have hsin_sq : Real.sin (θ (σ i)) ^ 2 = Real.sin (φ i) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (θ (σ i)); have h2 := Real.sin_sq_add_cos_sq (φ i); rw [hc] at h1; linarith
    by_cases hs : Real.sin (θ (σ i)) = Real.sin (φ i)
    · rw [if_neg (by simp [ε₀, hs])]; exact hs
    · have hneg : Real.sin (θ (σ i)) = -Real.sin (φ i) := (sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq).resolve_left hs
      rw [if_pos (by simp [ε₀, hs]), Real.sin_neg, hneg, neg_neg]
  have hε_exists : ∃ (ε : Fin k → Bool),
      Even (Finset.univ.filter (fun i : Fin k => ε i = true)).card ∧
      ∀ i : Fin k, rot2SO (if ε i then -θ (σ i) else θ (σ i)) = rot2SO (φ i) := by
    by_cases hev : Even (Finset.univ.filter (fun i : Fin k => ε₀ i = true)).card
    · refine ⟨ε₀, hev, fun i => Subtype.ext <| Subtype.ext <| by
        have hc : Real.cos (if ε₀ i then -θ (σ i) else θ (σ i)) = Real.cos (φ i) := by
          split_ifs <;> simp [Real.cos_neg, hσ i]
        simp [rot2SO, hc, hsin_eq i]⟩
    · have hodd : Odd (Finset.univ.filter (fun i : Fin k => ε₀ i = true)).card := Nat.not_even_iff_odd.mp hev
      have hprod_sin : ∏ i : Fin k, Real.sin (φ i) = -∏ i : Fin k, Real.sin (θ i) := by
        have hstep (i : Fin k) : Real.sin (φ i) = (if ε₀ i then (-1 : ℝ) else 1) * Real.sin (θ (σ i)) := by
          rw [← hsin_eq i]; cases h : ε₀ i <;> simp [Real.sin_neg]
        simp_rw [hstep, Finset.prod_mul_distrib, Equiv.prod_comp σ (fun j => Real.sin (θ j))]
        have hfl : (∏ i : Fin k, if ε₀ i then (-1 : ℝ) else 1) = -1 := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => ε₀ i = true),
            Finset.prod_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2] : ∀ x ∈ _, _ = (-1 : ℝ)),
            Finset.prod_const, Finset.prod_eq_one (fun x hx => by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2]),
            mul_one, Odd.neg_one_pow hodd]
        rw [hfl]; ring
      have hprod0 : ∏ i : Fin k, Real.sin (φ i) = 0 := by
        rw [soEvenPfaffian_torus, soEvenPfaffian_torus] at hT_pf
        have h2k : (-2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        have heq := mul_left_cancel₀ h2k hT_pf
        linarith
      obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
      let ε₁ : Fin k → Bool := Function.update ε₀ i₀ (!ε₀ i₀)
      have hev1 : Even (Finset.univ.filter (fun i : Fin k => ε₁ i = true)).card := by
        have hcard (ε : Fin k → Bool) : (Finset.univ.filter (fun j : Fin k => ε j = true)).card =
            (if ε i₀ = true then 1 else 0) + (Finset.univ.erase i₀ |>.filter (fun j => ε j = true)).card := by
          have hs : ∀ s : Finset (Fin k), (s.filter (fun j => ε j = true)).card = ∑ j ∈ s, if ε j = true then 1 else 0 :=
            fun _ => by simp [Finset.sum_boole]
          rw [hs, hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : (Finset.univ.erase i₀ |>.filter (fun j => ε₁ j = true)) =
            (Finset.univ.erase i₀ |>.filter (fun j => ε₀ j = true)) :=
          Finset.ext fun j => by
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨hne, hu⟩, h⟩ => ⟨⟨hne, hu⟩, by simpa [ε₁, Function.update_of_ne hne] using h⟩,
              fun ⟨⟨hne, hu⟩, h⟩ => ⟨⟨hne, hu⟩, by simpa [ε₁, Function.update_of_ne hne] using h⟩⟩
        rw [hcard ε₁, hrest]; rw [hcard ε₀] at hodd
        rcases hodd with ⟨m, hm⟩
        cases hb : ε₀ i₀
        · rw [hb] at hm; simp only [ε₁, Function.update_self, hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact ⟨m + 1, by omega⟩
        · rw [hb] at hm; simp only [ε₁, Function.update_self, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact ⟨m, by omega⟩
      refine ⟨ε₁, hev1, fun i => Subtype.ext <| Subtype.ext <| by
        have hc : Real.cos (if ε₁ i then -θ (σ i) else θ (σ i)) = Real.cos (φ i) := by
          split_ifs <;> simp [Real.cos_neg, hσ i]
        have hs : Real.sin (if ε₁ i then -θ (σ i) else θ (σ i)) = Real.sin (φ i) := by
          by_cases hi : i = i₀
          · subst hi
            have hs0 : Real.sin (θ (σ i)) = 0 := by
              have h1 := hsin_eq i; rw [hi₀] at h1; cases h : ε₀ i <;> simp [h, Real.sin_neg] at h1 <;> linarith
            rw [hi₀]; split_ifs <;> simp [Real.sin_neg, hs0]
          · simp only [ε₁, Function.update_of_ne hi]; exact hsin_eq i
        simp [rot2SO, hc, hs]⟩
  obtain ⟨ε, hε, hrot⟩ := hε_exists
  let P : CompactSO (2 * k) := soEvenWeylConj k ⟨(σ, ε), hε⟩
  have hP : P * soEvenTorus k θ * P⁻¹ = soEvenTorus k φ := by
    rw [soEvenWeylConj_conj]; refine Subtype.ext <| Subtype.ext <| by
      ext a b; simp only [soEvenTorus_apply]
      by_cases hdiv : a.1 / 2 = b.1 / 2
      · rw [if_pos hdiv, if_pos hdiv, hrot ⟨a.1 / 2, by omega⟩]
      · simp [hdiv]
  exact ⟨h₂⁻¹ * P * h₁, by
    calc (h₂⁻¹ * P * h₁) * g₁ * (h₂⁻¹ * P * h₁)⁻¹ = h₂⁻¹ * (P * (h₁ * g₁ * h₁⁻¹) * P⁻¹) * h₂ := by group
      _ = h₂⁻¹ * (h₂ * g₂ * h₂⁻¹) * h₂ := by rw [hh₁, hP, hh₂]
      _ = g₂ := by group⟩

/-! ### 4. Real Elementary Symmetric Eigenvalue Class Functions on `CompactSO (2 * k)` -/

/-- Elementary symmetric eigenvalue functions `e_{r+1}(g)` and `e_r(g)` on `CompactSO (2 * k)`. -/
def soEvenElemSymm (k : ℕ) (r : Fin k) (g : CompactSO (2 * k)) : ℂ :=
  (-1 : ℂ) ^ (r.1 + 1) * ((g.1.1.charpoly.coeff (2 * k - 1 - r.1) : ℝ) : ℂ)

def soEvenElemSymmNat (k : ℕ) (g : CompactSO (2 * k)) (r : ℕ) : ℂ :=
  if r ≤ 2 * k then (-1 : ℂ) ^ r * ((g.1.1.charpoly.coeff (2 * k - r) : ℝ) : ℂ) else 0

theorem soEvenElemSymm_conj (k : ℕ) (r : Fin k) (h g : CompactSO (2 * k)) :
    soEvenElemSymm k r (h * g * h⁻¹) = soEvenElemSymm k r g := by
  simp only [soEvenElemSymm, compactSO_charpoly_conj]

lemma soEvenElemSymmNat_conj (k : ℕ) (h g : CompactSO (2 * k)) (r : ℕ) :
    soEvenElemSymmNat k (h * g * h⁻¹) r = soEvenElemSymmNat k g r := by
  simp only [soEvenElemSymmNat, compactSO_charpoly_conj]

theorem soEvenElemSymm_star (k : ℕ) (r : Fin k) (g : CompactSO (2 * k)) :
    star (soEvenElemSymm k r g) = soEvenElemSymm k r g := by
  simp [soEvenElemSymm]

theorem continuous_soEvenElemSymm (k : ℕ) (r : Fin k) : Continuous (soEvenElemSymm k r) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (continuous_soCharpoly_coeff (2 * k) (2 * k - 1 - r.1)))

lemma continuous_soEvenElemSymmNat (k r : ℕ) : Continuous (fun g : CompactSO (2 * k) => soEvenElemSymmNat k g r) :=
  if hr : r ≤ 2 * k then by
    simp only [soEvenElemSymmNat, hr, ↓reduceIte]
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_soCharpoly_coeff (2 * k) (2 * k - r)))
  else by simp only [soEvenElemSymmNat, hr, ↓reduceIte]; exact continuous_const

lemma soEvenElemSymm_eq_nat (k : ℕ) (r : Fin k) (g : CompactSO (2 * k)) :
    soEvenElemSymm k r g = soEvenElemSymmNat k g (r.1 + 1) := by
  simp only [soEvenElemSymm, soEvenElemSymmNat, show r.1 + 1 ≤ 2 * k by omega, ↓reduceIte,
    show 2 * k - (r.1 + 1) = 2 * k - 1 - r.1 by omega]

abbrev SOEvenEigIdx (k : ℕ) := Fin k ⊕ Fin k
def soEvenEigVal (k : ℕ) (θ : Fin k → ℝ) : SOEvenEigIdx k → ℂ
  | Sum.inl i => eSO 1 (θ i)
  | Sum.inr i => eSO (-1) (θ i)

private lemma soEvenProd_X_sub_C_coeff {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) :
    ∀ r ≤ S.card, (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).coeff (S.card - r) =
      (-1 : ℂ) ^ r * soFinsetElemSymm S x r := by
  refine Finset.induction_on S
    (fun r hr => by have hr0 : r = 0 := Nat.le_zero.mp (by simpa using hr); subst hr0; simp [soFinsetElemSymm])
    fun a s ha ih r hr => ?_
  have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).natDegree ≤ s.card :=
    (Polynomial.natDegree_prod_le _ _).trans_eq (by simp)
  rw [Finset.card_insert_of_notMem ha] at hr ⊢
  rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases r with
  | zero =>
    have hc0 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Nat.sub_zero, Polynomial.coeff_X_mul, hc0, mul_zero, sub_zero, show s.card = s.card - 0 by rfl,
      ih 0 (Nat.zero_le _)]; simp [soFinsetElemSymm]
  | succ r =>
    by_cases hlast : r = s.card
    · subst hlast
      have h0 : soFinsetElemSymm s x (s.card + 1) = 0 := by
        simp [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self s.card)]
      rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub, show (0 : ℕ) = s.card - s.card by omega,
        ih s.card le_rfl, soFinsetElemSymm_insert ha, h0, zero_add, pow_succ]; ring
    · rw [show s.card + 1 - (r + 1) = (s.card - (r + 1)) + 1 by omega, Polynomial.coeff_X_mul,
        ih (r + 1) (by omega), show (s.card - (r + 1)) + 1 = s.card - r by omega, ih r (by omega),
        soFinsetElemSymm_insert ha, pow_succ]; ring

lemma soEvenElemSymmNat_torus (k : ℕ) (θ : Fin k → ℝ) (r : ℕ) :
    soEvenElemSymmNat k (soEvenTorus k θ) r = soFinsetElemSymm Finset.univ (soEvenEigVal k θ) r := by
  have hcard : (Finset.univ : Finset (SOEvenEigIdx k)).card = 2 * k := by simp [Fintype.card_sum, two_mul]
  have hprod : (soEvenTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ) =
      ∏ a : SOEvenEigIdx k, (Polynomial.X - Polynomial.C (soEvenEigVal k θ a)) := by
    rw [soEvenTorus_charpoly_map_complex]
    conv_rhs => rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    rfl
  unfold soEvenElemSymmNat; by_cases hr : r ≤ 2 * k
  · rw [if_pos hr]
    have hc : (((soEvenTorus k θ).1.1.charpoly.coeff (2 * k - r) : ℝ) : ℂ) =
        ((soEvenTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ)).coeff (2 * k - r) := by simp [Polynomial.coeff_map]
    rw [hc, hprod]
    have hcoeff := soEvenProd_X_sub_C_coeff (Finset.univ : Finset (SOEvenEigIdx k)) (soEvenEigVal k θ) r (by omega)
    rw [hcard] at hcoeff; rw [hcoeff, ← mul_assoc, ← mul_pow]; norm_num
  · rw [if_neg hr]; symm
    simp [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Finset.univ : Finset (SOEvenEigIdx k)).card < r by omega)]

lemma soEvenFinsetElemSymm_pair_palin {k : ℕ} (S : Finset (Fin k)) (θ : Fin k → ℝ) (p : ℕ) (hp : p ≤ 2 * S.card) :
    let T : Finset (SOEvenEigIdx k) := S.image Sum.inl ∪ S.image Sum.inr
    soFinsetElemSymm T (soEvenEigVal k θ) (2 * S.card - p) = soFinsetElemSymm T (soEvenEigVal k θ) p := by
  intro T
  let sw : SOEvenEigIdx k → SOEvenEigIdx k | Sum.inl i => Sum.inr i | Sum.inr i => Sum.inl i
  have hsw_inv : ∀ a, sw (sw a) = a := fun a => by rcases a with i | i <;> rfl
  have hsw_inj : Function.Injective sw := fun a b h => by simpa [hsw_inv] using congrArg sw h
  have hdisj : Disjoint (S.image (Sum.inl : Fin k → SOEvenEigIdx k)) (S.image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hTcard : T.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, two_mul]
  have hTsw : ∀ a, a ∈ T ↔ sw a ∈ T := fun a => by rcases a with i | i <;> simp [T, sw, Finset.mem_union, Finset.mem_image]
  have hval_sw (a : SOEvenEigIdx k) : soEvenEigVal k θ a * soEvenEigVal k θ (sw a) = 1 := by
    rcases a with i | i
    · change eSO 1 (θ i) * eSO (-1) (θ i) = 1; rw [eSO_mul]; simp [eSO]
    · change eSO (-1) (θ i) * eSO 1 (θ i) = 1; rw [eSO_mul]; simp [eSO]
  have hne (a : SOEvenEigIdx k) : soEvenEigVal k θ a ≠ 0 := by
    rcases a with i | i; exacts [Complex.exp_ne_zero _, Complex.exp_ne_zero _]
  have hTprod : ∏ a ∈ T, soEvenEigVal k θ a = 1 := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr_injective h), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hval_sw (Sum.inl i)
  unfold soFinsetElemSymm
  refine Finset.sum_bij (fun I _ => (T \ I).image sw) ?_ ?_ ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (hTsw b).mp (Finset.sdiff_subset hb)
    · rw [Finset.card_image_of_injective _ hsw_inj, Finset.card_sdiff, Finset.inter_eq_left.mpr hI.1, hTcard, hI.2]; omega
  · intro I hI J hJ h; have hs := Finset.image_injective hsw_inj h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hI).1,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hJ).1] using congrArg (fun K => T \ K) hs
  · intro J hJ; rw [Finset.mem_powersetCard] at hJ
    have hJsw : J.image sw ⊆ T := fun a ha => by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (hTsw b).mp (hJ.1 hb)
    refine ⟨T \ J.image sw, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJsw, Finset.card_image_of_injective _ hsw_inj, hTcard, hJ.2]⟩, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self hJsw]; ext a; simp only [Finset.mem_image]
    exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by rw [← hba, ← hcb, hsw_inv]; exact hc, fun ha => ⟨sw a, ⟨a, ha, rfl⟩, hsw_inv a⟩⟩
  · intro I hI; rw [Finset.prod_image (fun _ _ _ _ h => hsw_inj h)]
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun a _ => hne a)
    rw [Finset.prod_sdiff (Finset.mem_powersetCard.mp hI).1, hTprod, ← Finset.prod_mul_distrib]
    exact (Finset.prod_eq_one fun a _ => hval_sw a).symm

lemma soEvenElemSymmNat_palin (k : ℕ) (g : CompactSO (2 * k)) (r : ℕ) (hr : r ≤ 2 * k) :
    soEvenElemSymmNat k g (2 * k - r) = soEvenElemSymmNat k g r := by
  obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k g
  rw [← soEvenElemSymmNat_conj k h g (2 * k - r), ← soEvenElemSymmNat_conj k h g r, hh,
    soEvenElemSymmNat_torus, soEvenElemSymmNat_torus]
  have huniv : ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr) =
      (Finset.univ : Finset (SOEvenEigIdx k)) := by ext a; rcases a with i | i <;> simp
  simpa [huniv, Fintype.card_fin] using soEvenFinsetElemSymm_pair_palin (Finset.univ : Finset (Fin k)) θ r (by simpa using hr)

/-- The `k` real class functions `(soEvenElemSymm k r g)_{r : Fin k}` uniquely determine `g.1.1.charpoly`. -/
theorem soEvenElemSymm_eq_iff_charpoly_eq (k : ℕ) (g₁ g₂ : CompactSO (2 * k)) :
    (∀ r : Fin k, soEvenElemSymm k r g₁ = soEvenElemSymm k r g₂) ↔ g₁.1.1.charpoly = g₂.1.1.charpoly := by
  have hdeg (g : CompactSO (2 * k)) : g.1.1.charpoly.natDegree = 2 * k := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hlead (g : CompactSO (2 * k)) : g.1.1.charpoly.coeff (2 * k) = 1 := by
    have hm := (Matrix.charpoly_monic g.1.1).leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at hm
  refine ⟨fun h => ?_, fun h r => by simp [soEvenElemSymm, h]⟩; ext m
  by_cases hmgt : 2 * k < m
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmgt)]
  · apply Complex.ofReal_injective
    have hcoeff (g : CompactSO (2 * k)) : ((g.1.1.charpoly.coeff m : ℝ) : ℂ) =
        (-1 : ℂ) ^ (2 * k - m) * soEvenElemSymmNat k g (2 * k - m) := by
      simp only [soEvenElemSymmNat, show 2 * k - m ≤ 2 * k by omega, ↓reduceIte,
        show 2 * k - (2 * k - m) = m by omega, ← mul_assoc, ← mul_pow]; norm_num
    rw [hcoeff g₁, hcoeff g₂]; congr 1
    by_cases hm0 : m = 0
    · subst hm0; rw [soEvenElemSymmNat_palin k g₁ 0 (by omega), soEvenElemSymmNat_palin k g₂ 0 (by omega)]
      simp [soEvenElemSymmNat, hlead g₁, hlead g₂]
    · by_cases hmeq : m = 2 * k
      · subst hmeq; simp [soEvenElemSymmNat, hlead g₁, hlead g₂]
      · by_cases hhi : k ≤ m
        · let r : Fin k := ⟨2 * k - 1 - m, by omega⟩
          have hr := h r; rw [soEvenElemSymm_eq_nat, soEvenElemSymm_eq_nat] at hr
          rwa [show r.1 + 1 = 2 * k - m by dsimp [r]; omega] at hr
        · rw [soEvenElemSymmNat_palin k g₁ m (by omega), soEvenElemSymmNat_palin k g₂ m (by omega)]
          let r : Fin k := ⟨m - 1, by omega⟩
          have hr := h r; rw [soEvenElemSymm_eq_nat, soEvenElemSymm_eq_nat] at hr
          rwa [show r.1 + 1 = m by dsimp [r]; omega] at hr

theorem soEven_conj_iff_elemSymm_and_pfaffian_eq (k : ℕ) (g₁ g₂ : CompactSO (2 * k)) :
    (∃ h : CompactSO (2 * k), h * g₁ * h⁻¹ = g₂) ↔
      (∀ r : Fin k, soEvenElemSymm k r g₁ = soEvenElemSymm k r g₂) ∧
        soEvenPfaffian k g₁ = soEvenPfaffian k g₂ := by
  rw [soEven_conj_iff_charpoly_and_pfaffian_eq, soEvenElemSymm_eq_iff_charpoly_eq]

end
end EverythingIsALie.CompactLie