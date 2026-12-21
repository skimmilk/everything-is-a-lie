/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOOddConjugacy

/-!
# All-Rank Compact `SO(2k + 1)` Weyl Group Conjugators and Characteristic-Polynomial Separation

Establishes the Weyl conjugator and conjugacy-class separation layer for `CompactSO (2 * k + 1)`:
1. Explicit `W(B_k)` Weyl conjugators (`soOddWeylPerm`, `soOddWeylFlips`, `soOddWeylFlip`,
   `soOddWeylConj`) inside `CompactSO (2 * k + 1)`.
2. Characteristic polynomials of `soEvenTorus k θ` and `soOddTorus k θ`, and conjugacy-class
   separation `soOdd_conj_iff_charpoly_eq`.
3. Real-valued elementary symmetric class functions `soOddElemSymm k r` and `soOddElemSymmNat k`,
   palindromicity `soOddElemSymmNat_palin`, and `soOddElemSymm_eq_iff_charpoly_eq`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

/-! ### 1. Explicit `W(B_k)` Weyl Conjugators in `CompactSO (2 * k + 1)` -/

private def blockPermEquiv (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k + 1)) where
  toFun a := if h : a.1 < 2 * k then ⟨2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2, by omega⟩ else a
  invFun a := if h : a.1 < 2 * k then ⟨2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2, by omega⟩ else a
  left_inv a := by
    by_cases h : a.1 < 2 * k
    · simp only [h, ↓reduceDIte, show 2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2 < 2 * k by omega]
      apply Fin.ext; dsimp
      have hd : (⟨(2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2, by omega⟩ : Fin k) = σ ⟨a.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hm : (2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
      rw [hd, Equiv.symm_apply_apply, hm]; dsimp; omega
    · simp [h]
  right_inv a := by
    by_cases h : a.1 < 2 * k
    · simp only [h, ↓reduceDIte, show 2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2 < 2 * k by omega]
      apply Fin.ext; dsimp
      have hd : (⟨(2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2, by omega⟩ : Fin k) = σ.symm ⟨a.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hm : (2 * (σ.symm ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
      rw [hd, Equiv.apply_symm_apply, hm]; dsimp; omega
    · simp [h]

private lemma blockPermEquiv_sign (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm.sign (blockPermEquiv k σ) = 1 := by
  let e : (Fin k × Fin 2) ⊕ Fin 1 ≃ Fin (2 * k + 1) :=
    { toFun := fun x => match x with | Sum.inl (i, r) => ⟨2 * i.1 + r.1, by omega⟩ | Sum.inr _ => ⟨2 * k, by omega⟩
      invFun := fun a => if h : a.1 < 2 * k then Sum.inl (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩) else Sum.inr 0
      left_inv := fun x => by
        rcases x with ⟨i, r⟩ | z
        · simp only [show 2 * i.1 + r.1 < 2 * k by omega, ↓reduceDIte]; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · simp [Fin.eq_zero z]
      right_inv := fun a => by by_cases h : a.1 < 2 * k <;> simp only [h, ↓reduceDIte] <;> exact Fin.ext (by dsimp; omega) }
  let τ : Equiv.Perm ((Fin k × Fin 2) ⊕ Fin 1) := Equiv.sumCongr (Equiv.prodCongr σ 1) 1
  have hconj : blockPermEquiv k σ = Equiv.permCongr e τ := by
    ext a; simp only [Equiv.permCongr_apply]; by_cases h : a.1 < 2 * k <;> simp [blockPermEquiv, e, τ, h]; omega
  let σ0 : Equiv.Perm ((Fin k × Fin 2) ⊕ Fin 1) :=
    { toFun := fun x => match x with | Sum.inl (i, r) => if r = 0 then Sum.inl (σ i, r) else Sum.inl (i, r) | y => y
      invFun := fun x => match x with | Sum.inl (i, r) => if r = 0 then Sum.inl (σ.symm i, r) else Sum.inl (i, r) | y => y
      left_inv := fun x => by rcases x with ⟨i, r⟩ | z; { fin_cases r <;> simp }; { rfl }
      right_inv := fun x => by rcases x with ⟨i, r⟩ | z; { fin_cases r <;> simp }; { rfl } }
  let σ1 : Equiv.Perm ((Fin k × Fin 2) ⊕ Fin 1) :=
    { toFun := fun x => match x with | Sum.inl (i, r) => if r = 1 then Sum.inl (σ i, r) else Sum.inl (i, r) | y => y
      invFun := fun x => match x with | Sum.inl (i, r) => if r = 1 then Sum.inl (σ.symm i, r) else Sum.inl (i, r) | y => y
      left_inv := fun x => by rcases x with ⟨i, r⟩ | z; { fin_cases r <;> simp }; { rfl }
      right_inv := fun x => by rcases x with ⟨i, r⟩ | z; { fin_cases r <;> simp }; { rfl } }
  let sw : Equiv.Perm ((Fin k × Fin 2) ⊕ Fin 1) := Equiv.sumCongr (Equiv.prodCongr 1 (Equiv.swap (0 : Fin 2) 1)) 1
  have hmul : τ = σ0 * σ1 := by
    ext x; rcases x with ⟨i, r⟩ | z
    · fin_cases r <;> simp [τ, σ0, σ1]
    · simp [τ, σ0, σ1]
  have hsw : σ1 = sw * σ0 * sw⁻¹ := by
    ext x; rcases x with ⟨i, r⟩ | z
    · fin_cases r <;> simp [σ0, σ1, sw, Equiv.Perm.one_def]
    · simp [σ0, σ1, sw, Equiv.Perm.one_def]
  rw [hconj, Equiv.Perm.sign_permCongr, hmul, map_mul, hsw, map_mul, map_mul, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h0 | h0 <;> rcases Int.units_eq_one_or (Equiv.Perm.sign sw) with hs | hs <;> simp [h0, hs]

/-- Explicit Weyl block-permutation conjugator in `CompactSO (2 * k + 1)` implementing `θ ↦ θ ∘ σ`. -/
def soOddWeylPerm (k : ℕ) (σ : Equiv.Perm (Fin k)) : CompactSO (2 * k + 1) :=
  let π := blockPermEquiv k σ
  let P : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ := (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ).submatrix π id
  ⟨⟨P, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have ht (l : Fin (2 * k + 1)) : (if π i = l then (1 : ℝ) else 0) * (if π j = l then 1 else 0) = if l = π i then (if i = j then 1 else 0) else 0 := by
      by_cases h1 : l = π i
      · subst h1; by_cases h2 : i = j
        · subst h2; simp
        · simp [h2, show π j ≠ π i from fun h => h2 (π.injective h).symm]
      · simp [Ne.symm h1, h1]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩,
   by rw [show P.det = ((Equiv.Perm.sign π : ℤ) : ℝ) by simp [P, Matrix.det_permute], blockPermEquiv_sign k σ]; simp⟩

/-- Explicit Weyl sign-flip conjugator in `CompactSO (2 * k + 1)` flipping every block `i` with `ε i = true`. -/
def soOddWeylFlips (k : ℕ) (ε : Fin k → Bool) : CompactSO (2 * k + 1) :=
  let sgn : ℝ := ∏ i : Fin k, if ε i then (-1 : ℝ) else 1
  let d : Fin (2 * k + 1) → ℝ := fun a =>
    if h : a.1 < 2 * k then if a.1 % 2 = 1 ∧ ε ⟨a.1 / 2, by omega⟩ = true then -1 else 1 else sgn
  ⟨⟨Matrix.diagonal d, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [show (fun a => d a * d a) = fun _ => 1 from funext fun a => by
      by_cases ha : a.1 < 2 * k
      · simp only [d, ha, ↓reduceDIte]; split_ifs <;> norm_num
      · simp only [d, ha, ↓reduceDIte, sgn, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by cases ε i <;> norm_num,
      Matrix.diagonal_one]⟩,
   by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨2 * k, by omega⟩)]
    have hlast : d ⟨2 * k, by omega⟩ = sgn := by simp [d]
    have hrest : ∏ a ∈ Finset.univ.erase (⟨2 * k, by omega⟩ : Fin (2 * k + 1)), d a = sgn := by
      have h1 : ∏ a ∈ Finset.univ.erase (⟨2 * k, by omega⟩ : Fin (2 * k + 1)), d a = ∏ a : Fin (2 * k), d ⟨a.1, by omega⟩ :=
        Finset.prod_bij (fun a ha => ⟨a.1, by have : a.1 ≠ 2 * k := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h); omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
      let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
          invFun := fun a => (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun ⟨i, r⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun a => Fin.ext (by dsimp; omega) }
      rw [h1, ← Equiv.prod_comp e, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.prod_univ_two, e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero, d,
        show 2 * i.1 < 2 * k by omega, show 2 * i.1 + 1 < 2 * k by omega, ↓reduceDIte,
        show (2 * i.1) % 2 = 0 by omega, show (2 * i.1 + 1) % 2 = 1 by omega, zero_ne_one, false_and, ↓reduceIte, one_mul, true_and,
        show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
    rw [hlast, hrest]; simp only [sgn, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by cases ε i <;> norm_num⟩

/-- Single-coordinate Weyl sign-flip conjugator `θ_r ↦ -θ_r` in `CompactSO (2 * k + 1)`. -/
def soOddWeylFlip (k : ℕ) (r : Fin k) : CompactSO (2 * k + 1) := soOddWeylFlips k fun i => decide (i = r)
/-- Full hyperoctahedral Weyl conjugator in `CompactSO (2 * k + 1)` for `w : SignedPerm k`. -/
def soOddWeylConj (k : ℕ) (w : SignedPerm k) : CompactSO (2 * k + 1) := soOddWeylFlips k w.2 * soOddWeylPerm k w.1

theorem soOddWeylPerm_conj (k : ℕ) (σ : Equiv.Perm (Fin k)) (θ : Fin k → ℝ) :
    soOddWeylPerm k σ * soOddTorus k θ * (soOddWeylPerm k σ)⁻¹ = soOddTorus k (θ ∘ σ) :=
  Subtype.ext <| Subtype.ext <| by
    let π := blockPermEquiv k σ
    change ((1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ).submatrix π id) * (soOddTorus k θ).1.1 *
      ((1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ).submatrix π id)ᵀ = (soOddTorus k (θ ∘ σ)).1.1
    ext a b; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hs (l : Fin (2 * k + 1)) : ∑ m : Fin (2 * k + 1), (if π a = m then (1 : ℝ) else 0) * (soOddTorus k θ).1.1 m l = (soOddTorus k θ).1.1 (π a) l := by
      rw [Finset.sum_eq_single (π a) (fun m _ hm => by rw [if_neg hm.symm, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, one_mul]
    simp_rw [hs]; rw [Finset.sum_eq_single (π b) (fun l _ hl => by rw [if_neg hl.symm, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, mul_one]
    simp only [soOddTorus_apply, π, blockPermEquiv, Equiv.coe_fn_mk]
    by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k
    · simp only [ha, hb, ↓reduceDIte, show 2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2 < 2 * k by omega,
        show 2 * (σ ⟨b.1 / 2, by omega⟩).1 + b.1 % 2 < 2 * k by omega, soEvenTorus_apply]
      have hda : (2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2 = (σ ⟨a.1 / 2, by omega⟩).1 := by omega
      have hdb : (2 * (σ ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) / 2 = (σ ⟨b.1 / 2, by omega⟩).1 := by omega
      have hma : (2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
      have hmb : (2 * (σ ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) % 2 = b.1 % 2 := by omega
      have hiff : (σ ⟨a.1 / 2, by omega⟩).1 = (σ ⟨b.1 / 2, by omega⟩).1 ↔ a.1 / 2 = b.1 / 2 :=
        ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => congrArg (fun x => (σ x).1) (Fin.ext h)⟩
      simp only [hda, hdb, hma, hmb, hiff, Function.comp_apply]
    · simp only [ha, hb, ↓reduceDIte, show 2 * (σ ⟨a.1 / 2, by omega⟩).1 + a.1 % 2 < 2 * k by omega]
    · simp only [ha, hb, ↓reduceDIte, show ¬(2 * (σ ⟨b.1 / 2, by omega⟩).1 + b.1 % 2 = 2 * k) by omega, show ¬(b.1 = 2 * k) by omega, ↓reduceIte]
    · simp only [ha, hb, ↓reduceDIte]

theorem soOddWeylFlips_conj (k : ℕ) (ε : Fin k → Bool) (θ : Fin k → ℝ) :
    soOddWeylFlips k ε * soOddTorus k θ * (soOddWeylFlips k ε)⁻¹ = soOddTorus k (fun i => if ε i then -θ i else θ i) :=
  Subtype.ext <| Subtype.ext <| by
    let sgn : ℝ := ∏ i : Fin k, if ε i then (-1 : ℝ) else 1
    let d : Fin (2 * k + 1) → ℝ := fun a =>
      if h : a.1 < 2 * k then if a.1 % 2 = 1 ∧ ε ⟨a.1 / 2, by omega⟩ = true then -1 else 1 else sgn
    change Matrix.diagonal d * (soOddTorus k θ).1.1 * (Matrix.diagonal d)ᵀ = _
    rw [Matrix.diagonal_transpose]; ext a b; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, soOddTorus_apply]
    by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k
    · simp only [ha, hb, ↓reduceDIte, soEvenTorus_apply]
      by_cases hdiv : a.1 / 2 = b.1 / 2
      · rw [if_pos hdiv, if_pos hdiv]; set i : Fin k := ⟨a.1 / 2, by omega⟩
        have hadiv : (⟨a.1 / 2, by omega⟩ : Fin k) = i := rfl
        have hbdiv : (⟨b.1 / 2, by omega⟩ : Fin k) = i := Fin.ext hdiv.symm
        cases hε : ε i
        · simp only [d, ha, hb, ↓reduceDIte, hadiv, hbdiv, hε, Bool.false_eq_true, and_false, ↓reduceIte, one_mul, mul_one]
        · simp only [d, ha, hb, ↓reduceDIte, hadiv, hbdiv, hε, and_true, ↓reduceIte]
          have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
          have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2, rot2SO, Real.cos_neg, Real.sin_neg]
      · simp [hdiv]
    · simp [ha, hb]
    · simp only [ha, ↓reduceDIte, show ¬(b.1 = 2 * k) by omega, ↓reduceIte, mul_zero, zero_mul]
    · simp only [ha, ↓reduceDIte, show b.1 = 2 * k by omega, ↓reduceIte, d, lt_self_iff_false, mul_one, sgn]
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by cases ε i <;> norm_num

theorem soOddWeylFlip_conj (k : ℕ) (r : Fin k) (θ : Fin k → ℝ) :
    soOddWeylFlip k r * soOddTorus k θ * (soOddWeylFlip k r)⁻¹ = soOddTorus k (Function.update θ r (-θ r)) := by
  rw [soOddWeylFlip, soOddWeylFlips_conj]; congr 1; funext i; by_cases h : i = r <;> simp [h]

theorem soOddWeylConj_conj (k : ℕ) (w : SignedPerm k) (θ : Fin k → ℝ) :
    soOddWeylConj k w * soOddTorus k θ * (soOddWeylConj k w)⁻¹ = soOddTorus k (fun i => if w.2 i then -(θ (w.1 i)) else θ (w.1 i)) := by
  calc soOddWeylConj k w * soOddTorus k θ * (soOddWeylConj k w)⁻¹
      = soOddWeylFlips k w.2 * (soOddWeylPerm k w.1 * soOddTorus k θ * (soOddWeylPerm k w.1)⁻¹) * (soOddWeylFlips k w.2)⁻¹ := by simp only [soOddWeylConj]; group
    _ = soOddTorus k (fun i => if w.2 i then -(θ (w.1 i)) else θ (w.1 i)) := by rw [soOddWeylPerm_conj, soOddWeylFlips_conj]; rfl

/-! ### 2. Characteristic-Polynomial Separation and Real Elementary Symmetric Class Functions -/

lemma compactSO_charpoly_conj (n : ℕ) (h g : CompactSO n) : (h * g * h⁻¹).1.1.charpoly = g.1.1.charpoly := by
  change (h.1.1 * g.1.1 * h.1.1ᵀ).charpoly = g.1.1.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, orth_T_mul h.1, Matrix.one_mul]

private lemma rot2SO_charpoly (t : ℝ) : (rot2SO t).1.1.charpoly = Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos t) * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two]
  simp only [rot2SO, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two]
  rw [show Real.cos t * Real.cos t - -Real.sin t * Real.sin t = 1 by linear_combination Real.cos_sq_add_sin_sq t,
    show Real.cos t + Real.cos t = 2 * Real.cos t by ring, map_one]

lemma soEvenTorus_charpoly : ∀ (k : ℕ) (θ : Fin k → ℝ),
    (soEvenTorus k θ).1.1.charpoly = ∏ i : Fin k, (Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos (θ i)) * Polynomial.X + 1)
  | 0, _ => by simp [soEvenTorus, Matrix.charpoly_isEmpty]
  | k + 1, θ => by
    change ((Matrix.fromBlocks (soEvenTorus k (Fin.init θ)).1.1 0 0 (rot2SO (θ (Fin.last k))).1.1).reindex finSumFinEquiv finSumFinEquiv).charpoly = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, soEvenTorus_charpoly, rot2SO_charpoly, Fin.prod_univ_castSucc]; rfl

lemma soOddTorus_charpoly (k : ℕ) (θ : Fin k → ℝ) :
    (soOddTorus k θ).1.1.charpoly = (Polynomial.X - 1) * ∏ i : Fin k, (Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos (θ i)) * Polynomial.X + 1) := by
  change ((Matrix.fromBlocks (soEvenTorus k θ).1.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).reindex finSumFinEquiv finSumFinEquiv).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, soEvenTorus_charpoly, Matrix.charpoly_one, Fintype.card_fin, pow_one, mul_comm]

lemma soOddTorus_charpoly_map_complex (k : ℕ) (θ : Fin k → ℝ) :
    (soOddTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ) =
      (Polynomial.X - 1) * ∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSO 1 (θ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ i)))) := by
  rw [soOddTorus_charpoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  have hsum : eSO 1 (θ i) + eSO (-1) (θ i) = algebraMap ℝ ℂ (2 * Real.cos (θ i)) := by
    change eSO 1 (θ i) + eSO (-1) (θ i) = ((2 * Real.cos (θ i) : ℝ) : ℂ); rw [eSO_add_inv_eq_cos]; push_cast; ring
  have hprod : eSO 1 (θ i) * eSO (-1) (θ i) = 1 := by rw [eSO_mul]; simp [eSO]
  rw [← hsum, map_add]; have hcm : Polynomial.C (eSO 1 (θ i)) * Polynomial.C (eSO (-1) (θ i)) = 1 := by rw [← map_mul, hprod, map_one]
  linear_combination -hcm

private lemma exists_perm_cos_of_prod_eq :
    ∀ {k : ℕ} (θ φ : Fin k → ℝ),
      (∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSO 1 (θ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ i))))) =
      (∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSO 1 (φ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (φ i))))) →
      ∃ σ : Equiv.Perm (Fin k), ∀ i, Real.cos (φ i) = Real.cos (θ (σ i))
  | 0, _, _, _ => ⟨1, fun i => i.elim0⟩
  | k + 1, θ, φ, h => by
    have heval := congrArg (Polynomial.eval (eSO 1 (φ 0))) h
    simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [show (∏ i : Fin (k + 1), ((eSO 1 (φ 0) - eSO 1 (φ i)) * (eSO 1 (φ 0) - eSO (-1) (φ i)))) = 0 from Finset.prod_eq_zero (Finset.mem_univ 0) (by simp), Finset.prod_eq_zero_iff] at heval
    obtain ⟨j, _, hj⟩ := heval
    have hpair : eSO 1 (φ 0) = eSO 1 (θ j) ∨ eSO 1 (φ 0) = eSO (-1) (θ j) := by rcases mul_eq_zero.mp hj with h1 | h1; exacts [Or.inl (sub_eq_zero.mp h1), Or.inr (sub_eq_zero.mp h1)]
    have hcos0 : Real.cos (φ 0) = Real.cos (θ j) := by
      have hre (t : ℝ) : (eSO 1 t).re = Real.cos t ∧ (eSO (-1) t).re = Real.cos t :=
        ⟨by rw [show eSO 1 t = Complex.exp ((t : ℂ) * Complex.I) by unfold eSO; simp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin],
         by rw [show eSO (-1) t = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) by unfold eSO; simp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]⟩
      rcases hpair with h1 | h1
      · have := congrArg Complex.re h1; rwa [(hre (φ 0)).1, (hre (θ j)).1] at this
      · have := congrArg Complex.re h1; rwa [(hre (φ 0)).1, (hre (θ j)).2] at this
    have hfac : (Polynomial.X - Polynomial.C (eSO 1 (θ j))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ j))) = (Polynomial.X - Polynomial.C (eSO 1 (φ 0))) * (Polynomial.X - Polynomial.C (eSO (-1) (φ 0))) := by
      rcases hpair with h1 | h1
      · rw [h1, show eSO (-1) (φ 0) = eSO (-1) (θ j) by rw [← star_eSO 1, ← star_eSO 1, h1]]
      · rw [← h1, ← show eSO (-1) (φ 0) = eSO 1 (θ j) by have hs := congrArg star h1; simpa [star_eSO] using hs, mul_comm]
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
    have hreidx : (∏ i : Fin (k + 1), ((Polynomial.X - Polynomial.C (eSO 1 (θ (τ i)))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ (τ i)))))) =
        ∏ i : Fin (k + 1), ((Polynomial.X - Polynomial.C (eSO 1 (φ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (φ i)))) := by
      rw [Equiv.prod_comp τ (fun i => (Polynomial.X - Polynomial.C (eSO 1 (θ i))) * (Polynomial.X - Polynomial.C (eSO (-1) (θ i))))]; exact h
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show τ 0 = j by simp [τ], hfac] at hreidx
    obtain ⟨σ', hσ'⟩ := exists_perm_cos_of_prod_eq (fun i : Fin k => θ (τ i.succ)) (fun i => φ i.succ)
      (mul_left_cancel₀ (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)) hreidx)
    let lift : Equiv.Perm (Fin (k + 1)) := ⟨Fin.cases 0 (fun i => (σ' i).succ), Fin.cases 0 (fun i => (σ'.symm i).succ),
      fun i => Fin.cases rfl (fun l => by simp) i, fun i => Fin.cases rfl (fun l => by simp) i⟩
    exact ⟨lift.trans τ, fun i => Fin.cases (by simp [lift, τ, hcos0]) (fun l => by simpa [lift] using hσ' l) i⟩

/-- **Characteristic-Polynomial Separation of Conjugacy Classes in `CompactSO (2 * k + 1)`:**
two elements `g₁, g₂ ∈ CompactSO (2 * k + 1)` are conjugate iff `g₁.1.1.charpoly = g₂.1.1.charpoly`. -/
theorem soOdd_conj_iff_charpoly_eq (k : ℕ) (g₁ g₂ : CompactSO (2 * k + 1)) :
    (∃ h : CompactSO (2 * k + 1), h * g₁ * h⁻¹ = g₂) ↔ g₁.1.1.charpoly = g₂.1.1.charpoly := by
  refine ⟨by rintro ⟨h, rfl⟩; exact (compactSO_charpoly_conj (2 * k + 1) h g₁).symm, fun hcp => ?_⟩
  obtain ⟨h₁, θ, hh₁⟩ := soOdd_exists_conj_torus k g₁; obtain ⟨h₂, φ, hh₂⟩ := soOdd_exists_conj_torus k g₂
  have hT_cp : (soOddTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ) = (soOddTorus k φ).1.1.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← hh₁, ← hh₂, compactSO_charpoly_conj, compactSO_charpoly_conj, hcp]
  rw [soOddTorus_charpoly_map_complex, soOddTorus_charpoly_map_complex] at hT_cp
  obtain ⟨σ, hσ⟩ := exists_perm_cos_of_prod_eq θ φ (mul_left_cancel₀ (by simpa [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℂ)) hT_cp)
  classical
  let ε : Fin k → Bool := fun i => decide (Real.sin (θ (σ i)) ≠ Real.sin (φ i))
  let P : CompactSO (2 * k + 1) := soOddWeylConj k (σ, ε)
  have hP : P * soOddTorus k θ * P⁻¹ = soOddTorus k φ := by
    rw [soOddWeylConj_conj]; refine Subtype.ext <| Subtype.ext <| by
      ext a b; simp only [soOddTorus_apply]
      by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k <;> simp only [ha, hb, ↓reduceDIte]
      · simp only [soEvenTorus_apply]; by_cases hdiv : a.1 / 2 = b.1 / 2
        · rw [if_pos hdiv, if_pos hdiv]; set i : Fin k := ⟨a.1 / 2, by omega⟩
          have hc : Real.cos (θ (σ i)) = Real.cos (φ i) := (hσ i).symm
          have hsin_sq : Real.sin (θ (σ i)) ^ 2 = Real.sin (φ i) ^ 2 := by
            have h1 := Real.sin_sq_add_cos_sq (θ (σ i)); have h2 := Real.sin_sq_add_cos_sq (φ i); rw [hc] at h1; linarith
          have hrot : rot2SO (if ε i then -(θ (σ i)) else θ (σ i)) = rot2SO (φ i) := Subtype.ext <| Subtype.ext <| by
            by_cases hs : Real.sin (θ (σ i)) = Real.sin (φ i)
            · rw [if_neg (by simp [ε, hs])]; simp [rot2SO, hc, hs]
            · have hneg : Real.sin (θ (σ i)) = -Real.sin (φ i) := (sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq).resolve_left hs
              rw [if_pos (by simp [ε, hs])]; simp [rot2SO, Real.cos_neg, Real.sin_neg, hc, hneg]
          rw [hrot]
        · simp [hdiv]
  exact ⟨h₂⁻¹ * P * h₁, by calc (h₂⁻¹ * P * h₁) * g₁ * (h₂⁻¹ * P * h₁)⁻¹ = h₂⁻¹ * (P * (h₁ * g₁ * h₁⁻¹) * P⁻¹) * h₂ := by group
    _ = h₂⁻¹ * (h₂ * g₂ * h₂⁻¹) * h₂ := by rw [hh₁, hP, hh₂]
    _ = g₂ := by group⟩

/-- Elementary symmetric eigenvalue functions `e_{r+1}(g)` and `e_r(g)` on `CompactSO (2 * k + 1)`. -/
def soOddElemSymm (k : ℕ) (r : Fin k) (g : CompactSO (2 * k + 1)) : ℂ := (-1 : ℂ) ^ (r.1 + 1) * ((g.1.1.charpoly.coeff (2 * k - r.1) : ℝ) : ℂ)
def soOddElemSymmNat (k : ℕ) (g : CompactSO (2 * k + 1)) (r : ℕ) : ℂ := if r ≤ 2 * k + 1 then (-1 : ℂ) ^ r * ((g.1.1.charpoly.coeff (2 * k + 1 - r) : ℝ) : ℂ) else 0
theorem soOddElemSymm_conj (k : ℕ) (r : Fin k) (h g : CompactSO (2 * k + 1)) : soOddElemSymm k r (h * g * h⁻¹) = soOddElemSymm k r g := by simp only [soOddElemSymm, compactSO_charpoly_conj]
lemma soOddElemSymmNat_conj (k : ℕ) (h g : CompactSO (2 * k + 1)) (r : ℕ) : soOddElemSymmNat k (h * g * h⁻¹) r = soOddElemSymmNat k g r := by simp only [soOddElemSymmNat, compactSO_charpoly_conj]
theorem soOddElemSymm_star (k : ℕ) (r : Fin k) (g : CompactSO (2 * k + 1)) : star (soOddElemSymm k r g) = soOddElemSymm k r g := by simp [soOddElemSymm]

lemma continuous_soCharpoly_coeff (n d : ℕ) : Continuous (fun g : CompactSO n => g.1.1.charpoly.coeff d) := by
  have hcentry (i j : Fin n) : Continuous (fun g : CompactSO n => g.1.1 i j) := (continuous_apply j).comp ((continuous_apply i).comp (continuous_compactSO_val n))
  have hprod_cont : ∀ (S : Finset (Fin n)) (f : Fin n → CompactSO n → Polynomial ℝ), (∀ i ∈ S, ∀ m, Continuous (fun g => (f i g).coeff m)) → ∀ m, Continuous (fun g => (∏ i ∈ S, f i g).coeff m) := fun S => by
    refine Finset.induction_on S (fun _ _ m => by simpa using continuous_const) fun a s ha ih f hf m => ?_
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]; exact continuous_finsetSum _ fun p _ => (hf a (Finset.mem_insert_self a s) p.1).mul (ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2)
  have hmat (i j : Fin n) (m : ℕ) : Continuous (fun g : CompactSO n => (Matrix.charmatrix g.1.1 i j).coeff m) := by
    rw [show (fun g : CompactSO n => (Matrix.charmatrix g.1.1 i j).coeff m) = fun g => (if i = j then (Polynomial.X : Polynomial ℝ).coeff m else 0) - if m = 0 then g.1.1 i j else 0 from
      funext fun g => if hij : i = j then by subst hij; cases m <;> simp [Matrix.charmatrix_apply_eq] else by cases m <;> simp [hij]]
    exact continuous_const.sub (if hm : m = 0 then by simpa [hm] using hcentry i j else by simpa [hm] using (continuous_const : Continuous fun _ : CompactSO n => (0 : ℝ)))
  rw [show (fun g : CompactSO n => g.1.1.charpoly.coeff d) = fun g => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : Fin n, Matrix.charmatrix g.1.1 (σ i) i).coeff d from
    funext fun g => by rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]; exact Finset.sum_congr rfl fun σ _ => by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hprod_cont Finset.univ (fun i g => Matrix.charmatrix g.1.1 (σ i) i) (fun i _ m => hmat (σ i) i m) d)

theorem continuous_soOddElemSymm (k : ℕ) (r : Fin k) : Continuous (soOddElemSymm k r) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (continuous_soCharpoly_coeff (2 * k + 1) (2 * k - r.1)))
lemma continuous_soOddElemSymmNat (k r : ℕ) : Continuous (fun g : CompactSO (2 * k + 1) => soOddElemSymmNat k g r) :=
  if hr : r ≤ 2 * k + 1 then by simp only [soOddElemSymmNat, hr, ↓reduceIte]; exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_soCharpoly_coeff (2 * k + 1) (2 * k + 1 - r)))
  else by simp only [soOddElemSymmNat, hr, ↓reduceIte]; exact continuous_const

abbrev SOOddEigIdx (k : ℕ) := (Fin k ⊕ Fin k) ⊕ Unit
def soOddEigVal (k : ℕ) (θ : Fin k → ℝ) : SOOddEigIdx k → ℂ | Sum.inl (Sum.inl i) => eSO 1 (θ i) | Sum.inl (Sum.inr i) => eSO (-1) (θ i) | Sum.inr () => 1
def soFinsetElemSymm {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) (r : ℕ) : ℂ := ∑ I ∈ S.powersetCard r, ∏ i ∈ I, x i

lemma soFinsetElemSymm_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) (x : α → ℂ) (r : ℕ) :
    soFinsetElemSymm (insert a s) x (r + 1) = soFinsetElemSymm s x (r + 1) + x a * soFinsetElemSymm s x r := by
  unfold soFinsetElemSymm; rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1; rw [Finset.sum_image (fun I hI J hJ h => by
      have haI : a ∉ I := fun h' => ha ((Finset.mem_powersetCard.mp hI).1 h'); have haJ : a ∉ J := fun h' => ha ((Finset.mem_powersetCard.mp hJ).1 h')
      simpa [Finset.erase_insert haI, Finset.erase_insert haJ] using congrArg (fun T => T.erase a) h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun I hI => Finset.prod_insert fun h' => ha ((Finset.mem_powersetCard.mp hI).1 h')
  · rw [Finset.disjoint_left]; intro T hT1 hT2; obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hT2; exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a I))

private lemma soProd_X_sub_C_coeff {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) :
    ∀ r ≤ S.card, (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).coeff (S.card - r) = (-1 : ℂ) ^ r * soFinsetElemSymm S x r := by
  refine Finset.induction_on S (fun r hr => by have hr0 : r = 0 := (by simpa using hr); subst hr0; simp [soFinsetElemSymm]) fun a s ha ih r hr => ?_
  have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).natDegree ≤ s.card := (Polynomial.natDegree_prod_le _ _).trans_eq (by simp)
  rw [Finset.card_insert_of_notMem ha] at hr ⊢; rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases r with
  | zero =>
    have hc0 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Nat.sub_zero, Polynomial.coeff_X_mul, hc0, mul_zero, sub_zero, show s.card = s.card - 0 by rfl, ih 0 (Nat.zero_le _)]; simp [soFinsetElemSymm]
  | succ r =>
    by_cases hlast : r = s.card
    · subst hlast; have h0 : soFinsetElemSymm s x (s.card + 1) = 0 := by simp [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self s.card)]
      rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub, show (0 : ℕ) = s.card - s.card by omega, ih s.card le_rfl, soFinsetElemSymm_insert ha, h0, zero_add, pow_succ]; ring
    · rw [show s.card + 1 - (r + 1) = (s.card - (r + 1)) + 1 by omega, Polynomial.coeff_X_mul, ih (r + 1) (by omega), show (s.card - (r + 1)) + 1 = s.card - r by omega, ih r (by omega), soFinsetElemSymm_insert ha, pow_succ]; ring

lemma soOddElemSymmNat_torus (k : ℕ) (θ : Fin k → ℝ) (r : ℕ) :
    soOddElemSymmNat k (soOddTorus k θ) r = soFinsetElemSymm Finset.univ (soOddEigVal k θ) r := by
  have hcard : (Finset.univ : Finset (SOOddEigIdx k)).card = 2 * k + 1 := by simp [Fintype.card_sum, two_mul]
  have hprod : (soOddTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ) = ∏ a : SOOddEigIdx k, (Polynomial.X - Polynomial.C (soOddEigVal k θ a)) := by
    rw [soOddTorus_charpoly_map_complex]
    conv_rhs => rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), ← Finset.prod_mul_distrib, mul_comm]
    simp [soOddEigVal]
  unfold soOddElemSymmNat; by_cases hr : r ≤ 2 * k + 1
  · rw [if_pos hr]; have hc : (((soOddTorus k θ).1.1.charpoly.coeff (2 * k + 1 - r) : ℝ) : ℂ) = ((soOddTorus k θ).1.1.charpoly.map (algebraMap ℝ ℂ)).coeff (2 * k + 1 - r) := by simp [Polynomial.coeff_map]
    rw [hc, hprod]; have hcoeff := soProd_X_sub_C_coeff (Finset.univ : Finset (SOOddEigIdx k)) (soOddEigVal k θ) r (by omega); rw [hcard] at hcoeff; rw [hcoeff, ← mul_assoc, ← mul_pow]; norm_num
  · rw [if_neg hr]; symm; simp [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Finset.univ : Finset (SOOddEigIdx k)).card < r by omega)]

lemma soOddElemSymm_eq_nat (k : ℕ) (r : Fin k) (g : CompactSO (2 * k + 1)) : soOddElemSymm k r g = soOddElemSymmNat k g (r.1 + 1) := by
  simp only [soOddElemSymm, soOddElemSymmNat, show r.1 + 1 ≤ 2 * k + 1 by omega, ↓reduceIte, show 2 * k + 1 - (r.1 + 1) = 2 * k - r.1 by omega]

lemma soFinsetElemSymm_pair_palin {k : ℕ} (S : Finset (Fin k)) (θ : Fin k → ℝ) (p : ℕ) (hp : p ≤ 2 * S.card) :
    let T : Finset (SOOddEigIdx k) := S.image (Sum.inl ∘ Sum.inl) ∪ S.image (Sum.inl ∘ Sum.inr)
    soFinsetElemSymm T (soOddEigVal k θ) (2 * S.card - p) = soFinsetElemSymm T (soOddEigVal k θ) p := by
  intro T
  let sw : SOOddEigIdx k → SOOddEigIdx k | Sum.inl (Sum.inl i) => Sum.inl (Sum.inr i) | Sum.inl (Sum.inr i) => Sum.inl (Sum.inl i) | Sum.inr u => Sum.inr u
  have hsw_inv : ∀ a, sw (sw a) = a := fun a => by rcases a with (i | i) | u <;> rfl
  have hsw_inj : Function.Injective sw := fun a b h => by simpa [hsw_inv] using congrArg sw h
  have hdisj : Disjoint (S.image (Sum.inl ∘ Sum.inl : Fin k → SOOddEigIdx k)) (S.image (Sum.inl ∘ Sum.inr)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hTcard : T.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
      Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective), two_mul]
  have hTsw : ∀ a, a ∈ T ↔ sw a ∈ T := fun a => by rcases a with (i | i) | u <;> simp [T, sw, Finset.mem_union, Finset.mem_image]
  have hval_sw (a : SOOddEigIdx k) : soOddEigVal k θ a * soOddEigVal k θ (sw a) = 1 := by
    rcases a with (i | i) | u
    · change eSO 1 (θ i) * eSO (-1) (θ i) = 1; rw [eSO_mul]; simp [eSO]
    · change eSO (-1) (θ i) * eSO 1 (θ i) = 1; rw [eSO_mul]; simp [eSO]
    · simp [soOddEigVal, sw]
  have hne (a : SOOddEigIdx k) : soOddEigVal k θ a ≠ 0 := by rcases a with (i | i) | u; exacts [Complex.exp_ne_zero _, Complex.exp_ne_zero _, one_ne_zero]
  have hTprod : ∏ a ∈ T, soOddEigVal k θ a = 1 := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => (Sum.inl_injective.comp Sum.inl_injective) h),
      Finset.prod_image (fun _ _ _ _ h => (Sum.inl_injective.comp Sum.inr_injective) h), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hval_sw (Sum.inl (Sum.inl i))
  unfold soFinsetElemSymm
  refine Finset.sum_bij (fun I _ => (T \ I).image sw) ?_ ?_ ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (hTsw b).mp (Finset.sdiff_subset hb)
    · rw [Finset.card_image_of_injective _ hsw_inj, Finset.card_sdiff, Finset.inter_eq_left.mpr hI.1, hTcard, hI.2]; omega
  · intro I hI J hJ h; have hs := Finset.image_injective hsw_inj h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hI).1, Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hJ).1] using congrArg (fun K => T \ K) hs
  · intro J hJ; rw [Finset.mem_powersetCard] at hJ
    have hJsw : J.image sw ⊆ T := fun a ha => by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (hTsw b).mp (hJ.1 hb)
    refine ⟨T \ J.image sw, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJsw, Finset.card_image_of_injective _ hsw_inj, hTcard, hJ.2]⟩, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self hJsw]; ext a; simp only [Finset.mem_image]
    exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by rw [← hba, ← hcb, hsw_inv]; exact hc, fun ha => ⟨sw a, ⟨a, ha, rfl⟩, hsw_inv a⟩⟩
  · intro I hI; rw [Finset.prod_image (fun _ _ _ _ h => hsw_inj h)]; apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun a _ => hne a)
    rw [Finset.prod_sdiff (Finset.mem_powersetCard.mp hI).1, hTprod, ← Finset.prod_mul_distrib]; exact (Finset.prod_eq_one fun a _ => hval_sw a).symm

lemma soOddElemSymmNat_palin (k : ℕ) (g : CompactSO (2 * k + 1)) (r : ℕ) (hr : r ≤ 2 * k + 1) :
    soOddElemSymmNat k g (2 * k + 1 - r) = soOddElemSymmNat k g r := by
  obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus k g
  rw [← soOddElemSymmNat_conj k h g (2 * k + 1 - r), ← soOddElemSymmNat_conj k h g r, hh, soOddElemSymmNat_torus, soOddElemSymmNat_torus]
  let T : Finset (SOOddEigIdx k) := (Finset.univ : Finset (Fin k)).image (Sum.inl ∘ Sum.inl) ∪ (Finset.univ : Finset (Fin k)).image (Sum.inl ∘ Sum.inr)
  have hnot : (Sum.inr () : SOOddEigIdx k) ∉ T := by simp [T]
  have huniv : insert (Sum.inr () : SOOddEigIdx k) T = Finset.univ := by ext a; rcases a with (i | i) | u <;> simp [T]
  have hTcard : T.card = 2 * k := by have h1 := Finset.card_insert_of_notMem hnot; rw [huniv, Finset.card_univ] at h1; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] at h1; omega
  have hpal (p : ℕ) (hp : p ≤ 2 * k) : soFinsetElemSymm T (soOddEigVal k θ) (2 * k - p) = soFinsetElemSymm T (soOddEigVal k θ) p := by
    simpa [T, Fintype.card_fin] using soFinsetElemSymm_pair_palin (Finset.univ : Finset (Fin k)) θ p (by simpa using hp)
  have h0 : soFinsetElemSymm T (soOddEigVal k θ) (2 * k + 1) = 0 := by
    simp [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show T.card < 2 * k + 1 by omega)]
  rw [← huniv]; cases r with
  | zero => rw [Nat.sub_zero, soFinsetElemSymm_insert hnot, h0, zero_add, show soOddEigVal k θ (Sum.inr ()) = 1 from rfl, one_mul, show 2 * k = 2 * k - 0 by rfl, hpal 0 (Nat.zero_le _)]; simp [soFinsetElemSymm]
  | succ r =>
    by_cases hlast : r = 2 * k
    · subst hlast; rw [Nat.sub_self, soFinsetElemSymm_insert hnot, h0, zero_add, show soOddEigVal k θ (Sum.inr ()) = 1 from rfl, one_mul, show 2 * k = 2 * k - 0 by rfl, hpal 0 (Nat.zero_le _)]; simp [soFinsetElemSymm]
    · rw [show 2 * k + 1 - (r + 1) = (2 * k - 1 - r) + 1 by omega, soFinsetElemSymm_insert hnot, soFinsetElemSymm_insert hnot,
        show soOddEigVal k θ (Sum.inr ()) = 1 from rfl, one_mul, one_mul, show 2 * k - 1 - r + 1 = 2 * k - r by omega, hpal r (by omega),
        show 2 * k - 1 - r = 2 * k - (r + 1) by omega, hpal (r + 1) (by omega), add_comm]

/-- The `k` real class functions `(soOddElemSymm k r g)_{r : Fin k}` uniquely determine `g.1.1.charpoly`. -/
theorem soOddElemSymm_eq_iff_charpoly_eq (k : ℕ) (g₁ g₂ : CompactSO (2 * k + 1)) :
    (∀ r : Fin k, soOddElemSymm k r g₁ = soOddElemSymm k r g₂) ↔ g₁.1.1.charpoly = g₂.1.1.charpoly := by
  have hdeg (g : CompactSO (2 * k + 1)) : g.1.1.charpoly.natDegree = 2 * k + 1 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hlead (g : CompactSO (2 * k + 1)) : g.1.1.charpoly.coeff (2 * k + 1) = 1 := by have hm := (Matrix.charpoly_monic g.1.1).leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at hm
  refine ⟨fun h => ?_, fun h r => by simp [soOddElemSymm, h]⟩; ext m
  by_cases hmgt : 2 * k + 1 < m
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmgt), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmgt)]
  · apply Complex.ofReal_injective
    have hcoeff (g : CompactSO (2 * k + 1)) : ((g.1.1.charpoly.coeff m : ℝ) : ℂ) = (-1 : ℂ) ^ (2 * k + 1 - m) * soOddElemSymmNat k g (2 * k + 1 - m) := by
      simp only [soOddElemSymmNat, show 2 * k + 1 - m ≤ 2 * k + 1 by omega, ↓reduceIte, show 2 * k + 1 - (2 * k + 1 - m) = m by omega, ← mul_assoc, ← mul_pow]; norm_num
    rw [hcoeff g₁, hcoeff g₂]; congr 1
    by_cases hm0 : m = 0
    · subst hm0; rw [soOddElemSymmNat_palin k g₁ 0 (by omega), soOddElemSymmNat_palin k g₂ 0 (by omega)]; simp [soOddElemSymmNat, hlead g₁, hlead g₂]
    · by_cases hmeq : m = 2 * k + 1
      · subst hmeq; simp [soOddElemSymmNat, hlead g₁, hlead g₂]
      · by_cases hhi : k + 1 ≤ m
        · let r : Fin k := ⟨2 * k - m, by omega⟩; have hr := h r; rw [soOddElemSymm_eq_nat, soOddElemSymm_eq_nat] at hr; rwa [show r.1 + 1 = 2 * k + 1 - m by dsimp [r]; omega] at hr
        · rw [soOddElemSymmNat_palin k g₁ m (by omega), soOddElemSymmNat_palin k g₂ m (by omega)]
          let r : Fin k := ⟨m - 1, by omega⟩; have hr := h r; rw [soOddElemSymm_eq_nat, soOddElemSymm_eq_nat] at hr; rwa [show r.1 + 1 = m by dsimp [r]; omega] at hr

end
end EverythingIsALie.CompactLie