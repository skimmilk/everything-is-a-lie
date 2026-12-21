/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOOddConjugacy

/-!
# All-Rank Pfaffian and `SO(2k)` Conjugation-Invariant Pfaffian Class Function

Establishes the real Pfaffian `pfaffian2k` for `2k × 2k` matrices and the continuous
`SO(2k)`-conjugation-invariant Pfaffian class function `soEvenPfaffian`:
1. Explicit permutation-sum definition `pfaffian2k`, continuity `continuous_pfaffian2k`, and the
   general congruence identity `pfaffian2k_congruence`: `pfaffian2k k (P * A * Pᵀ) = P.det * pfaffian2k k A`.
2. Exact block-skew evaluation `pfaffian2k_blockSkew`.
3. `soEvenPfaffian k g := pfaffian2k k (g.1.1 - g.1.1ᵀ)`, continuity, `SO(2k)` conjugation invariance,
   and exact torus evaluations `soEvenPfaffian_torus` and `soEvenPfaffian_torus_complex`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

/-- Explicit permutation-sum Pfaffian of a `2k × 2k` real matrix:
`Pf(A) = (2^k k!)⁻¹ ∑_{σ ∈ S_{2k}} sgn(σ) ∏_{r < k} A_{σ(2r), σ(2r+1)}`. -/
def pfaffian2k (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) : ℝ :=
  ((2 ^ k * k.factorial : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ r : Fin k, A (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩)

theorem continuous_pfaffian2k (k : ℕ) : Continuous (pfaffian2k k) := by
  unfold pfaffian2k
  refine continuous_const.mul (continuous_finsetSum _ fun σ _ => continuous_const.mul ?_)
  exact continuous_finsetProd _ fun r _ =>
    (continuous_apply (σ ⟨2 * r.1 + 1, by omega⟩)).comp
      (continuous_apply (σ ⟨2 * r.1, by omega⟩))

private def fin2kPairEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun a := (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv a := Fin.ext (by dsimp; omega)

private def fin2kFunPairEquiv (k : ℕ) :
    (Fin k → Fin (2 * k) × Fin (2 * k)) ≃ (Fin (2 * k) → Fin (2 * k)) where
  toFun g m := if m.1 % 2 = 0 then (g ⟨m.1 / 2, by omega⟩).1 else (g ⟨m.1 / 2, by omega⟩).2
  invFun f r := (f ⟨2 * r.1, by omega⟩, f ⟨2 * r.1 + 1, by omega⟩)
  left_inv g := funext fun r => Prod.ext
    (by simp [show (2 * r.1) % 2 = 0 by omega])
    (by simp [show (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin k) = r from Fin.ext (by dsimp; omega)])
  right_inv f := funext fun m => by
    by_cases hm : m.1 % 2 = 0
    · simp only [hm, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [hm, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp; omega)

/-- **Pfaffian Congruence Identity:** for every `P, A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ`,
`pfaffian2k k (P * A * Pᵀ) = P.det * pfaffian2k k A`. -/
theorem pfaffian2k_congruence (k : ℕ) (P A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :
    pfaffian2k k (P * A * Pᵀ) = P.det * pfaffian2k k A := by
  classical
  unfold pfaffian2k
  rw [mul_left_comm]
  congr 1
  have hentry (a b : Fin (2 * k)) :
      (P * A * Pᵀ) a b = ∑ p : Fin (2 * k) × Fin (2 * k), P a p.1 * P b p.2 * A p.1 p.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hprod_fin2k (F : Fin (2 * k) → ℝ) :
      ∏ r : Fin k, (F ⟨2 * r.1, by omega⟩ * F ⟨2 * r.1 + 1, by omega⟩) = ∏ m : Fin (2 * k), F m := by
    rw [← Equiv.prod_comp (fin2kPairEquiv k), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun r _ => by simp [Fin.prod_univ_two, fin2kPairEquiv]
  have hσ_term (σ : Equiv.Perm (Fin (2 * k))) :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, (P * A * Pᵀ) (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) =
        ∑ f : Fin (2 * k) → Fin (2 * k),
          (∏ r : Fin k, A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩)) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin (2 * k), P (σ m) (f m)) := by
    simp_rw [hentry, Fintype.prod_sum, Finset.mul_sum]
    rw [← Equiv.sum_comp (fin2kFunPairEquiv k).symm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hsplit : (∏ r : Fin k, (P (σ ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1, by omega⟩) *
        P (σ ⟨2 * r.1 + 1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩) *
        A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩))) =
        (∏ m : Fin (2 * k), P (σ m) (f m)) * ∏ r : Fin k, A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩) := by
      rw [Finset.prod_mul_distrib, hprod_fin2k (fun m => P (σ m) (f m))]
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∏ r : Fin k, (P (σ ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1, by omega⟩) *
        P (σ ⟨2 * r.1 + 1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩) *
        A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩))) = _
    rw [hsplit]; ring
  simp_rw [hσ_term]
  rw [Finset.sum_comm]
  have hdet_inner (f : Fin (2 * k) → Fin (2 * k)) :
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        (∏ r : Fin k, A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩)) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin (2 * k), P (σ m) (f m)) =
      (∏ r : Fin k, A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩)) * (P.submatrix id f).det := by
    rw [← Finset.mul_sum, Matrix.det_apply]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hdet_inner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin (2 * k) → Fin (2 * k) => Function.Injective f)]
  have hnoninj : ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * k) → Fin (2 * k) => ¬ Function.Injective f),
      (∏ r : Fin k, A (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩)) * (P.submatrix id f).det = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have hni : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    rw [Matrix.det_zero_of_column_eq hne (fun l => by simp [hij]), mul_zero]
  rw [hnoninj, add_zero, Finset.mul_sum]
  refine (Finset.sum_bij (fun (τ : Equiv.Perm (Fin (2 * k))) _ => (τ : Fin (2 * k) → Fin (2 * k)))
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩)
    (fun _ _ _ _ h => Equiv.ext (congrFun h))
    (fun f hf => ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hf).2),
      Finset.mem_univ _, rfl⟩)
    (fun τ _ => ?_)).symm
  rw [Matrix.det_permute']; ring

/-! ### 2. Block-Diagonal Skew-Symmetric Evaluation -/

private def blockSkewMat (k : ℕ) (c : Fin k → ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun a b =>
    if a.1 / 2 = b.1 / 2 then
      if a.1 % 2 = 0 ∧ b.1 % 2 = 1 then c ⟨a.1 / 2, by omega⟩
      else if a.1 % 2 = 1 ∧ b.1 % 2 = 0 then -c ⟨a.1 / 2, by omega⟩
      else 0
    else 0

private def blockPerm2k (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) where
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

private lemma blockPerm2k_sign (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (blockPerm2k k σ) = 1 := by
  let τ : Equiv.Perm (Fin k × Fin 2) := Equiv.prodCongr σ 1
  have hconj : blockPerm2k k σ = Equiv.permCongr (fin2kPairEquiv k) τ := by
    ext a; simp [blockPerm2k, fin2kPairEquiv, τ]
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

private def blockFlip2k (k : ℕ) (ε : Fin k → Bool) : Equiv.Perm (Fin (2 * k)) where
  toFun a := ⟨2 * (a.1 / 2) + (if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2), by split_ifs <;> omega⟩
  invFun a := ⟨2 * (a.1 / 2) + (if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2), by split_ifs <;> omega⟩
  left_inv a := Fin.ext <| by
    dsimp
    have hd : (2 * (a.1 / 2) + if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2) / 2 = a.1 / 2 := by
      split_ifs <;> omega
    have hm : (2 * (a.1 / 2) + if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2) % 2 =
        if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2 := by split_ifs <;> omega
    simp only [hd, hm]; split_ifs <;> omega
  right_inv a := Fin.ext <| by
    dsimp
    have hd : (2 * (a.1 / 2) + if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2) / 2 = a.1 / 2 := by
      split_ifs <;> omega
    have hm : (2 * (a.1 / 2) + if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2) % 2 =
        if ε ⟨a.1 / 2, by omega⟩ then 1 - a.1 % 2 else a.1 % 2 := by split_ifs <;> omega
    simp only [hd, hm]; split_ifs <;> omega

private lemma blockFlip2k_sign (k : ℕ) (ε : Fin k → Bool) :
    ((Equiv.Perm.sign (blockFlip2k k ε) : ℤ) : ℝ) = ∏ r : Fin k, if ε r then (-1 : ℝ) else 1 := by
  have hgen : ∀ S : Finset (Fin k),
      ((Equiv.Perm.sign (blockFlip2k k fun r => decide (r ∈ S)) : ℤ) : ℝ) = ∏ r ∈ S, (-1 : ℝ) := by
    intro S; refine Finset.induction_on S ?_ fun a s ha ih => ?_
    · have h1 : blockFlip2k k (fun r => decide (r ∈ (∅ : Finset (Fin k)))) = 1 := by
        ext x; simp [blockFlip2k]; omega
      rw [h1]; simp
    · let swa : Equiv.Perm (Fin (2 * k)) := Equiv.swap ⟨2 * a.1, by omega⟩ ⟨2 * a.1 + 1, by omega⟩
      have hmul : blockFlip2k k (fun r => decide (r ∈ insert a s)) =
          swa * blockFlip2k k (fun r => decide (r ∈ s)) := by
        ext x; change (blockFlip2k k _ x).1 = (swa (blockFlip2k k _ x)).1
        by_cases hx : (⟨x.1 / 2, by omega⟩ : Fin k) = a
        · have hx' : x.1 / 2 = a.1 := congrArg Fin.val hx
          have hx2 : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
          rcases hx2 with h0 | h1
          · have heq : (blockFlip2k k (fun r => decide (r ∈ s)) x) = ⟨2 * a.1, by omega⟩ :=
              Fin.ext (by simp [blockFlip2k, ha, hx', h0])
            rw [heq]; simp [swa, blockFlip2k, hx', h0]
          · have heq : (blockFlip2k k (fun r => decide (r ∈ s)) x) = ⟨2 * a.1 + 1, by omega⟩ :=
              Fin.ext (by simp [blockFlip2k, ha, hx', h1])
            rw [heq]; simp [swa, blockFlip2k, hx', h1]
        · have hx' : x.1 / 2 ≠ a.1 := fun h => hx (Fin.ext h)
          have hne0 : blockFlip2k k (fun r => decide (r ∈ s)) x ≠ ⟨2 * a.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp only [blockFlip2k, Equiv.coe_fn_mk] at this; split_ifs at this <;> omega
          have hne1 : blockFlip2k k (fun r => decide (r ∈ s)) x ≠ ⟨2 * a.1 + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp only [blockFlip2k, Equiv.coe_fn_mk] at this; split_ifs at this <;> omega
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          simp [blockFlip2k, hx]
      have hswa : Equiv.Perm.sign swa = -1 :=
        Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
      rw [hmul, map_mul, hswa, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
        ih, Finset.prod_insert ha]
  let S : Finset (Fin k) := Finset.univ.filter (fun r => ε r = true)
  have hε : ε = fun r => decide (r ∈ S) := funext fun r => by cases h : ε r <;> simp [S, h]
  rw [hε, hgen S, Finset.prod_filter]
  exact Finset.prod_congr rfl fun r _ => by simp [S]

private def signedPermToFin2k (k : ℕ) (w : SignedPerm k) : Equiv.Perm (Fin (2 * k)) :=
  blockPerm2k k w.1 * blockFlip2k k w.2

private lemma signedPermToFin2k_apply_even (k : ℕ) (w : SignedPerm k) (r : Fin k) :
    signedPermToFin2k k w ⟨2 * r.1, by omega⟩ = ⟨2 * (w.1 r).1 + if w.2 r then 1 else 0, by split_ifs <;> omega⟩ :=
  Fin.ext <| by
    change (blockPerm2k k w.1 (blockFlip2k k w.2 ⟨2 * r.1, by omega⟩)).1 = _
    simp only [blockPerm2k, blockFlip2k, Equiv.coe_fn_mk, show (2 * r.1) / 2 = r.1 by omega,
      show (2 * r.1) % 2 = 0 by omega, Nat.sub_zero, Fin.eta]
    have hd : (⟨(2 * r.1 + if w.2 r = true then 1 else 0) / 2, by split_ifs <;> omega⟩ : Fin k) = r :=
      Fin.ext (by dsimp; split_ifs <;> omega)
    have hm : (2 * r.1 + if w.2 r = true then 1 else 0) % 2 = if w.2 r = true then 1 else 0 := by split_ifs <;> omega
    rw [hd, hm]

private lemma signedPermToFin2k_apply_odd (k : ℕ) (w : SignedPerm k) (r : Fin k) :
    signedPermToFin2k k w ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (w.1 r).1 + if w.2 r then 0 else 1, by split_ifs <;> omega⟩ :=
  Fin.ext <| by
    change (blockPerm2k k w.1 (blockFlip2k k w.2 ⟨2 * r.1 + 1, by omega⟩)).1 = _
    simp only [blockPerm2k, blockFlip2k, Equiv.coe_fn_mk, show (2 * r.1 + 1) / 2 = r.1 by omega,
      show (2 * r.1 + 1) % 2 = 1 by omega, Nat.sub_self, Fin.eta]
    have hd : (⟨(2 * r.1 + if w.2 r = true then 0 else 1) / 2, by split_ifs <;> omega⟩ : Fin k) = r :=
      Fin.ext (by dsimp; split_ifs <;> omega)
    have hm : (2 * r.1 + if w.2 r = true then 0 else 1) % 2 = if w.2 r = true then 0 else 1 := by split_ifs <;> omega
    rw [hd, hm]

private lemma pfaffian2k_blockSkew (k : ℕ) (c : Fin k → ℝ) :
    pfaffian2k k (blockSkewMat k c) = ∏ r : Fin k, c r := by
  classical
  let term : Equiv.Perm (Fin (2 * k)) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, blockSkewMat k c (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩)
  let Img : Finset (Equiv.Perm (Fin (2 * k))) := Finset.univ.image (signedPermToFin2k k)
  have hinj : Function.Injective (signedPermToFin2k k) := fun w₁ w₂ h => by
    have hev (r : Fin k) : 2 * (w₁.1 r).1 + (if w₁.2 r then 1 else 0) = 2 * (w₂.1 r).1 + (if w₂.2 r then 1 else 0) := by
      have h1 := congrArg Fin.val (Equiv.Perm.ext_iff.mp h ⟨2 * r.1, by omega⟩)
      rwa [signedPermToFin2k_apply_even, signedPermToFin2k_apply_even] at h1
    refine Prod.ext (Equiv.Perm.ext fun r => Fin.ext ?_) (funext fun r => ?_)
    · have := hev r; split_ifs at this <;> omega
    · have := hev r; cases h1 : w₁.2 r <;> cases h2 : w₂.2 r <;> (simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at this; first | rfl | (exfalso; omega))
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))), σ ∉ Img → term σ = 0 := by
    intro σ _ hnot; by_contra hne
    have hprod_ne : ∀ r : Fin k, blockSkewMat k c (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) ≠ 0 := by
      intro r hr
      have h0 : ∏ j : Fin k, blockSkewMat k c (σ ⟨2 * j.1, by omega⟩) (σ ⟨2 * j.1 + 1, by omega⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) hr
      exact hne (by simp [term, h0])
    have hpair (r : Fin k) : (σ ⟨2 * r.1, by omega⟩).1 / 2 = (σ ⟨2 * r.1 + 1, by omega⟩).1 / 2 ∧
        (σ ⟨2 * r.1, by omega⟩).1 % 2 ≠ (σ ⟨2 * r.1 + 1, by omega⟩).1 % 2 := by
      have h := hprod_ne r; unfold blockSkewMat at h; simp only [Matrix.of_apply] at h
      by_cases hd : (σ ⟨2 * r.1, by omega⟩).1 / 2 = (σ ⟨2 * r.1 + 1, by omega⟩).1 / 2
      · refine ⟨hd, fun hm => h ?_⟩; rw [if_pos hd]; split_ifs with h1 h2
        · omega
        · omega
        · rfl
      · exact (h (if_neg hd)).elim
    let f : Fin k → Fin k := fun r => ⟨(σ ⟨2 * r.1, by omega⟩).1 / 2, by omega⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ h => by
      have hdiv : (σ ⟨2 * r₁.1, by omega⟩).1 / 2 = (σ ⟨2 * r₂.1, by omega⟩).1 / 2 := congrArg Fin.val h
      have hp1 := hpair r₁
      have hcases : (σ ⟨2 * r₂.1, by omega⟩).1 = (σ ⟨2 * r₁.1, by omega⟩).1 ∨
          (σ ⟨2 * r₂.1, by omega⟩).1 = (σ ⟨2 * r₁.1 + 1, by omega⟩).1 := by omega
      rcases hcases with he | he
      · have := congrArg Fin.val (σ.injective (Fin.ext he)); dsimp at this; exact Fin.ext (by omega)
      · have := congrArg Fin.val (σ.injective (Fin.ext he)); dsimp at this; omega
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let ε : Fin k → Bool := fun r => decide ((σ ⟨2 * r.1, by omega⟩).1 % 2 = 1)
    have hσ_eq : signedPermToFin2k k (π, ε) = σ := by
      ext a
      have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
      let r : Fin k := ⟨a.1 / 2, by omega⟩
      rcases ha2 with h0 | h1
      · have ha : a = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [ha, signedPermToFin2k_apply_even]; dsimp [π, f, ε]
        by_cases hm : (σ ⟨2 * r.1, by omega⟩).1 % 2 = 1 <;> simp [hm] <;> omega
      · have ha : a = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [ha, signedPermToFin2k_apply_odd]; dsimp [π, f, ε]; have hp := hpair r
        by_cases hm : (σ ⟨2 * r.1, by omega⟩).1 % 2 = 1 <;> simp [hm] <;> omega
    exact hnot (Finset.mem_image.mpr ⟨(π, ε), Finset.mem_univ _, hσ_eq⟩)
  have hterm_w (w : SignedPerm k) : term (signedPermToFin2k k w) = ∏ r : Fin k, c r := by
    dsimp only [term]
    have hsgn : ((Equiv.Perm.sign (signedPermToFin2k k w) : ℤ) : ℝ) = ∏ r : Fin k, if w.2 r then (-1 : ℝ) else 1 := by
      rw [signedPermToFin2k, map_mul, blockPerm2k_sign, one_mul, blockFlip2k_sign]
    have hblk (r : Fin k) :
        blockSkewMat k c (signedPermToFin2k k w ⟨2 * r.1, by omega⟩) (signedPermToFin2k k w ⟨2 * r.1 + 1, by omega⟩) =
        (if w.2 r then (-1 : ℝ) else 1) * c (w.1 r) := by
      rw [signedPermToFin2k_apply_even, signedPermToFin2k_apply_odd]
      unfold blockSkewMat; simp only [Matrix.of_apply]
      cases w.2 r
      · simp [show (2 * (w.1 r).1) / 2 = (w.1 r).1 by omega, show (2 * (w.1 r).1 + 1) / 2 = (w.1 r).1 by omega,
          show (2 * (w.1 r).1) % 2 = 0 by omega, show (2 * (w.1 r).1 + 1) % 2 = 1 by omega]
      · simp [show (2 * (w.1 r).1) / 2 = (w.1 r).1 by omega, show (2 * (w.1 r).1 + 1) / 2 = (w.1 r).1 by omega,
          show (2 * (w.1 r).1) % 2 = 0 by omega, show (2 * (w.1 r).1 + 1) % 2 = 1 by omega]
    rw [hsgn]; simp_rw [hblk, Finset.prod_mul_distrib, ← mul_assoc]
    rw [← Finset.prod_mul_distrib,
      show (∏ r : Fin k, (if w.2 r then (-1 : ℝ) else 1) * (if w.2 r then (-1 : ℝ) else 1)) = 1 from
        Finset.prod_eq_one fun r _ => by cases w.2 r <;> norm_num, one_mul]
    exact Equiv.prod_comp w.1 c
  have hsum : ∑ σ : Equiv.Perm (Fin (2 * k)), term σ = (2 ^ k * k.factorial : ℝ) * ∏ r : Fin k, c r := by
    rw [← Finset.sum_subset (Finset.subset_univ Img) hzero,
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [hterm_w, Finset.sum_const, Finset.card_univ, card_signedPerm, nsmul_eq_mul]; push_cast; rfl
  unfold pfaffian2k; change ((2 ^ k * k.factorial : ℝ)⁻¹) * ∑ σ, term σ = _
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 ^ k * k.factorial : ℝ) ≠ 0), one_mul]

/-! ### 3. `SO(2k)` Conjugation-Invariant Pfaffian Class Function -/

/-- The continuous `SO(2k)`-conjugation-invariant Pfaffian class function `g ↦ Pf(g - gᵀ)`. -/
def soEvenPfaffian (k : ℕ) (g : CompactSO (2 * k)) : ℝ := pfaffian2k k (g.1.1 - g.1.1ᵀ)

theorem continuous_soEvenPfaffian (k : ℕ) : Continuous (soEvenPfaffian k) := by
  unfold soEvenPfaffian
  have htrans : Continuous (fun g : CompactSO (2 * k) => g.1.1ᵀ) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp (continuous_compactSO_val (2 * k)))
  exact (continuous_pfaffian2k k).comp ((continuous_compactSO_val (2 * k)).sub htrans)

theorem soEvenPfaffian_conj (k : ℕ) (h g : CompactSO (2 * k)) :
    soEvenPfaffian k (h * g * h⁻¹) = soEvenPfaffian k g := by
  unfold soEvenPfaffian
  have hmat : (h * g * h⁻¹).1.1 - (h * g * h⁻¹).1.1ᵀ = h.1.1 * (g.1.1 - g.1.1ᵀ) * h.1.1ᵀ := by
    change h.1.1 * g.1.1 * h.1.1ᵀ - (h.1.1 * g.1.1 * h.1.1ᵀ)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hmat, pfaffian2k_congruence, h.2, one_mul]

/-- Exact torus evaluation: `soEvenPfaffian k (soEvenTorus k θ) = (-2)^k ∏_{j < k} sin(θ_j)`. -/
theorem soEvenPfaffian_torus (k : ℕ) (θ : Fin k → ℝ) :
    soEvenPfaffian k (soEvenTorus k θ) = (-2 : ℝ) ^ k * ∏ j : Fin k, Real.sin (θ j) := by
  unfold soEvenPfaffian
  have hmat : (soEvenTorus k θ).1.1 - (soEvenTorus k θ).1.1ᵀ =
      blockSkewMat k (fun j => -2 * Real.sin (θ j)) := by
    ext a b; simp only [Matrix.sub_apply, Matrix.transpose_apply, soEvenTorus_apply, blockSkewMat, Matrix.of_apply]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · rw [if_pos hdiv, if_pos hdiv.symm, if_pos hdiv]
      have hbdiv : (⟨b.1 / 2, by omega⟩ : Fin k) = ⟨a.1 / 2, by omega⟩ := Fin.ext hdiv.symm
      rw [hbdiv]
      have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
      have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2, rot2SO] <;> ring
    · rw [if_neg hdiv, if_neg (Ne.symm hdiv), if_neg hdiv, sub_self]
  rw [hmat, pfaffian2k_blockSkew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact complex chiral factor identity:
`(-i)^k * soEvenPfaffian k (soEvenTorus k θ) = ∏_{j < k} (e^{i θ_j} - e^{-i θ_j})`. -/
theorem soEvenPfaffian_torus_complex (k : ℕ) (θ : Fin k → ℝ) :
    (-Complex.I) ^ k * (soEvenPfaffian k (soEvenTorus k θ) : ℂ) =
      ∏ j : Fin k, (eSO 1 (θ j) - eSO (-1) (θ j)) := by
  rw [soEvenPfaffian_torus, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_prod, ← mul_assoc, ← mul_pow,
    show (-Complex.I) * (-2 : ℂ) = 2 * Complex.I by ring,
    show (2 * Complex.I) ^ k = ∏ _j : Fin k, (2 * Complex.I) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show eSO 1 (θ j) = Complex.exp ((θ j : ℂ) * Complex.I) by unfold eSO; simp,
    show eSO (-1) (θ j) = Complex.exp ((-(θ j : ℂ)) * Complex.I) by unfold eSO; simp,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

theorem soEvenPfaffian_one (k : ℕ) (hk : 1 ≤ k) : soEvenPfaffian k 1 = 0 := by
  unfold soEvenPfaffian
  have h0 : (1 : CompactSO (2 * k)).1.1 - (1 : CompactSO (2 * k)).1.1ᵀ = blockSkewMat k 0 := by
    ext a b; change (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) a b - (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) b a = _
    simp only [blockSkewMat, Matrix.of_apply, Pi.zero_apply, neg_zero, ite_self, Matrix.one_apply]
    by_cases h : a = b <;> simp [h, eq_comm]
  rw [h0, pfaffian2k_blockSkew]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) rfl

end
end EverythingIsALie.CompactLie