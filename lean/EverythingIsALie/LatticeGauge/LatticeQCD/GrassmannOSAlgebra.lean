/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Grassmann.MatthewsSalam
import Mathlib.Analysis.Complex.Basic

/-!
# Algebraic Grassmann Osterwalder–Seiler Reflection Positivity

Proves the purely algebraic Osterwalder–Seiler (1978, Lemma 2.1) reflection-positivity theorem on
finite-dimensional Grassmann–Berezin algebras `Grassmann (2 * m)`:

1. **Antilinear Anti-Automorphism `thetaSign`:**
   For any sign vector `s : Fin m → ℂ` with `s i ^ 2 = 1`, `thetaSign s` is an antilinear
   anti-automorphism (`thetaSign s (a * b) = thetaSign s b * thetaSign s a`) swapping
   `psiBar i ↔ s i • psi i`, mapping `fermionAction M ↦ fermionAction (diag s * Mᴴ * diag s)`,
   and conjugating the Berezin integral (`berezinInt (thetaSign s a) = star (berezinInt a)`).
2. **Exact Grassmann Crossing-Exponential Kernel Identity & Positivity:**
   For any family of odd Grassmann elements `a : Fin k → Grassmann (2 * m)` and `c : ℝ`:
   `berezinInt (embedL (thetaSign s X) * embedR Y * gExp (c • ∑ r, embedL (thetaSign s (a r)) * embedR (a r)))`
   `= ∑ S, c^{|S|} * star (berezinInt (X * P_S)) * berezinInt (Y * P_S)`,
   which is real and nonnegative whenever `X = Y` and `c ≥ 0`.
3. **Unitary Paired Change-of-Variables Jacobian & Continuity Helpers:**
   `unitaryPairMat_det` and coefficientwise continuity combinators for Grassmann operations.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D

open EverythingIsALie.LatticeGauge.Grassmann
open scoped BigOperators Matrix

noncomputable section

section AlgebraicGrassmannOS

/-- Coefficientwise complex conjugation on `Grassmann n` (antilinear ring automorphism). -/
def conjG {n : ℕ} (a : Grassmann n) : Grassmann n := fun S => star (a S)

@[simp] lemma conjG_apply {n : ℕ} (a : Grassmann n) (S : Finset (Fin n)) : conjG a S = star (a S) := rfl
lemma conjG_zero {n : ℕ} : conjG (0 : Grassmann n) = 0 := by ext S; simp
lemma conjG_one {n : ℕ} : conjG (1 : Grassmann n) = 1 := by ext S; simp [one_apply]
lemma conjG_add {n : ℕ} (a b : Grassmann n) : conjG (a + b) = conjG a + conjG b := by ext S; simp
lemma conjG_neg {n : ℕ} (a : Grassmann n) : conjG (-a) = -conjG a := by ext S; simp
lemma conjG_smul {n : ℕ} (c : ℂ) (a : Grassmann n) : conjG (c • a) = star c • conjG a := by ext S; simp
lemma conjG_monomial {n : ℕ} (S : Finset (Fin n)) : conjG (monomial S) = monomial S := by
  ext T; simp [monomial_apply]
lemma conjG_gen {n : ℕ} (i : Fin n) : conjG (gen i) = gen i := conjG_monomial {i}
lemma conjG_mul {n : ℕ} (a b : Grassmann n) : conjG (a * b) = conjG a * conjG b := by
  ext U; simp only [conjG_apply, mul_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun S _ => ?_
  have hws : star (wedgeSign S (U \ S)) = wedgeSign S (U \ S) := by simp [wedgeSign]
  rw [hws]

/-- Involution swapping paired indices `2i ↔ 2i + 1` in `Fin (2 * m)`. -/
def swapPairIdx {m : ℕ} (r : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1, by split_ifs <;> omega⟩

lemma swapPairIdx_psiBarIdx {m : ℕ} (i : Fin m) : swapPairIdx (psiBarIdx i) = psiIdx i := by
  ext; simp [swapPairIdx, psiBarIdx, psiIdx]
lemma swapPairIdx_psiIdx {m : ℕ} (i : Fin m) : swapPairIdx (psiIdx i) = psiBarIdx i := by
  ext; simp [swapPairIdx, psiBarIdx, psiIdx]

/-- Sign extension from `Fin m` to paired indices `Fin (2 * m)`. -/
def sExt {m : ℕ} (s : Fin m → ℂ) (r : Fin (2 * m)) : ℂ := s ⟨r.1 / 2, by omega⟩
lemma sExt_psiBarIdx {m : ℕ} (s : Fin m → ℂ) (i : Fin m) : sExt s (psiBarIdx i) = s i := by
  simp [sExt, psiBarIdx]
lemma sExt_psiIdx {m : ℕ} (s : Fin m → ℂ) (i : Fin m) : sExt s (psiIdx i) = s i := by
  have h : (2 * i.1 + 1) / 2 = i.1 := by omega
  simp [sExt, psiIdx, h]

/-- Linear anti-automorphism `Grassmann (2 * m) →ₐ[ℂ] (Grassmann (2 * m))ᵐᵒᵖ`. -/
def revAlgHom {m : ℕ} (s : Fin m → ℂ) : Grassmann (2 * m) →ₐ[ℂ] (Grassmann (2 * m))ᵐᵒᵖ :=
  evalOdd (fun r => MulOpposite.op (sExt s r • gen (swapPairIdx r)))
    (fun r => by
      change MulOpposite.op ((sExt s r • gen (swapPairIdx r)) * (sExt s r • gen (swapPairIdx r))) = 0
      rw [smul_mul_smul_comm, gen_mul_self, smul_zero]; rfl)
    (fun r₁ r₂ => by
      change MulOpposite.op ((sExt s r₂ • gen (swapPairIdx r₂)) * (sExt s r₁ • gen (swapPairIdx r₁))) =
        -MulOpposite.op ((sExt s r₁ • gen (swapPairIdx r₁)) * (sExt s r₂ • gen (swapPairIdx r₂)))
      rw [smul_mul_smul_comm, smul_mul_smul_comm, gen_mul_comm (swapPairIdx r₂), smul_neg,
        mul_comm (sExt s r₂)]; rfl)

/-- **Osterwalder–Seiler antilinear anti-automorphism** on `Grassmann (2 * m)`. -/
def thetaSign {m : ℕ} (s : Fin m → ℂ) (a : Grassmann (2 * m)) : Grassmann (2 * m) :=
  (revAlgHom s (conjG a)).unop

section ThetaSignProps
variable {m : ℕ} (s : Fin m → ℂ)

lemma thetaSign_zero : thetaSign s 0 = 0 := by simp [thetaSign, conjG_zero]
lemma thetaSign_one : thetaSign s 1 = 1 := by simp [thetaSign, conjG_one]
lemma thetaSign_add (a b : Grassmann (2 * m)) :
    thetaSign s (a + b) = thetaSign s a + thetaSign s b := by simp [thetaSign, conjG_add]
lemma thetaSign_neg (a : Grassmann (2 * m)) : thetaSign s (-a) = -thetaSign s a := by
  simp [thetaSign, conjG_neg]
lemma thetaSign_smul (c : ℂ) (a : Grassmann (2 * m)) :
    thetaSign s (c • a) = star c • thetaSign s a := by simp [thetaSign, conjG_smul]
lemma thetaSign_mul (a b : Grassmann (2 * m)) :
    thetaSign s (a * b) = thetaSign s b * thetaSign s a := by simp [thetaSign, conjG_mul]
lemma thetaSign_sum {ι : Type*} (t : Finset ι) (f : ι → Grassmann (2 * m)) :
    thetaSign s (∑ i ∈ t, f i) = ∑ i ∈ t, thetaSign s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [thetaSign_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, thetaSign_add, ih]
lemma thetaSign_gen (r : Fin (2 * m)) :
    thetaSign s (gen r) = sExt s r • gen (swapPairIdx r) := by
  simp [thetaSign, conjG_gen, revAlgHom, evalOdd_gen]
lemma thetaSign_psiBar (i : Fin m) : thetaSign s (psiBar i) = s i • psi i := by
  rw [psiBar, thetaSign_gen, sExt_psiBarIdx, swapPairIdx_psiBarIdx, psi]
lemma thetaSign_psi (i : Fin m) : thetaSign s (psi i) = s i • psiBar i := by
  rw [psi, thetaSign_gen, sExt_psiIdx, swapPairIdx_psiIdx, psiBar]
lemma thetaSign_pow (a : Grassmann (2 * m)) : ∀ k : ℕ, thetaSign s (a ^ k) = (thetaSign s a) ^ k
  | 0 => by simp [thetaSign_one]
  | k + 1 => by rw [pow_succ, pow_succ', thetaSign_mul, thetaSign_pow a k]
lemma thetaSign_gExp (a : Grassmann (2 * m)) : thetaSign s (gExp a) = gExp (thetaSign s a) := by
  unfold gExp; rw [thetaSign_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [thetaSign_smul, thetaSign_pow]; simp

lemma thetaSign_fermionAction (M : Matrix (Fin m) (Fin m) ℂ) :
    thetaSign s (fermionAction M) = fermionAction (Matrix.diagonal s * Mᴴ * Matrix.diagonal s) := by
  unfold fermionAction; rw [thetaSign_sum]
  simp_rw [thetaSign_sum, thetaSign_smul, thetaSign_mul, thetaSign_psi, thetaSign_psiBar,
    smul_mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]; ring

lemma thetaSign_list_prod_gen : ∀ (L : List (Fin (2 * m))),
    thetaSign s (L.map gen).prod = (L.reverse.map fun r => sExt s r • gen (swapPairIdx r)).prod
  | [] => by simp [thetaSign_one]
  | r :: t => by
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
        List.prod_append, List.prod_nil, mul_one, thetaSign_mul, thetaSign_gen, thetaSign_list_prod_gen t]

lemma thetaSign_monomial_parity (S : Finset (Fin (2 * m))) :
    ∀ U : Finset (Fin (2 * m)), U.card ≠ S.card → thetaSign s (monomial S) U = 0 := by
  have hhom : ∀ (L : List (Fin (2 * m))) (U : Finset (Fin (2 * m))),
      U.card ≠ L.length → (L.map fun r => sExt s r • gen (swapPairIdx r)).prod U = 0 := by
    intro L; induction L with
    | nil => intro U hne; exact one_apply_ne (fun h => hne (by simp [h]))
    | cons r t ih =>
      intro U hne; simp only [List.map_cons, List.prod_cons, List.length_cons] at hne ⊢
      rw [mul_apply]; refine Finset.sum_eq_zero fun A hA => ?_
      rw [smul_apply, gen, monomial_apply]
      by_cases hAeq : A = {swapPairIdx r}
      · subst hAeq
        have hcard : (U \ {swapPairIdx r}).card ≠ t.length := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hA)
          simp only [Finset.card_singleton] at hs; omega
        simp [ih _ hcard]
      · simp [hAeq]
  intro U hne; rw [← list_prod_gen_sort, thetaSign_list_prod_gen]
  exact hhom _ U (by simpa using hne)

lemma isOdd_thetaSign {a : Grassmann (2 * m)} (ha : IsOdd a) : IsOdd (thetaSign s a) := by
  intro U hU; conv_lhs => rw [eq_sum_monomial a]; rw [thetaSign_sum, sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_; rw [thetaSign_smul, smul_apply]
  by_cases hSe : Even S.card; · simp [ha S hSe]
  · simp [thetaSign_monomial_parity s S U (fun h => hSe (h ▸ hU))]

lemma isEven_thetaSign {a : Grassmann (2 * m)} (ha : IsEven a) : IsEven (thetaSign s a) := by
  intro U hU; conv_lhs => rw [eq_sum_monomial a]; rw [thetaSign_sum, sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_; rw [thetaSign_smul, smul_apply]
  by_cases hSo : Odd S.card; · simp [ha S hSo]
  · simp [thetaSign_monomial_parity s S U (fun h => hSo (h ▸ hU))]

/-- **Exact Berezin Conjugation Identity:** `berezinInt (thetaSign s a) = star (berezinInt a)`. -/
theorem berezinInt_thetaSign (hs_sq : ∀ i : Fin m, s i * s i = 1) (a : Grassmann (2 * m)) :
    berezinInt (thetaSign s a) = star (berezinInt a) := by
  have htop : thetaSign s (monomial (Finset.univ : Finset (Fin (2 * m)))) = monomial Finset.univ := by
    rw [← finProd_psiBar_mul_psi]
    have hL : ∀ (L : List (Fin m)),
        thetaSign s (L.map fun i => psiBar i * psi i).prod = (L.map fun i => psiBar i * psi i).prod := by
      intro L; induction L with
      | nil => simp [thetaSign_one]
      | cons i t ih =>
        simp only [List.map_cons, List.prod_cons, thetaSign_mul, ih]
        have hi : thetaSign s (psi i) * thetaSign s (psiBar i) = psiBar i * psi i := by
          rw [thetaSign_psi, thetaSign_psiBar, smul_mul_smul_comm, hs_sq i, one_smul]
        rw [hi, (isEven_psiBar_mul_psi i i).mul_comm]
    exact hL (List.finRange m)
  conv_lhs => rw [eq_sum_monomial a]
  rw [thetaSign_sum, map_sum, Finset.sum_eq_single (Finset.univ : Finset (Fin (2 * m)))]
  · rw [thetaSign_smul, htop, map_smul, berezinInt_monomial_univ, smul_eq_mul, mul_one]; rfl
  · intro S _ hS; rw [thetaSign_smul, map_smul, smul_eq_mul]
    have hne : (Finset.univ : Finset (Fin (2 * m))).card ≠ S.card :=
      (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)).ne'
    rw [berezinInt_apply, thetaSign_monomial_parity s S Finset.univ hne, mul_zero]
  · intro h; simp at h

end ThetaSignProps

lemma embedL_monomial {m n : ℕ} (S : Finset (Fin m)) :
    embedL (n := n) (monomial S) = monomial (S.map (Fin.castAddEmb n)) := by
  rw [embedL, evalOdd_monomial]
  have hm : (S.sort (· ≤ ·)).map (fun i => gen (Fin.castAdd n i)) =
      ((S.sort (· ≤ ·)).map (Fin.castAdd n)).map gen := by rw [List.map_map]; rfl
  have hSlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hlt : ((S.sort (· ≤ ·)).map (Fin.castAdd n)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (hSlt.imp fun h => h)
  rw [hm, list_prod_gen_of_pairwise_lt _ hlt]
  congr 1; ext z; simp

lemma embedR_monomial {m n : ℕ} (S : Finset (Fin n)) :
    embedR (m := m) (monomial S) = monomial (S.map (Fin.natAddEmb m)) := by
  rw [embedR, evalOdd_monomial]
  have hm : (S.sort (· ≤ ·)).map (fun j => gen (Fin.natAdd m j)) =
      ((S.sort (· ≤ ·)).map (Fin.natAdd m)).map gen := by rw [List.map_map]; rfl
  have hSlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  rw [hm, list_prod_gen_of_pairwise_lt _ (List.pairwise_map.mpr (hSlt.imp fun h => Nat.add_lt_add_left h m))]
  congr 1; ext z; simp

lemma embedL_isEven {m n : ℕ} {a : Grassmann m} (ha : IsEven a) : IsEven (embedL (n := n) a) := by
  intro U hU; conv_lhs => rw [eq_sum_monomial a]; rw [map_sum, sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hSo : Odd S.card; · simp [ha S hSo]
  · rw [map_smul, smul_apply, embedL_monomial, monomial_apply]
    simp [show U ≠ S.map (Fin.castAddEmb n) from fun h => hSo (by rw [← Finset.card_map (Fin.castAddEmb n), ← h]; exact hU)]

lemma embedL_isOdd {m n : ℕ} {a : Grassmann m} (ha : IsOdd a) : IsOdd (embedL (n := n) a) := by
  intro U hU; conv_lhs => rw [eq_sum_monomial a]; rw [map_sum, sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hSe : Even S.card; · simp [ha S hSe]
  · rw [map_smul, smul_apply, embedL_monomial, monomial_apply]
    simp [show U ≠ S.map (Fin.castAddEmb n) from fun h => hSe (by rw [← Finset.card_map (Fin.castAddEmb n), ← h]; exact hU)]

lemma embedR_isEven {m n : ℕ} {a : Grassmann n} (ha : IsEven a) : IsEven (embedR (m := m) a) := by
  intro U hU; conv_lhs => rw [eq_sum_monomial a]; rw [map_sum, sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hSo : Odd S.card; · simp [ha S hSo]
  · rw [map_smul, smul_apply, embedR_monomial, monomial_apply]
    simp [show U ≠ S.map (Fin.natAddEmb m) from fun h => hSo (by rw [← Finset.card_map (Fin.natAddEmb m), ← h]; exact hU)]

lemma embedR_isOdd {m n : ℕ} {a : Grassmann n} (ha : IsOdd a) : IsOdd (embedR (m := m) a) := by
  intro U hU; conv_lhs => rw [eq_sum_monomial a]; rw [map_sum, sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hSe : Even S.card; · simp [ha S hSe]
  · rw [map_smul, smul_apply, embedR_monomial, monomial_apply]
    simp [show U ≠ S.map (Fin.natAddEmb m) from fun h => hSe (by rw [← Finset.card_map (Fin.natAddEmb m), ← h]; exact hU)]

private lemma oddList_prod_parity {n : ℕ} : ∀ (L : List (Grassmann n)), (∀ x ∈ L, IsOdd x) →
    (Even L.length → IsEven L.prod) ∧ (Odd L.length → IsOdd L.prod)
  | [], _ => ⟨fun _ => isEven_one, fun h => absurd h (Nat.not_odd_iff_even.mpr Even.zero)⟩
  | x :: t, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := oddList_prod_parity t fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hev_odd : ∀ {a b : Grassmann n}, IsOdd a → IsEven b → IsOdd (a * b) := fun {a b} ha hb U hU => by
      rw [mul_apply]; refine Finset.sum_eq_zero fun S hS => ?_
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)
      rcases Nat.even_or_odd S.card with hSe | hSo
      · simp [ha S hSe]
      · simp [hb (U \ S) (by rcases hU with ⟨k, hk⟩; rcases hSo with ⟨j, hj⟩; exact ⟨k - j - 1, by omega⟩)]
    simp only [List.length_cons, List.prod_cons]
    refine ⟨fun he => hx.mul_isOdd_isEven (ih.2 (by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)),
      fun ho => hev_odd hx (ih.1 (by rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩))⟩

private lemma oddList_pair_factor {m : ℕ} (s : Fin m → ℂ) :
    ∀ (L : List (Grassmann (2 * m))), (∀ x ∈ L, IsOdd x) →
      (L.map fun x => embedL (n := 2 * m) (thetaSign s x) * embedR (m := 2 * m) x).prod =
        embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod
  | [], _ => by simp [thetaSign_one]
  | x :: t, h => by
    have hx := h x (List.mem_cons_self ..)
    have ht : ∀ y ∈ t, IsOdd y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih := oddList_pair_factor s t ht
    simp only [List.map_cons, List.prod_cons, ih, thetaSign_mul, map_mul]
    rcases Nat.even_or_odd t.length with he | ho
    · have hLe := embedL_isEven (n := 2 * m) (isEven_thetaSign s ((oddList_prod_parity t ht).1 he))
      calc _ = embedL (thetaSign s x) * ((embedR x * embedL (thetaSign s t.prod)) * embedR t.prod) := by simp [mul_assoc]
        _ = (embedL (thetaSign s x) * embedL (thetaSign s t.prod)) * (embedR x * embedR t.prod) := by rw [← hLe.mul_comm (embedR x)]; simp [mul_assoc]
        _ = _ := by rw [hLe.mul_comm]
    · have hLo := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s ((oddList_prod_parity t ht).2 ho))
      have hRx := embedR_isOdd (m := 2 * m) hx
      have hLx := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s hx)
      calc _ = embedL (thetaSign s x) * ((embedR x * embedL (thetaSign s t.prod)) * embedR t.prod) := by simp [mul_assoc]
        _ = -(embedL (thetaSign s x) * embedL (thetaSign s t.prod)) * (embedR x * embedR t.prod) := by rw [hRx.mul_comm_neg hLo]; simp [mul_assoc]
        _ = _ := by rw [hLx.mul_comm_neg hLo, neg_neg]

private lemma berezinInt_os_pair_mul_prod {m : ℕ} (s : Fin m → ℂ)
    (hs_sq : ∀ i : Fin m, s i * s i = 1) (X Y : Grassmann (2 * m))
    (L : List (Grassmann (2 * m))) (hL : ∀ x ∈ L, IsOdd x) :
    berezinInt (embedL (n := 2 * m) (thetaSign s X) * embedR (m := 2 * m) Y *
        (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod)) =
      star (berezinInt (X * L.prod)) * berezinInt (Y * L.prod) := by
  have hpar := oddList_prod_parity L hL
  rcases Nat.even_or_odd L.length with he | ho
  · have hP := embedL_isEven (n := 2 * m) (isEven_thetaSign s (hpar.1 he))
    have hrearr : embedL (n := 2 * m) (thetaSign s X) * embedR (m := 2 * m) Y *
        (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod) =
        embedL (n := 2 * m) (thetaSign s (X * L.prod)) * embedR (m := 2 * m) (Y * L.prod) := by
      rw [thetaSign_mul, map_mul, map_mul]
      calc _ = embedL (thetaSign s X) * ((embedR Y * embedL (thetaSign s L.prod)) * embedR L.prod) := by simp [mul_assoc]
        _ = (embedL (thetaSign s X) * embedL (thetaSign s L.prod)) * (embedR Y * embedR L.prod) := by rw [← hP.mul_comm (embedR Y)]; simp [mul_assoc]
        _ = _ := by rw [hP.mul_comm]
    rw [hrearr, berezinInt_embedL_mul_embedR, berezinInt_thetaSign s hs_sq]
  · let evenPart : Grassmann (2 * m) → Grassmann (2 * m) := fun a S => if Even S.card then a S else 0
    let oddPart : Grassmann (2 * m) → Grassmann (2 * m) := fun a S => if Odd S.card then a S else 0
    have hsplit : ∀ a : Grassmann (2 * m), a = evenPart a + oddPart a := fun a => by
      ext S; rw [add_apply]
      change a S = (if Even S.card then a S else 0) + (if Odd S.card then a S else 0)
      rcases Nat.even_or_odd S.card with h | h
      · rw [if_pos h, if_neg (Nat.not_odd_iff_even.mpr h), add_zero]
      · rw [if_neg (Nat.not_even_iff_odd.mpr h), if_pos h, zero_add]
    have hLo := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s (hpar.2 ho))
    have hEvZero : ∀ a : Grassmann (2 * m), IsEven a → berezinInt (a * L.prod) = 0 := fun a ha => by
      have hprodOdd : IsOdd (a * L.prod) := fun U hU => by
        rw [mul_apply]; refine Finset.sum_eq_zero fun S hS => ?_
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)
        rcases Nat.even_or_odd S.card with hSe | hSo
        · simp [hpar.2 ho (U \ S) (by rcases hU with ⟨k, hk⟩; rcases hSe with ⟨j, hj⟩; exact ⟨k - j, by omega⟩)]
        · simp [ha S hSo]
      exact hprodOdd Finset.univ (by simp)
    have hterm_calc : ∀ (A B : Grassmann (2 * m)),
        (IsEven A ∨ IsOdd A) → (IsEven B ∨ IsOdd B) →
        berezinInt (embedL (n := 2 * m) (thetaSign s A) * embedR (m := 2 * m) B *
            (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod)) =
          star (berezinInt (A * L.prod)) * berezinInt (B * L.prod) := fun A B hA hB => by
      rcases hA with hAe | hAo <;> rcases hB with hBe | hBo
      · have hLAe := embedL_isEven (n := 2 * m) (isEven_thetaSign s hAe)
        have hRBe := embedR_isEven (m := 2 * m) hBe
        have hr : embedL (n := 2 * m) (thetaSign s A) * embedR (m := 2 * m) B *
            (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod) =
            embedL (n := 2 * m) (thetaSign s (A * L.prod)) * embedR (m := 2 * m) (B * L.prod) := by
          rw [thetaSign_mul, map_mul, map_mul]
          calc _ = embedL (thetaSign s A) * ((embedR B * embedL (thetaSign s L.prod)) * embedR L.prod) := by simp [mul_assoc]
            _ = (embedL (thetaSign s A) * embedL (thetaSign s L.prod)) * (embedR B * embedR L.prod) := by rw [hRBe.mul_comm]; simp [mul_assoc]
            _ = _ := by rw [hLAe.mul_comm]
        rw [hr, berezinInt_embedL_mul_embedR, berezinInt_thetaSign s hs_sq]
      · have hLAe := embedL_isEven (n := 2 * m) (isEven_thetaSign s hAe)
        have hRBo := embedR_isOdd (m := 2 * m) hBo
        have hr : embedL (n := 2 * m) (thetaSign s A) * embedR (m := 2 * m) B *
            (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod) =
            -(embedL (n := 2 * m) (thetaSign s (A * L.prod)) * embedR (m := 2 * m) (B * L.prod)) := by
          rw [thetaSign_mul, map_mul, map_mul]
          calc _ = embedL (thetaSign s A) * ((embedR B * embedL (thetaSign s L.prod)) * embedR L.prod) := by simp [mul_assoc]
            _ = -(embedL (thetaSign s A) * embedL (thetaSign s L.prod)) * (embedR B * embedR L.prod) := by rw [hRBo.mul_comm_neg hLo]; simp [mul_assoc]
            _ = _ := by rw [hLAe.mul_comm, neg_mul]
        rw [hr, map_neg, berezinInt_embedL_mul_embedR, berezinInt_thetaSign s hs_sq, hEvZero A hAe]; simp
      · have hLAo := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s hAo)
        have hRBe := embedR_isEven (m := 2 * m) hBe
        have hr : embedL (n := 2 * m) (thetaSign s A) * embedR (m := 2 * m) B *
            (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod) =
            -(embedL (n := 2 * m) (thetaSign s (A * L.prod)) * embedR (m := 2 * m) (B * L.prod)) := by
          rw [thetaSign_mul, map_mul, map_mul]
          calc _ = embedL (thetaSign s A) * ((embedR B * embedL (thetaSign s L.prod)) * embedR L.prod) := by simp [mul_assoc]
            _ = (embedL (thetaSign s A) * embedL (thetaSign s L.prod)) * (embedR B * embedR L.prod) := by rw [hRBe.mul_comm]; simp [mul_assoc]
            _ = _ := by rw [hLAo.mul_comm_neg hLo, neg_mul]
        rw [hr, map_neg, berezinInt_embedL_mul_embedR, hEvZero B hBe]; simp
      · have hLAo := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s hAo)
        have hRBo := embedR_isOdd (m := 2 * m) hBo
        have hr : embedL (n := 2 * m) (thetaSign s A) * embedR (m := 2 * m) B *
            (embedL (n := 2 * m) (thetaSign s L.prod) * embedR (m := 2 * m) L.prod) =
            embedL (n := 2 * m) (thetaSign s (A * L.prod)) * embedR (m := 2 * m) (B * L.prod) := by
          rw [thetaSign_mul, map_mul, map_mul]
          calc _ = embedL (thetaSign s A) * ((embedR B * embedL (thetaSign s L.prod)) * embedR L.prod) := by simp [mul_assoc]
            _ = -(embedL (thetaSign s A) * embedL (thetaSign s L.prod)) * (embedR B * embedR L.prod) := by rw [hRBo.mul_comm_neg hLo]; simp [mul_assoc]
            _ = _ := by rw [hLAo.mul_comm_neg hLo, neg_neg]
        rw [hr, berezinInt_embedL_mul_embedR, berezinInt_thetaSign s hs_sq]
    have hev : ∀ a, IsEven (evenPart a) := fun a S hS => by simp [evenPart, Nat.not_even_iff_odd.mpr hS]
    have hodd : ∀ a, IsOdd (oddPart a) := fun a S hS => by simp [oddPart, Nat.not_odd_iff_even.mpr hS]
    conv_lhs => rw [hsplit X, hsplit Y]
    conv_rhs => rw [hsplit X, hsplit Y]
    simp only [thetaSign_add, map_add, add_mul, mul_add, star_add]
    rw [hterm_calc _ _ (Or.inl (hev X)) (Or.inl (hev Y)), hterm_calc _ _ (Or.inl (hev X)) (Or.inr (hodd Y)),
      hterm_calc _ _ (Or.inr (hodd X)) (Or.inl (hev Y)), hterm_calc _ _ (Or.inr (hodd X)) (Or.inr (hodd Y))]

/-- **Osterwalder–Seiler (1978) Lemma 2.1 — Exact Grassmann Crossing-Exponential Kernel Identity:**
`∫ embedL(Θ X) * embedR(Y) * gExp(c ∑_r embedL(Θ a_r) * embedR(a_r)) =
 ∑_{S ⊆ Fin k} c^{|S|} * star(∫ X P_S) * (∫ Y P_S)`. -/
theorem berezinInt_os_crossing_kernel {m k : ℕ} (s : Fin m → ℂ)
    (hs_sq : ∀ i : Fin m, s i * s i = 1) (a : Fin k → Grassmann (2 * m))
    (ha : ∀ r, IsOdd (a r)) (c : ℝ) (X Y : Grassmann (2 * m)) :
    berezinInt (embedL (n := 2 * m) (thetaSign s X) * embedR (m := 2 * m) Y *
        gExp ((c : ℂ) • ∑ r : Fin k, embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r))) =
      ∑ S : Finset (Fin k), ((c : ℂ) ^ S.card) *
        star (berezinInt (X * ((S.sort (· ≤ ·)).map a).prod)) *
        berezinInt (Y * ((S.sort (· ≤ ·)).map a).prod) := by
  let t : Fin k → Grassmann (2 * m + 2 * m) :=
    fun r => (c : ℂ) • (embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r))
  have ht_even : ∀ r, IsEven (t r) ∧ t r ∅ = 0 := fun r => by
    have hL := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s (ha r))
    have hR := embedR_isOdd (m := 2 * m) (ha r)
    exact ⟨(hL.mul_isOdd_isEven hR).smul _, by
      dsimp only [t]; rw [smul_apply, mul_apply_empty hL.apply_empty, mul_zero]⟩
  have ht_sq : ∀ r, t r * t r = 0 := fun r => by
    have hL := embedL_isOdd (n := 2 * m) (isOdd_thetaSign s (ha r))
    have hR := embedR_isOdd (m := 2 * m) (ha r)
    dsimp only [t]; rw [smul_mul_smul_comm]
    have h0 : (embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)) *
        (embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)) = 0 := by
      calc _ = embedL (thetaSign s (a r)) * ((embedR (a r) * embedL (thetaSign s (a r))) * embedR (a r)) := by simp [mul_assoc]
        _ = -((embedL (thetaSign s (a r)) * embedL (thetaSign s (a r))) * (embedR (a r) * embedR (a r))) := by
              rw [hR.mul_comm_neg hL]; simp [mul_assoc]
        _ = 0 := by rw [hL.mul_self_eq_zero, zero_mul, neg_zero]
    rw [h0, smul_zero]
  rw [Finset.smul_sum, gExp_sum_even t ht_even]
  have hprod : finProd (fun r : Fin k => gExp (t r)) = finProd (fun r : Fin k => 1 + t r) := by
    congr 1; funext r; exact gExp_of_sq_zero (ht_sq r)
  rw [hprod, finProd_one_add, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS_prod : ((S.sort (· ≤ ·)).map t).prod = ((c : ℂ) ^ S.card) •
      (((S.sort (· ≤ ·)).map fun r => embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)).prod) := by
    have haux : ∀ L : List (Fin k), (L.map t).prod = ((c : ℂ) ^ L.length) •
        ((L.map fun r => embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)).prod) := by
      intro L; induction L with
      | nil => simp
      | cons r l ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih, t, smul_mul_smul_comm, pow_succ, mul_comm]
    simpa using haux (S.sort (· ≤ ·))
  rw [hS_prod, mul_smul_comm, map_smul, smul_eq_mul]
  have hmap_eq : ((S.sort (· ≤ ·)).map fun r => embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)) =
      ((S.sort (· ≤ ·)).map a).map (fun x => embedL (n := 2 * m) (thetaSign s x) * embedR (m := 2 * m) x) := by
    rw [List.map_map]; rfl
  have hmemOdd : ∀ x ∈ (S.sort (· ≤ ·)).map a, IsOdd x := fun x hx => by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; exact ha r
  rw [hmap_eq, oddList_pair_factor s _ hmemOdd, berezinInt_os_pair_mul_prod s hs_sq X Y _ hmemOdd, mul_assoc]

/-- **Purely Algebraic Grassmann OS Reflection Positivity:** real and nonnegative for `X = Y`, `c ≥ 0`. -/
theorem berezinInt_os_crossing_nonneg {m k : ℕ} (s : Fin m → ℂ)
    (hs_sq : ∀ i : Fin m, s i * s i = 1) (a : Fin k → Grassmann (2 * m))
    (ha : ∀ r, IsOdd (a r)) {c : ℝ} (hc : 0 ≤ c) (X : Grassmann (2 * m)) :
    (berezinInt (embedL (n := 2 * m) (thetaSign s X) * embedR (m := 2 * m) X *
      gExp ((c : ℂ) • ∑ r : Fin k, embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)))).im = 0 ∧
    0 ≤ (berezinInt (embedL (n := 2 * m) (thetaSign s X) * embedR (m := 2 * m) X *
      gExp ((c : ℂ) • ∑ r : Fin k, embedL (n := 2 * m) (thetaSign s (a r)) * embedR (m := 2 * m) (a r)))).re := by
  rw [berezinInt_os_crossing_kernel s hs_sq a ha c X X]
  have hterm : ∀ S : Finset (Fin k), ((c : ℂ) ^ S.card) *
      star (berezinInt (X * ((S.sort (· ≤ ·)).map a).prod)) *
      berezinInt (X * ((S.sort (· ≤ ·)).map a).prod) =
      (((c ^ S.card * ‖berezinInt (X * ((S.sort (· ≤ ·)).map a).prod)‖ ^ 2 : ℝ) : ℂ)) := fun S => by
    rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simp_rw [hterm, ← Complex.ofReal_sum]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hc _) (sq_nonneg _)⟩

/-- Paired block-diagonal unitary change-of-variables matrix acting as `ψ̄ ↦ ψ̄ Gᴴ`, `ψ ↦ G ψ`. -/
def unitaryPairMat {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  fun r c =>
    if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then Gᴴ ⟨c.1 / 2, by omega⟩ ⟨r.1 / 2, by omega⟩
    else if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then G ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩ else 0

lemma unitaryPairMat_det {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (hG : G * Gᴴ = 1) :
    (unitaryPairMat G).det = 1 := by
  let σ : (Fin m ⊕ Fin m) ≃ Fin (2 * m) :=
    { toFun := Sum.elim psiBarIdx psiIdx
      invFun := fun r => if r.1 % 2 = 0 then .inl ⟨r.1 / 2, by omega⟩ else .inr ⟨r.1 / 2, by omega⟩
      left_inv := fun x => by rcases x with i | i <;> simp [psiBarIdx, psiIdx]; ext; simp; omega
      right_inv := fun r => by dsimp; split_ifs with h <;> ext <;> simp [psiBarIdx, psiIdx] <;> omega }
  rw [← Matrix.det_submatrix_equiv_self σ]
  have hblk : (unitaryPairMat G).submatrix σ σ = Matrix.fromBlocks (Gᴴ)ᵀ 0 0 G := by
    ext x y; rcases x with i | i <;> rcases y with j | j
    · simp [σ, unitaryPairMat, psiBarIdx]
    · simp [σ, unitaryPairMat, psiBarIdx, psiIdx]
    · simp [σ, unitaryPairMat, psiBarIdx, psiIdx]
    · simp [σ, unitaryPairMat, psiIdx, show (2 * i.1 + 1) / 2 = i.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, mul_comm, ← Matrix.det_mul, hG, Matrix.det_one]

/-- Coefficientwise continuity combinators for Grassmann-valued functions. -/
lemma continuous_grassmann_mul {X : Type*} [TopologicalSpace X] {n : ℕ} {f g : X → Grassmann n}
    (hf : ∀ S, Continuous fun x => f x S) (hg : ∀ S, Continuous fun x => g x S) (U : Finset (Fin n)) :
    Continuous fun x => (f x * g x) U := by
  simp_rw [mul_apply]
  exact continuous_finsetSum _ fun S _ => (continuous_const.mul (hf S)).mul (hg (U \ S))

lemma continuous_grassmann_pow {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → Grassmann n}
    (hf : ∀ S, Continuous fun x => f x S) : ∀ (k : ℕ) (U : Finset (Fin n)), Continuous fun x => (f x ^ k) U
  | 0, _ => continuous_const
  | k + 1, U => by
      simp_rw [pow_succ]; exact continuous_grassmann_mul (continuous_grassmann_pow hf k) hf U

lemma continuous_grassmann_gExp {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → Grassmann n}
    (hf : ∀ S, Continuous fun x => f x S) (U : Finset (Fin n)) : Continuous fun x => gExp (f x) U := by
  simp only [gExp, sum_apply, smul_apply]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_grassmann_pow hf k U)

lemma continuous_grassmann_thetaSign {X : Type*} [TopologicalSpace X] {m : ℕ} (s : Fin m → ℂ)
    {f : X → Grassmann (2 * m)} (hf : ∀ S, Continuous fun x => f x S) (U : Finset (Fin (2 * m))) :
    Continuous fun x => thetaSign s (f x) U := by
  have heq : ∀ x, thetaSign s (f x) U = ∑ S : Finset (Fin (2 * m)), star (f x S) * thetaSign s (monomial S) U := fun x => by
    conv_lhs => rw [eq_sum_monomial (f x)]; rw [thetaSign_sum, sum_apply]
    exact Finset.sum_congr rfl fun S _ => by rw [thetaSign_smul, smul_apply]
  simp_rw [heq]; exact continuous_finsetSum _ fun S _ => (continuous_star.comp (hf S)).mul continuous_const

lemma continuous_grassmann_embedL {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → Grassmann m} (hf : ∀ S, Continuous fun x => f x S) (U : Finset (Fin (m + n))) :
    Continuous fun x => embedL (n := n) (f x) U := by
  have heq : ∀ x, embedL (n := n) (f x) U = ∑ S : Finset (Fin m), f x S * embedL (n := n) (monomial S) U := fun x => by
    conv_lhs => rw [eq_sum_monomial (f x)]; rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun S _ => by rw [map_smul, smul_apply]
  simp_rw [heq]; exact continuous_finsetSum _ fun S _ => (hf S).mul continuous_const

lemma continuous_grassmann_embedR {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → Grassmann n} (hf : ∀ S, Continuous fun x => f x S) (U : Finset (Fin (m + n))) :
    Continuous fun x => embedR (m := m) (f x) U := by
  have heq : ∀ x, embedR (m := m) (f x) U = ∑ S : Finset (Fin n), f x S * embedR (m := m) (monomial S) U := fun x => by
    conv_lhs => rw [eq_sum_monomial (f x)]; rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun S _ => by rw [map_smul, smul_apply]
  simp_rw [heq]; exact continuous_finsetSum _ fun S _ => (hf S).mul continuous_const

lemma isEven_gExp {n : ℕ} {a : Grassmann n} (ha : IsEven a) : IsEven (gExp a) := by
  have hp : ∀ k : ℕ, IsEven (a ^ k) := fun k => by
    induction k with
    | zero => exact isEven_one
    | succ k ih =>
      rw [pow_succ]; intro U hU; rw [mul_apply]; refine Finset.sum_eq_zero fun S hS => ?_
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)
      rcases Nat.even_or_odd S.card with hSe | hSo
      · simp [ha (U \ S) (by rcases hU with ⟨u, hu⟩; rcases hSe with ⟨b, hb⟩; exact ⟨u - b, by omega⟩)]
      · simp [ih S hSo]
  exact IsEven.sum fun k _ => (hp k).smul _

/-- Paired index splitting `(Fin m ⊕ Fin m) ≃ Fin (2 * m)` sending `.inl i ↦ 2i`, `.inr i ↦ 2i + 1`. -/
def pairSplitEquiv (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2 * m) where
  toFun := Sum.elim psiBarIdx psiIdx
  invFun r := if r.1 % 2 = 0 then .inl ⟨r.1 / 2, by omega⟩ else .inr ⟨r.1 / 2, by omega⟩
  left_inv x := by rcases x with a | a <;> simp [psiBarIdx, psiIdx]; ext; simp; omega
  right_inv r := by dsimp; split_ifs with h <;> ext <;> simp [psiBarIdx, psiIdx] <;> omega

lemma continuous_grassmann_linChangeVar {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ r c, Continuous fun x => A x r c)
    {f : X → Grassmann n} (hf : ∀ S, Continuous fun x => f x S) (V : Finset (Fin n)) :
    Continuous fun x => linChangeVar (A x) (f x) V := by
  have hgen : ∀ r U, Continuous fun x => linChangeVar (A x) (gen r) U := fun r U => by
    simp only [linChangeVar, evalOdd_gen, Grassmann.sum_apply, Grassmann.smul_apply]
    exact continuous_finsetSum _ fun c _ => (hA r c).mul continuous_const
  have hmono : ∀ U W, Continuous fun x => linChangeVar (A x) (monomial U) W := fun U => by
    rw [← list_prod_gen_sort]
    induction (U.sort (· ≤ ·)) with
    | nil => intro W; simp only [List.map_nil, List.prod_nil, map_one]; exact continuous_const
    | cons r t ih =>
      intro W; simp only [List.map_cons, List.prod_cons, map_mul]
      exact continuous_grassmann_mul (hgen r) ih W
  have heq : ∀ x, linChangeVar (A x) (f x) V =
      ∑ U : Finset (Fin n), f x U * linChangeVar (A x) (monomial U) V := fun x => by
    conv_lhs => rw [eq_sum_monomial (f x)]; rw [map_sum, Grassmann.sum_apply]
    exact Finset.sum_congr rfl fun U _ => by rw [map_smul, Grassmann.smul_apply]
  simp_rw [heq]; exact continuous_finsetSum _ fun U _ => (hf U).mul (hmono U V)

end AlgebraicGrassmannOS

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
