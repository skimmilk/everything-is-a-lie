/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Grassmann.BerezinExp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Grassmann Universal Property, Berezin Integration, Determinant Law, and Fubini

Builds on `GrassmannBerezinExp.lean` to establish:

1. **Universal property (`evalOdd`):** Any square-zero, pairwise anticommuting family
   `v : Fin m → R` in a `ℂ`-algebra `R` induces a `ℂ`-algebra homomorphism
   `Grassmann m →ₐ[ℂ] R` mapping `gen i ↦ v i`.
2. **Berezin integral (`berezinInt`):** `berezinInt a := a Finset.univ`, with exact evaluation
   on monomials and transformation under odd algebra homomorphisms (`berezinInt_evalOdd_eq`).
3. **Linear change of variables (determinant law):**
   `finProd (fun i => ∑ j, A i j • gen j) = A.det • monomial Finset.univ`,
   `berezinInt (finProd fun i => ∑ j, A i j • gen j) = A.det`, and
   `berezinInt (linChangeVar A a) = A.det * berezinInt a`.
4. **Berezin Fubini / tensor factorization:**
   `embedL : Grassmann m →ₐ[ℂ] Grassmann (m + n)`,
   `embedR : Grassmann n →ₐ[ℂ] Grassmann (m + n)`, and
   `berezinInt (embedL a * embedR b) = berezinInt a * berezinInt b`.
-/

namespace EverythingIsALie.LatticeGauge.Grassmann

open scoped BigOperators

/-! ### 1. Universal property `evalOdd` -/

section Universal

variable {R : Type*} [Ring R]

private theorem mul_list_prod_eq_zero_of_mem {α : Type*} (v : α → R)
    (hsq : ∀ i, v i * v i = 0) (hanti : ∀ i j, v i * v j = -(v j * v i))
    {i : α} : ∀ {l : List α}, i ∈ l → v i * (l.map v).prod = 0
  | [], h => by simp at h
  | a :: t, h => by
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · rw [← mul_assoc, hsq, zero_mul]
    · rw [← mul_assoc, hanti i a, neg_mul, mul_assoc,
        mul_list_prod_eq_zero_of_mem v hsq hanti ht, mul_zero, neg_zero]

variable [Algebra ℂ R]

private theorem insert_sorted_prod {m : ℕ} (v : Fin m → R)
    (hanti : ∀ i j, v i * v j = -(v j * v i)) (i : Fin m) :
    ∀ (l : List (Fin m)), l.Pairwise (· < ·) → i ∉ l →
      v i * (l.map v).prod =
        ((-1 : ℂ) ^ (l.toFinset.filter (· < i)).card) •
          (((insert i l.toFinset).sort (· ≤ ·)).map v).prod
  | [], _, _ => by simp
  | a :: t, hlt, hni => by
    rw [List.pairwise_cons] at hlt
    have hne : i ≠ a := fun h => hni (h ▸ List.mem_cons_self ..)
    have hnit : i ∉ t := fun h => hni (List.mem_cons_of_mem _ h)
    rcases lt_or_gt_of_ne hne with hia | hai
    · have hfilt : ((a :: t).toFinset.filter (· < i)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx
        rcases hx with rfl | hxt
        · exact not_lt.mpr (le_of_lt hia)
        · exact not_lt.mpr (le_of_lt (lt_trans hia (hlt.1 x hxt)))
      have hsort : (insert i (a :: t).toFinset).sort (· ≤ ·) = i :: a :: t := by
        have hp : (i :: a :: t).Pairwise (· ≤ ·) := by
          rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxt
            · exact le_of_lt hia
            · exact le_of_lt (lt_trans hia (hlt.1 x hxt))
          · rw [List.pairwise_cons]
            exact ⟨fun x hx => le_of_lt (hlt.1 x hx), hlt.2.imp le_of_lt⟩
        have hnd : (i :: a :: t).Nodup := by
          rw [List.nodup_cons]
          refine ⟨hni, ?_⟩
          rw [List.nodup_cons]
          exact ⟨fun hm => lt_irrefl a (hlt.1 a hm), hlt.2.imp ne_of_lt⟩
        exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          ((insert i (a :: t).toFinset).pairwise_sort (· ≤ ·)) hp
          ((List.perm_ext_iff_of_nodup ((insert i (a :: t).toFinset).sort_nodup (· ≤ ·)) hnd).mpr
            fun x => by simp)
      rw [hfilt, pow_zero, one_smul, hsort]
      simp
    · have ih := insert_sorted_prod v hanti i t hlt.2 hnit
      have hfilt : ((a :: t).toFinset.filter (· < i)).card =
          (t.toFinset.filter (· < i)).card + 1 := by
        have ha_not : a ∉ t.toFinset := fun hm => lt_irrefl a (hlt.1 a (List.mem_toFinset.mp hm))
        rw [List.toFinset_cons, Finset.filter_insert, if_pos hai, Finset.card_insert_of_notMem]
        intro hm
        exact ha_not (Finset.mem_filter.mp hm).1
      have hsort : (insert i (a :: t).toFinset).sort (· ≤ ·) =
          a :: (insert i t.toFinset).sort (· ≤ ·) := by
        have hlt_sub : ∀ x ∈ (insert i t.toFinset).sort (· ≤ ·), a < x := by
          intro x hx
          rw [Finset.mem_sort, Finset.mem_insert, List.mem_toFinset] at hx
          rcases hx with rfl | hxt
          · exact hai
          · exact hlt.1 x hxt
        have hp : (a :: (insert i t.toFinset).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => le_of_lt (hlt_sub x hx),
            (insert i t.toFinset).pairwise_sort (· ≤ ·)⟩
        have hnd : (a :: (insert i t.toFinset).sort (· ≤ ·)).Nodup :=
          List.nodup_cons.mpr ⟨fun hm => lt_irrefl a (hlt_sub a hm),
            (insert i t.toFinset).sort_nodup (· ≤ ·)⟩
        exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          ((insert i (a :: t).toFinset).pairwise_sort (· ≤ ·)) hp
          ((List.perm_ext_iff_of_nodup ((insert i (a :: t).toFinset).sort_nodup (· ≤ ·)) hnd).mpr
            fun x => by simp [or_left_comm])
      rw [hfilt, hsort, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      rw [← mul_assoc, hanti i a, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ]
      simp [neg_smul, mul_comm]

private theorem list_prod_mul_sort_prod {m : ℕ} (v : Fin m → R)
    (hsq : ∀ i, v i * v i = 0) (hanti : ∀ i j, v i * v j = -(v j * v i)) :
    ∀ (L : List (Fin m)), L.Pairwise (· < ·) → ∀ (T : Finset (Fin m)),
      (L.map v).prod * ((T.sort (· ≤ ·)).map v).prod =
        if Disjoint L.toFinset T
        then wedgeSign L.toFinset T • (((L.toFinset ∪ T).sort (· ≤ ·)).map v).prod
        else 0
  | [], _, T => by simp
  | i :: l, hlt, T => by
    rw [List.pairwise_cons] at hlt
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [list_prod_mul_sort_prod v hsq hanti l hlt.2 T]
    by_cases hdisj : Disjoint (i :: l).toFinset T
    · have hdisj' : Disjoint l.toFinset T := hdisj.mono_left (by simp)
      have hiT : i ∉ T := Finset.disjoint_left.mp hdisj (by simp)
      have hil : i ∉ l.toFinset := fun hm => lt_irrefl i (hlt.1 i (List.mem_toFinset.mp hm))
      have hiU : i ∉ l.toFinset ∪ T := by simp [hil, hiT]
      have hsort_lt : ((l.toFinset ∪ T).sort (· ≤ ·)).Pairwise (· < ·) :=
        (((l.toFinset ∪ T).pairwise_sort (· ≤ ·)).and
          ((l.toFinset ∪ T).sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have hi_not_sort : i ∉ (l.toFinset ∪ T).sort (· ≤ ·) := by simpa using hiU
      have htoFin : ((l.toFinset ∪ T).sort (· ≤ ·)).toFinset = l.toFinset ∪ T := by
        ext x; simp
      rw [if_pos hdisj, if_pos hdisj', mul_smul_comm,
        insert_sorted_prod v hanti i _ hsort_lt hi_not_sort, htoFin, smul_smul]
      have hfilt : ((l.toFinset ∪ T).filter (· < i)).card = (T.filter (· < i)).card := by
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨hxl | hxT, hxi⟩
          · exact absurd hxi (not_lt.mpr (le_of_lt (hlt.1 x hxl)))
          · exact ⟨hxT, hxi⟩
        · rintro ⟨hxT, hxi⟩
          exact ⟨Or.inr hxT, hxi⟩
      have hinv : invCount (i :: l).toFinset T =
          (T.filter (· < i)).card + invCount l.toFinset T := by
        rw [List.toFinset_cons, invCount, Finset.sum_insert hil]
        rfl
      have hunion : insert i (l.toFinset ∪ T) = (i :: l).toFinset ∪ T := by
        ext x; simp
      rw [hfilt, hunion, wedgeSign, wedgeSign, hinv, pow_add, mul_comm]
    · rw [if_neg hdisj]
      by_cases hdisj' : Disjoint l.toFinset T
      · rw [if_pos hdisj', mul_smul_comm]
        have hiT : i ∈ T := by
          by_contra hni
          apply hdisj
          rw [List.toFinset_cons, Finset.disjoint_insert_left]
          exact ⟨hni, hdisj'⟩
        have himem : i ∈ (l.toFinset ∪ T).sort (· ≤ ·) := by simp [hiT]
        rw [mul_list_prod_eq_zero_of_mem v hsq hanti himem, smul_zero]
      · rw [if_neg hdisj', mul_zero]

/-- **Universal property of `Grassmann m`:** any family `v : Fin m → R` of square-zero,
pairwise anticommuting elements in a `ℂ`-algebra `R` induces a `ℂ`-algebra homomorphism
`Grassmann m →ₐ[ℂ] R` mapping `gen i ↦ v i`. -/
def evalOdd {m : ℕ} (v : Fin m → R) (hsq : ∀ i, v i * v i = 0)
    (hanti : ∀ i j, v i * v j = -(v j * v i)) : Grassmann m →ₐ[ℂ] R where
  toFun a := ∑ S : Finset (Fin m), a S • ((S.sort (· ≤ ·)).map v).prod
  map_one' := by
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; simp at h
  map_mul' a b := by
    conv_lhs => rw [eq_sum_monomial a, eq_sum_monomial b]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, monomial_mul_monomial]
    simp only [sum_apply, smul_apply]
    have hterm : ∀ S T : Finset (Fin m),
        (∑ U : Finset (Fin m),
          (if Disjoint S T then wedgeSign S T • monomial (S ∪ T) else 0) U •
            ((U.sort (· ≤ ·)).map v).prod) =
          ((S.sort (· ≤ ·)).map v).prod * ((T.sort (· ≤ ·)).map v).prod := by
      intro S T
      have hlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
          fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have hprod := list_prod_mul_sort_prod v hsq hanti (S.sort (· ≤ ·)) hlt T
      have htoFin : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
      rw [htoFin] at hprod
      rw [hprod]
      by_cases hST : Disjoint S T
      · simp only [hST, ↓reduceIte, smul_apply, monomial_apply]
        rw [Finset.sum_eq_single (S ∪ T)]
        · simp
        · intro U _ hU; simp [hU]
        · intro h; simp at h
      · simp [hST]
    calc
      ∑ U : Finset (Fin m),
          (∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
            (a S * b T) *
              (if Disjoint S T then wedgeSign S T • monomial (S ∪ T) else 0) U) •
            ((U.sort (· ≤ ·)).map v).prod
          = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), (a S * b T) •
              (∑ U : Finset (Fin m),
                (if Disjoint S T then wedgeSign S T • monomial (S ∪ T) else 0) U •
                  ((U.sort (· ≤ ·)).map v).prod) := by
            simp_rw [Finset.sum_smul, mul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => by simp_rw [Finset.smul_sum]
      _ = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), (a S * b T) •
            (((S.sort (· ≤ ·)).map v).prod * ((T.sort (· ≤ ·)).map v).prod) := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
            rw [hterm S T]
  map_zero' := by simp
  map_add' a b := by
    simp only [add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    rw [Finset.sum_eq_single ∅]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro S _ hS; simp [hS]
    · intro h; simp at h

@[simp]
theorem evalOdd_monomial {m : ℕ} (v : Fin m → R) (hsq : ∀ i, v i * v i = 0)
    (hanti : ∀ i j, v i * v j = -(v j * v i)) (S : Finset (Fin m)) :
    evalOdd v hsq hanti (monomial S) = ((S.sort (· ≤ ·)).map v).prod := by
  change ∑ T : Finset (Fin m), monomial S T • ((T.sort (· ≤ ·)).map v).prod = _
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [monomial_apply, hT]
  · intro h; simp at h

@[simp]
theorem evalOdd_gen {m : ℕ} (v : Fin m → R) (hsq : ∀ i, v i * v i = 0)
    (hanti : ∀ i j, v i * v j = -(v j * v i)) (i : Fin m) :
    evalOdd v hsq hanti (gen i) = v i := by
  rw [gen, evalOdd_monomial]
  simp

theorem evalOdd_monomial_univ {m : ℕ} (v : Fin m → R) (hsq : ∀ i, v i * v i = 0)
    (hanti : ∀ i j, v i * v j = -(v j * v i)) :
    evalOdd v hsq hanti (monomial Finset.univ) = finProd v := by
  rw [evalOdd_monomial, finProd]
  congr 2
  have hp : (List.finRange m).Pairwise (· ≤ ·) :=
    (List.pairwise_lt_finRange m).imp le_of_lt
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.univ.pairwise_sort (· ≤ ·)) hp
    ((List.perm_ext_iff_of_nodup (Finset.univ.sort_nodup (· ≤ ·)) (List.nodup_finRange m)).mpr
      fun x => by simp)

end Universal

/-! ### 2. Berezin integral -/

/-- The exact Berezin integral `∫ dθ_{n-1} ⋯ dθ_0 : Grassmann n →ₗ[ℂ] ℂ`, extracting the
coefficient of the top monomial `θ_0 ∧ ⋯ ∧ θ_{n-1}`. -/
def berezinInt {n : ℕ} : Grassmann n →ₗ[ℂ] ℂ where
  toFun a := a Finset.univ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Berezin

variable {n : ℕ}

@[simp]
theorem berezinInt_apply (a : Grassmann n) : berezinInt a = a Finset.univ := rfl

@[simp]
theorem berezinInt_monomial_univ : berezinInt (monomial (Finset.univ : Finset (Fin n))) = 1 := by
  simp [berezinInt, monomial_apply]

theorem berezinInt_monomial_ne {S : Finset (Fin n)} (hS : S ≠ Finset.univ) :
    berezinInt (monomial S) = 0 := by
  simp [berezinInt, monomial_apply, hS.symm]

theorem berezinInt_eq_zero_of_hasMaxDeg {d : ℕ} {a : Grassmann n}
    (ha : HasMaxDeg d a) (hd : d < n) : berezinInt a = 0 :=
  ha Finset.univ (by simpa using hd)

/-- General Berezin integral transformation under an odd algebra map between equal dimensions. -/
theorem berezinInt_evalOdd_eq {m : ℕ} (hmn : m = n) (v : Fin m → Grassmann n)
    (hodd : ∀ i, IsOdd (v i)) (hdeg : ∀ i, HasMaxDeg 1 (v i)) (a : Grassmann m) :
    berezinInt (evalOdd v (fun i => (hodd i).mul_self_eq_zero)
      (fun i j => (hodd i).mul_comm_neg (hodd j)) a) =
      berezinInt (finProd v) * berezinInt a := by
  conv_lhs => rw [eq_sum_monomial a]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin m))]
  · rw [map_smul, map_smul, evalOdd_monomial_univ]
    simp [mul_comm]
  · intro S _ hS
    rw [map_smul, map_smul, evalOdd_monomial]
    have hlt : S.card < n := by
      have hcard : S.card < m := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
      omega
    have hmd : HasMaxDeg S.card (((S.sort (· ≤ ·)).map v).prod) := by
      have h1 := hasMaxDeg_list_prod ((S.sort (· ≤ ·)).map v) fun x hx => by
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        exact hdeg i
      simpa using h1
    rw [berezinInt_eq_zero_of_hasMaxDeg hmd hlt, smul_zero]
  · intro h; simp at h

/-! ### 3. Linear change of variables (determinant law) -/

/-- Exact multilinear alternating form `v ↦ ∏_{i=0}^{n-1} (∑_j v_{ij} θ_j)`. -/
private def prodLinearAlt (n : ℕ) : AlternatingMap ℂ (Fin n → ℂ) (Grassmann n) (Fin n) where
  toFun v := finProd fun i : Fin n => ∑ j : Fin n, v i j • gen j
  map_update_add' v i x y := by
    have hlin : ∀ (L : List (Fin n)), i ∈ L → L.Nodup →
        (L.map (fun k => ∑ j : Fin n, Function.update v i (x + y) k j • gen j)).prod =
        (L.map (fun k => ∑ j : Fin n, Function.update v i x k j • gen j)).prod +
        (L.map (fun k => ∑ j : Fin n, Function.update v i y k j • gen j)).prod := by
      intro L hi hnd
      induction L with
      | nil => simp at hi
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hi with rfl | ht
        · have htail : ∀ (w : Fin n → ℂ),
              t.map (fun k => ∑ j : Fin n, Function.update v i w k j • gen j) =
              t.map (fun k => ∑ j : Fin n, v k j • gen j) := fun w =>
            List.map_congr_left fun k hk => by
              have hne : k ≠ i := fun h => hnd.1 (h ▸ hk)
              simp [Function.update_of_ne hne]
          rw [htail (x + y), htail x, htail y, ← add_mul]
          congr 1
          simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        · have hne : a ≠ i := fun h => hnd.1 (h ▸ ht)
          simp only [Function.update_of_ne hne]
          rw [ih ht hnd.2, mul_add]
    exact hlin (List.finRange n) (List.mem_finRange i) (List.nodup_finRange n)
  map_update_smul' v i c x := by
    have hlin : ∀ (L : List (Fin n)), i ∈ L → L.Nodup →
        (L.map (fun k => ∑ j : Fin n, Function.update v i (c • x) k j • gen j)).prod =
        c • (L.map (fun k => ∑ j : Fin n, Function.update v i x k j • gen j)).prod := by
      intro L hi hnd
      induction L with
      | nil => simp at hi
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hi with rfl | ht
        · have htail : ∀ (w : Fin n → ℂ),
              t.map (fun k => ∑ j : Fin n, Function.update v i w k j • gen j) =
              t.map (fun k => ∑ j : Fin n, v k j • gen j) := fun w =>
            List.map_congr_left fun k hk => by
              have hne : k ≠ i := fun h => hnd.1 (h ▸ hk)
              simp [Function.update_of_ne hne]
          rw [htail (c • x), htail x, ← smul_mul_assoc]
          congr 1
          simp [Pi.smul_apply, mul_smul, Finset.smul_sum]
        · have hne : a ≠ i := fun h => hnd.1 (h ▸ ht)
          simp only [Function.update_of_ne hne]
          rw [ih ht hnd.2, mul_smul_comm]
    exact hlin (List.finRange n) (List.mem_finRange i) (List.nodup_finRange n)
  map_eq_zero_of_eq' v i j hv hij := by
    let f : Fin n → Grassmann n := fun k => ∑ r : Fin n, v k r • gen r
    have hf_odd : ∀ k, IsOdd (f k) := fun k => IsOdd.sum fun r _ => (isOdd_gen r).smul _
    have hdup : ∀ (L : List (Fin n)) (a b : Fin n), a ∈ L → b ∈ L → a ≠ b → f a = f b →
        (L.map f).prod = 0 := by
      intro L
      induction L with
      | nil => intro _ _ ha; simp at ha
      | cons c t ih =>
        intro a b ha hb hab hfab
        simp only [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp ha with rfl | hat
        · rcases List.mem_cons.mp hb with rfl | hbt
          · exact absurd rfl hab
          · rw [hfab]
            exact mul_list_prod_eq_zero_of_mem f (fun k => (hf_odd k).mul_self_eq_zero)
              (fun k l => (hf_odd k).mul_comm_neg (hf_odd l)) hbt
        · rcases List.mem_cons.mp hb with rfl | hbt
          · rw [← hfab]
            exact mul_list_prod_eq_zero_of_mem f (fun k => (hf_odd k).mul_self_eq_zero)
              (fun k l => (hf_odd k).mul_comm_neg (hf_odd l)) hat
          · rw [ih a b hat hbt hab hfab, mul_zero]
    exact hdup (List.finRange n) i j (List.mem_finRange i) (List.mem_finRange j) hij
      (by simp [f, hv])

/-- **Linear change-of-variables determinant law:**
`∏_{i=0}^{n-1} (∑_j A_{ij} θ_j) = det(A) • monomial univ`. -/
theorem finProd_linear_gen (A : Matrix (Fin n) (Fin n) ℂ) :
    finProd (fun i : Fin n => ∑ j : Fin n, A i j • gen j) = A.det • monomial Finset.univ := by
  let e := Pi.basisFun ℂ (Fin n)
  let vA : Fin n → Fin n → ℂ := fun i j => A i j
  have hbasis : (prodLinearAlt n) e = monomial Finset.univ := by
    change finProd (fun i : Fin n => ∑ j : Fin n, e i j • gen j) = _
    have heq : (fun i : Fin n => ∑ j : Fin n, e i j • gen j) = gen := by
      ext i S
      rw [sum_apply, Finset.sum_eq_single i]
      · simp [e, Pi.basisFun_apply]
      · intro j _ hj; simp [e, Pi.basisFun_apply, hj]
      · intro h; simp at h
    rw [heq, finProd_gen]
  have hdet : e.det vA = A.det := by
    rw [Module.Basis.det_apply]
    have hmat : e.toMatrix vA = Matrix.transpose A := by
      ext i j
      simp [e, vA, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hmat, Matrix.det_transpose]
  ext S
  let coord : Grassmann n →ₗ[ℂ] ℂ :=
    { toFun := fun a => a S, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let g : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ := coord.compAlternatingMap (prodLinearAlt n)
  have hg := congr_fun (congr_arg DFunLike.coe (g.eq_smul_basis_det e)) vA
  change (finProd fun i : Fin n => ∑ j : Fin n, A i j • gen j) S =
    A.det * monomial Finset.univ S
  have hg' : (finProd fun i : Fin n => ∑ j : Fin n, A i j • gen j) S =
      ((prodLinearAlt n) e) S * e.det vA := hg
  rw [hg', hbasis, hdet, mul_comm]

/-- **Berezin determinant law:** `∫ ∏_i (∑_j A_{ij} θ_j) = det A`. -/
theorem berezinInt_finProd_linear_gen (A : Matrix (Fin n) (Fin n) ℂ) :
    berezinInt (finProd fun i : Fin n => ∑ j : Fin n, A i j • gen j) = A.det := by
  rw [finProd_linear_gen, map_smul, berezinInt_monomial_univ, smul_eq_mul, mul_one]

/-- Algebra endomorphism induced by a linear change of variables `θ_i ↦ ∑_j A_{ij} θ_j`. -/
def linChangeVar (A : Matrix (Fin n) (Fin n) ℂ) : Grassmann n →ₐ[ℂ] Grassmann n :=
  evalOdd (fun i => ∑ j : Fin n, A i j • gen j)
    (fun _ => (IsOdd.sum fun j _ => (isOdd_gen j).smul _).mul_self_eq_zero)
    (fun _ _ => (IsOdd.sum fun j _ => (isOdd_gen j).smul _).mul_comm_neg
      (IsOdd.sum fun j _ => (isOdd_gen j).smul _))

theorem berezinInt_linChangeVar (A : Matrix (Fin n) (Fin n) ℂ) (a : Grassmann n) :
    berezinInt (linChangeVar A a) = A.det * berezinInt a := by
  have h := berezinInt_evalOdd_eq (m := n) (n := n) rfl
    (fun i : Fin n => ∑ j : Fin n, A i j • gen j)
    (fun _ => IsOdd.sum fun j _ => (isOdd_gen j).smul _)
    (fun _ => HasMaxDeg.sum fun j _ => (hasMaxDeg_gen j).smul _) a
  simpa only [linChangeVar, berezinInt_finProd_linear_gen] using h

/-! ### 4. Berezin Fubini / tensor factorization -/

/-- Left tensor embedding `Grassmann m →ₐ[ℂ] Grassmann (m + n)` via `Fin.castAdd n`. -/
def embedL {m n : ℕ} : Grassmann m →ₐ[ℂ] Grassmann (m + n) :=
  evalOdd (fun i : Fin m => gen (Fin.castAdd n i))
    (fun _ => gen_mul_self _) (fun _ _ => gen_mul_comm _ _)

/-- Right tensor embedding `Grassmann n →ₐ[ℂ] Grassmann (m + n)` via `Fin.natAdd m`. -/
def embedR {m n : ℕ} : Grassmann n →ₐ[ℂ] Grassmann (m + n) :=
  evalOdd (fun j : Fin n => gen (Fin.natAdd m j))
    (fun _ => gen_mul_self _) (fun _ _ => gen_mul_comm _ _)

@[simp]
theorem embedL_gen {m n : ℕ} (i : Fin m) : embedL (n := n) (gen i) = gen (Fin.castAdd n i) :=
  evalOdd_gen _ _ _ i

@[simp]
theorem embedR_gen {m n : ℕ} (j : Fin n) : embedR (m := m) (gen j) = gen (Fin.natAdd m j) :=
  evalOdd_gen _ _ _ j

/-- **Berezin Fubini / tensor factorization:**
`∫_{m+n} (embedL a * embedR b) = (∫_m a) * (∫_n b)`. -/
theorem berezinInt_embedL_mul_embedR {m n : ℕ} (a : Grassmann m) (b : Grassmann n) :
    berezinInt (embedL a * embedR b) = berezinInt a * berezinInt b := by
  conv_lhs => rw [eq_sum_monomial a, eq_sum_monomial b]
  simp_rw [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  have hmono : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)),
      berezinInt (embedL (monomial S) * embedR (monomial T)) =
        (if S = Finset.univ then 1 else 0) * (if T = Finset.univ then 1 else 0) := by
    intro S T
    have hL : embedL (n := n) (monomial S) = monomial (S.map (Fin.castAddEmb n)) := by
      rw [embedL, evalOdd_monomial]
      have hmap : (S.sort (· ≤ ·)).map (fun i => gen (Fin.castAdd n i)) =
          ((S.sort (· ≤ ·)).map (Fin.castAdd n)).map gen := by
        rw [List.map_map]; rfl
      rw [hmap]
      have hSlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
          fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have hlt : ((S.sort (· ≤ ·)).map (Fin.castAdd n)).Pairwise (· < ·) :=
        List.pairwise_map.mpr (hSlt.imp fun h => h)
      rw [list_prod_gen_of_pairwise_lt _ hlt]
      congr 1; ext x; simp
    have hR : embedR (m := m) (monomial T) = monomial (T.map (Fin.natAddEmb m)) := by
      rw [embedR, evalOdd_monomial]
      have hmap : (T.sort (· ≤ ·)).map (fun j => gen (Fin.natAdd m j)) =
          ((T.sort (· ≤ ·)).map (Fin.natAdd m)).map gen := by
        rw [List.map_map]; rfl
      rw [hmap]
      have hTlt : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((T.pairwise_sort (· ≤ ·)).and (T.sort_nodup (· ≤ ·))).imp
          fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have hlt : ((T.sort (· ≤ ·)).map (Fin.natAdd m)).Pairwise (· < ·) :=
        List.pairwise_map.mpr (hTlt.imp fun h => Nat.add_lt_add_left h m)
      rw [list_prod_gen_of_pairwise_lt _ hlt]
      congr 1; ext x; simp
    have hdisj : Disjoint (S.map (Fin.castAddEmb n)) (T.map (Fin.natAddEmb m)) := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hxS hxT
      rcases hxS with ⟨i, _, rfl⟩
      rcases hxT with ⟨j, _, hj⟩
      have := congr_arg Fin.val hj
      dsimp at this
      omega
    have hinv : invCount (S.map (Fin.castAddEmb n)) (T.map (Fin.natAddEmb m)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hx hy
      rcases hx with ⟨i, _, rfl⟩
      rcases hy with ⟨j, _, rfl⟩
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd, not_lt]
      omega
    rw [hL, hR, monomial_mul_monomial, if_pos hdisj, wedgeSign, hinv, pow_zero, one_smul]
    by_cases hST : S = Finset.univ ∧ T = Finset.univ
    · rcases hST with ⟨rfl, rfl⟩
      have huniv : Finset.univ.map (Fin.castAddEmb n) ∪ Finset.univ.map (Fin.natAddEmb m) =
          Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x.1 < m
        · exact Or.inl ⟨⟨x.1, hx⟩, by ext; simp⟩
        · exact Or.inr ⟨⟨x.1 - m, by omega⟩, by ext; simp; omega⟩
      rw [huniv, berezinInt_monomial_univ]
      simp
    · have hne : S.map (Fin.castAddEmb n) ∪ T.map (Fin.natAddEmb m) ≠ Finset.univ := by
        intro huniv
        apply hST
        constructor
        · ext i
          simp only [Finset.mem_univ, iff_true]
          have hmem : Fin.castAdd n i ∈
              S.map (Fin.castAddEmb n) ∪ T.map (Fin.natAddEmb m) := by
            rw [huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
            Fin.natAddEmb_apply] at hmem
          rcases hmem with ⟨i', hi', hEq⟩ | ⟨j, _, hEq⟩
          · have hval : i'.1 = i.1 := by simpa using congr_arg Fin.val hEq
            exact (Fin.ext hval) ▸ hi'
          · have := congr_arg Fin.val hEq; dsimp at this; omega
        · ext j
          simp only [Finset.mem_univ, iff_true]
          have hmem : Fin.natAdd m j ∈
              S.map (Fin.castAddEmb n) ∪ T.map (Fin.natAddEmb m) := by
            rw [huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
            Fin.natAddEmb_apply] at hmem
          rcases hmem with ⟨i, _, hEq⟩ | ⟨j', hj', hEq⟩
          · have := congr_arg Fin.val hEq; dsimp at this; omega
          · have hval : j'.1 = j.1 := by
              have := congr_arg Fin.val hEq; dsimp at this; omega
            exact (Fin.ext hval) ▸ hj'
      rw [berezinInt_monomial_ne hne]
      by_cases hS : S = Finset.univ
      · have hT : T ≠ Finset.univ := fun h => hST ⟨hS, h⟩
        simp [hS, hT]
      · simp [hS]
  simp_rw [hmono]
  rw [Finset.sum_eq_single Finset.univ]
  · rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; simp at h
  · intro S _ hS; simp [hS]
  · intro h; simp at h

end Berezin

end EverythingIsALie.LatticeGauge.Grassmann
