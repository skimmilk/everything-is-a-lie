/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylCubicBridge

/-! # Exceptional `E₈`, `E₇`, & `E₆` as Native Mathlib `RootPairing`s + `GeckConstruction` All-Rep Anomaly Freedom
Constructs `E₈`, `E₇`, and `E₆` on purely rational subspaces of `Fin 8 → K` (zero `√3`, zero tables, zero structure predicate fields), matches their Bourbaki bases to `CartanMatrix.{E₈, E₇, E₆}`, proves `-1 ∈ W(E₈)`, `-1 ∈ W(E₇)`, zero `W(E₆)`-invariant cubics, and unconditional all-rep anomaly freedom. -/

namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open scoped Matrix
open LieAlgebra RootPairing
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Doubled `E₈` Lattice & Bourbaki Simple Roots -/
section E8LatticeEngine
/-- Integer dot product and doubled `E₈` root predicate (`v = 2 α`, `‖α‖² = 2`, uniform parity, `4 ∣ ∑ v_i`). -/
def dotZ (u v : Fin 8 → ℤ) : ℤ := ∑ i : Fin 8, u i * v i
def isE8Vec (v : Fin 8 → ℤ) : Prop := dotZ v v = 8 ∧ (∀ i : Fin 8, v i % 2 = v 0 % 2) ∧ 4 ∣ ∑ i : Fin 8, v i
lemma four_dvd_dotZ_of_isE8Vec {u v : Fin 8 → ℤ} (hu : isE8Vec u) (hv : isE8Vec v) : 4 ∣ dotZ u v := by
  set a : ℤ := u 0 % 2; set b : ℤ := v 0 % 2
  have h1 : 4 ∣ ∑ i : Fin 8, (u i - a) * (v i - b) := Finset.dvd_sum fun i _ => by
    have := hu.2.1 i; have := hv.2.1 i; obtain ⟨p, hp⟩ : 2 ∣ u i - a := Int.dvd_of_emod_eq_zero (by omega); obtain ⟨q, hq⟩ : 2 ∣ v i - b := Int.dvd_of_emod_eq_zero (by omega); exact ⟨p * q, by rw [hp, hq]; ring⟩
  rw [show dotZ u v = (∑ i, (u i - a) * (v i - b)) + b * (∑ i, u i) + a * (∑ i, v i) - 8 * (a * b) by
    rw [show (8 : ℤ) * (a * b) = ∑ _i : Fin 8, a * b by simp]; simp only [dotZ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
  exact dvd_sub (dvd_add (dvd_add h1 (dvd_mul_of_dvd_right hu.2.2 b)) (dvd_mul_of_dvd_right hv.2.2 a)) ⟨2 * (a * b), by ring⟩
lemma isE8Vec_refl {u v : Fin 8 → ℤ} (hu : isE8Vec u) (hv : isE8Vec v) : isE8Vec (v - (dotZ u v / 4) • u) := by
  set k : ℤ := dotZ u v / 4; have hk : 4 * k = dotZ u v := Int.mul_ediv_cancel' (four_dvd_dotZ_of_isE8Vec hu hv)
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [show dotZ (v - k • u) (v - k • u) = dotZ v v - 2 * k * dotZ u v + k * k * dotZ u u by
      simp only [dotZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, hv.1, hu.1, ← hk]; ring
  · have hui := hu.2.1 i; have hvi := hv.2.1 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; have : (k * u i) % 2 = (k * u 0) % 2 := (by rw [Int.mul_emod, hui, ← Int.mul_emod]); omega
  · rw [show (∑ i : Fin 8, (v - k • u) i) = (∑ i, v i) - k * ∑ i, u i by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]]
    exact dvd_sub hv.2.2 (dvd_mul_of_dvd_right hu.2.2 k)
lemma isE8Vec_bounds {v : Fin 8 → ℤ} (hv : isE8Vec v) (i : Fin 8) : -2 ≤ v i ∧ v i ≤ 2 := by
  have : v i * v i ≤ 8 := by rw [← hv.1]; exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  constructor <;> nlinarith
def halfVec (K : Type*) [Field K] (v : Fin 8 → ℤ) : Fin 8 → K := fun i => (v i : K) / 2
lemma halfVec_injective (K : Type*) [Field K] [CharZero K] : Function.Injective (halfVec K) := fun _ _ h =>
  funext fun i => Int.cast_injective ((div_left_inj' (by norm_num : (2 : K) ≠ 0)).mp (congrFun h i))
lemma dot_halfVec_eq_int (K : Type*) [Field K] [CharZero K] {u v : Fin 8 → ℤ} (hu : isE8Vec u) (hv : isE8Vec v) :
    (∑ i : Fin 8, halfVec K u i * halfVec K v i) = ((dotZ u v / 4 : ℤ) : K) := by
  set k : ℤ := dotZ u v / 4; have hk : dotZ u v = 4 * k := (Int.mul_ediv_cancel' (four_dvd_dotZ_of_isE8Vec hu hv)).symm
  rw [show (∑ i, halfVec K u i * halfVec K v i) = (dotZ u v : K) / 4 by
    simp only [halfVec, dotZ, Int.cast_sum, Int.cast_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, hk]; push_cast; ring
def dotSub (K : Type*) [Field K] (W : Submodule K (Fin 8 → K)) : W →ₗ[K] W →ₗ[K] K where
  toFun x := { toFun := fun y => ∑ i : Fin 8, x.1 i * y.1 i, map_add' := fun _ _ => (by simp [mul_add, Finset.sum_add_distrib]), map_smul' := fun _ _ => (by simp [mul_left_comm, Finset.mul_sum]) }
  map_add' _ _ := LinearMap.ext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc, Finset.mul_sum]
/-- Doubled Bourbaki Plate VII simple roots `β₀..β₇` (`β₀..β₆` for `E₇`, `β₀..β₅` for `E₆`). -/
def e8SimpleVec : Fin 8 → Fin 8 → ℤ
  | 0, 0 => 1 | 0, 7 => 1 | 0, _ => -1 | 1, 0 => 2 | 1, 1 => 2 | 1, _ => 0 | 2, 0 => -2 | 2, 1 => 2 | 2, _ => 0
  | 3, 1 => -2 | 3, 2 => 2 | 3, _ => 0 | 4, 2 => -2 | 4, 3 => 2 | 4, _ => 0 | 5, 3 => -2 | 5, 4 => 2 | 5, _ => 0
  | 6, 4 => -2 | 6, 5 => 2 | 6, _ => 0 | 7, 5 => -2 | 7, 6 => 2 | 7, _ => 0
lemma e8SimpleVec_isE8Vec (k : Fin 8) : isE8Vec (e8SimpleVec k) := by fin_cases k <;> refine ⟨by decide, fun i => by fin_cases i <;> decide, by decide⟩
def e8CoordsZ (v : Fin 8 → ℤ) : Fin 8 → ℤ
  | 0 => v 7 | 1 => (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + 5 * v 7) / 4 | 2 => (-v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + 7 * v 7) / 4
  | 3 => (v 2 + v 3 + v 4 + v 5 + v 6 + 5 * v 7) / 2 | 4 => (v 3 + v 4 + v 5 + v 6 + 4 * v 7) / 2
  | 5 => (v 4 + v 5 + v 6 + 3 * v 7) / 2 | 6 => (v 5 + v 6 + 2 * v 7) / 2 | 7 => (v 6 + v 7) / 2
def e8CoordsK (K : Type*) [Field K] (x : Fin 8 → K) : Fin 8 → K
  | 0 => 2 * x 7 | 1 => (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + 5 * x 7) / 2 | 2 => (-x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + 7 * x 7) / 2
  | 3 => x 2 + x 3 + x 4 + x 5 + x 6 + 5 * x 7 | 4 => x 3 + x 4 + x 5 + x 6 + 4 * x 7
  | 5 => x 4 + x 5 + x 6 + 3 * x 7 | 6 => x 5 + x 6 + 2 * x 7 | 7 => x 6 + x 7
lemma e8_linear_decomp_K (K : Type*) [Field K] [CharZero K] (x : Fin 8 → K) : x = ∑ k : Fin 8, e8CoordsK K x k • halfVec K (e8SimpleVec k) := by
  funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; fin_cases i <;> simp [e8CoordsK, halfVec, e8SimpleVec] <;> ring
lemma e8_simple_linIndep_K (K : Type*) [Field K] [CharZero K] : LinearIndependent K (fun k : Fin 8 => halfVec K (e8SimpleVec k)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k => ?_
  have hE : ∀ i : Fin 8, (∑ m : Fin 8, c m * halfVec K (e8SimpleVec m) i) = 0 := fun i => by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i
  have h0 := hE 0; have h1 := hE 1; have h2 := hE 2; have h3 := hE 3; have h4 := hE 4; have h5 := hE 5; have h6 := hE 6; have h7 := hE 7
  simp only [Fin.sum_univ_eight, halfVec, e8SimpleVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h0 h1 h2 h3 h4 h5 h6 h7
  match k with
  | 0 => linear_combination 2 * h7 | 1 => linear_combination (h0 + h1 + h2 + h3 + h4 + h5 + h6 + 5 * h7) / 2
  | 2 => linear_combination (-h0 + h1 + h2 + h3 + h4 + h5 + h6 + 7 * h7) / 2 | 3 => linear_combination h2 + h3 + h4 + h5 + h6 + 5 * h7
  | 4 => linear_combination h3 + h4 + h5 + h6 + 4 * h7 | 5 => linear_combination h4 + h5 + h6 + 3 * h7
  | 6 => linear_combination h5 + h6 + 2 * h7 | 7 => linear_combination h6 + h7
lemma e8_decomp_Z {v : Fin 8 → ℤ} (hv : isE8Vec v) : v = ∑ k : Fin 8, e8CoordsZ v k • e8SimpleVec k := by
  have hp := hv.2.1; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6; have hp7 := hp 7
  have hsum4 : 4 ∣ v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 := by simpa [Fin.sum_univ_eight] using hv.2.2
  have hc0 : e8CoordsZ v 0 = v 7 := rfl
  have hc1 : 4 * e8CoordsZ v 1 = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + 5 * v 7 := Int.mul_ediv_cancel' (by obtain ⟨m, hm⟩ := hsum4; exact ⟨m + v 7, by omega⟩)
  have hc2 : 4 * e8CoordsZ v 2 = -v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + 7 * v 7 := Int.mul_ediv_cancel' (by obtain ⟨m, hm⟩ := hsum4; obtain ⟨t, ht⟩ : 2 ∣ v 7 - v 0 := Int.dvd_of_emod_eq_zero (by omega); exact ⟨m + t + v 7, by omega⟩)
  have hc3 : 2 * e8CoordsZ v 3 = v 2 + v 3 + v 4 + v 5 + v 6 + 5 * v 7 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega)); have hc4 : 2 * e8CoordsZ v 4 = v 3 + v 4 + v 5 + v 6 + 4 * v 7 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
  have hc5 : 2 * e8CoordsZ v 5 = v 4 + v 5 + v 6 + 3 * v 7 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega)); have hc6 : 2 * e8CoordsZ v 6 = v 5 + v 6 + 2 * v 7 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega)); have hc7 : 2 * e8CoordsZ v 7 = v 6 + v 7 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
  funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  match i with
  | 0 => simp only [e8SimpleVec]; linarith | 1 => simp only [e8SimpleVec]; linarith | 2 => simp only [e8SimpleVec]; linarith | 3 => simp only [e8SimpleVec]; linarith
  | 4 => simp only [e8SimpleVec]; linarith | 5 => simp only [e8SimpleVec]; linarith | 6 => simp only [e8SimpleVec]; linarith | 7 => simp only [e8SimpleVec]; linarith
lemma e8CoordsZ_nonneg_or_nonpos {v : Fin 8 → ℤ} (hv : isE8Vec v) : (∀ k : Fin 8, 0 ≤ e8CoordsZ v k) ∨ (∀ k : Fin 8, e8CoordsZ v k ≤ 0) := by
  have hp := hv.2.1; have hsum4 : 4 ∣ v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 := by simpa [Fin.sum_univ_eight] using hv.2.2
  by_cases hpar : v 0 % 2 = 0
  · have hval : ∀ i : Fin 8, v i = -2 ∨ v i = 0 ∨ v i = 2 := fun i => by have := isE8Vec_bounds hv i; have := hp i; omega
    let S : Finset (Fin 8) := Finset.univ.filter fun i => v i ≠ 0
    have hS4 : ∑ i ∈ S, v i * v i = 4 * (S.card : ℤ) := by
      rw [Finset.sum_congr (g := fun _ => (4 : ℤ)) rfl fun i hi => by have hne := (Finset.mem_filter.mp hi).2; rcases hval i with h | h | h <;> [simp [h]; exact absurd h hne; simp [h]], Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hS8 : ∑ i ∈ S, v i * v i = 8 := by rw [← hv.1, dotZ]; exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by simp [show v i = 0 by simp [S] at hi; exact hi]
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨p, q, hpq, hSpq⟩ : ∃ p q : Fin 8, p < q ∧ S = {p, q} := by rcases lt_or_gt_of_ne hab with h | h; · exact ⟨a, b, h, hSab⟩
                                                                       · exact ⟨b, a, h, by rw [hSab, Finset.pair_comm]⟩
    have hm : ∀ x ∈ S, v x = 2 ∨ v x = -2 := fun x hx => by have := (Finset.mem_filter.mp hx).2; rcases hval x with h | h | h <;> tauto
    have h28 : ∀ (p q : Fin 8), p < q → ∀ (b₁ b₂ : Bool) (k : Fin 8),
        let w : Fin 8 → ℤ := fun j => (if j = p then if b₁ then 2 else -2 else 0) + (if j = q then if b₂ then 2 else -2 else 0)
        if b₂ then 0 ≤ e8CoordsZ w k else e8CoordsZ w k ≤ 0 := by decide
    have hvp : v p = if decide (v p = 2) then 2 else -2 := by rcases hm p (by rw [hSpq]; simp) with h | h <;> simp [h]
    have hvq : v q = if decide (v q = 2) then 2 else -2 := by rcases hm q (by rw [hSpq]; simp) with h | h <;> simp [h]
    have hv_eq : v = fun j => (if j = p then if decide (v p = 2) then 2 else -2 else 0) + (if j = q then if decide (v q = 2) then 2 else -2 else 0) := by
      funext j; rw [← hvp, ← hvq]; by_cases h1 : j = p
      · subst h1; simp [ne_of_lt hpq]
      · by_cases h2 : j = q
        · subst h2; simp [h1]
        · have hj0 : v j = 0 := (by by_contra hne; have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩; rw [hSpq] at this; simp [h1, h2] at this); simp [h1, h2, hj0]
    rw [hv_eq]; cases hb2 : decide (v q = 2)
    · right; intro k; simpa using h28 p q hpq (decide (v p = 2)) false k
    · left; intro k; simpa using h28 p q hpq (decide (v p = 2)) true k
  · have hodd : ∀ i : Fin 8, v i = -1 ∨ v i = 1 := fun i => by have := isE8Vec_bounds hv i; have := hp i; omega
    have h0 := hodd 0; have h1 := hodd 1; have h2 := hodd 2; have h3 := hodd 3; have h4 := hodd 4; have h5 := hodd 5; have h6 := hodd 6
    rcases hodd 7 with hv7 | hv7 <;> [right; left] <;> intro k <;> fin_cases k <;> simp only [e8CoordsZ] <;> omega
private lemma e8_dynkin_conn {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (A : Fin r → Prop) (h0 : ∃ k, A k)
    (he : ∀ a b : Fin r, A a → dotZ (e8SimpleVec ⟨a.1, by omega⟩) (e8SimpleVec ⟨b.1, by omega⟩) / 4 ≠ 0 → A b) : ∀ k : Fin r, A k := by
  have hdec : ∀ (x y : Fin 8), (x.1 = 0 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 0) ∨ (x.1 = 1 ∧ y.1 = 3) ∨
      (x.1 = 3 ∧ y.1 = 1) ∨ (2 ≤ x.1 ∧ x.1 + 1 = y.1) ∨ (2 ≤ y.1 ∧ y.1 + 1 = x.1) → dotZ (e8SimpleVec x) (e8SimpleVec y) / 4 ≠ 0 := by decide
  have ad : ∀ (a b : ℕ) (ha : a < r) (hb : b < r), (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨
      (a = 3 ∧ b = 1) ∨ (2 ≤ a ∧ a + 1 = b) ∨ (2 ≤ b ∧ b + 1 = a) → A ⟨a, ha⟩ → A ⟨b, hb⟩ := fun a b ha hb h hA => he ⟨a, ha⟩ ⟨b, hb⟩ hA (hdec ⟨a, by omega⟩ ⟨b, by omega⟩ h)
  obtain ⟨⟨k₀, hk₀⟩, hAk⟩ := h0
  have h3 : A ⟨3, by omega⟩ := match k₀, hk₀, hAk with
    | 0, hn, h => ad 2 3 (by omega) (by omega) (by omega) (ad 0 2 hn (by omega) (by omega) h) | 1, hn, h => ad 1 3 hn (by omega) (by omega) h
    | 2, hn, h => ad 2 3 hn (by omega) (by omega) h | 3, _, h => h | 4, hn, h => ad 4 3 hn (by omega) (by omega) h
    | 5, hn, h => ad 4 3 (by omega) (by omega) (by omega) (ad 5 4 hn (by omega) (by omega) h) | 6, hn, h => ad 4 3 (by omega) (by omega) (by omega) (ad 5 4 (by omega) (by omega) (by omega) (ad 6 5 hn (by omega) (by omega) h))
    | 7, hn, h => ad 4 3 (by omega) (by omega) (by omega) (ad 5 4 (by omega) (by omega) (by omega) (ad 6 5 (by omega) (by omega) (by omega) (ad 7 6 hn (by omega) (by omega) h))) | _ + 8, hn, _ => by omega
  rintro ⟨n, hn⟩; match n with
  | 0 => exact ad 2 0 (by omega) hn (by omega) (ad 3 2 (by omega) (by omega) (by omega) h3) | 1 => exact ad 3 1 (by omega) hn (by omega) h3 | 2 => exact ad 3 2 (by omega) hn (by omega) h3 | 3 => exact h3 | 4 => exact ad 3 4 (by omega) hn (by omega) h3
  | 5 => exact ad 4 5 (by omega) hn (by omega) (ad 3 4 (by omega) (by omega) (by omega) h3) | 6 => exact ad 5 6 (by omega) hn (by omega) (ad 4 5 (by omega) (by omega) (by omega) (ad 3 4 (by omega) (by omega) (by omega) h3))
  | 7 => exact ad 6 7 (by omega) hn (by omega) (ad 5 6 (by omega) (by omega) (by omega) (ad 4 5 (by omega) (by omega) (by omega) (ad 3 4 (by omega) (by omega) (by omega) h3))) | _ + 8 => omega
end E8LatticeEngine

/-! ### 2. Concrete `E₈`, `E₇`, `E₆` `RootPairing`s, Bourbaki `Base`s, & `CartanMatrix` -/
section ExceptionalRootSystems
def e8Space (K : Type*) [Field K] : Submodule K (Fin 8 → K) := ⊤
def e7Space (K : Type*) [Field K] : Submodule K (Fin 8 → K) where
  carrier := {x | x 6 + x 7 = 0}; zero_mem' := by simp
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; linear_combination ha + hb
  smul_mem' c _ hx := by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * hx
def e6Space (K : Type*) [Field K] : Submodule K (Fin 8 → K) where
  carrier := {x | x 5 = x 6 ∧ x 6 + x 7 = 0}; zero_mem' := by simp
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; exact ⟨by linear_combination ha.1 + hb.1, by linear_combination ha.2 + hb.2⟩
  smul_mem' c _ hx := by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; exact ⟨by linear_combination c * hx.1, by linear_combination c * hx.2⟩
/-- Explicit concrete subspace predicate and ambient module for `E_r` (`r = 6, 7, 8`) with zero structure fields. -/
abbrev e8SubPred (r : ℕ) (v : Fin 8 → ℤ) : Prop := if r = 6 then v 5 = v 6 ∧ v 6 + v 7 = 0 else if r = 7 then v 6 + v 7 = 0 else True
abbrev e8SubSpace (K : Type*) [Field K] : ℕ → Submodule K (Fin 8 → K) | 6 => e6Space K | 7 => e7Space K | _ => e8Space K
abbrev E8SubIdx (r : ℕ) := {v : Fin 8 → ℤ // isE8Vec v ∧ e8SubPred r v}
noncomputable instance (r : ℕ) : Fintype (E8SubIdx r) :=
  haveI : Finite (E8SubIdx r) := Finite.of_injective (fun v i => (⟨v.1 i, isE8Vec_bounds v.2.1 i⟩ : Set.Icc (-2 : ℤ) 2)) fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  Fintype.ofFinite _
private lemma e8Sub_nondeg (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (x : e8SubSpace K r) (hx : ∀ y : e8SubSpace K r, ∑ i : Fin 8, x.1 i * y.1 i = 0) : x = 0 := by
  rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8) with rfl | rfl | rfl
  · apply Subtype.ext; funext i; have h56 : x.1 5 = x.1 6 := x.2.1; have h67 : x.1 6 + x.1 7 = 0 := x.2.2
    have hs : ∀ k : Fin 8, k ≠ 5 → k ≠ 6 → k ≠ 7 → x.1 k = 0 := fun k h5 h6 h7 => by simpa [Pi.single_apply] using hx ⟨Pi.single k 1, by simp [e8SubSpace, e6Space, h5.symm, h6.symm, h7.symm]⟩
    have hy : x.1 5 + x.1 6 - x.1 7 = 0 := by have h := hx ⟨Pi.single 5 1 + Pi.single 6 1 - Pi.single 7 1, by simp [e8SubSpace, e6Space]⟩; rw [Fin.sum_univ_eight] at h; simp at h; linear_combination h
    have hx6 : x.1 6 = 0 := (mul_eq_zero.mp (by linear_combination hy - h56 + h67 : (3 : K) * x.1 6 = 0)).resolve_left (by norm_num)
    match i with | 0 | 1 | 2 | 3 | 4 => exact hs _ (by decide) (by decide) (by decide) | 5 => change x.1 5 = 0; rw [h56, hx6] | 6 => exact hx6 | 7 => change x.1 7 = 0; linear_combination h67 - hx6
  · apply Subtype.ext; funext i; have h67 : x.1 6 + x.1 7 = 0 := x.2
    have hs : ∀ k : Fin 8, k ≠ 6 → k ≠ 7 → x.1 k = 0 := fun k h6 h7 => by simpa [Pi.single_apply] using hx ⟨Pi.single k 1, by simp [e8SubSpace, e7Space, h6.symm, h7.symm]⟩
    have hd : x.1 6 - x.1 7 = 0 := by have h := hx ⟨Pi.single 6 1 - Pi.single 7 1, by simp [e8SubSpace, e7Space]⟩; rw [Fin.sum_univ_eight] at h; simp at h; linear_combination h
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact hs _ (by decide) (by decide)
    | 6 => exact (mul_eq_zero.mp (by linear_combination h67 + hd : (2 : K) * x.1 6 = 0)).resolve_left (by norm_num)
    | 7 => exact (mul_eq_zero.mp (by linear_combination h67 - hd : (2 : K) * x.1 7 = 0)).resolve_left (by norm_num)
  · exact Subtype.ext <| funext fun i => by simpa [Pi.single_apply] using hx ⟨Pi.single i 1, trivial⟩
private lemma e8Sub_mem (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) {v : Fin 8 → ℤ} (hv : e8SubPred r v) : halfVec K v ∈ e8SubSpace K r := by
  rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8) with rfl | rfl | rfl
  · simp only [e8SubPred, ↓reduceIte] at hv; exact ⟨by change (v 5 : K) / 2 = (v 6 : K) / 2; rw [hv.1], by change (v 6 : K) / 2 + (v 7 : K) / 2 = 0; rw [← add_div, ← Int.cast_add, hv.2]; simp⟩
  · simp only [e8SubPred, show (7 : ℕ) ≠ 6 by decide, ↓reduceIte] at hv; change (v 6 : K) / 2 + (v 7 : K) / 2 = 0; rw [← add_div, ← Int.cast_add, hv]; simp
  · trivial
private lemma e8Sub_reflP {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) {u v : Fin 8 → ℤ} (hu : e8SubPred r u) (hv : e8SubPred r v) : e8SubPred r (v - (dotZ u v / 4) • u) := by
  rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8) with rfl | rfl | rfl
  · simp only [e8SubPred, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢; exact ⟨by linear_combination hv.1 - (dotZ u v / 4) * hu.1, by linear_combination hv.2 - (dotZ u v / 4) * hu.2⟩
  · simp only [e8SubPred, show (7 : ℕ) ≠ 6 by decide, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢; linear_combination hv - (dotZ u v / 4) * hu
  · simp [e8SubPred]
private lemma e8Sub_simpleP {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (k : Fin r) : e8SubPred r (e8SimpleVec ⟨k.1, lt_of_lt_of_le k.2 hr8⟩) := by
  rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8) with rfl | rfl | rfl
  · change e8SubPred 6 (e8SimpleVec k.castSucc.castSucc); fin_cases k <;> decide
  · change e8SubPred 7 (e8SimpleVec k.castSucc); fin_cases k <;> decide
  · simp [e8SubPred]
private lemma e8Sub_zeroZ {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) {v : Fin 8 → ℤ} (hv : e8SubPred r v) (m : Fin 8) (hm : r ≤ m.1) : e8CoordsZ v m = 0 := by
  rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8) with rfl | rfl | rfl
  · simp only [e8SubPred, ↓reduceIte] at hv; rcases (by omega : m = 6 ∨ m = 7) with rfl | rfl
    · simp only [e8CoordsZ]; omega
    · simp [e8CoordsZ, hv.2]
  · simp only [e8SubPred, show (7 : ℕ) ≠ 6 by decide, ↓reduceIte] at hv; obtain rfl : m = 7 := Fin.ext (by omega); simp [e8CoordsZ, hv]
  · omega
private lemma e8Sub_zeroK (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (x : e8SubSpace K r) (m : Fin 8) (hm : r ≤ m.1) : e8CoordsK K x.1 m = 0 := by
  rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8) with rfl | rfl | rfl
  · rcases (by omega : m = 6 ∨ m = 7) with rfl | rfl
    · change x.1 5 + x.1 6 + 2 * x.1 7 = 0; linear_combination x.2.1 + 2 * x.2.2
    · exact x.2.2
  · obtain rfl : m = 7 := Fin.ext (by omega); exact x.2
  · omega
private lemma e8Vec_refl_invol {u v : Fin 8 → ℤ} (hu : isE8Vec u) (hv : isE8Vec v) : (v - (dotZ u v / 4) • u) - (dotZ u (v - (dotZ u v / 4) • u) / 4) • u = v := by
  set k : ℤ := dotZ u v / 4; have hk : 4 * k = dotZ u v := Int.mul_ediv_cancel' (four_dvd_dotZ_of_isE8Vec hu hv)
  have hdot : dotZ u (v - k • u) = 4 * (-k) := by rw [show dotZ u (v - k • u) = dotZ u v - k * dotZ u u by simp only [dotZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, hu.1, ← hk]; ring
  funext i; rw [hdot, Int.mul_ediv_cancel_left _ (by norm_num)]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Uniform native Mathlib `RootPairing` for `E_r` (`r ∈ {6, 7, 8}`) on `e8SubSpace K r`. -/
noncomputable def e8SubRootPairing (K : Type*) [Field K] [CharZero K] (r : ℕ) (hr6 : 6 ≤ r) (hr8 : r ≤ 8) :
    RootPairing (E8SubIdx r) K (e8SubSpace K r) (e8SubSpace K r) where
  toLinearMap := dotSub K (e8SubSpace K r)
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_injective
    ((injective_iff_map_eq_zero _).mpr fun x hx => e8Sub_nondeg K hr6 hr8 x fun y => LinearMap.congr_fun hx y)
    (by rw [show (dotSub K (e8SubSpace K r)).flip = dotSub K (e8SubSpace K r) by ext x y; simp [dotSub, mul_comm]]; exact (injective_iff_map_eq_zero _).mpr fun x hx => e8Sub_nondeg K hr6 hr8 x fun y => LinearMap.congr_fun hx y)
  root := ⟨fun v => ⟨halfVec K v.1, e8Sub_mem K hr6 hr8 v.2.2⟩, fun _ _ h => Subtype.ext (halfVec_injective K (congrArg Subtype.val h))⟩
  coroot := ⟨fun v => ⟨halfVec K v.1, e8Sub_mem K hr6 hr8 v.2.2⟩, fun _ _ h => Subtype.ext (halfVec_injective K (congrArg Subtype.val h))⟩
  root_coroot_two v := by change ∑ i, halfVec K v.1 i * halfVec K v.1 i = 2; rw [dot_halfVec_eq_int K v.2.1 v.2.1, v.2.1.1]; norm_num
  reflectionPerm u :=
    { toFun := fun v => ⟨v.1 - (dotZ u.1 v.1 / 4) • u.1, isE8Vec_refl u.2.1 v.2.1, e8Sub_reflP hr6 hr8 u.2.2 v.2.2⟩, invFun := fun v => ⟨v.1 - (dotZ u.1 v.1 / 4) • u.1, isE8Vec_refl u.2.1 v.2.1, e8Sub_reflP hr6 hr8 u.2.2 v.2.2⟩
      left_inv := fun v => Subtype.ext (e8Vec_refl_invol u.2.1 v.2.1), right_inv := fun v => Subtype.ext (e8Vec_refl_invol u.2.1 v.2.1) }
  reflectionPerm_root u v := by
    apply Subtype.ext; funext i; have hc : dotZ v.1 u.1 = dotZ u.1 v.1 := by simp [dotZ, mul_comm]
    change halfVec K v.1 i - (∑ j, halfVec K v.1 j * halfVec K u.1 j) * halfVec K u.1 i = halfVec K (v.1 - (dotZ u.1 v.1 / 4) • u.1) i
    rw [dot_halfVec_eq_int K v.2.1 u.2.1, hc]; simp only [halfVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring
  reflectionPerm_coroot u v := by
    apply Subtype.ext; funext i; change halfVec K v.1 i - (∑ j, halfVec K u.1 j * halfVec K v.1 j) * halfVec K u.1 i = halfVec K (v.1 - (dotZ u.1 v.1 / 4) • u.1) i
    rw [dot_halfVec_eq_int K u.2.1 v.2.1]; simp only [halfVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring
def e8SubSimpleIdx {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (k : Fin r) : E8SubIdx r := ⟨e8SimpleVec ⟨k.1, lt_of_lt_of_le k.2 hr8⟩, e8SimpleVec_isE8Vec _, e8Sub_simpleP hr6 hr8 k⟩
lemma e8Sub_pairing (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (i j : E8SubIdx r) : (e8SubRootPairing K r hr6 hr8).pairing i j = ((dotZ i.1 j.1 / 4 : ℤ) : K) := dot_halfVec_eq_int K i.2.1 j.2.1
lemma e8Sub_refl_eval (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (u : E8SubIdx r) (y : e8SubSpace K r) (i : Fin 8) :
    ((e8SubRootPairing K r hr6 hr8).reflection u y).1 i = y.1 i - (∑ j : Fin 8, y.1 j * halfVec K u.1 j) * halfVec K u.1 i := by
  simp only [RootPairing.reflection_apply, RootPairing.coroot', LinearMap.flip_apply, Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rfl
lemma e8Sub_corefl_eq_refl (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (u : E8SubIdx r) (y : e8SubSpace K r) :
    (e8SubRootPairing K r hr6 hr8).coreflection u y = (e8SubRootPairing K r hr6 hr8).reflection u y := by
  apply Subtype.ext; funext i; simp only [RootPairing.coreflection_apply, RootPairing.reflection_apply, RootPairing.coroot', RootPairing.root', LinearMap.flip_apply, Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change y.1 i - (∑ j, halfVec K u.1 j * y.1 j) * halfVec K u.1 i = y.1 i - (∑ j, y.1 j * halfVec K u.1 j) * halfVec K u.1 i
  congr 2; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
instance (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) : (e8SubRootPairing K r hr6 hr8).IsCrystallographic := ⟨fun i j => ⟨dotZ i.1 j.1 / 4, by rw [e8Sub_pairing]; simp⟩⟩
instance (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) : (e8SubRootPairing K r hr6 hr8).IsReduced := by
  let P := e8SubRootPairing K r hr6 hr8; refine ⟨fun i j hnot => ?_⟩
  rw [LinearIndependent.pair_iff] at hnot; push Not at hnot; obtain ⟨a, b, hab, hne⟩ := hnot
  set k : ℤ := dotZ i.1 j.1 / 4; have hk : 4 * k = dotZ i.1 j.1 := Int.mul_ediv_cancel' (four_dvd_dotZ_of_isE8Vec i.2.1 j.2.1)
  have hp1 : P.toLinearMap (a • P.root i + b • P.root j) (P.coroot i) = 0 := by rw [hab, map_zero, LinearMap.zero_apply]
  have hp2 : P.toLinearMap (a • P.root i + b • P.root j) (P.coroot j) = 0 := by rw [hab, map_zero, LinearMap.zero_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, P.root_coroot_two] at hp1 hp2
  rw [show P.toLinearMap (P.root j) (P.coroot i) = (k : K) by simpa [k, show dotZ j.1 i.1 = dotZ i.1 j.1 by simp [dotZ, mul_comm]] using e8Sub_pairing K hr6 hr8 j i] at hp1; rw [show P.toLinearMap (P.root i) (P.coroot j) = (k : K) from e8Sub_pairing K hr6 hr8 i j] at hp2
  have hdet : ((4 - k * k : ℤ) : K) = 0 := by
    push_cast; by_cases ha : a = 0
    · exact absurd ((mul_eq_zero.mp (by simpa [ha] using hp2 : b * 2 = 0)).resolve_right (by norm_num)) (hne ha)
    · exact (mul_eq_zero.mp (by linear_combination 2 * hp1 - (k : K) * hp2 : a * (4 - (k : K) * (k : K)) = 0)).resolve_left ha
  have hk2 : k = 2 ∨ k = -2 := by have : (k - 2) * (k + 2) = 0 := by have : 4 - k * k = 0 := Int.cast_injective (by simpa only [Int.cast_zero] using hdet); linarith
                                  rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  have hpm : ∀ s : ℤ, s * s = 1 → k = 2 * s → ∀ m : Fin 8, i.1 m = s * j.1 m := fun s hs2 hks m => by
    have h0 : ∑ t : Fin 8, (i.1 t - s * j.1 t) * (i.1 t - s * j.1 t) = 0 := by
      rw [show (∑ t, (i.1 t - s * j.1 t) * (i.1 t - s * j.1 t)) = dotZ i.1 i.1 - 2 * s * dotZ i.1 j.1 + s * s * dotZ j.1 j.1 by
        simp only [dotZ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, i.2.1.1, j.2.1.1, ← hk, hks]; linear_combination (-8) * hs2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 m (Finset.mem_univ m)))
  rcases hk2 with hk2 | hk2 <;> [left; right] <;> apply Subtype.ext <;> funext m
  · change halfVec K i.1 m = halfVec K j.1 m; simp [halfVec, hpm 1 rfl (by omega) m]
  · change halfVec K i.1 m = -halfVec K j.1 m; simp [halfVec, hpm (-1) rfl (by omega) m, neg_div]
private lemma e8Sub_span_simple (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) :
    Submodule.span K (Set.range fun k : Fin r => (e8SubRootPairing K r hr6 hr8).root (e8SubSimpleIdx hr6 hr8 k)) = ⊤ := by
  let c8 : Fin r → Fin 8 := fun k => ⟨k.1, lt_of_lt_of_le k.2 hr8⟩; have hc8 : Function.Injective c8 := fun _ _ h => Fin.ext (congrArg (Fin.val (n := 8)) h)
  rw [eq_top_iff]; intro x _
  have hx : x = ∑ k : Fin r, e8CoordsK K x.1 (c8 k) • (e8SubRootPairing K r hr6 hr8).root (e8SubSimpleIdx hr6 hr8 k) := by
    apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]; change x.1 = ∑ k : Fin r, e8CoordsK K x.1 (c8 k) • halfVec K (e8SimpleVec (c8 k))
    conv_lhs => rw [e8_linear_decomp_K K x.1]
    symm; rw [← Finset.sum_image (f := fun m : Fin 8 => e8CoordsK K x.1 m • halfVec K (e8SimpleVec m)) (fun _ _ _ _ h => hc8 h)]
    exact Finset.sum_subset (Finset.subset_univ _) fun m _ hm => by
      have : r ≤ m.1 := (by by_contra hlt; push Not at hlt; exact hm (Finset.mem_image.mpr ⟨⟨m.1, hlt⟩, Finset.mem_univ _, rfl⟩)); simp [e8Sub_zeroK K hr6 hr8 x m this]
  rw [hx]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
instance (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) : (e8SubRootPairing K r hr6 hr8).IsRootSystem :=
  let h : Submodule.span K (Set.range (e8SubRootPairing K r hr6 hr8).root) = ⊤ :=
    eq_top_iff.mpr <| (e8Sub_span_simple K hr6 hr8).symm.le.trans (Submodule.span_mono fun _ ⟨k, hk⟩ => ⟨e8SubSimpleIdx hr6 hr8 k, hk⟩); ⟨h, h⟩
instance (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) : (e8SubRootPairing K r hr6 hr8).IsIrreducible := by
  let P := e8SubRootPairing K r hr6 hr8; have : Nontrivial (e8SubSpace K r) := ⟨⟨P.root (e8SubSimpleIdx hr6 hr8 ⟨0, by omega⟩), 0, P.ne_zero _⟩⟩
  refine RootPairing.IsIrreducible.mk' P fun q hq hqne => ?_
  have hex : ∃ k : Fin r, P.root (e8SubSimpleIdx hr6 hr8 k) ∈ q := by
    obtain ⟨x, hxq, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqne
    have hnotall : ¬ ∀ k : Fin r, P.coroot' (e8SubSimpleIdx hr6 hr8 k) x = 0 := fun hall => hxne <| P.toPerfPair.injective <| LinearMap.ext fun y => by
      have hy : y ∈ Submodule.span K (Set.range fun k : Fin r => P.coroot (e8SubSimpleIdx hr6 hr8 k)) := by rw [show (fun k => P.coroot (e8SubSimpleIdx hr6 hr8 k)) = fun k => P.root (e8SubSimpleIdx hr6 hr8 k) from rfl, e8Sub_span_simple K hr6 hr8]; trivial
      refine Submodule.span_induction (fun _ ⟨k, hk⟩ => by rw [← hk]; simpa [RootPairing.coroot'] using hall k) (by simp) (fun _ _ _ _ ha hb => by simp only [map_add, ha, hb]) (fun _ _ _ ha => by simp only [map_smul, ha]) hy
    push Not at hnotall; obtain ⟨k, hk⟩ := hnotall
    have hd : x - P.reflection (e8SubSimpleIdx hr6 hr8 k) x ∈ q := q.sub_mem hxq (hq (e8SubSimpleIdx hr6 hr8 k) hxq)
    rw [RootPairing.reflection_apply, sub_sub_cancel] at hd; exact ⟨k, (q.smul_mem_iff hk).mp hd⟩
  have hstep : ∀ a b : Fin r, P.root (e8SubSimpleIdx hr6 hr8 a) ∈ q → dotZ (e8SimpleVec ⟨a.1, by omega⟩) (e8SimpleVec ⟨b.1, by omega⟩) / 4 ≠ 0 → P.root (e8SubSimpleIdx hr6 hr8 b) ∈ q := fun a b ha hne => by
    have hd : P.root (e8SubSimpleIdx hr6 hr8 a) - P.reflection (e8SubSimpleIdx hr6 hr8 b) (P.root (e8SubSimpleIdx hr6 hr8 a)) ∈ q := q.sub_mem ha (hq (e8SubSimpleIdx hr6 hr8 b) ha)
    rw [RootPairing.reflection_apply, sub_sub_cancel, RootPairing.root_coroot'_eq_pairing] at hd; exact (q.smul_mem_iff (by rw [e8Sub_pairing]; exact Int.cast_ne_zero.mpr hne)).mp hd
  rw [eq_top_iff, ← e8Sub_span_simple K hr6 hr8, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact e8_dynkin_conn hr6 hr8 (fun j => P.root (e8SubSimpleIdx hr6 hr8 j) ∈ q) hex hstep k
/-- Uniform Bourbaki `RootPairing.Base` for `E_r` (`r ∈ {6, 7, 8}`). -/
noncomputable def e8SubBase (K : Type*) [Field K] [CharZero K] (r : ℕ) (hr6 : 6 ≤ r) (hr8 : r ≤ 8) : (e8SubRootPairing K r hr6 hr8).Base := by
  let P := e8SubRootPairing K r hr6 hr8; let s := e8SubSimpleIdx hr6 hr8; let c8 : Fin r → Fin 8 := fun k => ⟨k.1, lt_of_lt_of_le k.2 hr8⟩
  have hc8 : Function.Injective c8 := fun _ _ h => Fin.ext (congrArg (Fin.val (n := 8)) h)
  have hcomp : LinearIndependent K (fun k : Fin r => P.root (s k)) := LinearIndependent.of_comp (e8SubSpace K r).subtype ((e8_simple_linIndep_K K).comp c8 hc8)
  have hli : LinearIndepOn K P.root (Finset.image s Finset.univ : Set (E8SubIdx r)) := by
    rw [linearIndepOn_iff]; intro l hl hsum; ext u; by_cases hu : u ∈ (Finset.image s Finset.univ : Set (E8SubIdx r))
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      have hcomb : ∑ j : Fin r, l (s j) • P.root (s j) = 0 := by rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (fun x hx => Finset.mem_coe.mp (hl hx)) _ (by simp), Finset.sum_image (fun _ _ _ _ h => hcomp.injective (congrArg P.root h))]
      exact Fintype.linearIndependent_iff.mp hcomp (fun j => l (s j)) hcomb k
    · by_contra hne; exact hu (hl (Finsupp.mem_support_iff.mpr hne))
  have hClose : ∀ (v : e8SubSpace K r) (w c : Fin 8 → ℤ), v.1 = halfVec K w → (∀ m : Fin 8, r ≤ m.1 → c m = 0) → (∀ m, 0 ≤ c m) → w = ∑ m : Fin 8, c m • e8SimpleVec m → v ∈ AddSubmonoid.closure (P.root '' (Finset.image s Finset.univ : Set (E8SubIdx r))) := fun v w c hv hc0 hnn hw => by
    have heq : v = ∑ k : Fin r, (c (c8 k)).toNat • P.root (s k) := by
      apply Subtype.ext; funext t; rw [hv]; simp only [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, halfVec, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      rw [show w t = ∑ m : Fin 8, c m * e8SimpleVec m t by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw t, Int.cast_sum, Finset.sum_div]; symm
      change ∑ k : Fin r, ((c (c8 k)).toNat : K) * ((e8SimpleVec (c8 k) t : K) / 2) = _
      rw [← Finset.sum_image (f := fun m : Fin 8 => ((c m).toNat : K) * ((e8SimpleVec m t : K) / 2)) (fun _ _ _ _ h => hc8 h)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m _ => ?_)
      · have : r ≤ m.1 := by by_contra hlt; push Not at hlt; exact hm (Finset.mem_image.mpr ⟨⟨m.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hc0 m this]
      · rw [show ((c m).toNat : K) = (c m : K) by exact_mod_cast Int.toNat_of_nonneg (hnn m), Int.cast_mul]; ring
    rw [heq]; refine AddSubmonoid.sum_mem _ fun k _ => (AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure ?_) _; exact ⟨s k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)), rfl⟩
  have hmem : ∀ i : E8SubIdx r, P.root i ∈ AddSubmonoid.closure (P.root '' (Finset.image s Finset.univ : Set (E8SubIdx r))) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' (Finset.image s Finset.univ : Set (E8SubIdx r))) := fun i => by
    rcases e8CoordsZ_nonneg_or_nonpos i.2.1 with hpos | hneg
    · exact Or.inl (hClose _ i.1 (e8CoordsZ i.1) rfl (e8Sub_zeroZ hr6 hr8 i.2.2) hpos (e8_decomp_Z i.2.1))
    · exact Or.inr (hClose _ (-i.1) (fun m => -e8CoordsZ i.1 m) (by funext t; change -(halfVec K i.1 t) = halfVec K (-i.1) t; simp [halfVec, neg_div]) (fun m hm => by simp [e8Sub_zeroZ hr6 hr8 i.2.2 m hm]) (fun m => by have := hneg m; omega) (by conv_lhs => rw [e8_decomp_Z i.2.1]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [← neg_smul]))
  exact ⟨Finset.image s Finset.univ, hli, hli, hmem, hmem⟩
private lemma e8SubBase_cartan (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) (i j : Fin r) :
    (e8SubBase K r hr6 hr8).cartanMatrix ⟨e8SubSimpleIdx hr6 hr8 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨e8SubSimpleIdx hr6 hr8 j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ =
      dotZ (e8SimpleVec ⟨i.1, lt_of_lt_of_le i.2 hr8⟩) (e8SimpleVec ⟨j.1, lt_of_lt_of_le j.2 hr8⟩) / 4 := by
  apply Int.cast_injective (α := K); simpa [e8Sub_pairing, e8SubSimpleIdx] using (e8SubBase K r hr6 hr8).algebraMap_cartanMatrixIn_apply ℤ ⟨e8SubSimpleIdx hr6 hr8 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨e8SubSimpleIdx hr6 hr8 j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
/-- Native Mathlib `RootPairing`s and Bourbaki `Base`s for `E₈`, `E₇`, and `E₆`. -/
noncomputable abbrev e8RootPairing (K : Type*) [Field K] [CharZero K] := e8SubRootPairing K 8 (by decide) (le_refl 8)
noncomputable abbrev e7RootPairing (K : Type*) [Field K] [CharZero K] := e8SubRootPairing K 7 (by decide) (by decide)
noncomputable abbrev e6RootPairing (K : Type*) [Field K] [CharZero K] := e8SubRootPairing K 6 (le_refl 6) (by decide)
noncomputable abbrev e8Base (K : Type*) [Field K] [CharZero K] := e8SubBase K 8 (by decide) (le_refl 8)
noncomputable abbrev e7Base (K : Type*) [Field K] [CharZero K] := e8SubBase K 7 (by decide) (by decide)
noncomputable abbrev e6Base (K : Type*) [Field K] [CharZero K] := e8SubBase K 6 (le_refl 6) (by decide)
lemma e8Base_cartanMatrix_eq (K : Type*) [Field K] [CharZero K] (i j : Fin 8) :
    (e8Base K).cartanMatrix ⟨e8SubSimpleIdx (by decide) (le_refl 8) i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨e8SubSimpleIdx (by decide) (le_refl 8) j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = CartanMatrix.E₈ i j :=
  (e8SubBase_cartan K (by decide) (le_refl 8) i j).trans (by change dotZ (e8SimpleVec i) (e8SimpleVec j) / 4 = _; fin_cases i <;> fin_cases j <;> rfl)
lemma e7Base_cartanMatrix_eq (K : Type*) [Field K] [CharZero K] (i j : Fin 7) :
    (e7Base K).cartanMatrix ⟨e8SubSimpleIdx (by decide) (by decide) i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨e8SubSimpleIdx (by decide) (by decide) j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = CartanMatrix.E₇ i j :=
  (e8SubBase_cartan K (by decide) (by decide) i j).trans (by change dotZ (e8SimpleVec i.castSucc) (e8SimpleVec j.castSucc) / 4 = _; fin_cases i <;> fin_cases j <;> rfl)
lemma e6Base_cartanMatrix_eq (K : Type*) [Field K] [CharZero K] (i j : Fin 6) :
    (e6Base K).cartanMatrix ⟨e8SubSimpleIdx (le_refl 6) (by decide) i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨e8SubSimpleIdx (le_refl 6) (by decide) j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = CartanMatrix.E₆ i j :=
  (e8SubBase_cartan K (le_refl 6) (by decide) i j).trans (by change dotZ (e8SimpleVec i.castSucc.castSucc) (e8SimpleVec j.castSucc.castSucc) / 4 = _; fin_cases i <;> fin_cases j <;> rfl)
end ExceptionalRootSystems

/-! ### 3. Exact Weyl Obstructions: `-1 ∈ W(E₈)`, `-1 ∈ W(E₇)`, & Zero `W(E₆)`-Invariant Cubics -/
section WeylObstructions
def pairRootVec (a b : Fin 8) (s : ℤ) : Fin 8 → ℤ := fun i => if i = a then 2 else if i = b then 2 * s else 0
lemma pairRootVec_isE8Vec {a b : Fin 8} (hab : a ≠ b) {s : ℤ} (hs : s = 1 ∨ s = -1) : isE8Vec (pairRootVec a b s) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
  refine ⟨?_, fun i => by unfold pairRootVec; split_ifs <;> omega, ?_⟩
  · unfold dotZ pairRootVec; rw [Finset.sum_eq_add a b hab (fun _ _ hi => by simp [hi.1, hi.2]) (by simp) (by simp)]; simp only [↓reduceIte, hab.symm]; linear_combination 4 * hs2
  · unfold pairRootVec; rw [Finset.sum_eq_add a b hab (fun _ _ hi => by simp [hi.1, hi.2]) (by simp) (by simp)]; simp only [↓reduceIte, hab.symm]; rcases hs with rfl | rfl <;> omega
lemma pairRootVec_refl_apply (K : Type*) [Field K] [CharZero K] {a b : Fin 8} (hab : a ≠ b) {s : ℤ} (hs : s = 1 ∨ s = -1) (x : Fin 8 → K) (i : Fin 8) :
    x i - (∑ j : Fin 8, x j * halfVec K (pairRootVec a b s) j) * halfVec K (pairRootVec a b s) i = if i = a then -(s : K) * x b else if i = b then -(s : K) * x a else x i := by
  rw [show ∑ j : Fin 8, x j * halfVec K (pairRootVec a b s) j = x a + (s : K) * x b by
    rw [Finset.sum_eq_add a b hab (fun _ _ hj => by simp [halfVec, pairRootVec, hj.1, hj.2]) (by simp) (by simp)]; simp only [halfVec, pairRootVec, ↓reduceIte, hab.symm, Int.cast_mul, Int.cast_ofNat]; ring]
  simp only [halfVec, pairRootVec]; by_cases hia : i = a
  · subst hia; simp only [↓reduceIte, Int.cast_ofNat]; ring
  · by_cases hib : i = b
    · subst hib; simp only [hia, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]; rcases hs with rfl | rfl <;> push_cast <;> ring
    · simp only [hia, hib, ↓reduceIte, Int.cast_zero, zero_div, mul_zero, sub_zero]
noncomputable def e8SubPairFlip (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) {a b : Fin 8} (hab : a ≠ b) (hp : e8SubPred r (pairRootVec a b 1)) (hm : e8SubPred r (pairRootVec a b (-1))) : (e8SubRootPairing K r hr6 hr8).Aut :=
  RootPairing.Equiv.reflection (e8SubRootPairing K r hr6 hr8) ⟨pairRootVec a b 1, pairRootVec_isE8Vec hab (Or.inl rfl), hp⟩ *
  RootPairing.Equiv.reflection (e8SubRootPairing K r hr6 hr8) ⟨pairRootVec a b (-1), pairRootVec_isE8Vec hab (Or.inr rfl), hm⟩
private lemma e8SubPairFlip_mem (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) {a b : Fin 8} (hab : a ≠ b) (hp : e8SubPred r (pairRootVec a b 1)) (hm : e8SubPred r (pairRootVec a b (-1))) :
    e8SubPairFlip K hr6 hr8 hab hp hm ∈ (e8SubRootPairing K r hr6 hr8).weylGroup := Subgroup.mul_mem _ (reflection_mem_weylGroup _ _) (reflection_mem_weylGroup _ _)
private lemma e8SubPairFlip_eval (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr6 : 6 ≤ r) (hr8 : r ≤ 8) {a b : Fin 8} (hab : a ≠ b) (hp : e8SubPred r (pairRootVec a b 1)) (hm : e8SubPred r (pairRootVec a b (-1))) (y : e8SubSpace K r) (i : Fin 8) :
    (e8SubPairFlip K hr6 hr8 hab hp hm • y).1 i = if i = a ∨ i = b then -y.1 i else y.1 i := by
  have h1 : ∀ j, ((e8SubRootPairing K r hr6 hr8).reflection ⟨pairRootVec a b (-1), pairRootVec_isE8Vec hab (Or.inr rfl), hm⟩ y).1 j = if j = a then y.1 b else if j = b then y.1 a else y.1 j := fun j => by rw [e8Sub_refl_eval, pairRootVec_refl_apply K hab (Or.inr rfl)]; simp
  rw [e8SubPairFlip, mul_smul]; change ((e8SubRootPairing K r hr6 hr8).reflection _ ((e8SubRootPairing K r hr6 hr8).reflection _ y)).1 i = _; rw [e8Sub_refl_eval, pairRootVec_refl_apply K hab (Or.inl rfl)]
  by_cases ha : i = a
  · subst ha; simp [h1, hab.symm]
  · by_cases hb : i = b
    · subst hb; simp [h1, ha]
    · simp [h1, ha, hb]
/-- **`-1 ∈ W(E₈)`:** product of `8` mutually orthogonal reflections `e_{2k} ± e_{2k+1}` (`k = 0..3`). -/
theorem e8_neg_one_in_weylGroup (K : Type*) [Field K] [CharZero K] : ∃ w ∈ (e8RootPairing K).weylGroup, ∀ x : e8Space K, w • x = -x := by
  let fp (a b : Fin 8) (hab : a ≠ b) := e8SubPairFlip K (r := 8) (by decide) (le_refl 8) hab (by simp [e8SubPred]) (by simp [e8SubPred])
  have hfp : ∀ a b hab, fp a b hab ∈ (e8RootPairing K).weylGroup := fun _ _ _ => e8SubPairFlip_mem K _ _ _ _ _
  refine ⟨fp 0 1 (by decide) * fp 2 3 (by decide) * fp 4 5 (by decide) * fp 6 7 (by decide), Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hfp 0 1 _) (hfp 2 3 _)) (hfp 4 5 _)) (hfp 6 7 _), fun x => ?_⟩
  apply Subtype.ext; funext i; simp only [fp, mul_smul, NegMemClass.coe_neg, Pi.neg_apply]; rw [e8SubPairFlip_eval, e8SubPairFlip_eval, e8SubPairFlip_eval, e8SubPairFlip_eval]; fin_cases i <;> simp
/-- **`-1 ∈ W(E₇)`:** product of `7` mutually orthogonal reflections `e₀±e₁, e₂±e₃, e₄±e₅, e₆-e₇`. -/
theorem e7_neg_one_in_weylGroup (K : Type*) [Field K] [CharZero K] : ∃ w ∈ (e7RootPairing K).weylGroup, ∀ x : e7Space K, w • x = -x := by
  let fp (a b : Fin 8) (hab : a ≠ b) h1 h2 := e8SubPairFlip K (r := 7) (by decide) (by decide) hab h1 h2
  have hfp : ∀ a b hab h1 h2, fp a b hab h1 h2 ∈ (e7RootPairing K).weylGroup := fun _ _ _ _ _ => e8SubPairFlip_mem K _ _ _ _ _
  let w3 := RootPairing.Equiv.reflection (e7RootPairing K) ⟨pairRootVec 6 7 (-1), pairRootVec_isE8Vec (by decide) (Or.inr rfl), by decide⟩
  refine ⟨fp 0 1 (by decide) (by decide) (by decide) * fp 2 3 (by decide) (by decide) (by decide) * fp 4 5 (by decide) (by decide) (by decide) * w3, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hfp 0 1 _ _ _) (hfp 2 3 _ _ _)) (hfp 4 5 _ _ _)) (reflection_mem_weylGroup _ _), fun x => ?_⟩
  have hw3 : ∀ (y : e7Space K) (i : Fin 8), (w3 • y).1 i = if i = 6 ∨ i = 7 then -y.1 i else y.1 i := fun y i => by
    have h67 : y.1 6 + y.1 7 = 0 := y.2; change ((e7RootPairing K).reflection _ y).1 i = _; rw [e8Sub_refl_eval, pairRootVec_refl_apply K (by decide : (6 : Fin 8) ≠ 7) (Or.inr rfl)]
    by_cases h6 : i = 6
    · subst h6; simp; linear_combination h67
    · by_cases h7 : i = 7
      · subst h7; simp; linear_combination h67
      · simp [h6, h7]
  apply Subtype.ext; funext i; simp only [fp, mul_smul, NegMemClass.coe_neg, Pi.neg_apply]; rw [e8SubPairFlip_eval, e8SubPairFlip_eval, e8SubPairFlip_eval, hw3]; fin_cases i <;> simp
/-- **Zero `W(E₆)`-Invariant Homogeneous Cubics:** Over ANY `[Field K] [CharZero K]`, every `W(E₆)`-invariant `Sym3FormK K (e6Space K)` vanishes on the diagonal. -/
theorem e6_no_nonzero_weyl_cubic (K : Type*) [Field K] [CharZero K] (T : Sym3FormK K (e6Space K))
    (hT : ∀ w ∈ (e6RootPairing K).weylGroup, ∀ h₁ h₂ h₃ : e6Space K, T (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) = T h₁ h₂ h₃) : ∀ x : e6Space K, T x x x = 0 := by
  have h58 : ∀ (r : Fin 5) (m : Fin 8), 5 ≤ m.1 → m ≠ ⟨r.1, by omega⟩ := fun r m hm h => by have := congrArg Fin.val h; dsimp at this; omega
  let e : Fin 5 → e6Space K := fun r => ⟨Pi.single ⟨r.1, by omega⟩ 1, by simp [e6Space, h58 r 5 (by decide), h58 r 6 (by decide), h58 r 7 (by decide)]⟩
  let yv : e6Space K := ⟨Pi.single 5 1 + Pi.single 6 1 - Pi.single 7 1, by simp [e6Space]⟩
  have hRefl : ∀ (α : E8SubIdx 6) (h₁ h₂ h₃ : e6Space K), T ((e6RootPairing K).reflection α h₁) ((e6RootPairing K).reflection α h₂) ((e6RootPairing K).reflection α h₃) = T h₁ h₂ h₃ := fun α h₁ h₂ h₃ => by
    have hc := hT (RootPairing.Equiv.reflection (e6RootPairing K) α) (reflection_mem_weylGroup _ α) h₁ h₂ h₃
    change T ((e6RootPairing K).coreflection α h₁) ((e6RootPairing K).coreflection α h₂) ((e6RootPairing K).coreflection α h₃) = T h₁ h₂ h₃ at hc; simpa only [e8Sub_corefl_eq_refl] using hc
  have hP : ∀ (p q : Fin 5) (s : ℤ), e8SubPred 6 (pairRootVec ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ s) := fun p q s => by simp [e8SubPred, pairRootVec, h58 p 5 (by decide), h58 q 5 (by decide), h58 p 6 (by decide), h58 q 6 (by decide), h58 p 7 (by decide), h58 q 7 (by decide)]
  have hFlip : ∀ (r s : Fin 5) (hrs : r ≠ s) (h₁ h₂ h₃ : e6Space K),
      let hrs8 : (⟨r.1, by omega⟩ : Fin 8) ≠ ⟨s.1, by omega⟩ := fun h => hrs (Fin.ext (congrArg (Fin.val (n := 8)) h))
      let fl (v : e6Space K) := e8SubPairFlip K (le_refl 6) (by decide) hrs8 (hP r s 1) (hP r s (-1)) • v
      T (fl h₁) (fl h₂) (fl h₃) = T h₁ h₂ h₃ ∧ fl yv = yv ∧ ∀ m : Fin 5, fl (e m) = if m = r ∨ m = s then -e m else e m := fun r s hrs h₁ h₂ h₃ => by
    have hrs8 : (⟨r.1, by omega⟩ : Fin 8) ≠ ⟨s.1, by omega⟩ := fun h => hrs (Fin.ext (congrArg (Fin.val (n := 8)) h))
    refine ⟨by dsimp only; rw [e8SubPairFlip, mul_smul, mul_smul, mul_smul]; exact (hRefl _ _ _ _).trans (hRefl _ _ _ _), ?_, fun m => ?_⟩
    · apply Subtype.ext; funext t; rw [e8SubPairFlip_eval]; by_cases htr : t = ⟨r.1, by omega⟩ <;> by_cases hts : t = ⟨s.1, by omega⟩ <;> simp [yv, htr, hts, (h58 r 5 (by decide)).symm, (h58 s 5 (by decide)).symm, (h58 r 6 (by decide)).symm, (h58 s 6 (by decide)).symm, (h58 r 7 (by decide)).symm, (h58 s 7 (by decide)).symm]
    · apply Subtype.ext; funext t; rw [e8SubPairFlip_eval]; by_cases hmr : m = r <;> by_cases hms : m = s
      · exact absurd (hmr.symm.trans hms) hrs
      · subst hmr; simp only [true_or, ↓reduceIte, NegMemClass.coe_neg, Pi.neg_apply, e, Pi.single_apply]; by_cases ht : t = ⟨m.1, by omega⟩ <;> simp [ht]
      · subst hms; simp only [or_true, ↓reduceIte, NegMemClass.coe_neg, Pi.neg_apply, e, Pi.single_apply]; by_cases ht : t = ⟨m.1, by omega⟩ <;> simp [ht]
      · simp only [hmr, hms, or_self, ↓reduceIte, e, Pi.single_apply]
        have h1 : (⟨m.1, by omega⟩ : Fin 8) ≠ ⟨r.1, by omega⟩ := fun h => hmr (Fin.ext (congrArg (Fin.val (n := 8)) h))
        have h2 : (⟨m.1, by omega⟩ : Fin 8) ≠ ⟨s.1, by omega⟩ := fun h => hms (Fin.ext (congrArg (Fin.val (n := 8)) h))
        by_cases htr : t = ⟨r.1, by omega⟩ <;> by_cases hts : t = ⟨s.1, by omega⟩ <;> simp [htr, hts, h1.symm, h2.symm]
  have hKN : ∀ {z : K}, -z = z → z = 0 := fun h => (mul_eq_zero.mp (by linear_combination h.symm : (2 : K) * _ = 0)).resolve_left (by norm_num)
  have h55e : ∀ r : Fin 5, T yv yv (e r) = 0 := fun r => by obtain ⟨s, hrs⟩ := (by decide : ∀ r : Fin 5, ∃ s : Fin 5, r ≠ s) r; obtain ⟨hinv, hyv, he⟩ := hFlip r s hrs yv yv (e r); rw [hyv, he r, if_pos (Or.inl rfl)] at hinv; exact hKN (by simpa using hinv)
  have h5ee : ∀ r s : Fin 5, r ≠ s → T yv (e r) (e s) = 0 := fun r s hrs => by obtain ⟨t, hrt, hts⟩ := (by decide : ∀ r s : Fin 5, r ≠ s → ∃ t : Fin 5, r ≠ t ∧ t ≠ s) r s hrs; obtain ⟨hinv, hyv, he⟩ := hFlip r t hrt yv (e r) (e s); rw [hyv, he r, he s, if_pos (Or.inl rfl), if_neg (by push Not; exact ⟨hrs.symm, hts.symm⟩)] at hinv; exact hKN (by simpa using hinv)
  have heee : ∀ r s t : Fin 5, T (e r) (e s) (e t) = 0 := fun r s t => by
    obtain ⟨u, v, huv, hvr, hvs, hvt, hodd⟩ := (by decide : ∀ r s t : Fin 5, ∃ u v : Fin 5, u ≠ v ∧ v ≠ r ∧ v ≠ s ∧ v ≠ t ∧ ((if r = u then 1 else 0) + (if s = u then 1 else 0) + (if t = u then 1 else 0)) % 2 = 1) r s t
    obtain ⟨hinv, _, he⟩ := hFlip u v huv (e r) (e s) (e t); rw [he r, he s, he t] at hinv; refine hKN ?_; by_cases hr : r = u <;> by_cases hs : s = u <;> by_cases ht : t = u <;> simp [hr, hs, ht, hvr.symm, hvs.symm, hvt.symm] at hodd hinv ⊢ <;> linear_combination hinv
  have hSwap : ∀ r : Fin 5, T yv (e r) (e r) = T yv (e 0) (e 0) := fun r => by
    by_cases hr0 : r = 0
    · subst hr0; rfl
    · have h0r8 : (0 : Fin 8) ≠ ⟨r.1, by omega⟩ := fun h => hr0 (Fin.ext (congrArg (Fin.val (n := 8)) h.symm))
      let α : E8SubIdx 6 := ⟨pairRootVec 0 ⟨r.1, by omega⟩ (-1), pairRootVec_isE8Vec h0r8 (Or.inr rfl), hP 0 r (-1)⟩
      have hact : ∀ w j, ((e6RootPairing K).reflection α w).1 j = if j = 0 then w.1 ⟨r.1, by omega⟩ else if j = ⟨r.1, by omega⟩ then w.1 0 else w.1 j := fun w j => by rw [e8Sub_refl_eval, pairRootVec_refl_apply K h0r8 (Or.inr rfl)]; simp
      have hyv' : (e6RootPairing K).reflection α yv = yv := by
        apply Subtype.ext; funext j; rw [hact]; by_cases hj0 : j = 0
        · subst hj0; simp [yv, (h58 r 5 (by decide)).symm, (h58 r 6 (by decide)).symm, (h58 r 7 (by decide)).symm]
        · by_cases hjr : j = ⟨r.1, by omega⟩
          · subst hjr; simp [yv, (h58 r 5 (by decide)).symm, (h58 r 6 (by decide)).symm, (h58 r 7 (by decide)).symm]
          · simp [hj0, hjr]
      have he0 : (e6RootPairing K).reflection α (e 0) = e r := by
        apply Subtype.ext; funext j; rw [hact]; by_cases hj0 : j = 0
        · subst hj0; simp [e, h0r8]
        · by_cases hjr : j = ⟨r.1, by omega⟩
          · subst hjr; simp [e, h0r8.symm]
          · simp [e, hj0, hjr]
      rw [← hRefl α yv (e 0) (e 0), hyv', he0]
  set a : K := T yv yv yv; set d : K := T yv (e 0) (e 0)
  have hformula : ∀ x : e6Space K, T x x x = a * (x.1 5) ^ 3 + 3 * d * x.1 5 * (∑ r : Fin 5, (x.1 ⟨r.1, by omega⟩) ^ 2) := fun x => by
    let u : e6Space K := ∑ r : Fin 5, x.1 ⟨r.1, by omega⟩ • e r
    have hx : x = x.1 5 • yv + u := by
      apply Subtype.ext; funext t; simp only [u, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
      have hx7 : x.1 7 = -x.1 5 := (by linear_combination x.2.1 + x.2.2); fin_cases t <;> simp [e, yv, x.2.1, hx7]
    have h55u : T yv yv u = 0 := by change T.toFun yv yv (∑ r : Fin 5, _) = 0; simp only [map_sum, map_smul, smul_eq_mul]; exact Finset.sum_eq_zero fun r _ => by change x.1 _ * T yv yv (e r) = 0; rw [h55e r, mul_zero]
    have h5uu : T yv u u = d * ∑ r : Fin 5, (x.1 ⟨r.1, by omega⟩) ^ 2 := by
      change T.toFun yv (∑ r : Fin 5, _) (∑ s : Fin 5, _) = _; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_eq_single r]
      · change x.1 _ * (x.1 _ * T yv (e r) (e r)) = _; rw [hSwap r]; ring
      · intro s _ hsr; change x.1 _ * (x.1 _ * T yv (e s) (e r)) = 0; rw [h5ee s r hsr, mul_zero, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have huuu : T u u u = 0 := by
      change T.toFun (∑ r : Fin 5, _) (∑ s : Fin 5, _) (∑ t : Fin 5, _) = 0; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun t _ => by change x.1 _ * T (e t) (e s) (e r) = 0; rw [heee t s r, mul_zero]
    have hexp : ∀ (c : K) (v w : e6Space K), T (c • v + w) (c • v + w) (c • v + w) = c ^ 3 * T v v v + 3 * c ^ 2 * T v v w + 3 * c * T v w w + T w w w := fun c v w => by
      have s1 : T.toFun v w v = T.toFun v v w := T.symm23 v v w; have s2 : T.toFun w v v = T.toFun v v w := (T.symm12 v w v).trans s1
      have s3 : T.toFun w v w = T.toFun v w w := T.symm12 v w w; have s4 : T.toFun w w v = T.toFun v w w := (T.symm23 w v w).trans s3
      change T.toFun (c • v + w) (c • v + w) (c • v + w) = _; simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [s1, s2, s3, s4]; ring
    conv_lhs => rw [hx]
    rw [hexp, h55u, h5uu, huuu]; ring
  let α₀ : E8SubIdx 6 := ⟨e8SimpleVec 0, e8SimpleVec_isE8Vec 0, by decide⟩
  have hdot0 : ∑ j : Fin 8, (e 0).1 j * halfVec K (e8SimpleVec 0) j = 1 / 2 := by rw [Fin.sum_univ_eight]; simp [e, halfVec, e8SimpleVec]
  have hdot5 : ∑ j : Fin 8, yv.1 j * halfVec K (e8SimpleVec 0) j = -3 / 2 := by rw [Fin.sum_univ_eight]; simp [yv, halfVec, e8SimpleVec]; ring
  have href0 : ((e6RootPairing K).reflection α₀ (e 0)).1 = ![3/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4] := by
    funext i; rw [e8Sub_refl_eval]; change (e 0).1 i - (∑ j, (e 0).1 j * halfVec K (e8SimpleVec 0) j) * halfVec K (e8SimpleVec 0) i = _; rw [hdot0]; fin_cases i <;> simp [e, halfVec, e8SimpleVec] <;> norm_num
  have href5 : ((e6RootPairing K).reflection α₀ yv).1 = ![3/4, -3/4, -3/4, -3/4, -3/4, 1/4, 1/4, -1/4] := by
    funext i; rw [e8Sub_refl_eval]; change yv.1 i - (∑ j, yv.1 j * halfVec K (e8SimpleVec 0) j) * halfVec K (e8SimpleVec 0) i = _; rw [hdot5]; fin_cases i <;> simp [yv, halfVec, e8SimpleVec] <;> norm_num
  have heq1 : a + 39 * d = 0 := by have hinv := hRefl α₀ (e 0) (e 0) (e 0); rw [hformula, hformula, href0] at hinv; simp [Fin.sum_univ_five, e] at hinv; linear_combination 64 * hinv
  have heq2 : -63 * a + 135 * d = 0 := by have hinv := hRefl α₀ yv yv yv; rw [hformula, hformula, href5] at hinv; simp [Fin.sum_univ_five, yv] at hinv; linear_combination 64 * hinv
  have hd0 : d = 0 := (mul_eq_zero.mp (by linear_combination 63 * heq1 + heq2 : (2592 : K) * d = 0)).resolve_left (by norm_num)
  have ha0 : a = 0 := (by linear_combination heq1 - 39 * hd0); intro x; rw [hformula, ha0, hd0]; ring
end WeylObstructions

/-! ### 4. `RootPairing.Equiv` Weyl Transport & `GeckConstruction` Unconditional All-Rep Anomaly Freedom -/
section GeckAnomalyBridge
section EquivConj
variable {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂] {P : RootPairing ι₁ R M₁ N₁} {Q : RootPairing ι₂ R M₂ N₂}
noncomputable def rootEquivConj (e : P.Equiv Q) (w : P.Aut) : Q.Aut := RootPairing.Equiv.comp e (RootPairing.Equiv.comp w (RootPairing.Equiv.symm P Q e))
lemma rootEquivConj_reflection (e : P.Equiv Q) (i : ι₁) : rootEquivConj e (RootPairing.Equiv.reflection P i) = RootPairing.Equiv.reflection Q (e.indexEquiv i) := by
  apply RootPairing.Equiv.weightHom_injective Q; ext m₂; set m₁ := (RootPairing.Equiv.weightEquiv P Q e).symm m₂
  have hpair : Q.coroot' (e.indexEquiv i) m₂ = P.coroot' i m₁ := by
    have htr := LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply P Q (Q.coroot (e.indexEquiv i)) e.toHom) m₁
    have hcor := RootPairing.Hom.coroot_coweightMap_apply P Q (e.indexEquiv i) e.toHom; rw [Equiv.symm_apply_apply] at hcor
    simpa [m₁, RootPairing.coroot', RootPairing.flip_toLinearMap, LinearMap.dualMap_apply, hcor] using htr
  change e.weightMap (P.reflection i m₁) = Q.reflection (e.indexEquiv i) m₂
  simp only [RootPairing.reflection_apply, map_sub, map_smul, RootPairing.Hom.root_weightMap_apply, hpair, m₁, RootPairing.Equiv.weightMap_weightEquiv_symm]
lemma rootEquivConj_mem_weylGroup (e : P.Equiv Q) {w : P.Aut} (hw : w ∈ P.weylGroup) : rootEquivConj e w ∈ Q.weylGroup := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i => rw [rootEquivConj_reflection]; exact Q.reflection_mem_weylGroup _
  | one => rw [show rootEquivConj e 1 = 1 from RootPairing.Equiv.weightHom_injective Q (by ext m; simp [rootEquivConj])]; exact one_mem _
  | mul w₁ w₂ _ _ ih₁ ih₂ => rw [show rootEquivConj e (w₁ * w₂) = rootEquivConj e w₁ * rootEquivConj e w₂ from RootPairing.Equiv.weightHom_injective Q (by ext m; simp [rootEquivConj])]; exact mul_mem ih₁ ih₂
end EquivConj
def pullbackSym3FormK {K M₁ M₂ : Type*} [CommRing K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] (T : Sym3FormK K M₂) (φ : M₁ →ₗ[K] M₂) : Sym3FormK K M₁ where
  toFun :=
    { toFun := fun x => { toFun := fun y => { toFun := fun z => T (φ x) (φ y) (φ z), map_add' := fun _ _ => (by simp [map_add]), map_smul' := fun _ _ => (by simp [map_smul]) }, map_add' := fun _ _ => LinearMap.ext fun _ => (by simp [map_add]), map_smul' := fun _ _ => LinearMap.ext fun _ => (by simp [map_smul]) }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [map_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [map_smul] }
  symm12 _ _ _ := T.symm12 _ _ _; symm23 _ _ _ := T.symm23 _ _ _
theorem geck_neg_one_in_weyl_all_reps_anomaly_free {ι M N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} [P.IsReduced] [P.IsCrystallographic] [P.IsIrreducible] [P.IsRootSystem] (b : P.Base) (hNeg : ∃ w ∈ P.weylGroup, ∀ x : M, w • x = -x)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : RootPairing.GeckConstruction.lieAlgebra b →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : RootPairing.GeckConstruction.lieAlgebra b, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : RootPairing.GeckConstruction.lieAlgebra b, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) := by
  let H := RootPairing.GeckConstruction.cartanSubalgebra' b; let e := RootPairing.GeckConstruction.equivRootSystem b; obtain ⟨w, hwW, hwNeg⟩ := hNeg
  refine isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_isAlgClosed H ⟨rootEquivConj e w, rootEquivConj_mem_weylGroup e hwW, fun α => ?_⟩ ρ
  change e.weightMap (w • (RootPairing.Equiv.weightEquiv _ _ e).symm α) = -α; rw [hwNeg, map_neg, RootPairing.Equiv.weightMap_weightEquiv_symm]
theorem geck_no_weyl_cubic_all_reps_anomaly_free {ι M N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} [P.IsReduced] [P.IsCrystallographic] [P.IsIrreducible] [P.IsRootSystem] (b : P.Base)
    (hNoCubic : ∀ T : Sym3FormK ℂ N, (∀ w ∈ P.weylGroup, ∀ h₁ h₂ h₃ : N, T (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) = T h₁ h₂ h₃) → ∀ h : N, T h h h = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : RootPairing.GeckConstruction.lieAlgebra b →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : RootPairing.GeckConstruction.lieAlgebra b, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : RootPairing.GeckConstruction.lieAlgebra b, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) := by
  let H := RootPairing.GeckConstruction.cartanSubalgebra' b; let e := RootPairing.GeckConstruction.equivRootSystem b; let φ : N ≃ₗ[ℂ] H := (RootPairing.Equiv.coweightEquiv _ _ e).symm
  refine isKilling_no_nonzero_weyl_cubic_implies_all_reps_anomaly_free_of_isAlgClosed H (fun T hT h => ?_) ρ
  have hT' : ∀ w ∈ P.weylGroup, ∀ h₁ h₂ h₃ : N, pullbackSym3FormK T φ.toLinearMap (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) = pullbackSym3FormK T φ.toLinearMap h₁ h₂ h₃ := fun w hw h₁ h₂ h₃ => by
    have hconj : ∀ u : N, φ (w.coweightMap u) = (rootEquivConj e w).coweightMap (φ u) := fun u => by change φ (w.coweightMap u) = φ (w.coweightMap (e.coweightMap (φ u))); simp [φ]
    change T (φ (w.coweightMap h₁)) (φ (w.coweightMap h₂)) (φ (w.coweightMap h₃)) = T (φ h₁) (φ h₂) (φ h₃); simp only [hconj]; exact hT (rootEquivConj e w) (rootEquivConj_mem_weylGroup e hw) (φ h₁) (φ h₂) (φ h₃)
  have h0 : T (φ (φ.symm h)) (φ (φ.symm h)) (φ (φ.symm h)) = 0 := hNoCubic (pullbackSym3FormK T φ.toLinearMap) hT' (φ.symm h)
  simpa only [LinearEquiv.apply_symm_apply] using h0
/-- Complex simple Lie algebras `E₈`, `E₇`, and `E₆` built via Mathlib's `GeckConstruction`. -/
noncomputable abbrev e8LieAlgebra := RootPairing.GeckConstruction.lieAlgebra (e8Base ℂ)
noncomputable abbrev e7LieAlgebra := RootPairing.GeckConstruction.lieAlgebra (e7Base ℂ)
noncomputable abbrev e6LieAlgebra := RootPairing.GeckConstruction.lieAlgebra (e6Base ℂ)
/-- **Headline Theorem (`E₈` Unconditional All-Rep Anomaly Freedom):** Zero hypotheses on `V` or `ρ`, zero tables. -/
theorem e8_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : e8LieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : e8LieAlgebra, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : e8LieAlgebra, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) :=
  geck_neg_one_in_weyl_all_reps_anomaly_free (e8Base ℂ) (e8_neg_one_in_weylGroup ℂ) ρ
/-- **Headline Theorem (`E₇` Unconditional All-Rep Anomaly Freedom):** Zero hypotheses on `V` or `ρ`, zero tables. -/
theorem e7_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : e7LieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : e7LieAlgebra, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : e7LieAlgebra, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) :=
  geck_neg_one_in_weyl_all_reps_anomaly_free (e7Base ℂ) (e7_neg_one_in_weylGroup ℂ) ρ
/-- **Headline Theorem (`E₆` Unconditional All-Rep Anomaly Freedom):** `-1 ∉ W(E₆)`, proved via zero `W(E₆)`-invariant cubics. -/
theorem e6_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : e6LieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : e6LieAlgebra, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : e6LieAlgebra, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) :=
  geck_no_weyl_cubic_all_reps_anomaly_free (e6Base ℂ) (e6_no_nonzero_weyl_cubic ℂ) ρ
/-- Non-vacuity witnesses: adjoint representations of `E₈`, `E₇`, and `E₆` are anomaly-free. -/
theorem e8_e7_e6_adjoint_reps_anomaly_free :
    (∀ x : e8LieAlgebra, LinearMap.trace ℂ e8LieAlgebra ((LieAlgebra.ad ℂ e8LieAlgebra x) ^ 3) = 0) ∧
    (∀ x : e7LieAlgebra, LinearMap.trace ℂ e7LieAlgebra ((LieAlgebra.ad ℂ e7LieAlgebra x) ^ 3) = 0) ∧
    (∀ x : e6LieAlgebra, LinearMap.trace ℂ e6LieAlgebra ((LieAlgebra.ad ℂ e6LieAlgebra x) ^ 3) = 0) :=
  ⟨(e8_all_fin_dim_reps_anomaly_free (LieAlgebra.ad ℂ e8LieAlgebra)).2, (e7_all_fin_dim_reps_anomaly_free (LieAlgebra.ad ℂ e7LieAlgebra)).2, (e6_all_fin_dim_reps_anomaly_free (LieAlgebra.ad ℂ e6LieAlgebra)).2⟩
end GeckAnomalyBridge
end EverythingIsALie.Lie.Algebras