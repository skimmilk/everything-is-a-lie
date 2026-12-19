/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DSUNContinuumMigdalWitten

/-!
# Finite-`N` Continuum `U(N)` 2-Sphere Partition Function and Exact `SU(N)` Comparison

Establishes the finite-`N` `U(N)` 2-sphere partition function `uNSphereZ N A` at 't Hooft
area `A > 0` and its exact two-sided comparison with the `SU(N)` Migdal–Witten partition
function `suNMigdalWittenZ N 0 (A / N)`:

1. **Exact `U(N)`/`SU(N)` weight bijection `suNToUNEquiv`:**
   explicit equivalence `SUNDomPart N × ℤ ≃ {h : Fin N → ℤ // StrictAnti h}` with exact
   Weyl-dimension equality `uNShiftedDim = suNWeylDimReal` and exact quadratic Casimir
   splitting `uNShiftedCasimir = suNCasimir + (N / 2) (k + |μ| / N)²`.
2. **1D shifted Gaussian sum bounds:**
   uniform two-sided bounds `exp(-c / 4) ≤ ∑'_k exp(-c (k + α)²) ≤ 1 + 8 / c` for all
   `c > 0` and `α : ℝ`.
3. **Unconditional convergence, positivity, and two-sided `U(N)`/`SU(N)` comparison:**
   `exp(-A / 8) * suNMigdalWittenZ N 0 (A / N) ≤ uNSphereZ N A ≤ (1 + 16 / A) * suNMigdalWittenZ N 0 (A / N)`
   for every `N ≥ 2` and `A > 0`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open Filter Topology Real
open EverythingIsALie.Bridge.YangMills2DSUN
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Finite-`N` `U(N)` 2-Sphere Partition Function and `SU(N)` Bijection -/

/-- Exact Weyl dimension of a strictly decreasing shifted `U(N)` weight `h : Fin N → ℤ`. -/
def uNShiftedDim (N : ℕ) (h : Fin N → ℤ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N,
    if i < j then (((h i - h j : ℤ) : ℝ) / ((j.1 - i.1 : ℕ) : ℝ)) else 1

/-- Exact centered quadratic Casimir of a shifted `U(N)` weight `h : Fin N → ℤ`. -/
def uNShiftedCasimir (N : ℕ) (h : Fin N → ℤ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i : Fin N, ((h i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) -
      (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12)

/-- Single-representation summand of the `U(N)` 2-sphere partition function at 't Hooft area `A`. -/
def uNSphereTerm (N : ℕ) (A : ℝ) (h : Fin N → ℤ) : ℝ :=
  (uNShiftedDim N h) ^ 2 * Real.exp (-(A / (N : ℝ)) * uNShiftedCasimir N h)

/-- Exact finite-`N` continuum `U(N)` 2-sphere partition function at 't Hooft area `A`. -/
def uNSphereZ (N : ℕ) (A : ℝ) : ℝ :=
  ∑' h : {h : Fin N → ℤ // StrictAnti h}, uNSphereTerm N A h.1

lemma strictAnti_int_gap {N : ℕ} {h : Fin N → ℤ} (hh : StrictAnti h) {i j : Fin N}
    (hij : i ≤ j) : ((j.1 - i.1 : ℕ) : ℤ) ≤ h i - h j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ d ih =>
    have hj_prev : i.1 + d < N := by have := j.isLt; omega
    let j' : Fin N := ⟨i.1 + d, hj_prev⟩
    have hij' : i ≤ j' := Fin.le_def.mpr (by dsimp [j']; omega)
    have hlt : j' < j := Fin.lt_def.mpr (by dsimp [j']; omega)
    have hstep : h j + 1 ≤ h j' := Int.add_one_le_iff.mpr (hh hlt)
    have hih := ih hij' rfl
    have hsub1 : j'.1 - i.1 = d := by dsimp [j']; omega
    have hsub2 : j.1 - i.1 = d + 1 := by omega
    rw [hsub1] at hih; rw [hsub2]; push_cast; linarith

/-- Explicit bijection between `SUNDomPart N × ℤ` and strictly decreasing shifted `U(N)` weights. -/
def suNToUNEquiv {N : ℕ} (hN : 1 ≤ N) :
    SUNDomPart N × ℤ ≃ {h : Fin N → ℤ // StrictAnti h} where
  toFun p :=
    ⟨fun i => (p.1.val i : ℤ) + p.2 + ((N - 1 - i.1 : ℕ) : ℤ), fun i j hij => by
      dsimp only
      have hanti : p.1.val j ≤ p.1.val i := p.1.antitone hij.le
      have hlt : i.1 < j.1 := hij
      have hj : j.1 < N := j.isLt
      omega⟩
  invFun h :=
    (⟨fun i => (h.1 i - h.1 ⟨N - 1, by omega⟩ - ((N - 1 - i.1 : ℕ) : ℤ)).toNat,
      fun i j hij => by
        dsimp only
        have hgap := strictAnti_int_gap h.2 hij
        have hi : i.1 < N := i.isLt
        have hj : j.1 < N := j.isLt
        have hij' : i.1 ≤ j.1 := hij
        omega,
      fun _ => by simp⟩,
     h.1 ⟨N - 1, by omega⟩)
  left_inv p := by
    ext i
    · dsimp only
      have hlz := p.1.last_zero (by omega)
      simp only [hlz, Nat.cast_zero, zero_add, Nat.sub_self, add_zero]
      omega
    · dsimp only
      have hlz := p.1.last_zero (by omega)
      simp only [hlz, Nat.cast_zero, zero_add, Nat.sub_self, add_zero]
  right_inv h := by
    apply Subtype.ext; ext i; dsimp only
    have hi : i.1 < N := i.isLt
    have hle : i ≤ ⟨N - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
    have hgap := strictAnti_int_gap h.2 hle
    have hsub : (⟨N - 1, by omega⟩ : Fin N).1 - i.1 = N - 1 - i.1 := rfl
    rw [hsub] at hgap
    omega

@[simp] lemma suNToUNEquiv_apply_val {N : ℕ} (hN : 1 ≤ N) (p : SUNDomPart N × ℤ) (i : Fin N) :
    (suNToUNEquiv hN p).1 i = (p.1.val i : ℤ) + p.2 + ((N - 1 - i.1 : ℕ) : ℤ) := rfl

lemma uNShiftedDim_pos {N : ℕ} {h : Fin N → ℤ} (hh : StrictAnti h) :
    0 < uNShiftedDim N h := by
  unfold uNShiftedDim
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split_ifs with hij
  · exact div_pos (by exact_mod_cast Int.sub_pos.mpr (hh hij))
      (by exact_mod_cast Nat.sub_pos_of_lt hij)
  · exact zero_lt_one

lemma uNSphereTerm_nonneg (N : ℕ) (A : ℝ) (h : Fin N → ℤ) : 0 ≤ uNSphereTerm N A h :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma uNShiftedDim_suNToUN {N : ℕ} (hN : 1 ≤ N) (p : SUNDomPart N × ℤ) :
    uNShiftedDim N (suNToUNEquiv hN p).1 = suNWeylDimReal N p.1.val := by
  unfold uNShiftedDim suNWeylDimReal
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [suNToUNEquiv_apply_val, suNToUNEquiv_apply_val]
    have hi : i.1 < N := i.isLt; have hj : j.1 < N := j.isLt
    have hij' : i.1 < j.1 := hij
    have hden : ((j.1 - i.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := Nat.cast_sub hij'.le
    have hc1 : ((N - 1 - i.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (i.1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
    have hc2 : ((N - 1 - j.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (j.1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
    have hnum : (((((p.1.val i : ℤ) + p.2 + ((N - 1 - i.1 : ℕ) : ℤ)) -
        ((p.1.val j : ℤ) + p.2 + ((N - 1 - j.1 : ℕ) : ℤ)) : ℤ) : ℝ)) =
        ((p.1.val i : ℝ) - (p.1.val j : ℝ)) + ((j.1 : ℝ) - (i.1 : ℝ)) := by
      push_cast; rw [hc1, hc2]; ring
    rw [hden, hnum]
  · rfl

private lemma sum_centered_index (N : ℕ) :
    ∑ i : Fin N, (((N : ℝ) - 1) / 2 - (i.1 : ℝ)) = 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrew : (∑ i : Fin n, ((((n + 1 : ℕ) : ℝ) - 1) / 2 - (i.1 : ℝ))) =
        (∑ i : Fin n, (((n : ℝ) - 1) / 2 - (i.1 : ℝ))) + (n : ℝ) / 2 := by
      have hpt : ∀ i : Fin n, ((((n + 1 : ℕ) : ℝ) - 1) / 2 - (i.1 : ℝ)) =
          (((n : ℝ) - 1) / 2 - (i.1 : ℝ)) + (1 / 2 : ℝ) := fun i => by push_cast; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hrew, ih]; push_cast; ring

private lemma sum_centered_index_sq (N : ℕ) :
    ∑ i : Fin N, (((N : ℝ) - 1) / 2 - (i.1 : ℝ)) ^ 2 =
      (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpt : ∀ i : Fin n, ((((n + 1 : ℕ) : ℝ) - 1) / 2 - (i.1 : ℝ)) ^ 2 =
        (((n : ℝ) - 1) / 2 - (i.1 : ℝ)) ^ 2 +
        (((n : ℝ) - 1) / 2 - (i.1 : ℝ)) + (1 / 4 : ℝ) := fun i => by push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ih, sum_centered_index, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

lemma uNShiftedCasimir_suNToUN {N : ℕ} (hN : 1 ≤ N) (p : SUNDomPart N × ℤ) :
    uNShiftedCasimir N (suNToUNEquiv hN p).1 =
      suNCasimir N p.1.val +
        ((N : ℝ) / 2) * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold uNShiftedCasimir suNCasimir
  have hterm : ∀ i : Fin N,
      (((suNToUNEquiv hN p).1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 =
        (p.1.val i : ℝ) * ((p.1.val i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) +
        (((N : ℝ) - 1) / 2 - (i.1 : ℝ)) ^ 2 +
        2 * (p.2 : ℝ) * (p.1.val i : ℝ) +
        2 * (p.2 : ℝ) * (((N : ℝ) - 1) / 2 - (i.1 : ℝ)) + (p.2 : ℝ) ^ 2 := fun i => by
    rw [suNToUNEquiv_apply_val]
    have hc : ((N - 1 - i.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (i.1 : ℝ) := by
      have hi : i.1 < N := i.isLt
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
    push_cast; rw [hc]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centered_index,
    sum_centered_index_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]; ring

lemma uNSphereTerm_suNToUN {N : ℕ} (hN : 1 ≤ N) (A : ℝ) (p : SUNDomPart N × ℤ) :
    uNSphereTerm N A (suNToUNEquiv hN p).1 =
      suNMigdalWittenTerm N 0 (A / (N : ℝ)) p.1.val *
        Real.exp (-(A / 2) * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold uNSphereTerm suNMigdalWittenTerm
  rw [uNShiftedDim_suNToUN hN p, uNShiftedCasimir_suNToUN hN p]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [show (suNWeylDimReal N p.1.val) ^ (2 : ℤ) = (suNWeylDimReal N p.1.val) ^ 2 from by
    exact_mod_cast zpow_natCast (suNWeylDimReal N p.1.val) 2, mul_assoc, ← Real.exp_add]
  congr 2
  have hexp : -(A / (N : ℝ)) * (suNCasimir N p.1.val +
      (N : ℝ) / 2 * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2) =
      -(A / (N : ℝ)) * suNCasimir N p.1.val +
      -(A / 2) * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2 := by
    field_simp [hN0]; ring
  exact hexp

/-! ### Section 2: 1D Shifted Gaussian Sum Bounds and `U(N)`/`SU(N)` Comparison -/

lemma summable_exp_neg_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with
        | zero => simp
        | succ m =>
          have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      nlinarith) hgeom
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

lemma tsum_exp_neg_sq_int_le {c : ℝ} (hc : 0 < c) :
    ∑' m : ℤ, Real.exp (-c * (m : ℝ) ^ 2) ≤ 1 + 2 / c := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hinj_pos : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := fun a b h => by
    dsimp only at h; omega
  have hsum_pos_summable : Summable (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := (summable_exp_neg_sq_int hc).comp_injective hinj_pos
    simpa [Function.comp_def] using h
  have hsum_pos : ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / c := by
    have hnat_succ : Summable (fun n : ℕ => (Real.exp (-c)) ^ (n + 1)) :=
      hgeom.comp_injective Nat.succ_injective
    have hle1 : ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑' n : ℕ, (Real.exp (-c)) ^ (n + 1) := by
      refine Summable.tsum_le_tsum (fun n => ?_) hsum_pos_summable hnat_succ
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hge_eval : ∑' n : ℕ, (Real.exp (-c)) ^ (n + 1) =
        Real.exp (-c) / (1 - Real.exp (-c)) := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith)), ← div_eq_mul_inv]
    have hinv : Real.exp (-c) / (1 - Real.exp (-c)) ≤ 1 / c := by
      have he1 : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      rw [div_le_div_iff₀ he1 hc, one_mul]
      have hexp : c + 1 ≤ Real.exp c := Real.add_one_le_exp c
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-c)).le
      rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    exact hle1.trans (hge_eval ▸ hinv)
  refine le_of_tendsto (summable_exp_neg_sq_int hc).hasSum (Eventually.of_forall fun s => ?_)
  have hpart : ∑ m ∈ s, Real.exp (-c * (m : ℝ) ^ 2) =
      (∑ m ∈ s.filter (fun m : ℤ => m = 0), Real.exp (-c * (m : ℝ) ^ 2)) +
      (∑ m ∈ s.filter (fun m : ℤ => 0 < m), Real.exp (-c * (m : ℝ) ^ 2)) +
      (∑ m ∈ s.filter (fun m : ℤ => m < 0), Real.exp (-c * (m : ℝ) ^ 2)) := by
    have h1 : ∑ m ∈ s, Real.exp (-c * (m : ℝ) ^ 2) =
        (∑ m ∈ s.filter (fun m : ℤ => m = 0), Real.exp (-c * (m : ℝ) ^ 2)) +
        (∑ m ∈ s.filter (fun m : ℤ => m ≠ 0), Real.exp (-c * (m : ℝ) ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not s (fun m : ℤ => m = 0) _).symm
    have h2 : ∑ m ∈ s.filter (fun m : ℤ => m ≠ 0), Real.exp (-c * (m : ℝ) ^ 2) =
        (∑ m ∈ (s.filter (fun m : ℤ => m ≠ 0)).filter (fun m : ℤ => 0 < m), Real.exp (-c * (m : ℝ) ^ 2)) +
        (∑ m ∈ (s.filter (fun m : ℤ => m ≠ 0)).filter (fun m : ℤ => ¬ (0 < m)), Real.exp (-c * (m : ℝ) ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun m : ℤ => 0 < m) _).symm
    have hf1 : (s.filter (fun m : ℤ => m ≠ 0)).filter (fun m : ℤ => 0 < m) = s.filter (fun m : ℤ => 0 < m) := by
      ext m; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hf2 : (s.filter (fun m : ℤ => m ≠ 0)).filter (fun m : ℤ => ¬ (0 < m)) = s.filter (fun m : ℤ => m < 0) := by
      ext m; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
    rw [h1, h2, hf1, hf2, add_assoc]
  have h0_le : ∑ m ∈ s.filter (fun m : ℤ => m = 0), Real.exp (-c * (m : ℝ) ^ 2) ≤ 1 := by
    by_cases h0 : (0 : ℤ) ∈ s
    · have hsf : s.filter (fun m : ℤ => m = 0) = {0} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      rw [hsf]; simp
    · have hsf : s.filter (fun m : ℤ => m = 0) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hm hmeq; exact h0 (hmeq ▸ hm)
      rw [hsf]; simp
  have hpos_le : ∑ m ∈ s.filter (fun m : ℤ => 0 < m), Real.exp (-c * (m : ℝ) ^ 2) ≤ 1 / c := by
    let t : Finset ℕ := (s.filter (fun m : ℤ => 0 < m)).image (fun m : ℤ => m.toNat - 1)
    have hbij : ∑ m ∈ s.filter (fun m : ℤ => 0 < m), Real.exp (-c * (m : ℝ) ^ 2) =
        ∑ n ∈ t, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [t]
      rw [Finset.sum_image (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := (Finset.mem_filter.mp hm).2
      have hcast : (m : ℝ) = ((m.toNat - 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m = ((m.toNat - 1 + 1 : ℕ) : ℤ) by omega)
      rw [hcast]
    rw [hbij]
    exact (hsum_pos_summable.sum_le_tsum t fun _ _ => (Real.exp_pos _).le).trans hsum_pos
  have hneg_le : ∑ m ∈ s.filter (fun m : ℤ => m < 0), Real.exp (-c * (m : ℝ) ^ 2) ≤ 1 / c := by
    let t : Finset ℕ := (s.filter (fun m : ℤ => m < 0)).image (fun m : ℤ => (-m).toNat - 1)
    have hbij : ∑ m ∈ s.filter (fun m : ℤ => m < 0), Real.exp (-c * (m : ℝ) ^ 2) =
        ∑ n ∈ t, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [t]
      rw [Finset.sum_image (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := (Finset.mem_filter.mp hm).2
      have hcast : (((-m).toNat - 1 + 1 : ℕ) : ℝ) = -(m : ℝ) := by
        exact_mod_cast (show (((-m).toNat - 1 + 1 : ℕ) : ℤ) = -m by omega)
      rw [hcast, neg_sq]
    rw [hbij]
    exact (hsum_pos_summable.sum_le_tsum t fun _ _ => (Real.exp_pos _).le).trans hsum_pos
  change ∑ m ∈ s, Real.exp (-c * (m : ℝ) ^ 2) ≤ 1 + 2 / c
  have h2c : 1 / c + 1 / c = 2 / c := by ring
  linarith

private lemma shift_sq_ge_quarter_sq {α : ℝ} (m : ℤ) :
    (m : ℝ) ^ 2 / 4 ≤ (((-⌊α + 1 / 2⌋ : ℤ) : ℝ) + (m : ℝ) + α) ^ 2 := by
  let k₀ : ℤ := -⌊α + 1 / 2⌋
  have hr : |((k₀ : ℝ) + α)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (⌊α + 1 / 2⌋ : ℝ) ≤ α + 1 / 2 := Int.floor_le _
    have h2 : α + 1 / 2 < (⌊α + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [k₀, Int.cast_neg]; constructor <;> linarith
  by_cases hm : m = 0
  · subst hm; simp; positivity
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have htri := abs_add_le ((m : ℝ) + ((k₀ : ℝ) + α)) (-((k₀ : ℝ) + α))
    simp only [add_neg_cancel_right, abs_neg] at htri
    have hlow : |(m : ℝ)| / 2 ≤ |(k₀ : ℝ) + (m : ℝ) + α| := by
      rw [show (k₀ : ℝ) + (m : ℝ) + α = (m : ℝ) + ((k₀ : ℝ) + α) by ring]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hlow 2
    rw [div_pow, sq_abs, sq_abs] at hpow; norm_num at hpow; exact hpow

lemma summable_exp_neg_sq_shift_int {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) + α) ^ 2)) := by
  let k₀ : ℤ := -⌊α + 1 / 2⌋
  rw [← (Equiv.addLeft k₀).summable_iff]
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
    (summable_exp_neg_sq_int (show 0 < c / 4 by linarith))
  change Real.exp (-c * (((k₀ + m : ℤ) : ℝ) + α) ^ 2) ≤ Real.exp (-(c / 4) * (m : ℝ) ^ 2)
  apply Real.exp_le_exp.mpr
  push_cast
  have hsq := shift_sq_ge_quarter_sq (α := α) m
  dsimp only [k₀] at *; push_cast at hsq ⊢; nlinarith

lemma exp_neg_quarter_le_tsum_shift_int {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Real.exp (-c / 4) ≤ ∑' k : ℤ, Real.exp (-c * ((k : ℝ) + α) ^ 2) := by
  let k₀ : ℤ := -⌊α + 1 / 2⌋
  have hr : |((k₀ : ℝ) + α)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (⌊α + 1 / 2⌋ : ℝ) ≤ α + 1 / 2 := Int.floor_le _
    have h2 : α + 1 / 2 < (⌊α + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [k₀, Int.cast_neg]; constructor <;> linarith
  have hsq : ((k₀ : ℝ) + α) ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at this; norm_num at this; exact this
  calc Real.exp (-c / 4)
      ≤ Real.exp (-c * ((k₀ : ℝ) + α) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ ∑' k : ℤ, Real.exp (-c * ((k : ℝ) + α) ^ 2) :=
        (summable_exp_neg_sq_shift_int hc α).le_tsum k₀ fun _ _ => (Real.exp_pos _).le

lemma tsum_shift_int_le {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∑' k : ℤ, Real.exp (-c * ((k : ℝ) + α) ^ 2) ≤ 1 + 8 / c := by
  let k₀ : ℤ := -⌊α + 1 / 2⌋
  rw [← (Equiv.addLeft k₀).tsum_eq]
  have hdom : ∑' m : ℤ, Real.exp (-c * (((k₀ + m : ℤ) : ℝ) + α) ^ 2) ≤
      ∑' m : ℤ, Real.exp (-(c / 4) * (m : ℝ) ^ 2) := by
    refine Summable.tsum_le_tsum (fun m => ?_)
      ((Equiv.addLeft k₀).summable_iff.mpr (summable_exp_neg_sq_shift_int hc α))
      (summable_exp_neg_sq_int (show 0 < c / 4 by linarith))
    apply Real.exp_le_exp.mpr
    have hsq := shift_sq_ge_quarter_sq (α := α) m
    dsimp only [k₀] at *; push_cast at hsq ⊢; nlinarith
  have hle := tsum_exp_neg_sq_int_le (show 0 < c / 4 by linarith)
  have heq : 1 + 2 / (c / 4) = 1 + 8 / c := by ring
  change ∑' m : ℤ, Real.exp (-c * (((k₀ + m : ℤ) : ℝ) + α) ^ 2) ≤ 1 + 8 / c
  linarith

/-- Unconditional summability of the finite-`N` `U(N)` 2-sphere partition function. -/
theorem summable_uNSphereTerm {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    Summable (fun h : {h : Fin N → ℤ // StrictAnti h} => uNSphereTerm N A h.1) := by
  have hN1 : 1 ≤ N := by omega
  rw [← (suNToUNEquiv hN1).summable_iff]
  have hcongr : (fun p : SUNDomPart N × ℤ => uNSphereTerm N A (suNToUNEquiv hN1 p).1) =
      fun p => suNMigdalWittenTerm N 0 (A / (N : ℝ)) p.1.val *
        Real.exp (-(A / 2) * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2) :=
    funext fun p => uNSphereTerm_suNToUN hN1 A p
  change Summable (fun p : SUNDomPart N × ℤ => uNSphereTerm N A (suNToUNEquiv hN1 p).1)
  rw [hcongr]
  have hAN : 0 < A / (N : ℝ) := div_pos hA (by positivity)
  have hsuN := summable_suN_migdalWitten hN 0 hAN
  refine (summable_prod_of_nonneg (fun p =>
    mul_nonneg (suNMigdalWittenTerm_nonneg 0 _ p.1.antitone) (Real.exp_pos _).le)).mpr ?_
  refine ⟨fun lam => by
    dsimp only
    exact (summable_exp_neg_sq_shift_int (by linarith) _).mul_left _, ?_⟩
  have htsum_eq : (fun lam : SUNDomPart N =>
      ∑' k : ℤ, suNMigdalWittenTerm N 0 (A / (N : ℝ)) lam.val *
        Real.exp (-(A / 2) * ((k : ℝ) + (∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ)) ^ 2)) =
      fun lam => suNMigdalWittenTerm N 0 (A / (N : ℝ)) lam.val *
        ∑' k : ℤ, Real.exp (-(A / 2) * ((k : ℝ) + (∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ)) ^ 2) :=
    funext fun _ => tsum_mul_left
  change Summable (fun lam : SUNDomPart N =>
      ∑' k : ℤ, suNMigdalWittenTerm N 0 (A / (N : ℝ)) lam.val *
        Real.exp (-(A / 2) * ((k : ℝ) + (∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ)) ^ 2))
  rw [htsum_eq]
  refine Summable.of_nonneg_of_le
    (fun lam => mul_nonneg (suNMigdalWittenTerm_nonneg 0 _ lam.antitone)
      (tsum_nonneg fun _ => (Real.exp_pos _).le))
    (fun lam => mul_le_mul_of_nonneg_left (tsum_shift_int_le (by linarith) _)
      (suNMigdalWittenTerm_nonneg 0 _ lam.antitone))
    (hsuN.mul_right (1 + 8 / (A / 2)))

/-- Exact two-sided comparison between finite-`N` `U(N)` and `SU(N)` 2-sphere partition functions. -/
theorem uNSphereZ_bounds_suN {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    Real.exp (-A / 8) * suNMigdalWittenZ N 0 (A / (N : ℝ)) ≤ uNSphereZ N A ∧
      uNSphereZ N A ≤ (1 + 16 / A) * suNMigdalWittenZ N 0 (A / (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hAN : 0 < A / (N : ℝ) := div_pos hA (by positivity)
  have hsuN := summable_suN_migdalWitten hN 0 hAN
  have hprod : Summable (fun p : SUNDomPart N × ℤ =>
      suNMigdalWittenTerm N 0 (A / (N : ℝ)) p.1.val *
        Real.exp (-(A / 2) * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2)) := by
    have h := (suNToUNEquiv hN1).summable_iff.mpr (summable_uNSphereTerm hN hA)
    exact h.congr fun p => uNSphereTerm_suNToUN hN1 A p
  have hZ_eq : uNSphereZ N A =
      ∑' lam : SUNDomPart N, suNMigdalWittenTerm N 0 (A / (N : ℝ)) lam.val *
        ∑' k : ℤ, Real.exp (-(A / 2) * ((k : ℝ) + (∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ)) ^ 2) := by
    unfold uNSphereZ
    rw [← (suNToUNEquiv hN1).tsum_eq]
    have hterm_eq : (fun p : SUNDomPart N × ℤ => uNSphereTerm N A (suNToUNEquiv hN1 p).1) =
        fun p => suNMigdalWittenTerm N 0 (A / (N : ℝ)) p.1.val *
          Real.exp (-(A / 2) * ((p.2 : ℝ) + (∑ i : Fin N, (p.1.val i : ℝ)) / (N : ℝ)) ^ 2) :=
      funext fun p => uNSphereTerm_suNToUN hN1 A p
    change (∑' p : SUNDomPart N × ℤ, uNSphereTerm N A (suNToUNEquiv hN1 p).1) = _
    rw [hterm_eq, hprod.tsum_prod]
    exact tsum_congr fun lam => by dsimp only; exact tsum_mul_left
  have hsum_mid : Summable (fun lam : SUNDomPart N =>
      suNMigdalWittenTerm N 0 (A / (N : ℝ)) lam.val *
        ∑' k : ℤ, Real.exp (-(A / 2) * ((k : ℝ) + (∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ)) ^ 2)) := by
    have h := (summable_prod_of_nonneg (fun p : SUNDomPart N × ℤ =>
      mul_nonneg (suNMigdalWittenTerm_nonneg 0 _ p.1.antitone) (Real.exp_pos _).le)).mp hprod
    exact h.2.congr fun lam => by dsimp only; exact tsum_mul_left
  rw [hZ_eq]; unfold suNMigdalWittenZ
  constructor
  · rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun lam => ?_) (hsuN.mul_left _) hsum_mid
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (suNMigdalWittenTerm_nonneg 0 _ lam.antitone)
    have h := exp_neg_quarter_le_tsum_shift_int (show 0 < A / 2 by linarith)
      ((∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ))
    rwa [show -(A / 2) / 4 = -A / 8 by ring] at h
  · rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun lam => ?_) hsum_mid (hsuN.mul_left _)
    rw [mul_comm (1 + 16 / A)]
    refine mul_le_mul_of_nonneg_left ?_ (suNMigdalWittenTerm_nonneg 0 _ lam.antitone)
    have h := tsum_shift_int_le (show 0 < A / 2 by linarith)
      ((∑ i : Fin N, (lam.val i : ℝ)) / (N : ℝ))
    rwa [show 1 + 8 / (A / 2) = 1 + 16 / A by ring] at h

theorem uNSphereZ_pos {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) : 0 < uNSphereZ N A := by
  have hAN : 0 < A / (N : ℝ) := div_pos hA (by positivity)
  have h1 := (uNSphereZ_bounds_suN hN hA).1
  have h2 := suNMigdalWittenZ_pos hN 0 hAN
  have h3 : 0 < Real.exp (-A / 8) * suNMigdalWittenZ N 0 (A / (N : ℝ)) :=
    mul_pos (Real.exp_pos _) h2
  linarith

end
end EverythingIsALie.Bridge.YangMills2D
