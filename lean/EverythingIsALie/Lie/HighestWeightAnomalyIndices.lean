/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-! # Table-Free Highest-Weight Anomaly Indices for `SU(N)` and `SU(2)/Sp(2k)`
Standard highest-weight closed-form expressions for `SU(N)` Weyl dimension, quadratic Casimir,
quadratic Dynkin index `T(λ)`, Banks–Georgi / Okubo cubic anomaly `A(λ)`, and `SU(2)/Sp(2k)`
Witten parity.

These definitions formalize the standard closed-form highest-weight expressions with zero
hand-entered representation tables. Connecting these expressions to actual trace-based
representations is proved for all `SU(2)` / `𝔰𝔩₂(ℂ)` spin-`j` irreducibles in
`Lie/SU2SpinRepBridge.lean` and for the six standard building-block representations
(`trivial`, `fund`, `antifund`, `antisym2`, `sym2`, `adjoint`) of `SU(N)` / `𝔰𝔩_N(ℂ)` for all
`N ≥ 3` in `Lie/SUNRepBridge.lean`; arbitrary higher-rank highest weights remain open. -/

namespace EverythingIsALie.Lie.HighestWeightAnomaly
open scoped BigOperators

/-! ### 1. Exact All-`N` `SU(N)` Highest-Weight Definitions -/
def rhoWeight (N : ℕ) (i : Fin N) : ℚ := ((N : ℚ) - 1) / 2 - (i : ℚ)
def shiftedWeight (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : ℚ := (lam i : ℚ) + ((N : ℚ) - 1 - (i : ℚ))
def centeredWeight (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : ℚ :=
  shiftedWeight N lam i - (∑ j : Fin N, shiftedWeight N lam j) / (N : ℚ)
def suPosPairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)
def suWeylDim (N : ℕ) (lam : Fin N → ℕ) : ℚ :=
  (∏ p ∈ suPosPairs N, (shiftedWeight N lam p.1 - shiftedWeight N lam p.2)) /
  (∏ p ∈ suPosPairs N, ((p.2 : ℚ) - (p.1 : ℚ)))
/-- Quadratic Casimir `C₂(λ) = (∑ u_i² - ∑ ρ_i²)/2`, Dynkin index `T(λ)` (`T(fund) = 1/2`),
and Banks–Georgi / Okubo cubic anomaly `A(λ)` (`A(fund) = 1`). -/
def suCasimir (N : ℕ) (lam : Fin N → ℕ) : ℚ :=
  ((∑ i : Fin N, (centeredWeight N lam i) ^ 2) - (∑ i : Fin N, (rhoWeight N i) ^ 2)) / 2
def suDynkinIndex (N : ℕ) (lam : Fin N → ℕ) : ℚ := suWeylDim N lam * suCasimir N lam / ((N : ℚ) ^ 2 - 1)
def suCubicAnomaly (N : ℕ) (lam : Fin N → ℕ) : ℚ :=
  2 * (N : ℚ) * suWeylDim N lam * (∑ i : Fin N, (centeredWeight N lam i) ^ 3) /
  (((N : ℚ) ^ 2 - 1) * ((N : ℚ) ^ 2 - 4))
def conjWeight (N : ℕ) (lam : Fin N → ℕ) : Fin N → ℕ := fun i => lam ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - lam (Fin.rev i)
def singleRowWeight (N k : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then k else 0
def trivialWeight (N : ℕ) : Fin N → ℕ := fun _ => 0
def fundWeight (N : ℕ) : Fin N → ℕ := singleRowWeight N 1
def antifundWeight (N : ℕ) : Fin N → ℕ := conjWeight N (fundWeight N)
def adjointWeight (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then 2 else if i.1 = N - 1 then 0 else 1
def antisym2Weight (N : ℕ) : Fin N → ℕ := fun i => if i.1 < 2 then 1 else 0
def sym2Weight (N : ℕ) : Fin N → ℕ := singleRowWeight N 2
def su2Weight (n : ℕ) : Fin 2 → ℕ := singleRowWeight 2 n

/-! ### 2. Weyl Vector Power Sums & Telescoping Helpers -/

private lemma fin_rev_cast_rat {N : ℕ} (i : Fin N) : ((Fin.rev i : ℕ) : ℚ) = (N : ℚ) - 1 - (i : ℚ) := by
  have hi := i.isLt; have h : (Fin.rev i : ℕ) + i.1 + 1 = N := by simp [Fin.val_rev]; omega
  linarith [show ((Fin.rev i : ℕ) : ℚ) + (i : ℚ) + 1 = (N : ℚ) by exact_mod_cast h]
private lemma rhoWeight_rev (N : ℕ) (i : Fin N) : rhoWeight N (Fin.rev i) = -rhoWeight N i := by
  simp only [rhoWeight, fin_rev_cast_rat]; ring
private lemma sum_rhoWeight (N : ℕ) : ∑ i : Fin N, rhoWeight N i = 0 := by
  have h := (Equiv.sum_comp Fin.revPerm (rhoWeight N)).symm
  simp only [Fin.revPerm_apply, rhoWeight_rev, Finset.sum_neg_distrib] at h; linarith
private lemma sum_rhoWeight_cube (N : ℕ) : ∑ i : Fin N, (rhoWeight N i) ^ 3 = 0 := by
  have h := (Equiv.sum_comp Fin.revPerm (fun i => (rhoWeight N i) ^ 3)).symm
  simp only [Fin.revPerm_apply, show ∀ i : Fin N, (rhoWeight N (Fin.rev i)) ^ 3 = -((rhoWeight N i) ^ 3)
    from fun i => by rw [rhoWeight_rev]; ring, Finset.sum_neg_distrib] at h; linarith
private lemma sum_rhoWeight_sq (N : ℕ) : ∑ i : Fin N, (rhoWeight N i) ^ 2 = (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have he : ∑ i : Fin n, (rhoWeight (n + 1) i.castSucc) ^ 2 =
        (∑ i : Fin n, (rhoWeight n i) ^ 2) + (∑ i : Fin n, rhoWeight n i) + (n : ℚ) / 4 := by
      simp_rw [show ∀ i : Fin n, rhoWeight (n + 1) i.castSucc = rhoWeight n i + 1 / 2 from
        fun i => by simp only [rhoWeight, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring,
        show ∀ x : ℚ, (x + 1 / 2) ^ 2 = x ^ 2 + x + 1 / 4 by intro x; ring,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [he, show rhoWeight (n + 1) (Fin.last n) = -(n : ℚ) / 2 by
      simp only [rhoWeight, Fin.val_last, Nat.cast_add, Nat.cast_one]; ring, ih, sum_rhoWeight]; push_cast; ring
private lemma centeredWeight_eq_rho_add {N : ℕ} (hN : N ≠ 0) (lam : Fin N → ℕ) (i : Fin N) :
    centeredWeight N lam i = rhoWeight N i + ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ)) := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsum : ∑ j : Fin N, shiftedWeight N lam j = (∑ j : Fin N, (lam j : ℚ)) + (N : ℚ) * (((N : ℚ) - 1) / 2) := by
    simp_rw [shiftedWeight, show ∀ j : Fin N, (N : ℚ) - 1 - (j : ℚ) = rhoWeight N j + ((N : ℚ) - 1) / 2
      from fun j => by simp only [rhoWeight]; ring, Finset.sum_add_distrib, sum_rhoWeight,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
  rw [centeredWeight, hsum, shiftedWeight, rhoWeight]; field_simp [hN']; ring
private lemma suCasimir_eq_delta {N : ℕ} (hN : N ≠ 0) (lam : Fin N → ℕ) :
    suCasimir N lam = ((∑ i : Fin N, ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ)) ^ 2) +
       2 * (∑ i : Fin N, rhoWeight N i * ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ)))) / 2 := by
  unfold suCasimir; simp_rw [centeredWeight_eq_rho_add hN, show ∀ x y : ℚ, (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2
    by intro x y; ring, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
private lemma sum_cube_eq_delta {N : ℕ} (hN : N ≠ 0) (lam : Fin N → ℕ) :
    ∑ i : Fin N, (centeredWeight N lam i) ^ 3 =
      3 * (∑ i : Fin N, (rhoWeight N i) ^ 2 * ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ))) +
      3 * (∑ i : Fin N, rhoWeight N i * ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ)) ^ 2) +
      (∑ i : Fin N, ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ)) ^ 3) := by
  simp_rw [centeredWeight_eq_rho_add hN, show ∀ x y : ℚ, (x + y) ^ 3 = x ^ 3 + 3 * (x ^ 2 * y) +
    3 * (x * y ^ 2) + y ^ 3 by intro x y; ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rhoWeight_cube]; ring
private lemma prod_Ico_succ_div (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∏ k ∈ Finset.Ico a b, ((k : ℚ) + 1) / (k : ℚ) = (b : ℚ) / (a : ℚ) := by
  induction b with
  | zero => omega
  | succ m ih => rcases eq_or_lt_of_le hab with rfl | hlt
                 · simp; field_simp
                 · have hm : a ≤ m := Nat.lt_succ_iff.mp hlt; have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                   rw [Finset.prod_Ico_succ_top hm, ih hm]; push_cast; field_simp [hm']
private lemma prod_Ico_add_two_div (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∏ k ∈ Finset.Ico a b, ((k : ℚ) + 2) / (k : ℚ) = (b : ℚ) * ((b : ℚ) + 1) / ((a : ℚ) * ((a : ℚ) + 1)) := by
  induction b with
  | zero => omega
  | succ m ih => rcases eq_or_lt_of_le hab with rfl | hlt
                 · simp; field_simp
                 · have hm : a ≤ m := Nat.lt_succ_iff.mp hlt; have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                   have ha' : (a : ℚ) * ((a : ℚ) + 1) ≠ 0 := by positivity
                   rw [Finset.prod_Ico_succ_top hm, ih hm]; push_cast; field_simp [hm', ha']; ring
private lemma suWeylDim_eq_double_prod (N : ℕ) (lam : Fin N → ℕ) :
    suWeylDim N lam = ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      (shiftedWeight N lam i - shiftedWeight N lam j) / ((j : ℚ) - (i : ℚ)) := by
  unfold suWeylDim suPosPairs
  rw [← Finset.prod_div_distrib, Finset.prod_filter, Fintype.prod_prod_type]; congr 1; ext i; rw [Finset.prod_filter]
private lemma shifted_diff_div {N : ℕ} (lam : Fin N → ℕ) (i j : Fin N) :
    (shiftedWeight N lam i - shiftedWeight N lam j) / ((j : ℚ) - (i : ℚ)) =
      ((lam i : ℚ) - (lam j : ℚ) + ((j : ℚ) - (i : ℚ))) / ((j : ℚ) - (i : ℚ)) := by simp only [shiftedWeight]; ring
private lemma shifted_diff_div_eq_one {N : ℕ} (lam : Fin N → ℕ) {i j : Fin N} (hij : i < j) (heq : lam i = lam j) :
    (shiftedWeight N lam i - shiftedWeight N lam j) / ((j : ℚ) - (i : ℚ)) = 1 := by
  rw [shifted_diff_div, heq, sub_self, zero_add, div_self (sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_gt hij)))]
private lemma prod_filter_Ico {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (a b : ℕ) (hb : b ≤ N) (hp : ∀ j : Fin N, p j ↔ a ≤ j.1 ∧ j.1 < b) (g : ℕ → ℚ) :
    ∏ j ∈ Finset.univ.filter p, g j.1 = ∏ k ∈ Finset.Ico a b, g k :=
  Finset.prod_bij (fun j _ => j.1) (fun j hj => Finset.mem_Ico.mpr ((hp j).mp (Finset.mem_filter.mp hj).2))
    (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).mpr (Finset.mem_Ico.mp hk)⟩, rfl⟩) (fun _ _ => rfl)
private lemma sum_ind_pow {N : ℕ} (S : Finset (Fin N)) (lam : Fin N → ℕ) (c : ℕ)
    (hlam : ∀ i : Fin N, lam i = if i ∈ S then c else 0) (f : Fin N → ℚ) (q : ℚ) (m : ℕ) :
    ∑ i : Fin N, f i * ((lam i : ℚ) - q) ^ m =
      (((c : ℚ) - q) ^ m - (-q) ^ m) * (∑ i ∈ S, f i) + (-q) ^ m * ∑ i : Fin N, f i := by
  have h : ∀ i : Fin N, f i * ((lam i : ℚ) - q) ^ m =
      (if i ∈ S then (((c : ℚ) - q) ^ m - (-q) ^ m) * f i else 0) + (-q) ^ m * f i := fun i => by
    rw [hlam i]; split_ifs
    · ring
    · simp; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
private lemma suCasimir_ind {N : ℕ} (hN : N ≠ 0) (S : Finset (Fin N)) (lam : Fin N → ℕ) (c : ℕ)
    (hlam : ∀ i : Fin N, lam i = if i ∈ S then c else 0) :
    let q : ℚ := (S.card : ℚ) * (c : ℚ) / (N : ℚ)
    suCasimir N lam = ((((c : ℚ) - q) ^ 2 - (-q) ^ 2) * (S.card : ℚ) + (-q) ^ 2 * (N : ℚ) +
      2 * ((c : ℚ) * ∑ i ∈ S, rhoWeight N i)) / 2 := by
  intro q; have h0 := sum_ind_pow S lam c hlam (fun _ => 1) 0 1
  have hsq := sum_ind_pow S lam c hlam (fun _ => 1) q 2; have hlin := sum_ind_pow S lam c hlam (rhoWeight N) q 1
  simp only [one_mul, pow_one, sub_zero, neg_zero, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_rhoWeight, mul_zero] at h0 hsq hlin
  rw [suCasimir_eq_delta hN, show ∑ j : Fin N, (lam j : ℚ) = (S.card : ℚ) * (c : ℚ) by linarith, hsq, hlin]; ring
private lemma sum_cube_ind {N : ℕ} (hN : N ≠ 0) (S : Finset (Fin N)) (lam : Fin N → ℕ) (c : ℕ)
    (hlam : ∀ i : Fin N, lam i = if i ∈ S then c else 0) :
    let q : ℚ := (S.card : ℚ) * (c : ℚ) / (N : ℚ)
    ∑ i : Fin N, (centeredWeight N lam i) ^ 3 =
      3 * ((c : ℚ) * (∑ i ∈ S, (rhoWeight N i) ^ 2) - q * ((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12)) +
      3 * ((((c : ℚ) - q) ^ 2 - (-q) ^ 2) * ∑ i ∈ S, rhoWeight N i) +
      ((((c : ℚ) - q) ^ 3 - (-q) ^ 3) * (S.card : ℚ) + (-q) ^ 3 * (N : ℚ)) := by
  intro q; have h0 := sum_ind_pow S lam c hlam (fun _ => 1) 0 1
  have hs1 := sum_ind_pow S lam c hlam (fun i => (rhoWeight N i) ^ 2) q 1
  have hs2 := sum_ind_pow S lam c hlam (rhoWeight N) q 2; have hs3 := sum_ind_pow S lam c hlam (fun _ => 1) q 3
  simp only [one_mul, pow_one, sub_zero, neg_zero, zero_mul, add_zero, sum_rhoWeight_sq, sum_rhoWeight,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero] at h0 hs1 hs2 hs3
  rw [sum_cube_eq_delta hN, show ∑ j : Fin N, (lam j : ℚ) = (S.card : ℚ) * (c : ℚ) by linarith, hs1, hs2, hs3]; ring

/-! ### 3. Conjugate-Representation Duality (All `N`) -/

theorem conjWeight_antitone {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) : Antitone (conjWeight N lam) :=
  fun _ _ hij => Nat.sub_le_sub_left (hlam (Fin.rev_le_rev.mpr hij)) _
private lemma shiftedWeight_conj {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) (i : Fin N) :
    shiftedWeight N (conjWeight N lam) i =
      (lam ⟨0, Nat.zero_lt_of_lt i.isLt⟩ : ℚ) + ((N : ℚ) - 1) - shiftedWeight N lam (Fin.rev i) := by
  have hle : lam (Fin.rev i) ≤ lam ⟨0, Nat.zero_lt_of_lt i.isLt⟩ :=
    hlam (show (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin N) ≤ Fin.rev i from Nat.zero_le _)
  simp only [shiftedWeight, conjWeight, Nat.cast_sub hle, fin_rev_cast_rat]; ring
private lemma centeredWeight_conj {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) (i : Fin N) :
    centeredWeight N (conjWeight N lam) i = -centeredWeight N lam (Fin.rev i) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt; have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : ∑ j : Fin N, shiftedWeight N (conjWeight N lam) j =
      ∑ j : Fin N, ((lam ⟨0, hN⟩ : ℚ) + ((N : ℚ) - 1) - shiftedWeight N lam (Fin.rev j)) :=
    Finset.sum_congr rfl fun j _ => shiftedWeight_conj hlam j
  have hsum : ∑ j : Fin N, shiftedWeight N (conjWeight N lam) j =
      (N : ℚ) * ((lam ⟨0, hN⟩ : ℚ) + ((N : ℚ) - 1)) - ∑ j : Fin N, shiftedWeight N lam j := by
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ∑ j : Fin N, shiftedWeight N lam (Fin.rev j) = ∑ j : Fin N, shiftedWeight N lam j from
        Equiv.sum_comp Fin.revPerm (shiftedWeight N lam)]
  simp only [centeredWeight, shiftedWeight_conj hlam i, hsum]; field_simp [hN']; ring
theorem suWeylDim_conj {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suWeylDim N (conjWeight N lam) = suWeylDim N lam := by
  unfold suWeylDim; congr 1
  refine Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1))
    (fun p hp => by simp only [suPosPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact Fin.rev_lt_rev.mpr hp)
    (fun _ _ _ _ h => Prod.ext (Fin.rev_injective (congrArg Prod.snd h)) (Fin.rev_injective (congrArg Prod.fst h)))
    (fun p hp => ⟨(Fin.rev p.2, Fin.rev p.1), by
      simp only [suPosPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact Fin.rev_lt_rev.mpr hp, by simp⟩)
    (fun p _ => by rw [shiftedWeight_conj hlam p.1, shiftedWeight_conj hlam p.2]; ring)
theorem suCasimir_conj {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suCasimir N (conjWeight N lam) = suCasimir N lam := by
  unfold suCasimir
  simp_rw [show ∀ i : Fin N, (centeredWeight N (conjWeight N lam) i) ^ 2 = (centeredWeight N lam (Fin.rev i)) ^ 2
    from fun i => by rw [centeredWeight_conj hlam i]; ring]
  rw [show ∑ i : Fin N, (centeredWeight N lam (Fin.rev i)) ^ 2 = ∑ i : Fin N, (centeredWeight N lam i) ^ 2 from
    Equiv.sum_comp Fin.revPerm (fun i => (centeredWeight N lam i) ^ 2)]
theorem suDynkinIndex_conj {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suDynkinIndex N (conjWeight N lam) = suDynkinIndex N lam := by
  simp only [suDynkinIndex, suWeylDim_conj hlam, suCasimir_conj hlam]
theorem suCubicAnomaly_conj {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suCubicAnomaly N (conjWeight N lam) = -suCubicAnomaly N lam := by
  unfold suCubicAnomaly
  simp_rw [show ∀ i : Fin N, (centeredWeight N (conjWeight N lam) i) ^ 3 = -((centeredWeight N lam (Fin.rev i)) ^ 3)
    from fun i => by rw [centeredWeight_conj hlam i]; ring, Finset.sum_neg_distrib]
  rw [show ∑ i : Fin N, (centeredWeight N lam (Fin.rev i)) ^ 3 = ∑ i : Fin N, (centeredWeight N lam i) ^ 3 from
    Equiv.sum_comp Fin.revPerm (fun i => (centeredWeight N lam i) ^ 3), suWeylDim_conj hlam]; ring
theorem suCubicAnomaly_self_conj_eq_zero {N : ℕ} {lam : Fin N → ℕ}
    (hlam : Antitone lam) (hself : conjWeight N lam = lam) : suCubicAnomaly N lam = 0 := by
  have h := suCubicAnomaly_conj hlam; rw [hself] at h; linarith

/-! ### 4. All-`N` Closed-Form Families (Proved From Highest Weights) -/

private lemma su_ne2 {N : ℕ} (hN : 2 ≤ N) : (N : ℚ) ≠ 0 ∧ (N : ℚ) ^ 2 - 1 ≠ 0 :=
  ⟨Nat.cast_ne_zero.mpr (by omega), by nlinarith [show (2 : ℚ) ≤ N by exact_mod_cast hN]⟩
private lemma su_ne3 {N : ℕ} (hN : 3 ≤ N) : (N : ℚ) ≠ 0 ∧ (N : ℚ) ^ 2 - 1 ≠ 0 ∧ (N : ℚ) ^ 2 - 4 ≠ 0 :=
  ⟨Nat.cast_ne_zero.mpr (by omega), by nlinarith [show (3 : ℚ) ≤ N by exact_mod_cast hN],
   by nlinarith [show (3 : ℚ) ≤ N by exact_mod_cast hN]⟩
private lemma suWeylDim_singleRow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    suWeylDim N (singleRowWeight N k) = ∏ j ∈ Finset.Ico 1 N, ((j : ℚ) + (k : ℚ)) / (j : ℚ) := by
  rw [suWeylDim_eq_double_prod, Finset.prod_eq_single (⟨0, hN⟩ : Fin N)]
  · trans ∏ j ∈ Finset.univ.filter (fun j : Fin N => (⟨0, hN⟩ : Fin N) < j), ((j.1 : ℚ) + (k : ℚ)) / (j.1 : ℚ)
    · refine Finset.prod_congr rfl fun j hj => ?_; have hp : 0 < j.1 := (Finset.mem_filter.mp hj).2
      rw [shifted_diff_div]; simp [singleRowWeight, hp.ne']; ring
    · exact prod_filter_Ico _ 1 N le_rfl (fun j => by have := j.isLt; change (0 : ℕ) < j.1 ↔ _; omega)
        (fun m => ((m : ℚ) + (k : ℚ)) / (m : ℚ))
  · intro i _ hi; refine Finset.prod_eq_one fun j hj => shifted_diff_div_eq_one _ (Finset.mem_filter.mp hj).2 ?_
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h); have hj0 : j.1 ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
    simp [singleRowWeight, hi0, hj0]
  · simp
private lemma singleRow_eq_ite {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (i : Fin N) :
    singleRowWeight N k i = if i ∈ ({⟨0, hN⟩} : Finset (Fin N)) then k else 0 := by
  simp only [singleRowWeight, Finset.mem_singleton, Fin.ext_iff]
private lemma suCasimir_singleRow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    suCasimir N (singleRowWeight N k) = (k : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) + (k : ℚ)) / (2 * (N : ℚ)) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [suCasimir_ind (by omega) ({⟨0, hN⟩} : Finset (Fin N)) _ k (singleRow_eq_ite hN k)]
  simp only [Finset.card_singleton, Finset.sum_singleton, rhoWeight, Nat.cast_one, Nat.cast_zero, sub_zero]
  field_simp [hNq]; ring
private lemma sum_cube_singleRow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ i : Fin N, (centeredWeight N (singleRowWeight N k) i) ^ 3 =
      (k : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N : ℚ) + (k : ℚ)) * ((N : ℚ) + 2 * (k : ℚ)) / (2 * (N : ℚ) ^ 2) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_cube_ind (by omega) ({⟨0, hN⟩} : Finset (Fin N)) _ k (singleRow_eq_ite hN k)]
  simp only [Finset.card_singleton, Finset.sum_singleton, rhoWeight, Nat.cast_one, Nat.cast_zero, sub_zero]
  field_simp [hNq]; ring

theorem suWeylDim_trivial (N : ℕ) : suWeylDim N (trivialWeight N) = 1 := by
  rw [suWeylDim_eq_double_prod]; exact Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hj => shifted_diff_div_eq_one _ (Finset.mem_filter.mp hj).2 rfl
theorem suCasimir_trivial (N : ℕ) : suCasimir N (trivialWeight N) = 0 := by
  cases N with | zero => simp [suCasimir] | succ n => simp [suCasimir_eq_delta (Nat.succ_ne_zero n), trivialWeight]
theorem suDynkinIndex_trivial (N : ℕ) : suDynkinIndex N (trivialWeight N) = 0 := by simp [suDynkinIndex, suCasimir_trivial]
theorem suCubicAnomaly_trivial (N : ℕ) : suCubicAnomaly N (trivialWeight N) = 0 := by
  cases N with | zero => simp [suCubicAnomaly] | succ n => simp [suCubicAnomaly, sum_cube_eq_delta (Nat.succ_ne_zero n), trivialWeight]
theorem fundWeight_antitone (N : ℕ) : Antitone (fundWeight N) := fun _ _ hij => by simp only [fundWeight, singleRowWeight]; split_ifs <;> omega
theorem suWeylDim_fund {N : ℕ} (hN : 2 ≤ N) : suWeylDim N (fundWeight N) = N := by
  rw [fundWeight, suWeylDim_singleRow (by omega)]; simpa using prod_Ico_succ_div 1 N (by omega) (by omega)
theorem suCasimir_fund {N : ℕ} (hN : 2 ≤ N) : suCasimir N (fundWeight N) = ((N : ℚ) ^ 2 - 1) / (2 * (N : ℚ)) := by
  rw [fundWeight, suCasimir_singleRow (by omega)]; push_cast; ring
theorem suDynkinIndex_fund {N : ℕ} (hN : 2 ≤ N) : suDynkinIndex N (fundWeight N) = 1 / 2 := by
  have ⟨h1, h2⟩ := su_ne2 hN; rw [suDynkinIndex, suWeylDim_fund hN, suCasimir_fund hN]; field_simp [h1, h2]
theorem suCubicAnomaly_fund {N : ℕ} (hN : 3 ≤ N) : suCubicAnomaly N (fundWeight N) = 1 := by
  have ⟨h1, h2, h3⟩ := su_ne3 hN; rw [suCubicAnomaly, suWeylDim_fund (by omega), fundWeight, sum_cube_singleRow (by omega)]
  push_cast; field_simp [h1, h2, h3]; ring
theorem suWeylDim_antifund {N : ℕ} (hN : 2 ≤ N) : suWeylDim N (antifundWeight N) = N := by rw [antifundWeight, suWeylDim_conj (fundWeight_antitone N), suWeylDim_fund hN]
theorem suDynkinIndex_antifund {N : ℕ} (hN : 2 ≤ N) : suDynkinIndex N (antifundWeight N) = 1 / 2 := by rw [antifundWeight, suDynkinIndex_conj (fundWeight_antitone N), suDynkinIndex_fund hN]
theorem suCubicAnomaly_antifund {N : ℕ} (hN : 3 ≤ N) : suCubicAnomaly N (antifundWeight N) = -1 := by rw [antifundWeight, suCubicAnomaly_conj (fundWeight_antitone N), suCubicAnomaly_fund hN]
theorem suWeylDim_sym2 {N : ℕ} (hN : 2 ≤ N) : suWeylDim N (sym2Weight N) = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
  rw [sym2Weight, suWeylDim_singleRow (by omega)]; push_cast; have h := prod_Ico_add_two_div 1 N (by omega) (by omega); norm_num at h ⊢; exact h
theorem suCasimir_sym2 {N : ℕ} (hN : 2 ≤ N) : suCasimir N (sym2Weight N) = ((N : ℚ) - 1) * ((N : ℚ) + 2) / (N : ℚ) := by
  rw [sym2Weight, suCasimir_singleRow (by omega)]; push_cast; ring
theorem suDynkinIndex_sym2 {N : ℕ} (hN : 2 ≤ N) : suDynkinIndex N (sym2Weight N) = ((N : ℚ) + 2) / 2 := by
  have ⟨h1, h2⟩ := su_ne2 hN; rw [suDynkinIndex, suWeylDim_sym2 hN, suCasimir_sym2 hN]; field_simp [h1, h2]; ring
theorem suCubicAnomaly_sym2 {N : ℕ} (hN : 3 ≤ N) : suCubicAnomaly N (sym2Weight N) = (N : ℚ) + 4 := by
  have ⟨h1, h2, h3⟩ := su_ne3 hN; rw [suCubicAnomaly, suWeylDim_sym2 (by omega), sym2Weight, sum_cube_singleRow (by omega)]
  push_cast; field_simp [h1, h2, h3]; ring
theorem adjointWeight_antitone {N : ℕ} (hN : 2 ≤ N) : Antitone (adjointWeight N) := fun _ _ hij => by simp only [adjointWeight]; split_ifs <;> omega
theorem conjWeight_adjoint {N : ℕ} (hN : 2 ≤ N) : conjWeight N (adjointWeight N) = adjointWeight N := by
  ext i; have hi := i.isLt; simp only [conjWeight, adjointWeight, Fin.val_rev]; split_ifs <;> omega
theorem suCubicAnomaly_adjoint {N : ℕ} (hN : 2 ≤ N) : suCubicAnomaly N (adjointWeight N) = 0 :=
  suCubicAnomaly_self_conj_eq_zero (adjointWeight_antitone hN) (conjWeight_adjoint hN)

theorem suWeylDim_adjoint {N : ℕ} (hN : 2 ≤ N) : suWeylDim N (adjointWeight N) = (N : ℚ) ^ 2 - 1 := by
  rw [suWeylDim_eq_double_prod]
  let i0 : Fin N := ⟨0, by omega⟩; let il : Fin N := ⟨N - 1, by omega⟩
  let g (i j : Fin N) : ℚ := (shiftedWeight N (adjointWeight N) i - shiftedWeight N (adjointWeight N) j) / ((j : ℚ) - (i : ℚ))
  have h0l : i0 < il := Fin.mk_lt_mk.mpr (by omega)
  have hN1 : (N : ℚ) - 1 ≠ 0 := by linarith [show (2 : ℚ) ≤ N by exact_mod_cast hN]
  have hcN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  change ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), g i j = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(ne_of_lt h0l).symm, Finset.mem_univ _⟩)]
  have hfirst : ∏ j ∈ Finset.univ.filter (fun j : Fin N => i0 < j), g i0 j = (N : ℚ) + 1 := by
    rw [← Finset.mul_prod_erase _ _ (by simp [h0l] : il ∈ _), show g i0 il = ((N : ℚ) + 1) / ((N : ℚ) - 1) by
      simp only [g, shifted_diff_div, adjointWeight, i0, il, show N - 1 ≠ 0 by omega, if_pos trivial, hcN1]; norm_num; ring,
      show (Finset.univ.filter (fun j : Fin N => i0 < j)).erase il = Finset.univ.filter (fun j : Fin N => 1 ≤ j.1 ∧ j.1 < N - 1) by
        ext j; have := j.isLt; have h0v : i0.1 = 0 := rfl; have hlv : il.1 = N - 1 := rfl
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.lt_def]; omega]
    trans ((N : ℚ) + 1) / ((N : ℚ) - 1) * ∏ k ∈ Finset.Ico 1 (N - 1), ((k : ℚ) + 1) / (k : ℚ)
    · congr 1; trans ∏ j ∈ Finset.univ.filter (fun j : Fin N => 1 ≤ j.1 ∧ j.1 < N - 1), ((j.1 : ℚ) + 1) / (j.1 : ℚ)
      · refine Finset.prod_congr rfl fun j hj => ?_; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        simp only [g, shifted_diff_div]; simp [adjointWeight, i0, show j.1 ≠ 0 by omega, show j.1 ≠ N - 1 by omega]; ring
      · exact prod_filter_Ico _ 1 (N - 1) (by omega) (fun _ => Iff.rfl) (fun k => ((k : ℚ) + 1) / (k : ℚ))
    · rw [prod_Ico_succ_div 1 (N - 1) (by omega) (by omega), hcN1]; push_cast; field_simp [hN1]
  have hlast : ∏ j ∈ Finset.univ.filter (fun j : Fin N => il < j), g il j = 1 :=
    Finset.prod_eq_one fun j hj => by have : N - 1 < j.1 := (Finset.mem_filter.mp hj).2; omega
  have hrest : ∏ i ∈ (Finset.univ.erase i0).erase il, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), g i j = (N : ℚ) - 1 := by
    rw [show (Finset.univ.erase i0).erase il = Finset.univ.filter (fun i : Fin N => 1 ≤ i.1 ∧ i.1 < N - 1) by
      ext i; have := i.isLt; have h0v : i0.1 = 0 := rfl; have hlv : il.1 = N - 1 := rfl
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff]; omega]
    trans ∏ k ∈ Finset.Ico 1 (N - 1), ((k : ℚ) + 1) / (k : ℚ)
    · trans ∏ i ∈ Finset.univ.filter (fun i : Fin N => 1 ≤ i.1 ∧ i.1 < N - 1), ((N : ℚ) - (i.1 : ℚ)) / ((N : ℚ) - 1 - (i.1 : ℚ))
      · refine Finset.prod_congr rfl fun i hi => ?_; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        rw [Finset.prod_eq_single il]
        · simp only [g, shifted_diff_div]; simp [adjointWeight, il, show i.1 ≠ 0 by omega, show i.1 ≠ N - 1 by omega, show N - 1 ≠ 0 by omega, hcN1]; ring
        · intro j hj hjl; refine shifted_diff_div_eq_one _ (Finset.mem_filter.mp hj).2 ?_
          have hj0 : j.1 ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
          have hjl' : j.1 ≠ N - 1 := fun h => hjl (Fin.ext h)
          simp [adjointWeight, show i.1 ≠ 0 by omega, show i.1 ≠ N - 1 by omega, hj0, hjl']
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr h2⟩) h
      · rw [prod_filter_Ico _ 1 (N - 1) (by omega) (fun _ => Iff.rfl) (fun k => ((N : ℚ) - (k : ℚ)) / ((N : ℚ) - 1 - (k : ℚ)))]
        refine Finset.prod_bij (fun k _ => N - 1 - k) (fun k hk => by simp at hk ⊢; omega) (fun _ h₁ _ h₂ _ => by simp at h₁ h₂; omega)
          (fun k hk => ⟨N - 1 - k, by simp at hk ⊢; omega, by simp at hk; omega⟩) (fun k hk => by
            have := Finset.mem_Ico.mp hk; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)
    · rw [prod_Ico_succ_div 1 (N - 1) (by omega) (by omega), hcN1]; simp
  rw [hfirst, hlast, hrest]; ring
theorem suCasimir_adjoint {N : ℕ} (hN : 2 ≤ N) : suCasimir N (adjointWeight N) = N := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i0 : Fin N := ⟨0, by omega⟩; let il : Fin N := ⟨N - 1, by omega⟩
  have h0l : i0 ≠ il := by simp [i0, il, Fin.ext_iff]; omega
  have hadj : ∀ i : Fin N, (adjointWeight N i : ℚ) - 1 = (if i = i0 then (1 : ℚ) else 0) + (if i = il then (-1 : ℚ) else 0) :=
    fun i => by simp only [adjointWeight, i0, il, Fin.ext_iff]; split_ifs <;> first | omega | norm_num
  have hsum : ∑ j : Fin N, (adjointWeight N j : ℚ) = N := by
    have h := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hadj j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial] at h; linarith
  have hsq : ∑ i : Fin N, ((adjointWeight N i : ℚ) - 1) ^ 2 = 2 := by
    simp_rw [show ∀ i : Fin N, ((adjointWeight N i : ℚ) - 1) ^ 2 = (if i = i0 then (1 : ℚ) else 0) + (if i = il then (1 : ℚ) else 0) from
      fun i => by rw [hadj i]; split_ifs with h1 h2; · exact absurd (h1.symm.trans h2) h0l
                  all_goals ring, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]; norm_num
  have hlin : ∑ i : Fin N, rhoWeight N i * ((adjointWeight N i : ℚ) - 1) = (N : ℚ) - 1 := by
    simp_rw [show ∀ i : Fin N, rhoWeight N i * ((adjointWeight N i : ℚ) - 1) =
      (if i = i0 then rhoWeight N i else 0) + (if i = il then -rhoWeight N i else 0) from fun i => by rw [hadj i]; split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
    simp only [rhoWeight, i0, il, Nat.cast_zero, sub_zero, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  rw [suCasimir_eq_delta (by omega), hsum, div_self hNq, hsq, hlin]; ring
theorem suDynkinIndex_adjoint {N : ℕ} (hN : 2 ≤ N) : suDynkinIndex N (adjointWeight N) = N := by
  have ⟨_, h2⟩ := su_ne2 hN; rw [suDynkinIndex, suWeylDim_adjoint hN, suCasimir_adjoint hN]; field_simp [h2]
theorem suWeylDim_antisym2 {N : ℕ} (hN : 2 ≤ N) : suWeylDim N (antisym2Weight N) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  rw [suWeylDim_eq_double_prod]
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  let g (i j : Fin N) : ℚ := (shiftedWeight N (antisym2Weight N) i - shiftedWeight N (antisym2Weight N) j) / ((j : ℚ) - (i : ℚ))
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h01lt : i0 < i1 := Fin.mk_lt_mk.mpr (by omega)
  change ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), g i j = _
  rw [← Finset.prod_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N)))]
  · rw [Finset.prod_pair h01]
    have hrow0 : ∏ j ∈ Finset.univ.filter (fun j : Fin N => i0 < j), g i0 j = (N : ℚ) / 2 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01lt⟩ : i1 ∈ _),
        show g i0 i1 = 1 from shifted_diff_div_eq_one _ h01lt (by simp [antisym2Weight, i0, i1]), one_mul,
        show (Finset.univ.filter (fun j : Fin N => i0 < j)).erase i1 = Finset.univ.filter (fun j : Fin N => 2 ≤ j.1 ∧ j.1 < N) by
          ext j; have := j.isLt; have h0v : i0.1 = 0 := rfl; have h1v : i1.1 = 1 := rfl
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.lt_def]; omega]
      trans ∏ j ∈ Finset.univ.filter (fun j : Fin N => 2 ≤ j.1 ∧ j.1 < N), ((j.1 : ℚ) + 1) / (j.1 : ℚ)
      · refine Finset.prod_congr rfl fun j hj => ?_; have := (Finset.mem_filter.mp hj).2.1
        simp only [g, shifted_diff_div]; simp [antisym2Weight, i0, show ¬(j.1 < 2) by omega]; ring
      · rw [prod_filter_Ico _ 2 N le_rfl (fun _ => Iff.rfl) (fun k => ((k : ℚ) + 1) / (k : ℚ)), prod_Ico_succ_div 2 N (by omega) hN]; norm_num
    have hrow1 : ∏ j ∈ Finset.univ.filter (fun j : Fin N => i1 < j), g i1 j = (N : ℚ) - 1 := by
      trans ∏ k ∈ Finset.Ico 1 (N - 1), ((k : ℚ) + 1) / (k : ℚ)
      · trans ∏ j ∈ Finset.univ.filter (fun j : Fin N => i1 < j), (j.1 : ℚ) / ((j.1 : ℚ) - 1)
        · refine Finset.prod_congr rfl fun j hj => ?_; have : 1 < j.1 := (Finset.mem_filter.mp hj).2
          simp only [g, shifted_diff_div]; simp [antisym2Weight, i1, show ¬(j.1 < 2) by omega]
        · rw [prod_filter_Ico _ 2 N le_rfl (fun j => by have := j.isLt; change 1 < j.1 ↔ _; omega) (fun k => (k : ℚ) / ((k : ℚ) - 1))]
          refine Finset.prod_bij (fun k _ => k - 1) (fun k hk => by simp at hk ⊢; omega) (fun _ h₁ _ h₂ _ => by simp at h₁ h₂; omega)
            (fun k hk => ⟨k + 1, by simp at hk ⊢; omega, by omega⟩) (fun k hk => by
              have := (Finset.mem_Ico.mp hk).1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring)
      · rw [prod_Ico_succ_div 1 (N - 1) (by omega) (by omega), Nat.cast_sub (by omega)]; simp
    rw [hrow0, hrow1]; ring
  · intro i _ hi; refine Finset.prod_eq_one fun j hj => shifted_diff_div_eq_one _ (Finset.mem_filter.mp hj).2 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, i0, i1, Fin.ext_iff] at hi
    have hj2 : ¬(j.1 < 2) := by have := (Finset.mem_filter.mp hj).2; omega
    simp [antisym2Weight, show ¬(i.1 < 2) by omega, hj2]
private lemma antisym2_eq_ite {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    antisym2Weight N i = if i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) then 1 else 0 := by
  simp only [antisym2Weight, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega
theorem suCasimir_antisym2 {N : ℕ} (hN : 2 ≤ N) : suCasimir N (antisym2Weight N) = ((N : ℚ) - 2) * ((N : ℚ) + 1) / (N : ℚ) := by
  have ⟨h1, _⟩ := su_ne2 hN; have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [suCasimir_ind (by omega) ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) _ 1 (antisym2_eq_ite hN)]
  simp only [Finset.card_pair h01, Finset.sum_pair h01, rhoWeight, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero]
  field_simp [h1]; ring
theorem suDynkinIndex_antisym2 {N : ℕ} (hN : 2 ≤ N) : suDynkinIndex N (antisym2Weight N) = ((N : ℚ) - 2) / 2 := by
  have ⟨h1, h2⟩ := su_ne2 hN; rw [suDynkinIndex, suWeylDim_antisym2 hN, suCasimir_antisym2 hN]; field_simp [h1, h2]; ring
theorem suCubicAnomaly_antisym2 {N : ℕ} (hN : 3 ≤ N) : suCubicAnomaly N (antisym2Weight N) = (N : ℚ) - 4 := by
  have ⟨h1, h2, h3⟩ := su_ne3 hN; have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [suCubicAnomaly, suWeylDim_antisym2 (by omega),
    sum_cube_ind (by omega) ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) _ 1 (antisym2_eq_ite (by omega))]
  simp only [Finset.card_pair h01, Finset.sum_pair h01, rhoWeight, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero]
  field_simp [h1, h2, h3]; ring

/-! ### 5. Direct Physics Corollaries (Zero Lookup Tables) -/
theorem su5_georgi_glashow_anomaly_free :
    suCubicAnomaly 5 (conjWeight 5 (fundWeight 5)) + suCubicAnomaly 5 (antisym2Weight 5) = 0 := by
  rw [suCubicAnomaly_conj (fundWeight_antitone 5), suCubicAnomaly_fund (by omega), suCubicAnomaly_antisym2 (by omega)]; norm_num
theorem su4_antisym2_anomaly_free : suCubicAnomaly 4 (antisym2Weight 4) = 0 := by rw [suCubicAnomaly_antisym2 (by omega)]; norm_num
theorem su3_sym2_anomaly_seven : suCubicAnomaly 3 (sym2Weight 3) = 7 := by rw [suCubicAnomaly_sym2 (by omega)]; norm_num

/-! ### 6. Exact `SU(2)` / `Sp(2k)` Witten Global Anomaly Parity From Highest Weights -/
def su2DynkinIndex (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 12
def su2WittenIndex (n : ℕ) : ℕ := n * (n + 1) * (n + 2) / 6
theorem suWeylDim_su2 (n : ℕ) : suWeylDim 2 (su2Weight n) = (n : ℚ) + 1 := by rw [su2Weight, suWeylDim_singleRow (by omega)]; simp [add_comm]
theorem suCasimir_su2 (n : ℕ) : suCasimir 2 (su2Weight n) = (n : ℚ) * ((n : ℚ) + 2) / 4 := by rw [su2Weight, suCasimir_singleRow (by omega)]; push_cast; ring
theorem suDynkinIndex_su2 (n : ℕ) : suDynkinIndex 2 (su2Weight n) = su2DynkinIndex n := by rw [suDynkinIndex, suWeylDim_su2, suCasimir_su2, su2DynkinIndex]; ring
private lemma six_dvd_mul_three_consec (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  refine Nat.dvd_of_mod_eq_zero ?_; have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
theorem two_mul_su2DynkinIndex (n : ℕ) : 2 * su2DynkinIndex n = (su2WittenIndex n : ℚ) := by
  have hq : (6 : ℚ) * (su2WittenIndex n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) := by exact_mod_cast Nat.mul_div_cancel' (six_dvd_mul_three_consec n)
  rw [su2DynkinIndex]; linarith
/-- Exact Witten global anomaly parity: `2 T(n)` is odd iff `n % 4 = 1` (`dim = n + 1 ≡ 2 mod 4`). -/
theorem su2_witten_parity_iff (n : ℕ) : Odd (su2WittenIndex n) ↔ n % 4 = 1 := by
  have hmod : (6 * su2WittenIndex n) % 4 = (n * (n + 1) * (n + 2)) % 4 := congrArg (· % 4) (Nat.mul_div_cancel' (six_dvd_mul_three_consec n))
  have h4 : (n * (n + 1) * (n + 2)) % 4 = if n % 4 = 1 then 2 else 0 := by
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  rw [h4] at hmod; rw [Nat.odd_iff]
  by_cases h1 : n % 4 = 1
  · rw [if_pos h1] at hmod; simp [h1]; omega
  · rw [if_neg h1] at hmod; simp [h1]; omega
theorem su2_witten_sm_one_gen : Even (3 * su2WittenIndex 1 + su2WittenIndex 1) := by decide
theorem su2_witten_nc_colors_iff (Nc : ℕ) : Even (Nc * su2WittenIndex 1 + su2WittenIndex 1) ↔ Odd Nc := by
  have h1 : su2WittenIndex 1 = 1 := rfl; rw [h1, mul_one, Nat.even_iff, Nat.odd_iff]; omega
theorem su2_witten_even_nc_anomalous {Nc : ℕ} (hNc : Even Nc) : Odd (Nc * su2WittenIndex 1 + su2WittenIndex 1) := by
  have h1 : su2WittenIndex 1 = 1 := rfl; rw [h1, mul_one, Nat.odd_iff]; rw [Nat.even_iff] at hNc; omega
theorem sp2k_fund_witten_index (k : ℕ) : su2WittenIndex 1 + (2 * k - 2) * su2WittenIndex 0 = 1 := by simp [su2WittenIndex]

end EverythingIsALie.Lie.HighestWeightAnomaly
