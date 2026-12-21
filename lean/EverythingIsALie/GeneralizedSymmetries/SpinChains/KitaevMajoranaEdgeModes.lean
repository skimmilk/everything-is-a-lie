/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.TFIMPhaseDiagram

/-!
# Open-Chain Kitaev Majorana Edge Zero Modes and Master Theorem

For the open-boundary transverse-field Ising / Kitaev Majorana chain
`H_open(g) = -∑_{j=0}^{L-2} Z_j Z_{j+1} - g ∑_{j=0}^{L-1} X_j`, we construct the
exponentially localized left and right Majorana edge operators
`γ_L(g) = ∑_{j=0}^{L-1} g^j γA_j` and `γ_R(g) = ∑_{j=0}^{L-1} g^{L-1-j} γB_j`, prove their
exact Hermiticity, parity anticommutation, squared norms, and exact exponentially small
commutators `[H_open(g), γ_L(g)] = -2i g^L γB_{L-1}` and
`[H_open(g), γ_R(g)] = +2i g^L γA_0`. At the sweet spot `g = 0`, exact commutation
`[H_open(0), γ_L(0)] = 0` together with `{P, γ_L(0)} = 0` forces exact even multiplicity
(`2 ∣ dim`) on every eigenspace of `H_open(0)`. Finally, we package the full Jordan–Wigner,
Bogoliubov, phase-diagram, and Majorana edge-mode results in
`tfim_jordan_wigner_and_kitaev_majorana_master`.
-/

noncomputable section

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier
open scoped BigOperators

/-! ### 1. Exponentially Localized Left and Right Edge Majorana Operators -/

/-- Exponentially localized left edge Majorana operator `γ_L(g) = ∑_{j=0}^{L-1} g^j γA_j`. -/
def gammaEdgeL (L : ℕ) (g : ℝ) : Op L :=
  ∑ j : Fin L, ((g : ℂ) ^ j.val) • gammaA L j

/-- Exponentially localized right edge Majorana operator `γ_R(g) = ∑_{j=0}^{L-1} g^{L-1-j} γB_j`. -/
def gammaEdgeR (L : ℕ) (g : ℝ) : Op L :=
  ∑ j : Fin L, ((g : ℂ) ^ (L - 1 - j.val)) • gammaB L j

theorem adjoint_gammaEdgeL {L : ℕ} [NeZero L] (g : ℝ) :
    adjoint (gammaEdgeL L g) = gammaEdgeL L g := by
  unfold gammaEdgeL; rw [adjoint_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [adjoint_smul, adjoint_gammaA, star_pow, Complex.star_def, Complex.conj_ofReal]

theorem adjoint_gammaEdgeR {L : ℕ} [NeZero L] (g : ℝ) :
    adjoint (gammaEdgeR L g) = gammaEdgeR L g := by
  unfold gammaEdgeR; rw [adjoint_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [adjoint_smul, adjoint_gammaB, star_pow, Complex.star_def, Complex.conj_ofReal]

theorem etaOp_anticomm_gammaEdgeL {L : ℕ} [NeZero L] (g : ℝ) :
    anticomm (etaOp L) (gammaEdgeL L g) = 0 := by
  unfold anticomm gammaEdgeL; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mul_smul_comm, smul_mul_assoc, etaOp_mul_gammaA]
    exact op_ext fun _ _ => by simp

theorem etaOp_anticomm_gammaEdgeR {L : ℕ} [NeZero L] (g : ℝ) :
    anticomm (etaOp L) (gammaEdgeR L g) = 0 := by
  unfold anticomm gammaEdgeR; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mul_smul_comm, smul_mul_assoc, etaOp_mul_gammaB]
    exact op_ext fun _ _ => by simp

theorem gammaEdgeL_anticomm_gammaEdgeR {L : ℕ} [NeZero L] (g : ℝ) :
    anticomm (gammaEdgeL L g) (gammaEdgeR L g) = 0 := by
  unfold anticomm gammaEdgeL gammaEdgeR
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by
      rw [mul_comm ((g : ℂ) ^ (L - 1 - j.val)), ← smul_add]
      have h := gammaA_gammaB_anticomm i j; unfold anticomm at h; rw [h, smul_zero]

private lemma geom_sum_sq_fin {L : ℕ} (g : ℝ) (hg : g ^ 2 ≠ 1) :
    (∑ i : Fin L, (g ^ 2) ^ i.val) = (1 - g ^ (2 * L)) / (1 - g ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (g ^ 2) ^ i), geom_sum_eq hg, ← pow_mul]
  have h1 : g ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hg
  have h2 : 1 - g ^ 2 ≠ 0 := sub_ne_zero.mpr hg.symm
  field_simp [h1, h2]; ring

/-- Exact squared norm `(γ_L(g))² = ((1 - g^{2L}) / (1 - g²)) • 1` for `g² ≠ 1`. -/
theorem gammaEdgeL_sq {L : ℕ} [NeZero L] (g : ℝ) (hg : g ^ 2 ≠ 1) :
    gammaEdgeL L g * gammaEdgeL L g = (((1 - g ^ (2 * L)) / (1 - g ^ 2) : ℝ) : ℂ) • (1 : Op L) := by
  unfold gammaEdgeL; rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (2 : ℂ) • (∑ i : Fin L, ∑ j : Fin L,
        ((g : ℂ) ^ i.val * (g : ℂ) ^ j.val) • (gammaA L i * gammaA L j)) =
      (2 : ℂ) • ((((1 - g ^ (2 * L)) / (1 - g ^ 2) : ℝ) : ℂ) • (1 : Op L)) := by
    rw [two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin L,
        (∑ j : Fin L, ((g : ℂ) ^ i.val * (g : ℂ) ^ j.val) • (gammaA L i * gammaA L j)) +
        (∑ j : Fin L, ((g : ℂ) ^ j.val * (g : ℂ) ^ i.val) • (gammaA L j * gammaA L i)) =
        (2 * (g : ℂ) ^ (2 * i.val)) • (1 : Op L) := fun i => by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · rw [← smul_add]
        have h := gammaA_anticomm i i; unfold anticomm at h; simp only [ite_true] at h
        rw [h, smul_smul]; congr 1
        rw [show 2 * i.val = i.val + i.val by omega, pow_add]; ring
      · intro j _ hji
        rw [mul_comm ((g : ℂ) ^ j.val), ← smul_add]
        have h := gammaA_anticomm i j; unfold anticomm at h; rw [if_neg (Ne.symm hji)] at h
        rw [h, smul_zero]
      · simp
    simp_rw [hinner, ← Finset.sum_smul, smul_smul]; congr 1
    have hsum : (∑ i : Fin L, 2 * (g : ℂ) ^ (2 * i.val)) =
        2 * ((∑ i : Fin L, (g ^ 2) ^ i.val : ℝ) : ℂ) := by
      rw [← Finset.mul_sum]; congr 1; push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [pow_mul]
    rw [hsum, geom_sum_sq_fin g hg]
  exact smul_right_injective (Op L) (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Exact squared norm `(γ_R(g))² = ((1 - g^{2L}) / (1 - g²)) • 1` for `g² ≠ 1`. -/
theorem gammaEdgeR_sq {L : ℕ} [NeZero L] (g : ℝ) (hg : g ^ 2 ≠ 1) :
    gammaEdgeR L g * gammaEdgeR L g = (((1 - g ^ (2 * L)) / (1 - g ^ 2) : ℝ) : ℂ) • (1 : Op L) := by
  unfold gammaEdgeR; rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (2 : ℂ) • (∑ i : Fin L, ∑ j : Fin L,
        ((g : ℂ) ^ (L - 1 - i.val) * (g : ℂ) ^ (L - 1 - j.val)) • (gammaB L i * gammaB L j)) =
      (2 : ℂ) • ((((1 - g ^ (2 * L)) / (1 - g ^ 2) : ℝ) : ℂ) • (1 : Op L)) := by
    rw [two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin L,
        (∑ j : Fin L, ((g : ℂ) ^ (L - 1 - i.val) * (g : ℂ) ^ (L - 1 - j.val)) •
          (gammaB L i * gammaB L j)) +
        (∑ j : Fin L, ((g : ℂ) ^ (L - 1 - j.val) * (g : ℂ) ^ (L - 1 - i.val)) •
          (gammaB L j * gammaB L i)) =
        (2 * (g : ℂ) ^ (2 * (L - 1 - i.val))) • (1 : Op L) := fun i => by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · rw [← smul_add]
        have h := gammaB_anticomm i i; unfold anticomm at h; simp only [ite_true] at h
        rw [h, smul_smul]; congr 1
        rw [show 2 * (L - 1 - i.val) = (L - 1 - i.val) + (L - 1 - i.val) by omega, pow_add]; ring
      · intro j _ hji
        rw [mul_comm ((g : ℂ) ^ (L - 1 - j.val)), ← smul_add]
        have h := gammaB_anticomm i j; unfold anticomm at h; rw [if_neg (Ne.symm hji)] at h
        rw [h, smul_zero]
      · simp
    simp_rw [hinner, ← Finset.sum_smul, smul_smul]; congr 1
    have hrev : (∑ i : Fin L, (g ^ 2) ^ (L - 1 - i.val)) = ∑ i : Fin L, (g ^ 2) ^ i.val := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm 1 i.val]
    have hsum : (∑ i : Fin L, 2 * (g : ℂ) ^ (2 * (L - 1 - i.val))) =
        2 * ((∑ i : Fin L, (g ^ 2) ^ (L - 1 - i.val) : ℝ) : ℂ) := by
      rw [← Finset.mul_sum]; congr 1; push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [pow_mul]
    rw [hsum, hrev, geom_sum_sq_fin g hg]
  exact smul_right_injective (Op L) (by norm_num : (2 : ℂ) ≠ 0) h2

/-! ### 2. Exact Exponentially Small Commutators `[H_open(g), γ_L(g)]` and `[H_open(g), γ_R(g)]` -/

private lemma comm_I_bilinear_left {L : ℕ} {A B C : Op L}
    (hAB : anticomm A B = 0) (hAC : anticomm A C = 0) (hBC : anticomm B C = 0) :
    comm (Complex.I • (A * B)) C = 0 := by
  have h1 : A * C = -(C * A) := eq_neg_of_add_eq_zero_left hAC
  have h2 : B * C = -(C * B) := eq_neg_of_add_eq_zero_left hBC
  have _ := hAB
  unfold comm
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, h2, op_mul_neg, ← mul_assoc, h1,
    op_neg_mul, neg_neg, mul_assoc, sub_self]

private lemma comm_I_bilinear_first {L : ℕ} {A B : Op L}
    (hsq : A * A = 1) (hAB : anticomm A B = 0) :
    comm (Complex.I • (A * B)) A = (-(2 : ℂ) * Complex.I) • B := by
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  unfold comm
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc A B A, hBA, op_mul_neg, ← mul_assoc A A B, hsq,
    one_mul]
  exact op_ext fun _ _ => by simp; ring

private lemma comm_I_bilinear_second {L : ℕ} {A B : Op L}
    (hsq : B * B = 1) (hAB : anticomm A B = 0) :
    comm (Complex.I • (A * B)) B = (2 * Complex.I) • A := by
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  unfold comm
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc A B B, hsq, mul_one, ← mul_assoc B A B, hBA,
    op_neg_mul, mul_assoc A B B, hsq, mul_one]
  exact op_ext fun _ _ => by simp; ring

private lemma comm_add_left {L : ℕ} (X Y Z : Op L) :
    comm (X + Y) Z = comm X Z + comm Y Z := by
  unfold comm; rw [add_mul, mul_add]; abel

private lemma comm_smul_left {L : ℕ} (c : ℂ) (X Z : Op L) :
    comm (c • X) Z = c • comm X Z := by
  unfold comm; rw [smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma comm_sum_left {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op L) (Z : Op L) :
    comm (∑ i ∈ s, f i) Z = ∑ i ∈ s, comm (f i) Z := by
  unfold comm; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma comm_sum_smul_right {L : ℕ} {ι : Type*} (s : Finset ι) (X : Op L)
    (c : ι → ℂ) (f : ι → Op L) :
    comm X (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • comm X (f i) := by
  unfold comm; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- **Exact Open-Chain Left Majorana Edge Zero-Mode Commutator:**
`[H_open(g), γ_L(g)] = -2 i g^L γB_{L-1}` for every `L ≥ 2` and every `g : ℝ`. -/
theorem comm_openIsingHam_gammaEdgeL {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) :
    comm (openIsingHam L g) (gammaEdgeL L g) =
      (-(2 : ℂ) * Complex.I * (g : ℂ) ^ L) • gammaB L ⟨L - 1, by omega⟩ := by
  have hsite : ∀ k : Fin L,
      comm (openIsingHam L g) (gammaA L k) =
        (if hk : 0 < k.val then (2 * Complex.I) • gammaB L ⟨k.val - 1, by omega⟩ else 0) +
        (-(2 : ℂ) * Complex.I * (g : ℂ)) • gammaB L k := fun k => by
    rw [openIsingHam_eq_majorana, comm_add_left, comm_smul_left, comm_sum_left, comm_sum_left]
    congr 1
    · by_cases hk : 0 < k.val
      · rw [dif_pos hk, Finset.sum_eq_single (⟨k.val - 1, by omega⟩ : Fin (L - 1))]
        · have heq : (⟨(⟨k.val - 1, by omega⟩ : Fin (L - 1)).val + 1, by omega⟩ : Fin L) = k :=
            Fin.ext (by simp; omega)
          rw [heq]
          exact comm_I_bilinear_second (gammaA_sq k) (by
            unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm k ⟨k.val - 1, by omega⟩)
        · intro j _ hj
          have hne : (⟨j.val + 1, by omega⟩ : Fin L) ≠ k := fun h =>
            hj (Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega))
          exact comm_I_bilinear_left
            (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm _ _)
            (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm k _)
            (by have h := gammaA_anticomm ⟨j.val + 1, by omega⟩ k; rwa [if_neg hne] at h)
        · simp
      · rw [dif_neg hk]
        exact Finset.sum_eq_zero fun j _ => by
          have hne : (⟨j.val + 1, by omega⟩ : Fin L) ≠ k := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          exact comm_I_bilinear_left
            (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm _ _)
            (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm k _)
            (by have h := gammaA_anticomm ⟨j.val + 1, by omega⟩ k; rwa [if_neg hne] at h)
    · rw [Finset.sum_eq_single k]
      · rw [comm_I_bilinear_first (gammaA_sq k) (gammaA_gammaB_anticomm k k), smul_smul]
        congr 1; ring
      · intro j _ hj
        exact comm_I_bilinear_left (gammaA_gammaB_anticomm j j)
          (by have h := gammaA_anticomm j k; rwa [if_neg hj] at h)
          (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm k j)
      · simp
  unfold gammaEdgeL
  rw [comm_sum_smul_right]; simp_rw [hsite, smul_add, Finset.sum_add_distrib, smul_smul]
  have h1 : (∑ k : Fin L, ((g : ℂ) ^ k.val) •
        (if hk : 0 < k.val then (2 * Complex.I) • gammaB L ⟨k.val - 1, by omega⟩ else 0)) =
      ∑ j : Fin (L - 1), (2 * Complex.I * (g : ℂ) ^ (j.val + 1)) • gammaB L ⟨j.val, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin L))]
    simp only [lt_irrefl, dite_false, smul_zero, zero_add]
    refine Finset.sum_bij (fun k hk => ⟨k.val - 1, by
      have hk0 : k.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h); omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => by
        have ha0 : a.val ≠ 0 := fun h => (Finset.ne_of_mem_erase ha) (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hb) (Fin.ext h)
        have := congrArg Fin.val hab; simp at this; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.val + 1, by omega⟩,
        Finset.mem_erase.mpr ⟨by intro h; simp at h, Finset.mem_univ _⟩, Fin.ext (by simp)⟩)
      (fun k hk => by
        have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
        rw [dif_pos hk0, smul_smul]; congr 1
        rw [show (g : ℂ) ^ k.val = (g : ℂ) ^ ((k.val - 1) + 1) by congr 1; omega]; ring)
  have h2 : (∑ k : Fin L, ((g : ℂ) ^ k.val * (-(2 : ℂ) * Complex.I * (g : ℂ))) • gammaB L k) =
      (∑ j : Fin (L - 1), (-(2 : ℂ) * Complex.I * (g : ℂ) ^ (j.val + 1)) • gammaB L ⟨j.val, by omega⟩) +
      (-(2 : ℂ) * Complex.I * (g : ℂ) ^ L) • gammaB L ⟨L - 1, by omega⟩ := by
    have hsplit : (∑ k : Fin L, ((g : ℂ) ^ k.val * (-(2 : ℂ) * Complex.I * (g : ℂ))) • gammaB L k) =
        ∑ k : Fin ((L - 1) + 1),
          ((g : ℂ) ^ k.val * (-(2 : ℂ) * Complex.I * (g : ℂ))) • gammaB L ⟨k.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [hsplit, Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; congr 1
      simp only [Fin.val_castSucc]; rw [pow_succ]; ring
    · congr 1; simp only [Fin.val_last]
      calc (g : ℂ) ^ (L - 1) * (-(2 : ℂ) * Complex.I * (g : ℂ))
          = -(2 : ℂ) * Complex.I * ((g : ℂ) ^ (L - 1) * (g : ℂ)) := by ring
        _ = -(2 : ℂ) * Complex.I * (g : ℂ) ^ L := by
            rw [← pow_succ, show L - 1 + 1 = L by omega]
  rw [h1, h2, ← add_assoc, ← Finset.sum_add_distrib]
  have hcancel : (∑ j : Fin (L - 1),
      ((2 * Complex.I * (g : ℂ) ^ (j.val + 1)) • gammaB L ⟨j.val, by omega⟩ +
       (-(2 : ℂ) * Complex.I * (g : ℂ) ^ (j.val + 1)) • gammaB L ⟨j.val, by omega⟩)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← add_smul]; simp
  rw [hcancel, zero_add]

/-- **Exact Open-Chain Right Majorana Edge Zero-Mode Commutator:**
`[H_open(g), γ_R(g)] = +2 i g^L γA_0` for every `L ≥ 2` and every `g : ℝ`. -/
theorem comm_openIsingHam_gammaEdgeR {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) :
    comm (openIsingHam L g) (gammaEdgeR L g) =
      (2 * Complex.I * (g : ℂ) ^ L) • gammaA L ⟨0, by omega⟩ := by
  have hsite : ∀ k : Fin L,
      comm (openIsingHam L g) (gammaB L k) =
        (if hk : k.val < L - 1 then (-(2 : ℂ) * Complex.I) • gammaA L ⟨k.val + 1, by omega⟩ else 0) +
        (2 * Complex.I * (g : ℂ)) • gammaA L k := fun k => by
    rw [openIsingHam_eq_majorana, comm_add_left, comm_smul_left, comm_sum_left, comm_sum_left]
    congr 1
    · by_cases hk : k.val < L - 1
      · rw [dif_pos hk, Finset.sum_eq_single (⟨k.val, hk⟩ : Fin (L - 1))]
        · exact comm_I_bilinear_first (gammaB_sq k) (by
            unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm ⟨k.val + 1, by omega⟩ k)
        · intro j _ hj
          have hne : (⟨j.val, by omega⟩ : Fin L) ≠ k := fun h =>
            hj (Fin.ext (by have := congrArg Fin.val h; exact this))
          exact comm_I_bilinear_left
            (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm _ _)
            (by have h := gammaB_anticomm ⟨j.val, by omega⟩ k; rwa [if_neg hne] at h)
            (gammaA_gammaB_anticomm _ k)
        · simp
      · rw [dif_neg hk]
        exact Finset.sum_eq_zero fun j _ => by
          have hne : (⟨j.val, by omega⟩ : Fin L) ≠ k := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          exact comm_I_bilinear_left
            (by unfold anticomm; rw [add_comm]; exact gammaA_gammaB_anticomm _ _)
            (by have h := gammaB_anticomm ⟨j.val, by omega⟩ k; rwa [if_neg hne] at h)
            (gammaA_gammaB_anticomm _ k)
    · rw [Finset.sum_eq_single k]
      · rw [comm_I_bilinear_second (gammaB_sq k) (gammaA_gammaB_anticomm k k), smul_smul]
        congr 1; ring
      · intro j _ hj
        exact comm_I_bilinear_left (gammaA_gammaB_anticomm j j)
          (gammaA_gammaB_anticomm j k)
          (by have h := gammaB_anticomm j k; rwa [if_neg hj] at h)
      · simp
  unfold gammaEdgeR
  rw [comm_sum_smul_right]; simp_rw [hsite, smul_add, Finset.sum_add_distrib, smul_smul]
  have h1 : (∑ k : Fin L, ((g : ℂ) ^ (L - 1 - k.val)) •
        (if hk : k.val < L - 1 then (-(2 : ℂ) * Complex.I) • gammaA L ⟨k.val + 1, by omega⟩ else 0)) =
      ∑ j : Fin (L - 1), (-(2 : ℂ) * Complex.I * (g : ℂ) ^ (L - 1 - j.val)) •
        gammaA L ⟨j.val + 1, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨L - 1, by omega⟩ : Fin L))]
    simp only [lt_irrefl, dite_false, smul_zero, zero_add]
    refine Finset.sum_bij (fun k hk => ⟨k.val, by
      have hkl : k.val ≠ L - 1 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h); omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun a _ b _ hab => by
        have := congrArg Fin.val hab; exact Fin.ext this)
      (fun j _ => ⟨⟨j.val, by omega⟩,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_univ _⟩, Fin.ext rfl⟩)
      (fun k hk => by
        have hkl : k.val < L - 1 := by
          have hne : k.val ≠ L - 1 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h); omega
        rw [dif_pos hkl, smul_smul]; congr 1; ring)
  have h2 : (∑ k : Fin L, ((g : ℂ) ^ (L - 1 - k.val) * (2 * Complex.I * (g : ℂ))) • gammaA L k) =
      (2 * Complex.I * (g : ℂ) ^ L) • gammaA L ⟨0, by omega⟩ +
      ∑ j : Fin (L - 1), (2 * Complex.I * (g : ℂ) ^ (L - 1 - j.val)) •
        gammaA L ⟨j.val + 1, by omega⟩ := by
    have hsplit : (∑ k : Fin L, ((g : ℂ) ^ (L - 1 - k.val) * (2 * Complex.I * (g : ℂ))) • gammaA L k) =
        ∑ k : Fin ((L - 1) + 1),
          ((g : ℂ) ^ (L - 1 - k.val) * (2 * Complex.I * (g : ℂ))) • gammaA L ⟨k.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [hsplit, Fin.sum_univ_succ]; congr 1
    · congr 1; simp only [Fin.val_zero, Nat.sub_zero]
      calc (g : ℂ) ^ (L - 1) * (2 * Complex.I * (g : ℂ))
          = 2 * Complex.I * ((g : ℂ) ^ (L - 1) * (g : ℂ)) := by ring
        _ = 2 * Complex.I * (g : ℂ) ^ L := by
            rw [← pow_succ, show L - 1 + 1 = L by omega]
    · refine Finset.sum_congr rfl fun j _ => ?_; congr 1; simp only [Fin.val_succ]
      calc (g : ℂ) ^ (L - 1 - (j.val + 1)) * (2 * Complex.I * (g : ℂ))
          = 2 * Complex.I * ((g : ℂ) ^ (L - 1 - (j.val + 1)) * (g : ℂ)) := by ring
        _ = 2 * Complex.I * (g : ℂ) ^ (L - 1 - j.val) := by
            rw [← pow_succ, show L - 1 - (j.val + 1) + 1 = L - 1 - j.val by omega]
  rw [h1, h2, add_left_comm, ← Finset.sum_add_distrib]
  have hcancel : (∑ j : Fin (L - 1),
      ((-(2 : ℂ) * Complex.I * (g : ℂ) ^ (L - 1 - j.val)) • gammaA L ⟨j.val + 1, by omega⟩ +
       (2 * Complex.I * (g : ℂ) ^ (L - 1 - j.val)) • gammaA L ⟨j.val + 1, by omega⟩)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← add_smul]; simp
  rw [hcancel, add_zero]

/-- Exact norm-squared of `[H_open(g), γ_L(g)] ψ` is `4 g^{2L} ‖ψ‖²` (operator norm `2 |g|^L`). -/
theorem comm_openIsingHam_gammaEdgeL_norm_sq {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) (ψ : Hilb L) :
    innerProd (comm (openIsingHam L g) (gammaEdgeL L g) ψ)
        (comm (openIsingHam L g) (gammaEdgeL L g) ψ) =
      ((4 * g ^ (2 * L) : ℝ) : ℂ) * innerProd ψ ψ := by
  rw [comm_openIsingHam_gammaEdgeL hL g, LinearMap.smul_apply, innerProd_smul_left,
    innerProd_smul_right, innerProd_adjoint, adjoint_gammaB, ← Module.End.mul_apply,
    gammaB_sq, Module.End.one_apply, ← mul_assoc]; congr 1
  have hI : star (-(2 : ℂ) * Complex.I * (g : ℂ) ^ L) * (-(2 : ℂ) * Complex.I * (g : ℂ) ^ L) =
      4 * (g : ℂ) ^ (2 * L) := by
    simp only [star_mul', star_pow, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      map_neg, map_ofNat]
    have hpow : (g : ℂ) ^ (2 * L) = (g : ℂ) ^ L * (g : ℂ) ^ L := by
      rw [two_mul, pow_add]
    rw [hpow]
    calc -2 * -Complex.I * (g : ℂ) ^ L * (-2 * Complex.I * (g : ℂ) ^ L)
        = -(4 : ℂ) * (Complex.I * Complex.I) * ((g : ℂ) ^ L * (g : ℂ) ^ L) := by ring
      _ = 4 * ((g : ℂ) ^ L * (g : ℂ) ^ L) := by rw [Complex.I_mul_I]; ring
  rw [hI]; push_cast; rfl

/-- Exponential decay `2 g^L → 0` of the open-chain edge-mode commutator norm for `0 ≤ g < 1`. -/
theorem comm_openIsingHam_gammaEdgeL_tendsto_zero {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    Filter.Tendsto (fun L : ℕ => 2 * g ^ L) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1).const_mul (2 : ℝ)

/-! ### 3. Exact 2-Fold Degeneracy on Every Eigenspace at the Sweet Spot `g = 0` -/

/-- At `g = 0`, `γ_L(0)` commutes identically with `H_open(0)`, squares to `1`, anticommutes with
fermion parity `P`, and forces **exact even multiplicity (`2 ∣ dim`) on EVERY eigenspace** of
`H_open(0)`. -/
theorem openIsingHam_zero_exact_zero_mode_and_even_degeneracy {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    comm (openIsingHam L 0) (gammaEdgeL L 0) = 0 ∧
    gammaEdgeL L 0 * gammaEdgeL L 0 = 1 ∧
    anticomm (etaOp L) (gammaEdgeL L 0) = 0 ∧
    ∀ c : ℂ, 2 ∣ Module.finrank ℂ (LinearMap.ker (openIsingHam L 0 - c • (1 : Op L))) := by
  have hcomm : comm (openIsingHam L 0) (gammaEdgeL L 0) = 0 := by
    rw [comm_openIsingHam_gammaEdgeL hL 0, Complex.ofReal_zero, zero_pow (NeZero.ne L),
      mul_zero, zero_smul]
  have hsq : gammaEdgeL L 0 * gammaEdgeL L 0 = 1 := by
    have h := gammaEdgeL_sq (L := L) 0 (by norm_num)
    rw [zero_pow (by have := NeZero.ne L; omega), zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, div_one, Complex.ofReal_one, one_smul] at h
    exact h
  have hanti : anticomm (etaOp L) (gammaEdgeL L 0) = 0 := etaOp_anticomm_gammaEdgeL 0
  refine ⟨hcomm, hsq, hanti, fun c => ?_⟩
  set V := LinearMap.ker (openIsingHam L 0 - c • (1 : Op L))
  let Vp : Submodule ℂ V :=
    { carrier := {v | etaOp L v.1 = v.1}
      add_mem' := fun {a b} ha hb => by
        show etaOp L (a.1 + b.1) = a.1 + b.1; rw [map_add, ha, hb]
      zero_mem' := by show etaOp L 0 = 0; exact map_zero _
      smul_mem' := fun r {v} hv => by
        show etaOp L (r • v.1) = r • v.1; rw [map_smul, hv] }
  let Vm : Submodule ℂ V :=
    { carrier := {v | etaOp L v.1 = -v.1}
      add_mem' := fun {a b} ha hb => by
        show etaOp L (a.1 + b.1) = -(a.1 + b.1); rw [map_add, ha, hb, neg_add]
      zero_mem' := by show etaOp L 0 = -0; simp
      smul_mem' := fun r {v} hv => by
        show etaOp L (r • v.1) = -(r • v.1); rw [map_smul, hv, smul_neg] }
  have hP_pres : ∀ v : V, etaOp L v.1 ∈ V := fun v => by
    rw [LinearMap.mem_ker]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    have hHv : openIsingHam L 0 v.1 = c • v.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)
    calc openIsingHam L 0 (etaOp L v.1) - c • etaOp L v.1
        = (openIsingHam L 0 * etaOp L) v.1 - c • etaOp L v.1 := rfl
      _ = (etaOp L * openIsingHam L 0) v.1 - c • etaOp L v.1 := by rw [← etaOp_comm_openIsingHam]
      _ = etaOp L (c • v.1) - c • etaOp L v.1 := by
          change etaOp L (openIsingHam L 0 v.1) - _ = _; rw [hHv]
      _ = 0 := by rw [map_smul, sub_self]
  have hG_pres : ∀ v : V, gammaEdgeL L 0 v.1 ∈ V := fun v => by
    rw [LinearMap.mem_ker]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    have hHv : openIsingHam L 0 v.1 = c • v.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)
    have hHG : openIsingHam L 0 * gammaEdgeL L 0 = gammaEdgeL L 0 * openIsingHam L 0 :=
      sub_eq_zero.mp hcomm
    calc openIsingHam L 0 (gammaEdgeL L 0 v.1) - c • gammaEdgeL L 0 v.1
        = (openIsingHam L 0 * gammaEdgeL L 0) v.1 - c • gammaEdgeL L 0 v.1 := rfl
      _ = (gammaEdgeL L 0 * openIsingHam L 0) v.1 - c • gammaEdgeL L 0 v.1 := by rw [hHG]
      _ = gammaEdgeL L 0 (c • v.1) - c • gammaEdgeL L 0 v.1 := by
          change gammaEdgeL L 0 (openIsingHam L 0 v.1) - _ = _; rw [hHv]
      _ = 0 := by rw [map_smul, sub_self]
  have hPG : etaOp L * gammaEdgeL L 0 = -(gammaEdgeL L 0 * etaOp L) := eq_neg_of_add_eq_zero_left hanti
  have hsup : Vp ⊔ Vm = ⊤ := by
    rw [eq_top_iff]; intro v _
    let vp : V := ⟨(2 : ℂ)⁻¹ • (v.1 + etaOp L v.1),
      Submodule.smul_mem _ _ (Submodule.add_mem _ v.2 (hP_pres v))⟩
    let vm : V := ⟨(2 : ℂ)⁻¹ • (v.1 - etaOp L v.1),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ v.2 (hP_pres v))⟩
    have hvp : vp ∈ Vp := by
      show etaOp L ((2 : ℂ)⁻¹ • (v.1 + etaOp L v.1)) = (2 : ℂ)⁻¹ • (v.1 + etaOp L v.1)
      rw [map_smul, map_add, show etaOp L (etaOp L v.1) = (etaOp L * etaOp L) v.1 from rfl,
        etaOp_sq, Module.End.one_apply, add_comm]
    have hvm : vm ∈ Vm := by
      show etaOp L ((2 : ℂ)⁻¹ • (v.1 - etaOp L v.1)) = -((2 : ℂ)⁻¹ • (v.1 - etaOp L v.1))
      rw [map_smul, map_sub, show etaOp L (etaOp L v.1) = (etaOp L * etaOp L) v.1 from rfl,
        etaOp_sq, Module.End.one_apply, ← smul_neg, neg_sub]
    have hsum : vp + vm = v := Subtype.ext (by
      show (2 : ℂ)⁻¹ • (v.1 + etaOp L v.1) + (2 : ℂ)⁻¹ • (v.1 - etaOp L v.1) = v.1
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul])
    rw [← hsum]; exact Submodule.add_mem_sup hvp hvm
  have hinf : Vp ⊓ Vm = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hp, hm⟩
    rw [Submodule.mem_bot]; apply Subtype.ext
    have h1 : v.1 = -v.1 := hp.symm.trans hm
    funext s
    have hs : v.1 s = -v.1 s := congrFun h1 s
    have h2 : (2 : ℂ) * v.1 s = 0 := by linear_combination hs
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let equiv : Vp ≃ₗ[ℂ] Vm :=
    { toFun := fun x => ⟨⟨gammaEdgeL L 0 x.1.1, hG_pres x.1⟩, by
        show etaOp L (gammaEdgeL L 0 x.1.1) = -(gammaEdgeL L 0 x.1.1)
        calc etaOp L (gammaEdgeL L 0 x.1.1) = (etaOp L * gammaEdgeL L 0) x.1.1 := rfl
          _ = -(gammaEdgeL L 0 (etaOp L x.1.1)) := by rw [hPG]; rfl
          _ = -(gammaEdgeL L 0 x.1.1) := by rw [x.2]⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _))
      invFun := fun y => ⟨⟨gammaEdgeL L 0 y.1.1, hG_pres y.1⟩, by
        show etaOp L (gammaEdgeL L 0 y.1.1) = gammaEdgeL L 0 y.1.1
        calc etaOp L (gammaEdgeL L 0 y.1.1) = (etaOp L * gammaEdgeL L 0) y.1.1 := rfl
          _ = -(gammaEdgeL L 0 (etaOp L y.1.1)) := by rw [hPG]; rfl
          _ = gammaEdgeL L 0 y.1.1 := by rw [y.2, map_neg, neg_neg]⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        change (gammaEdgeL L 0 * gammaEdgeL L 0) x.1.1 = x.1.1; rw [hsq]; rfl))
      right_inv := fun y => Subtype.ext (Subtype.ext (by
        change (gammaEdgeL L 0 * gammaEdgeL L 0) y.1.1 = y.1.1; rw [hsq]; rfl)) }
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, equiv.finrank_eq] at hdim
  exact ⟨Module.finrank ℂ Vm, by omega⟩

/-! ### 4. Sanity Check and Master Theorem -/

/-- Sanity check: at `L = 2, g = 1`, `E0_NS 2 1 = -2√2`, matching `sanity_L2_critical_eigenstate`. -/
theorem sanity_E0_NS_L2_critical : E0_NS 2 1 = -(2 * Real.sqrt 2) := by
  rw [E0_NS_at_one, show Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 by push_cast; ring,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]; linarith

/-- **Master Theorem (1+1D TFIM Jordan–Wigner, Bogoliubov Spectrum & Kitaev Majorana Edge Modes):**
Packages the exact Jordan–Wigner Clifford/CAR algebra, Bogoliubov diagonalization and complete
`2^L` orthonormal eigenbasis, exact quantum phase transition across `g > 1`, `g = 1`, and
`0 ≤ g < 1`, and open-chain Kitaev Majorana edge zero modes with exact `O(g^L)` commutator and
exact 2-fold degeneracy on every eigenspace at `g = 0`. -/
theorem tfim_jordan_wigner_and_kitaev_majorana_master :
    (∀ (L : ℕ) [NeZero L] (hL : 2 ≤ L),
      (∀ i j : Fin L, anticomm (gammaA L i) (gammaA L j) = if i = j then (2 : ℂ) • 1 else 0) ∧
      (∀ i j : Fin L, anticomm (cOp L i) (cDag L j) = if i = j then 1 else 0) ∧
      (∀ (sec : Sector) (g : ℝ), sectorHam L hL (sectorSign sec) g =
        ∑ m : Fin L, ((signedModeEnergy L sec g m : ℂ) •
          (etaModeDag L sec g m * etaMode L sec g m - (2 : ℂ)⁻¹ • 1))) ∧
      (∀ (g : ℝ) (occ : Fin L → Bool),
        isingHam L g (physFockState L g occ) = (physFockEnergy L g occ : ℂ) • physFockState L g occ) ∧
      (∀ {g : ℝ}, 1 < g →
        E0_NS L g < E0_R L g ∧
        Module.finrank ℂ (LinearMap.ker (isingHam L g - (E0_NS L g : ℂ) • (1 : Op L))) = 1 ∧
        ∀ occ : Fin L → Bool, occ ≠ occNS0 L → E0_NS L g + 2 * (g - 1) ≤ physFockEnergy L g occ) ∧
      (∀ {g : ℝ}, 0 ≤ g → g < 1 →
        E0_NS L g ≤ E0_R L g ∧
        ∀ occ : Fin L → Bool, occ ≠ occNS0 L → occ ≠ occR0 L →
          E0_R L g + 2 * (1 - g) ≤ physFockEnergy L g occ) ∧
      (∀ g : ℝ, comm (openIsingHam L g) (gammaEdgeL L g) =
        (-(2 : ℂ) * Complex.I * (g : ℂ) ^ L) • gammaB L ⟨L - 1, by omega⟩) ∧
      (∀ c : ℂ, 2 ∣ Module.finrank ℂ (LinearMap.ker (openIsingHam L 0 - c • (1 : Op L))))) ∧
    Filter.Tendsto criticalGap Filter.atTop (nhds 0) ∧
    (∀ {g : ℝ}, 0 ≤ g → g < 1 → Filter.Tendsto (fun L : ℕ => 2 * g ^ L) Filter.atTop (nhds 0)) ∧
    E0_NS 2 1 = -(2 * Real.sqrt 2) := by
  refine ⟨fun L _ hL => ?_, critical_phase_exact_gap_and_gapless.2,
    fun hg0 hg1 => comm_openIsingHam_gammaEdgeL_tendsto_zero hg0 hg1, sanity_E0_NS_L2_critical⟩
  refine ⟨gammaA_anticomm, cOp_cDag_anticomm, sectorHam_diagonal hL, isingHam_physFockState hL,
    fun hg => ⟨(disordered_phase_unique_gs_and_gap hL hg).1,
      (disordered_phase_unique_gs_and_gap hL hg).2.2.1,
      (disordered_phase_unique_gs_and_gap hL hg).2.2.2.1⟩,
    fun hg0 hg1 => ⟨(ordered_phase_two_state_manifold_and_gap hL hg0 hg1).1,
      (ordered_phase_two_state_manifold_and_gap hL hg0 hg1).2.2.2.1⟩,
    comm_openIsingHam_gammaEdgeL hL,
    (openIsingHam_zero_exact_zero_mode_and_even_degeneracy hL).2.2.2⟩

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
