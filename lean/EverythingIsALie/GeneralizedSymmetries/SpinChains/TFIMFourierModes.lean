/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.JordanWignerFermions

/-!
# Sector Momenta, Discrete Fourier Fermions, and Momentum-Space TFIM Hamiltonian

Constructs the anti-periodic (`NS`, `P = +1`, `k_m = (2m + 1)π / L`) and periodic (`R`, `P = -1`,
`k_m = 2m π / L`) Fourier fermion modes `f_m, f_m†` on `Hilb L = (ℂ²)^⊗L`, proves exact
orthogonality and canonical anticommutation relations (CAR), and derives the exact block-diagonal
momentum-space pairing form of `sectorHam` for every `L ≥ 2` and `g : ℝ`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier

/-! ### 1. Parity Sectors, Momenta, Mode Pairing, and Discrete Fourier Orthogonality -/

/-- Fermion-parity boundary sector: `NS` (`P = +1`, anti-periodic) or `R` (`P = -1`, periodic). -/
inductive Sector | NS | R deriving DecidableEq
/-- Boundary sign `σ = -1` for `NS` (`P = +1`) and `σ = +1` for `R` (`P = -1`). -/
def sectorSign : Sector → ℂ | .NS => -1 | .R => 1
/-- Allowed momentum `k_m ∈ [0, 2π)` in sector `sec` for `m : Fin L`. -/
noncomputable def momentum (L : ℕ) (sec : Sector) (m : Fin L) : ℝ :=
  match sec with | .NS => (2 * (m.val : ℝ) + 1) * Real.pi / L | .R => 2 * (m.val : ℝ) * Real.pi / L
/-- Opposite-momentum mode index `negMode m` satisfying `k_{negMode m} ≡ -k_m (mod 2π)`. -/
def negMode (L : ℕ) (sec : Sector) (m : Fin L) : Fin L :=
  match sec with
  | .NS => ⟨L - 1 - m.val, by omega⟩
  | .R => if h : m.val = 0 then ⟨0, by omega⟩ else ⟨L - m.val, by omega⟩
lemma negMode_involutive {L : ℕ} (sec : Sector) (m : Fin L) :
    negMode L sec (negMode L sec m) = m := by
  cases sec with
  | NS => ext; simp [negMode]; omega
  | R =>
    by_cases h : m.val = 0
    · ext; simp [negMode, h]
    · ext; have h2 : L - m.val ≠ 0 := by omega
      simp [negMode, h, h2]; omega
lemma momentum_nonneg {L : ℕ} (sec : Sector) (m : Fin L) : 0 ≤ momentum L sec m := by
  cases sec <;> unfold momentum <;> positivity
lemma momentum_lt_two_pi {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    momentum L sec m < 2 * Real.pi := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hm : (m.val : ℝ) + 1 ≤ L := by exact_mod_cast m.isLt
  cases sec <;> unfold momentum <;> rw [div_lt_iff₀ hL] <;> nlinarith [Real.pi_pos]
lemma momentum_add_negMode {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    momentum L sec m + momentum L sec (negMode L sec m) =
      if sec = .R ∧ m.val = 0 then 0 else 2 * Real.pi := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  cases sec with
  | NS =>
    simp only [momentum, negMode, reduceCtorEq, false_and, ite_false]
    have hsub : ((L - 1 - m.val : ℕ) : ℝ) = (L : ℝ) - 1 - (m.val : ℝ) := by
      have := m.isLt; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]; field_simp [hL]; ring
  | R =>
    by_cases h0 : m.val = 0
    · simp [momentum, negMode, h0]
    · simp only [momentum, negMode, h0, dite_false, and_false, ite_false]
      have hsub : ((L - m.val : ℕ) : ℝ) = (L : ℝ) - (m.val : ℝ) := by rw [Nat.cast_sub (le_of_lt m.isLt)]
      rw [hsub]; field_simp [hL]; ring
lemma cos_momentum_negMode {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    Real.cos (momentum L sec (negMode L sec m)) = Real.cos (momentum L sec m) := by
  have h := momentum_add_negMode sec m
  split_ifs at h with h0
  · rcases h0 with ⟨rfl, hm⟩; have : m = ⟨0, NeZero.pos L⟩ := Fin.ext hm; subst this; simp [negMode]
  · rw [show momentum L sec (negMode L sec m) = 2 * Real.pi - momentum L sec m by linarith,
      Real.cos_two_pi_sub]
lemma sin_momentum_negMode {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    Real.sin (momentum L sec (negMode L sec m)) = -Real.sin (momentum L sec m) := by
  have h := momentum_add_negMode sec m
  split_ifs at h with h0
  · rcases h0 with ⟨rfl, hm⟩; have : m = ⟨0, NeZero.pos L⟩ := Fin.ext hm
    subst this; simp [negMode, momentum]
  · rw [show momentum L sec (negMode L sec m) = 2 * Real.pi - momentum L sec m by linarith,
      Real.sin_two_pi_sub]

lemma sin_momentum_eq_zero_iff {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    Real.sin (momentum L sec m) = 0 ↔ negMode L sec m = m := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  constructor
  · intro hs; rw [Real.sin_eq_zero_iff] at hs; rcases hs with ⟨n, hn⟩
    have h0 := momentum_nonneg sec m; have h2 := momentum_lt_two_pi sec m
    have hn0 : (0 : ℤ) ≤ n := by
      by_contra hlt; push Not at hlt
      have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos]
    have hn2 : n < 2 := by
      by_contra hge; push Not at hge
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hn; cases sec with
      | NS => unfold momentum at hn; have := (div_eq_iff (ne_of_gt hL)).mp hn.symm; nlinarith [Real.pi_pos]
      | R => unfold momentum at hn; have := (div_eq_iff (ne_of_gt hL)).mp hn.symm
             have hm0 : m.val = 0 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m.val : ℝ) = 0)
             ext; simp [negMode, hm0]
    · simp only [Int.cast_one, one_mul] at hn; cases sec with
      | NS => unfold momentum at hn; have := (div_eq_iff (ne_of_gt hL)).mp hn.symm
              have heq : 2 * m.val + 1 = L := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by linarith : (2 * (m.val : ℝ) + 1) * Real.pi = (L : ℝ) * Real.pi)
              ext; simp [negMode]; omega
      | R => unfold momentum at hn; have := (div_eq_iff (ne_of_gt hL)).mp hn.symm
             have heq : 2 * m.val = L := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by linarith : 2 * (m.val : ℝ) * Real.pi = (L : ℝ) * Real.pi)
             have hm0 : m.val ≠ 0 := by have := NeZero.pos L; omega
             ext; simp [negMode, hm0]; omega
  · intro heq; have hs := sin_momentum_negMode sec m; rw [heq] at hs; linarith

lemma exp_I_momentum_L {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    Complex.exp (Complex.I * (momentum L sec m : ℂ) * (L : ℂ)) = sectorSign sec := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  cases sec with
  | NS =>
    simp only [momentum, sectorSign, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [show Complex.I * ((2 * (m.val : ℂ) + 1) * (Real.pi : ℂ) / (L : ℂ)) * (L : ℂ) =
        (m.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I by field_simp [hL],
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul, Complex.exp_pi_mul_I]
  | R =>
    simp only [momentum, sectorSign, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [show Complex.I * (2 * (m.val : ℂ) * (Real.pi : ℂ) / (L : ℂ)) * (L : ℂ) =
        (m.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hL],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
lemma exp_I_momentum_negMode {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    Complex.exp (Complex.I * (momentum L sec (negMode L sec m) : ℂ)) =
      Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) := by
  have h := momentum_add_negMode sec m
  split_ifs at h with h0
  · rcases h0 with ⟨rfl, hm⟩; have : m = ⟨0, NeZero.pos L⟩ := Fin.ext hm; subst this; simp [negMode, momentum]
  · have heq : (momentum L sec (negMode L sec m) : ℂ) = 2 * (Real.pi : ℂ) - (momentum L sec m : ℂ) := by
      exact_mod_cast (by linarith : _)
    rw [heq, mul_sub, Complex.exp_sub, show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
/-- Geometric sum of `L`-th roots of unity `exp(2π i n / L)` over `j : Fin L`. -/
lemma sum_exp_root_of_unity {L : ℕ} [NeZero L] (n : ℤ) :
    (∑ j : Fin L, Complex.exp (Complex.I * (2 * (n : ℂ) * (Real.pi : ℂ) / (L : ℂ)) * (j.val : ℂ))) =
      if (L : ℤ) ∣ n then (L : ℂ) else 0 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  set ω : ℂ := Complex.exp (Complex.I * (2 * (n : ℂ) * (Real.pi : ℂ) / (L : ℂ)))
  have hpow : ∀ j : Fin L, Complex.exp (Complex.I * (2 * (n : ℂ) * (Real.pi : ℂ) / (L : ℂ)) * (j.val : ℂ)) = ω ^ j.val :=
    fun j => by rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hωL : ω ^ L = 1 := by
    rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * (2 * (n : ℂ) * (Real.pi : ℂ) / (L : ℂ))) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hL],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hω1 : ω = 1 := by
      change Complex.exp _ = 1
      rw [show Complex.I * (2 * (((L : ℤ) * q : ℤ) : ℂ) * (Real.pi : ℂ) / (L : ℂ)) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hL],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hω1]
  · have hωne : ω ≠ 1 := fun h1 => by
      rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨q, hq⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hqn : (n : ℂ) = (q : ℂ) * (L : ℂ) := (div_eq_iff hL).mp (mul_right_cancel₀ h2piI
        (calc ((n : ℂ) / (L : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
              Complex.I * (2 * (n : ℂ) * (Real.pi : ℂ) / (L : ℂ)) := by ring
          _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq))
      exact hdvd ⟨q, by exact_mod_cast (by rw [hqn]; ring : (n : ℂ) = (L : ℂ) * (q : ℂ))⟩
    have hgeom : (∑ j : Fin L, ω ^ j.val) * (ω - 1) = ω ^ L - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j), geom_sum_mul]
    rw [hωL, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)

lemma fourier_ortho_site {L : ℕ} [NeZero L] (sec : Sector) (m m' : Fin L) :
    (∑ j : Fin L, Complex.exp (Complex.I * ((momentum L sec m' : ℂ) - (momentum L sec m : ℂ)) * (j.val : ℂ))) =
      if m = m' then (L : ℂ) else 0 := by
  have hdiff : (momentum L sec m' : ℂ) - (momentum L sec m : ℂ) =
      2 * (((m'.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (L : ℂ) := by
    cases sec <;> simp [momentum] <;> ring
  simp_rw [hdiff]; rw [sum_exp_root_of_unity ((m'.val : ℤ) - (m.val : ℤ))]
  have hiff : ((L : ℤ) ∣ ((m'.val : ℤ) - (m.val : ℤ))) ↔ m = m' :=
    ⟨fun ⟨q, hq⟩ => by have : q = 0 := by have := m.isLt; have := m'.isLt; nlinarith
                       subst this; exact Fin.ext (by omega),
     by rintro rfl; simp⟩
  rw [if_congr hiff rfl rfl]
lemma fourier_ortho_pair {L : ℕ} [NeZero L] (sec : Sector) (m m' : Fin L) :
    (∑ j : Fin L, Complex.exp (-(Complex.I * ((momentum L sec m : ℂ) + (momentum L sec m' : ℂ))) * (j.val : ℂ))) =
      if m' = negMode L sec m then (L : ℂ) else 0 := by
  have hsum : ∀ j : Fin L,
      Complex.exp (-(Complex.I * ((momentum L sec m : ℂ) + (momentum L sec m' : ℂ))) * (j.val : ℂ)) =
      Complex.exp (Complex.I * ((momentum L sec (negMode L sec m) : ℂ) - (momentum L sec m' : ℂ)) * (j.val : ℂ)) := fun j => by
    calc _ = (Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) *
            Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)))) ^ j.val := by
            rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; ring
      _ = (Complex.exp (Complex.I * (momentum L sec (negMode L sec m) : ℂ)) *
            Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)))) ^ j.val := by rw [exp_I_momentum_negMode]
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hsum]; rw [fourier_ortho_site sec m' (negMode L sec m)]
lemma fourier_ortho_mode {L : ℕ} [NeZero L] (sec : Sector) (j j' : Fin L) :
    (∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ) * ((j.val : ℂ) - (j'.val : ℂ)))) =
      if j = j' then (L : ℂ) else 0 := by
  have hfac : ∀ m : Fin L,
      Complex.exp (Complex.I * (momentum L sec m : ℂ) * ((j.val : ℂ) - (j'.val : ℂ))) =
      (match sec with
       | .NS => Complex.exp (Complex.I * ((Real.pi : ℂ) / (L : ℂ)) * ((j.val : ℂ) - (j'.val : ℂ)))
       | .R => 1) *
      Complex.exp (Complex.I * (2 * (((j.val : ℤ) - (j'.val : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (L : ℂ)) * (m.val : ℂ)) :=
    fun m => by
      cases sec with
      | NS => rw [← Complex.exp_add]; congr 1; simp [momentum]; ring
      | R => rw [one_mul]; congr 1; simp [momentum]; ring
  simp_rw [hfac, ← Finset.mul_sum, sum_exp_root_of_unity]
  have hiff : ((L : ℤ) ∣ ((j.val : ℤ) - (j'.val : ℤ))) ↔ j = j' :=
    ⟨fun ⟨q, hq⟩ => by have : q = 0 := by have := j.isLt; have := j'.isLt; nlinarith
                       subst this; exact Fin.ext (by omega),
     by rintro rfl; simp⟩
  rw [if_congr hiff rfl rfl]
  split_ifs with hjj
  · subst hjj; cases sec <;> simp
  · simp
lemma sum_exp_neg_momentum {L : ℕ} [NeZero L] (hL : 2 ≤ L) (sec : Sector) :
    (∑ m : Fin L, Complex.exp (-(Complex.I * (momentum L sec m : ℂ)))) = 0 := by
  have h0 : 0 < L := by omega
  have h1 : 1 < L := by omega
  have h := fourier_ortho_mode sec ⟨0, h0⟩ ⟨1, h1⟩
  rw [if_neg (by intro heq; exact absurd (congrArg Fin.val heq) (by norm_num))] at h
  simpa using h
lemma sum_cos_momentum {L : ℕ} [NeZero L] (hL : 2 ≤ L) (sec : Sector) :
    (∑ m : Fin L, Real.cos (momentum L sec m)) = 0 := by
  have h := congrArg Complex.re (sum_exp_neg_momentum hL sec)
  simp only [Complex.re_sum, Complex.zero_re] at h
  convert h using 2 with m _
  rw [show -(Complex.I * (momentum L sec m : ℂ)) = (-(momentum L sec m) : ℝ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-! ### 2. Fourier Fermions `f_m, f_m†` and Exact Momentum-Space Hamiltonian -/

/-- Fourier-space annihilation operator `f_m = L^{-1/2} ∑_j e^{-i k_m j} c_j`. -/
noncomputable def fOp (L : ℕ) (sec : Sector) (m : Fin L) : Op L :=
  ((Real.sqrt L : ℂ)⁻¹) • ∑ j : Fin L,
    Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • cOp L j
/-- Fourier-space creation operator `f_m† = L^{-1/2} ∑_j e^{+i k_m j} c_j†`. -/
noncomputable def fDag (L : ℕ) (sec : Sector) (m : Fin L) : Op L :=
  ((Real.sqrt L : ℂ)⁻¹) • ∑ j : Fin L,
    Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) • cDag L j
private lemma inv_sqrt_L_sq_C (L : ℕ) : ((Real.sqrt L : ℂ)⁻¹) * ((Real.sqrt L : ℂ)⁻¹) = (L : ℂ)⁻¹ := by
  rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg L)
theorem adjoint_fOp {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    adjoint (fOp L sec m) = fDag L sec m := by
  unfold fOp fDag; rw [adjoint_smul, adjoint_sum]
  have hrt : star ((Real.sqrt L : ℂ)⁻¹) = (Real.sqrt L : ℂ)⁻¹ := by simp
  rw [hrt]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjoint_smul, adjoint_cOp, Complex.star_def, ← Complex.exp_conj]; congr 2; simp [mul_comm]
theorem adjoint_fDag {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    adjoint (fDag L sec m) = fOp L sec m := by rw [← adjoint_fOp, adjoint_involutive]
private lemma op_neg_smul {L : ℕ} (c : ℂ) (A : Op L) : -(c • A) = (-c) • A :=
  op_ext fun _ _ => by simp
private lemma op_smul_neg {L : ℕ} (c : ℂ) (A : Op L) : -(c • A) = c • (-A) :=
  op_ext fun _ _ => by simp
private lemma op_sub_smul {L : ℕ} (a b : ℂ) (A : Op L) : (a - b) • A = a • A - b • A :=
  op_ext fun _ _ => by simp [sub_mul]
theorem etaOp_mul_fOp {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    etaOp L * fOp L sec m = -(fOp L sec m * etaOp L) := by
  unfold fOp
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, op_smul_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm, smul_mul_assoc, etaOp_mul_cOp, op_smul_neg]
theorem etaOp_mul_fDag {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    etaOp L * fDag L sec m = -(fDag L sec m * etaOp L) := by
  unfold fDag
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, op_smul_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm, smul_mul_assoc, etaOp_mul_cDag, op_smul_neg]
theorem fOp_plusState {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    fOp L sec m (plusState L) = 0 := by unfold fOp; simp [cOp_plusState]

theorem fOp_fDag_anticomm {L : ℕ} [NeZero L] (sec : Sector) (m m' : Fin L) :
    anticomm (fOp L sec m) (fDag L sec m') = if m = m' then 1 else 0 := by
  unfold anticomm fOp fDag
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    inv_sqrt_L_sq_C, ← smul_add, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ j : Fin L,
      (∑ j' : Fin L, (Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) *
          Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j'.val : ℂ))) • (cOp L j * cDag L j')) +
      (∑ j' : Fin L, (Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j'.val : ℂ)) *
          Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ))) • (cDag L j' * cOp L j)) =
      Complex.exp (Complex.I * ((momentum L sec m' : ℂ) - (momentum L sec m : ℂ)) * (j.val : ℂ)) • 1 := fun j => by
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
    · rw [mul_comm (Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j.val : ℂ))), ← smul_add,
        ← Complex.exp_add]
      have hc := cOp_cDag_anticomm j j; unfold anticomm at hc; simp only [ite_true] at hc
      rw [hc]; congr 2; ring
    · intro j' _ hj'
      rw [mul_comm (Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j'.val : ℂ))), ← smul_add]
      have hc := cOp_cDag_anticomm j j'; unfold anticomm at hc; rw [if_neg (Ne.symm hj')] at hc
      rw [hc, smul_zero]
    · simp
  simp_rw [hinner, ← Finset.sum_smul, fourier_ortho_site]
  split_ifs
  · rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L)), one_smul]
  · rw [zero_smul, smul_zero]

theorem fOp_anticomm {L : ℕ} [NeZero L] (sec : Sector) (m m' : Fin L) :
    anticomm (fOp L sec m) (fOp L sec m') = 0 := by
  unfold anticomm fOp
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    ← smul_add, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hz : ∀ j : Fin L,
      (∑ j' : Fin L, (Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) *
          Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)) * (j'.val : ℂ))) • (cOp L j * cOp L j')) +
      (∑ j' : Fin L, (Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)) * (j'.val : ℂ)) *
          Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ))) • (cOp L j' * cOp L j)) = 0 :=
    fun j => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j' _ => by
        rw [mul_comm (Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)) * (j'.val : ℂ))), ← smul_add]
        have h := cOp_anticomm j j'; unfold anticomm at h; rw [h, smul_zero]
  simp_rw [hz, Finset.sum_const_zero, smul_zero]

theorem fDag_anticomm {L : ℕ} [NeZero L] (sec : Sector) (m m' : Fin L) :
    anticomm (fDag L sec m) (fDag L sec m') = 0 := by
  have h := congrArg adjoint (fOp_anticomm sec m m')
  unfold anticomm at h ⊢
  rw [adjoint_add, adjoint_mul, adjoint_mul, adjoint_fOp, adjoint_fOp, adjoint_zero, add_comm] at h
  exact h

theorem cOp_eq_sum_fOp {L : ℕ} [NeZero L] (sec : Sector) (j : Fin L) :
    cOp L j = ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) • fOp L sec m := by
  unfold fOp; simp_rw [smul_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hterm : ∀ j' : Fin L, (∑ m : Fin L, ((Real.sqrt L : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) *
          (Real.sqrt L : ℂ)⁻¹ * Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j'.val : ℂ)))) • cOp L j') =
      if j = j' then cOp L j' else 0 := fun j' => by
    rw [← Finset.sum_smul]
    have hcoeff : (∑ m : Fin L, (Real.sqrt L : ℂ)⁻¹ * (Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) *
        (Real.sqrt L : ℂ)⁻¹ * Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j'.val : ℂ)))) =
        (L : ℂ)⁻¹ * ∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ) * ((j.val : ℂ) - (j'.val : ℂ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      calc _ = ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) *
              Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j'.val : ℂ))) := by ring
        _ = _ := by rw [inv_sqrt_L_sq_C, ← Complex.exp_add]; congr 2; ring
    rw [hcoeff, fourier_ortho_mode]; split_ifs
    · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L)), one_smul]
    · simp
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
theorem cDag_eq_sum_fDag {L : ℕ} [NeZero L] (sec : Sector) (j : Fin L) :
    cDag L j = ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • fDag L sec m := by
  have h := congrArg adjoint (cOp_eq_sum_fOp sec j)
  rw [adjoint_cOp, adjoint_smul, adjoint_sum] at h
  have hrt : star ((Real.sqrt L : ℂ)⁻¹) = (Real.sqrt L : ℂ)⁻¹ := by simp
  rw [hrt] at h; rw [h]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  rw [adjoint_smul, adjoint_fOp, Complex.star_def, ← Complex.exp_conj]; congr 2; simp [mul_comm]
private noncomputable def cOpNext (L : ℕ) [NeZero L] (sec : Sector) (j : Fin L) : Op L :=
  if hj : j.val + 1 < L then cOp L ⟨j.val + 1, hj⟩ else sectorSign sec • cOp L ⟨0, NeZero.pos L⟩
private noncomputable def cDagNext (L : ℕ) [NeZero L] (sec : Sector) (j : Fin L) : Op L :=
  if hj : j.val + 1 < L then cDag L ⟨j.val + 1, hj⟩ else sectorSign sec • cDag L ⟨0, NeZero.pos L⟩
private lemma cOpNext_eq_sum_fOp {L : ℕ} [NeZero L] (sec : Sector) (j : Fin L) :
    cOpNext L sec j = ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (Complex.I * (momentum L sec m : ℂ) * ((j.val : ℂ) + 1)) • fOp L sec m := by
  unfold cOpNext; split_ifs with hj
  · rw [cOp_eq_sum_fOp sec ⟨j.val + 1, hj⟩]; simp
  · have hjL : (j.val : ℂ) + 1 = (L : ℂ) := by exact_mod_cast (show j.val + 1 = L by omega)
    rw [cOp_eq_sum_fOp sec ⟨0, NeZero.pos L⟩, smul_comm, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_; rw [hjL, exp_I_momentum_L]; simp
private lemma adjoint_cOpNext {L : ℕ} [NeZero L] (sec : Sector) (j : Fin L) :
    adjoint (cOpNext L sec j) = cDagNext L sec j := by
  unfold cOpNext cDagNext; split_ifs with hj
  · exact adjoint_cOp _
  · rw [adjoint_smul, adjoint_cOp]; cases sec <;> simp [sectorSign]
private lemma cDagNext_eq_sum_fDag {L : ℕ} [NeZero L] (sec : Sector) (j : Fin L) :
    cDagNext L sec j = ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * ((j.val : ℂ) + 1)) • fDag L sec m := by
  rw [← adjoint_cOpNext, cOpNext_eq_sum_fOp, adjoint_smul, adjoint_sum]
  have hrt : star ((Real.sqrt L : ℂ)⁻¹) = (Real.sqrt L : ℂ)⁻¹ := by simp
  rw [hrt]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  rw [adjoint_smul, adjoint_fOp, Complex.star_def, ← Complex.exp_conj]; congr 2; simp [mul_comm]
private lemma fourier_bilinear_general {L : ℕ} [NeZero L] (p q : Fin L → Fin L → ℂ)
    (σ : Fin L → Fin L)
    (hortho : ∀ m m' : Fin L, (∑ j : Fin L, p m j * q m' j) = if m' = σ m then (L : ℂ) else 0)
    (X Y : Fin L → Op L) (w : Fin L → ℂ) :
    (∑ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L, p m j • X m) *
      (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L, (q m' j * w m') • Y m')) =
      ∑ m : Fin L, w (σ m) • (X m * Y (σ m)) := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hterm : ∀ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L, p m j • X m) *
      (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L, (q m' j * w m') • Y m') =
      (L : ℂ)⁻¹ • ∑ m : Fin L, ∑ m' : Fin L, (p m j * q m' j * w m') • (X m * Y m') := fun j => by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_L_sq_C]; congr 1
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  simp_rw [hterm, ← Finset.smul_sum]; rw [Finset.sum_comm]
  have hcollapse : ∑ m : Fin L, ∑ j : Fin L, ∑ m' : Fin L, (p m j * q m' j * w m') • (X m * Y m') =
      ∑ m : Fin L, ((L : ℂ) * w (σ m)) • (X m * Y (σ m)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, ← Finset.sum_mul, hortho]
    rw [Finset.sum_eq_single (σ m) (fun m' _ hm' => by simp [hm']) (by simp)]; simp
  rw [hcollapse, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hLne, one_mul]
private lemma fourier_bilinear_diag {L : ℕ} [NeZero L] (sec : Sector) (X Y : Fin L → Op L) (w : Fin L → ℂ) :
    (∑ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
        Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • X m) *
      (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L,
        (Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j.val : ℂ)) * w m') • Y m')) =
      ∑ m : Fin L, w m • (X m * Y m) :=
  fourier_bilinear_general _ _ id (fun m m' => by
    have : ∀ j : Fin L, Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) *
        Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j.val : ℂ)) =
        Complex.exp (Complex.I * ((momentum L sec m' : ℂ) - (momentum L sec m : ℂ)) * (j.val : ℂ)) :=
      fun j => by rw [← Complex.exp_add]; congr 1; ring
    simp_rw [this, fourier_ortho_site]; exact if_congr eq_comm rfl rfl) X Y w
private lemma fourier_bilinear_pair {L : ℕ} [NeZero L] (sec : Sector) (X Y : Fin L → Op L) (w : Fin L → ℂ) :
    (∑ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
        Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • X m) *
      (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L,
        (Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)) * (j.val : ℂ)) * w m') • Y m')) =
      ∑ m : Fin L, w (negMode L sec m) • (X m * Y (negMode L sec m)) :=
  fourier_bilinear_general _ _ (negMode L sec) (fun m m' => by
    have : ∀ j : Fin L, Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) *
        Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)) * (j.val : ℂ)) =
        Complex.exp (-(Complex.I * ((momentum L sec m : ℂ) + (momentum L sec m' : ℂ))) * (j.val : ℂ)) :=
      fun j => by rw [← Complex.exp_add]; congr 1; ring
    simp_rw [this, fourier_ortho_pair]) X Y w

private lemma sum_hopping_fourier {L : ℕ} [NeZero L] (hL : 2 ≤ L) (sec : Sector) :
    -(∑ j : Fin L, (cDag L j - cOp L j) * (cOpNext L sec j + cDagNext L sec j)) =
      ∑ m : Fin L, (((-Real.cos (momentum L sec m) : ℝ) : ℂ) • ((2 : ℂ) • (fDag L sec m * fOp L sec m) - 1) -
        (Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
          (fDag L sec m * fDag L sec (negMode L sec m) + fOp L sec m * fOp L sec (negMode L sec m))) := by
  have h1 : (∑ j : Fin L, cDag L j * cOpNext L sec j) =
      ∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ)) • (fDag L sec m * fOp L sec m) := by
    rw [show (∑ j : Fin L, cDag L j * cOpNext L sec j) =
        ∑ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
          Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • fDag L sec m) *
        (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L,
          (Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j.val : ℂ)) *
            Complex.exp (Complex.I * (momentum L sec m' : ℂ))) • fOp L sec m') from
      Finset.sum_congr rfl fun j _ => by
        rw [cDag_eq_sum_fDag sec j, cOpNext_eq_sum_fOp sec j]; congr 2
        exact Finset.sum_congr rfl fun m _ => by rw [mul_add, mul_one, Complex.exp_add]]
    exact fourier_bilinear_diag sec (fDag L sec) (fOp L sec)
      (fun m => Complex.exp (Complex.I * (momentum L sec m : ℂ)))
  have h2 : (∑ j : Fin L, cOp L j * cDagNext L sec j) =
      -(∑ m : Fin L, Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) • (fDag L sec m * fOp L sec m)) := by
    have hadj := congrArg adjoint h1; rw [adjoint_sum, adjoint_sum] at hadj
    have hlhs : (∑ j : Fin L, adjoint (cDag L j * cOpNext L sec j)) =
        -(∑ j : Fin L, cOp L j * cDagNext L sec j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [adjoint_mul, adjoint_cDag, adjoint_cOpNext]; unfold cDagNext; split_ifs with hj
      · have hc := cOp_cDag_anticomm j ⟨j.val + 1, hj⟩; unfold anticomm at hc
        rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this)] at hc
        exact eq_neg_of_add_eq_zero_right hc
      · rw [smul_mul_assoc, mul_smul_comm]
        have hc := cOp_cDag_anticomm j ⟨0, NeZero.pos L⟩; unfold anticomm at hc
        rw [if_neg (fun h => by have hj0 : j.val = 0 := congrArg Fin.val h; omega)] at hc
        rw [eq_neg_of_add_eq_zero_right hc, op_smul_neg]
    have hrhs : (∑ m : Fin L, adjoint (Complex.exp (Complex.I * (momentum L sec m : ℂ)) •
          (fDag L sec m * fOp L sec m))) =
        ∑ m : Fin L, Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) • (fDag L sec m * fOp L sec m) :=
      Finset.sum_congr rfl fun m _ => by
        rw [adjoint_smul, adjoint_mul, adjoint_fOp, adjoint_fDag, Complex.star_def, ← Complex.exp_conj]
        congr 2; simp
    rw [hlhs, hrhs] at hadj; rw [← neg_neg (∑ j : Fin L, cOp L j * cDagNext L sec j), hadj]
  have h3 : (∑ j : Fin L, cDag L j * cDagNext L sec j) =
      ∑ m : Fin L, (Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
        (fDag L sec m * fDag L sec (negMode L sec m)) := by
    have hraw : (∑ j : Fin L, cDag L j * cDagNext L sec j) =
        ∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ)) •
          (fDag L sec m * fDag L sec (negMode L sec m)) := by
      have heq : (∑ j : Fin L, cDag L j * cDagNext L sec j) =
          ∑ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
            Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • fDag L sec m) *
          (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L,
            (Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)) * (j.val : ℂ)) *
              Complex.exp (-(Complex.I * (momentum L sec m' : ℂ)))) • fDag L sec m') :=
        Finset.sum_congr rfl fun j _ => by
          rw [cDag_eq_sum_fDag sec j, cDagNext_eq_sum_fDag sec j]; congr 2
          exact Finset.sum_congr rfl fun m _ => by rw [mul_add, mul_one, Complex.exp_add]
      rw [heq, fourier_bilinear_pair sec (fDag L sec) (fDag L sec)
        (fun m => Complex.exp (-(Complex.I * (momentum L sec m : ℂ))))]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he := congrArg (fun z => z⁻¹) (exp_I_momentum_negMode sec m)
      rw [← Complex.exp_neg, ← Complex.exp_neg, neg_neg] at he; rw [he]
    rw [hraw]
    let e : Fin L ≃ Fin L := ⟨negMode L sec, negMode L sec, negMode_involutive sec, negMode_involutive sec⟩
    have hsym : ∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ)) •
          (fDag L sec m * fDag L sec (negMode L sec m)) =
        ∑ m : Fin L, (-Complex.exp (-(Complex.I * (momentum L sec m : ℂ)))) •
          (fDag L sec m * fDag L sec (negMode L sec m)) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm.trans (Finset.sum_congr rfl fun m _ => by
        simp only [e, Equiv.coe_fn_mk, negMode_involutive, exp_I_momentum_negMode]
        rw [eq_neg_of_add_eq_zero_right (fDag_anticomm sec m (negMode L sec m)), ← op_smul_neg,
          op_neg_smul])
    have h2S : (2 : ℂ) • (∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ)) •
          (fDag L sec m * fDag L sec (negMode L sec m))) =
        (2 : ℂ) • (∑ m : Fin L, (Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
          (fDag L sec m * fDag L sec (negMode L sec m))) := by
      rw [two_smul, Finset.smul_sum]; conv_lhs => arg 2; rw [hsym]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [← add_smul, smul_smul]; congr 1
      have h1' : 2 * Complex.I * (Real.sin (momentum L sec m) : ℂ) =
          Complex.exp (Complex.I * (momentum L sec m : ℂ)) -
          Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) := by
        rw [Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]
        linear_combination (Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) -
          Complex.exp (Complex.I * (momentum L sec m : ℂ))) * Complex.I_mul_I
      linear_combination -h1'
    exact smul_right_injective (Op L) (by norm_num : (2 : ℂ) ≠ 0) h2S
  have h4 : (∑ j : Fin L, cOp L j * cOpNext L sec j) =
      -(∑ m : Fin L, (Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
        (fOp L sec m * fOp L sec (negMode L sec m))) := by
    have hadj := congrArg adjoint h3; rw [adjoint_sum, adjoint_sum] at hadj
    have hlhs : (∑ j : Fin L, adjoint (cDag L j * cDagNext L sec j)) =
        -(∑ j : Fin L, cOp L j * cOpNext L sec j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [adjoint_mul, adjoint_cDag, ← adjoint_cOpNext, adjoint_involutive]; unfold cOpNext; split_ifs with hj
      · exact eq_neg_of_add_eq_zero_right (cOp_anticomm j ⟨j.val + 1, hj⟩)
      · rw [smul_mul_assoc, mul_smul_comm,
          eq_neg_of_add_eq_zero_right (cOp_anticomm j ⟨0, NeZero.pos L⟩), op_smul_neg]
    have hrhs : (∑ m : Fin L, adjoint ((Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
          (fDag L sec m * fDag L sec (negMode L sec m)))) =
        ∑ m : Fin L, (Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
          (fOp L sec m * fOp L sec (negMode L sec m)) :=
      Finset.sum_congr rfl fun m _ => by
        rw [adjoint_smul, adjoint_mul, adjoint_fDag, adjoint_fDag, star_mul', Complex.star_def,
          Complex.conj_I, Complex.conj_ofReal,
          eq_neg_of_add_eq_zero_right (fOp_anticomm sec m (negMode L sec m)), smul_neg]
        exact op_ext fun ψ s => by simp
    rw [hlhs, hrhs] at hadj; rw [← neg_neg (∑ j : Fin L, cOp L j * cOpNext L sec j), hadj]
  have hexpand : -(∑ j : Fin L, (cDag L j - cOp L j) * (cOpNext L sec j + cDagNext L sec j)) =
      -(∑ j : Fin L, cDag L j * cOpNext L sec j) + (∑ j : Fin L, cOp L j * cDagNext L sec j) -
      (∑ j : Fin L, cDag L j * cDagNext L sec j) + (∑ j : Fin L, cOp L j * cOpNext L sec j) := by
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel
  rw [hexpand, h1, h2, h3, h4]
  have hcos_const : (∑ m : Fin L, ((-Real.cos (momentum L sec m) : ℝ) : ℂ) • (1 : Op L)) = 0 := by
    rw [← Finset.sum_smul]; simp only [Complex.ofReal_neg, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, sum_cos_momentum hL sec, Complex.ofReal_zero, neg_zero, zero_smul]
  have hcombine : -(∑ m : Fin L, Complex.exp (Complex.I * (momentum L sec m : ℂ)) • (fDag L sec m * fOp L sec m)) +
      -(∑ m : Fin L, Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) • (fDag L sec m * fOp L sec m)) =
      ∑ m : Fin L, ((-Real.cos (momentum L sec m) : ℝ) : ℂ) • ((2 : ℂ) • (fDag L sec m * fOp L sec m) - 1) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hcos_const, sub_zero]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [op_neg_smul, op_neg_smul, ← add_smul, smul_smul]; congr 1
    have hcos : 2 * (Real.cos (momentum L sec m) : ℂ) =
        Complex.exp (Complex.I * (momentum L sec m : ℂ)) +
        Complex.exp (-(Complex.I * (momentum L sec m : ℂ))) := by
      rw [Complex.ofReal_cos, Complex.cos]; field_simp
    rw [Complex.ofReal_neg]; linear_combination hcos
  rw [hcombine, ← Finset.sum_sub_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_; rw [smul_add]; abel

/-- Exact momentum-space representation of `sectorHam L hL (sectorSign sec) g`. -/
theorem sectorHam_fourier {L : ℕ} [NeZero L] (hL : 2 ≤ L) (sec : Sector) (g : ℝ) :
    sectorHam L hL (sectorSign sec) g =
      ∑ m : Fin L,
        (((g - Real.cos (momentum L sec m) : ℝ) : ℂ) • ((2 : ℂ) • (fDag L sec m * fOp L sec m) - 1) -
          (Complex.I * (Real.sin (momentum L sec m) : ℂ)) •
            (fDag L sec m * fDag L sec (negMode L sec m) + fOp L sec m * fOp L sec (negMode L sec m))) := by
  have hsplit : (∑ j : Fin L, (cDag L j - cOp L j) * (cOpNext L sec j + cDagNext L sec j)) =
      (∑ j : Fin (L - 1), (cDag L ⟨j.val, by omega⟩ - cOp L ⟨j.val, by omega⟩) *
        (cOp L ⟨j.val + 1, by omega⟩ + cDag L ⟨j.val + 1, by omega⟩)) +
      sectorSign sec • ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
        (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩)) := by
    have h1 : (∑ j : Fin L, (cDag L j - cOp L j) * (cOpNext L sec j + cDagNext L sec j)) =
        (∑ j : Fin ((L - 1) + 1), (cDag L ⟨j.val, by omega⟩ - cOp L ⟨j.val, by omega⟩) *
          (cOpNext L sec ⟨j.val, by omega⟩ + cDagNext L sec ⟨j.val, by omega⟩)) :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [h1, Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val + 1 < L := by have := j.isLt; omega
      simp [cOpNext, cDagNext, hj]
    · have hnot : ¬((L - 1) + 1 < L) := by omega
      simp only [Fin.val_last, cOpNext, cDagNext, dif_neg hnot, ← smul_add, mul_smul_comm]
  have hsum_num : (∑ j : Fin L, cDag L j * cOp L j) = ∑ m : Fin L, fDag L sec m * fOp L sec m := by
    have heq : (∑ j : Fin L, cDag L j * cOp L j) =
        ∑ j : Fin L, (((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
          Complex.exp (-(Complex.I * (momentum L sec m : ℂ)) * (j.val : ℂ)) • fDag L sec m) *
        (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L,
          (Complex.exp (Complex.I * (momentum L sec m' : ℂ) * (j.val : ℂ)) * 1) • fOp L sec m') :=
      Finset.sum_congr rfl fun j _ => by rw [cDag_eq_sum_fDag sec j, cOp_eq_sum_fOp sec j]; simp
    rw [heq]; simpa using fourier_bilinear_diag sec (fDag L sec) (fOp L sec) (fun _ => 1)
  have hsec : sectorHam L hL (sectorSign sec) g =
      -(∑ j : Fin L, (cDag L j - cOp L j) * (cOpNext L sec j + cDagNext L sec j)) +
        (g : ℂ) • ∑ m : Fin L, ((2 : ℂ) • (fDag L sec m * fOp L sec m) - 1) := by
    unfold sectorHam; rw [hsplit, neg_add, ← sub_eq_add_neg]
    have hX : -((g : ℂ) • (∑ j : Fin L, (1 - (2 : ℂ) • (cDag L j * cOp L j)))) =
        (g : ℂ) • ∑ m : Fin L, ((2 : ℂ) • (fDag L sec m * fOp L sec m) - 1) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_num]
      rw [op_smul_neg, neg_sub]
    rw [sub_eq_add_neg (_ - _), hX]
  rw [hsec, sum_hopping_fourier hL sec, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.ofReal_sub, op_sub_smul, Complex.ofReal_neg, ← op_neg_smul]; abel

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
