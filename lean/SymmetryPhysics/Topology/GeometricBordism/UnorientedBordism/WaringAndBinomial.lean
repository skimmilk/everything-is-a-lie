/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SymmetricPolynomials

/-!
# Quadratic Splitting Extensions, Waring's Formula, and Mod-2 Binomial Identities

Pure characteristic-2 commutative algebra helpers used to compute primitive symmetric
characteristic numbers `s_d` on Dold manifolds `P(m, n)`:

1. `QuadExt R c d`: rank-2 quadratic splitting extension `R[α] / (α² + c α + d)` over any
   commutative `ZMod 2`-algebra `R`, realized via `QuadraticAlgebra R d c`, with `QuadExt.alpha`,
   `QuadExt.beta`, and injective inclusion `QuadExt.inclAlg : R →ₐ[ZMod 2] QuadExt R c d`.
2. `waringPoly`, `waringCoeffNat`, `alpha_pow_add_beta_pow`, and `waringPoly_eq_sum`:
   Waring's closed binomial formula mod 2 for `α^k + β^k`.
3. `coeff_prod_one_add_X`: generating-function identity
   `(∏ a, (1 + C (f a) * X)).coeff r = (Finset.univ.val.map f).esymm r`.
4. `choose_even_odd_zmod2` and `choose_two_pow_block_zmod2`: mod-2 binomial evaluations
   `C(2a, 2b + 1) ≡ 0` and `C(2^r s + 2^r - 1, 2^r s) ≡ 1` via `Polynomial (ZMod 2)` Frobenius.
-/

noncomputable section

open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomGenerators

open SymmetryPhysics.Topology.GeometricBordism.SymmetricChar

/-- Characteristic-2 cancellation in any `ZMod 2`-module. -/
lemma char2_add_self {R : Type*} [Ring R] [Module (ZMod 2) R] (x : R) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-! ### 1. Rank-2 Quadratic Splitting Extension `QuadExt R c d` -/

/-- Rank-2 quadratic splitting extension `R[α] / (α² + c α + d)` of a `ZMod 2`-algebra `R`,
realized as Mathlib's `QuadraticAlgebra R d c` where `ω² = d + c ω`. -/
abbrev QuadExt (R : Type*) (c d : R) := QuadraticAlgebra R d c

namespace QuadExt

section RingStructure
variable {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {c d : R}

/-- Canonical `ZMod 2`-algebra inclusion `R →ₐ[ZMod 2] QuadExt R c d`. -/
def inclAlg (R : Type*) [CommRing R] [Algebra (ZMod 2) R] (c d : R) :
    R →ₐ[ZMod 2] QuadExt R c d :=
  { algebraMap R (QuadraticAlgebra R d c) with commutes' := fun _ => rfl }

lemma inclAlg_injective : Function.Injective (inclAlg R c d) :=
  QuadraticAlgebra.algebraMap_injective

/-- First quadratic root `α = ⟨0, 1⟩`. -/
def alpha (R : Type*) [CommRing R] [Algebra (ZMod 2) R] (c d : R) : QuadExt R c d := ⟨0, 1⟩

/-- Second quadratic root `β = ⟨c, 1⟩`. -/
def beta (R : Type*) [CommRing R] [Algebra (ZMod 2) R] (c d : R) : QuadExt R c d := ⟨c, 1⟩

lemma alpha_add_beta : alpha R c d + beta R c d = inclAlg R c d c := by
  ext <;> simp [alpha, beta, inclAlg, char2_add_self]

lemma alpha_mul_beta : alpha R c d * beta R c d = inclAlg R c d d := by
  ext <;> simp [alpha, beta, inclAlg, char2_add_self]

lemma alpha_sq : alpha R c d ^ 2 = inclAlg R c d c * alpha R c d + inclAlg R c d d := by
  rw [sq]; ext <;> simp [alpha, inclAlg]

lemma beta_sq : beta R c d ^ 2 = inclAlg R c d c * beta R c d + inclAlg R c d d := by
  rw [sq]; ext <;> simp [beta, inclAlg, char2_add_self]

end RingStructure

end QuadExt

/-! ### 2. Waring's Power-Sum Formula Mod 2 -/

/-- Waring power-sum recurrence `p_0 = 0`, `p_1 = c`, `p_{k + 2} = c p_{k + 1} + d p_k`. -/
def waringPoly {R : Type*} [CommRing R] (c d : R) : ℕ → R
  | 0 => 0
  | 1 => c
  | k + 2 => c * waringPoly c d (k + 1) + d * waringPoly c d k

/-- Power sum `α^k + β^k = inclAlg (waringPoly c d k)` in `QuadExt R c d`. -/
theorem alpha_pow_add_beta_pow {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (c d : R) :
    ∀ k : ℕ, QuadExt.alpha R c d ^ k + QuadExt.beta R c d ^ k =
      QuadExt.inclAlg R c d (waringPoly c d k)
  | 0 => by rw [pow_zero, pow_zero, waringPoly, map_zero]; exact char2_add_self _
  | 1 => by rw [pow_one, pow_one, waringPoly]; exact QuadExt.alpha_add_beta
  | k + 2 => by
    rw [waringPoly, map_add, map_mul, map_mul, ← alpha_pow_add_beta_pow c d (k + 1),
      ← alpha_pow_add_beta_pow c d k]
    calc QuadExt.alpha R c d ^ (k + 2) + QuadExt.beta R c d ^ (k + 2)
        = QuadExt.alpha R c d ^ 2 * QuadExt.alpha R c d ^ k +
            QuadExt.beta R c d ^ 2 * QuadExt.beta R c d ^ k := by ring
      _ = (QuadExt.inclAlg R c d c * QuadExt.alpha R c d + QuadExt.inclAlg R c d d) * QuadExt.alpha R c d ^ k +
            (QuadExt.inclAlg R c d c * QuadExt.beta R c d + QuadExt.inclAlg R c d d) * QuadExt.beta R c d ^ k := by
          rw [QuadExt.alpha_sq, QuadExt.beta_sq]
      _ = _ := by ring

/-- Exact integer coefficient of `c^{k - 2b} d^b` in `α^k + β^k` (for `k ≥ 1`). -/
def waringCoeffNat (k b : ℕ) : ℕ :=
  if 2 * b ≤ k then
    if b = 0 then 1 else Nat.choose (k - b) b + Nat.choose (k - b - 1) (b - 1)
  else 0

private lemma waringCoeffNat_recurrence {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    waringCoeffNat (k + 2) b = waringCoeffNat (k + 1) b + waringCoeffNat k (b - 1) := by
  by_cases h1 : 2 * b ≤ k + 2
  · simp only [waringCoeffNat, if_pos h1, show b ≠ 0 by omega, ↓reduceIte]
    by_cases h2 : 2 * b ≤ k + 1
    · rw [if_pos h2, if_pos (by omega : 2 * (b - 1) ≤ k)]
      by_cases hb1 : b = 1
      · subst hb1; simp [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
      · rw [if_neg (by omega : b - 1 ≠ 0)]
        have hp1 : Nat.choose (k + 2 - b) b =
            Nat.choose (k + 1 - b) (b - 1) + Nat.choose (k + 1 - b) b := by
          have h := Nat.choose_succ_succ (k + 1 - b) (b - 1)
          simp only [Nat.succ_eq_add_one] at h
          rwa [show k + 1 - b + 1 = k + 2 - b by omega, show b - 1 + 1 = b by omega] at h
        have hp2 : Nat.choose (k + 2 - b - 1) (b - 1) =
            Nat.choose (k + 1 - b - 1) (b - 2) + Nat.choose (k + 1 - b - 1) (b - 1) := by
          have h := Nat.choose_succ_succ (k + 1 - b - 1) (b - 2)
          simp only [Nat.succ_eq_add_one] at h
          rwa [show k + 1 - b - 1 + 1 = k + 2 - b - 1 by omega, show b - 2 + 1 = b - 1 by omega] at h
        rw [hp1, hp2, show k - (b - 1) = k + 1 - b by omega, show b - 1 - 1 = b - 2 by omega]; ring
    · have h2eq : 2 * b = k + 2 := by omega
      have hb2 : 2 ≤ b := by omega
      rw [if_neg h2, zero_add, if_pos (by omega : 2 * (b - 1) ≤ k), if_neg (by omega : b - 1 ≠ 0)]
      rw [show k + 2 - b = b by omega, show k - (b - 1) = b - 1 by omega,
        show b - 1 - 1 = b - 2 by omega, Nat.choose_self, Nat.choose_self, Nat.choose_self]
  · simp only [waringCoeffNat, if_neg h1, if_neg (by omega : ¬ 2 * b ≤ k + 1),
      if_neg (by omega : ¬ 2 * (b - 1) ≤ k), add_zero]

/-- Closed Waring binomial formula mod 2 for `waringPoly c d k` (`k ≥ 1`). -/
theorem waringPoly_eq_sum {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (c d : R) :
    ∀ k : ℕ, 1 ≤ k →
      waringPoly c d k =
        ∑ b ∈ Finset.range (k / 2 + 1), (waringCoeffNat k b : ZMod 2) • (c ^ (k - 2 * b) * d ^ b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => simp [waringPoly, waringCoeffNat]
    | 2 =>
      rw [waringPoly, waringPoly, waringPoly, mul_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : (waringCoeffNat 2 0 : ZMod 2) = 1 := by decide
      have hc1 : (waringCoeffNat 2 1 : ZMod 2) = 0 := by decide
      rw [hc0, hc1]; simp [sq]
    | k' + 3 =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hk2 : 1 ≤ k' + 2 := by omega
      rw [waringPoly, ih (k' + 2) (by omega) hk2, ih (k' + 1) (by omega) hk1,
        Finset.mul_sum, Finset.mul_sum]
      have hT1 : ∑ b ∈ Finset.range ((k' + 2) / 2 + 1),
            c * ((waringCoeffNat (k' + 2) b : ZMod 2) • (c ^ (k' + 2 - 2 * b) * d ^ b)) =
          ∑ b ∈ Finset.range ((k' + 3) / 2 + 1),
            (waringCoeffNat (k' + 2) b : ZMod 2) • (c ^ (k' + 3 - 2 * b) * d ^ b) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun b hb hnot => ?_).trans
          (Finset.sum_congr rfl fun b hb => ?_)
        · rw [Finset.mem_range] at hb hnot
          have : waringCoeffNat (k' + 2) b = 0 := by simp [waringCoeffNat]; omega
          rw [this, Nat.cast_zero, zero_smul, mul_zero]
        · rw [Finset.mem_range] at hb
          by_cases h2b : 2 * b ≤ k' + 2
          · rw [Algebra.mul_smul_comm, show k' + 3 - 2 * b = (k' + 2 - 2 * b) + 1 by omega, pow_succ]; ring_nf
          · have : waringCoeffNat (k' + 2) b = 0 := by simp [waringCoeffNat, h2b]
            rw [this, Nat.cast_zero, zero_smul, mul_zero, zero_smul]
      have hT2 : ∑ b ∈ Finset.range ((k' + 1) / 2 + 1),
            d * ((waringCoeffNat (k' + 1) b : ZMod 2) • (c ^ (k' + 1 - 2 * b) * d ^ b)) =
          ∑ b ∈ Finset.range ((k' + 3) / 2 + 1),
            if b = 0 then 0 else (waringCoeffNat (k' + 1) (b - 1) : ZMod 2) • (c ^ (k' + 3 - 2 * b) * d ^ b) := by
        rw [Finset.sum_range_succ' _ ((k' + 3) / 2), if_pos rfl, add_zero]
        rw [show (k' + 3) / 2 = (k' + 1) / 2 + 1 by omega]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [if_neg (Nat.succ_ne_zero b), Nat.add_sub_cancel, Algebra.mul_smul_comm]
        congr 1; rw [show k' + 3 - 2 * (b + 1) = k' + 1 - 2 * b by omega, pow_succ]; ring
      rw [hT1, hT2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb0 : b = 0
      · subst hb0; simp [waringCoeffNat]
      · rw [if_neg hb0, ← add_smul, ← Nat.cast_add, ← waringCoeffNat_recurrence hk1 (Nat.pos_of_ne_zero hb0)]

/-! ### 3. Generating-Function Identity and Mod-2 Binomial Evaluations -/

/-- Coefficient of `X^r` in `∏ a, (1 + C (f a) * X)` equals the `r`-th elementary symmetric
polynomial `(Finset.univ.val.map f).esymm r`. -/
theorem coeff_prod_one_add_X {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → A) (r : ℕ) :
    (∏ a : σ, (1 + Polynomial.C (f a) * Polynomial.X)).coeff r = (Finset.univ.val.map f).esymm r := by
  have hgen : ∀ (s : Finset σ) (r : ℕ),
      (∏ a ∈ s, (1 + Polynomial.C (f a) * Polynomial.X)).coeff r =
        ∑ t ∈ s.powersetCard r, ∏ a ∈ t, f a := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro r; cases r with
      | zero => simp [Polynomial.coeff_one]
      | succ r' => rw [Finset.prod_empty, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero r'), Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
    | insert a s ha ih =>
      intro r
      rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
      cases r with
      | zero => simp [ih 0]
      | succ r' =>
        rw [Polynomial.coeff_X_mul, ih (r' + 1), ih r', Finset.powersetCard_succ_insert ha,
          Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 => by
            rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
            exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))),
          Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq => by
            have h1 : a ∉ u₁ := fun h => ha ((Finset.mem_powersetCard.mp hu₁).1 h)
            have h2 : a ∉ u₂ := fun h => ha ((Finset.mem_powersetCard.mp hu₂).1 h)
            have := congrArg (fun v => v.erase a) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this),
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.prod_insert (fun h => ha ((Finset.mem_powersetCard.mp hu).1 h))]
  rw [hgen Finset.univ r, ← MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℤ r f,
    MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_prod]; simp

/-- `C(2a, 2b + 1) ≡ 0 (mod 2)` for all `a, b : ℕ`. -/
theorem choose_even_odd_zmod2 (a b : ℕ) : (Nat.choose (2 * a) (2 * b + 1) : ZMod 2) = 0 := by
  cases a with
  | zero => simp
  | succ a' =>
    have h := Nat.add_one_mul_choose_eq (2 * a' + 1) (2 * b)
    have h' : (2 * b + 1) * Nat.choose (2 * (a' + 1)) (2 * b + 1) =
        2 * (a' + 1) * Nat.choose (2 * a' + 1) (2 * b) := by
      rw [show 2 * (a' + 1) = 2 * a' + 1 + 1 by omega]; linarith
    have hc := congrArg (fun u : ℕ => (u : ZMod 2)) h'
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, one_mul] at hc
    exact hc

private lemma one_add_X_pow_two_pow (r : ℕ) :
    (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ r) = 1 + Polynomial.X ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, sq, pow_mul, sq]
    calc (1 + Polynomial.X ^ 2 ^ r) * (1 + Polynomial.X ^ 2 ^ r)
        = 1 + (Polynomial.X ^ 2 ^ r + Polynomial.X ^ 2 ^ r) + Polynomial.X ^ 2 ^ r * Polynomial.X ^ 2 ^ r := by ring
      _ = 1 + Polynomial.X ^ 2 ^ r * Polynomial.X ^ 2 ^ r := by rw [char2_add_self, add_zero]

/-- `C(2^r s + 2^r - 1, 2^r s) ≡ 1 (mod 2)` for all `r, s : ℕ`. -/
theorem choose_two_pow_block_zmod2 (r s : ℕ) :
    (Nat.choose (2 ^ r * s + (2 ^ r - 1)) (2 ^ r * s) : ZMod 2) = 1 := by
  have hcancel : ∀ p q : Polynomial (ZMod 2), (1 + Polynomial.X) * p = (1 + Polynomial.X) * q → p = q := by
    intro p q h
    have h0 : (1 + Polynomial.X) * (p - q) = 0 := by rw [mul_sub, h, sub_self]
    refine sub_eq_zero.mp (Polynomial.ext fun n => ?_)
    induction n with
    | zero =>
      have hc := congrArg (fun u : Polynomial (ZMod 2) => u.coeff 0) h0
      simpa [add_mul, Polynomial.coeff_X_mul_zero] using hc
    | succ n ih =>
      have hc := congrArg (fun u : Polynomial (ZMod 2) => u.coeff (n + 1)) h0
      simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_zero, ih, add_zero] at hc
      exact hc
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hgeom : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ r - 1) =
      ∑ j ∈ Finset.range (2 ^ r), Polynomial.X ^ j := by
    apply hcancel
    rw [← pow_succ', show 2 ^ r - 1 + 1 = 2 ^ r by omega, one_add_X_pow_two_pow,
      add_mul, one_mul, Finset.mul_sum]
    simp_rw [← pow_succ']
    have hsplit : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_rhs => rw [hsplit]
    rw [Finset.sum_range_succ' (fun j => (Polynomial.X : Polynomial (ZMod 2)) ^ j) (2 ^ r - 1),
      Finset.sum_range_succ (fun j => (Polynomial.X : Polynomial (ZMod 2)) ^ (j + 1)) (2 ^ r - 1),
      ← hsplit, pow_zero]
    calc 1 + Polynomial.X ^ 2 ^ r
        = 1 + Polynomial.X ^ 2 ^ r +
          ((∑ k ∈ Finset.range (2 ^ r - 1), Polynomial.X ^ (k + 1)) +
            ∑ k ∈ Finset.range (2 ^ r - 1), Polynomial.X ^ (k + 1)) := by rw [char2_add_self, add_zero]
      _ = _ := by ring
  have hpow : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ r * s + (2 ^ r - 1)) =
      (1 + Polynomial.X ^ 2 ^ r) ^ s * ∑ j ∈ Finset.range (2 ^ r), Polynomial.X ^ j := by
    rw [pow_add, pow_mul, one_add_X_pow_two_pow, hgeom]
  have hL : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ r * s + (2 ^ r - 1))).coeff (2 ^ r * s) =
      (Nat.choose (2 ^ r * s + (2 ^ r - 1)) (2 ^ r * s) : ZMod 2) := by
    rw [add_comm (1 : Polynomial (ZMod 2)), add_pow, Polynomial.finsetSum_coeff]
    simp_rw [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (2 ^ r * s) (fun k _ hk => by rw [if_neg hk.symm, zero_mul])
      (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot), if_pos rfl, one_mul]
  have hR : ((1 + Polynomial.X ^ 2 ^ r : Polynomial (ZMod 2)) ^ s *
      ∑ j ∈ Finset.range (2 ^ r), Polynomial.X ^ j).coeff (2 ^ r * s) = 1 := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 0 (fun j hj hj0 => ?_) (fun hnot => absurd (Finset.mem_range.mpr (Nat.two_pow_pos r)) hnot)]
    · rw [pow_zero, mul_one, add_comm (1 : Polynomial (ZMod 2)), add_pow, Polynomial.finsetSum_coeff]
      simp_rw [one_pow, mul_one, ← pow_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single s (fun k _ hks => by
            rw [if_neg (fun he => hks (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) he.symm)), zero_mul])
          (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hnot),
        if_pos rfl, one_mul, Nat.choose_self, Nat.cast_one]
    · rw [Finset.mem_range] at hj
      rw [add_comm (1 : Polynomial (ZMod 2)), add_pow, Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [one_pow, mul_one, ← pow_mul, mul_right_comm, ← pow_add, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow, if_neg ?_, zero_mul]
      intro hdiv
      have hmod := congrArg (· % 2 ^ r) hdiv
      rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
      exact hj0 hmod.symm
  rw [← hL, hpow, hR]

/-- Algebraic Dold splitting lemma over any commutative `ZMod 2`-algebra `R`: if
`w i` is the `(i + 1)`-th coefficient of `(1 + c X)^m (1 + c X + d X^2)^(n + 1)` and
`c ^ (m + 2 * n) = 0` (`n ≥ 1`), then `s_{m + 2n}(w) = (n + 1) • waringPoly c d (m + 2n)`. -/
theorem aeval_sPoly_dold_splitting {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (m n : ℕ) (hn : 1 ≤ n) (c d : R) (hc : c ^ (m + 2 * n) = 0)
    (w : Fin (m + 2 * n) → R)
    (hw : ∀ i : Fin (m + 2 * n), w i =
      ((1 + Polynomial.C c * Polynomial.X) ^ m *
        (1 + Polynomial.C c * Polynomial.X + Polynomial.C d * Polynomial.X ^ 2) ^ (n + 1)).coeff (i.val + 1)) :
    MvPolynomial.aeval w (sPoly (m + 2 * n) {m + 2 * n}) =
      (n + 1 : ZMod 2) • waringPoly c d (m + 2 * n) := by
  let D := m + 2 * n
  let Q := QuadExt R c d
  let ι := QuadExt.inclAlg R c d
  let α := QuadExt.alpha R c d
  let β := QuadExt.beta R c d
  let σ := Fin m ⊕ (Fin (n + 1) × Bool)
  let t : σ → Q := Sum.elim (fun _ => ι c) (fun p => if p.2 then β else α)
  have hprod_poly : ∏ a : σ, (1 + Polynomial.C (t a) * Polynomial.X) =
      Polynomial.map ι.toRingHom
        ((1 + Polynomial.C c * Polynomial.X) ^ m *
          (1 + Polynomial.C c * Polynomial.X + Polynomial.C d * Polynomial.X ^ 2) ^ (n + 1)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    have h1 : ∏ _ : Fin m, (1 + Polynomial.C (ι c) * Polynomial.X) =
        (1 + Polynomial.C (ι c) * Polynomial.X) ^ m := by simp
    have h2 : ∀ _ : Fin (n + 1), ∏ b : Bool, (1 + Polynomial.C (if b then β else α) * Polynomial.X) =
        1 + Polynomial.C (ι c) * Polynomial.X + Polynomial.C (ι d) * Polynomial.X ^ 2 := fun _ => by
      rw [Fintype.prod_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      calc (1 + Polynomial.C β * Polynomial.X) * (1 + Polynomial.C α * Polynomial.X)
          = 1 + Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) * Polynomial.X ^ 2 := by
            simp only [map_add, map_mul]; ring
        _ = 1 + Polynomial.C (ι c) * Polynomial.X + Polynomial.C (ι d) * Polynomial.X ^ 2 := by
            rw [QuadExt.alpha_add_beta, QuadExt.alpha_mul_beta]
    simp only [t, Sum.elim_inl, Sum.elim_inr]
    rw [h1, Finset.prod_congr rfl fun x _ => h2 x, Finset.prod_const, Finset.card_fin]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X]
  have hsw_t : ∀ i : Fin D, ι (w i) = (Finset.univ.val.map t).esymm (i.val + 1) := fun i => by
    rw [← coeff_prod_one_add_X t, hprod_poly, Polynomial.coeff_map, hw i]; rfl
  apply QuadExt.inclAlg_injective (c := c) (d := d)
  have hcomp : ι (MvPolynomial.aeval w (sPoly D {D})) =
      MvPolynomial.aeval (fun i : Fin D => (Finset.univ.val.map t).esymm (i.val + 1)) (sPoly D {D}) :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext
      (f := ι.comp (MvPolynomial.aeval w))
      (g := MvPolynomial.aeval fun i : Fin D => (Finset.univ.val.map t).esymm (i.val + 1))
      fun i => by simp [hsw_t i]) (sPoly D {D})
  rw [hcomp, sPoly_aeval_roots D {D} (by simp) t, monomialSymm_singleton σ (by omega : 0 < D),
    map_sum]
  simp_rw [map_pow, MvPolynomial.aeval_X]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL1 : ∑ _ : Fin m, ι c ^ D = 0 := by simp [← map_pow, show c ^ D = 0 from hc]
  have hL2 : ∑ _ : Fin (n + 1), ∑ b : Bool, (if b then β else α) ^ D =
      (n + 1 : ZMod 2) • (α ^ D + β ^ D) := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm (β ^ D),
      Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_add, Nat.cast_one]
  simp only [t, Sum.elim_inl, Sum.elim_inr]
  rw [hL1, hL2, zero_add, show α ^ D + β ^ D = ι (waringPoly c d D) from alpha_pow_add_beta_pow c d D,
    map_smul]

/-- Concrete witness in `𝔽₄ = QuadExt (ZMod 2) 1 1`: the roots `α` and `β` are distinct,
satisfy `α + β = 1` and `α * β = 1`, and `α³ + β³ = 0`. -/
lemma quadExt_zmod2_sanity :
    QuadExt.alpha (ZMod 2) 1 1 ≠ QuadExt.beta (ZMod 2) 1 1 ∧
    QuadExt.alpha (ZMod 2) 1 1 + QuadExt.beta (ZMod 2) 1 1 = 1 ∧
    QuadExt.alpha (ZMod 2) 1 1 * QuadExt.beta (ZMod 2) 1 1 = 1 ∧
    QuadExt.alpha (ZMod 2) 1 1 ^ 3 + QuadExt.beta (ZMod 2) 1 1 ^ 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp [QuadExt.alpha, QuadExt.beta] at hre
  · rw [QuadExt.alpha_add_beta, map_one]
  · rw [QuadExt.alpha_mul_beta, map_one]
  · rw [alpha_pow_add_beta_pow, show waringPoly (1 : ZMod 2) 1 3 = 0 by decide, map_zero]

end SymmetryPhysics.Topology.GeometricBordism.ThomGenerators
