/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible

/-!
# Minimal Abelian TQFTs `𝒜^{M, p}`, Modularity, Gauss Sums, & Condensation Defects

Formalizes the algebraic and modular structure of minimal Abelian TQFTs `𝒜^{M, p}` and their
condensation / stacking relation to the finite Abelian SymTFT `Z(Vec_{ℤ_M})`:
1. **Minimal Abelian TQFT Data & Braiding (`𝒜^{M, p}`):** Symmetric bicharacter braiding
   `B_{M,p}(a, b) = exp(2π i p a b / M)`, full topological spin `θ_{M,p}(a) = exp(2π i p a² / M)`,
   and for odd `M` the bosonic half-normalized spin `θ^{1/2}_{M,p}(a) = exp(2π i p · 2⁻¹ a² / M)`
   satisfying the exact ribbon identity `θ^{1/2}(a + b) = θ^{1/2}(a) θ^{1/2}(b) B(a, b)`.
2. **Modularity & Unitary `S`-Matrix:** For all `M ≥ 1` with `gcd(|p|, M) = 1`, the modular
   `S`-matrix `S_{a,b} = M^{-1/2} B_{M,p}(a, b)` is symmetric and unitary (`Sᴴ S = S Sᴴ = 1`),
   satisfies `S² = C` (charge conjugation) and `S⁴ = 1`, and has nondegenerate braiding.
3. **Quadratic Gauss Sum Norm:** For odd `M ≥ 1` with `gcd(|p|, M) = 1`, the quadratic Gauss sum
   `G(M, p) = ∑_{a ∈ ℤ_M} θ^{1/2}_{M,p}(a)` satisfies `|G(M, p)|² = M` and `‖G(M, p)‖ = √M`, so
   the chiral central charge phase `τ = G(M, p) / √M` lies on the unit circle (`‖τ‖ = 1`).
4. **Stacking Equivalence `𝒜^{M, p} ⊠ 𝒜^{M, -p} ≃ Z(Vec_{ℤ_M})` & Condensation Algebra:**
   Explicit braided additive isomorphism `(a, b) ↦ (a - b, p · 2⁻¹ (a + b))` preserving spin and
   braiding and carrying the diagonal subgroup `Δ = {(a, a)}` onto the pure magnetic bosonic
   Lagrangian algebra `{(0, m)}`, together with the idempotent condensation projector `C_M` and
   the invertibility equivalence `M = 1 ↔ Subsingleton (ZMod M) ↔ S = 1 ↔ C_M = 1`.
5. **Bridge to ABJ Rational Axial Defects:** Every odd-order `ABJDefect` canonically yields
   `M = abjEffectiveOrder d.N d.kABJ` and `p = d.kABJ / gcd(d.N, |d.kABJ|)` with `gcd(|p|, M) = 1`,
   attaching a modular `𝒜^{M, p}` that is trivial iff `d.naiveGaugeInvariant`, instantiated on
   QED axial defects (`N = 3, 5`, `k = 2`) and anomaly-free `U(1)_{B-L}` (`k = 0`).
-/

namespace EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.GeneralizedSymmetries

open EverythingIsALie.Gauge
open scoped Matrix

/-! ### Local `zmodPhase` & Modular Arithmetic Helpers -/

private lemma zmodPhase_zero' (M : ℕ) : zmodPhase M 0 = 1 := by simp [zmodPhase]
private lemma zmodPhase_add' {M : ℕ} (hM : 1 ≤ M) (a b : ZMod M) :
    zmodPhase M (a + b) = zmodPhase M a * zmodPhase M b := by
  simpa [zmodBicharacter] using (zmodBicharacter_spec hM).add_left a b 1
private lemma zmodPhase_star' {M : ℕ} (hM : 1 ≤ M) (a : ZMod M) :
    star (zmodPhase M a) = zmodPhase M (-a) := by
  simpa [zmodBicharacter] using (zmodBicharacter_spec hM).star_eq a 1
private lemma zmodPhase_mul_star' {M : ℕ} (hM : 1 ≤ M) (a : ZMod M) :
    zmodPhase M a * star (zmodPhase M a) = 1 := by
  rw [zmodPhase_star' hM, ← zmodPhase_add' hM, add_neg_cancel, zmodPhase_zero']
private lemma zmodPhase_eq_one_iff' {M : ℕ} (hM : 1 ≤ M) (a : ZMod M) :
    zmodPhase M a = 1 ↔ a = 0 := by
  have : NeZero M := ⟨by omega⟩
  refine ⟨fun ha => (zmodBicharacter_spec hM).nondegen a (fun b => ?_),
    by rintro rfl; exact zmodPhase_zero' M⟩
  have hpow : ∀ n : ℕ, zmodPhase M ((n : ZMod M) * a) = (zmodPhase M a) ^ n := fun n => by
    induction n with
    | zero => simp [zmodPhase_zero']
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, zmodPhase_add' hM, ih, pow_succ]
  unfold zmodBicharacter
  rw [mul_comm, ← ZMod.natCast_zmod_val b, hpow, ha, one_pow]

/-- If `gcd(|p|, M) = 1`, then `(p : ZMod M)` is a unit in `ZMod M`. -/
theorem intCast_isUnit_of_coprime {M : ℕ} {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    IsUnit (p : ZMod M) := by
  have hu : IsUnit ((p.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime p.natAbs M).mpr hcop
  rcases Int.natAbs_eq p with hp | hp
  · have hcast : (p : ZMod M) = ((p.natAbs : ℕ) : ZMod M) := by
      simpa using congrArg (Int.cast : ℤ → ZMod M) hp
    rwa [hcast]
  · have hcast : (p : ZMod M) = -((p.natAbs : ℕ) : ZMod M) := by
      simpa using congrArg (Int.cast : ℤ → ZMod M) hp
    rw [hcast]; exact hu.neg

/-! ### 1. Minimal Abelian TQFT Data & Braiding (`𝒜^{M, p}`) -/

/-- Canonical inverse of `2` in `ZMod M` when `M` is odd: `(M + 1) / 2 mod M`. -/
def invTwo (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)
theorem two_mul_invTwo {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * invTwo M = 1 := by
  rcases hodd with ⟨k, rfl⟩
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  unfold invTwo
  rw [hdiv, show (2 : ZMod (2 * k + 1)) = ((2 : ℕ) : ZMod (2 * k + 1)) by norm_num,
    ← Nat.cast_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
theorem invTwo_mul_two {M : ℕ} (hodd : Odd M) : invTwo M * (2 : ZMod M) = 1 := by
  rw [mul_comm, two_mul_invTwo hodd]

/-- Mutual braiding `B_{M,p}(a, b) = exp(2π i p a b / M)` of the minimal Abelian TQFT `𝒜^{M, p}`. -/
noncomputable def tqftBraiding (M : ℕ) (p : ℤ) (a b : ZMod M) : ℂ :=
  zmodPhase M ((p : ZMod M) * a * b)
/-- Quadratic spin `θ_{M,p}(a) = exp(2π i p a² / M)` defined on `ZMod M` for every `M ≥ 1`. -/
noncomputable def tqftSpin (M : ℕ) (p : ℤ) (a : ZMod M) : ℂ :=
  zmodPhase M ((p : ZMod M) * a * a)
/-- Bosonic half-normalized topological spin `θ^{1/2}_{M,p}(a) = exp(2π i p · 2⁻¹ a² / M)` for odd `M`. -/
noncomputable def tqftHalfSpin (M : ℕ) (p : ℤ) (a : ZMod M) : ℂ :=
  zmodPhase M ((p : ZMod M) * invTwo M * a * a)

theorem tqftHalfSpin_zero (M : ℕ) (p : ℤ) : tqftHalfSpin M p 0 = 1 := by
  simp [tqftHalfSpin, zmodPhase_zero']
theorem tqftHalfSpin_neg (M : ℕ) (p : ℤ) (a : ZMod M) :
    tqftHalfSpin M p (-a) = tqftHalfSpin M p a := by
  unfold tqftHalfSpin; congr 1; ring
theorem tqftSpin_add {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a b : ZMod M) :
    tqftSpin M p (a + b) = tqftSpin M p a * tqftSpin M p b * tqftBraiding M p a b ^ 2 := by
  unfold tqftSpin tqftBraiding
  rw [sq, ← zmodPhase_add' hM, ← zmodPhase_add' hM, ← zmodPhase_add' hM]; congr 1; ring
/-- **Exact Ribbon Identity for Odd `M`:** `θ^{1/2}(a + b) = θ^{1/2}(a) θ^{1/2}(b) B(a, b)`. -/
theorem tqftHalfSpin_add {M : ℕ} (hM : 1 ≤ M) (hodd : Odd M) (p : ℤ) (a b : ZMod M) :
    tqftHalfSpin M p (a + b) =
      tqftHalfSpin M p a * tqftHalfSpin M p b * tqftBraiding M p a b := by
  unfold tqftHalfSpin tqftBraiding
  rw [← zmodPhase_add' hM, ← zmodPhase_add' hM]
  congr 1; linear_combination (p : ZMod M) * a * b * two_mul_invTwo hodd
theorem tqftHalfSpin_sq {M : ℕ} (hM : 1 ≤ M) (hodd : Odd M) (p : ℤ) (a : ZMod M) :
    tqftHalfSpin M p a ^ 2 = tqftSpin M p a := by
  unfold tqftHalfSpin tqftSpin
  rw [sq, ← zmodPhase_add' hM]
  congr 1; linear_combination (p : ZMod M) * a * a * two_mul_invTwo hodd
theorem tqftHalfSpin_two_mul {M : ℕ} (hodd : Odd M) (p : ℤ) (a : ZMod M) :
    tqftHalfSpin M (2 * p) a = tqftSpin M p a := by
  unfold tqftHalfSpin tqftSpin
  congr 1; push_cast; linear_combination (p : ZMod M) * a * a * two_mul_invTwo hodd

/-- When `gcd(|p|, M) = 1`, `tqftBraiding M p` is a nondegenerate symmetric unitary bicharacter. -/
theorem tqftBraiding_isNondegenSymmBicharacter {M : ℕ} (hM : 1 ≤ M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) :
    IsNondegenSymmBicharacter (tqftBraiding M p) where
  zero_left b := by simp [tqftBraiding, zmodPhase_zero']
  add_left a b c := by unfold tqftBraiding; rw [← zmodPhase_add' hM]; congr 1; ring
  symm a b := by unfold tqftBraiding; congr 1; ring
  star_eq a b := by unfold tqftBraiding; rw [zmodPhase_star' hM]; congr 1; ring
  nondegen a ha := by
    have h1 : (p : ZMod M) * a = 0 := by
      have h := ha 1; unfold tqftBraiding at h; rw [mul_one] at h
      exact (zmodPhase_eq_one_iff' hM _).mp h
    rcases intCast_isUnit_of_coprime hcop with ⟨u, hu⟩
    have hinv : ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (p : ZMod M) = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc a = (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (p : ZMod M)) * a := by rw [hinv, one_mul]
      _ = ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * a) := by rw [mul_assoc]
      _ = 0 := by rw [h1, mul_zero]

/-- **Nondegenerate Braiding:** For `gcd(|p|, M) = 1`, an anyon `a` braids trivially with all
anyons iff `a = 0`. -/
theorem tqftBraiding_nondegen {M : ℕ} (hM : 1 ≤ M) {p : ℤ} (hcop : Nat.Coprime p.natAbs M)
    (a : ZMod M) : (∀ b : ZMod M, tqftBraiding M p a b = 1) ↔ a = 0 :=
  ⟨(tqftBraiding_isNondegenSymmBicharacter hM hcop).nondegen a, by
    rintro rfl b; exact (tqftBraiding_isNondegenSymmBicharacter hM hcop).zero_left b⟩

/-! ### 2. Modularity & Unitary `S`-Matrix -/

/-- Normalized modular `S`-matrix `S_{a,b} = M^{-1/2} B_{M,p}(a, b)` of `𝒜^{M, p}`. -/
noncomputable def sMatrix (M : ℕ) (p : ℤ) : Matrix (ZMod M) (ZMod M) ℂ :=
  Matrix.of (fun a b => ((Real.sqrt M : ℂ)⁻¹) * tqftBraiding M p a b)
/-- Charge-conjugation permutation matrix `C_{a,b} = δ_{a + b, 0}` on `ZMod M`. -/
def chargeConjMatrix (M : ℕ) : Matrix (ZMod M) (ZMod M) ℂ :=
  Matrix.of (fun a b => if a + b = 0 then 1 else 0)
theorem sMatrix_transpose (M : ℕ) (p : ℤ) : (sMatrix M p)ᵀ = sMatrix M p := by
  ext a b; simp only [Matrix.transpose_apply, sMatrix, Matrix.of_apply, tqftBraiding]; congr 2; ring
private lemma sqrt_inv_mul_self_mul_card {M : ℕ} [NeZero M] :
    ((Real.sqrt M : ℂ)⁻¹) * ((Real.sqrt M : ℂ)⁻¹) * (M : ℂ) = 1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsq : ((Real.sqrt M : ℂ)) ^ 2 = (M : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg M)
  have hsqrt0 : (Real.sqrt M : ℂ) ≠ 0 := fun h => hM0 (by rw [← hsq, h, zero_pow (by decide)])
  field_simp [hsqrt0]; exact hsq.symm

/-- **Unitarity of the Modular `S`-Matrix:** `Sᴴ S = 1` and `S Sᴴ = 1` for all `M ≥ 1` with
`gcd(|p|, M) = 1`. -/
theorem sMatrix_unitary {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    (sMatrix M p)ᴴ * sMatrix M p = 1 ∧ sMatrix M p * (sMatrix M p)ᴴ = 1 := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hχ := tqftBraiding_isNondegenSymmBicharacter hM hcop
  have hstar_sqrt : star ((Real.sqrt M : ℂ)⁻¹) = (Real.sqrt M : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hleft : (sMatrix M p)ᴴ * sMatrix M p = 1 := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ b : ZMod M, (sMatrix M p)ᴴ a b * sMatrix M p b c =
        (((Real.sqrt M : ℂ)⁻¹) * ((Real.sqrt M : ℂ)⁻¹)) * tqftBraiding M p (c - a) b := fun b => by
      simp only [Matrix.conjTranspose_apply, sMatrix, Matrix.of_apply, star_mul', hstar_sqrt]
      have h1 : star (tqftBraiding M p b a) * tqftBraiding M p b c =
          tqftBraiding M p (c - a) b := by
        rw [hχ.symm b a, hχ.star_eq, hχ.symm b c, sub_eq_add_neg, hχ.add_left, mul_comm]
      rw [← h1]; ring
    simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
    by_cases hac : a = c
    · subst hac; simp [sqrt_inv_mul_self_mul_card]
    · have hne : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
      simp only [hac, hne, ite_false, mul_zero]
  have hright : sMatrix M p * (sMatrix M p)ᴴ = 1 := by
    have htr := congrArg Matrix.transpose hleft
    rw [Matrix.transpose_mul, Matrix.transpose_one, sMatrix_transpose] at htr
    have hct : ((sMatrix M p)ᴴ)ᵀ = (sMatrix M p)ᴴ := by
      ext a b; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
      rw [show sMatrix M p a b = sMatrix M p b a by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (sMatrix_transpose M p) b) a]
    rwa [hct] at htr
  exact ⟨hleft, hright⟩

/-- **Charge-Conjugation Relation:** `S² = C` where `C_{a,b} = δ_{a + b, 0}`. -/
theorem sMatrix_sq_eq_chargeConj {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    sMatrix M p * sMatrix M p = chargeConjMatrix M := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hχ := tqftBraiding_isNondegenSymmBicharacter hM hcop
  ext a c
  simp only [Matrix.mul_apply, sMatrix, chargeConjMatrix, Matrix.of_apply]
  have hterm : ∀ b : ZMod M,
      (((Real.sqrt M : ℂ)⁻¹) * tqftBraiding M p a b) *
        (((Real.sqrt M : ℂ)⁻¹) * tqftBraiding M p b c) =
      (((Real.sqrt M : ℂ)⁻¹) * ((Real.sqrt M : ℂ)⁻¹)) * tqftBraiding M p (a + c) b := fun b => by
    rw [hχ.add_left, hχ.symm b c]; ring
  simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
  by_cases h0 : a + c = 0
  · simp [h0, sqrt_inv_mul_self_mul_card]
  · simp [h0]

theorem chargeConjMatrix_sq {M : ℕ} [NeZero M] :
    chargeConjMatrix M * chargeConjMatrix M = 1 := by
  ext a c
  simp only [Matrix.mul_apply, chargeConjMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-a)]
  · by_cases hac : a = c
    · subst hac; simp
    · have hne : -a + c ≠ 0 := fun h => hac (by linear_combination -h)
      simp [hac, hne]
  · intro b _ hb
    have hne : a + b ≠ 0 := fun h => hb (eq_neg_of_add_eq_zero_right h)
    simp [hne]
  · simp

/-- **Order-4 Modular Relation:** `S⁴ = 1`. -/
theorem sMatrix_pow_four {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    (sMatrix M p) ^ 4 = 1 := by
  have hsq := sMatrix_sq_eq_chargeConj (M := M) hcop
  calc (sMatrix M p) ^ 4
      = (sMatrix M p * sMatrix M p) * (sMatrix M p * sMatrix M p) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = chargeConjMatrix M * chargeConjMatrix M := by rw [hsq]
    _ = 1 := chargeConjMatrix_sq

/-! ### 3. Quadratic Gauss Sum Norm & Chiral Central Charge Phase -/

/-- Quadratic Gauss sum `G(M, p) = ∑_{a ∈ ℤ_M} θ^{1/2}_{M,p}(a)` for odd `M`. -/
noncomputable def gaussSum (M : ℕ) [NeZero M] (p : ℤ) : ℂ := ∑ a : ZMod M, tqftHalfSpin M p a
/-- Full-spin quadratic Gauss sum `∑_{a ∈ ℤ_M} θ_{M,p}(a)`. -/
noncomputable def fullSpinGaussSum (M : ℕ) [NeZero M] (p : ℤ) : ℂ := ∑ a : ZMod M, tqftSpin M p a
/-- Normalized chiral central charge phase `τ(M, p) = G(M, p) / √M`. -/
noncomputable def chiralCentralPhase (M : ℕ) [NeZero M] (p : ℤ) : ℂ :=
  gaussSum M p / (Real.sqrt M : ℂ)

/-- **Quadratic Gauss Sum Norm-Squared:** `|G(M, p)|² = M` for odd `M ≥ 1` and `gcd(|p|, M) = 1`. -/
theorem gaussSum_normSq {M : ℕ} [NeZero M] (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : Complex.normSq (gaussSum M p) = (M : ℝ) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hχ := tqftBraiding_isNondegenSymmBicharacter hM hcop
  have hC : (Complex.normSq (gaussSum M p) : ℂ) = (M : ℂ) := by
    rw [← Complex.mul_conj]
    change gaussSum M p * star (gaussSum M p) = (M : ℂ)
    unfold gaussSum; rw [star_sum, Finset.sum_mul_sum]
    have hreindex :
        ∑ a : ZMod M, ∑ b : ZMod M, tqftHalfSpin M p a * star (tqftHalfSpin M p b) =
        ∑ b : ZMod M, ∑ c : ZMod M, tqftHalfSpin M p (b + c) * star (tqftHalfSpin M p b) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ =>
        (Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)).symm
    have hrib : ∀ b c : ZMod M,
        tqftHalfSpin M p (b + c) * star (tqftHalfSpin M p b) =
        tqftHalfSpin M p c * tqftBraiding M p c b := fun b c => by
      rw [tqftHalfSpin_add hM hodd p b c, hχ.symm b c]
      have hunit : tqftHalfSpin M p b * star (tqftHalfSpin M p b) = 1 := zmodPhase_mul_star' hM _
      linear_combination (tqftHalfSpin M p c * tqftBraiding M p c b) * hunit
    rw [hreindex]; simp_rw [hrib]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
    rw [Finset.sum_eq_single (0 : ZMod M)]
    · simp [tqftHalfSpin_zero]
    · intro c _ hc; simp [hc]
    · simp
  exact_mod_cast hC

theorem gaussSum_norm {M : ℕ} [NeZero M] (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : ‖gaussSum M p‖ = Real.sqrt M := by
  have hsq : ‖gaussSum M p‖ ^ 2 = (M : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]; exact gaussSum_normSq hodd hcop
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

theorem gaussSum_ne_zero {M : ℕ} [NeZero M] (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : gaussSum M p ≠ 0 := by
  intro h0
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have := gaussSum_normSq hodd hcop; rw [h0, map_zero] at this; linarith

theorem chiralCentralPhase_norm {M : ℕ} [NeZero M] (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : ‖chiralCentralPhase M p‖ = 1 := by
  unfold chiralCentralPhase
  have hpos : 0 < Real.sqrt M :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  rw [norm_div, gaussSum_norm hodd hcop, Complex.norm_of_nonneg (le_of_lt hpos),
    div_self (ne_of_gt hpos)]

theorem fullSpinGaussSum_normSq {M : ℕ} [NeZero M] (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : Complex.normSq (fullSpinGaussSum M p) = (M : ℝ) := by
  have hcop2 : Nat.Coprime (2 * p).natAbs M := by
    rw [Int.natAbs_mul]; exact (Nat.coprime_two_left.mpr hodd).mul_left hcop
  have heq : fullSpinGaussSum M p = gaussSum M (2 * p) :=
    Finset.sum_congr rfl fun a _ => (tqftHalfSpin_two_mul hodd p a).symm
  rw [heq]; exact gaussSum_normSq hodd hcop2

/-! ### 4. Stacking Equivalence `𝒜^{M, p} ⊠ 𝒜^{M, -p} ≃ Z(Vec_{ℤ_M})` & Condensation Algebra -/

/-- Stacked topological spin on `𝒜^{M, p} ⊠ 𝒜^{M, -p}`. -/
noncomputable def stackedSpin (M : ℕ) (p : ℤ) (x : ZMod M × ZMod M) : ℂ :=
  tqftHalfSpin M p x.1 * tqftHalfSpin M (-p) x.2
/-- Stacked mutual braiding on `𝒜^{M, p} ⊠ 𝒜^{M, -p}`. -/
noncomputable def stackedBraiding (M : ℕ) (p : ℤ) (x y : ZMod M × ZMod M) : ℂ :=
  tqftBraiding M p x.1 y.1 * tqftBraiding M (-p) x.2 y.2
/-- Diagonal anyon subgroup `Δ = {(a, a) | a ∈ ℤ_M}` inside `𝒜^{M, p} ⊠ 𝒜^{M, -p}`. -/
def diagonalSubgroup (M : ℕ) : AddSubgroup (ZMod M × ZMod M) where
  carrier := { x | x.1 = x.2 }
  zero_mem' := rfl
  add_mem' := fun h₁ h₂ => by simpa [Prod.fst_add, Prod.snd_add] using congrArg₂ (· + ·) h₁ h₂
  neg_mem' := fun h => by simpa using congrArg Neg.neg h
/-- Pure magnetic Lagrangian subgroup `{(0, m) | m ∈ ℤ_M}` inside `Z(Vec_{ℤ_M})`. -/
def pureMagneticSubgroup (M : ℕ) : AddSubgroup (LineCharge M) where
  carrier := { x | x.1 = 0 }
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb => by
    change a.1 = 0 at ha; change b.1 = 0 at hb; change a.1 + b.1 = 0; rw [ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    change a.1 = 0 at ha; change -a.1 = 0; rw [ha, neg_zero]

theorem pureMagneticSubgroup_isLagrangian {M : ℕ} (hM : 1 ≤ M) :
    IsLagrangianAlgebra M (pureMagneticSubgroup M) := by
  have : NeZero M := ⟨by omega⟩
  refine ⟨fun x hx => by change x.1 = 0 at hx; simp [topologicalSpin, hx, zmodPhase_zero'], ?_⟩
  let e : pureMagneticSubgroup M ≃ ZMod M :=
    ⟨fun x => x.1.2, fun m => ⟨(0, m), rfl⟩,
     fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext (by simpa [pureMagneticSubgroup] using h.symm) rfl),
     fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- Explicit additive equivalence `𝒜^{M, p} ⊠ 𝒜^{M, -p} ≃+ Z(Vec_{ℤ_M})` sending
`(a, b) ↦ (a - b, p · 2⁻¹ (a + b))`. -/
noncomputable def stackEquivSymTFT {M : ℕ} (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : (ZMod M × ZMod M) ≃+ LineCharge M :=
  let u : (ZMod M)ˣ := (intCast_isUnit_of_coprime hcop).unit
  let pInv : ZMod M := (u⁻¹ : (ZMod M)ˣ)
  { toFun := fun x => (x.1 - x.2, (p : ZMod M) * invTwo M * (x.1 + x.2))
    invFun := fun y => (invTwo M * y.1 + pInv * y.2, pInv * y.2 - invTwo M * y.1)
    left_inv := fun ⟨a, b⟩ => by
      have h2 := two_mul_invTwo hodd
      have hu : pInv * (p : ZMod M) = 1 := by
        rw [← (intCast_isUnit_of_coprime hcop).unit_spec]; exact_mod_cast Units.inv_mul u
      apply Prod.ext <;> dsimp
      · linear_combination a * h2 + invTwo M * (a + b) * hu
      · linear_combination b * h2 + invTwo M * (a + b) * hu
    right_inv := fun ⟨e, m⟩ => by
      have h2 := two_mul_invTwo hodd
      have hu : (p : ZMod M) * pInv = 1 := by
        rw [← (intCast_isUnit_of_coprime hcop).unit_spec]; exact_mod_cast Units.mul_inv u
      apply Prod.ext <;> dsimp
      · linear_combination e * h2
      · linear_combination m * hu + (p : ZMod M) * pInv * m * h2
    map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring }

/-- `stackEquivSymTFT` preserves topological spin on the nose. -/
theorem stackEquivSymTFT_preserves_spin {M : ℕ} (hM : 1 ≤ M) (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) (x : ZMod M × ZMod M) :
    topologicalSpin M (stackEquivSymTFT hodd hcop x) = stackedSpin M p x := by
  unfold topologicalSpin stackedSpin tqftHalfSpin stackEquivSymTFT
  dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← zmodPhase_add' hM]; congr 1; push_cast; ring

/-- `stackEquivSymTFT` preserves mutual braiding on the nose. -/
theorem stackEquivSymTFT_preserves_braiding {M : ℕ} (hM : 1 ≤ M) (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) (x y : ZMod M × ZMod M) :
    symtftBraiding M (stackEquivSymTFT hodd hcop x) (stackEquivSymTFT hodd hcop y) =
      stackedBraiding M p x y := by
  unfold symtftBraiding stackedBraiding tqftBraiding stackEquivSymTFT
  dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← zmodPhase_add' hM]; congr 1; push_cast
  linear_combination (p : ZMod M) * (x.1 * y.1 - x.2 * y.2) * two_mul_invTwo hodd

/-- `stackEquivSymTFT` maps the diagonal condensation algebra `Δ = {(a, a)}` onto the pure
magnetic bosonic Lagrangian algebra `{(0, m)}` of `Z(Vec_{ℤ_M})`. -/
theorem stackEquivSymTFT_map_diagonal {M : ℕ} (hodd : Odd M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) :
    AddSubgroup.map (stackEquivSymTFT hodd hcop).toAddMonoidHom (diagonalSubgroup M) =
      pureMagneticSubgroup M := by
  ext ⟨e, m⟩
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    change a = b at hab
    have hf : a - b = e := congrArg Prod.fst heq
    change e = 0; rw [← hf, hab, sub_self]
  · intro hm; change e = 0 at hm; subst hm
    let u : (ZMod M)ˣ := (intCast_isUnit_of_coprime hcop).unit
    let pInv : ZMod M := (u⁻¹ : (ZMod M)ˣ)
    refine ⟨(pInv * m, pInv * m), rfl, ?_⟩
    have h2 := two_mul_invTwo hodd
    have hu : (p : ZMod M) * pInv = 1 := by
      rw [← (intCast_isUnit_of_coprime hcop).unit_spec]; exact_mod_cast Units.mul_inv u
    apply Prod.ext
    · change pInv * m - pInv * m = 0; ring
    · change (p : ZMod M) * invTwo M * (pInv * m + pInv * m) = m
      linear_combination m * hu + (p : ZMod M) * pInv * m * h2

/-- Unnormalized condensation matrix `U_{a,b} = 1` and normalized idempotent projector `C_M = (1/M) U`. -/
def unnormCondensation (M : ℕ) : Matrix (ZMod M) (ZMod M) ℂ := Matrix.of (fun _ _ => 1)
noncomputable def condensationMatrix (M : ℕ) : Matrix (ZMod M) (ZMod M) ℂ :=
  Matrix.of (fun _ _ => (1 : ℂ) / (M : ℂ))
theorem unnormCondensation_sq {M : ℕ} [NeZero M] :
    unnormCondensation M * unnormCondensation M = (M : ℂ) • unnormCondensation M := by
  ext a c; simp [Matrix.mul_apply, unnormCondensation, ZMod.card]
theorem condensationMatrix_idempotent {M : ℕ} [NeZero M] :
    condensationMatrix M * condensationMatrix M = condensationMatrix M := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  ext a c
  simp only [Matrix.mul_apply, condensationMatrix, Matrix.of_apply, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hM0]
theorem condensationMatrix_hermitian (M : ℕ) :
    (condensationMatrix M)ᴴ = condensationMatrix M := by
  ext a b; simp [Matrix.conjTranspose_apply, condensationMatrix]

/-- **Invertibility Criterion for `𝒜^{M, p}`:** The minimal Abelian TQFT is trivial (invertible)
iff `M = 1`, equivalently `Subsingleton (ZMod M)`, `sMatrix M p = 1`, or `condensationMatrix M = 1`. -/
theorem abelianTQFT_invertible_iff {M : ℕ} [NeZero M] (p : ℤ) :
    (M = 1 ↔ Subsingleton (ZMod M)) ∧
    (sMatrix M p = 1 ↔ M = 1) ∧
    (condensationMatrix M = 1 ↔ M = 1) := by
  have hsub : M = 1 ↔ Subsingleton (ZMod M) :=
    ⟨by rintro rfl; infer_instance, fun h => by
      have hle : M ≤ 1 := by simpa [ZMod.card] using Fintype.card_le_one_iff_subsingleton.mpr h
      have hpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
      omega⟩
  have hs : sMatrix M p = 1 ↔ M = 1 :=
    ⟨fun h => by
      have h00 := congrFun (congrFun h 0) 0
      simp only [sMatrix, Matrix.of_apply, tqftBraiding, mul_zero, zmodPhase_zero', mul_one,
        Matrix.one_apply_eq] at h00
      have hsqrtR : Real.sqrt M = 1 := by exact_mod_cast inv_eq_one.mp h00
      have hM : (M : ℝ) = 1 := by
        calc (M : ℝ) = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (Nat.cast_nonneg M)).symm
          _ = 1 := by rw [hsqrtR, mul_one]
      exact_mod_cast hM,
    by rintro rfl; ext a b
       rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [sMatrix, tqftBraiding, zmodPhase_zero']⟩
  have hc : condensationMatrix M = 1 ↔ M = 1 :=
    ⟨fun h => by
      have h00 := congrFun (congrFun h 0) 0
      simp only [condensationMatrix, Matrix.of_apply, Matrix.one_apply_eq, one_div] at h00
      exact_mod_cast inv_eq_one.mp h00,
    by rintro rfl; ext a b
       rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [condensationMatrix]⟩
  exact ⟨hsub, hs, hc⟩

/-! ### 5. Bridge to ABJ Rational Axial Defects (`abjEffectiveOrder`) -/

/-- Reduced anomaly level `p = k_ABJ / gcd(N, |k_ABJ|)` associated to an `ABJDefect`. -/
def abjMinimalLevel (d : ABJDefect) : ℤ := d.kABJ / (Nat.gcd d.N d.kABJ.natAbs : ℤ)

/-- For every `ABJDefect`, the reduced level `p` is coprime to `M = abjEffectiveOrder d.N d.kABJ`. -/
theorem abjMinimalLevel_coprime (d : ABJDefect) :
    Nat.Coprime (abjMinimalLevel d).natAbs (abjEffectiveOrder d.N d.kABJ) := by
  set g : ℕ := Nat.gcd d.N d.kABJ.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d.kABJ.natAbs (by have := d.hN; omega)
  have hgdvd_k : (g : ℤ) ∣ d.kABJ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right d.N d.kABJ.natAbs)
  have habs : (abjMinimalLevel d).natAbs * g = d.kABJ.natAbs := by
    simpa [abjMinimalLevel, Int.natAbs_mul] using congrArg Int.natAbs (Int.ediv_mul_cancel hgdvd_k)
  rw [show (abjMinimalLevel d).natAbs = d.kABJ.natAbs / g by rw [← habs, Nat.mul_div_cancel _ hg_pos]]
  exact (Nat.coprime_div_gcd_div_gcd hg_pos).symm

/-- **Canonical Minimal TQFT Package for Odd-Order ABJ Defects:** Every `ABJDefect` with odd
effective order `M = abjEffectiveOrder d.N d.kABJ` determines a modular minimal TQFT `𝒜^{M, p}`
with unitary `S`-matrix, `‖G(M, p)‖ = √M`, braided stacking equivalence
`𝒜^{M, p} ⊠ 𝒜^{M, -p} ≃ Z(Vec_{ℤ_M})` mapping `Δ` onto the pure magnetic Lagrangian algebra,
and triviality iff `d.naiveGaugeInvariant`. -/
theorem abj_minimal_tqft_package (d : ABJDefect) (hodd : Odd (abjEffectiveOrder d.N d.kABJ)) :
    let M := abjEffectiveOrder d.N d.kABJ
    let p := abjMinimalLevel d
    have : NeZero M := ⟨by have := abjEffectiveOrder_pos d.hN d.kABJ; omega⟩
    Nat.Coprime p.natAbs M ∧
    ((sMatrix M p)ᴴ * sMatrix M p = 1 ∧ sMatrix M p * (sMatrix M p)ᴴ = 1) ∧
    ‖gaussSum M p‖ = Real.sqrt M ∧
    (∃ e : (ZMod M × ZMod M) ≃+ LineCharge M,
      (∀ x, topologicalSpin M (e x) = stackedSpin M p x) ∧
      (∀ x y, symtftBraiding M (e x) (e y) = stackedBraiding M p x y) ∧
      AddSubgroup.map e.toAddMonoidHom (diagonalSubgroup M) = pureMagneticSubgroup M ∧
      IsLagrangianAlgebra M (pureMagneticSubgroup M)) ∧
    (M = 1 ↔ d.naiveGaugeInvariant) ∧
    (sMatrix M p = 1 ↔ d.naiveGaugeInvariant) := by
  intro M p
  have hM : 1 ≤ M := abjEffectiveOrder_pos d.hN d.kABJ
  have : NeZero M := ⟨by omega⟩
  have hcop : Nat.Coprime p.natAbs M := abjMinimalLevel_coprime d
  have hinv : M = 1 ↔ d.naiveGaugeInvariant := abj_invertible_iff_dvd d.hN d.kABJ
  exact ⟨hcop, sMatrix_unitary hcop, gaussSum_norm hodd hcop,
    ⟨stackEquivSymTFT hodd hcop, stackEquivSymTFT_preserves_spin hM hodd hcop,
      stackEquivSymTFT_preserves_braiding hM hodd hcop, stackEquivSymTFT_map_diagonal hodd hcop,
      pureMagneticSubgroup_isLagrangian hM⟩,
    hinv, (abelianTQFT_invertible_iff p).2.1.trans hinv⟩

/-! ### 6. Concrete Physical & Counterexample Sanity Checks -/

/-- Concrete witnesses for QED axial defects (`N = 3, 5`, `k = 2`) and anomaly-free `U(1)_{B-L}`
(`k = 0`), plus a non-coprime degeneracy counterexample (`M = 3, p = 3`). -/
theorem abj_minimal_tqft_witnesses :
    let dQED3 : ABJDefect := ⟨3, by omega, 1, by decide, 2⟩
    let dQED5 : ABJDefect := ⟨5, by omega, 1, by decide, 2⟩
    let dBL : ABJDefect := ⟨3, by omega, 1, by decide, 0⟩
    (abjEffectiveOrder dQED3.N dQED3.kABJ = 3 ∧ abjMinimalLevel dQED3 = 2 ∧
      ¬ dQED3.naiveGaugeInvariant ∧ sMatrix 3 2 ≠ 1 ∧
      (sMatrix 3 2)ᴴ * sMatrix 3 2 = 1 ∧ ‖gaussSum 3 2‖ = Real.sqrt 3) ∧
    (abjEffectiveOrder dQED5.N dQED5.kABJ = 5 ∧ abjMinimalLevel dQED5 = 2 ∧
      ¬ dQED5.naiveGaugeInvariant ∧ sMatrix 5 2 ≠ 1 ∧
      (sMatrix 5 2)ᴴ * sMatrix 5 2 = 1 ∧ ‖gaussSum 5 2‖ = Real.sqrt 5) ∧
    (abjEffectiveOrder dBL.N dBL.kABJ = 1 ∧ abjMinimalLevel dBL = 0 ∧
      dBL.naiveGaugeInvariant ∧ sMatrix 1 0 = 1 ∧ gaussSum 1 0 = 1) ∧
    ((∀ b : ZMod 3, tqftBraiding 3 3 (1 : ZMod 3) b = 1) ∧ (1 : ZMod 3) ≠ 0) := by
  have hQED3_non : ¬ (⟨3, by omega, 1, by decide, 2⟩ : ABJDefect).naiveGaugeInvariant := by
    unfold ABJDefect.naiveGaugeInvariant; decide
  have hQED5_non : ¬ (⟨5, by omega, 1, by decide, 2⟩ : ABJDefect).naiveGaugeInvariant := by
    unfold ABJDefect.naiveGaugeInvariant; decide
  have hBL_inv : (⟨3, by omega, 1, by decide, 0⟩ : ABJDefect).naiveGaugeInvariant := by
    unfold ABJDefect.naiveGaugeInvariant; decide
  refine ⟨⟨by decide, by decide, hQED3_non,
      fun hs => by have := (abelianTQFT_invertible_iff (M := 3) 2).2.1.mp hs; omega,
      (sMatrix_unitary (M := 3) (p := 2) (by decide)).1,
      gaussSum_norm (M := 3) ⟨1, rfl⟩ (p := 2) (by decide)⟩,
    ⟨by decide, by decide, hQED5_non,
      fun hs => by have := (abelianTQFT_invertible_iff (M := 5) 2).2.1.mp hs; omega,
      (sMatrix_unitary (M := 5) (p := 2) (by decide)).1,
      gaussSum_norm (M := 5) ⟨2, rfl⟩ (p := 2) (by decide)⟩,
    ⟨by decide, by decide, hBL_inv,
      (abelianTQFT_invertible_iff (M := 1) 0).2.1.mpr rfl,
      by simp [gaussSum, tqftHalfSpin, zmodPhase_zero']⟩,
    ⟨fun b => by
      unfold tqftBraiding
      rw [show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul, zero_mul, zmodPhase_zero'],
     by decide⟩⟩

end EverythingIsALie.TQFT.AbelianTQFT
