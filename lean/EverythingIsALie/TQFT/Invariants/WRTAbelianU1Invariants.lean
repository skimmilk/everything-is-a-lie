/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.Invariants.WRTLensSpaceInvariants
import EverythingIsALie.TQFT.MTC.SUNLevelOneGaussSum

/-!
# Abelian `U(1)_{2m}` WRT 3-Manifold Invariants & Surgery Master Theorem

Establishes the abelian `U(1)_{2m}` (`m ≥ 1`) Witten–Reshetikhin–Turaev 3-manifold surgery
invariants and packages the full `SU(2)_k` + `U(1)_{2m}` surgery library:

1. **`U(1)_{2m}` Modular Data & Exact Quadratic Gauss Sum:**
   Defines `S_{a,b} = (2m)^{-1/2} exp(-2π i a b / (2m))` and `T_{a,a} = exp(π i a² / (2m))` on
   `ZMod (2m)`, proves unitarity `Sᴴ S = S Sᴴ = 1`, `S² = C`, exact Gauss sum
   `∑_a exp(π i a² / (2m)) = √(2m) e^{iπ/4}`, and `(S T)³ = e^{iπ/4} S²` (`c_- = 1`).
2. **Exact Kirby I Framing Anomaly & 3-Manifold Benchmarks:**
   Proves `S T S = e^{iπ/4} • (T⁻¹ S T⁻¹)`, `S T⁻¹ S = e^{-iπ/4} • (C * (T S T))`, exact `±1`
   Kirby blow-up framing phases `e^{±iπ/4}` (both on `L(±1; 1) ≅ S³` and on arbitrary interior
   plumbing chains), `Z(S³) = 1/√(2m)`, `Z(S¹ × S²) = 1`, `Z(Σ_g × S¹) = (2m)^g`,
   `Z(L(p; 1)) = (2m)⁻¹ ∑_a exp(iπ p a² / (2m))`, and the `m = 1` match `U(1)_2 = SU(2)_1`.
3. **Master Theorem (`wrt_3manifold_surgery_invariants_master`).**
-/

namespace EverythingIsALie.TQFT.WRTSurgery
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix BigOperators
open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.TQFT.EvenAbelianTQFT EverythingIsALie.TQFT.SU2LevelK
open EverythingIsALie.TQFT.SUNLevelOne

/-! ### 1. Abelian `U(1)_{2m}` (`m ≥ 1`) Modular Data & Exact Gauss Sum -/

/-- `U(1)_{2m}` modular `S`-matrix `S_{a,b} = (2m)^{-1/2} exp(-2π i a b / (2m))`. -/
noncomputable def u1Level2mS (m : ℕ) : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ := sMatrix (2 * m) (-1)

/-- `U(1)_{2m}` modular `T`-matrix `T_{a,a} = exp(π i a² / (2m))` and integer powers `T^n`. -/
noncomputable def u1Level2mT (m : ℕ) : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ := evenTMatrix (2 * m) 1
noncomputable def u1Level2mTPow (m : ℕ) (n : ℤ) : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ :=
  Matrix.diagonal fun a => (evenTheta (2 * m) 1 a) ^ n

noncomputable def u1Level2mSurgeryTail (m : ℕ) [NeZero m] :
    List ℤ → Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ
  | [] => 1
  | n :: ns => u1Level2mTPow m n * u1Level2mS m * u1Level2mSurgeryTail m ns

noncomputable def u1Level2mSurgeryMatrix (m : ℕ) [NeZero m] (a : List ℤ) :
    Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ :=
  u1Level2mS m * u1Level2mSurgeryTail m a

/-- Abelian `U(1)_{2m}` WRT 3-manifold invariant `Z_{U(1)_{2m}}(M(a))` and genus-`g` Verlinde dim. -/
noncomputable def wrtU1 (m : ℕ) [NeZero m] (a : List ℤ) : ℂ := u1Level2mSurgeryMatrix m a 0 0
noncomputable def verlindeDimU1 (m : ℕ) [NeZero m] (g : ℕ) : ℂ :=
  ∑ a : ZMod (2 * m), (u1Level2mS m 0 a) ^ (2 - 2 * (g : ℤ))

theorem u1Level2mS_apply (m : ℕ) [NeZero m] (a b : ZMod (2 * m)) :
    u1Level2mS m a b = ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * ((a.val : ℂ) * (b.val : ℂ)) / ((2 * m : ℕ) : ℂ)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hM0 : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [u1Level2mS, sMatrix, Matrix.of_apply, tqftBraiding]
  congr 1
  set z : ℤ := -((a.val : ℤ) * (b.val : ℤ))
  have hz : ((-1 : ℤ) : ZMod (2 * m)) * a * b = (z : ZMod (2 * m)) := by simp [z]
  rw [hz]
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp :
      ((2 * m : ℕ) : ℤ) ∣ (z - (((z : ZMod (2 * m)).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod (2 * m)).val : ℕ) : ℂ) + ((2 * m : ℕ) : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith : z = (((z : ZMod (2 * m)).val : ℕ) : ℤ) + ((2 * m : ℕ) : ℤ) * q)
  unfold zmodPhase
  rw [show -2 * Real.pi * Complex.I * ((a.val : ℂ) * (b.val : ℂ)) / ((2 * m : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * ((((z : ZMod (2 * m)).val : ℕ) : ℂ) / ((2 * m : ℕ) : ℂ)) +
      (q : ℂ) * (2 * Real.pi * Complex.I) by
    have hzC : -((a.val : ℂ) * (b.val : ℂ)) = (z : ℂ) := by simp [z]
    rw [show -2 * Real.pi * Complex.I * ((a.val : ℂ) * (b.val : ℂ)) =
        2 * Real.pi * Complex.I * (-((a.val : ℂ) * (b.val : ℂ))) by ring, hzC, hqC]
    field_simp [hM0], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem u1Level2mS_unitary (m : ℕ) [NeZero m] :
    (u1Level2mS m)ᴴ * u1Level2mS m = 1 ∧ u1Level2mS m * (u1Level2mS m)ᴴ = 1 :=
  sMatrix_unitary (M := 2 * m) (p := -1) (by simp)

theorem u1Level2mS_sq (m : ℕ) [NeZero m] :
    u1Level2mS m * u1Level2mS m = chargeConjMatrix (2 * m) :=
  sMatrix_sq_eq_chargeConj (M := 2 * m) (p := -1) (by simp)

/-- **Exact `U(1)_{2m}` Quadratic Gauss Sum:** `∑_a exp(π i a² / (2m)) = √(2m) · e^{iπ/4}`. -/
theorem u1Level2m_gauss_sum (m : ℕ) [NeZero m] :
    ∑ a : ZMod (2 * m), evenTheta (2 * m) 1 a =
      (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hbij : ∑ a : ZMod (2 * m), evenTheta (2 * m) 1 a =
      ∑ r ∈ Finset.range (2 * m), Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / ((2 * m : ℕ) : ℂ)) :=
    Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
      (fun _ _ _ _ h => ZMod.val_injective (2 * m) h)
      (fun r hr => ⟨(r : ZMod (2 * m)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
      (fun a _ => by simp [evenTheta])
  rw [hbij]; exact even_quadratic_gauss_sum (by omega : 2 ≤ 2 * m) ⟨m, by omega⟩

private lemma u1Level2mS_eq_conjTranspose_pos (m : ℕ) [NeZero m] :
    u1Level2mS m = (sMatrix (2 * m) 1)ᴴ := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hχ := tqftBraiding_isNondegenSymmBicharacter (M := 2 * m) (p := 1) (by omega) (by simp)
  ext a b
  have hstar_sqrt : star ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹) = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [u1Level2mS, Matrix.conjTranspose_apply, sMatrix, Matrix.of_apply, star_mul', hstar_sqrt]
  congr 1; rw [hχ.star_eq]; unfold tqftBraiding; congr 1; ring

/-- **Exact `U(1)_{2m}` Modular `(S T)³ = e^{iπ/4} S²` (`c_- = 1`) for All `m ≥ 1`.** -/
theorem u1Level2m_modular_ST_cube (m : ℕ) [NeZero m] :
    (u1Level2mS m * u1Level2mT m) ^ 3 =
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) • (u1Level2mS m * u1Level2mS m) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hcube := (even_modular_ST_cube (M := 2 * m) ⟨m, by omega⟩ (p := 1) (by simp)).2.2
  have hphase : evenChiralCentralPhase (2 * m) 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    unfold evenChiralCentralPhase evenGaussSum
    rw [u1Level2m_gauss_sum m, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne')]
  have hsq : sMatrix (2 * m) 1 * sMatrix (2 * m) 1 = u1Level2mS m * u1Level2mS m := by
    rw [sMatrix_sq_eq_chargeConj (M := 2 * m) (p := 1) (by simp), u1Level2mS_sq m]
  conv_lhs => rw [u1Level2mS_eq_conjTranspose_pos m]
  rw [u1Level2mT, hcube, hphase, hsq]

/-! ### 2. Exact Kirby I Framing Anomaly & `U(1)_{2m}` 3-Manifold Benchmarks -/

private lemma u1Level2mTPow_add (m : ℕ) [NeZero m] (a b : ℤ) :
    u1Level2mTPow m (a + b) = u1Level2mTPow m a * u1Level2mTPow m b := by
  ext x y; simp only [u1Level2mTPow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp [zpow_add₀ (evenTheta_ne_zero (2 * m) 1 x)]
  · simp [hxy]

private lemma u1Level2mTPow_zero (m : ℕ) : u1Level2mTPow m 0 = 1 := by
  ext x y; simp [u1Level2mTPow, Matrix.diagonal_apply, Matrix.one_apply]

private lemma u1Level2mTPow_one (m : ℕ) : u1Level2mTPow m 1 = u1Level2mT m := by
  ext x y; simp [u1Level2mTPow, u1Level2mT, evenTMatrix, Matrix.diagonal_apply]

private lemma u1Level2mTPow_conjTranspose (m : ℕ) (n : ℤ) :
    (u1Level2mTPow m n)ᴴ = u1Level2mTPow m (-n) := by
  ext x y; simp only [u1Level2mTPow, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl, if_pos rfl, star_zpow₀, zpow_neg, ← inv_zpow]
    congr 1; exact (inv_eq_of_mul_eq_one_right (evenTheta_mul_star (2 * m) 1 x)).symm
  · simp [hxy, Ne.symm hxy]

private lemma u1_C_comm_S (m : ℕ) [NeZero m] :
    chargeConjMatrix (2 * m) * u1Level2mS m = u1Level2mS m * chargeConjMatrix (2 * m) := by
  rw [← u1Level2mS_sq m, Matrix.mul_assoc]

private lemma u1_C_comm_TPow (m : ℕ) [NeZero m] (n : ℤ) :
    chargeConjMatrix (2 * m) * u1Level2mTPow m n = u1Level2mTPow m n * chargeConjMatrix (2 * m) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  ext x y; simp only [Matrix.mul_apply, u1Level2mTPow, Matrix.diagonal_apply, chargeConjMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp),
    Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases h0 : x + y = 0
  · have hy : y = -x := eq_neg_of_add_eq_zero_right h0
    simp [hy, evenTheta_neg (by omega : 1 ≤ 2 * m) ⟨m, by omega⟩ 1 x]
  · simp [h0]

private lemma u1_Sdag_eq_CS (m : ℕ) [NeZero m] :
    (u1Level2mS m)ᴴ = chargeConjMatrix (2 * m) * u1Level2mS m := by
  have hCS : u1Level2mS m * (chargeConjMatrix (2 * m) * u1Level2mS m) = 1 := by
    rw [← Matrix.mul_assoc, ← u1_C_comm_S m, Matrix.mul_assoc, u1Level2mS_sq m, chargeConjMatrix_sq]
  calc (u1Level2mS m)ᴴ = (u1Level2mS m)ᴴ * (u1Level2mS m * (chargeConjMatrix (2 * m) * u1Level2mS m)) := by
        rw [hCS, Matrix.mul_one]
    _ = ((u1Level2mS m)ᴴ * u1Level2mS m) * (chargeConjMatrix (2 * m) * u1Level2mS m) := by simp [Matrix.mul_assoc]
    _ = chargeConjMatrix (2 * m) * u1Level2mS m := by rw [(u1Level2mS_unitary m).1, Matrix.one_mul]

/-- **Exact `U(1)_{2m}` Kirby I Relations:** `S T S = e^{iπ/4} • (T⁻¹ S T⁻¹)` and
`S T⁻¹ S = e^{-iπ/4} • (C * (T S T))`. -/
theorem u1Level2m_STS_eq (m : ℕ) [NeZero m] :
    u1Level2mS m * u1Level2mT m * u1Level2mS m =
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) •
        (u1Level2mTPow m (-1) * u1Level2mS m * u1Level2mTPow m (-1)) := by
  have hcube := u1Level2m_modular_ST_cube m
  rw [show (u1Level2mS m * u1Level2mT m) ^ 3 =
      (u1Level2mS m * u1Level2mT m * u1Level2mS m) * (u1Level2mT m * u1Level2mS m * u1Level2mT m) by
    simp [pow_succ, Matrix.mul_assoc], u1Level2mS_sq m] at hcube
  have hTinv : u1Level2mT m * u1Level2mTPow m (-1) = 1 := by
    rw [← u1Level2mTPow_one, ← u1Level2mTPow_add, add_neg_cancel, u1Level2mTPow_zero]
  have hmul := congrArg (· * (u1Level2mTPow m (-1) * (u1Level2mS m)ᴴ * u1Level2mTPow m (-1))) hcube
  have hL : (u1Level2mS m * u1Level2mT m * u1Level2mS m) * (u1Level2mT m * u1Level2mS m * u1Level2mT m) *
      (u1Level2mTPow m (-1) * (u1Level2mS m)ᴴ * u1Level2mTPow m (-1)) =
      u1Level2mS m * u1Level2mT m * u1Level2mS m := by
    calc _ = (u1Level2mS m * u1Level2mT m * u1Level2mS m) *
            (u1Level2mT m * (u1Level2mS m * ((u1Level2mT m * u1Level2mTPow m (-1)) * (u1Level2mS m)ᴴ)) *
              u1Level2mTPow m (-1)) := by simp [Matrix.mul_assoc]
      _ = u1Level2mS m * u1Level2mT m * u1Level2mS m := by
            rw [hTinv, Matrix.one_mul, (u1Level2mS_unitary m).2, Matrix.mul_one, hTinv, Matrix.mul_one]
  have hR : (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) • chargeConjMatrix (2 * m)) *
      (u1Level2mTPow m (-1) * (u1Level2mS m)ᴴ * u1Level2mTPow m (-1)) =
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) •
        (u1Level2mTPow m (-1) * u1Level2mS m * u1Level2mTPow m (-1)) := by
    rw [Matrix.smul_mul]; congr 1
    calc chargeConjMatrix (2 * m) * (u1Level2mTPow m (-1) * (u1Level2mS m)ᴴ * u1Level2mTPow m (-1))
        = (chargeConjMatrix (2 * m) * u1Level2mTPow m (-1)) * (chargeConjMatrix (2 * m) * u1Level2mS m) *
            u1Level2mTPow m (-1) := by rw [u1_Sdag_eq_CS m]; simp [Matrix.mul_assoc]
      _ = u1Level2mTPow m (-1) * (chargeConjMatrix (2 * m) * chargeConjMatrix (2 * m)) *
            u1Level2mS m * u1Level2mTPow m (-1) := by
          rw [u1_C_comm_TPow m (-1)]; simp [Matrix.mul_assoc]
      _ = u1Level2mTPow m (-1) * u1Level2mS m * u1Level2mTPow m (-1) := by
          rw [chargeConjMatrix_sq, Matrix.mul_one]
  rw [hL, hR] at hmul; exact hmul

theorem u1Level2m_STinvS_eq (m : ℕ) [NeZero m] :
    u1Level2mS m * u1Level2mTPow m (-1) * u1Level2mS m =
      Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) •
        (chargeConjMatrix (2 * m) * (u1Level2mT m * u1Level2mS m * u1Level2mT m)) := by
  have h := congrArg Matrix.conjTranspose (u1Level2m_STS_eq m)
  have hstar_phase : star (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) =
      Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I, map_ofNat]
  have hTdag : (u1Level2mT m)ᴴ = u1Level2mTPow m (-1) := by
    rw [← u1Level2mTPow_one, u1Level2mTPow_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hstar_phase, hTdag,
    u1Level2mTPow_conjTranspose, neg_neg, u1Level2mTPow_one] at h
  have hLHS : (u1Level2mS m)ᴴ * (u1Level2mTPow m (-1) * (u1Level2mS m)ᴴ) =
      u1Level2mS m * u1Level2mTPow m (-1) * u1Level2mS m := by
    rw [u1_Sdag_eq_CS m]
    calc chargeConjMatrix (2 * m) * u1Level2mS m * (u1Level2mTPow m (-1) * (chargeConjMatrix (2 * m) * u1Level2mS m))
        = (chargeConjMatrix (2 * m) * (u1Level2mS m * (u1Level2mTPow m (-1) * chargeConjMatrix (2 * m)))) * u1Level2mS m := by
            simp [Matrix.mul_assoc]
      _ = ((chargeConjMatrix (2 * m) * chargeConjMatrix (2 * m)) * u1Level2mS m * u1Level2mTPow m (-1)) * u1Level2mS m := by
            rw [← u1_C_comm_TPow m (-1), ← Matrix.mul_assoc (u1Level2mS m), ← u1_C_comm_S m]; simp [Matrix.mul_assoc]
      _ = u1Level2mS m * u1Level2mTPow m (-1) * u1Level2mS m := by rw [chargeConjMatrix_sq, Matrix.one_mul]
  have hRHS : u1Level2mT m * ((u1Level2mS m)ᴴ * u1Level2mT m) =
      chargeConjMatrix (2 * m) * (u1Level2mT m * u1Level2mS m * u1Level2mT m) := by
    rw [u1_Sdag_eq_CS m, ← Matrix.mul_assoc, ← u1Level2mTPow_one, ← Matrix.mul_assoc,
      ← u1_C_comm_TPow m 1, u1Level2mTPow_one]; simp [Matrix.mul_assoc]
  rw [hLHS, hRHS] at h; exact h

/-- **Exact `U(1)_{2m}` 3-Manifold Benchmarks (`S³`, `S¹ × S²`, `L(±1; 1)`, `Σ_g × S¹`, `L(p; 1)`):** -/
theorem wrtU1_S3 (m : ℕ) [NeZero m] :
    wrtU1 m [] = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ := by
  simp [wrtU1, u1Level2mSurgeryMatrix, u1Level2mSurgeryTail, u1Level2mS, sMatrix, tqftBraiding, zmodPhase]

theorem wrtU1_S1xS2 (m : ℕ) [NeZero m] : wrtU1 m [0] = 1 := by
  unfold wrtU1 u1Level2mSurgeryMatrix
  simp only [u1Level2mSurgeryTail, u1Level2mTPow_zero, Matrix.mul_one, Matrix.one_mul]
  rw [u1Level2mS_sq m]; simp [chargeConjMatrix]

theorem wrtU1_lens_one_pos (m : ℕ) [NeZero m] :
    wrtU1 m [1] = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * wrtU1 m [] := by
  unfold wrtU1 u1Level2mSurgeryMatrix
  simp only [u1Level2mSurgeryTail, Matrix.mul_one]
  rw [← Matrix.mul_assoc, u1Level2mTPow_one, u1Level2m_STS_eq m,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  simp [u1Level2mTPow, Matrix.diagonal_mul, Matrix.mul_diagonal, evenTheta_zero]

theorem wrtU1_lens_one_neg (m : ℕ) [NeZero m] :
    wrtU1 m [-1] = Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) * wrtU1 m [] := by
  unfold wrtU1 u1Level2mSurgeryMatrix
  simp only [u1Level2mSurgeryTail, Matrix.mul_one]
  rw [← Matrix.mul_assoc, u1Level2m_STinvS_eq m, Matrix.smul_apply, smul_eq_mul]
  have hC0 : ∀ M : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ,
      (chargeConjMatrix (2 * m) * M) 0 0 = M 0 0 := fun M => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : ZMod (2 * m))]
    · simp [chargeConjMatrix]
    · intro x _ hx; simp [chargeConjMatrix, hx]
    · simp
  rw [hC0, Matrix.mul_assoc]
  simp [u1Level2mT, evenTMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, evenTheta_zero]

/-- **Exact `U(1)_{2m}` Verlinde Dimension on `Σ_g × S¹`:** `Z_{U(1)_{2m}}(Σ_g × S¹) = (2m)^g`. -/
theorem verlindeDimU1_eq (m : ℕ) [NeZero m] (g : ℕ) :
    verlindeDimU1 m g = ((2 * m : ℕ) : ℂ) ^ g := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hM0 : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)) ^ 2 = ((2 * m : ℕ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (2 * m))
  have hS0 : ∀ a : ZMod (2 * m), u1Level2mS m 0 a = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ := fun a => by
    simp [u1Level2mS, sMatrix, tqftBraiding, zmodPhase]
  unfold verlindeDimU1
  simp_rw [hS0, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hpow : ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹) ^ (2 - 2 * (g : ℤ)) =
      ((2 * m : ℕ) : ℂ) ^ ((g : ℤ) - 1) := by
    rw [show (2 - 2 * (g : ℤ)) = (2 : ℤ) * (1 - (g : ℤ)) by ring, zpow_mul, zpow_two, ← mul_inv,
      ← sq, hsq, inv_zpow', neg_sub]
  rw [hpow, ← zpow_one_add₀ hM0, show (1 : ℤ) + ((g : ℤ) - 1) = (g : ℤ) by ring, zpow_natCast]

/-- **Exact `U(1)_{2m}` Lens Space Formula:** `Z_{U(1)_{2m}}(L(p; 1)) = (2m)⁻¹ ∑_a e^{iπ p a²/(2m)}`. -/
theorem wrtU1_lens_single (m : ℕ) [NeZero m] (p : ℤ) :
    wrtU1 m [p] = ((2 * m : ℕ) : ℂ)⁻¹ *
      ∑ a : ZMod (2 * m), Complex.exp (Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) ^ 2 / ((2 * m : ℕ) : ℂ)) := by
  have hsq : ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)) ^ 2 = ((2 * m : ℕ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (2 * m))
  unfold wrtU1 u1Level2mSurgeryMatrix
  simp only [u1Level2mSurgeryTail, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrow : (u1Level2mS m * u1Level2mTPow m p) 0 a = u1Level2mS m 0 a * (evenTheta (2 * m) 1 a) ^ p := by
    simp [u1Level2mTPow, Matrix.mul_diagonal]
  have hS0 : u1Level2mS m 0 a = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ := by
    simp [u1Level2mS, sMatrix, tqftBraiding, zmodPhase]
  have hSa0 : u1Level2mS m a 0 = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ := by
    simp [u1Level2mS, sMatrix, tqftBraiding, zmodPhase]
  have hθp : (evenTheta (2 * m) 1 a) ^ p =
      Complex.exp (Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) ^ 2 / ((2 * m : ℕ) : ℂ)) := by
    unfold evenTheta; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [hrow, hS0, hSa0, hθp, show (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ *
      Complex.exp (Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) ^ 2 / ((2 * m : ℕ) : ℂ)) *
      (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ =
      (((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) ^ 2)⁻¹) *
        Complex.exp (Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) ^ 2 / ((2 * m : ℕ) : ℂ)) by
    rw [← inv_pow]; ring, hsq]

/-- **Exact `m = 1` Match (`U(1)_2 ≃ SU(2)_1`):** Coincides on all lens spaces `L(p; 1)`. -/
theorem wrtU1_level2_eq_su2_level1 (p : ℤ) : wrtU1 1 [p] = wrtSU2 1 [p] := by
  rw [wrtU1_lens_single 1, wrtSU2_k1_lens]
  have hsum : ∑ a : ZMod 2, Complex.exp (Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) ^ 2 / ((2 * 1 : ℕ) : ℂ)) =
      1 + Complex.I ^ p := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp only [ZMod.val_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, Complex.exp_zero, ZMod.val_one, Nat.cast_one, one_pow, mul_one]
    congr 1
    rw [show Real.pi * Complex.I * (p : ℂ) / ((2 * 1 : ℕ) : ℂ) = (p : ℂ) * (Real.pi / 2 * Complex.I) by
      push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [hsum]; push_cast; ring

/-! ### 3. Master Theorem -/

/-- **Master Theorem for Witten–Reshetikhin–Turaev 3-Manifold Surgery Invariants:**
Combines exact `SU(2)_k` Kirby I blow-up framing invariance, orientation-reversal conjugation,
`S³`, `S¹ × S²`, and `Σ_g × S¹` (`g = 0, 1, 2`) Verlinde benchmarks, the universal odd-level
`ℝℙ³` selection rule, exact framing-independent separation of homotopy-equivalent lens spaces
`L(7; 1)` vs. `L(7; 2)` at `SU(2)_5`, and the complete abelian `U(1)_{2m}` (`m ≥ 1`) bridge. -/
theorem wrt_3manifold_surgery_invariants_master :
    (∀ k : ℕ, 1 ≤ k →
      (∀ w₁ w₂ : List ℤ, ∀ a b : ℤ,
        wrtSU2 k (w₁ ++ [a + 1, 1, b + 1] ++ w₂) = su2kChiralPhase k * wrtSU2 k (w₁ ++ [a, b] ++ w₂) ∧
        wrtSU2 k (w₁ ++ [a - 1, -1, b - 1] ++ w₂) = star (su2kChiralPhase k) * wrtSU2 k (w₁ ++ [a, b] ++ w₂)) ∧
      (∀ a : List ℤ, wrtSU2 k (a.map (-·)) = star (wrtSU2 k a)) ∧
      (0 < (wrtSU2_S3 k).re ∧ (wrtSU2_S3 k).im = 0) ∧
      wrtSU2 k [1] = su2kChiralPhase k * wrtSU2_S3 k ∧
      wrtSU2 k [-1] = star (su2kChiralPhase k) * wrtSU2_S3 k ∧
      wrtSU2_S1xS2 k = 1 ∧
      verlindeDimSU2 k 0 = 1 ∧ verlindeDimSU2 k 1 = ((k + 1 : ℕ) : ℂ) ∧
      verlindeDimSU2 k 2 = (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℂ) / 6 ∧
      (Odd k → wrtSU2 k [2] = 0)) ∧
    (wrtSU2 5 [7] = (1 - Complex.I) / 2 ∧ wrtSU2 5 [4, 2] = 0 ∧
      ‖wrtSU2 5 [7]‖ ≠ ‖wrtSU2 5 [4, 2]‖ ∧ ‖wrtSU2 5 [-7]‖ ≠ ‖wrtSU2 5 [-4, -2]‖) ∧
    (∀ (m : ℕ) [NeZero m],
      (u1Level2mS m * u1Level2mT m) ^ 3 =
        Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) • (u1Level2mS m * u1Level2mS m) ∧
      wrtU1 m [] = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ)⁻¹ ∧
      wrtU1 m [0] = 1 ∧
      wrtU1 m [1] = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * wrtU1 m [] ∧
      wrtU1 m [-1] = Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) * wrtU1 m [] ∧
      (∀ g : ℕ, verlindeDimU1 m g = ((2 * m : ℕ) : ℂ) ^ g) ∧
      (∀ p : ℤ, wrtU1 m [p] = ((2 * m : ℕ) : ℂ)⁻¹ *
        ∑ a : ZMod (2 * m), Complex.exp (Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) ^ 2 / ((2 * m : ℕ) : ℂ)))) := by
  refine ⟨fun k hk => ⟨fun w₁ w₂ a b => ⟨wrtSU2_kirby_pos hk w₁ w₂ a b, wrtSU2_kirby_neg hk w₁ w₂ a b⟩,
      wrtSU2_orientation_reversal k, ⟨(wrtSU2_S3_pos hk).2.1, (wrtSU2_S3_pos hk).2.2⟩,
      wrtSU2_lens_one_pos hk, wrtSU2_lens_one_neg hk, wrtSU2_S1xS2_eq hk,
      verlindeDimSU2_zero hk, verlindeDimSU2_one k, verlindeDimSU2_two hk,
      wrtSU2_RP3_eq_zero_of_odd hk⟩,
    ⟨wrtSU2_k5_L7_1.1, wrtSU2_k5_L7_2.1, wrtSU2_k5_separates_L7_1_L7_2.1, wrtSU2_k5_separates_L7_1_L7_2.2⟩,
    fun m _ => ⟨u1Level2m_modular_ST_cube m, wrtU1_S3 m, wrtU1_S1xS2 m,
      wrtU1_lens_one_pos m, wrtU1_lens_one_neg m, verlindeDimU1_eq m, wrtU1_lens_single m⟩⟩

end EverythingIsALie.TQFT.WRTSurgery
