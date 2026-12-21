/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.GroupCharacters
import EverythingIsALie.Lie.Representations.SU2SpinRepBridge
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Exact Clebsch–Gordan Decomposition for Compact `SU(2)` and `sl₂(ℂ)`

Establishes the Clebsch–Gordan decomposition for all spin pairs `(m, n) : ℕ × ℕ` across four levels:
1. Compact `SU(2)` character ring identity on the maximal torus (`su2_clebsch_gordan_character`).
2. Weyl-measure fusion multiplicities `N_{m,n,p} ∈ {0, 1}` (`su2_clebsch_gordan_multiplicity`).
3. Dimension, quadratic Dynkin index, and spinor/Witten parity additivity (`su2_clebsch_gordan_dim`,
   `su2_clebsch_gordan_dynkin`, `su2_clebsch_gordan_witten_parity`).
4. Explicit `sl₂(ℂ)`-module isomorphism
   `SpinModule m ⊗[ℂ] SpinModule n ≃ₗ⁅ℂ, sl₂(ℂ)⁆ ⨁_{k=0}^{min m n} SpinModule (m + n - 2k)`
   via explicit highest-weight vectors and Casimir separation (`spinModuleTensorEquivDirectSum`).
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.Spacetime.Wigner
open scoped Matrix BigOperators TensorProduct DirectSum
open LieAlgebra EverythingIsALie.Lie.SU2SpinRepBridge EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Spacetime.Wigner (SpinRep spinJ1 spinJ2 spinJ3 spinJPlus spinJMinus spinJ3_single)
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Algebraic Recurrence & Compact `SU(2)` Clebsch–Gordan Character Formula -/
private lemma chebyshev_clebsch_gordan {R : Type*} [CommRing R] (f : ℕ → R)
    (h0 : f 0 = 1) (hstep : ∀ r : ℕ, f (r + 1) * f 1 = f (r + 2) + f r) (m n : ℕ) :
    f m * f n = ∑ k ∈ Finset.range (min m n + 1), f (m + n - 2 * k) := by
  have hle : ∀ n m : ℕ, n ≤ m → f m * f n = ∑ k ∈ Finset.range (n + 1), f (m + n - 2 * k) := by
    intro n; induction n using Nat.twoStepInduction with
    | zero => intro m _; simp [h0]
    | one =>
      intro m hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [hstep r, Finset.sum_range_succ, Finset.sum_range_one]; simp [show r + 1 + 1 - 2 = r by omega]
    | more n ih0 ih1 =>
      intro m hm
      rw [eq_sub_of_add_eq (hstep n).symm, mul_sub, ← mul_assoc, ih1 m (by omega), ih0 m (by omega), Finset.sum_mul]
      have hterm : ∀ k ∈ Finset.range (n + 2), f (m + (n + 1) - 2 * k) * f 1 = f (m + (n + 2) - 2 * k) + f (m + n - 2 * k) :=
        fun k hk => by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                       rw [show m + (n + 1) - 2 * k = (m + n - 2 * k) + 1 by omega, show m + (n + 2) - 2 * k = (m + n - 2 * k) + 2 by omega, hstep]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ (fun k => f (m + n - 2 * k)) (n + 1),
        show m + n - 2 * (n + 1) = m + (n + 2) - 2 * (n + 2) by omega, Finset.sum_range_succ (fun k => f (m + (n + 2) - 2 * k)) (n + 2)]; ring
  by_cases h : n ≤ m
  · rw [min_eq_right h]; exact hle n m h
  · rw [min_eq_left (Nat.le_of_not_le h), mul_comm, hle m n (Nat.le_of_not_le h)]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm m n]

private lemma su2SpinGroupRep_char_mul_one (r : ℕ) (θ : ℝ) :
    groupChar (su2SpinGroupRep (r + 1)) (su2Torus θ) * groupChar (su2SpinGroupRep 1) (su2Torus θ) =
      groupChar (su2SpinGroupRep (r + 2)) (su2Torus θ) + groupChar (su2SpinGroupRep r) (su2Torus θ) := by
  simp only [su2SpinGroupRep_char_torus]
  have h1 : ∑ k : Fin 2, Complex.exp ((((1 : ℕ) : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by rw [Fin.sum_univ_two]; simp; ring_nf
  rw [h1, mul_add, Finset.sum_mul, Finset.sum_mul]
  have hplus : ∀ k : Fin (r + 2), Complex.exp ((((r + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((((r + 2 : ℕ) : ℤ) - 2 * (k.castSucc : ℤ)) * (θ : ℂ) * Complex.I) :=
    fun k => by rw [← Complex.exp_add]; congr 1; simp; ring
  have hminus : ∀ k : Fin (r + 2), Complex.exp ((((r + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) *
      Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.exp ((((r : ℕ) : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) :=
    fun k => by rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hplus, hminus]; conv_lhs => rhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  have hlast : Complex.exp ((((r : ℕ) : ℤ) - 2 * ((Fin.last (r + 1) : Fin (r + 2)) : ℤ)) * (θ : ℂ) * Complex.I) =
      Complex.exp ((((r + 2 : ℕ) : ℤ) - 2 * ((Fin.last (r + 2) : Fin (r + 3)) : ℤ)) * (θ : ℂ) * Complex.I) := by
    congr 1; simp only [Fin.val_last, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]; ring
  rw [hlast]; simp only [Fin.val_castSucc]; ring

/-- **Compact `SU(2)` Clebsch–Gordan Character Formula:** for all `m, n : ℕ` and `θ : ℝ`,
`χ_m(θ) · χ_n(θ) = ∑_{k=0}^{min(m, n)} χ_{m + n - 2k}(θ)` on the maximal torus. -/
theorem su2_clebsch_gordan_character (m n : ℕ) (θ : ℝ) :
    groupChar (su2SpinGroupRep m) (su2Torus θ) * groupChar (su2SpinGroupRep n) (su2Torus θ) =
      ∑ k ∈ Finset.range (min m n + 1), groupChar (su2SpinGroupRep (m + n - 2 * k)) (su2Torus θ) :=
  chebyshev_clebsch_gordan (fun r => groupChar (su2SpinGroupRep r) (su2Torus θ))
    (by rw [su2SpinGroupRep_char_torus]; simp) (fun r => su2SpinGroupRep_char_mul_one r θ) m n

/-- Real-valued `SU(2)` Clebsch–Gordan character formula on `[0, π]`. -/
theorem su2_clebsch_gordan_character_real (m n : ℕ) (θ : ℝ) :
    su2SpinCharReal m θ * su2SpinCharReal n θ =
      ∑ k ∈ Finset.range (min m n + 1), su2SpinCharReal (m + n - 2 * k) θ := by
  have h := congrArg Complex.re (su2_clebsch_gordan_character m n θ)
  simpa only [← su2SpinCharReal_coe, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] using h

/-! ### 2. Exact Fusion Multiplicities via Weyl-Measure Orthogonality -/
/-- Triangle and parity selection rule for `SU(2)` angular momentum coupling `m ⊗ n → p`. -/
def su2ClebschGordanAllowed (m n p : ℕ) : Prop := Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ p ∧ p ≤ m + n ∧ 2 ∣ (m + n + p)
instance (m n p : ℕ) : Decidable (su2ClebschGordanAllowed m n p) := by unfold su2ClebschGordanAllowed; infer_instance
private lemma continuous_su2SpinCharReal (r : ℕ) : Continuous (su2SpinCharReal r) := by
  have heq : su2SpinCharReal r = fun θ => ∑ j : Fin (r + 1), Real.cos (((r : ℤ) - 2 * (j : ℤ)) * θ) :=
    funext fun θ => by
      rw [su2SpinCharReal, su2SpinGroupRep_char_torus, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (((r : ℤ) - 2 * (j : ℤ)) * (θ : ℂ) * Complex.I) =
          ((((r : ℤ) - 2 * (j : ℤ)) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [heq]; exact continuous_finsetSum _ fun j _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- **Exact `SU(2)` Clebsch–Gordan Fusion Multiplicity:** via Weyl-measure orthogonality on `[0, π]`,
the multiplicity of spin `p/2` in `(m/2) ⊗ (n/2)` is `1` when `|m - n| ≤ p ≤ m + n` and `2 ∣ (m + n + p)`, and `0` otherwise. -/
theorem su2_clebsch_gordan_multiplicity (m n p : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, su2SpinCharReal m θ * su2SpinCharReal n θ * su2SpinCharReal p θ * (Real.sin θ) ^ 2 =
      if su2ClebschGordanAllowed m n p then 1 else 0 := by
  have hinteg : ∀ θ : ℝ, su2SpinCharReal m θ * su2SpinCharReal n θ * su2SpinCharReal p θ * (Real.sin θ) ^ 2 =
      ∑ k ∈ Finset.range (min m n + 1), su2SpinCharReal (m + n - 2 * k) θ * su2SpinCharReal p θ * (Real.sin θ) ^ 2 :=
    fun θ => by rw [su2_clebsch_gordan_character_real, Finset.sum_mul, Finset.sum_mul]
  simp_rw [hinteg]
  rw [intervalIntegral.integral_finsetSum (f := fun k θ => su2SpinCharReal (m + n - 2 * k) θ * su2SpinCharReal p θ * (Real.sin θ) ^ 2)
      fun k _ => (((continuous_su2SpinCharReal (m + n - 2 * k)).mul (continuous_su2SpinCharReal p)).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi, Finset.mul_sum]
  simp_rw [su2_weyl_character_orthogonality]
  by_cases hallow : su2ClebschGordanAllowed m n p
  · rw [if_pos hallow]; obtain ⟨hlo, hhi, hdvd⟩ := hallow
    rw [Finset.sum_eq_single ((m + n - p) / 2) (fun k hk hne => if_neg (by rw [Finset.mem_range] at hk; omega))
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim), if_pos (by omega)]
  · rw [if_neg hallow]; refine Finset.sum_eq_zero fun k hk => if_neg fun heq => hallow ?_
    rw [Finset.mem_range] at hk; exact ⟨by omega, by omega, ⟨m + n - k, by omega⟩⟩

/-! ### 3. Dimension, Quadratic Dynkin Index, & Spinor/Witten Parity Additivity -/
private def su2DualVal (r : ℕ) : DualNumber ℚ :=
  TrivSqZeroExt.inl ((r + 1 : ℕ) : ℚ) + TrivSqZeroExt.inr ((r : ℚ) * (r + 1) * (r + 2) / 12)
private lemma su2_clebsch_gordan_dual (m n : ℕ) :
    su2DualVal m * su2DualVal n = ∑ k ∈ Finset.range (min m n + 1), su2DualVal (m + n - 2 * k) :=
  chebyshev_clebsch_gordan su2DualVal (by ext <;> simp [su2DualVal])
    (fun r => by ext <;> (simp [su2DualVal, smul_eq_mul]; ring)) m n
private lemma repDynkinIndex_su2_eq (r : ℕ) : repDynkinIndex (.su 2) [(r : ℚ), 0] = (r : ℚ) * (r + 1) * (r + 2) / 12 := by
  have hlist : listToPartition 2 [(r : ℚ), 0] = su2Weight r := by
    ext i; fin_cases i <;> simp [listToPartition, ratToNat, su2Weight, singleRowWeight]
  rw [repDynkinIndex, hlist, suDynkinIndex_su2, su2DynkinIndex]

/-- **Dimension Additivity across Clebsch–Gordan:** `(m + 1)(n + 1) = ∑_{k=0}^{min(m, n)} (m + n - 2k + 1)`. -/
theorem su2_clebsch_gordan_dim (m n : ℕ) :
    (m + 1) * (n + 1) = ∑ k ∈ Finset.range (min m n + 1), (m + n - 2 * k + 1) := by
  have h := congrArg (TrivSqZeroExt.fstHom ℚ ℚ ℚ) (su2_clebsch_gordan_dual m n)
  simp only [su2DualVal, map_mul, map_sum, map_add, TrivSqZeroExt.fstHom_apply,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at h; exact_mod_cast h

/-- **Quadratic Dynkin Index Additivity across Clebsch–Gordan:**
`(n + 1) T(m) + (m + 1) T(n) = ∑_{k=0}^{min(m, n)} T(m + n - 2k)`. -/
theorem su2_clebsch_gordan_dynkin (m n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * repDynkinIndex (.su 2) [(m : ℚ), 0] +
      ((m + 1 : ℕ) : ℚ) * repDynkinIndex (.su 2) [(n : ℚ), 0] =
      ∑ k ∈ Finset.range (min m n + 1), repDynkinIndex (.su 2) [((m + n - 2 * k : ℕ) : ℚ), 0] := by
  simp_rw [repDynkinIndex_su2_eq]
  have h := congrArg (TrivSqZeroExt.sndHom ℚ ℚ) (su2_clebsch_gordan_dual m n)
  simp only [su2DualVal, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, add_zero, zero_add, map_sum, op_smul_eq_mul, smul_eq_mul] at h; linarith

/-- **Spinor and Witten Index Parity across Clebsch–Gordan:** every summand `m + n - 2k` shares
the parity of `m + n`, and `su2WittenIndex` obeys exact tensor-product additivity. -/
theorem su2_clebsch_gordan_witten_parity (m n : ℕ) :
    (Odd (m + n) ↔ ∀ k ∈ Finset.range (min m n + 1), Odd (m + n - 2 * k)) ∧
    (∀ k ∈ Finset.range (min m n + 1), Odd (m + n - 2 * k) ↔ Odd (m + n)) ∧
    ((n + 1) * su2WittenIndex m + (m + 1) * su2WittenIndex n =
      ∑ k ∈ Finset.range (min m n + 1), su2WittenIndex (m + n - 2 * k)) := by
  have hpar : ∀ k ∈ Finset.range (min m n + 1), Odd (m + n - 2 * k) ↔ Odd (m + n) := fun k hk => by
    have hk' : 2 * k ≤ m + n := by rw [Finset.mem_range] at hk; omega
    exact ⟨fun ⟨t, ht⟩ => ⟨t + k, by omega⟩, fun ⟨t, ht⟩ => ⟨t - k, by omega⟩⟩
  refine ⟨⟨fun h k hk => (hpar k hk).mpr h, fun h => by simpa using h 0 (Finset.mem_range.mpr (Nat.succ_pos _))⟩, hpar, ?_⟩
  have h2 : ∀ r : ℕ, 2 * repDynkinIndex (.su 2) [(r : ℚ), 0] = (su2WittenIndex r : ℚ) := fun r => by
    have hlist : listToPartition 2 [(r : ℚ), 0] = su2Weight r := by
      ext i; fin_cases i <;> simp [listToPartition, ratToNat, su2Weight, singleRowWeight]
    rw [repDynkinIndex, hlist, suDynkinIndex_su2, two_mul_su2DynkinIndex]
  have hd := congrArg (fun x : ℚ => 2 * x) (su2_clebsch_gordan_dynkin m n)
  have hmul : ∀ a b : ℚ, 2 * (a * b) = a * (2 * b) := fun _ _ => by ring
  rw [mul_add, hmul, hmul, Finset.mul_sum] at hd; simp_rw [h2] at hd; exact_mod_cast hd

/-! ### 4. Explicit `sl₂(ℂ)`-Module Decomposition of `SpinModule m ⊗[ℂ] SpinModule n` -/
private lemma sl2Triple : IsSl2Triple (sl2GenHK ℂ) (sl2GenEK ℂ) (sl2GenFK ℂ) where
  h_ne_zero h := by have := congrArg (fun A : SpecialLinear.sl (Fin 2) ℂ => A.val 0 0) h; simp [sl2GenHK] at this
  lie_e_f := by apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]
  lie_h_e_nsmul := by apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenEK]; try ring)
  lie_h_f_nsmul := by apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenFK]; try ring)
private lemma sl2_decomp (A : SpecialLinear.sl (Fin 2) ℂ) :
    A = A.val 0 0 • sl2GenHK ℂ + A.val 0 1 • sl2GenEK ℂ + A.val 1 0 • sl2GenFK ℂ := by
  have htr : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2)
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK, htr]

/-- Standard weight basis vector `e_i` of `SpinModule r` (`i : Fin (r + 1)`). -/
def spinBasisVec (r : ℕ) (i : Fin (r + 1)) : SpinModule r := ⟨Pi.single i (1 : ℂ)⟩
/-- Standard weight basis of `SpinModule r`. -/
def spinModuleBasis (r : ℕ) : Module.Basis (Fin (r + 1)) ℂ (SpinModule r) :=
  (Pi.basisFun ℂ (Fin (r + 1))).map (SpinModule.linearEquiv r).symm
private lemma spinModuleBasis_apply (r : ℕ) (i : Fin (r + 1)) : spinModuleBasis r i = spinBasisVec r i := by
  simp [spinModuleBasis, SpinModule.linearEquiv, spinBasisVec]
private lemma lie_H_spinBasisVec (r : ℕ) (i : Fin (r + 1)) :
    ⁅sl2GenHK ℂ, spinBasisVec r i⁆ = ((r : ℂ) - 2 * (i.1 : ℂ)) • spinBasisVec r i := by
  apply SpinModule.ext; change sl2SpinRep r (sl2GenHK ℂ) (Pi.single i (1 : ℂ)) = _
  rw [sl2SpinRep_H, LinearMap.smul_apply, spinJ3_single, smul_smul]; congr 1; ring
private lemma lie_E_spinBasisVec_zero (r : ℕ) : ⁅sl2GenEK ℂ, spinBasisVec r ⟨0, Nat.succ_pos r⟩⁆ = 0 := by
  apply SpinModule.ext; ext j; change sl2SpinRep r (sl2GenEK ℂ) (Pi.single ⟨0, Nat.succ_pos r⟩ (1 : ℂ)) j = 0
  rw [sl2SpinRep_E]; simp only [spinJPlus, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs; · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero j.1)), mul_zero]
  · rfl
private lemma lie_E_spinBasisVec_succ (r i : ℕ) (hi : i + 1 < r + 1) :
    ⁅sl2GenEK ℂ, spinBasisVec r ⟨i + 1, hi⟩⁆ = ((i + 1 : ℕ) : ℂ) • spinBasisVec r ⟨i, by omega⟩ := by
  apply SpinModule.ext; ext j
  change sl2SpinRep r (sl2GenEK ℂ) (Pi.single ⟨i + 1, hi⟩ (1 : ℂ)) j =
    ((i + 1 : ℕ) : ℂ) * (Pi.single (M := fun _ : Fin (r + 1) => ℂ) ⟨i, by omega⟩ (1 : ℂ)) j
  rw [sl2SpinRep_E]; simp only [spinJPlus, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j.1 = i
  · rw [show j = ⟨i, by omega⟩ from Fin.ext hj, dif_pos hi, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne hj), mul_zero]
    split_ifs; · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
    · rfl
private lemma lie_F_spinBasisVec (r : ℕ) (i : Fin (r + 1)) :
    ⁅sl2GenFK ℂ, spinBasisVec r i⁆ = if h : i.1 + 1 < r + 1 then ((r - i.1 : ℕ) : ℂ) • spinBasisVec r ⟨i.1 + 1, h⟩ else 0 := by
  apply SpinModule.ext; ext j; change sl2SpinRep r (sl2GenFK ℂ) (Pi.single i (1 : ℂ)) j = _
  rw [sl2SpinRep_F]; simp only [spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2 h3
  · by_cases hj : j.1 = i.1 + 1
    · rw [show (⟨j.1 - 1, by omega⟩ : Fin (r + 1)) = i from Fin.ext (by dsimp; omega),
        show j = ⟨i.1 + 1, h2⟩ from Fin.ext hj, Pi.single_eq_same, mul_one, show r - (i.1 + 1) + 1 = r - i.1 by omega]
      change ((r - i.1 : ℕ) : ℂ) = ((r - i.1 : ℕ) : ℂ) * (Pi.single (M := fun _ : Fin (r + 1) => ℂ) ⟨i.1 + 1, h2⟩ (1 : ℂ)) ⟨i.1 + 1, h2⟩; simp
    · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
      change (0 : ℂ) = ((r - i.1 : ℕ) : ℂ) * (Pi.single (M := fun _ : Fin (r + 1) => ℂ) ⟨i.1 + 1, h2⟩ (1 : ℂ)) j
      rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne hj), mul_zero]
  · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]; rfl
  · change (0 : ℂ) = ((r - i.1 : ℕ) : ℂ) * (Pi.single (M := fun _ : Fin (r + 1) => ℂ) ⟨i.1 + 1, h3⟩ (1 : ℂ)) j
    rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
  · rfl

/-- Explicit Clebsch–Gordan highest-weight vector of weight `m + n - 2k` inside
`SpinModule m ⊗[ℂ] SpinModule n`: `v_k = ∑_{j=0}^k (-1)^j C(k, j) (e_j ⊗ e_{k - j})`. -/
def cgHighestWeightVec (m n : ℕ) (k : Fin (min m n + 1)) : SpinModule m ⊗[ℂ] SpinModule n :=
  ∑ j : Fin (k.1 + 1), ((-1 : ℂ) ^ j.1 * (k.1.choose j.1 : ℂ)) •
    (spinBasisVec m ⟨j.1, by omega⟩ ⊗ₜ[ℂ] spinBasisVec n ⟨k.1 - j.1, by omega⟩)

/-- Each Clebsch–Gordan highest-weight vector `v_k` is nonzero (its `(0, k)` coordinate is `1`). -/
theorem cgHighestWeightVec_ne_zero (m n : ℕ) (k : Fin (min m n + 1)) : cgHighestWeightVec m n k ≠ 0 := by
  let B := (spinModuleBasis m).tensorProduct (spinModuleBasis n); intro h0
  have hc := congrArg (fun x => B.repr x (⟨0, Nat.succ_pos m⟩, ⟨k.1, by omega⟩)) h0
  rw [map_zero, Finsupp.zero_apply] at hc
  simp only [cgHighestWeightVec, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hrep : ∀ j : Fin (k.1 + 1), B.repr (spinBasisVec m ⟨j.1, by omega⟩ ⊗ₜ[ℂ] spinBasisVec n ⟨k.1 - j.1, by omega⟩)
      (⟨0, Nat.succ_pos m⟩, ⟨k.1, by omega⟩) = if j.1 = 0 then 1 else 0 := fun j => by
    rw [← spinModuleBasis_apply, ← spinModuleBasis_apply,
      ← Module.Basis.tensorProduct_apply (spinModuleBasis m) (spinModuleBasis n), B.repr_self, Finsupp.single_apply]
    by_cases hj : j.1 = 0
    · rw [if_pos hj, if_pos (Prod.ext (Fin.ext hj) (Fin.ext (by dsimp; omega)))]
    · rw [if_neg hj, if_neg fun heq => hj (congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.1.1) heq)]
  simp_rw [hrep] at hc
  rw [Finset.sum_eq_single (⟨0, Nat.succ_pos k.1⟩ : Fin (k.1 + 1))
    (fun j _ hj => by simp [Fin.val_ne_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)] at hc; norm_num at hc

/-- `H` acts on `cgHighestWeightVec m n k` with exact eigenvalue `m + n - 2k`. -/
theorem cgHighestWeightVec_lie_H (m n : ℕ) (k : Fin (min m n + 1)) :
    ⁅sl2GenHK ℂ, cgHighestWeightVec m n k⁆ = ((m + n - 2 * k.1 : ℕ) : ℂ) • cgHighestWeightVec m n k := by
  simp only [cgHighestWeightVec, lie_sum, lie_smul, TensorProduct.LieModule.lie_tmul_right,
    lie_H_spinBasisVec, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [smul_smul, smul_smul]; congr 1
  rw [Nat.cast_sub (Nat.le_of_lt_succ j.2), Nat.cast_sub (by omega : 2 * k.1 ≤ m + n)]; push_cast; ring

private lemma cgHighestWeightVec_lie_E_aux (m n : ℕ) : ∀ (k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n),
    ⁅sl2GenEK ℂ, ∑ j : Fin (k + 1), ((-1 : ℂ) ^ j.1 * (k.choose j.1 : ℂ)) •
      (spinBasisVec m ⟨j.1, by omega⟩ ⊗ₜ[ℂ] spinBasisVec n ⟨k - j.1, by omega⟩)⁆ = 0
  | 0, _, _ => by
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, Nat.sub_zero,
      TensorProduct.LieModule.lie_tmul_right, lie_E_spinBasisVec_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | r + 1, hrm, hrn => by
    simp only [lie_sum, lie_smul, TensorProduct.LieModule.lie_tmul_right, smul_add, Finset.sum_add_distrib]
    let T : Fin (r + 1) → SpinModule m ⊗[ℂ] SpinModule n := fun j => spinBasisVec m ⟨j.1, by omega⟩ ⊗ₜ[ℂ] spinBasisVec n ⟨r - j.1, by omega⟩
    have hS1 : (∑ j : Fin (r + 2), ((-1 : ℂ) ^ j.1 * ((r + 1).choose j.1 : ℂ)) •
        (⁅sl2GenEK ℂ, spinBasisVec m ⟨j.1, by omega⟩⁆ ⊗ₜ[ℂ] spinBasisVec n ⟨r + 1 - j.1, by omega⟩)) =
      ∑ j : Fin (r + 1), ((-1 : ℂ) ^ (j.1 + 1) * ((r + 1).choose (j.1 + 1) : ℂ) * ((j.1 + 1 : ℕ) : ℂ)) • T j := by
      rw [Fin.sum_univ_succ, show (⟨(0 : Fin (r + 2)).1, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ from rfl,
        lie_E_spinBasisVec_zero, TensorProduct.zero_tmul, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (⟨j.succ.1, by omega⟩ : Fin (m + 1)) = ⟨j.1 + 1, by omega⟩ from Fin.ext (Fin.val_succ j),
        show (⟨r + 1 - j.succ.1, by omega⟩ : Fin (n + 1)) = ⟨r - j.1, by omega⟩ from Fin.ext (by simp [Fin.val_succ]),
        lie_E_spinBasisVec_succ, ← TensorProduct.smul_tmul', smul_smul, Fin.val_succ]
    have hS2 : (∑ j : Fin (r + 2), ((-1 : ℂ) ^ j.1 * ((r + 1).choose j.1 : ℂ)) •
        (spinBasisVec m ⟨j.1, by omega⟩ ⊗ₜ[ℂ] ⁅sl2GenEK ℂ, spinBasisVec n ⟨r + 1 - j.1, by omega⟩⁆)) =
      ∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.1 * ((r + 1).choose j.1 : ℂ) * ((r + 1 - j.1 : ℕ) : ℂ)) • T j := by
      rw [Fin.sum_univ_castSucc, show (⟨r + 1 - (Fin.last (r + 1)).1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from Fin.ext (by simp),
        lie_E_spinBasisVec_zero, TensorProduct.tmul_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (⟨j.castSucc.1, by omega⟩ : Fin (m + 1)) = ⟨j.1, by omega⟩ from Fin.ext (Fin.val_castSucc j),
        show (⟨r + 1 - j.castSucc.1, by omega⟩ : Fin (n + 1)) = ⟨(r - j.1) + 1, by omega⟩ from Fin.ext (by simp [Fin.val_castSucc]; omega),
        lie_E_spinBasisVec_succ, TensorProduct.tmul_smul, smul_smul, Fin.val_castSucc]
      congr 1; congr 1; exact_mod_cast (show r - j.1 + 1 = r + 1 - j.1 by omega)
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_; rw [← add_smul]
    have hbinC : ((r + 1).choose (j.1 + 1) : ℂ) * ((j.1 + 1 : ℕ) : ℂ) = ((r + 1).choose j.1 : ℂ) * ((r + 1 - j.1 : ℕ) : ℂ) := by
      exact_mod_cast (by have := Nat.choose_succ_right_eq (r + 1) j.1; linarith : (r + 1).choose (j.1 + 1) * (j.1 + 1) = (r + 1).choose j.1 * (r + 1 - j.1))
    rw [pow_succ, show (-1 : ℂ) ^ j.1 * (-1) * ((r + 1).choose (j.1 + 1) : ℂ) * ((j.1 + 1 : ℕ) : ℂ) +
      (-1 : ℂ) ^ j.1 * ((r + 1).choose j.1 : ℂ) * ((r + 1 - j.1 : ℕ) : ℂ) = 0 by linear_combination -((-1 : ℂ) ^ j.1) * hbinC, zero_smul]

/-- `E` annihilates `cgHighestWeightVec m n k`. -/
theorem cgHighestWeightVec_lie_E (m n : ℕ) (k : Fin (min m n + 1)) :
    ⁅sl2GenEK ℂ, cgHighestWeightVec m n k⁆ = 0 := cgHighestWeightVec_lie_E_aux m n k.1 (by omega) (by omega)

/-- `cgHighestWeightVec m n k` is a Cartan–Weyl highest-weight vector of weight
`spinHighestWeight (m + n - 2k)` in `SpinModule m ⊗[ℂ] SpinModule n`. -/
theorem cgHighestWeightVec_isHighestWeightVector (m n : ℕ) (k : Fin (min m n + 1)) :
    IsHighestWeightVector sl2PosBase (cgHighestWeightVec m n k) (spinHighestWeight (m + n - 2 * k.1)) := by
  rw [isHighestWeightVector_iff_simple]
  refine ⟨cgHighestWeightVec_ne_zero m n k, fun h => ?_, fun α hα x hx => ?_⟩
  · have hh : (h : SpecialLinear.sl (Fin 2) ℂ) = sl2Coord h • sl2GenHK ℂ := congrArg Subtype.val (sl2Cartan_eq_smul_H h)
    change ⁅(h : SpecialLinear.sl (Fin 2) ℂ), cgHighestWeightVec m n k⁆ = _
    rw [hh, smul_lie, cgHighestWeightVec_lie_H, smul_smul, mul_comm]; rfl
  · obtain rfl : α = sl2PosRoot := by simpa [sl2PosBase] using hα
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
        (⟨sl2GenEK ℂ, sl2PosRoot_mem⟩ : LieAlgebra.rootSpace (sl2CartanLie ℂ) sl2PosRoot.1)
        (by simpa using sl2Triple.e_ne_zero)).mp
      (LieAlgebra.IsKilling.finrank_rootSpace_eq_one sl2PosRoot.1 (LieSubalgebra.isNonZero_coe_root sl2PosRoot)) ⟨x, hx⟩
    have hcx : c • sl2GenEK ℂ = x := congrArg Subtype.val hc
    rw [← hcx, smul_lie, cgHighestWeightVec_lie_E, smul_zero]

private def sl2EmbedOfPrimitive {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {r : ℕ} {v : V} (P : sl2Triple.HasPrimitiveVectorWith v (r : ℂ)) : SpinModule r →ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ V :=
  let img : Fin (r + 1) → V := fun i =>
    (((r - i.1).factorial : ℂ) / (r.factorial : ℂ)) • ((LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V (sl2GenFK ℂ)) ^ i.1) v
  let fLin : SpinModule r →ₗ[ℂ] V := (spinModuleBasis r).constr ℂ img
  have hf_b : ∀ i : Fin (r + 1), fLin (spinBasisVec r i) = img i := fun i => by rw [← spinModuleBasis_apply, Module.Basis.constr_basis]
  have hfH : fLin.comp (LieModule.toEnd ℂ _ (SpinModule r) (sl2GenHK ℂ)) = (LieModule.toEnd ℂ _ V (sl2GenHK ℂ)).comp fLin :=
    (spinModuleBasis r).ext fun i => by
      simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, spinModuleBasis_apply, lie_H_spinBasisVec, map_smul, hf_b, img, P.lie_h_pow_toEnd_f]; rw [smul_comm]
  have hfE : fLin.comp (LieModule.toEnd ℂ _ (SpinModule r) (sl2GenEK ℂ)) = (LieModule.toEnd ℂ _ V (sl2GenEK ℂ)).comp fLin :=
    (spinModuleBasis r).ext fun i => by
      simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, spinModuleBasis_apply]
      rcases hi : i.1 with _ | j
      · rw [show i = ⟨0, Nat.succ_pos r⟩ from Fin.ext hi, lie_E_spinBasisVec_zero, map_zero, hf_b]; simp [img, P.lie_e]
      · rw [show i = ⟨j + 1, by omega⟩ from Fin.ext hi, lie_E_spinBasisVec_succ, map_smul, hf_b, hf_b]
        simp only [img, lie_smul, P.lie_e_pow_succ_toEnd_f, smul_smul]; congr 1
        have hfac : ((r - j).factorial : ℂ) = ((r - j : ℕ) : ℂ) * ((r - (j + 1)).factorial : ℂ) := by
          rw [show r - j = (r - (j + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        rw [hfac, Nat.cast_sub (by omega : j ≤ r)]; push_cast; ring
  have hfF : fLin.comp (LieModule.toEnd ℂ _ (SpinModule r) (sl2GenFK ℂ)) = (LieModule.toEnd ℂ _ V (sl2GenFK ℂ)).comp fLin :=
    (spinModuleBasis r).ext fun i => by
      simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, spinModuleBasis_apply, lie_F_spinBasisVec]
      split_ifs with h
      · rw [map_smul, hf_b, hf_b]; simp only [img, lie_smul, P.lie_f_pow_toEnd_f, smul_smul]; congr 1
        have hfac : ((r - i.1).factorial : ℂ) = ((r - i.1 : ℕ) : ℂ) * ((r - (i.1 + 1)).factorial : ℂ) := by
          rw [show r - i.1 = (r - (i.1 + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        rw [hfac]; ring
      · have hir : i.1 = r := by omega
        rw [map_zero, hf_b]; simp only [img, lie_smul, P.lie_f_pow_toEnd_f, hir, P.pow_toEnd_f_eq_zero_of_eq_nat rfl, smul_zero]
  { fLin with
    map_lie' := fun {A x} => by
      have hH : fLin ⁅sl2GenHK ℂ, x⁆ = ⁅sl2GenHK ℂ, fLin x⁆ := LinearMap.congr_fun hfH x
      have hE : fLin ⁅sl2GenEK ℂ, x⁆ = ⁅sl2GenEK ℂ, fLin x⁆ := LinearMap.congr_fun hfE x
      have hF : fLin ⁅sl2GenFK ℂ, x⁆ = ⁅sl2GenFK ℂ, fLin x⁆ := LinearMap.congr_fun hfF x
      change fLin ⁅A, x⁆ = ⁅A, fLin x⁆
      rw [sl2_decomp A, add_lie, add_lie, smul_lie, smul_lie, smul_lie, map_add, map_add,
        map_smul, map_smul, map_smul, add_lie, add_lie, smul_lie, smul_lie, smul_lie, hH, hE, hF] }
private lemma sl2EmbedOfPrimitive_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] {r : ℕ} {v : V}
    (P : sl2Triple.HasPrimitiveVectorWith v (r : ℂ)) : Function.Injective (sl2EmbedOfPrimitive P) := by
  rw [← LieModuleHom.ker_eq_bot]
  refine (IsSimpleOrder.eq_bot_or_eq_top (sl2EmbedOfPrimitive P).ker).resolve_right fun htop => ?_
  have hmem : spinBasisVec r ⟨0, Nat.succ_pos r⟩ ∈ (sl2EmbedOfPrimitive P).ker := by rw [htop]; trivial
  rw [LieModuleHom.mem_ker, ← spinModuleBasis_apply] at hmem
  change ((spinModuleBasis r).constr ℂ _) ((spinModuleBasis r) ⟨0, Nat.succ_pos r⟩) = 0 at hmem
  rw [Module.Basis.constr_basis] at hmem
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  simp only [Nat.sub_zero, div_self hfac, pow_zero, Module.End.one_apply, one_smul] at hmem; exact P.ne_zero hmem

/-- Explicit `sl₂(ℂ)`-module embedding of `SpinModule (m + n - 2k)` into `SpinModule m ⊗[ℂ] SpinModule n`. -/
def cgEmbed (m n : ℕ) (k : Fin (min m n + 1)) :
    SpinModule (m + n - 2 * k.1) →ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ (SpinModule m ⊗[ℂ] SpinModule n) :=
  sl2EmbedOfPrimitive ⟨cgHighestWeightVec_ne_zero m n k, cgHighestWeightVec_lie_H m n k, cgHighestWeightVec_lie_E m n k⟩
theorem cgEmbed_injective (m n : ℕ) (k : Fin (min m n + 1)) : Function.Injective (cgEmbed m n k) :=
  sl2EmbedOfPrimitive_injective _

private def sl2CasimirEnd (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] : Module.End ℂ V :=
  let toE := LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
  toE (sl2GenHK ℂ) * toE (sl2GenHK ℂ) + (2 : ℂ) • (toE (sl2GenEK ℂ) * toE (sl2GenFK ℂ) + toE (sl2GenFK ℂ) * toE (sl2GenEK ℂ))
private lemma sl2CasimirEnd_comm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W] (f : V →ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ W) (v : V) :
    f (sl2CasimirEnd V v) = sl2CasimirEnd W (f v) := by simp [sl2CasimirEnd]
private lemma sl2CasimirEnd_spinModule (r : ℕ) (x : SpinModule r) :
    sl2CasimirEnd (SpinModule r) x = ((r : ℂ) * ((r : ℂ) + 2)) • x := by
  apply SpinModule.ext
  have hcas := congrArg (fun f : SpinRep r →ₗ[ℂ] SpinRep r => (4 : ℂ) • f x.vec) (su2_spinRep_casimir_and_witten_bridge r).1
  have hrel : (4 : ℂ) • (spinJ1 r * spinJ1 r + spinJ2 r * spinJ2 r + spinJ3 r * spinJ3 r) =
      sl2SpinRep r (sl2GenHK ℂ) * sl2SpinRep r (sl2GenHK ℂ) +
        (2 : ℂ) • (sl2SpinRep r (sl2GenEK ℂ) * sl2SpinRep r (sl2GenFK ℂ) + sl2SpinRep r (sl2GenFK ℂ) * sl2SpinRep r (sl2GenEK ℂ)) := by
    have hI : (4 : ℂ) * (-(Complex.I / 2) * -(Complex.I / 2)) = -1 := by ring_nf; rw [Complex.I_sq]
    rw [sl2SpinRep_H, sl2SpinRep_E, sl2SpinRep_F]
    simp only [spinJ1, spinJ2, add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul, hI]; norm_num; module
  rw [← LinearMap.smul_apply, hrel, suCasimir_su2] at hcas
  change (sl2SpinRep r (sl2GenHK ℂ) * sl2SpinRep r (sl2GenHK ℂ) +
      (2 : ℂ) • (sl2SpinRep r (sl2GenEK ℂ) * sl2SpinRep r (sl2GenFK ℂ) +
        sl2SpinRep r (sl2GenFK ℂ) * sl2SpinRep r (sl2GenEK ℂ))) x.vec = ((r : ℂ) * ((r : ℂ) + 2)) • x.vec
  simpa [smul_smul, show (4 : ℂ) * ((r : ℂ) * ((r : ℂ) + 2) / 4) = (r : ℂ) * ((r : ℂ) + 2) by ring] using hcas

/-- Direct-sum-to-tensor-product `sl₂(ℂ)`-module morphism assembling all `cgEmbed m n k`. -/
def cgDirectSumToTensor (m n : ℕ) :
    (⨁ k : Fin (min m n + 1), SpinModule (m + n - 2 * k.1)) →ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ (SpinModule m ⊗[ℂ] SpinModule n) where
  toFun x := ∑ k : Fin (min m n + 1), cgEmbed m n k (x k)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [DirectSum.smul_apply, Finset.smul_sum]
  map_lie' {A x} := by simp [lie_sum]

private lemma eigensum_eq_zero_of_distinct {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    [DecidableEq ι] (T : Module.End ℂ V) (lam : ι → ℂ) (hlam : Function.Injective lam)
    (v : ι → V) (heig : ∀ i, T (v i) = lam i • v i) (hsum : ∑ i : ι, v i = 0) : ∀ k : ι, v k = 0 := by
  have hprod : ∀ s : Finset ι, ∃ P : Module.End ℂ V, ∀ i, P (v i) = (∏ j ∈ s, (lam i - lam j)) • v i := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨1, fun i => by simp⟩
    | insert a s ha ih =>
      obtain ⟨P, hP⟩ := ih; refine ⟨(T - lam a • 1) * P, fun i => ?_⟩
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, hP, map_smul, heig, smul_smul, Finset.prod_insert ha, ← sub_smul]; congr 1; ring
  intro k; obtain ⟨P, hP⟩ := hprod (Finset.univ.erase k)
  have h0 : P (∑ i : ι, v i) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at h0; simp_rw [hP] at h0
  rw [Finset.sum_eq_single k (fun i _ hik => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩) (sub_self _), zero_smul])
    (fun h => (h (Finset.mem_univ _)).elim)] at h0
  exact (smul_eq_zero.mp h0).resolve_left <| Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hlam heq).symm

/-- `cgDirectSumToTensor m n` is injective by Casimir eigenvalue separation. -/
theorem cgDirectSumToTensor_injective (m n : ℕ) : Function.Injective (cgDirectSumToTensor m n) := by
  let lam : Fin (min m n + 1) → ℂ := fun k => ((m + n - 2 * k.1 : ℕ) : ℂ) * (((m + n - 2 * k.1 : ℕ) : ℂ) + 2)
  have hlam : Function.Injective lam := fun k₁ k₂ heq => by
    have hnat : (m + n - 2 * k₁.1) * (m + n - 2 * k₁.1 + 2) = (m + n - 2 * k₂.1) * (m + n - 2 * k₂.1 + 2) := by
      exact_mod_cast (by simpa [lam] using heq : (((m + n - 2 * k₁.1) * (m + n - 2 * k₁.1 + 2) : ℕ) : ℂ) = (((m + n - 2 * k₂.1) * (m + n - 2 * k₂.1 + 2) : ℕ) : ℂ))
    have hsub : m + n - 2 * k₁.1 = m + n - 2 * k₂.1 := by
      rcases lt_trichotomy (m + n - 2 * k₁.1) (m + n - 2 * k₂.1) with h | h | h <;> first | exact h | exact False.elim (by nlinarith)
    exact Fin.ext (by omega)
  rw [injective_iff_map_eq_zero]; intro x hx
  have hcomp := eigensum_eq_zero_of_distinct (sl2CasimirEnd (SpinModule m ⊗[ℂ] SpinModule n))
    lam hlam (fun k => cgEmbed m n k (x k)) (fun k => by rw [← sl2CasimirEnd_comm, sl2CasimirEnd_spinModule, map_smul]) hx
  exact DFinsupp.ext fun k => cgEmbed_injective m n k (by simp [hcomp k])

/-- `cgDirectSumToTensor m n` is bijective by dimension equality `∑ (m + n - 2k + 1) = (m + 1)(n + 1)`. -/
theorem cgDirectSumToTensor_bijective (m n : ℕ) : Function.Bijective (cgDirectSumToTensor m n) := by
  have : FiniteDimensional ℂ (⨁ k : Fin (min m n + 1), SpinModule (m + n - 2 * k.1)) :=
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (min m n + 1)) (fun k => SpinModule (m + n - 2 * k.1))).symm.finiteDimensional
  have hinj := cgDirectSumToTensor_injective m n
  have hfin1 : Module.finrank ℂ (⨁ k : Fin (min m n + 1), SpinModule (m + n - 2 * k.1)) = (m + 1) * (n + 1) := by
    rw [(DirectSum.linearEquivFunOnFintype ℂ (Fin (min m n + 1)) (fun k => SpinModule (m + n - 2 * k.1))).finrank_eq, Module.finrank_pi_fintype]
    simp_rw [SpinModule.finrank_eq]
    rw [Fin.sum_univ_eq_sum_range (fun k => m + n - 2 * k + 1) (min m n + 1), ← su2_clebsch_gordan_dim]
  have hfin2 : Module.finrank ℂ (SpinModule m ⊗[ℂ] SpinModule n) = (m + 1) * (n + 1) := by
    rw [Module.finrank_tensorProduct, SpinModule.finrank_eq, SpinModule.finrank_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin1.trans hfin2.symm)).mp hinj⟩

/-- **Exact `sl₂(ℂ)`-Module Clebsch–Gordan Decomposition:**
`SpinModule m ⊗[ℂ] SpinModule n ≃ₗ⁅ℂ, sl₂(ℂ)⁆ ⨁_{k=0}^{min(m, n)} SpinModule (m + n - 2k)`. -/
def spinModuleTensorEquivDirectSum (m n : ℕ) :
    (SpinModule m ⊗[ℂ] SpinModule n) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ ⨁ k : Fin (min m n + 1), SpinModule (m + n - 2 * k.1) :=
  ({ LinearEquiv.ofBijective (cgDirectSumToTensor m n).toLinearMap (cgDirectSumToTensor_bijective m n) with
      map_lie' := fun {A x} => (cgDirectSumToTensor m n).map_lie' (x := A) (m := x) } :
    (⨁ k : Fin (min m n + 1), SpinModule (m + n - 2 * k.1)) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ (SpinModule m ⊗[ℂ] SpinModule n)).symm

/-- The irreducible summand submodules `(cgEmbed m n k).range` are independent and span `SpinModule m ⊗[ℂ] SpinModule n`. -/
theorem cgSubmodules_iSupIndep_and_top (m n : ℕ) :
    iSupIndep (fun k : Fin (min m n + 1) => (cgEmbed m n k).range) ∧ (⨆ k : Fin (min m n + 1), (cgEmbed m n k).range) = ⊤ := by
  let Φ := cgDirectSumToTensor m n; let M : Fin (min m n + 1) → Type := fun j => SpinModule (m + n - 2 * j.1)
  have hof : ∀ (j : Fin (min m n + 1)) (u : M j), Φ (DirectSum.of M j u) = cgEmbed m n j u := fun j u => by
    change ∑ i : Fin (min m n + 1), cgEmbed m n i ((DirectSum.of M j u) i) = cgEmbed m n j u
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [DirectSum.of_eq_of_ne j i u hij, map_zero])
      (fun h => (h (Finset.mem_univ _)).elim), DirectSum.of_eq_same]
  refine ⟨fun k => ?_, eq_top_iff.mpr fun w _ => ?_⟩
  · have hex : ∀ z ∈ ⨆ (j : Fin (min m n + 1)) (_ : j ≠ k), (cgEmbed m n j).range, ∃ x : ⨁ j, M j, x k = 0 ∧ Φ x = z := fun z hz => by
      induction hz using LieSubmodule.iSup_induction' with
      | zero => exact ⟨0, by simp, map_zero Φ⟩
      | add _ _ _ _ h₁ h₂ => obtain ⟨x₁, hx₁, hΦ₁⟩ := h₁; obtain ⟨x₂, hx₂, hΦ₂⟩ := h₂; exact ⟨x₁ + x₂, by simp [hx₁, hx₂], by rw [map_add, hΦ₁, hΦ₂]⟩
      | mem j _ hy => induction hy using LieSubmodule.iSup_induction' with
        | zero => exact ⟨0, by simp, map_zero Φ⟩
        | add _ _ _ _ h₁ h₂ => obtain ⟨x₁, hx₁, hΦ₁⟩ := h₁; obtain ⟨x₂, hx₂, hΦ₂⟩ := h₂; exact ⟨x₁ + x₂, by simp [hx₁, hx₂], by rw [map_add, hΦ₁, hΦ₂]⟩
        | mem hjk _ hz' => obtain ⟨v, rfl⟩ := hz'; exact ⟨DirectSum.of M j v, DirectSum.of_eq_of_ne (β := M) j k v hjk.symm, hof j v⟩
    rw [disjoint_iff, eq_bot_iff]; rintro w ⟨⟨u, hu⟩, hwrest⟩; obtain ⟨x, hxk, hΦx⟩ := hex w hwrest
    have heq : DirectSum.of M k u = x := cgDirectSumToTensor_injective m n ((hof k u).trans (hu.trans hΦx.symm))
    have hu0 : u = 0 := by simpa [hxk] using congrArg (fun z : ⨁ j, M j => z k) heq
    rw [← hu, hu0, map_zero]; rfl
  · obtain ⟨x, rfl⟩ := (cgDirectSumToTensor_bijective m n).2 w; change ∑ k : Fin (min m n + 1), cgEmbed m n k (x k) ∈ _
    exact sum_mem fun k _ => LieSubmodule.mem_iSup_of_mem k (show cgEmbed m n k (x k) ∈ (cgEmbed m n k).range from ⟨x k, rfl⟩)

/-! ### 5. Master Summary Theorem & Concrete Physics Sanity Checks -/
/-- Master summary of the all-spin `SU(2)` / `sl₂(ℂ)` Clebsch–Gordan decomposition. -/
theorem su2_clebsch_gordan_master (m n : ℕ) :
    (∀ θ : ℝ, groupChar (su2SpinGroupRep m) (su2Torus θ) * groupChar (su2SpinGroupRep n) (su2Torus θ) =
      ∑ k ∈ Finset.range (min m n + 1), groupChar (su2SpinGroupRep (m + n - 2 * k)) (su2Torus θ)) ∧
    (∀ p : ℕ, (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        su2SpinCharReal m θ * su2SpinCharReal n θ * su2SpinCharReal p θ * (Real.sin θ) ^ 2 =
      if su2ClebschGordanAllowed m n p then 1 else 0) ∧
    ((m + 1) * (n + 1) = ∑ k ∈ Finset.range (min m n + 1), (m + n - 2 * k + 1)) ∧
    (((n + 1 : ℕ) : ℚ) * repDynkinIndex (.su 2) [(m : ℚ), 0] +
        ((m + 1 : ℕ) : ℚ) * repDynkinIndex (.su 2) [(n : ℚ), 0] =
      ∑ k ∈ Finset.range (min m n + 1), repDynkinIndex (.su 2) [((m + n - 2 * k : ℕ) : ℚ), 0]) ∧
    (Odd (m + n) ↔ ∀ k ∈ Finset.range (min m n + 1), Odd (m + n - 2 * k)) ∧
    Nonempty ((SpinModule m ⊗[ℂ] SpinModule n) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ ⨁ k : Fin (min m n + 1), SpinModule (m + n - 2 * k.1)) :=
  ⟨su2_clebsch_gordan_character m n, su2_clebsch_gordan_multiplicity m n, su2_clebsch_gordan_dim m n,
    su2_clebsch_gordan_dynkin m n, (su2_clebsch_gordan_witten_parity m n).1, ⟨spinModuleTensorEquivDirectSum m n⟩⟩

/-- Concrete sanity check `2 ⊗ 2 = 3 ⊕ 1` (`m = 1, n = 1`). -/
theorem su2_cg_2_tensor_2_sanity :
    (∀ θ : ℝ, groupChar (su2SpinGroupRep 1) (su2Torus θ) * groupChar (su2SpinGroupRep 1) (su2Torus θ) =
      groupChar (su2SpinGroupRep 2) (su2Torus θ) + groupChar (su2SpinGroupRep 0) (su2Torus θ)) ∧
    (su2ClebschGordanAllowed 1 1 2 ∧ su2ClebschGordanAllowed 1 1 0 ∧ ¬ su2ClebschGordanAllowed 1 1 1) ∧ (2 * 2 = 3 + 1) ∧
    (2 * repDynkinIndex (.su 2) [(1 : ℚ), 0] + 2 * repDynkinIndex (.su 2) [(1 : ℚ), 0] =
      repDynkinIndex (.su 2) [(2 : ℚ), 0] + repDynkinIndex (.su 2) [(0 : ℚ), 0]) ∧
    Nonempty ((SpinModule 1 ⊗[ℂ] SpinModule 1) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ ⨁ k : Fin 2, SpinModule (2 - 2 * k.1)) :=
  ⟨fun θ => by simpa [Finset.sum_range_succ] using su2_clebsch_gordan_character 1 1 θ, ⟨by decide, by decide, by decide⟩, rfl,
    by simpa [Finset.sum_range_succ] using su2_clebsch_gordan_dynkin 1 1, ⟨spinModuleTensorEquivDirectSum 1 1⟩⟩

/-- Concrete sanity check `2 ⊗ 3 = 4 ⊕ 2` (`m = 1, n = 2`). -/
theorem su2_cg_2_tensor_3_sanity :
    (∀ θ : ℝ, groupChar (su2SpinGroupRep 1) (su2Torus θ) * groupChar (su2SpinGroupRep 2) (su2Torus θ) =
      groupChar (su2SpinGroupRep 3) (su2Torus θ) + groupChar (su2SpinGroupRep 1) (su2Torus θ)) ∧
    (su2ClebschGordanAllowed 1 2 3 ∧ su2ClebschGordanAllowed 1 2 1 ∧ ¬ su2ClebschGordanAllowed 1 2 2) ∧ (2 * 3 = 4 + 2) ∧
    (3 * repDynkinIndex (.su 2) [(1 : ℚ), 0] + 2 * repDynkinIndex (.su 2) [(2 : ℚ), 0] =
      repDynkinIndex (.su 2) [(3 : ℚ), 0] + repDynkinIndex (.su 2) [(1 : ℚ), 0]) ∧
    Nonempty ((SpinModule 1 ⊗[ℂ] SpinModule 2) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ ⨁ k : Fin 2, SpinModule (3 - 2 * k.1)) :=
  ⟨fun θ => by simpa [Finset.sum_range_succ] using su2_clebsch_gordan_character 1 2 θ, ⟨by decide, by decide, by decide⟩, rfl,
    by simpa [Finset.sum_range_succ] using su2_clebsch_gordan_dynkin 1 2, ⟨spinModuleTensorEquivDirectSum 1 2⟩⟩

/-- Concrete sanity check `3 ⊗ 3 = 5 ⊕ 3 ⊕ 1` (`m = 2, n = 2`). -/
theorem su2_cg_3_tensor_3_sanity :
    (∀ θ : ℝ, groupChar (su2SpinGroupRep 2) (su2Torus θ) * groupChar (su2SpinGroupRep 2) (su2Torus θ) =
      groupChar (su2SpinGroupRep 4) (su2Torus θ) + groupChar (su2SpinGroupRep 2) (su2Torus θ) + groupChar (su2SpinGroupRep 0) (su2Torus θ)) ∧
    (su2ClebschGordanAllowed 2 2 4 ∧ su2ClebschGordanAllowed 2 2 2 ∧ su2ClebschGordanAllowed 2 2 0 ∧ ¬ su2ClebschGordanAllowed 2 2 3) ∧
    (3 * 3 = 5 + 3 + 1) ∧
    (3 * repDynkinIndex (.su 2) [(2 : ℚ), 0] + 3 * repDynkinIndex (.su 2) [(2 : ℚ), 0] =
      repDynkinIndex (.su 2) [(4 : ℚ), 0] + repDynkinIndex (.su 2) [(2 : ℚ), 0] + repDynkinIndex (.su 2) [(0 : ℚ), 0]) ∧
    Nonempty ((SpinModule 2 ⊗[ℂ] SpinModule 2) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ ⨁ k : Fin 3, SpinModule (4 - 2 * k.1)) :=
  ⟨fun θ => by simpa [Finset.sum_range_succ] using su2_clebsch_gordan_character 2 2 θ, ⟨by decide, by decide, by decide, by decide⟩, rfl,
    by simpa [Finset.sum_range_succ] using su2_clebsch_gordan_dynkin 2 2, ⟨spinModuleTensorEquivDirectSum 2 2⟩⟩

end
end EverythingIsALie.Lie.Representations