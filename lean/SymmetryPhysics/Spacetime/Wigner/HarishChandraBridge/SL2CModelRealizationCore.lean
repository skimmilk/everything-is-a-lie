/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CGKBridge
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Core Family-Uniqueness & Wirtinger Casimir Identities for `SL(2, ℂ)` Realization

Provides the shared algebraic and differential-operator infrastructure for matching every
constructor of `SL2CUnitaryFamily` (`trivial`, `principal n ρ h`, `complementary σ hσ0 hσ1`) to
its concrete Hilbert-space representation:
1. Central element parity (`U (-1) = (-1)^m` on spin-`m/2` `K`-types) and exact uniqueness of
   `F : SL2CUnitaryFamily` from `(c₁, c₂, U (-1), nontriviality)`.
2. Pointwise Wirtinger differential operators `sl2cDiffOp α β X` on `C^∞(ℂ, ℂ)`, preserving
   smoothness and support, with exact algebraic Casimir identities
   `-(D_{J1}² + D_{J2}² + D_{J3}²) + (D_{K1}² + D_{K2}² + D_{K3}²) = ((α(α+2) + β(β+2))/2) · id`
   and `-(D_{J1} D_{K1} + D_{J2} D_{K2} + D_{J3} D_{K3}) = (I (α(α+2) - β(β+2))/4) · id`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ContDiff Real
noncomputable section

section SL2CRealizationCore

/-! ### Section 1: Trivial Rep, Central Parity, & Family Uniqueness from `(c₁, c₂, U(-1))` -/

/-- The 1D trivial unitary representation of `SL(2, ℂ)` on `ℂ`. -/
def sl2cTrivialRep : SL2C →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun _ := LinearIsometry.id
  map_one' := rfl
  map_mul' _ _ := rfl

lemma sl2cTrivialRep_strongly_continuous (z : ℂ) :
    Continuous fun A : SL2C => sl2cTrivialRep A z := continuous_const

lemma sl2cTrivialRep_isIrreducible : IsUnitaryIrreducible sl2cTrivialRep :=
  ⟨inferInstance, fun K _ _ => by
    by_cases h : ∃ z ∈ K, z ≠ 0
    · obtain ⟨z, hzK, hz0⟩ := h
      right; exact eq_top_iff.mpr fun w _ => by
        simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0] using K.smul_mem (w * z⁻¹) hzK
    · left; push Not at h; exact eq_bot_iff.mpr fun w hw => h w hw⟩

/-- Exact realization of `SL2CUnitaryFamily.trivial` by `sl2cTrivialRep`. -/
theorem sl2cTrivialRep_realizes_trivial :
    Nonempty (SL2CGKUnitaryEquiv
      (sl2cIrredToGKModule sl2cTrivialRep sl2cTrivialRep_strongly_continuous sl2cTrivialRep_isIrreducible)
      (sl2cGKModel .trivial)) := by
  let M := sl2cIrredToGKModule sl2cTrivialRep sl2cTrivialRep_strongly_continuous sl2cTrivialRep_isIrreducible
  obtain ⟨F, ⟨e⟩, _⟩ := (sl2c_unconditional_gk_classification sl2cTrivialRep
    sl2cTrivialRep_strongly_continuous sl2cTrivialRep_isIrreducible).2.2
  have hM_J3 : ∀ v : SL2CKFinite sl2cTrivialRep sl2cTrivialRep_strongly_continuous, M.J3 v = 0 := fun v => by
    apply Subtype.ext
    change I • oneParamDeriv sl2cTrivialRep (fun t => (su2Rot3 t).1) v.1 = 0
    have hfun : (fun t : ℝ => sl2cTrivialRep (su2Rot3 t).1 v.1) = fun _ => v.1 := rfl
    rw [oneParamDeriv, hfun, deriv_const, smul_zero]
  have hF_triv : F = .trivial := by
    by_contra hne
    have hex_m : ∃ m : ℕ, m ≠ 0 ∧ F.hasKType m := by
      cases F with
      | trivial => exact absurd rfl hne
      | principal n _ _ => exact ⟨n + 2, by omega, ⟨1, by omega⟩⟩
      | complementary _ _ _ => exact ⟨2, by omega, ⟨1, rfl⟩⟩
    obtain ⟨m, hm0, hkm⟩ := hex_m
    have hne_bot : (sl2cGKModel F).highestWeightSpace m ≠ ⊥ :=
      ((sl2cGKModel_realizes_family F).2.2.2 m).mpr hkm
    obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ (sl2cGKModel F).highestWeightSpace m, w ≠ 0 := by
      by_contra h; push Not at h; exact hne_bot (eq_bot_iff.mpr h)
    have hw_J3 : (sl2cGKModel F).J3 w = (((m : ℝ) / 2 : ℝ) : ℂ) • w :=
      ((sl2cGKModel F).mem_highestWeightSpace.mp hw_mem).1
    have h0 : (sl2cGKModel F).J3 w = 0 := by
      have h1 := e.map_J3 (e.toEquiv.symm w)
      rw [hM_J3, map_zero, LinearIsometryEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hw_J3] at h0
    have hmC : (((m : ℝ) / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)
    exact hw_ne ((smul_eq_zero.mp h0).resolve_left hmC)
  subst hF_triv; exact ⟨e⟩

lemma sl2c_neg_one_eq_su2Rot3 : (-1 : SL2C) = (su2Rot3 (2 * Real.pi)).1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [su2Rot3, su2Torus, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, Circle.coe_exp,
      Complex.star_def, ← Complex.exp_conj]
  · simp [Complex.exp_neg]
  · simp
  · simp
  · simp

/-- Central-element parity: if `U (-1) = s • id`, then every `SU(2)` `K`-type spin `m / 2` of the
classifying family `F` satisfies `(-1)^m = s`. -/
lemma sl2c_parity_of_neg_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) {F : SL2CUnitaryFamily}
    (e : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F))
    {s : ℂ} (hs : ∀ x : H, U (-1) x = s • x) {m : ℕ} (hm : F.hasKType m) :
    ((-1 : ℂ) ^ m) = s := by
  let M := sl2cIrredToGKModule U hU hirr
  have hne_bot : (sl2cGKModel F).highestWeightSpace m ≠ ⊥ :=
    ((sl2cGKModel_realizes_family F).2.2.2 m).mpr hm
  obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ (sl2cGKModel F).highestWeightSpace m, w ≠ 0 := by
    by_contra h; push Not at h; exact hne_bot (eq_bot_iff.mpr h)
  let v : SL2CKFinite U hU := e.toEquiv.symm w
  have hv_ne : v.1 ≠ 0 := fun h0 => hw_ne (by
    have hv0 : v = 0 := Subtype.ext h0
    simpa [v] using congr_arg e.toEquiv hv0)
  have hv_J3 : M.J3 v = (((m : ℝ) / 2 : ℝ) : ℂ) • v := by
    apply e.toEquiv.injective; rw [e.map_J3, map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact ((sl2cGKModel F).mem_highestWeightSpace.mp hw_mem).1
  -- Solve the ODE `d/dt [exp(I (m/2) t) • U (su2Rot3 t) v] = 0` to evaluate at `t = 2π`.
  let φ : ℝ → H := fun t => Complex.exp (I * (((m : ℝ) / 2 : ℝ) : ℂ) * (t : ℂ)) • U (su2Rot3 t).1 v.1
  have hφ_deriv (t : ℝ) : HasDerivAt φ 0 t := by
    have hd_exp : HasDerivAt (fun r : ℝ => Complex.exp (I * (((m : ℝ) / 2 : ℝ) : ℂ) * (r : ℂ)))
        (Complex.exp (I * (((m : ℝ) / 2 : ℝ) : ℂ) * (t : ℂ)) * (I * (((m : ℝ) / 2 : ℝ) : ℂ))) t := by
      have h1 : HasDerivAt (fun r : ℝ => I * (((m : ℝ) / 2 : ℝ) : ℂ) * (r : ℂ)) (I * (((m : ℝ) / 2 : ℝ) : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * (((m : ℝ) / 2 : ℝ) : ℂ))
      exact h1.cexp
    have hd_U := sl2cIrredToGKModule_hasDerivAt_rot3 U hU hirr v t
    have hsm := hd_exp.smul hd_U
    refine hsm.congr_deriv ?_
    have hJ3' : ((-I) • M.J3 v).1 = (-I * (((m : ℝ) / 2 : ℝ) : ℂ)) • v.1 := by
      rw [hv_J3, smul_smul]; rfl
    change Complex.exp _ • U (su2Rot3 t).1 ((-I) • M.J3 v).1 + _ = 0
    rw [hJ3', map_smul, smul_smul, ← add_smul]
    convert zero_smul ℂ (U (su2Rot3 t).1 v.1) using 2; ring
  have hφ_const : φ (2 * Real.pi) = φ 0 := is_const_of_deriv_eq_zero
    (fun t => (hφ_deriv t).differentiableAt) (fun t => (hφ_deriv t).deriv) (2 * Real.pi) 0
  have h0 : φ 0 = v.1 := by simp [φ, su2Rot3_zero]
  have h2pi : φ (2 * Real.pi) = ((-1 : ℂ) ^ m * s) • v.1 := by
    dsimp only [φ]
    rw [← sl2c_neg_one_eq_su2Rot3, hs v.1, smul_smul]
    congr 1
    have hexp : Complex.exp (I * (((m : ℝ) / 2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
      have h1 : I * (((m : ℝ) / 2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℕ) * (Real.pi * I) := by
        push_cast; ring
      rw [h1, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hexp]
  rw [h0, h2pi] at hφ_const
  have hcoef : ((-1 : ℂ) ^ m * s - 1) • v.1 = 0 := by rw [sub_smul, one_smul, hφ_const, sub_self]
  have hmul : (-1 : ℂ) ^ m * s = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hcoef).resolve_right hv_ne)
  have hsq : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ m = (-1 : ℂ) ^ m * 1 := (mul_one _).symm
    _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * s) := by rw [hmul]
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * s := by ring
    _ = s := by rw [hsq, one_mul]

/-- Family identification for `.principal n ρ h` from `(c₁, c₂, U (-1), nontriviality)`. -/
lemma sl2c_family_eq_principal_of_casimirs
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) {F : SL2CUnitaryFamily}
    (e : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F))
    (n : ℕ) (ρ : ℝ) (hnρ : n = 0 → 0 ≤ ρ)
    (hc1 : F.casimir1Val = ((n : ℝ) / 2) ^ 2 - ρ ^ 2 - 1)
    (hc2 : F.casimir2Val = ((n : ℝ) / 2) * ρ)
    (hpar : ∀ x : H, U (-1) x = ((-1 : ℂ) ^ n) • x)
    (hnontriv : ∃ (A : SL2C) (x : H), U A x ≠ x) :
    F = .principal n ρ hnρ := by
  cases F with
  | trivial =>
    obtain ⟨et⟩ := sl2cTrivialRep_realizes_trivial
    obtain ⟨V, hV⟩ := sl2c_global_unitary_equiv_of_same_family U hU hirr sl2cTrivialRep
      sl2cTrivialRep_strongly_continuous sl2cTrivialRep_isIrreducible e et
    obtain ⟨A, x, hAx⟩ := hnontriv
    exact absurd (V.injective (hV A x)) hAx
  | complementary σ hσ0 hσ1 =>
    simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at hc1 hc2
    have hpar0 : (-1 : ℂ) ^ (0 : ℕ) = (-1 : ℂ) ^ n := sl2c_parity_of_neg_one U hU hirr e hpar ⟨0, rfl⟩
    rcases mul_eq_zero.mp hc2.symm with hn0 | hρ0
    · have hn0' : (n : ℝ) = 0 := by linarith
      rw [hn0'] at hc1; nlinarith [sq_nonneg ρ, sq_pos_of_pos hσ0]
    · rw [hρ0] at hc1
      have hsq : ((n : ℝ) / 2) ^ 2 = σ ^ 2 := by linarith
      have hn_lt : (n : ℝ) < 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hn_gt : (0 : ℝ) < (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_pos_of_pos hσ0]
      have hn1 : n = 1 := by
        have h1 : n < 2 := by exact_mod_cast hn_lt
        have h0 : 0 < n := by exact_mod_cast hn_gt
        omega
      subst hn1; norm_num at hpar0
  | principal n' ρ' hnρ' =>
    simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at hc1 hc2
    have hdiff : ((n' : ℝ) / 2) ^ 2 - ρ' ^ 2 = ((n : ℝ) / 2) ^ 2 - ρ ^ 2 := by linarith
    have hsum_sq : (((n' : ℝ) / 2) ^ 2 + ρ' ^ 2) ^ 2 = (((n : ℝ) / 2) ^ 2 + ρ ^ 2) ^ 2 := by
      linear_combination ((((n' : ℝ) / 2) ^ 2 - ρ' ^ 2) + (((n : ℝ) / 2) ^ 2 - ρ ^ 2)) * hdiff +
        4 * (((n' : ℝ) / 2) * ρ' + ((n : ℝ) / 2) * ρ) * hc2
    have hsum : ((n' : ℝ) / 2) ^ 2 + ρ' ^ 2 = ((n : ℝ) / 2) ^ 2 + ρ ^ 2 := by
      nlinarith [sq_nonneg ((n' : ℝ) / 2), sq_nonneg ρ', sq_nonneg ((n : ℝ) / 2), sq_nonneg ρ]
    have hnn' : n' = n := by
      have hsq : ((n' : ℝ) / 2) ^ 2 = ((n : ℝ) / 2) ^ 2 := by linarith
      have hr : (n' : ℝ) = (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n', Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast hr
    subst hnn'
    have hρρ' : ρ' = ρ := by
      by_cases hn0 : n' = 0
      · have h1 := hnρ' hn0; have h2 := hnρ hn0
        have hsq : ρ' ^ 2 = ρ ^ 2 := by linarith
        nlinarith
      · have hne : ((n' : ℝ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn0) two_ne_zero
        exact mul_left_cancel₀ hne hc2
    subst hρρ'; rfl

/-- Family identification for `.complementary σ hσ0 hσ1` from `(c₁, c₂, U (-1))`. -/
lemma sl2c_family_eq_complementary_of_casimirs
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) {F : SL2CUnitaryFamily}
    (e : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hc1 : F.casimir1Val = σ ^ 2 - 1) (hc2 : F.casimir2Val = 0)
    (hpar : ∀ x : H, U (-1) x = (1 : ℂ) • x) :
    F = .complementary σ hσ0 hσ1 := by
  cases F with
  | trivial =>
    simp only [SL2CUnitaryFamily.casimir1Val] at hc1; nlinarith
  | principal n' ρ' _ =>
    simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at hc1 hc2
    rcases mul_eq_zero.mp hc2 with hn0 | hρ0
    · have hn0' : (n' : ℝ) = 0 := by linarith
      rw [hn0'] at hc1; nlinarith [sq_nonneg ρ', sq_pos_of_pos hσ0]
    · rw [hρ0] at hc1
      have hsq : ((n' : ℝ) / 2) ^ 2 = σ ^ 2 := by linarith
      have hn_lt : (n' : ℝ) < 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n']
      have hn_gt : (0 : ℝ) < (n' : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n', sq_pos_of_pos hσ0]
      have hn1 : n' = 1 := by
        have h1 : n' < 2 := by exact_mod_cast hn_lt
        have h0 : 0 < n' := by exact_mod_cast hn_gt
        omega
      have hpar1 : (-1 : ℂ) ^ n' = 1 := sl2c_parity_of_neg_one U hU hirr e hpar ⟨0, by omega⟩
      subst hn1; norm_num at hpar1
  | complementary σ' hσ'0 hσ'1 =>
    simp only [SL2CUnitaryFamily.casimir1Val] at hc1
    have hss : σ' = σ := by nlinarith
    subst hss; rfl

/-! ### Section 2: Pointwise Wirtinger Differential Operators & Exact Casimir Identities -/

/-- Holomorphic Wirtinger derivative `∂_z f = (1/2) (∂_x f - i ∂_y f)`. -/
def dZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- Antiholomorphic Wirtinger derivative `∂_{z̄} f = (1/2) (∂_x f + i ∂_y f)`. -/
def dZbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

lemma fderiv_eq_dZ_dZbar {f : ℂ → ℂ} {z : ℂ} (v : ℂ) :
    fderiv ℝ f z v = v * dZ f z + star v * dZbar f z := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [dZ, dZbar, Complex.real_smul, Complex.star_def]
  have hre : (v.re : ℂ) = (v + (starRingEnd ℂ) v) / 2 := by rw [Complex.add_conj]; push_cast; ring
  have him : (v.im : ℂ) = (v - (starRingEnd ℂ) v) / (2 * I) := by
    rw [Complex.sub_conj]; field_simp [Complex.I_ne_zero]; push_cast; ring
  rw [hre, him]; field_simp [Complex.I_ne_zero]
  linear_combination (v - (starRingEnd ℂ) v) * fderiv ℝ f z I * Complex.I_sq

lemma contDiff_dZ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dZ f) := by
  have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have h2 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z I) :=
    (ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  exact contDiff_const.mul (h1.sub (contDiff_const.mul h2))

lemma contDiff_dZbar {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dZbar f) := by
  have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have h2 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z I) :=
    (ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  exact contDiff_const.mul (h1.add (contDiff_const.mul h2))

lemma dZ_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZ (fun w => f w + g w) z = dZ f z + dZ g z := by
  simp only [dZ, fderiv_fun_add hf hg, _root_.add_apply]; ring

lemma dZbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZbar (fun w => f w + g w) z = dZbar f z + dZbar g z := by
  simp only [dZbar, fderiv_fun_add hf hg, _root_.add_apply]; ring

lemma dZ_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZ (fun w => f w * g w) z = dZ f z * g z + f z * dZ g z := by
  have h1 : HasFDerivAt (fun w => f w * g w) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [dZ, h1.fderiv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma dZbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZbar (fun w => f w * g w) z = dZbar f z * g z + f z * dZbar g z := by
  have h1 : HasFDerivAt (fun w => f w * g w) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [dZbar, h1.fderiv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma dZ_const (c z : ℂ) : dZ (fun _ => c) z = 0 := by simp [dZ]
lemma dZbar_const (c z : ℂ) : dZbar (fun _ => c) z = 0 := by simp [dZbar]

lemma dZ_const_mul {f : ℂ → ℂ} (c : ℂ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dZ (fun w => c * f w) z = c * dZ f z := by
  rw [dZ_mul (differentiableAt_const c) hf, dZ_const]; ring

lemma dZbar_const_mul {f : ℂ → ℂ} (c : ℂ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dZbar (fun w => c * f w) z = c * dZbar f z := by
  rw [dZbar_mul (differentiableAt_const c) hf, dZbar_const]; ring

lemma dZ_dZbar_comm {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    dZ (dZbar f) z = dZbar (dZ f) z := by
  have hsymm : fderiv ℝ (fderiv ℝ f) z 1 I = fderiv ℝ (fderiv ℝ f) z I 1 :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) 1 I
  have hdir (v u : ℂ) : fderiv ℝ (fun w => fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
    have h1 := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
    exact congr_arg (fun L : ℂ →L[ℝ] ℂ => L u) h1.fderiv
  have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ f w 1) z :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))).differentiable (by simp) z
  have hdI : DifferentiableAt ℝ (fun w => fderiv ℝ f w I) z :=
    ((ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))).differentiable (by simp) z
  have hL : dZ (dZbar f) z = (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I +
      I * (fderiv ℝ (fderiv ℝ f) z 1 I - fderiv ℝ (fderiv ℝ f) z I 1)) := by
    have hf1 : HasFDerivAt (dZbar f) ((1 / 2 : ℂ) • (fderiv ℝ (fun w => fderiv ℝ f w 1) z +
        I • fderiv ℝ (fun w => fderiv ℝ f w I) z)) z :=
      (hd1.hasFDerivAt.fun_add (hdI.hasFDerivAt.const_smul I)).const_smul (1 / 2 : ℂ)
    simp only [dZ, hf1.fderiv, _root_.smul_apply, _root_.add_apply, smul_eq_mul, hdir]
    ring_nf; simp only [Complex.I_sq]; ring
  have hR : dZbar (dZ f) z = (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I +
      I * (fderiv ℝ (fderiv ℝ f) z I 1 - fderiv ℝ (fderiv ℝ f) z 1 I)) := by
    have hf1 : HasFDerivAt (dZ f) ((1 / 2 : ℂ) • (fderiv ℝ (fun w => fderiv ℝ f w 1) z -
        I • fderiv ℝ (fun w => fderiv ℝ f w I) z)) z :=
      (hd1.hasFDerivAt.fun_sub (hdI.hasFDerivAt.const_smul I)).const_smul (1 / 2 : ℂ)
    simp only [dZbar, hf1.fderiv, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, hdir]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hL, hR, hsymm]

/-- Holomorphic part of the infinitesimal `SL(2, ℂ)` action for `X : Mat2`. -/
def holOp (α : ℂ) (X : Mat2) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  α * (-X 1 0 * z + X 0 0) * f z + (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) * dZ f z

/-- Antiholomorphic part of the infinitesimal `SL(2, ℂ)` action for `X : Mat2`. -/
def antiholOp (β : ℂ) (X : Mat2) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  β * star (-X 1 0 * z + X 0 0) * f z + star (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) * dZbar f z

/-- Full infinitesimal `SL(2, ℂ)` differential operator `D_X(α, β) = holOp α X + antiholOp β X`. -/
def sl2cDiffOp (α β : ℂ) (X : Mat2) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  holOp α X f z + antiholOp β X f z

lemma contDiff_holOp (α : ℂ) (X : Mat2) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (holOp α X f) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => α * (-X 1 0 * z + X 0 0) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun z : ℂ => X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1 :=
    ((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).sub contDiff_const
  exact (h1.mul hf).add (h2.mul (contDiff_dZ hf))

lemma contDiff_antiholOp (β : ℂ) (X : Mat2) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (antiholOp β X f) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => β * star (-X 1 0 * z + X 0 0) :=
    contDiff_const.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have h2 : ContDiff ℝ ∞ fun z : ℂ => star (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).sub contDiff_const)
  exact (h1.mul hf).add (h2.mul (contDiff_dZbar hf))

lemma contDiff_sl2cDiffOp (α β : ℂ) (X : Mat2) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sl2cDiffOp α β X f) :=
  (contDiff_holOp α X hf).add (contDiff_antiholOp β X hf)

lemma tsupport_sl2cDiffOp_subset (α β : ℂ) (X : Mat2) (f : ℂ → ℂ) :
    tsupport (sl2cDiffOp α β X f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra hnot
  have hU : (tsupport f)ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hnot
  have hev : f =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem hU fun w hw => image_eq_zero_of_notMem_tsupport hw
  have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hfd0 : fderiv ℝ f z = 0 := by rw [hev.fderiv_eq]; simp
  exact hz (by simp [sl2cDiffOp, holOp, antiholOp, dZ, dZbar, hf0, hfd0])

private lemma fderiv_hol_poly (a b c z : ℂ) :
    fderiv ℝ (fun w : ℂ => a * w ^ 2 + b * w + c) z =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * a * z + b)).restrictScalars ℝ := by
  have h1 : HasDerivAt (fun w : ℂ => a * w ^ 2 + b * w + c) (2 * a * z + b) z :=
    ((((hasDerivAt_pow 2 z).const_mul a).add ((hasDerivAt_id z).const_mul b)).add (hasDerivAt_const z c)).congr_deriv (by ring)
  exact (h1.hasFDerivAt.restrictScalars ℝ).fderiv

private lemma dZ_hol_poly (a b c z : ℂ) : dZ (fun w : ℂ => a * w ^ 2 + b * w + c) z = 2 * a * z + b := by
  rw [dZ, fderiv_hol_poly]; simp; ring_nf; simp [Complex.I_sq]; ring

private lemma dZbar_hol_poly (a b c z : ℂ) : dZbar (fun w : ℂ => a * w ^ 2 + b * w + c) z = 0 := by
  rw [dZbar, fderiv_hol_poly]; simp; ring_nf; simp [Complex.I_sq]

private lemma fderiv_antihol_poly (a b c z : ℂ) :
    fderiv ℝ (fun w : ℂ => star (a * w ^ 2 + b * w + c)) z =
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * a * z + b)).restrictScalars ℝ) := by
  have h1 : HasDerivAt (fun w : ℂ => a * w ^ 2 + b * w + c) (2 * a * z + b) z :=
    ((((hasDerivAt_pow 2 z).const_mul a).add ((hasDerivAt_id z).const_mul b)).add (hasDerivAt_const z c)).congr_deriv (by ring)
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)).fderiv

private lemma dZ_antihol_poly (a b c z : ℂ) : dZ (fun w : ℂ => star (a * w ^ 2 + b * w + c)) z = 0 := by
  rw [dZ, fderiv_antihol_poly]; simp; ring_nf; simp [Complex.I_sq]

private lemma dZbar_antihol_poly (a b c z : ℂ) :
    dZbar (fun w : ℂ => star (a * w ^ 2 + b * w + c)) z = star (2 * a * z + b) := by
  rw [dZbar, fderiv_antihol_poly]; simp; ring_nf; simp [Complex.I_sq, map_ofNat]; ring

private lemma diffAt_quad_poly (X : Mat2) (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1) z :=
  (((differentiableAt_const _).fun_mul (differentiableAt_fun_id.fun_pow 2)).fun_sub
    ((differentiableAt_const _).fun_mul differentiableAt_fun_id)).fun_sub (differentiableAt_const _)

private lemma diffAt_lin_poly (c : ℂ) (X : Mat2) (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => c * (-X 1 0 * w + X 0 0)) z :=
  (differentiableAt_const c).fun_mul (((differentiableAt_const _).fun_mul differentiableAt_fun_id).fun_add (differentiableAt_const _))

private lemma diffAt_star_lin_poly (X : Mat2) (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => star (-X 1 0 * w + X 0 0)) z :=
  Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z
    (((differentiableAt_const _).fun_mul differentiableAt_fun_id).fun_add (differentiableAt_const _))

private lemma holOp_antiholOp_comm (α β : ℂ) (X Y : Mat2) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    holOp α X (antiholOp β Y f) z = antiholOp β Y (holOp α X f) z := by
  have hfd : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
  have hdz : DifferentiableAt ℝ (dZ f) z := (contDiff_dZ hf).differentiable (by simp) z
  have hdzb : DifferentiableAt ℝ (dZbar f) z := (contDiff_dZbar hf).differentiable (by simp) z
  have hpX := diffAt_quad_poly X z; have hqX := diffAt_lin_poly α X z
  have hpY : DifferentiableAt ℝ (fun w : ℂ => star (Y 1 0 * w ^ 2 - 2 * Y 0 0 * w - Y 0 1)) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (diffAt_quad_poly Y z)
  have hqY : DifferentiableAt ℝ (fun w : ℂ => β * star (-Y 1 0 * w + Y 0 0)) z :=
    (differentiableAt_const β).fun_mul (diffAt_star_lin_poly Y z)
  have hdz_qY : dZ (fun w : ℂ => β * star (-Y 1 0 * w + Y 0 0)) z = 0 := by
    rw [dZ_const_mul β (diffAt_star_lin_poly Y z), show dZ (fun w : ℂ => star (-Y 1 0 * w + Y 0 0)) z = 0 by
      simpa using dZ_antihol_poly 0 (-Y 1 0) (Y 0 0) z, mul_zero]
  have hdz_pY : dZ (fun w : ℂ => star (Y 1 0 * w ^ 2 - 2 * Y 0 0 * w - Y 0 1)) z = 0 := by
    simpa [sub_eq_add_neg, neg_mul] using dZ_antihol_poly (Y 1 0) (-2 * Y 0 0) (-Y 0 1) z
  have hdzb_qX : dZbar (fun w : ℂ => α * (-X 1 0 * w + X 0 0)) z = 0 := by
    rw [dZbar_const_mul α (((differentiableAt_const _).fun_mul differentiableAt_fun_id).fun_add (differentiableAt_const _)),
      show dZbar (fun w : ℂ => -X 1 0 * w + X 0 0) z = 0 by simpa using dZbar_hol_poly 0 (-X 1 0) (X 0 0) z, mul_zero]
  have hdzb_pX : dZbar (fun w : ℂ => X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1) z = 0 := by
    simpa [sub_eq_add_neg, neg_mul] using dZbar_hol_poly (X 1 0) (-2 * X 0 0) (-X 0 1) z
  have hA : antiholOp β Y f = fun w => (β * star (-Y 1 0 * w + Y 0 0)) * f w +
      star (Y 1 0 * w ^ 2 - 2 * Y 0 0 * w - Y 0 1) * dZbar f w := rfl
  have hH : holOp α X f = fun w => (α * (-X 1 0 * w + X 0 0)) * f w +
      (X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1) * dZ f w := rfl
  simp only [holOp, antiholOp]; rw [hA, hH]
  rw [dZ_add (hqY.fun_mul hfd) (hpY.fun_mul hdzb), dZ_mul hqY hfd, dZ_mul hpY hdzb, hdz_qY, hdz_pY,
    dZbar_add (hqX.fun_mul hfd) (hpX.fun_mul hdz), dZbar_mul hqX hfd, dZbar_mul hpX hdz, hdzb_qX, hdzb_pX,
    dZ_dZbar_comm hf z]
  ring

private lemma holOp_sq_expand (α : ℂ) (X : Mat2) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    holOp α X (holOp α X f) z =
      (α ^ 2 * (-X 1 0 * z + X 0 0) ^ 2 + (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) * (-α * X 1 0)) * f z +
      (2 * α * (-X 1 0 * z + X 0 0) + (2 * X 1 0 * z - 2 * X 0 0)) * (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) * dZ f z +
      (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) ^ 2 * dZ (dZ f) z := by
  have hfd : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
  have hdz : DifferentiableAt ℝ (dZ f) z := (contDiff_dZ hf).differentiable (by simp) z
  have hpX := diffAt_quad_poly X z; have hqX := diffAt_lin_poly α X z
  have hdz_q : dZ (fun w : ℂ => α * (-X 1 0 * w + X 0 0)) z = -α * X 1 0 := by
    rw [dZ_const_mul α (((differentiableAt_const _).fun_mul differentiableAt_fun_id).fun_add (differentiableAt_const _)),
      show dZ (fun w : ℂ => -X 1 0 * w + X 0 0) z = -X 1 0 by simpa using dZ_hol_poly 0 (-X 1 0) (X 0 0) z]; ring
  have hdz_p : dZ (fun w : ℂ => X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1) z = 2 * X 1 0 * z - 2 * X 0 0 := by
    simpa [sub_eq_add_neg, neg_mul] using dZ_hol_poly (X 1 0) (-2 * X 0 0) (-X 0 1) z
  have hH : holOp α X f = fun w => (α * (-X 1 0 * w + X 0 0)) * f w +
      (X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1) * dZ f w := rfl
  simp only [holOp]; rw [hH]
  rw [dZ_add (hqX.fun_mul hfd) (hpX.fun_mul hdz), dZ_mul hqX hfd, dZ_mul hpX hdz, hdz_q, hdz_p]; ring

private lemma antiholOp_sq_expand (β : ℂ) (X : Mat2) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    antiholOp β X (antiholOp β X f) z =
      (β ^ 2 * star (-X 1 0 * z + X 0 0) ^ 2 + star (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) * (β * star (-X 1 0))) * f z +
      (2 * β * star (-X 1 0 * z + X 0 0) + star (2 * X 1 0 * z - 2 * X 0 0)) * star (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) * dZbar f z +
      star (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1) ^ 2 * dZbar (dZbar f) z := by
  have hfd : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
  have hdzb : DifferentiableAt ℝ (dZbar f) z := (contDiff_dZbar hf).differentiable (by simp) z
  have hpX : DifferentiableAt ℝ (fun w : ℂ => star (X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1)) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (diffAt_quad_poly X z)
  have hqX : DifferentiableAt ℝ (fun w : ℂ => β * star (-X 1 0 * w + X 0 0)) z :=
    (differentiableAt_const β).fun_mul (diffAt_star_lin_poly X z)
  have hdzb_q : dZbar (fun w : ℂ => β * star (-X 1 0 * w + X 0 0)) z = β * star (-X 1 0) := by
    rw [dZbar_const_mul β (diffAt_star_lin_poly X z),
      show dZbar (fun w : ℂ => star (-X 1 0 * w + X 0 0)) z = star (-X 1 0) by
        simpa using dZbar_antihol_poly 0 (-X 1 0) (X 0 0) z]
  have hdzb_p : dZbar (fun w : ℂ => star (X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1)) z = star (2 * X 1 0 * z - 2 * X 0 0) := by
    simpa [sub_eq_add_neg, neg_mul] using dZbar_antihol_poly (X 1 0) (-2 * X 0 0) (-X 0 1) z
  have hA : antiholOp β X f = fun w => (β * star (-X 1 0 * w + X 0 0)) * f w +
      star (X 1 0 * w ^ 2 - 2 * X 0 0 * w - X 0 1) * dZbar f w := rfl
  simp only [antiholOp]; rw [hA]
  rw [dZbar_add (hqX.fun_mul hfd) (hpX.fun_mul hdzb), dZbar_mul hqX hfd, dZbar_mul hpX hdzb, hdzb_q, hdzb_p]; ring

private lemma holOp_sum_sq (α : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    holOp α sl2cMatJ1 (holOp α sl2cMatJ1 f) z + holOp α sl2cMatJ2 (holOp α sl2cMatJ2 f) z +
      holOp α sl2cMatJ3 (holOp α sl2cMatJ3 f) z = (-(α * (α + 2) / 4)) * f z := by
  rw [holOp_sq_expand α sl2cMatJ1 hf z, holOp_sq_expand α sl2cMatJ2 hf z, holOp_sq_expand α sl2cMatJ3 hf z]
  simp only [sl2cMatJ1, sl2cMatJ2, sl2cMatJ3]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma antiholOp_sum_sq (β : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    antiholOp β sl2cMatJ1 (antiholOp β sl2cMatJ1 f) z + antiholOp β sl2cMatJ2 (antiholOp β sl2cMatJ2 f) z +
      antiholOp β sl2cMatJ3 (antiholOp β sl2cMatJ3 f) z = (-(β * (β + 2) / 4)) * f z := by
  rw [antiholOp_sq_expand β sl2cMatJ1 hf z, antiholOp_sq_expand β sl2cMatJ2 hf z, antiholOp_sq_expand β sl2cMatJ3 hf z]
  simp only [sl2cMatJ1, sl2cMatJ2, sl2cMatJ3, Complex.star_def, map_sub, map_add, map_mul, map_neg,
    map_pow, map_div₀, map_one, map_ofNat, Complex.conj_I, map_zero]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma sl2cDiffOp_K_eq (α β : ℂ) (X Y : Mat2) (hY : ∀ i j, Y i j = I * X i j) (f : ℂ → ℂ) (z : ℂ) :
    sl2cDiffOp α β Y f z = I * holOp α X f z - I * antiholOp β X f z := by
  simp only [sl2cDiffOp, holOp, antiholOp, hY, Complex.star_def, map_sub, map_add, map_mul, map_neg,
    map_pow, map_ofNat, Complex.conj_I]; ring

private lemma sl2cMatK_eq_I_mul_J :
    (∀ i j, sl2cMatK1 i j = I * sl2cMatJ1 i j) ∧ (∀ i j, sl2cMatK2 i j = I * sl2cMatJ2 i j) ∧
    (∀ i j, sl2cMatK3 i j = I * sl2cMatJ3 i j) :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [sl2cMatK1, sl2cMatJ1] <;> ring_nf <;> simp [Complex.I_sq] <;> ring,
   fun i j => by fin_cases i <;> fin_cases j <;> simp [sl2cMatK2, sl2cMatJ2] <;> ring,
   fun i j => by fin_cases i <;> fin_cases j <;> simp [sl2cMatK3, sl2cMatJ3] <;> ring_nf <;> simp [Complex.I_sq] <;> ring⟩

private lemma hol_antihol_lin (α β : ℂ) (X : Mat2) (z : ℂ) :
    (∀ g₁ g₂, ContDiff ℝ ∞ g₁ → ContDiff ℝ ∞ g₂ →
      holOp α X (fun w => g₁ w + g₂ w) z = holOp α X g₁ z + holOp α X g₂ z ∧
      antiholOp β X (fun w => g₁ w + g₂ w) z = antiholOp β X g₁ z + antiholOp β X g₂ z) ∧
    (∀ c g, ContDiff ℝ ∞ g →
      holOp α X (fun w => c * g w) z = c * holOp α X g z ∧
      antiholOp β X (fun w => c * g w) z = c * antiholOp β X g z) :=
  ⟨fun _ _ hg₁ hg₂ => ⟨by simp only [holOp, dZ_add (hg₁.differentiable (by simp) z) (hg₂.differentiable (by simp) z)]; ring,
    by simp only [antiholOp, dZbar_add (hg₁.differentiable (by simp) z) (hg₂.differentiable (by simp) z)]; ring⟩,
   fun c _ hg => ⟨by simp only [holOp, dZ_mul (differentiableAt_const c) (hg.differentiable (by simp) z), dZ_const]; ring,
    by simp only [antiholOp, dZbar_mul (differentiableAt_const c) (hg.differentiable (by simp) z), dZbar_const]; ring⟩⟩

/-- **Exact Pointwise First Casimir Identity** on `C^∞(ℂ, ℂ)` for `sl2cDiffOp α β`. -/
theorem sl2cDiffOp_casimir1 (α β : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    -(sl2cDiffOp α β sl2cMatJ1 (sl2cDiffOp α β sl2cMatJ1 f) z +
      sl2cDiffOp α β sl2cMatJ2 (sl2cDiffOp α β sl2cMatJ2 f) z +
      sl2cDiffOp α β sl2cMatJ3 (sl2cDiffOp α β sl2cMatJ3 f) z) +
     (sl2cDiffOp α β sl2cMatK1 (sl2cDiffOp α β sl2cMatK1 f) z +
      sl2cDiffOp α β sl2cMatK2 (sl2cDiffOp α β sl2cMatK2 f) z +
      sl2cDiffOp α β sl2cMatK3 (sl2cDiffOp α β sl2cMatK3 f) z) =
    ((α * (α + 2) + β * (β + 2)) / 2) * f z := by
  have hpair (X Y : Mat2) (hXY : ∀ i j, Y i j = I * X i j) :
      -(sl2cDiffOp α β X (sl2cDiffOp α β X f) z) + sl2cDiffOp α β Y (sl2cDiffOp α β Y f) z =
        -2 * (holOp α X (holOp α X f) z + antiholOp β X (antiholOp β X f) z) := by
    have ⟨hL_add, hL_smul⟩ := hol_antihol_lin α β X z
    have h1 : sl2cDiffOp α β X (sl2cDiffOp α β X f) z =
        holOp α X (holOp α X f) z + holOp α X (antiholOp β X f) z +
        antiholOp β X (holOp α X f) z + antiholOp β X (antiholOp β X f) z := by
      have hha := hL_add (holOp α X f) (antiholOp β X f) (contDiff_holOp α X hf) (contDiff_antiholOp β X hf)
      have hfn : sl2cDiffOp α β X f = fun w => holOp α X f w + antiholOp β X f w := rfl
      simp only [sl2cDiffOp]; rw [hfn, hha.1, hha.2]; ring
    have h2 : sl2cDiffOp α β Y (sl2cDiffOp α β Y f) z =
        -(holOp α X (holOp α X f) z) + holOp α X (antiholOp β X f) z +
        antiholOp β X (holOp α X f) z - antiholOp β X (antiholOp β X f) z := by
      have hfn : sl2cDiffOp α β Y f = fun w => I * holOp α X f w + (-I) * antiholOp β X f w := funext fun w => by
        rw [sl2cDiffOp_K_eq α β X Y hXY f w]; ring
      rw [sl2cDiffOp_K_eq α β X Y hXY, hfn]
      have hha := hL_add (fun w => I * holOp α X f w) (fun w => (-I) * antiholOp β X f w)
        (contDiff_const.mul (contDiff_holOp α X hf)) (contDiff_const.mul (contDiff_antiholOp β X hf))
      have hs1 := hL_smul I (holOp α X f) (contDiff_holOp α X hf)
      have hs2 := hL_smul (-I) (antiholOp β X f) (contDiff_antiholOp β X hf)
      rw [hha.1, hha.2, hs1.1, hs1.2, hs2.1, hs2.2]; ring_nf; simp only [Complex.I_sq]; ring
    rw [h1, h2]; ring
  rcases sl2cMatK_eq_I_mul_J with ⟨hK1, hK2, hK3⟩
  have hsum := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (hpair _ _ hK1) (hpair _ _ hK2)) (hpair _ _ hK3)
  linear_combination hsum - 2 * holOp_sum_sq α hf z - 2 * antiholOp_sum_sq β hf z

/-- **Exact Pointwise Second Casimir Identity** on `C^∞(ℂ, ℂ)` for `sl2cDiffOp α β`. -/
theorem sl2cDiffOp_casimir2 (α β : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    -(sl2cDiffOp α β sl2cMatJ1 (sl2cDiffOp α β sl2cMatK1 f) z +
      sl2cDiffOp α β sl2cMatJ2 (sl2cDiffOp α β sl2cMatK2 f) z +
      sl2cDiffOp α β sl2cMatJ3 (sl2cDiffOp α β sl2cMatK3 f) z) =
    (I * (α * (α + 2) - β * (β + 2)) / 4) * f z := by
  have hpair (X Y : Mat2) (hXY : ∀ i j, Y i j = I * X i j) :
      -(sl2cDiffOp α β X (sl2cDiffOp α β Y f) z) =
        -I * (holOp α X (holOp α X f) z - antiholOp β X (antiholOp β X f) z) := by
    have ⟨hL_add, hL_smul⟩ := hol_antihol_lin α β X z
    have hfn : sl2cDiffOp α β Y f = fun w => I * holOp α X f w + (-I) * antiholOp β X f w := funext fun w => by
      rw [sl2cDiffOp_K_eq α β X Y hXY f w]; ring
    rw [hfn]; simp only [sl2cDiffOp]
    have hha := hL_add (fun w => I * holOp α X f w) (fun w => (-I) * antiholOp β X f w)
      (contDiff_const.mul (contDiff_holOp α X hf)) (contDiff_const.mul (contDiff_antiholOp β X hf))
    have hs1 := hL_smul I (holOp α X f) (contDiff_holOp α X hf)
    have hs2 := hL_smul (-I) (antiholOp β X f) (contDiff_antiholOp β X hf)
    rw [hha.1, hha.2, hs1.1, hs1.2, hs2.1, hs2.2, holOp_antiholOp_comm α β X X hf z]; ring
  rcases sl2cMatK_eq_I_mul_J with ⟨hK1, hK2, hK3⟩
  have hsum := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (hpair _ _ hK1) (hpair _ _ hK2)) (hpair _ _ hK3)
  linear_combination hsum - I * holOp_sum_sq α hf z + I * antiholOp_sum_sq β hf z

end SL2CRealizationCore

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
