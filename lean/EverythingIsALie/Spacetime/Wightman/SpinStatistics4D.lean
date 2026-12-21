/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.WightmanAxioms4D

/-!
# 4D Spin–Statistics Theorem (Pauli–Burgoyne–Lüders–Zumino) and Källén–Lehmann Sanity Checks

1. **Extended-Tube Reflection & Jost Cancellation:** Using `(-1, 1) ∈ SL(2, ℂ) × SL(2, ℂ)`
   (`z ↦ -z`) and `jostPointSL2C = diag(i, -i)` mapping `pureImagTime 1 = (-i, 0, 0, 0) ∈ 𝒯₁`
   to `(0, 0, 0, 1)`, we prove `Tr(W₋(-w)) = (-1)^parity Tr(W₋(w))` and deduce that
   wrong-statistics spacelike locality forces `Tr(W₊(-i e₀)) + Tr(W₋(-i e₀)) = 0`.
2. **4D Spin–Statistics Theorem:** Combining the wrong-statistics trace identity with positivity
   of the diagonal Laplace-tempered spectral measures `μ_±` on `ClosedForwardCone`, we prove:
   - Integer spin (`Even ρ.parity`) + spacelike anticommutation `⇒ φ_α(f) Ω = 0 ∧ φ_α†(f) Ω = 0`.
   - Half-integer spin (`Odd ρ.parity`) + spacelike commutation `⇒ φ_α(f) Ω = 0 ∧ φ_α†(f) Ω = 0`.
   - General `(j₁, j₂)` tensor spinors `generalSpinorRep n₁ n₂` (`parity = n₁ + n₂ = 2 j₁ + 2 j₂`).
3. **Massive Källén–Lehmann Positivity & Non-Vacuity Witnesses:**
   - Pointwise Hermitian positive-semidefiniteness and Lorentz covariance of Weyl (`p_μ σ^μ`)
     and massive Dirac (`(p_μ γ^μ ± m) γ⁰`) spectral weights, plus exact massive Dirac
     anticommutation cancellation `M₊(p) + γ⁵ M₋(p) (-γ⁵) = 0`.
   - Nontrivial `KallenLehmannTwoPoint` witnesses for massless scalar `(0, 0)` (bosonic),
     massless left Weyl `(1/2, 0)` (fermionic), and massless Dirac `(1/2, 0) ⊕ (0, 1/2)`
     (fermionic), plus a full Hilbert-space `WightmanField4D scalarSpinorRep ℂ` instance.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Extended-Tube Reflection and Jost-Point Cancellation -/

/-- Complex Lorentz reflection `z ↦ -z` on the extended tube transforms `W₋(-w)` by `(-1, 1)`. -/
theorem extendedTube_neg_transform {d : ℕ} {ρ : SpinorRep d} (W : KallenLehmannTwoPoint ρ)
    {w : Fin 4 → ℂ} (hw : w ∈ ExtendedTube) :
    W.W_minus (-w) = ρ.holoRep (-1, 1) * W.W_minus w * ρ.adjHoloRep (-1) 1 := by
  rw [← complexLorentzAct_neg_one_one w]; exact W.covariant_minus (-1) 1 hw

/-- Under `w ↦ -w`, the trace of `W₋` picks up the exact spin-parity sign `(-1)^ρ.parity`. -/
theorem trace_extendedTube_neg {d : ℕ} {ρ : SpinorRep d} (W : KallenLehmannTwoPoint ρ)
    {w : Fin 4 → ℂ} (hw : w ∈ ExtendedTube) :
    (W.W_minus (-w)).trace = ((-1 : ℂ) ^ ρ.parity) * (W.W_minus w).trace := by
  rw [extendedTube_neg_transform W hw, Matrix.trace_mul_cycle, ρ.holo_adj_neg_one_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma tachyonicRep_one_mem_spacelike : tachyonicRep 1 ∈ SpacelikeSet := by
  change minkNormSq (tachyonicRep 1) < 0; simp [minkNormSq_eq, tachyonicRep]
private lemma realVecC_neg (x : Momentum) : realVecC (-x) = -realVecC x := by ext μ; simp [realVecC]

/-- Pulling a spacelike locality relation at `(0, 0, 0, 1)` back to `pureImagTime 1 ∈ 𝒯₁`
cancels the invertible complex Lorentz lift `jostPointSL2C`. -/
theorem jost_pullback_eq_zero {d : ℕ} {ρ : SpinorRep d} (W : KallenLehmannTwoPoint ρ) (ε : ℂ)
    (hloc : W.W_plus (realVecC (tachyonicRep 1)) + ε • W.W_minus (realVecC (-tachyonicRep 1)) = 0) :
    W.W_plus (pureImagTime 1) +
      ε • (ρ.holoRep (-1, 1) * W.W_minus (pureImagTime 1) * ρ.adjHoloRep (-1) 1) = 0 := by
  have hz : pureImagTime 1 ∈ ExtendedTube :=
    forwardTube_subset_extendedTube (pureImagTime_mem_forwardTube zero_lt_one)
  have hξ : realVecC (tachyonicRep 1) ∈ ExtendedTube :=
    spacelike_mem_extendedTube tachyonicRep_one_mem_spacelike
  have h1 : W.W_plus (realVecC (tachyonicRep 1)) =
      ρ.holoRep (jostPointSL2C, 1) * W.W_plus (pureImagTime 1) * ρ.adjHoloRep jostPointSL2C 1 := by
    rw [← jost_point_from_forwardTube 1]; exact W.covariant_plus jostPointSL2C 1 hz
  have h2 : W.W_minus (realVecC (-tachyonicRep 1)) = ρ.holoRep (jostPointSL2C, 1) *
      (ρ.holoRep (-1, 1) * W.W_minus (pureImagTime 1) * ρ.adjHoloRep (-1) 1) * ρ.adjHoloRep jostPointSL2C 1 := by
    rw [realVecC_neg, extendedTube_neg_transform W hξ, ← jost_point_from_forwardTube 1, W.covariant_minus jostPointSL2C 1 hz]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρ.holoRep (-1, 1)) (ρ.holoRep (jostPointSL2C, 1)),
      ρ.holoRep_neg_one_one_comm jostPointSL2C 1, Matrix.mul_assoc, ρ.adjHoloRep_neg_one_one_comm jostPointSL2C 1]
  rw [h1, h2] at hloc
  have hfac : ρ.holoRep (jostPointSL2C, 1) * (W.W_plus (pureImagTime 1) +
      ε • (ρ.holoRep (-1, 1) * W.W_minus (pureImagTime 1) * ρ.adjHoloRep (-1) 1)) * ρ.adjHoloRep jostPointSL2C 1 = 0 := by
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using hloc
  have hL := congr_arg (fun M => ρ.holoRep (jostPointSL2C⁻¹, 1⁻¹) * M * ρ.adjHoloRep jostPointSL2C⁻¹ 1⁻¹) hfac
  simp only [Matrix.mul_zero, Matrix.zero_mul] at hL
  rw [← Matrix.mul_assoc (ρ.holoRep (jostPointSL2C⁻¹, 1⁻¹)), ← Matrix.mul_assoc (ρ.holoRep (jostPointSL2C⁻¹, 1⁻¹)),
    ρ.holoRep_inv_mul jostPointSL2C 1, Matrix.one_mul, Matrix.mul_assoc _ (ρ.adjHoloRep jostPointSL2C 1),
    ρ.adjHoloRep_mul_inv jostPointSL2C 1, Matrix.mul_one] at hL; exact hL

/-- Under wrong statistics (`ε = (-1)^ρ.parity`), the sum of traces at `(-i, 0, 0, 0)` vanishes. -/
theorem trace_pureImagTime_sum_eq_zero_of_wrong_statistics {d : ℕ} {ρ : SpinorRep d}
    (W : KallenLehmannTwoPoint ρ)
    (hwrong : W.W_plus (realVecC (tachyonicRep 1)) +
      ((-1 : ℂ) ^ ρ.parity) • W.W_minus (realVecC (-tachyonicRep 1)) = 0) :
    (W.W_plus (pureImagTime 1)).trace + (W.W_minus (pureImagTime 1)).trace = 0 := by
  have h0 := congr_arg Matrix.trace (jost_pullback_eq_zero W ((-1 : ℂ) ^ ρ.parity) hwrong)
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle,
    ρ.holo_adj_neg_one_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_zero, ← mul_assoc, ← mul_pow] at h0
  simpa using h0

/-! ### Section 2: The 4D Spin–Statistics Theorem -/

/-- If `Tr(W₊(-i e₀)) + Tr(W₋(-i e₀)) = 0`, positivity of the Laplace spectral measures forces
every diagonal spectral measure `μ₊ α` and `μ₋ α` to vanish identically. -/
theorem kallenLehmann_measures_eq_zero_of_trace_sum_zero {d : ℕ} {ρ : SpinorRep d}
    (W : KallenLehmannTwoPoint ρ)
    (htr : (W.W_plus (pureImagTime 1)).trace + (W.W_minus (pureImagTime 1)).trace = 0) :
    ∀ α : Fin d, W.μ_plus α = 0 ∧ W.μ_minus α = 0 := by
  have hre : ∑ α : Fin d,
      ((∫ p : Momentum, Real.exp (-1 * p 0) ∂(W.μ_plus α)) +
       (∫ p : Momentum, Real.exp (-1 * p 0) ∂(W.μ_minus α))) = 0 := by
    have h := congr_arg Complex.re htr
    simp only [Matrix.trace, Matrix.diag_apply, Complex.add_re, Complex.zero_re, Complex.re_sum,
      W.diag_laplace_plus _ 1 zero_lt_one, W.diag_laplace_minus _ 1 zero_lt_one,
      Complex.ofReal_re, ← Finset.sum_add_distrib] at h
    exact h
  have hnn_p (α : Fin d) : 0 ≤ ∫ p : Momentum, Real.exp (-1 * p 0) ∂(W.μ_plus α) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hnn_m (α : Fin d) : 0 ≤ ∫ p : Momentum, Real.exp (-1 * p 0) ∂(W.μ_minus α) := integral_nonneg fun _ => (Real.exp_pos _).le
  intro α
  have hα := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => add_nonneg (hnn_p i) (hnn_m i)).mp hre α (Finset.mem_univ α)
  exact ⟨(laplace_integral_eq_zero_iff (W.tempered_plus α 1 zero_lt_one)).mp (by linarith [hnn_p α, hnn_m α]),
         (laplace_integral_eq_zero_iff (W.tempered_minus α 1 zero_lt_one)).mp (by linarith [hnn_p α, hnn_m α])⟩

/-- **2-Point Spin–Statistics Theorem:** Wrong-statistics spacelike locality forces all
Källén–Lehmann diagonal spectral measures to vanish identically. -/
theorem spin_statistics_measures_zero {d : ℕ} {ρ : SpinorRep d} (W : KallenLehmannTwoPoint ρ)
    (hwrong : (Even ρ.parity ∧ SatisfiesSpacelikeAnticomm W) ∨
              (Odd ρ.parity ∧ SatisfiesSpacelikeComm W)) :
    ∀ α : Fin d, W.μ_plus α = 0 ∧ W.μ_minus α = 0 := by
  refine kallenLehmann_measures_eq_zero_of_trace_sum_zero W
    (trace_pureImagTime_sum_eq_zero_of_wrong_statistics W ?_)
  rcases hwrong with ⟨heven, hanti⟩ | ⟨hodd, hcomm⟩
  · rw [Even.neg_one_pow heven, one_smul]; exact hanti (tachyonicRep 1) tachyonicRep_one_mem_spacelike
  · rw [Odd.neg_one_pow hodd, neg_one_smul, ← sub_eq_add_neg]; exact hcomm (tachyonicRep 1) tachyonicRep_one_mem_spacelike

private lemma field_vac_eq_zero_of_measures_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) (hμ : ∀ α : Fin d, F.twoPoint.μ_plus α = 0 ∧ F.twoPoint.μ_minus α = 0) :
    ∀ (α : Fin d) (f : TestFn4D),
      F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
  intro α f
  have h1 : ‖(F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 = 0 := by rw [F.norm_sq_field_vac α f, (hμ α).2]; simp
  have h2 : ‖(F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 = 0 := by rw [F.norm_sq_fieldAdj_vac α f, (hμ α).1]; simp
  exact ⟨Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1)), Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))⟩

/-- **4D Spin–Statistics Theorem (Bosons):** Integer-spin (`Even ρ.parity`) + spacelike anticommutation `⇒ φ Ω = 0`. -/
theorem spin_statistics_4d_boson_anticomm_vanishes {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : WightmanField4D ρ H)
    (heven : Even ρ.parity) (hanti : SatisfiesSpacelikeAnticomm F.twoPoint) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  field_vac_eq_zero_of_measures_zero F (spin_statistics_measures_zero F.twoPoint (Or.inl ⟨heven, hanti⟩))

/-- **4D Spin–Statistics Theorem (Fermions):** Half-integer-spin (`Odd ρ.parity`) + spacelike commutation `⇒ φ Ω = 0`. -/
theorem spin_statistics_4d_fermion_comm_vanishes {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : WightmanField4D ρ H)
    (hodd : Odd ρ.parity) (hcomm : SatisfiesSpacelikeComm F.twoPoint) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  field_vac_eq_zero_of_measures_zero F (spin_statistics_measures_zero F.twoPoint (Or.inr ⟨hodd, hcomm⟩))

/-- **General `(j₁, j₂)` 4D Spin–Statistics Theorem:** For `generalSpinorRep n₁ n₂` (`n₁ = 2 j₁`, `n₂ = 2 j₂`). -/
theorem spin_statistics_4d_general {n₁ n₂ : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : WightmanField4D (generalSpinorRep n₁ n₂) H)
    (hwrong : (Even (n₁ + n₂) ∧ SatisfiesSpacelikeAnticomm F.twoPoint) ∨
              (Odd (n₁ + n₂) ∧ SatisfiesSpacelikeComm F.twoPoint)) :
    ∀ (α : Fin (2 ^ n₁ * 2 ^ n₂)) (f : TestFn4D),
      F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
  rw [← generalSpinorRep_parity n₁ n₂] at hwrong
  exact field_vac_eq_zero_of_measures_zero F (spin_statistics_measures_zero F.twoPoint hwrong)

/-! ### Section 3: Massive Källén–Lehmann Spectral Positivity & Dirac Cancellation -/

/-- Massive Dirac spectral matrices `M₊(p) = (p_μ γ^μ + m I₄) γ⁰` and `M₋(p) = (p_μ γ^μ - m I₄) γ⁰`. -/
def diracWeightPlus (m : ℝ) (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ :=
  block4 (hermMat p) ((m : ℂ) • 1) ((m : ℂ) • 1) (hermMatBarC (realVecC p))
def diracWeightMinus (m : ℝ) (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ :=
  block4 (hermMat p) (-(m : ℂ) • 1) (-(m : ℂ) • 1) (hermMatBarC (realVecC p))

/-- Pointwise Hermitian positive-semidefiniteness of `hermMat p = p_μ σ^μ` on `ClosedForwardCone`. -/
theorem hermMat_posSemidef_of_forwardCone {p : Momentum} (hp : p ∈ ClosedForwardCone) (v : Fin 2 → ℂ) :
    0 ≤ (star v ⬝ᵥ (hermMat p *ᵥ v)).re := by
  have hp2 := hp.2; rw [minkNormSq_eq] at hp2
  have hdet : 0 ≤ (p 0 + p 3) * (p 0 - p 3) - Complex.normSq ((p 1 : ℂ) - I * (p 2 : ℂ)) := by
    simp [Complex.normSq_apply]; nlinarith
  have ha : 0 ≤ p 0 + p 3 := by
    have : p 3 ^ 2 ≤ p 0 ^ 2 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    nlinarith [hp.1, sq_nonneg (p 0 + p 3)]
  have hQ : (star v ⬝ᵥ (hermMat p *ᵥ v)).re =
      (p 0 + p 3) * Complex.normSq (v 0) + (p 0 - p 3) * Complex.normSq (v 1) +
      2 * (star (v 0) * ((p 1 : ℂ) - I * (p 2 : ℂ)) * v 1).re := by
    simp [dotProduct, Matrix.mulVec, hermMat, Fin.sum_univ_two, Complex.normSq_apply]; ring
  rw [hQ]
  set a := p 0 + p 3; set d := p 0 - p 3; set b : ℂ := (p 1 : ℂ) - I * (p 2 : ℂ)
  have hmul : a * (a * Complex.normSq (v 0) + d * Complex.normSq (v 1) + 2 * (star (v 0) * b * v 1).re) =
      Complex.normSq ((a : ℂ) * v 0 + b * v 1) + (a * d - Complex.normSq b) * Complex.normSq (v 1) := by
    simp [Complex.normSq_apply]; ring
  rcases ha.eq_or_lt with ha0 | ha_pos
  · rw [← ha0] at hdet; have hb : b = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg b])
    rw [← ha0, hb]; simp; exact mul_nonneg (by linarith [hp.1]) (Complex.normSq_nonneg (v 1))
  · nlinarith [Complex.normSq_nonneg ((a : ℂ) * v 0 + b * v 1), mul_nonneg hdet (Complex.normSq_nonneg (v 1))]

/-- Pointwise Lorentz covariance, fermionic CPT/anticommutation cancellation
`M₊(p) + γ⁵ M₋(p) (-γ⁵) = 0`, and Hermitian positive-semidefiniteness of massive Dirac
spectral weights on the mass shell `p₀ > 0 ∧ p² = m²` (`m > 0`). -/
theorem diracWeight_massive_properties {m : ℝ} (hm : 0 < m) {p : Momentum}
    (hp0 : 0 < p 0) (hmass : minkNormSq p = m ^ 2) :
    (∀ A : SL2C, diracSpinorMat A * diracWeightPlus m p * (diracSpinorMat A)ᴴ =
      diracWeightPlus m (sl2Act A p)) ∧
    (diracWeightPlus m p + gamma5 * diracWeightMinus m p * (-gamma5) = 0) ∧
    (∀ v : Fin 4 → ℂ, 0 ≤ (star v ⬝ᵥ (diracWeightPlus m p *ᵥ v)).re) := by
  have hmul_b4 (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
      block4 A B C D * block4 E F G H =
        block4 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have hcov : ∀ A : SL2C, diracSpinorMat A * diracWeightPlus m p * (diracSpinorMat A)ᴴ =
      diracWeightPlus m (sl2Act A p) := fun A => by
    have hH : (diracSpinorMat A)ᴴ = block4 A.1ᴴ 0 0 (A⁻¹).1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diracSpinorMat, block4, Matrix.conjTranspose_apply]
    rw [hH, diracSpinorMat, diracWeightPlus, diracWeightPlus, hmul_b4, hmul_b4]
    have h1 : A.1 * hermMat p * A.1ᴴ = hermMat (sl2Act A p) := by
      rw [← lorentzMat_mulVec_eq_sl2Act, hermMat_lorentzMat_mulVec]
    have h2 : (A⁻¹).1ᴴ * hermMatBarC (realVecC p) * (A⁻¹).1 = hermMatBarC (realVecC (sl2Act A p)) := by
      have h := hermMatBarC_complexLorentzAct A (sl2cAdjInv A) (realVecC p)
      rw [complexLorentzAct_real_eq_sl2Act] at h; exact h.symm
    have hA1 : A.1 * (A⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel A)
    have hA2 : (A⁻¹).1ᴴ * A.1ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp
    simp only [zero_mul, mul_zero, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h1, h2, hA1, hA2]
  have hcancel : diracWeightPlus m p + gamma5 * diracWeightMinus m p * (-gamma5) = 0 := by
    have hng5 : -gamma5 = block4 1 0 0 (-1) := by
      rw [gamma5_eq_block4]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
    rw [diracWeightPlus, diracWeightMinus, hng5, gamma5_eq_block4, hmul_b4, hmul_b4]
    ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
  have hpos : ∀ v : Fin 4 → ℂ, 0 ≤ (star v ⬝ᵥ (diracWeightPlus m p *ᵥ v)).re := fun v => by
    let u : Fin 2 → ℂ := ![v 0, v 1]; let w : Fin 2 → ℂ := ![v 2, v 3]
    let q : Fin 2 → ℂ := hermMat p *ᵥ u + (m : ℂ) • w
    have hprod : hermMat p * hermMatBarC (realVecC p) = ((m : ℂ) ^ 2) • 1 := by
      have hsq : (p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 - (p 2 : ℂ) ^ 2 - (p 3 : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
        exact_mod_cast (by rw [← minkNormSq_eq]; exact hmass)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hermMat, hermMatBarC, realVecC, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hsq + (p 2 : ℂ) ^ 2 * Complex.I_sq
      · ring
      · ring
      · linear_combination hsq + (p 2 : ℂ) ^ 2 * Complex.I_sq
    have hpbar_mem : ![p 0, -p 1, -p 2, -p 3] ∈ ClosedForwardCone :=
      ⟨hp0.le, by simp [minkNormSq_eq]; rw [minkNormSq_eq] at hmass; linarith [sq_nonneg m]⟩
    have hbar_eq : hermMatBarC (realVecC p) = hermMat ![p 0, -p 1, -p 2, -p 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatBarC, realVecC, hermMat] <;> ring
    have hq_nn : 0 ≤ (star q ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ q)).re := by
      rw [hbar_eq]; exact hermMat_posSemidef_of_forwardCone hpbar_mem q
    have hident : star q ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ q) =
        ((m ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (diracWeightPlus m p *ᵥ v)) := by
      have hH_bar : (hermMatBarC (realVecC p))ᴴ = hermMatBarC (realVecC p) := by
        rw [hbar_eq]; exact hermMat_isHermitian _
      have h1 : hermMatBarC (realVecC p) * hermMat p = ((m : ℂ) ^ 2) • 1 := by
        have := congr_arg Matrix.conjTranspose hprod
        rw [Matrix.conjTranspose_mul, hermMat_isHermitian, hH_bar, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one] at this; simpa using this
      have hdot1 : star (hermMat p *ᵥ u) ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ (hermMat p *ᵥ u)) =
          (m : ℂ) ^ 2 * (star u ⬝ᵥ (hermMat p *ᵥ u)) := by
        rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hermMat_isHermitian]
      have hdot2 : star (hermMat p *ᵥ u) ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ ((m : ℂ) • w)) =
          (m : ℂ) ^ 2 * ((m : ℂ) * (star u ⬝ᵥ w)) := by
        rw [Matrix.star_mulVec, hermMat_isHermitian, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hprod, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      have hdot3 : star ((m : ℂ) • w) ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ (hermMat p *ᵥ u)) =
          (m : ℂ) ^ 2 * ((m : ℂ) * (star w ⬝ᵥ u)) := by
        rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec, star_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; simp; ring
      have hdot4 : star ((m : ℂ) • w) ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ ((m : ℂ) • w)) =
          (m : ℂ) ^ 2 * (star w ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ w)) := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        simp [sq]; ring
      have hRHS : star v ⬝ᵥ (diracWeightPlus m p *ᵥ v) =
          star u ⬝ᵥ (hermMat p *ᵥ u) + (m : ℂ) * (star u ⬝ᵥ w) +
          (m : ℂ) * (star w ⬝ᵥ u) + star w ⬝ᵥ (hermMatBarC (realVecC p) *ᵥ w) := by
        simp [dotProduct, Matrix.mulVec, diracWeightPlus, block4, u, w,
          Fin.sum_univ_four, Fin.sum_univ_two]; ring
      simp only [q, Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add,
        hdot1, hdot2, hdot3, hdot4, hRHS]; push_cast; ring
    have hre := congr_arg Complex.re hident
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    nlinarith [sq_pos_of_pos hm]
  exact ⟨hcov, hcancel, hpos⟩

/-! ### Section 4: Explicit Bosonic and Fermionic Non-Vacuity Witnesses -/

private lemma laplace_Ioi_pow1 {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun E : ℝ => E * Real.exp (-r * E)) (Set.Ioi 0) ∧
    ∫ E in Set.Ioi (0 : ℝ), E * Real.exp (-r * E) = 1 / r ^ 2 := by
  let g : ℝ → ℝ := fun E => -(E / r + 1 / r ^ 2) * Real.exp (-r * E)
  have hderiv : ∀ E ∈ Set.Ici (0 : ℝ), HasDerivAt g (E * Real.exp (-r * E)) E := fun E _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(x / r + 1 / r ^ 2)) (-(1 / r + 0)) E :=
      (((hasDerivAt_id E).div_const r).add (hasDerivAt_const E (1 / r ^ 2))).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-r * x)) (Real.exp (-r * E) * (-r * 1)) E :=
      ((hasDerivAt_id E).const_mul (-r)).exp
    have hm := h1.mul h2
    have hval : -(1 / r + 0) * Real.exp (-r * E) + -(E / r + 1 / r ^ 2) * (Real.exp (-r * E) * (-r * 1)) =
        E * Real.exp (-r * E) := by have hr0 : r ≠ 0 := hr.ne'; field_simp; ring
    rwa [hval] at hm
  have hnn : ∀ E ∈ Set.Ioi (0 : ℝ), 0 ≤ E * Real.exp (-r * E) := fun E hE => mul_nonneg (le_of_lt hE) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun E : ℝ => (r * E) ^ 1 * Real.exp (-(r * E))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hr)
    have ht0 : Tendsto (fun E : ℝ => Real.exp (-(r * E))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp (tendsto_id.const_mul_atTop hr)
    have hEq : g = fun E : ℝ => (-(1 / r ^ 2)) * ((r * E) ^ 1 * Real.exp (-(r * E))) -
        (1 / r ^ 2) * Real.exp (-(r * E)) := by
      funext E; dsimp only [g]; rw [pow_one, neg_mul]; have hr0 : r ≠ 0 := hr.ne'; field_simp; ring
    rw [hEq]; simpa only [mul_zero, sub_zero] using (ht1.const_mul (-(1 / r ^ 2))).sub (ht0.const_mul (1 / r ^ 2))
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]; simp [g]⟩

private lemma laplace_Ioi_pow2 {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun E : ℝ => E ^ 2 * Real.exp (-r * E)) (Set.Ioi 0) ∧
    ∫ E in Set.Ioi (0 : ℝ), E ^ 2 * Real.exp (-r * E) = 2 / r ^ 3 := by
  let g : ℝ → ℝ := fun E => -(E ^ 2 / r + 2 * E / r ^ 2 + 2 / r ^ 3) * Real.exp (-r * E)
  have hderiv : ∀ E ∈ Set.Ici (0 : ℝ), HasDerivAt g (E ^ 2 * Real.exp (-r * E)) E := fun E _ => by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2 / r) ((2 : ℕ) * E ^ (2 - 1) / r) E := (hasDerivAt_pow 2 E).div_const r
    have hb : HasDerivAt (fun x : ℝ => 2 * x / r ^ 2) (2 * 1 / r ^ 2) E := ((hasDerivAt_id E).const_mul 2).div_const (r ^ 2)
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / r + 2 * x / r ^ 2 + 2 / r ^ 3))
        (-(((2 : ℕ) * E ^ (2 - 1) / r + 2 * 1 / r ^ 2) + 0)) E :=
      ((ha.add hb).add (hasDerivAt_const E (2 / r ^ 3))).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-r * x)) (Real.exp (-r * E) * (-r * 1)) E := ((hasDerivAt_id E).const_mul (-r)).exp
    have hm := h1.mul h2
    have hval : -(((2 : ℕ) * E ^ (2 - 1) / r + 2 * 1 / r ^ 2) + 0) * Real.exp (-r * E) +
        -(E ^ 2 / r + 2 * E / r ^ 2 + 2 / r ^ 3) * (Real.exp (-r * E) * (-r * 1)) =
        E ^ 2 * Real.exp (-r * E) := by have hr0 : r ≠ 0 := hr.ne'; norm_num; field_simp; ring
    rwa [hval] at hm
  have hnn : ∀ E ∈ Set.Ioi (0 : ℝ), 0 ≤ E ^ 2 * Real.exp (-r * E) := fun E _ => mul_nonneg (sq_nonneg E) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht2 : Tendsto (fun E : ℝ => (r * E) ^ 2 * Real.exp (-(r * E))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hr)
    have ht1 : Tendsto (fun E : ℝ => (r * E) ^ 1 * Real.exp (-(r * E))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hr)
    have ht0 : Tendsto (fun E : ℝ => Real.exp (-(r * E))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp (tendsto_id.const_mul_atTop hr)
    have hEq : g = fun E : ℝ => (-(1 / r ^ 3)) * ((r * E) ^ 2 * Real.exp (-(r * E))) -
        (2 / r ^ 3) * ((r * E) ^ 1 * Real.exp (-(r * E))) - (2 / r ^ 3) * Real.exp (-(r * E)) := by
      funext E; dsimp only [g]; rw [pow_one, neg_mul]; have hr0 : r ≠ 0 := hr.ne'; field_simp; ring
    rw [hEq]; simpa only [mul_zero, sub_zero] using
      ((ht2.const_mul (-(1 / r ^ 3))).sub (ht1.const_mul (2 / r ^ 3))).sub (ht0.const_mul (2 / r ^ 3))
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]; simp [g]⟩

private def energyAxis (E : ℝ) : Momentum := ![E, 0, 0, 0]
private lemma measurable_energyAxis : Measurable energyAxis :=
  measurable_pi_lambda _ fun i => by fin_cases i <;> [exact measurable_id; exact measurable_const;
    exact measurable_const; exact measurable_const]
private def radialEnergyMeasure (c : ℝ) (k : ℕ) : Measure Momentum :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun E => ENNReal.ofReal (c * E ^ k))).map energyAxis

private lemma radialEnergyMeasure_support (c : ℝ) (k : ℕ) :
    radialEnergyMeasure c k ClosedForwardConeᶜ = 0 := by
  rw [radialEnergyMeasure, Measure.map_apply measurable_energyAxis closedForwardCone_measurable.compl,
    withDensity_apply _ (measurable_energyAxis closedForwardCone_measurable.compl)]
  have hempty : (energyAxis ⁻¹' ClosedForwardConeᶜ) ∩ Set.Ioi (0 : ℝ) = ∅ := by
    ext E; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hE; exact hnot ⟨hE.le, by simp [minkNormSq_eq, energyAxis]; positivity⟩
  rw [Measure.restrict_restrict (measurable_energyAxis closedForwardCone_measurable.compl), hempty]; simp

private lemma radialEnergyMeasure_laplace {c : ℝ} (hc : 0 < c) {k : ℕ} {r : ℝ}
    (hint : IntegrableOn (fun E : ℝ => E ^ k * Real.exp (-r * E)) (Set.Ioi 0)) :
    Integrable (fun p : Momentum => Real.exp (-r * p 0)) (radialEnergyMeasure c k) ∧
    ∫ p : Momentum, Real.exp (-r * p 0) ∂(radialEnergyMeasure c k) =
      c * ∫ E in Set.Ioi (0 : ℝ), E ^ k * Real.exp (-r * E) := by
  have hf : Continuous fun p : Momentum => Real.exp (-r * p 0) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))
  have hdens_m : Measurable fun E : ℝ => ENNReal.ofReal (c * E ^ k) := by fun_prop
  have hprod_int : Integrable (fun E : ℝ => (ENNReal.ofReal (c * E ^ k)).toReal * Real.exp (-r * E))
      (volume.restrict (Set.Ioi 0)) :=
    (hint.const_mul c).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => by
      dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg hE.le k))]; ring)
  have hwd_int : Integrable (fun E : ℝ => Real.exp (-r * energyAxis E 0))
      ((volume.restrict (Set.Ioi 0)).withDensity fun E => ENNReal.ofReal (c * E ^ k)) :=
    (integrable_withDensity_iff_integrable_smul₀' hdens_m.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr (by simpa [energyAxis, smul_eq_mul] using hprod_int)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable measurable_energyAxis.aemeasurable).mpr hwd_int, ?_⟩
  rw [radialEnergyMeasure, integral_map measurable_energyAxis.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdens_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  simp only [energyAxis, Matrix.cons_val_zero, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg hE.le k))]; ring

private lemma massless_scalar_diag {r : ℝ} (hr : 0 < r) :
    (-1 / (4 * (Real.pi : ℂ) ^ 2 * minkQuadC (pureImagTime r))) =
      ((∫ p : Momentum, Real.exp (-r * p 0) ∂(radialEnergyMeasure (1 / (4 * Real.pi ^ 2)) 1) : ℝ) : ℂ) := by
  have hL := (radialEnergyMeasure_laplace (c := 1 / (4 * Real.pi ^ 2)) (by positivity) (k := 1)
    (by simpa [pow_one] using (laplace_Ioi_pow1 hr).1)).2
  rw [hL]; simp only [pow_one, (laplace_Ioi_pow1 hr).2, minkQuadC_pureImagTime]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [hpi, hrC]

private lemma massless_fermion_diag {r : ℝ} (hr : 0 < r) :
    (I / (2 * (Real.pi : ℂ) ^ 2 * minkQuadC (pureImagTime r) ^ 2)) * (-I * (r : ℂ)) =
      ((∫ p : Momentum, Real.exp (-r * p 0) ∂(radialEnergyMeasure (1 / (4 * Real.pi ^ 2)) 2) : ℝ) : ℂ) := by
  have hL := (radialEnergyMeasure_laplace (c := 1 / (4 * Real.pi ^ 2)) (by positivity) (k := 2)
    (laplace_Ioi_pow2 hr).1).2
  rw [hL, (laplace_Ioi_pow2 hr).2, minkQuadC_pureImagTime]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [hpi, hrC]; ring_nf; simp [Complex.I_sq]

private def mkSymmetricTwoPoint {d : ℕ} (ρ : SpinorRep d)
    (W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ) (μ : Measure Momentum)
    (hsupp : μ ClosedForwardConeᶜ = 0)
    (htemp : ∀ r : ℝ, 0 < r → Integrable (fun p : Momentum => Real.exp (-r * p 0)) μ)
    (hcov : ∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
      W (complexLorentzAct A B z) = ρ.holoRep (A, B) * W z * ρ.adjHoloRep A B)
    (hlap : ∀ (α : Fin d) (r : ℝ), 0 < r →
      W (pureImagTime r) α α = ((∫ p : Momentum, Real.exp (-r * p 0) ∂μ : ℝ) : ℂ)) :
    KallenLehmannTwoPoint ρ :=
  ⟨W, W, fun _ => μ, fun _ => μ, fun _ => hsupp, fun _ => hsupp, fun _ => htemp, fun _ => htemp,
    hcov, hcov, hlap, hlap⟩

/-- **Non-Vacuity Witness 1 (Massless Bosonic Scalar `(0, 0)`):** `W(z) = -1 / (4π² z²)`. -/
def masslessScalarTwoPoint : KallenLehmannTwoPoint scalarSpinorRep :=
  mkSymmetricTwoPoint scalarSpinorRep
    (fun z => (-1 / (4 * (Real.pi : ℂ) ^ 2 * minkQuadC z)) • 1)
    (radialEnergyMeasure (1 / (4 * Real.pi ^ 2)) 1)
    (radialEnergyMeasure_support _ 1)
    (fun r hr => (radialEnergyMeasure_laplace (by positivity) (by simpa [pow_one] using (laplace_Ioi_pow1 hr).1)).1)
    (fun _ _ _ _ => by simp [scalarSpinorRep, SpinorRep.adjHoloRep, complexLorentzAct_preserves_minkQuadC])
    (fun _ _ hr => by simpa using massless_scalar_diag hr)

theorem masslessScalarTwoPoint_bosonic :
    SatisfiesSpacelikeComm masslessScalarTwoPoint ∧ ¬ SatisfiesSpacelikeAnticomm masslessScalarTwoPoint := by
  refine ⟨fun ξ _ => by simp [masslessScalarTwoPoint, mkSymmetricTwoPoint, realVecC_neg, minkQuadC_neg], fun hanti => ?_⟩
  have h0 := congr_fun (congr_fun (hanti (tachyonicRep 1) tachyonicRep_one_mem_spacelike) 0) 0
  simp only [masslessScalarTwoPoint, mkSymmetricTwoPoint, realVecC_neg, minkQuadC_neg, minkQuadC_realVecC,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h0
  rw [show minkNormSq (tachyonicRep 1) = -1 by simp [minkNormSq_eq, tachyonicRep]] at h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : (-1 / (4 * (Real.pi : ℂ) ^ 2 * (-1 : ℝ)) + -1 / (4 * (Real.pi : ℂ) ^ 2 * (-1 : ℝ))) =
      1 / (2 * (Real.pi : ℂ) ^ 2) := by push_cast; field_simp [hpi]; ring
  rw [hval] at h0; exact one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) h0

/-- **Non-Vacuity Witness 2 (Massless Fermionic Left Weyl `(1/2, 0)`):** `W(z) = (i / (2π² (z²)²)) • hermMatC z`. -/
def masslessWeylLeftTwoPoint : KallenLehmannTwoPoint weylLeftSpinorRep :=
  mkSymmetricTwoPoint weylLeftSpinorRep
    (fun z => (I / (2 * (Real.pi : ℂ) ^ 2 * minkQuadC z ^ 2)) • hermMatC z)
    (radialEnergyMeasure (1 / (4 * Real.pi ^ 2)) 2)
    (radialEnergyMeasure_support _ 2)
    (fun r hr => (radialEnergyMeasure_laplace (by positivity) (laplace_Ioi_pow2 hr).1).1)
    (fun _ _ _ _ => by simp only [weylLeftSpinorRep, SpinorRep.adjHoloRep, MonoidHom.coe_mk, OneHom.coe_mk,
      complexLorentzAct_preserves_minkQuadC, hermMatC_complexLorentzAct, Matrix.mul_smul, Matrix.smul_mul])
    (fun _ _ hr => by rw [← massless_fermion_diag hr]; simp [hermMatC_pureImagTime])

theorem masslessWeylLeftTwoPoint_fermionic :
    SatisfiesSpacelikeAnticomm masslessWeylLeftTwoPoint ∧ ¬ SatisfiesSpacelikeComm masslessWeylLeftTwoPoint := by
  refine ⟨fun ξ _ => by simp [masslessWeylLeftTwoPoint, mkSymmetricTwoPoint, realVecC_neg, minkQuadC_neg, hermMatC_neg], fun hcomm => ?_⟩
  have h0 := congr_fun (congr_fun (hcomm (tachyonicRep 1) tachyonicRep_one_mem_spacelike) 0) 0
  simp only [masslessWeylLeftTwoPoint, mkSymmetricTwoPoint, realVecC_neg, minkQuadC_neg, hermMatC_neg,
    minkQuadC_realVecC, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Matrix.zero_apply] at h0
  rw [show minkNormSq (tachyonicRep 1) = -1 by simp [minkNormSq_eq, tachyonicRep],
    show hermMatC (realVecC (tachyonicRep 1)) 0 0 = 1 by simp [hermMatC, realVecC, tachyonicRep]] at h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : I / (2 * (Real.pi : ℂ) ^ 2 * (-1 : ℝ) ^ 2) * 1 -
      I / (2 * (Real.pi : ℂ) ^ 2 * (-1 : ℝ) ^ 2) * (-1) = I / (Real.pi : ℂ) ^ 2 := by
    push_cast; field_simp [hpi]; ring
  rw [hval] at h0; exact div_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hpi) h0

/-- **Non-Vacuity Witness 3 (Massless Fermionic Dirac `(1/2, 0) ⊕ (0, 1/2)`).** -/
def masslessDiracTwoPoint : KallenLehmannTwoPoint diracSpinorRep4D :=
  mkSymmetricTwoPoint diracSpinorRep4D
    (fun z => (I / (2 * (Real.pi : ℂ) ^ 2 * minkQuadC z ^ 2)) • block4 (hermMatC z) 0 0 (hermMatBarC z))
    (radialEnergyMeasure (1 / (4 * Real.pi ^ 2)) 2)
    (radialEnergyMeasure_support _ 2)
    (fun r hr => (radialEnergyMeasure_laplace (by positivity) (laplace_Ioi_pow2 hr).1).1)
    (fun A B z _ => by
      rw [complexLorentzAct_preserves_minkQuadC, hermMatC_complexLorentzAct, hermMatBarC_complexLorentzAct]
      simp only [diracSpinorRep4D, SpinorRep.adjHoloRep, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;>
        simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
    (fun α _ hr => by
      rw [← massless_fermion_diag hr, hermMatC_pureImagTime, hermMatBarC_pureImagTime]
      fin_cases α <;> simp [block4])

theorem masslessDiracTwoPoint_fermionic :
    SatisfiesSpacelikeAnticomm masslessDiracTwoPoint ∧ ¬ SatisfiesSpacelikeComm masslessDiracTwoPoint := by
  refine ⟨fun ξ _ => by ext i j; fin_cases i <;> fin_cases j <;>
      simp [masslessDiracTwoPoint, mkSymmetricTwoPoint, realVecC_neg, minkQuadC_neg, hermMatC_neg, hermMatBarC_neg, block4],
    fun hcomm => ?_⟩
  have h0 := congr_fun (congr_fun (hcomm (tachyonicRep 1) tachyonicRep_one_mem_spacelike) 0) 0
  simp only [masslessDiracTwoPoint, mkSymmetricTwoPoint, realVecC_neg, minkQuadC_neg, hermMatC_neg,
    minkQuadC_realVecC, Matrix.sub_apply, Matrix.smul_apply, block4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.neg_apply, smul_eq_mul, Matrix.zero_apply] at h0
  rw [show minkNormSq (tachyonicRep 1) = -1 by simp [minkNormSq_eq, tachyonicRep],
    show hermMatC (realVecC (tachyonicRep 1)) 0 0 = 1 by simp [hermMatC, realVecC, tachyonicRep]] at h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : I / (2 * (Real.pi : ℂ) ^ 2 * (-1 : ℝ) ^ 2) * 1 -
      I / (2 * (Real.pi : ℂ) ^ 2 * (-1 : ℝ) ^ 2) * (-1) = I / (Real.pi : ℂ) ^ 2 := by
    push_cast; field_simp [hpi]; ring
  rw [hval] at h0; exact div_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hpi) h0

/-- **Non-Vacuity Witness 4 (Full Hilbert-Space `WightmanField4D scalarSpinorRep ℂ`):**
The constant unit scalar field `φ(f) ψ = (∫ f) • ψ` on `H = ℂ` satisfies every Wightman axiom
(including the SNAG forward-cone spectral condition) and bosonic locality. -/
def constantScalarWightmanField : WightmanField4D scalarSpinorRep ℂ where
  U := { toFun := fun _ => LinearIsometry.id, map_one' := rfl, map_mul' := fun _ _ => rfl }
  U_trans_cont _ := continuous_const
  spectral_condition := by
    let U0 : PoincareCover →* (ℂ →ₗᵢ[ℂ] ℂ) :=
      { toFun := fun _ => LinearIsometry.id, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let P := snagCovariantMomentumPVM U0 (fun _ => continuous_const)
    have h0mem : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
    refine ContinuousLinearMap.ext fun ψ => ?_
    have hμ : P.spectralMeasure ψ = ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac (0 : Momentum) := by
      have : IsFiniteMeasure (ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac (0 : Momentum)) :=
        ⟨by rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
          Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
      refine measure_eq_of_minkFourier_eq fun a => ?_
      rw [← P.trans_spectral a ψ, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (sq_nonneg ‖ψ‖), Complex.real_smul]
      change ⟪ψ, ψ⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; simp [minkDot]
    have hnorm : ‖P.E ClosedForwardConeᶜ ψ‖ ^ 2 = 0 := by
      have h1 := P.spectralMeasure_apply ψ closedForwardCone_measurable.compl
      rw [hμ, Measure.smul_apply, Measure.dirac_apply' _ closedForwardCone_measurable.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0mem), smul_eq_mul, mul_zero] at h1
      exact (ENNReal.ofReal_eq_zero.mp h1.symm).antisymm (sq_nonneg _)
    have hc : P.E ClosedForwardConeᶜ ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hcomp := congr_arg (fun T : ℂ →L[ℂ] ℂ => T ψ) (pvm_compl P closedForwardCone_measurable)
    change P.E ClosedForwardConeᶜ ψ = ψ - P.E ClosedForwardCone ψ at hcomp
    rw [hc] at hcomp; exact (sub_eq_zero.mp hcomp.symm).symm
  Ω := 1
  Ω_norm := by simp
  Ω_inv _ := rfl
  domain := ⊤
  domain_dense := dense_univ
  Ω_mem_domain := trivial
  domain_poincare_inv _ _ _ := trivial
  field _ f := (∫ x : Momentum, f x) • LinearMap.id
  fieldAdj _ f := (∫ x : Momentum, f x) • LinearMap.id
  field_adj_inner _ f ψ χ := by
    change ⟪(∫ x : Momentum, f x) * (ψ : ℂ), (χ : ℂ)⟫_ℂ = ⟪(ψ : ℂ), (∫ x : Momentum, star (f x)) * (χ : ℂ)⟫_ℂ
    have hconj : ∫ x : Momentum, star (f x) = star (∫ x : Momentum, f x) := by
      simpa [Complex.star_def] using Complex.conjCLE.integral_comp_comm (φ := fun x => f x)
    rw [hconj]; simp; ring
  poincare_covariant g α f ψ := by
    have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have h1 : (∫ x : Momentum, f x) = ∫ x : Momentum, f (sl2Act g.rot⁻¹ (x - g.trans)) := by
      rw [integral_sub_right_eq_self (fun y => f (sl2Act g.rot⁻¹ y)) g.trans]
      let L : Momentum →ₗ[ℝ] Momentum := (lorentzMat g.rot⁻¹).toLin'
      have hdet : LinearMap.det L = 1 := by simp [L, LinearMap.det_toLin', lorentzMat_det]
      have hmap : Measure.map L volume = (volume : Measure Momentum) := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero), hdet]; simp
      have hcontL : Continuous L := LinearMap.continuous_of_finiteDimensional L
      have h2 : (∫ x : Momentum, f (sl2Act g.rot⁻¹ x)) = ∫ x : Momentum, f (L x) :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only [L]; rw [Matrix.toLin'_apply, lorentzMat_mulVec_eq_sl2Act])
      have h3 := integral_map (μ := (volume : Measure Momentum)) hcontL.measurable.aemeasurable
        f.continuous.aestronglyMeasurable
      rw [hmap] at h3; rw [h2, ← h3]
    change (∫ x : Momentum, f x) * (ψ : ℂ) = ∑ β : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 β •
      ((∫ x : Momentum, f (sl2Act g.rot⁻¹ (x - g.trans))) * (ψ : ℂ))
    simp [h1]
  twoPoint := mkSymmetricTwoPoint scalarSpinorRep (fun _ => 1) (Measure.dirac 0)
    (by have h0 : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
        rw [Measure.dirac_apply' _ closedForwardCone_measurable.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0)])
    (fun _ _ => integrable_dirac (by simp))
    (fun _ _ _ _ => by simp [scalarSpinorRep, SpinorRep.adjHoloRep])
    (fun _ _ _ => by simp)
  norm_sq_field_vac _ f := by simp [mkSymmetricTwoPoint, minkFourierPos, minkDot]
  norm_sq_fieldAdj_vac _ f := by simp [mkSymmetricTwoPoint, minkFourierPos, minkDot]

/-! ### Section 5: Master Summary Theorem -/

/-- **4D Spin–Statistics Master Theorem:** Bundles the integer-spin, half-integer-spin, and
general `(j₁, j₂)` Spin–Statistics theorems with explicit bosonic (scalar), fermionic (Weyl
and Dirac), massive Källén–Lehmann positivity, and full `WightmanField4D` non-vacuity checks. -/
theorem spin_statistics_4d_master :
    (∀ {d : ℕ} {ρ : SpinorRep d} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : WightmanField4D ρ H),
      Even ρ.parity → SatisfiesSpacelikeAnticomm F.twoPoint →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (∀ {d : ℕ} {ρ : SpinorRep d} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : WightmanField4D ρ H),
      Odd ρ.parity → SatisfiesSpacelikeComm F.twoPoint →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (SatisfiesSpacelikeComm masslessScalarTwoPoint ∧ ¬ SatisfiesSpacelikeAnticomm masslessScalarTwoPoint) ∧
    (SatisfiesSpacelikeAnticomm masslessWeylLeftTwoPoint ∧ ¬ SatisfiesSpacelikeComm masslessWeylLeftTwoPoint) ∧
    (SatisfiesSpacelikeAnticomm masslessDiracTwoPoint ∧ ¬ SatisfiesSpacelikeComm masslessDiracTwoPoint) ∧
    (SatisfiesSpacelikeComm constantScalarWightmanField.twoPoint ∧
      ¬ SatisfiesSpacelikeAnticomm constantScalarWightmanField.twoPoint) := by
  refine ⟨fun F he ha => spin_statistics_4d_boson_anticomm_vanishes F he ha,
    fun F ho hc => spin_statistics_4d_fermion_comm_vanishes F ho hc,
    masslessScalarTwoPoint_bosonic, masslessWeylLeftTwoPoint_fermionic,
    masslessDiracTwoPoint_fermionic, fun _ _ => by simp [constantScalarWightmanField, mkSymmetricTwoPoint], fun ha => ?_⟩
  have h0 := congr_fun (congr_fun (ha (tachyonicRep 1) tachyonicRep_one_mem_spacelike) 0) 0
  simp [constantScalarWightmanField, mkSymmetricTwoPoint] at h0

end
end EverythingIsALie.Spacetime.Wightman
