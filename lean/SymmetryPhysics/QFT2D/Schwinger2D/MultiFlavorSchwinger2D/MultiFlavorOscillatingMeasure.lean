/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.TorusFluxGaugeIntegral
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.OscGreenDecomp

/-!
# Multi-Flavor `QED₂` Photon Mass `m_γ(N_f) = |e| √(N_f / π)` & Oscillating-Mode Measure

Generalizes the transverse oscillating-mode gauge integral on the rectangular Euclidean 2-torus
`T²(L₁, L₂)` from one massless Dirac flavor (`N_f = 1`) to `N_f ≥ 1` identical massless Dirac
flavors coupled to a single 2D `U(1)` gauge field:

1. **Multi-Flavor Photon Mass (`multiFlavorSchwingerMass`, `multiFlavorSchwingerMass_sq`,
   `multiFlavorSchwingerMass_eq_schwingerMass_eff`):**
   defines `m_γ(N_f) = |e| √(N_f / π)`, proves `m_γ(1) = |e| / √π`, `m_γ(N_f)² = N_f e² / π`,
   and `m_γ(N_f) = schwingerMass (e * √N_f)`.
2. **Exact `N_f`-Flavor Determinant Tilt `(det D_A)^{N_f}` (`multiFlavorModeTiltRect`,
   `multiFlavorHodgeVarRect`, `multiFlavorSchwingerMeasureRect`,
   `multiFlavorModeTiltRect_exact_gaussian_shift`):**
   proves that raising the single-flavor polarization exponential `exp(-(e² / (2π)) λ_k x²)`
   to the `N_f`-th power yields `exp(-(N_f e² / (2π)) λ_k x²)` and shifts every nonzero transverse
   Hodge mode variance under the free Maxwell law `N(0, λ_k⁻²)` from `λ_k⁻²` to
   `(λ_k (λ_k + N_f e² / π))⁻¹`.
3. **Continuum `L²` Zero-Mode & Two-Point Oscillating Expectations (`multiFlavorOscPointVar`,
   `multiFlavorOscGreen`, `multiFlavorOscZeroModeAvg`, `multiFlavorOscZeroModeAvg_eq_exp`,
   `tendsto_integral_exp_multiFlavor_twoPt_plus`, `tendsto_integral_exp_multiFlavor_twoPt_opp`):**
   derives the exact continuum `L²` expectation `𝔼[e^{±2 N_f e φ(x)}] = exp(2 N_f² e² K_{N_f}) =
   (oscZeroModeAvg(e √N_f))^{N_f}` for the `2 N_f`-fermion 't Hooft vertex, together with the
   exact finite-cutoff-to-continuum two-point expectations `𝔼[e^{2 e (φ(x) ± φ(y))}] =
   exp(4 e² (K_{N_f} ± G_{N_f}(x - y)))` under `multiFlavorSchwingerMeasureRect L₁ L₂ e Nf`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Multi-Flavor Photon / Flavor-Singlet Mass `m_γ(N_f) = |e| √(N_f / π)` -/

/-- Exact photon / flavor-singlet boson mass in the `N_f`-flavor massless 2D Schwinger model:
`m_γ(N_f) = |e| √(N_f / π)`. -/
def multiFlavorSchwingerMass (e : ℝ) (Nf : ℕ) : ℝ :=
  |e| * Real.sqrt ((Nf : ℝ) / Real.pi)

/-- Effective single-flavor coupling `e_eff = e √N_f` producing the same massive-photon mass
`m_γ(N_f) = schwingerMass (e √N_f)`. -/
def multiFlavorEffCoupling (e : ℝ) (Nf : ℕ) : ℝ :=
  e * Real.sqrt (Nf : ℝ)

theorem multiFlavorSchwingerMass_one (e : ℝ) :
    multiFlavorSchwingerMass e 1 = schwingerMass e := by
  unfold multiFlavorSchwingerMass schwingerMass
  rw [Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]

theorem multiFlavorSchwingerMass_sq (e : ℝ) (Nf : ℕ) :
    multiFlavorSchwingerMass e Nf ^ 2 = (Nf : ℝ) * e ^ 2 / Real.pi := by
  unfold multiFlavorSchwingerMass
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  ring

theorem multiFlavorSchwingerMass_eq_schwingerMass_eff (e : ℝ) (Nf : ℕ) :
    multiFlavorSchwingerMass e Nf = schwingerMass (multiFlavorEffCoupling e Nf) := by
  unfold multiFlavorSchwingerMass multiFlavorEffCoupling schwingerMass
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (Nat.cast_nonneg Nf), mul_div_assoc]

theorem multiFlavorEffCoupling_ne_zero {e : ℝ} (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) :
    multiFlavorEffCoupling e Nf ≠ 0 := by
  unfold multiFlavorEffCoupling
  have hN : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast hNf
  exact mul_ne_zero he (Real.sqrt_pos.mpr hN).ne'

theorem multiFlavorEffCoupling_sq (e : ℝ) (Nf : ℕ) :
    multiFlavorEffCoupling e Nf ^ 2 = (Nf : ℝ) * e ^ 2 := by
  unfold multiFlavorEffCoupling
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Nf), mul_comm]

theorem multiFlavorSchwingerMass_nonneg (e : ℝ) (Nf : ℕ) :
    0 ≤ multiFlavorSchwingerMass e Nf := by
  unfold multiFlavorSchwingerMass; positivity

theorem multiFlavorSchwingerMass_pos {e : ℝ} (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) :
    0 < multiFlavorSchwingerMass e Nf := by
  rw [multiFlavorSchwingerMass_eq_schwingerMass_eff]
  exact schwingerMass_pos (multiFlavorEffCoupling_ne_zero he hNf)

theorem multiFlavorSchwingerMass_strictMono {e : ℝ} (he : e ≠ 0) {Nf₁ Nf₂ : ℕ} (h : Nf₁ < Nf₂) :
    multiFlavorSchwingerMass e Nf₁ < multiFlavorSchwingerMass e Nf₂ := by
  unfold multiFlavorSchwingerMass
  refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr he)
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  exact div_lt_div_of_pos_right (by exact_mod_cast h) Real.pi_pos

/-! ### 2. `N_f`-Flavor Determinant Tilt `(det D_A)^{N_f}` & Oscillating-Mode Measure -/

/-- Unnormalized single-mode 1-loop Schwinger polarization factor for `N_f` identical massless
Dirac flavors: `(exp(-(e² / (2π)) λ_k x²))^{N_f} = exp(-(N_f e² / (2π)) λ_k x²)`. -/
def multiFlavorModePolarization (L₁ L₂ e : ℝ) (Nf : ℕ) (k : ℤ × ℤ) (x : ℝ) : ℝ :=
  (Real.exp (-(schwingerMass e ^ 2 / 2) * lapEigRect L₁ L₂ k * x ^ 2)) ^ Nf

theorem multiFlavorModePolarization_eq_exp (L₁ L₂ e : ℝ) (Nf : ℕ) (k : ℤ × ℤ) (x : ℝ) :
    multiFlavorModePolarization L₁ L₂ e Nf k x =
      Real.exp (-(multiFlavorSchwingerMass e Nf ^ 2 / 2) * lapEigRect L₁ L₂ k * x ^ 2) := by
  unfold multiFlavorModePolarization
  rw [← Real.exp_nat_mul]
  congr 1
  rw [multiFlavorSchwingerMass_sq]
  have h1 : schwingerMass e ^ 2 = e ^ 2 / Real.pi := by
    unfold schwingerMass; rw [div_pow, sq_abs, Real.sq_sqrt Real.pi_pos.le]
  rw [h1]; ring

/-- Exact normalized single-mode `N_f`-flavor fermion-determinant Gaussian tilt on `T²(L₁, L₂)`:
`ρ_{k, N_f}(x) = √(1 + m_γ(N_f)² / λ_k) · (exp(-(e² / (2π)) λ_k x²))^{N_f}` for `k ≠ 0`. -/
def multiFlavorModeTiltRect (L₁ L₂ e : ℝ) (Nf : ℕ) (k : ℤ × ℤ) (x : ℝ) : ℝ :=
  if k = (0, 0) then 1
  else Real.sqrt (1 + multiFlavorSchwingerMass e Nf ^ 2 / lapEigRect L₁ L₂ k) *
    multiFlavorModePolarization L₁ L₂ e Nf k x

theorem multiFlavorModeTiltRect_eq_qed2ModeTiltRect (L₁ L₂ e : ℝ) (Nf : ℕ) (k : ℤ × ℤ) (x : ℝ) :
    multiFlavorModeTiltRect L₁ L₂ e Nf k x =
      qed2ModeTiltRect L₁ L₂ (multiFlavorEffCoupling e Nf) k x := by
  unfold multiFlavorModeTiltRect qed2ModeTiltRect
  rw [multiFlavorModePolarization_eq_exp, multiFlavorSchwingerMass_eq_schwingerMass_eff]

/-- Exact `N_f`-flavor massive-photon transverse Hodge mode variance
`(λ_k (λ_k + N_f e² / π))⁻¹` for `k ≠ 0` (`0` for `k = 0`). -/
def multiFlavorHodgeVarRect (L₁ L₂ e : ℝ) (Nf : ℕ) (k : ℤ × ℤ) : NNReal :=
  schwingerHodgeVarRect L₁ L₂ (multiFlavorEffCoupling e Nf) k

theorem multiFlavorHodgeVarRect_coe (L₁ L₂ e : ℝ) (Nf : ℕ) (k : ℤ × ℤ) :
    (multiFlavorHodgeVarRect L₁ L₂ e Nf k : ℝ) =
      if k = (0, 0) then 0
      else (lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + multiFlavorSchwingerMass e Nf ^ 2))⁻¹ := by
  unfold multiFlavorHodgeVarRect
  rw [schwingerHodgeVarRect_coe, multiFlavorSchwingerMass_eq_schwingerMass_eff]

/-- Exact `N_f`-flavor massive-photon (`m_γ(N_f) = |e| √(N_f / π)`) oscillating-mode probability
measure on `T²(L₁, L₂)`. -/
def multiFlavorSchwingerMeasureRect (L₁ L₂ e : ℝ) (Nf : ℕ) : Measure GFFSample :=
  schwingerMeasureRect L₁ L₂ (multiFlavorEffCoupling e Nf)

instance instIsProbabilityMeasure_multiFlavorSchwingerMeasureRect (L₁ L₂ e : ℝ) (Nf : ℕ) :
    IsProbabilityMeasure (multiFlavorSchwingerMeasureRect L₁ L₂ e Nf) := by
  unfold multiFlavorSchwingerMeasureRect; infer_instance

/-- **Exact Single-Mode `N_f`-Flavor Determinant Tilt Theorem on `T²(L₁, L₂)`:**
raising the single-flavor polarization exponential to the `N_f`-th power (`(det D_A)^{N_f}`)
gives a unit-expectation tilt under the free Maxwell mode law `N(0, λ_k⁻²)` that shifts every
nonzero mode variance from `λ_k⁻²` to `(λ_k (λ_k + N_f e² / π))⁻¹`. -/
theorem multiFlavorModeTiltRect_exact_gaussian_shift {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (Nf : ℕ) (k : ℤ × ℤ) :
    (∫ x, multiFlavorModeTiltRect L₁ L₂ e Nf k x ∂(gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))) = 1 ∧
    (∫ x, x ^ 2 * multiFlavorModeTiltRect L₁ L₂ e Nf k x ∂(gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))) =
      (multiFlavorHodgeVarRect L₁ L₂ e Nf k : ℝ) := by
  simp_rw [multiFlavorModeTiltRect_eq_qed2ModeTiltRect]
  exact qed2ModeTiltRect_exact_gaussian_shift hL₁ hL₂ k

/-! ### 3. Continuum `L²` Zero-Mode & Two-Point Oscillating-Field Expectations -/

/-- Exact UV-finite `N_f`-flavor oscillating-mode point variance on `T²(L₁, L₂)`:
`K_{N_f}(L₁, L₂, e) = (1 / (L₁ L₂)) ∑'_{k ≠ 0} (λ_k (λ_k + N_f e² / π))⁻¹`. -/
def multiFlavorOscPointVar (L₁ L₂ e : ℝ) (Nf : ℕ) : ℝ :=
  oscPointVar L₁ L₂ (multiFlavorEffCoupling e Nf)

/-- Exact `N_f`-flavor oscillating-mode two-point covariance `G_{N_f}(L₁, L₂, e; d)` on `T²(L₁, L₂)`. -/
def multiFlavorOscGreen (L₁ L₂ e : ℝ) (Nf : ℕ) (d : ℝ × ℝ) : ℝ :=
  oscGreen L₁ L₂ (multiFlavorEffCoupling e Nf) d

theorem multiFlavorOscPointVar_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) : 0 < multiFlavorOscPointVar L₁ L₂ e Nf :=
  oscPointVar_pos hL₁ hL₂ (multiFlavorEffCoupling e Nf)

theorem multiFlavorOscPointVar_modular_S (L₁ L₂ e : ℝ) (Nf : ℕ) :
    multiFlavorOscPointVar L₁ L₂ e Nf = multiFlavorOscPointVar L₂ L₁ e Nf :=
  oscPointVar_modular_S L₁ L₂ (multiFlavorEffCoupling e Nf)

/-- Exact `Q = ±1` continuum `L²` oscillating-mode zero-mode integral for the `2 N_f`-fermion
't Hooft vertex `exp(±2 N_f e φ(x))` under `multiFlavorSchwingerMeasureRect L₁ L₂ e Nf`. -/
def multiFlavorOscZeroModeAvg (L₁ L₂ e : ℝ) (Nf : ℕ) : ℝ :=
  if h : 0 < L₁ ∧ 0 < L₂ then
    ∫ ω, expOscFieldL2 L₁ L₂ h.1 h.2 (multiFlavorEffCoupling e Nf) (2 * (Nf : ℝ) * e) (0, 0) ω
      ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf)
  else 1

/-- **Exact Continuum `L²` Evaluation of `𝔼_{m_γ(N_f)}[e^{±2 N_f e φ(x)}]`:**
equals `exp(2 N_f² e² K_{N_f}(L₁, L₂, e))` and factors identically as the `N_f`-th power of the
1-flavor average at effective coupling `e √N_f`. -/
theorem multiFlavorOscZeroModeAvg_eq_exp {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) :
    multiFlavorOscZeroModeAvg L₁ L₂ e Nf =
      Real.exp (2 * (Nf : ℝ) ^ 2 * e ^ 2 * multiFlavorOscPointVar L₁ L₂ e Nf) := by
  unfold multiFlavorOscZeroModeAvg multiFlavorSchwingerMeasureRect multiFlavorOscPointVar
  rw [dif_pos ⟨hL₁, hL₂⟩, integral_expOscFieldL2]
  congr 1; ring

theorem multiFlavorOscZeroModeAvg_eq_integral_plus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) (x : ℝ × ℝ) :
    multiFlavorOscZeroModeAvg L₁ L₂ e Nf =
      ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ (multiFlavorEffCoupling e Nf) (2 * (Nf : ℝ) * e) x ω
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf) := by
  rw [multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e Nf]
  unfold multiFlavorSchwingerMeasureRect multiFlavorOscPointVar
  rw [integral_expOscFieldL2]; congr 1; ring

theorem multiFlavorOscZeroModeAvg_eq_integral_minus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) (x : ℝ × ℝ) :
    multiFlavorOscZeroModeAvg L₁ L₂ e Nf =
      ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ (multiFlavorEffCoupling e Nf) (-(2 * (Nf : ℝ) * e)) x ω
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf) := by
  rw [multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e Nf]
  unfold multiFlavorSchwingerMeasureRect multiFlavorOscPointVar
  rw [integral_expOscFieldL2]; congr 1; ring

theorem multiFlavorOscZeroModeAvg_eq_pow_oneFlavor {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) :
    multiFlavorOscZeroModeAvg L₁ L₂ e Nf =
      (oscZeroModeAvg L₁ L₂ (multiFlavorEffCoupling e Nf)) ^ Nf := by
  rw [multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e Nf,
    oscZeroModeAvg_eq_exp hL₁ hL₂ (multiFlavorEffCoupling e Nf),
    ← Real.exp_nat_mul]
  unfold multiFlavorOscPointVar
  congr 1
  rw [multiFlavorEffCoupling_sq]; ring

theorem multiFlavorOscZeroModeAvg_one {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    multiFlavorOscZeroModeAvg L₁ L₂ e 1 = oscZeroModeAvg L₁ L₂ e := by
  rw [multiFlavorOscZeroModeAvg_eq_pow_oneFlavor hL₁ hL₂ e 1, pow_one]
  unfold multiFlavorEffCoupling
  simp

theorem multiFlavorOscZeroModeAvg_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) : 0 < multiFlavorOscZeroModeAvg L₁ L₂ e Nf := by
  rw [multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e Nf]; exact Real.exp_pos _

/-- General two-point finite-cutoff oscillating-field exponential expectation
`𝔼_{m_γ(N_f)}[exp(t (φ_N(x) + s φ_N(y)))]` (`s = ±1`) under `multiFlavorSchwingerMeasureRect`. -/
private lemma integral_exp_multiFlavor_twoPt_sign {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e t s : ℝ) (hs : s ^ 2 = 1) (Nf N : ℕ) (x y : ℝ × ℝ) :
    ∫ ω, Real.exp (t * (oscFieldTrunc L₁ L₂ N x ω + s * oscFieldTrunc L₁ L₂ N y ω))
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf) =
      Real.exp (t ^ 2 * (oscPointVarTrunc L₁ L₂ (multiFlavorEffCoupling e Nf) N +
        s * oscGreenTrunc L₁ L₂ (multiFlavorEffCoupling e Nf) N (x - y))) := by
  set e' : ℝ := multiFlavorEffCoupling e Nf
  let a : (ℤ × ℤ) → ℝ := fun k => t * (torusRealMode L₁ L₂ k x + s * torusRealMode L₁ L₂ k y)
  have hrew : (fun ω => Real.exp (t * (oscFieldTrunc L₁ L₂ N x ω + s * oscFieldTrunc L₁ L₂ N y ω))) =
      fun ω => Real.exp (∑ k ∈ box2D N, a k * ω k) := funext fun ω => by
    unfold oscFieldTrunc
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by dsimp [a]; ring
  unfold multiFlavorSchwingerMeasureRect
  rw [hrew, integral_exp_linear_schwingerMeasureRect]
  congr 1
  have hpair_sq : ∀ p : ℝ × ℝ,
      ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) =
        oscPointVarTrunc L₁ L₂ e' N := fun p => by
    have hneg : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) =
        ∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) := by
      refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
        (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k _ => ?_)
      rw [neg_neg, schwingerHodgeVarRect_neg]
    have h2 : 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) =
        2 * oscPointVarTrunc L₁ L₂ e' N := by
      calc 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)
          = (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) +
            (∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) p) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) := by
              rw [← hneg]; ring
        _ = ∑ k ∈ box2D N, ((torusRealMode L₁ L₂ k p) ^ 2 + (torusRealMode L₁ L₂ (-k) p) ^ 2) *
              (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k ∈ box2D N, (2 / (L₁ * L₂)) * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [torusRealMode_sq_pair hL₁ hL₂ k p]
              by_cases hk : k = (0, 0)
              · subst hk; simp [schwingerHodgeVarRect_coe]
              · simp [hk]
        _ = 2 * oscPointVarTrunc L₁ L₂ e' N := by
              rw [← Finset.mul_sum]; unfold oscPointVarTrunc; ring
    linarith
  have hcross : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
      (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) = oscGreenTrunc L₁ L₂ e' N (x - y) := by
    have hneg : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
        (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) =
        ∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y) *
          (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) := by
      refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
        (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k _ => ?_)
      rw [neg_neg, schwingerHodgeVarRect_neg]
    have h2 : 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
        (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) = 2 * oscGreenTrunc L₁ L₂ e' N (x - y) := by
      calc 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
            (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)
          = (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
              (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) +
            (∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y) *
              (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) := by rw [← hneg]; ring
        _ = ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y +
              torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y) *
              (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k ∈ box2D N, (2 / (L₁ * L₂)) * ((schwingerHodgeVarRect L₁ L₂ e' k : ℝ) *
              Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x - y).1 / L₁ + (k.2 : ℝ) * (x - y).2 / L₂))) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [torusRealMode_mul_pair hL₁ hL₂ k x y]
              by_cases hk : k = (0, 0)
              · subst hk; simp [schwingerHodgeVarRect_coe]
              · simp only [if_neg hk, Prod.fst_sub, Prod.snd_sub]; ring
        _ = 2 * oscGreenTrunc L₁ L₂ e' N (x - y) := by
              rw [← Finset.mul_sum]; unfold oscGreenTrunc; ring
    linarith
  have hexp_a : ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ) =
      t ^ 2 * ((∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) +
        (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k y) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) +
        2 * s * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
          (schwingerHodgeVarRect L₁ L₂ e' k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp [a]
      have : (t * (torusRealMode L₁ L₂ k x + s * torusRealMode L₁ L₂ k y)) ^ 2 =
          t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 + s ^ 2 * (torusRealMode L₁ L₂ k y) ^ 2 +
            2 * s * (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y)) := by ring
      rw [this, hs, one_mul]; ring
  rw [hexp_a, hpair_sq x, hpair_sq y, hcross]; ring

/-- **Exact `N_f`-Flavor Opposite-Chirality Two-Point Oscillating-Field Expectation (`Q = 0`):**
`𝔼_{m_γ(N_f)}[e^{2 e (φ_N(x) - φ_N(y))}] → exp(4 e² (K_{N_f} - G_{N_f}(x - y)))` as `N → ∞`. -/
theorem tendsto_integral_exp_multiFlavor_twoPt_opp {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) (x y : ℝ × ℝ) :
    Tendsto (fun N : ℕ =>
      ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω - oscFieldTrunc L₁ L₂ N y ω))
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf))
      atTop (nhds (Real.exp (4 * e ^ 2 *
        (multiFlavorOscPointVar L₁ L₂ e Nf - multiFlavorOscGreen L₁ L₂ e Nf (x - y))))) := by
  have hfin : ∀ N : ℕ,
      ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω - oscFieldTrunc L₁ L₂ N y ω))
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf) =
      Real.exp (4 * e ^ 2 * (oscPointVarTrunc L₁ L₂ (multiFlavorEffCoupling e Nf) N -
        oscGreenTrunc L₁ L₂ (multiFlavorEffCoupling e Nf) N (x - y))) := fun N => by
    have h := integral_exp_multiFlavor_twoPt_sign hL₁ hL₂ e (2 * e) (-1) (by norm_num) Nf N x y
    convert h using 2
    · ext ω; congr 1; ring
    · ring
  simp_rw [hfin]
  unfold multiFlavorOscPointVar multiFlavorOscGreen
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_oscPointVarTrunc hL₁ hL₂ (multiFlavorEffCoupling e Nf)).sub
      (tendsto_oscGreenTrunc hL₁ hL₂ (multiFlavorEffCoupling e Nf) (x - y))).const_mul (4 * e ^ 2))

/-- **Exact `N_f`-Flavor Same-Chirality Two-Point Oscillating-Field Expectation (`Q = +1`, `N_f = 2`):**
`𝔼_{m_γ(N_f)}[e^{2 e (φ_N(x) + φ_N(y))}] → exp(4 e² (K_{N_f} + G_{N_f}(x - y)))` as `N → ∞`. -/
theorem tendsto_integral_exp_multiFlavor_twoPt_plus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) (x y : ℝ × ℝ) :
    Tendsto (fun N : ℕ =>
      ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω + oscFieldTrunc L₁ L₂ N y ω))
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf))
      atTop (nhds (Real.exp (4 * e ^ 2 *
        (multiFlavorOscPointVar L₁ L₂ e Nf + multiFlavorOscGreen L₁ L₂ e Nf (x - y))))) := by
  have hfin : ∀ N : ℕ,
      ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω + oscFieldTrunc L₁ L₂ N y ω))
        ∂(multiFlavorSchwingerMeasureRect L₁ L₂ e Nf) =
      Real.exp (4 * e ^ 2 * (oscPointVarTrunc L₁ L₂ (multiFlavorEffCoupling e Nf) N +
        oscGreenTrunc L₁ L₂ (multiFlavorEffCoupling e Nf) N (x - y))) := fun N => by
    have h := integral_exp_multiFlavor_twoPt_sign hL₁ hL₂ e (2 * e) 1 (by norm_num) Nf N x y
    convert h using 2
    · ext ω; congr 1; ring
    · ring
  simp_rw [hfin]
  unfold multiFlavorOscPointVar multiFlavorOscGreen
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_oscPointVarTrunc hL₁ hL₂ (multiFlavorEffCoupling e Nf)).add
      (tendsto_oscGreenTrunc hL₁ hL₂ (multiFlavorEffCoupling e Nf) (x - y))).const_mul (4 * e ^ 2))

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
