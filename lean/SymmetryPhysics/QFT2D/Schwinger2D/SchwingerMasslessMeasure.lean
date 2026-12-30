/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.Bosonization
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerCauchyDet
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# 2D Massless Schwinger Model (`QED₂`): Bosonized Effective Gauge Measure & Vertex Identities

Constructs the zero-flux, non-constant (`k ≠ 0`) Hodge-mode Gaussian measure `schwingerGaugeMeasure`
on `T² = [0, 1]²` with the bosonized mode variance `(λ_k (λ_k + m_γ²))⁻¹` expected from the
Schwinger determinant weight `exp(-(e² / (2π)) ∫ |∇φ|²)` (defined directly from that variance
rather than obtained here by integrating out `diracModeMat`, and omitting harmonic zero modes
and nonzero-flux sectors on `T²`), and proves exact Gaussian bosonization identities for both
`F_{01} = -Δφ` and all-`n` neutral chiral vertex exponentials:

1. **Constructive Massless `QED₂` Gauge Measure (`schwingerGaugeMeasure`):**
   Constructs `Measure.infinitePi (fun k => gaussianReal 0 (schwingerHodgeVar e he k))` with
   mode variance `(λ_k (λ_k + m_γ²))⁻¹` for `k ≠ (0, 0)` and Dirac zero-mode `0` at `k = (0, 0)`,
   proving `IsProbabilityMeasure`, exact mode expectations, exact Gaussian MGF, and absolute
   summability of the UV-finite variance difference `masslessTorusVar N - gffVar m_γ N`.
2. **Exact Field-Strength Bosonization (`schwinger_fieldStrength_two_point`,
   `schwinger_fieldStrength_smeared_bosonization`):**
   Proves `E_{QED₂}[F_N(x) F_N(y)] = ∑_{k ∈ box2D N} e_k(x) e_k(y) - m_γ² gffCov m_γ N x y`
   (with exact `k = (0, 0)` cancellation), yielding `-E_{QED₂}[F_N(f) F_N(g)] = m_γ² E_{GFF(m_γ)}[Φ_N(f) Φ_N(g)]`
   for `L²`-orthogonal (e.g. disjoint positive/negative-time) test functions.
3. **Exact All-`n` Neutral Chiral-Bilinear Bosonization (`schwinger_neutral_chiral_vertex_identity`):**
   Proves for every `N, n : ℕ` and `x, y : Fin n → ℝ × ℝ` that
   `E_{QED₂}[exp(2 e ∑_j (φ_N(x_j) - φ_N(y_j)))]` equals the exact product of the UV-convergent
   self-energy factor, the massless torus Coulomb factor `exp(4π E(C_{0, N}; x, y))`, and the
   exact massive GFF Wick-ordered vertex expectation
   `E_{GFF(m_γ)}[∏_j :e^{i 2√π Φ_N(x_j)}: ∏_j :e^{-i 2√π Φ_N(y_j)}:]` at mass `m_γ = |e| / √π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-! ### 1. Constructive Massless `QED₂` Effective Gauge Measure on `T²` -/

/-- 2D torus Laplacian eigenvalue `λ_k = (2π)² (k₁² + k₂²)`. -/
def lapEig (k : ℤ × ℤ) : ℝ :=
  (2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

theorem lapEig_nonneg (k : ℤ × ℤ) : 0 ≤ lapEig k := by unfold lapEig; positivity

theorem lapEig_zero : lapEig (0, 0) = 0 := by simp [lapEig]

theorem lapEig_pos {k : ℤ × ℤ} (hk : k ≠ (0, 0)) : 0 < lapEig k := by
  unfold lapEig
  have hne : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≠ 0 := by
    intro h
    have h1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    have h2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    exact hk (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  exact mul_pos (by positivity) (lt_of_le_of_ne (by positivity) (Ne.symm hne))

theorem gffEig_eq_lapEig_add (m : ℝ) (k : ℤ × ℤ) : gffEig m k = lapEig k + m ^ 2 := by
  unfold gffEig lapEig; ring

/-- Effective Hodge-scalar mode variance `(λ_k (λ_k + m_γ²))⁻¹` for `k ≠ 0` (and `0` at `k = 0`)
combining the 2D Maxwell action `(1/2) λ_k² |φ_k|²` with the Schwinger fermion determinant
`(1/2) m_γ² λ_k |φ_k|²`. -/
def schwingerHodgeVar (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) : ℝ≥0 :=
  if k = (0, 0) then 0
  else ⟨(lapEig k * gffEig (schwingerMass e) k)⁻¹,
    inv_nonneg.mpr (mul_nonneg (lapEig_nonneg k) (gffEig_pos (schwingerMass_pos he) k).le)⟩

theorem schwingerHodgeVar_coe (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) :
    (schwingerHodgeVar e he k : ℝ) =
      if k = (0, 0) then 0 else (lapEig k * gffEig (schwingerMass e) k)⁻¹ := by
  by_cases hk : k = (0, 0)
  · simp [schwingerHodgeVar, hk]
  · simp [schwingerHodgeVar, hk]; rfl

/-- Exact partial-fraction identity for the Schwinger Hodge-scalar mode variance:
for `k ≠ (0, 0)`, `e² · Var(φ_k) = π · (λ_k⁻¹ - (λ_k + m_γ²)⁻¹)`. -/
theorem schwingerHodgeVar_partial_fraction {e : ℝ} (he : e ≠ 0) {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    e ^ 2 * (schwingerHodgeVar e he k : ℝ) =
      Real.pi * ((lapEig k)⁻¹ - (gffEig (schwingerMass e) k)⁻¹) := by
  rw [schwingerHodgeVar_coe, if_neg hk, gffEig_eq_lapEig_add, schwingerMass_sq]
  have hl : lapEig k ≠ 0 := (lapEig_pos hk).ne'
  have hg : lapEig k + e ^ 2 / Real.pi ≠ 0 := (by
    have := gffEig_pos (schwingerMass_pos he) k
    rwa [gffEig_eq_lapEig_add, schwingerMass_sq] at this : 0 < lapEig k + e ^ 2 / Real.pi).ne'
  have hden : e ^ 2 + lapEig k * Real.pi ≠ 0 := (add_pos (sq_pos_of_ne_zero he) (mul_pos (lapEig_pos hk) Real.pi_pos)).ne'
  field_simp [hl, hg, Real.pi_ne_zero]
  exact eq_sub_iff_add_eq.mpr (by rw [← add_div, add_comm (e ^ 2), div_self (fun h => hden (by linarith))])

/-- Constructive massless `QED₂` effective Euclidean probability measure on Hodge-scalar Fourier
modes `GFFSample = (ℤ × ℤ) → ℝ`. -/
def schwingerGaugeMeasure (e : ℝ) (he : e ≠ 0) : Measure GFFSample :=
  Measure.infinitePi (fun k : ℤ × ℤ => gaussianReal 0 (schwingerHodgeVar e he k))

instance instIsProbabilityMeasure_schwingerGaugeMeasure (e : ℝ) (he : e ≠ 0) :
    IsProbabilityMeasure (schwingerGaugeMeasure e he) := by
  unfold schwingerGaugeMeasure; infer_instance

theorem schwingerGaugeMeasure_map_eval (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) :
    (schwingerGaugeMeasure e he).map (fun ω => ω k) =
      gaussianReal 0 (schwingerHodgeVar e he k) :=
  Measure.infinitePi_map_eval (fun j => gaussianReal 0 (schwingerHodgeVar e he j)) k

theorem schwingerGauge_iIndepFun (e : ℝ) (he : e ≠ 0) :
    iIndepFun (fun (k : ℤ × ℤ) (ω : GFFSample) => ω k) (schwingerGaugeMeasure e he) :=
  iIndepFun_infinitePi (P := fun k => gaussianReal 0 (schwingerHodgeVar e he k))
    (X := fun _ x => x) (fun _ => measurable_id)

theorem memLp_schwingerGauge_eval (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : GFFSample => ω k) p (schwingerGaugeMeasure e he) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply k).aemeasurable).mp ?_
  rw [schwingerGaugeMeasure_map_eval]; exact memLp_id_gaussianReal' p hp

theorem integral_schwingerGauge_eval (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) :
    ∫ ω, ω k ∂schwingerGaugeMeasure e he = 0 := by
  have h := integral_map (μ := schwingerGaugeMeasure e he) (φ := fun ω : GFFSample => ω k)
    (measurable_pi_apply k).aemeasurable
    (aestronglyMeasurable_id (μ := (schwingerGaugeMeasure e he).map _))
  rw [schwingerGaugeMeasure_map_eval] at h
  simpa using h.symm.trans integral_id_gaussianReal

theorem integral_schwingerGauge_eval_sq (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) :
    ∫ ω, (ω k) ^ 2 ∂schwingerGaugeMeasure e he = (schwingerHodgeVar e he k : ℝ) := by
  have hvar : variance (fun ω : GFFSample => ω k) (schwingerGaugeMeasure e he) =
      (schwingerHodgeVar e he k : ℝ) := by
    rw [← variance_id_map (measurable_pi_apply k).aemeasurable, schwingerGaugeMeasure_map_eval,
      variance_id_gaussianReal]
  rw [variance_eq_integral (measurable_pi_apply k).aemeasurable, integral_schwingerGauge_eval] at hvar
  simpa using hvar

theorem integral_schwingerGauge_eval_mul (e : ℝ) (he : e ≠ 0) {k l : ℤ × ℤ} (hkl : k ≠ l) :
    ∫ ω, ω k * ω l ∂schwingerGaugeMeasure e he = 0 := by
  rw [((schwingerGauge_iIndepFun e he).indepFun hkl).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply k).aestronglyMeasurable (measurable_pi_apply l).aestronglyMeasurable,
    integral_schwingerGauge_eval, integral_schwingerGauge_eval, mul_zero]

/-! ### 2. Exact Field-Strength Bosonization (`F_{01} = -Δφ`) -/

/-- UV-cutoff gauge-invariant 2D field strength `F_N(ω, x) = (-Δ φ_N)(ω, x)`. -/
def fieldStrengthCutoff (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N, (lapEig k * ω k) * fourierBasis2D k x

/-- **Exact Mode-by-Mode Field-Strength Variance Identity (including `k = (0, 0)`):**
`E_{QED₂}[(λ_k φ_k)²] = 1 - m_γ² / (λ_k + m_γ²)` for EVERY `k ∈ ℤ × ℤ`. -/
theorem schwinger_fieldStrength_mode_var (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) :
    ∫ ω, (lapEig k * ω k) ^ 2 ∂schwingerGaugeMeasure e he =
      1 - schwingerMass e ^ 2 * (gffEig (schwingerMass e) k)⁻¹ := by
  have hrew : (fun ω : GFFSample => (lapEig k * ω k) ^ 2) =
      fun ω => (lapEig k) ^ 2 * (ω k) ^ 2 := funext fun ω => by ring
  rw [hrew, integral_const_mul, integral_schwingerGauge_eval_sq, schwingerHodgeVar_coe]
  by_cases hk : k = (0, 0)
  · subst hk
    have hm : schwingerMass e ^ 2 ≠ 0 := (sq_pos_of_pos (schwingerMass_pos he)).ne'
    simp [lapEig, gffEig, mul_inv_cancel₀ hm]
  · rw [if_neg hk, gffEig_eq_lapEig_add]
    have hl : lapEig k ≠ 0 := (lapEig_pos hk).ne'
    have hg : lapEig k + schwingerMass e ^ 2 ≠ 0 := (by
      have := gffEig_pos (schwingerMass_pos he) k; rwa [gffEig_eq_lapEig_add] at this :
      0 < lapEig k + schwingerMass e ^ 2).ne'
    field_simp [hl, hg]; ring

/-- Helper for bilinear mode-sum expectations over independent zero-mean modes on `box2D N`. -/
private lemma integral_mode_bilinear (N : ℕ) (μ : Measure GFFSample) (v : (ℤ × ℤ) → ℝ)
    (hmem : ∀ k, MemLp (fun ω : GFFSample => ω k) 2 μ)
    (hv : ∀ k, ∫ ω, (ω k) ^ 2 ∂μ = v k)
    (hcov : ∀ k l, k ≠ l → ∫ ω, ω k * ω l ∂μ = 0)
    (a b : (ℤ × ℤ) → ℝ) :
    ∫ ω, (∑ k ∈ box2D N, a k * ω k) * (∑ l ∈ box2D N, b l * ω l) ∂μ =
      ∑ k ∈ box2D N, a k * b k * v k := by
  have hint : ∀ k l : ℤ × ℤ, Integrable (fun ω : GFFSample => (a k * ω k) * (b l * ω l)) μ :=
    fun k l => ((hmem k).const_mul (a k)).integrable_mul ((hmem l).const_mul (b l))
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ fun l _ => hint k l]
  have hterm : ∀ l ∈ box2D N, ∫ ω, (a k * ω k) * (b l * ω l) ∂μ =
      if l = k then a k * b k * v k else 0 := fun l _ => by
    by_cases hlk : l = k
    · subst hlk
      rw [if_pos rfl, show (fun ω : GFFSample => (a l * ω l) * (b l * ω l)) =
          fun ω => (a l * b l) * (ω l) ^ 2 from funext fun ω => by ring,
        integral_const_mul, hv l]
    · rw [if_neg hlk, show (fun ω : GFFSample => (a k * ω k) * (b l * ω l)) =
          fun ω => (a k * b l) * (ω k * ω l) from funext fun ω => by ring,
        integral_const_mul, hcov k l (Ne.symm hlk), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk]

/-- **Smeared Field-Strength Bosonization Identity:**
for any finite-mode test coefficients `c, d : (ℤ × ℤ) → ℝ` on `box2D N`,
`E_{QED₂}[F_N(c) F_N(d)] = ∑ c_k d_k - m_γ² E_{GFF(m_γ)}[Φ_N(c) Φ_N(d)]`; in particular, for
`L²`-orthogonal (`∑ c_k d_k = 0`) test functions, `-E_{QED₂}[F_N(c) F_N(d)] = m_γ² E_{GFF(m_γ)}[Φ_N(c) Φ_N(d)]`. -/
theorem schwinger_fieldStrength_smeared_bosonization (e : ℝ) (he : e ≠ 0) (N : ℕ)
    (c d : (ℤ × ℤ) → ℝ) :
    ∫ ω, (∑ k ∈ box2D N, c k * (lapEig k * ω k)) * (∑ l ∈ box2D N, d l * (lapEig l * ω l))
      ∂schwingerGaugeMeasure e he =
    (∑ k ∈ box2D N, c k * d k) -
      schwingerMass e ^ 2 *
        ∫ ω, (∑ k ∈ box2D N, c k * ω k) * (∑ l ∈ box2D N, d l * ω l)
          ∂gffMeasure (schwingerMass e) (schwingerMass_pos he) := by
  have hL : ∫ ω, (∑ k ∈ box2D N, c k * (lapEig k * ω k)) * (∑ l ∈ box2D N, d l * (lapEig l * ω l))
      ∂schwingerGaugeMeasure e he =
      ∑ k ∈ box2D N, (c k * lapEig k) * (d k * lapEig k) * (schwingerHodgeVar e he k : ℝ) := by
    have hrew : (fun ω : GFFSample => (∑ k ∈ box2D N, c k * (lapEig k * ω k)) *
        (∑ l ∈ box2D N, d l * (lapEig l * ω l))) =
        fun ω => (∑ k ∈ box2D N, (c k * lapEig k) * ω k) * (∑ l ∈ box2D N, (d l * lapEig l) * ω l) :=
      funext fun ω => by congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    exact integral_mode_bilinear N (schwingerGaugeMeasure e he) (fun k => (schwingerHodgeVar e he k : ℝ))
      (fun k => memLp_schwingerGauge_eval e he k 2 (by simp))
      (integral_schwingerGauge_eval_sq e he)
      (fun k l h => integral_schwingerGauge_eval_mul e he h) _ _
  have hR : ∫ ω, (∑ k ∈ box2D N, c k * ω k) * (∑ l ∈ box2D N, d l * ω l)
      ∂gffMeasure (schwingerMass e) (schwingerMass_pos he) =
      ∑ k ∈ box2D N, c k * d k * (gffEig (schwingerMass e) k)⁻¹ :=
    integral_mode_bilinear N (gffMeasure (schwingerMass e) (schwingerMass_pos he))
      (fun k => (gffEig (schwingerMass e) k)⁻¹)
      (fun k => memLp_gff_eval _ (schwingerMass_pos he) k 2 (by simp))
      (integral_gff_eval_sq _ (schwingerMass_pos he))
      (fun k l h => integral_gff_eval_mul _ (schwingerMass_pos he) h) c d
  rw [hL, hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmode := schwinger_fieldStrength_mode_var e he k
  rw [show (fun ω : GFFSample => (lapEig k * ω k) ^ 2) = fun ω => (lapEig k) ^ 2 * (ω k) ^ 2 from
    funext fun ω => by ring, integral_const_mul, integral_schwingerGauge_eval_sq] at hmode
  linear_combination (c k * d k) * hmode

/-- **Exact UV-Cutoff Field-Strength 2-Point Bosonization Identity:**
`E_{QED₂}[F_N(x) F_N(y)] = ∑_{k ∈ box2D N} e_k(x) e_k(y) - m_γ² gffCov m_γ N x y`. -/
theorem schwinger_fieldStrength_two_point (e : ℝ) (he : e ≠ 0) (N : ℕ) (x y : ℝ × ℝ) :
    ∫ ω, fieldStrengthCutoff N ω x * fieldStrengthCutoff N ω y ∂schwingerGaugeMeasure e he =
      (∑ k ∈ box2D N, fourierBasis2D k x * fourierBasis2D k y) -
        schwingerMass e ^ 2 * gffCov (schwingerMass e) N x y := by
  have h1 := schwinger_fieldStrength_smeared_bosonization e he N
    (fun k => fourierBasis2D k x) (fun k => fourierBasis2D k y)
  have hL : (fun ω : GFFSample => fieldStrengthCutoff N ω x * fieldStrengthCutoff N ω y) =
      fun ω => (∑ k ∈ box2D N, fourierBasis2D k x * (lapEig k * ω k)) *
        (∑ l ∈ box2D N, fourierBasis2D l y * (lapEig l * ω l)) := funext fun ω => by
    unfold fieldStrengthCutoff; congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  have hcov : ∫ ω, (∑ k ∈ box2D N, fourierBasis2D k x * ω k) * (∑ l ∈ box2D N, fourierBasis2D l y * ω l)
      ∂gffMeasure (schwingerMass e) (schwingerMass_pos he) =
      gffCov (schwingerMass e) N x y := by
    rw [integral_mode_bilinear N (gffMeasure (schwingerMass e) (schwingerMass_pos he))
      (fun k => (gffEig (schwingerMass e) k)⁻¹)
      (fun k => memLp_gff_eval _ (schwingerMass_pos he) k 2 (by simp))
      (integral_gff_eval_sq _ (schwingerMass_pos he))
      (fun k l h => integral_gff_eval_mul _ (schwingerMass_pos he) h)]
    have hneg : ∑ k ∈ box2D N, fourierBasis2D k x * fourierBasis2D k y * (gffEig (schwingerMass e) k)⁻¹ =
        ∑ k ∈ box2D N, fourierBasis2D (-k) x * fourierBasis2D (-k) y * (gffEig (schwingerMass e) k)⁻¹ :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
        (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
        (fun k _ => by simp [gffEig])
    have hneg_cos : ∑ k ∈ box2D N, (gffEig (schwingerMass e) k)⁻¹ *
        Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2))) =
        gffCov (schwingerMass e) N x y :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
        (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
        (fun k _ => by simp [gffEig])
    have h2 : 2 * ∑ k ∈ box2D N, fourierBasis2D k x * fourierBasis2D k y * (gffEig (schwingerMass e) k)⁻¹ =
        2 * gffCov (schwingerMass e) N x y := by
      rw [two_mul]; nth_rw 2 [hneg]; rw [← Finset.sum_add_distrib]
      have hpair : ∀ k, fourierBasis2D k x * fourierBasis2D k y * (gffEig (schwingerMass e) k)⁻¹ +
          fourierBasis2D (-k) x * fourierBasis2D (-k) y * (gffEig (schwingerMass e) k)⁻¹ =
          (gffEig (schwingerMass e) k)⁻¹ *
            Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) +
          (gffEig (schwingerMass e) k)⁻¹ *
            Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2))) := fun k => by
        rw [← add_mul, fourierBasis2D_pair_mul]; ring
      simp_rw [hpair, Finset.sum_add_distrib, hneg_cos]; unfold gffCov; ring
    linarith
  rw [hL, h1, hcov]

/-! ### 3. Exact All-`n` Neutral Chiral-Bilinear Bosonization Identity on `T²` -/

/-- UV-cutoff zero-mean massless torus covariance `C_{0, N}(x, y)`. -/
def masslessTorusCov (N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ (box2D N).erase (0, 0), (lapEig k)⁻¹ * (fourierBasis2D k x * fourierBasis2D k y)

/-- UV-cutoff zero-mean massless torus pointwise variance `V_{0, N} = ∑_{k ∈ box2D N \ {0}} λ_k⁻¹`. -/
def masslessTorusVar (N : ℕ) : ℝ :=
  ∑ k ∈ (box2D N).erase (0, 0), (lapEig k)⁻¹

/-- UV-cutoff Wick-ordered vertex operator `:exp(i q β Φ_N(x)): = exp((β² q² / 2) V_N) exp(i q β Φ_N(x))`. -/
def wickVertexCutoff (m : ℝ) (N : ℕ) (β q : ℝ) (ω : GFFSample) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (((β ^ 2 * q ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((β * q * gffCutoff N ω x : ℝ) : ℂ))

/-- Exact real Gaussian MGF for linear mode combinations under `schwingerGaugeMeasure`. -/
theorem integral_exp_linear_schwingerGauge (e : ℝ) (he : e ≠ 0) (N : ℕ) (a : (ℤ × ℤ) → ℝ) :
    ∫ ω, Real.exp (∑ k ∈ box2D N, a k * ω k) ∂schwingerGaugeMeasure e he =
      Real.exp ((1 / 2) * ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVar e he k : ℝ)) := by
  have hprod : (fun ω : GFFSample => Real.exp (∑ k ∈ box2D N, a k * ω k)) =
      fun ω => ∏ k : box2D N, Real.exp (a k.1 * ω k.1) := funext fun ω => by
    rw [← Real.exp_sum, Finset.univ_eq_attach, Finset.sum_attach (box2D N) (fun k => a k * ω k)]
  rw [hprod, ((schwingerGauge_iIndepFun e he).precomp Subtype.val_injective).integral_fun_prod_comp
      (f := fun (k : box2D N) (x : ℝ) => Real.exp (a k.1 * x))
      (fun k => (measurable_pi_apply k.1).aemeasurable)
      (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)]
  have h1d : ∀ k : box2D N, ∫ ω, Real.exp (a k.1 * ω k.1) ∂schwingerGaugeMeasure e he =
      Real.exp ((1 / 2) * ((a k.1) ^ 2 * (schwingerHodgeVar e he k.1 : ℝ))) := fun k => by
    have hmap := integral_map (μ := schwingerGaugeMeasure e he) (φ := fun ω : GFFSample => ω k.1)
      (measurable_pi_apply k.1).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Real.exp (a k.1 * x)).aestronglyMeasurable
    rw [schwingerGaugeMeasure_map_eval] at hmap; rw [← hmap]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := schwingerHodgeVar e he k.1)) (a k.1)
    dsimp only [mgf, id_eq] at hmgf
    rw [hmgf]; congr 1; ring
  simp_rw [h1d]
  rw [← Real.exp_sum, Finset.univ_eq_attach,
    Finset.sum_attach (box2D N) (fun k => (1 / 2) * ((a k) ^ 2 * (schwingerHodgeVar e he k : ℝ))),
    ← Finset.mul_sum]

/-- Exact complex Gaussian characteristic functional for linear mode combinations under `gffMeasure`. -/
theorem integral_cexp_linear_gff (m : ℝ) (hm : 0 < m) (N : ℕ) (a : (ℤ × ℤ) → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k ∈ box2D N, a k * ω k : ℝ) : ℂ)) ∂gffMeasure m hm =
      ((Real.exp (-(1 / 2) * ∑ k ∈ box2D N, (a k) ^ 2 * (gffEig m k)⁻¹) : ℝ) : ℂ) := by
  have hprod : (fun ω : GFFSample => Complex.exp (Complex.I * ((∑ k ∈ box2D N, a k * ω k : ℝ) : ℂ))) =
      fun ω => ∏ k : box2D N, Complex.exp (Complex.I * ((a k.1 : ℂ) * (ω k.1 : ℂ))) := funext fun ω => by
    rw [← Complex.exp_sum, Finset.univ_eq_attach,
      Finset.sum_attach (box2D N) (fun k => Complex.I * ((a k : ℂ) * (ω k : ℂ)))]
    congr 1; push_cast; rw [Finset.mul_sum]
  rw [hprod, ((gff_iIndepFun m hm).precomp Subtype.val_injective).integral_fun_prod_comp
      (f := fun (k : box2D N) (x : ℝ) => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ))))
      (fun k => (measurable_pi_apply k.1).aemeasurable)
      (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)]
  have h1d : ∀ k : box2D N,
      ∫ ω, Complex.exp (Complex.I * ((a k.1 : ℂ) * (ω k.1 : ℂ))) ∂gffMeasure m hm =
        ((Real.exp (-(1 / 2) * ((a k.1) ^ 2 * (gffEig m k.1)⁻¹)) : ℝ) : ℂ) := fun k => by
    have hmap := integral_map (μ := gffMeasure m hm) (φ := fun ω : GFFSample => ω k.1)
      (measurable_pi_apply k.1).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ)))).aestronglyMeasurable
    rw [gffMeasure_map_eval] at hmap; rw [← hmap]
    have hcf := charFun_gaussianReal (μ := 0) (v := gffModeVar m hm k.1) (a k.1)
    rw [charFun_apply_real] at hcf
    rw [show (fun x : ℝ => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ)))) =
      fun x : ℝ => Complex.exp ((a k.1 : ℂ) * (x : ℂ) * Complex.I) from funext fun x => by congr 1; ring,
      hcf, Complex.ofReal_exp]
    congr 1
    have hv : (((gffModeVar m hm k.1 : ℝ) : ℂ)) = (((gffEig m k.1)⁻¹ : ℝ) : ℂ) := rfl
    rw [hv]; push_cast; ring
  simp_rw [h1d]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.univ_eq_attach,
    Finset.sum_attach (box2D N) (fun k => -(1 / 2) * ((a k) ^ 2 * (gffEig m k)⁻¹)), ← Finset.mul_sum]

/-- Exact quadratic expansion of `∑_k w_k (∑_j (e_k(x_j) - e_k(y_j)))²` for any symmetric mode weights
`w_k = w_{-k}` into diagonal variance plus `2 * neutralPairEnergy`. -/
private lemma neutral_mode_sq_expand {n : ℕ} (S : Finset (ℤ × ℤ)) (hS_neg : ∀ k ∈ S, -k ∈ S)
    (w : (ℤ × ℤ) → ℝ) (hw_even : ∀ k ∈ S, w (-k) = w k) (x y : Fin n → ℝ × ℝ) :
    ∑ k ∈ S, w k * (∑ j : Fin n, (fourierBasis2D k (x j) - fourierBasis2D k (y j))) ^ 2 =
      2 * (n : ℝ) * (∑ k ∈ S, w k) +
      2 * neutralPairEnergy (fun u v => ∑ k ∈ S, w k * (fourierBasis2D k u * fourierBasis2D k v)) x y := by
  have hdiag : ∀ u : ℝ × ℝ, ∑ k ∈ S, w k * (fourierBasis2D k u) ^ 2 = ∑ k ∈ S, w k := fun u => by
    have hneg : ∑ k ∈ S, w k * (fourierBasis2D k u) ^ 2 =
        ∑ k ∈ S, w k * (fourierBasis2D (-k) u) ^ 2 :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => hS_neg _ hk)
        (fun _ hk => hS_neg _ hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
        (fun k hk => by rw [hw_even k hk, neg_neg])
    have hadd : 2 * ∑ k ∈ S, w k * (fourierBasis2D k u) ^ 2 =
        ∑ k ∈ S, w k * ((fourierBasis2D k u) ^ 2 + (fourierBasis2D (-k) u) ^ 2) := by
      rw [two_mul]; nth_rw 2 [hneg]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [fourierBasis2D_pair_sq] at hadd
    linarith [show ∑ k ∈ S, w k * 2 = 2 * ∑ k ∈ S, w k by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
  have hsym_pair : ∀ (f : Fin n → ℝ),
      (∑ j : Fin n, f j) ^ 2 =
        ∑ j : Fin n, (f j) ^ 2 + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f i * f j := by
    intro f
    rw [sq, Finset.sum_mul_sum]
    have hsplit : ∀ i : Fin n, ∑ j : Fin n, f i * f j =
        (f i) ^ 2 + (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f i * f j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), f i * f j) := fun i => by
      have hU : (Finset.univ : Finset (Fin n)) =
          {i} ∪ (Finset.univ.filter (fun j : Fin n => i < j) ∪
            Finset.univ.filter (fun j : Fin n => j < i)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hgt)
      have hd1 : Disjoint ({i} : Finset (Fin n))
          (Finset.univ.filter (fun j : Fin n => i < j) ∪ Finset.univ.filter (fun j : Fin n => j < i)) :=
        Finset.disjoint_left.mpr fun j hj => by rw [Finset.mem_singleton] at hj; subst hj; simp
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
          (Finset.univ.filter (fun j : Fin n => j < i)) :=
        Finset.disjoint_left.mpr fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact lt_asymm hj
      conv_lhs => rw [hU]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, sq]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), f i * f j =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f i * f j := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hswap]; ring
  have hpoint : ∀ k : ℤ × ℤ,
      (∑ j : Fin n, (fourierBasis2D k (x j) - fourierBasis2D k (y j))) ^ 2 =
        (∑ j : Fin n, (fourierBasis2D k (x j)) ^ 2) + (∑ j : Fin n, (fourierBasis2D k (y j)) ^ 2) +
        2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), fourierBasis2D k (x i) * fourierBasis2D k (x j)) +
        2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), fourierBasis2D k (y i) * fourierBasis2D k (y j)) -
        2 * (∑ i : Fin n, ∑ j : Fin n, fourierBasis2D k (x i) * fourierBasis2D k (y j)) := fun k => by
    rw [Finset.sum_sub_distrib, sub_sq, hsym_pair (fun j => fourierBasis2D k (x j)),
      hsym_pair (fun j => fourierBasis2D k (y j)), mul_assoc, Finset.sum_mul_sum]
    ring
  simp_rw [hpoint, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hd_sum : ∀ (u : Fin n → ℝ × ℝ),
      ∑ k ∈ S, w k * ∑ j : Fin n, (fourierBasis2D k (u j)) ^ 2 = (n : ℝ) * ∑ k ∈ S, w k := fun u => by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [hdiag]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hswap3 : ∀ (u v : Fin n → ℝ × ℝ),
      ∑ k ∈ S, w k * (2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        fourierBasis2D k (u i) * fourierBasis2D k (v j)) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ∑ k ∈ S, w k * (fourierBasis2D k (u i) * fourierBasis2D k (v j)) := fun u v => by
    have h1 : ∀ k, w k * (2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        fourierBasis2D k (u i) * fourierBasis2D k (v j)) =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          w k * (fourierBasis2D k (u i) * fourierBasis2D k (v j)) := fun k => by
      rw [← mul_assoc, mul_comm (w k) 2, mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hswap_all :
      ∑ k ∈ S, w k * (2 * ∑ i : Fin n, ∑ j : Fin n, fourierBasis2D k (x i) * fourierBasis2D k (y j)) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ S, w k * (fourierBasis2D k (x i) * fourierBasis2D k (y j)) := by
    have h1 : ∀ k, w k * (2 * ∑ i : Fin n, ∑ j : Fin n, fourierBasis2D k (x i) * fourierBasis2D k (y j)) =
        2 * ∑ i : Fin n, ∑ j : Fin n, w k * (fourierBasis2D k (x i) * fourierBasis2D k (y j)) := fun k => by
      rw [← mul_assoc, mul_comm (w k) 2, mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hd_sum x, hd_sum y, hswap3 x x, hswap3 y y, hswap_all]
  unfold neutralPairEnergy; ring

/-- **Exact All-`n` Massless `QED₂` Chiral-Vertex Bosonization Identity on `T²`:**
at every UV cutoff `N` and every order `n`, the Schwinger Hodge-scalar Gaussian expectation
`E_{QED₂}[exp(2 e ∑_j (φ_N(x_j) - φ_N(y_j)))]` factorizes identically into the UV-convergent
self-energy factor, the massless torus Coulomb factor `exp(4π E(C_{0,N}; x, y))`, and the
exact massive GFF Wick-ordered vertex correlator at `β = 2√π` and mass `m_γ = |e| / √π`. -/
theorem schwinger_neutral_chiral_vertex_identity (e : ℝ) (he : e ≠ 0) (N n : ℕ)
    (x y : Fin n → ℝ × ℝ) :
    ∫ ω, Real.exp (2 * e * ∑ j : Fin n, (gffCutoff N ω (x j) - gffCutoff N ω (y j)))
      ∂schwingerGaugeMeasure e he =
    Real.exp (4 * Real.pi * (n : ℝ) * (masslessTorusVar N - gffVar (schwingerMass e) N)) *
      Real.exp (4 * Real.pi * neutralPairEnergy (masslessTorusCov N) x y) *
      (∫ ω, (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) 1 ω (x j)) *
            (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) (-1) ω (y j))
        ∂gffMeasure (schwingerMass e) (schwingerMass_pos he)).re := by
  let a : (ℤ × ℤ) → ℝ := fun k => ∑ j : Fin n, (fourierBasis2D k (x j) - fourierBasis2D k (y j))
  have ha_zero : a (0, 0) = 0 := by simp [a, fourierBasis2D, isPosMode2D]
  have hlin_QED : ∀ ω : GFFSample,
      2 * e * ∑ j : Fin n, (gffCutoff N ω (x j) - gffCutoff N ω (y j)) =
      ∑ k ∈ box2D N, (2 * e * a k) * ω k := fun ω => by
    unfold gffCutoff
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [a]; rw [← Finset.mul_sum]; ring
  simp_rw [hlin_QED]
  rw [integral_exp_linear_schwingerGauge e he N (fun k => 2 * e * a k)]
  -- Compute the massive GFF Wick-vertex expectation
  have hβ : (2 * Real.sqrt Real.pi) ^ 2 = 4 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hWick_prod : ∀ ω : GFFSample,
      (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) 1 ω (x j)) *
      (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) (-1) ω (y j)) =
      ((Real.exp (4 * Real.pi * (n : ℝ) * gffVar (schwingerMass e) N) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ k ∈ box2D N, (2 * Real.sqrt Real.pi * a k) * ω k : ℝ) : ℂ)) := fun ω => by
    unfold wickVertexCutoff
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum, ← Complex.exp_sum]
    have hnorm : (Complex.exp (((2 * Real.sqrt Real.pi) ^ 2 * 1 ^ 2 / 2 * gffVar (schwingerMass e) N : ℝ) : ℂ)) ^ n *
        (Complex.exp (((2 * Real.sqrt Real.pi) ^ 2 * (-1) ^ 2 / 2 * gffVar (schwingerMass e) N : ℝ) : ℂ)) ^ n =
        ((Real.exp (4 * Real.pi * (n : ℝ) * gffVar (schwingerMass e) N) : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1; rw [hβ]; push_cast; ring
    have hphase : Complex.exp (∑ j : Fin n, Complex.I * ((2 * Real.sqrt Real.pi * 1 * gffCutoff N ω (x j) : ℝ) : ℂ)) *
        Complex.exp (∑ j : Fin n, Complex.I * ((2 * Real.sqrt Real.pi * (-1) * gffCutoff N ω (y j) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((∑ k ∈ box2D N, (2 * Real.sqrt Real.pi * a k) * ω k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      congr 1
      have harg : ∑ j : Fin n, (2 * Real.sqrt Real.pi * 1 * gffCutoff N ω (x j) +
          2 * Real.sqrt Real.pi * (-1) * gffCutoff N ω (y j)) =
          ∑ k ∈ box2D N, (2 * Real.sqrt Real.pi * a k) * ω k := by
        have h1 : ∀ j, 2 * Real.sqrt Real.pi * 1 * gffCutoff N ω (x j) +
            2 * Real.sqrt Real.pi * (-1) * gffCutoff N ω (y j) =
            2 * Real.sqrt Real.pi * (gffCutoff N ω (x j) - gffCutoff N ω (y j)) := fun j => by ring
        simp_rw [h1, ← Finset.mul_sum, gffCutoff, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [a]; rw [← Finset.mul_sum]; ring
      rw [← harg]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc _ = ((Complex.exp (((2 * Real.sqrt Real.pi) ^ 2 * 1 ^ 2 / 2 * gffVar (schwingerMass e) N : ℝ) : ℂ)) ^ n *
          (Complex.exp (((2 * Real.sqrt Real.pi) ^ 2 * (-1) ^ 2 / 2 * gffVar (schwingerMass e) N : ℝ) : ℂ)) ^ n) *
        (Complex.exp (∑ j : Fin n, Complex.I * ((2 * Real.sqrt Real.pi * 1 * gffCutoff N ω (x j) : ℝ) : ℂ)) *
          Complex.exp (∑ j : Fin n, Complex.I * ((2 * Real.sqrt Real.pi * (-1) * gffCutoff N ω (y j) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hnorm, hphase]
  simp_rw [hWick_prod]
  rw [integral_const_mul, integral_cexp_linear_gff _ (schwingerMass_pos he) N, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  -- Combine all exponents using the exact partial-fraction identity!
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hpf_sum : (1 / 2) * ∑ k ∈ box2D N, (2 * e * a k) ^ 2 * (schwingerHodgeVar e he k : ℝ) =
      2 * Real.pi * ∑ k ∈ (box2D N).erase (0, 0), (lapEig k)⁻¹ * (a k) ^ 2 -
      2 * Real.pi * ∑ k ∈ box2D N, (gffEig (schwingerMass e) k)⁻¹ * (a k) ^ 2 := by
    have hsplit : ∑ k ∈ box2D N, (2 * e * a k) ^ 2 * (schwingerHodgeVar e he k : ℝ) =
        ∑ k ∈ (box2D N).erase (0, 0), (2 * e * a k) ^ 2 * (schwingerHodgeVar e he k : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (zero_mem_box2D N), ha_zero]; simp
    have hsplit2 : ∑ k ∈ box2D N, (gffEig (schwingerMass e) k)⁻¹ * (a k) ^ 2 =
        ∑ k ∈ (box2D N).erase (0, 0), (gffEig (schwingerMass e) k)⁻¹ * (a k) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (zero_mem_box2D N), ha_zero]; simp
    rw [hsplit, hsplit2, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ (0, 0) := (Finset.mem_erase.mp hk).1
    have hpf := schwingerHodgeVar_partial_fraction he hk0
    linear_combination (2 * (a k) ^ 2) * hpf
  have hmassless_exp := neutral_mode_sq_expand ((box2D N).erase (0, 0))
    (fun k hk => Finset.mem_erase.mpr ⟨by intro h; exact (Finset.mem_erase.mp hk).1 (neg_eq_zero.mp h),
      neg_mem_box2D (Finset.mem_erase.mp hk).2⟩)
    (fun k => (lapEig k)⁻¹)
    (fun k _ => by simp [lapEig]) x y
  have hβ_sum : -(1 / 2) * ∑ k ∈ box2D N, (2 * Real.sqrt Real.pi * a k) ^ 2 * (gffEig (schwingerMass e) k)⁻¹ =
      -(2 * Real.pi * ∑ k ∈ box2D N, (gffEig (schwingerMass e) k)⁻¹ * (a k) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      rw [mul_pow, hβ]; ring
  rw [hpf_sum, hmassless_exp, hβ_sum]
  change _ = 4 * Real.pi * (n : ℝ) * (masslessTorusVar N - gffVar (schwingerMass e) N) +
    4 * Real.pi * neutralPairEnergy (masslessTorusCov N) x y +
    (4 * Real.pi * (n : ℝ) * gffVar (schwingerMass e) N +
      -(2 * Real.pi * ∑ k ∈ box2D N, (gffEig (schwingerMass e) k)⁻¹ * (a k) ^ 2))
  unfold masslessTorusVar masslessTorusCov
  ring

/-- **UV Finiteness of the Self-Energy Renormalization Constant:**
the mode difference `λ_k⁻¹ - (λ_k + m_γ²)⁻¹ = m_γ² / (λ_k (λ_k + m_γ²))` is `O(|k|⁻⁴)`, hence
absolutely summable over `(ℤ × ℤ) \ {(0, 0)}` (`masslessTorusVar N - gffVar m_γ N` converges!). -/
theorem summable_schwingerHodgeVar (e : ℝ) (he : e ≠ 0) :
    Summable (fun k : ℤ × ℤ => (schwingerHodgeVar e he k : ℝ)) := by
  have hpos_c : 0 < min (schwingerMass e ^ 2) ((2 * Real.pi) ^ 2) :=
    lt_min (sq_pos_of_pos (schwingerMass_pos he)) (by positivity)
  refine Summable.of_nonneg_of_le (fun k => (schwingerHodgeVar e he k).2) (fun k => ?_)
    ((summable_modeWeight_rpow (by norm_num : (1 : ℝ) < 2)).mul_left
      (2 * ((2 * Real.pi) ^ 2 * min (schwingerMass e ^ 2) ((2 * Real.pi) ^ 2))⁻¹))
  rw [schwingerHodgeVar_coe]
  split_ifs with hk
  · exact mul_nonneg (by positivity) (modeWeight_rpow_nonneg k (-2))
  · have hmw_le : modeWeight k ≤ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      unfold modeWeight
      have hge1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
          by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
        have h1 : (1 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := by
          rcases hne with h1 | h2
          · have := Int.one_le_abs h1; nlinarith [sq_abs k.1, sq_nonneg k.2]
          · have := Int.one_le_abs h2; nlinarith [sq_abs k.2, sq_nonneg k.1]
        exact_mod_cast h1
      linarith
    have hlap : (2 * Real.pi) ^ 2 / 2 * modeWeight k ≤ lapEig k := by
      unfold lapEig; nlinarith [sq_nonneg (2 * Real.pi)]
    have hgff := gffEig_ge_modeWeight (schwingerMass e) k
    have hprod : ((2 * Real.pi) ^ 2 / 2 * min (schwingerMass e ^ 2) ((2 * Real.pi) ^ 2)) *
        (modeWeight k) ^ 2 ≤ lapEig k * gffEig (schwingerMass e) k := by
      have h1 := mul_le_mul hlap hgff (mul_nonneg hpos_c.le (modeWeight_pos k).le) (lapEig_nonneg k)
      linarith [show (2 * Real.pi) ^ 2 / 2 * modeWeight k *
          (min (schwingerMass e ^ 2) ((2 * Real.pi) ^ 2) * modeWeight k) =
          (2 * Real.pi) ^ 2 / 2 * min (schwingerMass e ^ 2) ((2 * Real.pi) ^ 2) *
            (modeWeight k) ^ 2 by ring]
    have hinv := inv_anti₀ (mul_pos (mul_pos (by positivity) hpos_c) (sq_pos_of_pos (modeWeight_pos k))) hprod
    refine hinv.trans_eq ?_
    rw [Real.rpow_neg (modeWeight_pos k).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_inv]
    congr 1; field_simp [Real.pi_ne_zero, hpos_c.ne']

/-- Non-vacuity witness at `e = 1`: verifies exact field-strength mode bosonization at `k = (1, 0)`
and absolute summability of the Schwinger Hodge-scalar variances. -/
theorem schwinger_massless_measure_nonvacuity_check :
    0 < schwingerMass 1 ∧
    Summable (fun k : ℤ × ℤ => (schwingerHodgeVar 1 one_ne_zero k : ℝ)) ∧
    ∫ ω, (lapEig (1, 0) * ω (1, 0)) ^ 2 ∂schwingerGaugeMeasure 1 one_ne_zero =
      1 - schwingerMass 1 ^ 2 * (gffEig (schwingerMass 1) (1, 0))⁻¹ :=
  ⟨schwingerMass_pos one_ne_zero, summable_schwingerHodgeVar 1 one_ne_zero,
    schwinger_fieldStrength_mode_var 1 one_ne_zero (1, 0)⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D
