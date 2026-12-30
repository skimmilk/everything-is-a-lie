/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.FlatConnectionDet2D
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetMeasureBridge

/-!
# Oscillating Transverse Modes & UV-Finite Point Variance `K(L₁, L₂, e)` on `T²(L₁, L₂)`

Constructs the rectangular-torus Maxwell and massive-photon (`m_γ = |e| / √π`) Gaussian product
measures on nonconstant transverse Hodge modes, proves the exact finite-mode determinant tilt and
unit-torus continuum measure bridge, and derives the exact UV-finite oscillating-mode point variance
`K(L₁, L₂, e)` and two-point covariance `G(L₁, L₂, e; d)`:

1. **Rectangular-Torus Maxwell & Schwinger Measures (`lapEigRect`, `maxwellMeasureRect`,
   `schwingerMeasureRect`, `qed2ModeTiltRect_exact_gaussian_shift`,
   `schwingerMeasureRect_unit_eq_qed2TiltedMeasure`):**
   proves that the single-mode fermion determinant tilt shifts every nonzero mode variance from
   `λ_k⁻²` to `(λ_k (λ_k + e²/π))⁻¹`, and identifies `schwingerMeasureRect 1 1 e` with the
   continuum `L²`-martingale tilted measure `qed2TiltedMeasure e he = schwingerGaugeMeasure e he`.
2. **Real `L²(T²)`-Orthonormal Modes & UV-Finite Point Variance (`torusRealMode`,
   `torusRealMode_L2_norm`, `summable_schwingerHodgeVarRect`, `oscPointVar`,
   `oscPointVar_pos`, `oscPointVar_modular_S`, `oscGreen`):**
   proves that `K(L₁, L₂, e) = (1 / (L₁ L₂)) ∑_{k ≠ 0} (λ_k (λ_k + e²/π))⁻¹` is strictly
   summable in 2D (`O(|k|⁻⁴)`), strictly positive, and modular `S`-invariant (`L₁ ↔ L₂`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-! ### 1. Rectangular-Torus Nonconstant Transverse Oscillating Modes (`m_γ = |e| / √π`) -/

/-- Laplacian eigenvalue `(2π k₁ / L₁)² + (2π k₂ / L₂)²` on the rectangular torus `T²(L₁, L₂)`. -/
def lapEigRect (L₁ L₂ : ℝ) (k : ℤ × ℤ) : ℝ :=
  (2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 + (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2

lemma lapEigRect_unit (k : ℤ × ℤ) : lapEigRect 1 1 k = lapEig k := by
  unfold lapEigRect lapEig; ring

lemma lapEigRect_nonneg (L₁ L₂ : ℝ) (k : ℤ × ℤ) : 0 ≤ lapEigRect L₁ L₂ k := by
  unfold lapEigRect; positivity

lemma lapEigRect_neg (L₁ L₂ : ℝ) (k : ℤ × ℤ) : lapEigRect L₁ L₂ (-k) = lapEigRect L₁ L₂ k := by
  unfold lapEigRect; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

lemma lapEigRect_swap (L₁ L₂ : ℝ) (k : ℤ × ℤ) : lapEigRect L₂ L₁ k.swap = lapEigRect L₁ L₂ k := by
  unfold lapEigRect; simp only [Prod.fst_swap, Prod.snd_swap]; ring

lemma lapEigRect_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    0 < lapEigRect L₁ L₂ k := by
  unfold lapEigRect
  have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
  rcases hne with h1 | h2
  · have hpos : 0 < (2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr h1)) hL₁.ne')
    linarith [sq_nonneg (2 * Real.pi * (k.2 : ℝ) / L₂)]
  · have hpos : 0 < (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr h2)) hL₂.ne')
    linarith [sq_nonneg (2 * Real.pi * (k.1 : ℝ) / L₁)]

/-- Free 2D Maxwell transverse Hodge mode variance `λ_k(L₁, L₂)⁻²` for `k ≠ 0` (`0` for `k = 0`). -/
def maxwellHodgeVarRect (L₁ L₂ : ℝ) (k : ℤ × ℤ) : NNReal :=
  ⟨if k = (0, 0) then 0 else ((lapEigRect L₁ L₂ k) ^ 2)⁻¹,
    by split_ifs <;> positivity⟩

/-- Massive-photon Schwinger transverse Hodge mode variance `(λ_k (λ_k + e²/π))⁻¹` for `k ≠ 0`. -/
def schwingerHodgeVarRect (L₁ L₂ e : ℝ) (k : ℤ × ℤ) : NNReal :=
  ⟨if k = (0, 0) then 0 else (lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + schwingerMass e ^ 2))⁻¹,
    by
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (mul_nonneg (lapEigRect_nonneg L₁ L₂ k)
          (add_nonneg (lapEigRect_nonneg L₁ L₂ k) (sq_nonneg _)))⟩

lemma schwingerHodgeVarRect_coe (L₁ L₂ e : ℝ) (k : ℤ × ℤ) :
    (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
      if k = (0, 0) then 0 else (lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + schwingerMass e ^ 2))⁻¹ :=
  rfl

lemma schwingerHodgeVarRect_neg (L₁ L₂ e : ℝ) (k : ℤ × ℤ) :
    (schwingerHodgeVarRect L₁ L₂ e (-k) : ℝ) = (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
  have h0 : -k = (0, 0) ↔ k = (0, 0) := by rcases k with ⟨a, b⟩; simp
  simp only [schwingerHodgeVarRect_coe, h0, lapEigRect_neg]

lemma schwingerHodgeVarRect_swap (L₁ L₂ e : ℝ) (k : ℤ × ℤ) :
    (schwingerHodgeVarRect L₂ L₁ e k.swap : ℝ) = (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
  have h0 : k.swap = (0, 0) ↔ k = (0, 0) := by rcases k with ⟨a, b⟩; simp [Prod.swap, and_comm]
  simp only [schwingerHodgeVarRect_coe, h0, lapEigRect_swap]

/-- Free 2D Euclidean Maxwell probability measure on nonconstant transverse modes on `T²(L₁, L₂)`. -/
def maxwellMeasureRect (L₁ L₂ : ℝ) : Measure GFFSample :=
  Measure.infinitePi (fun k : ℤ × ℤ => gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))

/-- Massive-photon (`m_γ = |e|/√π`) Schwinger oscillating-mode probability measure on `T²(L₁, L₂)`. -/
def schwingerMeasureRect (L₁ L₂ e : ℝ) : Measure GFFSample :=
  Measure.infinitePi (fun k : ℤ × ℤ => gaussianReal 0 (schwingerHodgeVarRect L₁ L₂ e k))

instance instIsProbabilityMeasure_maxwellMeasureRect (L₁ L₂ : ℝ) :
    IsProbabilityMeasure (maxwellMeasureRect L₁ L₂) := by
  unfold maxwellMeasureRect; infer_instance

instance instIsProbabilityMeasure_schwingerMeasureRect (L₁ L₂ e : ℝ) :
    IsProbabilityMeasure (schwingerMeasureRect L₁ L₂ e) := by
  unfold schwingerMeasureRect; infer_instance

theorem schwingerMeasureRect_map_eval (L₁ L₂ e : ℝ) (k : ℤ × ℤ) :
    (schwingerMeasureRect L₁ L₂ e).map (fun ω => ω k) =
      gaussianReal 0 (schwingerHodgeVarRect L₁ L₂ e k) :=
  Measure.infinitePi_map_eval (fun j => gaussianReal 0 (schwingerHodgeVarRect L₁ L₂ e j)) k

theorem schwingerMeasureRect_iIndepFun (L₁ L₂ e : ℝ) :
    iIndepFun (fun (k : ℤ × ℤ) (ω : GFFSample) => ω k) (schwingerMeasureRect L₁ L₂ e) :=
  iIndepFun_infinitePi (P := fun k => gaussianReal 0 (schwingerHodgeVarRect L₁ L₂ e k))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- Exact single-mode fermion-determinant Gaussian tilt on `T²(L₁, L₂)`:
`ρ_k(x) = √(1 + m_γ² / λ_k) · exp(-(m_γ² / 2) λ_k x²)` for `k ≠ 0`, where `m_γ = |e| / √π`. -/
def qed2ModeTiltRect (L₁ L₂ e : ℝ) (k : ℤ × ℤ) (x : ℝ) : ℝ :=
  if k = (0, 0) then 1
  else Real.sqrt (1 + schwingerMass e ^ 2 / lapEigRect L₁ L₂ k) *
    Real.exp (-(schwingerMass e ^ 2 / 2) * lapEigRect L₁ L₂ k * x ^ 2)

/-- **Exact Single-Mode Determinant-to-Massive-Photon Tilt Identity on `T²(L₁, L₂)`:**
under the free Maxwell mode law `N(0, λ_k⁻²)`, the fermion determinant tilt `qed2ModeTiltRect`
has unit expectation and shifts the mode variance from `λ_k⁻²` to `(λ_k (λ_k + e²/π))⁻¹`. -/
theorem qed2ModeTiltRect_exact_gaussian_shift {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k : ℤ × ℤ) :
    (∫ x, qed2ModeTiltRect L₁ L₂ e k x ∂(gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))) = 1 ∧
    (∫ x, x ^ 2 * qed2ModeTiltRect L₁ L₂ e k x ∂(gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))) =
      (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
  by_cases hk : k = (0, 0)
  · subst hk
    have hv0 : maxwellHodgeVarRect L₁ L₂ (0, 0) = 0 := Subtype.ext (by simp [maxwellHodgeVarRect])
    rw [hv0, gaussianReal_zero_var]
    simp [qed2ModeTiltRect, schwingerHodgeVarRect]; rfl
  · set lam : ℝ := lapEigRect L₁ L₂ k
    have hlam : 0 < lam := lapEigRect_pos hL₁ hL₂ hk
    set v : NNReal := maxwellHodgeVarRect L₁ L₂ k
    have hv_val : (v : ℝ) = (lam ^ 2)⁻¹ := by
      change (if k = (0, 0) then 0 else ((lapEigRect L₁ L₂ k) ^ 2)⁻¹) = (lam ^ 2)⁻¹
      simp [hk, lam]
    have hv_ne : v ≠ 0 := by
      intro h0
      have : (v : ℝ) = 0 := by simp [h0]
      rw [hv_val] at this; exact (inv_pos.mpr (sq_pos_of_pos hlam)).ne' this
    set v' : NNReal := schwingerHodgeVarRect L₁ L₂ e k
    have hv'_val : (v' : ℝ) = (lam * (lam + schwingerMass e ^ 2))⁻¹ := by
      change (if k = (0, 0) then 0 else (lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + schwingerMass e ^ 2))⁻¹) = _
      simp [hk, lam]
    have hv'_pos : 0 < (v' : ℝ) := by
      rw [hv'_val]; exact inv_pos.mpr (mul_pos hlam (by linarith [sq_nonneg (schwingerMass e)]))
    have hv'_ne : v' ≠ 0 := by
      intro h0; exact hv'_pos.ne' (by simp [h0])
    have hpdf : ∀ x : ℝ,
        gaussianPDFReal 0 v x * qed2ModeTiltRect L₁ L₂ e k x = gaussianPDFReal 0 v' x := fun x => by
      simp only [gaussianPDFReal, sub_zero, qed2ModeTiltRect, if_neg hk]
      have h1 : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt (1 + schwingerMass e ^ 2 / lam) =
          (Real.sqrt (2 * Real.pi * (v' : ℝ)))⁻¹ := by
        rw [hv_val, hv'_val, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hlam.ne', Real.pi_ne_zero]
      have h2 : Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(schwingerMass e ^ 2 / 2) * lam * x ^ 2) = Real.exp (-x ^ 2 / (2 * (v' : ℝ))) := by
        rw [← Real.exp_add]; congr 1
        rw [hv_val, hv'_val]; field_simp [hlam.ne']; ring
      calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
            (Real.sqrt (1 + schwingerMass e ^ 2 / lam) * Real.exp (-(schwingerMass e ^ 2 / 2) * lam * x ^ 2))
          = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt (1 + schwingerMass e ^ 2 / lam)) *
            (Real.exp (-x ^ 2 / (2 * (v : ℝ))) * Real.exp (-(schwingerMass e ^ 2 / 2) * lam * x ^ 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi * (v' : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v' : ℝ))) := by rw [h1, h2]
    rw [integral_gaussianReal_eq_integral_smul hv_ne, integral_gaussianReal_eq_integral_smul hv_ne]
    simp only [smul_eq_mul]
    constructor
    · simp_rw [hpdf]
      have h := integral_gaussianReal_eq_integral_smul (μ := (0 : ℝ)) (f := fun _ : ℝ => (1 : ℝ)) hv'_ne
      simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
      simpa using h.symm
    · have hmul : (fun x : ℝ => gaussianPDFReal 0 v x * (x ^ 2 * qed2ModeTiltRect L₁ L₂ e k x)) =
          fun x : ℝ => gaussianPDFReal 0 v' x * x ^ 2 := funext fun x => by
        rw [← hpdf x]; ring
      rw [hmul]
      have h := integral_gaussianReal_eq_integral_smul (μ := (0 : ℝ)) (f := fun x : ℝ => x ^ 2) hv'_ne
      simp only [smul_eq_mul] at h
      rw [← h]
      have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v')
      rw [variance_eq_integral aemeasurable_id] at hvar
      simp only [id_eq] at hvar
      rw [integral_id_gaussianReal] at hvar
      simpa using hvar

/-- **Exact Bridge to `SchwingerExactDetMeasureBridge` at the Unit Torus `L₁ = L₂ = 1`:**
`schwingerMeasureRect 1 1 e` equals the continuum fermion-determinant-tilted Maxwell measure
`qed2TiltedMeasure e he = schwingerGaugeMeasure e he`. -/
theorem schwingerMeasureRect_unit_eq_qed2TiltedMeasure (e : ℝ) (he : e ≠ 0) :
    schwingerMeasureRect 1 1 e = qed2TiltedMeasure e he := by
  rw [qed2TiltedMeasure_eq_schwingerGaugeMeasure e he]
  unfold schwingerMeasureRect schwingerGaugeMeasure
  congr 1; funext k; congr 1
  ext
  change (if k = (0, 0) then 0 else (lapEigRect 1 1 k * (lapEigRect 1 1 k + schwingerMass e ^ 2))⁻¹) = _
  rw [schwingerHodgeVar_coe, lapEigRect_unit, gffEig_eq_lapEig_add]

/-! ### 2. Real `L²(T²)`-Orthonormal Fourier Modes & UV-Finite Point Variance `K(L₁, L₂, e)` -/

/-- Real `L²([0, L₁] × [0, L₂])`-orthonormal nonconstant Fourier eigenmode on `T²(L₁, L₂)`:
`√(2 / (L₁ L₂)) cos(2π(k₁ x₁/L₁ + k₂ x₂/L₂))` for `isPosMode2D k`,
`√(2 / (L₁ L₂)) sin(2π((-k₁) x₁/L₁ + (-k₂) x₂/L₂))` for `¬isPosMode2D k` (`k ≠ 0`),
and `0` for `k = (0, 0)`. -/
def torusRealMode (L₁ L₂ : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ :=
  if k = (0, 0) then 0
  else if isPosMode2D k then
    Real.sqrt (2 / (L₁ * L₂)) * Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 / L₁ + (k.2 : ℝ) * x.2 / L₂))
  else
    Real.sqrt (2 / (L₁ * L₂)) * Real.sin (2 * Real.pi * (((-k.1 : ℤ) : ℝ) * x.1 / L₁ + ((-k.2 : ℤ) : ℝ) * x.2 / L₂))

private lemma isPosMode2D_neg_iff {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    isPosMode2D (-k) ↔ ¬isPosMode2D k := by
  rcases k with ⟨k1, k2⟩
  have hne : k1 ≠ 0 ∨ k2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
  unfold isPosMode2D
  simp only [Prod.fst_neg, Prod.snd_neg]
  omega

/-- Exact pair-sum identity for `torusRealMode`:
`e_k(x) e_k(y) + e_{-k}(x) e_{-k}(y) = (2 / (L₁ L₂)) cos(2π(k₁(x₁ - y₁)/L₁ + k₂(x₂ - y₂)/L₂))`
for every `k ≠ (0, 0)` and `x, y ∈ ℝ²`. -/
theorem torusRealMode_mul_pair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k : ℤ × ℤ) (x y : ℝ × ℝ) :
    torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y +
      torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y =
    if k = (0, 0) then 0
    else (2 / (L₁ * L₂)) *
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) / L₁ + (k.2 : ℝ) * (x.2 - y.2) / L₂)) := by
  by_cases hk : k = (0, 0)
  · subst hk; simp [torusRealMode]
  · rw [if_neg hk]
    have hnk : -k ≠ (0, 0) := neg_ne_zero.mpr hk
    have hsq : Real.sqrt (2 / (L₁ * L₂)) * Real.sqrt (2 / (L₁ * L₂)) = 2 / (L₁ * L₂) :=
      Real.mul_self_sqrt (by positivity)
    unfold torusRealMode
    simp only [if_neg hk, if_neg hnk]
    by_cases hp : isPosMode2D k
    · have hnp : ¬isPosMode2D (-k) := by rwa [isPosMode2D_neg_iff hk, not_not]
      simp only [if_pos hp, if_neg hnp, Prod.fst_neg, Prod.snd_neg, neg_neg]
      set α : ℝ := 2 * Real.pi * ((k.1 : ℝ) * x.1 / L₁ + (k.2 : ℝ) * x.2 / L₂)
      set β : ℝ := 2 * Real.pi * ((k.1 : ℝ) * y.1 / L₁ + (k.2 : ℝ) * y.2 / L₂)
      have hdiff : α - β = 2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) / L₁ + (k.2 : ℝ) * (x.2 - y.2) / L₂) := by
        dsimp [α, β]; ring
      rw [← hdiff, Real.cos_sub]
      calc Real.sqrt (2 / (L₁ * L₂)) * Real.cos α * (Real.sqrt (2 / (L₁ * L₂)) * Real.cos β) +
            Real.sqrt (2 / (L₁ * L₂)) * Real.sin α * (Real.sqrt (2 / (L₁ * L₂)) * Real.sin β)
          = (Real.sqrt (2 / (L₁ * L₂)) * Real.sqrt (2 / (L₁ * L₂))) *
              (Real.cos α * Real.cos β + Real.sin α * Real.sin β) := by ring
        _ = (2 / (L₁ * L₂)) * (Real.cos α * Real.cos β + Real.sin α * Real.sin β) := by rw [hsq]
    · have hnp : isPosMode2D (-k) := (isPosMode2D_neg_iff hk).mpr hp
      simp only [if_neg hp, if_pos hnp, Prod.fst_neg, Prod.snd_neg]
      set α : ℝ := 2 * Real.pi * (((-k.1 : ℤ) : ℝ) * x.1 / L₁ + ((-k.2 : ℤ) : ℝ) * x.2 / L₂)
      set β : ℝ := 2 * Real.pi * (((-k.1 : ℤ) : ℝ) * y.1 / L₁ + ((-k.2 : ℤ) : ℝ) * y.2 / L₂)
      have hdiff : -(α - β) = 2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) / L₁ + (k.2 : ℝ) * (x.2 - y.2) / L₂) := by
        dsimp [α, β]; push_cast; ring
      rw [← hdiff, Real.cos_neg, Real.cos_sub]
      calc Real.sqrt (2 / (L₁ * L₂)) * Real.sin α * (Real.sqrt (2 / (L₁ * L₂)) * Real.sin β) +
            Real.sqrt (2 / (L₁ * L₂)) * Real.cos α * (Real.sqrt (2 / (L₁ * L₂)) * Real.cos β)
          = (Real.sqrt (2 / (L₁ * L₂)) * Real.sqrt (2 / (L₁ * L₂))) *
              (Real.cos α * Real.cos β + Real.sin α * Real.sin β) := by ring
        _ = (2 / (L₁ * L₂)) * (Real.cos α * Real.cos β + Real.sin α * Real.sin β) := by rw [hsq]

theorem torusRealMode_sq_pair {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k : ℤ × ℤ) (x : ℝ × ℝ) :
    (torusRealMode L₁ L₂ k x) ^ 2 + (torusRealMode L₁ L₂ (-k) x) ^ 2 =
      if k = (0, 0) then 0 else 2 / (L₁ * L₂) := by
  have h := torusRealMode_mul_pair hL₁ hL₂ k x x
  simp only [sub_self, mul_zero, zero_div, add_zero, Real.cos_zero, mul_one] at h
  simpa only [sq] using h

/-- Exact `L²([0, L₁] × [0, L₂])` unit normalization of every nonconstant real Fourier mode
`torusRealMode L₁ L₂ k` (`k ≠ 0`). -/
theorem torusRealMode_L2_norm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    ∫ x₁ in (0 : ℝ)..L₁, ∫ x₂ in (0 : ℝ)..L₂, (torusRealMode L₁ L₂ k (x₁, x₂)) ^ 2 = 1 := by
  have h1d_cos : ∀ {L : ℝ} (hL : 0 < L) (m : ℤ), m ≠ 0 →
      ∫ t in (0 : ℝ)..L, Real.cos (2 * Real.pi * ((m : ℝ) * t / L)) = 0 := fun {L} hL m hm => by
    set ω : ℝ := 2 * Real.pi * (m : ℝ) / L
    have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)) hL.ne'
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (2 * Real.pi * ((m : ℝ) * t / L))) t := fun t _ => by
      have h2 : HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (ω * t) * (ω * 1) / ω) t :=
        ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).div_const ω
      have heq : Real.cos (ω * t) * (ω * 1) / ω = Real.cos (2 * Real.pi * ((m : ℝ) * t / L)) := by
        rw [mul_one, mul_div_cancel_right₀ _ hω]; congr 1; dsimp [ω]; ring
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hL_arg : ω * L = ((2 * m : ℤ) : ℝ) * Real.pi := by dsimp [ω]; push_cast; field_simp [hL.ne']
    rw [hL_arg, mul_zero, Real.sin_zero, zero_div, sub_zero, Real.sin_int_mul_pi, zero_div]
  have h1d_sin : ∀ {L : ℝ} (hL : 0 < L) (m : ℤ),
      ∫ t in (0 : ℝ)..L, Real.sin (2 * Real.pi * ((m : ℝ) * t / L)) = 0 := fun {L} hL m => by
    by_cases hm : m = 0
    · subst hm; simp
    · set ω : ℝ := 2 * Real.pi * (m : ℝ) / L
      have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)) hL.ne'
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun s => -Real.cos (ω * s) / ω) (Real.sin (2 * Real.pi * ((m : ℝ) * t / L))) t := fun t _ => by
        have h2 : HasDerivAt (fun s => -Real.cos (ω * s) / ω) (-(-Real.sin (ω * t) * (ω * 1)) / ω) t :=
          (((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).neg).div_const ω
        have heq : -(-Real.sin (ω * t) * (ω * 1)) / ω = Real.sin (2 * Real.pi * ((m : ℝ) * t / L)) := by
          rw [neg_mul, neg_neg, mul_one, mul_div_cancel_right₀ _ hω]; congr 1; dsimp [ω]; ring
        rwa [heq] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hL_arg : ω * L = (m : ℝ) * (2 * Real.pi) := by dsimp [ω]; field_simp [hL.ne']
      rw [hL_arg, mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self]
  have hcos_inner : ∀ (a b : ℤ) (x₁ : ℝ),
      ∫ x₂ in (0 : ℝ)..L₂, Real.cos (2 * Real.pi * ((a : ℝ) * x₁ / L₁ + (b : ℝ) * x₂ / L₂)) =
        Real.cos (2 * Real.pi * ((a : ℝ) * x₁ / L₁)) *
          ∫ x₂ in (0 : ℝ)..L₂, Real.cos (2 * Real.pi * ((b : ℝ) * x₂ / L₂)) := fun a b x₁ => by
    have hadd : ∀ x₂ : ℝ, Real.cos (2 * Real.pi * ((a : ℝ) * x₁ / L₁ + (b : ℝ) * x₂ / L₂)) =
        Real.cos (2 * Real.pi * ((a : ℝ) * x₁ / L₁)) * Real.cos (2 * Real.pi * ((b : ℝ) * x₂ / L₂)) -
        Real.sin (2 * Real.pi * ((a : ℝ) * x₁ / L₁)) * Real.sin (2 * Real.pi * ((b : ℝ) * x₂ / L₂)) :=
      fun x₂ => by rw [mul_add, Real.cos_add]
    simp_rw [hadd]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h1d_sin hL₂ b, mul_zero, sub_zero]
  have hsq : (Real.sqrt (2 / (L₁ * L₂))) ^ 2 = 2 / (L₁ * L₂) := Real.sq_sqrt (by positivity)
  have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
  unfold torusRealMode
  simp only [if_neg hk]
  split_ifs
  · have hpt : ∀ x₁ x₂ : ℝ,
        (Real.sqrt (2 / (L₁ * L₂)) * Real.cos (2 * Real.pi * ((k.1 : ℝ) * x₁ / L₁ + (k.2 : ℝ) * x₂ / L₂))) ^ 2 =
        (1 / (L₁ * L₂)) + (1 / (L₁ * L₂)) *
          Real.cos (2 * Real.pi * (((2 * k.1 : ℤ) : ℝ) * x₁ / L₁ + ((2 * k.2 : ℤ) : ℝ) * x₂ / L₂)) := fun x₁ x₂ => by
      rw [mul_pow, hsq, Real.cos_sq]
      have h2 : 2 * (2 * Real.pi * ((k.1 : ℝ) * x₁ / L₁ + (k.2 : ℝ) * x₂ / L₂)) =
          2 * Real.pi * (((2 * k.1 : ℤ) : ℝ) * x₁ / L₁ + ((2 * k.2 : ℤ) : ℝ) * x₂ / L₂) := by
        push_cast; ring
      rw [h2]; ring
    simp_rw [hpt]
    have hinner : ∀ x₁ : ℝ, ∫ x₂ in (0 : ℝ)..L₂,
        ((1 / (L₁ * L₂)) + (1 / (L₁ * L₂)) *
          Real.cos (2 * Real.pi * (((2 * k.1 : ℤ) : ℝ) * x₁ / L₁ + ((2 * k.2 : ℤ) : ℝ) * x₂ / L₂))) =
        L₂ / (L₁ * L₂) + (1 / (L₁ * L₂)) * (Real.cos (2 * Real.pi * (((2 * k.1 : ℤ) : ℝ) * x₁ / L₁)) *
          ∫ x₂ in (0 : ℝ)..L₂, Real.cos (2 * Real.pi * (((2 * k.2 : ℤ) : ℝ) * x₂ / L₂))) := fun x₁ => by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        hcos_inner (2 * k.1) (2 * k.2) x₁, sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, sub_zero, smul_eq_mul]
    have hzero : (∫ x₁ in (0 : ℝ)..L₁, Real.cos (2 * Real.pi * (((2 * k.1 : ℤ) : ℝ) * x₁ / L₁))) *
        (∫ x₂ in (0 : ℝ)..L₂, Real.cos (2 * Real.pi * (((2 * k.2 : ℤ) : ℝ) * x₂ / L₂))) = 0 := by
      rcases hne with h1 | h2
      · rw [h1d_cos hL₁ (2 * k.1) (by omega), zero_mul]
      · rw [h1d_cos hL₂ (2 * k.2) (by omega), mul_zero]
    rw [hzero, mul_zero, add_zero]
    field_simp [hL₁.ne', hL₂.ne']
  · have hpt : ∀ x₁ x₂ : ℝ,
        (Real.sqrt (2 / (L₁ * L₂)) * Real.sin (2 * Real.pi * (((-k.1 : ℤ) : ℝ) * x₁ / L₁ + ((-k.2 : ℤ) : ℝ) * x₂ / L₂))) ^ 2 =
        (1 / (L₁ * L₂)) - (1 / (L₁ * L₂)) *
          Real.cos (2 * Real.pi * (((2 * (-k.1) : ℤ) : ℝ) * x₁ / L₁ + ((2 * (-k.2) : ℤ) : ℝ) * x₂ / L₂)) := fun x₁ x₂ => by
      rw [mul_pow, hsq, Real.sin_sq_eq_half_sub]
      have h2 : 2 * (2 * Real.pi * (((-k.1 : ℤ) : ℝ) * x₁ / L₁ + ((-k.2 : ℤ) : ℝ) * x₂ / L₂)) =
          2 * Real.pi * (((2 * (-k.1) : ℤ) : ℝ) * x₁ / L₁ + ((2 * (-k.2) : ℤ) : ℝ) * x₂ / L₂) := by
        push_cast; ring
      rw [h2]; ring
    simp_rw [hpt]
    have hinner : ∀ x₁ : ℝ, ∫ x₂ in (0 : ℝ)..L₂,
        ((1 / (L₁ * L₂)) - (1 / (L₁ * L₂)) *
          Real.cos (2 * Real.pi * (((2 * (-k.1) : ℤ) : ℝ) * x₁ / L₁ + ((2 * (-k.2) : ℤ) : ℝ) * x₂ / L₂))) =
        L₂ / (L₁ * L₂) - (1 / (L₁ * L₂)) * (Real.cos (2 * Real.pi * (((2 * (-k.1) : ℤ) : ℝ) * x₁ / L₁)) *
          ∫ x₂ in (0 : ℝ)..L₂, Real.cos (2 * Real.pi * (((2 * (-k.2) : ℤ) : ℝ) * x₂ / L₂))) := fun x₁ => by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        hcos_inner (2 * (-k.1)) (2 * (-k.2)) x₁, sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, sub_zero, smul_eq_mul]
    have hzero : (∫ x₁ in (0 : ℝ)..L₁, Real.cos (2 * Real.pi * (((2 * (-k.1) : ℤ) : ℝ) * x₁ / L₁))) *
        (∫ x₂ in (0 : ℝ)..L₂, Real.cos (2 * Real.pi * (((2 * (-k.2) : ℤ) : ℝ) * x₂ / L₂))) = 0 := by
      rcases hne with h1 | h2
      · rw [h1d_cos hL₁ (2 * (-k.1)) (by omega), zero_mul]
      · rw [h1d_cos hL₂ (2 * (-k.2)) (by omega), mul_zero]
    rw [hzero, mul_zero, sub_zero]
    field_simp [hL₁.ne', hL₂.ne']

/-- **2D UV Finiteness of the Oscillating-Mode Variance Sum:**
`∑_{k ≠ 0} (λ_k(L₁, L₂) (λ_k(L₁, L₂) + e²/π))⁻¹` is strictly summable (`O(|k|⁻⁴)`). -/
theorem summable_schwingerHodgeVarRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    Summable (fun k : ℤ × ℤ => (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by
  set c : ℝ := (2 * Real.pi / max L₁ L₂) ^ 2 / 2
  have hmax : 0 < max L₁ L₂ := lt_of_lt_of_le hL₁ (le_max_left _ _)
  have hc : 0 < c := by dsimp [c]; positivity
  refine Summable.of_nonneg_of_le (fun k => (schwingerHodgeVarRect L₁ L₂ e k).2) (fun k => ?_)
    ((summable_modeWeight_rpow (by norm_num : (1 : ℝ) < 2)).mul_left ((c ^ 2)⁻¹))
  rw [schwingerHodgeVarRect_coe]
  split_ifs with hk
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg (modeWeight_pos k).le (-2))
  · have hmw_le : modeWeight k ≤ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      unfold modeWeight
      have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
      have h1 : (1 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := by
        rcases hne with h1 | h2
        · have := Int.one_le_abs h1; nlinarith [sq_abs k.1, sq_nonneg k.2]
        · have := Int.one_le_abs h2; nlinarith [sq_abs k.2, sq_nonneg k.1]
      have h1R : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    have hlap_ge : c * modeWeight k ≤ lapEigRect L₁ L₂ k := by
      have h1 : (2 * Real.pi / max L₁ L₂) ^ 2 * (k.1 : ℝ) ^ 2 ≤ (2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 := by
        rw [show 2 * Real.pi * (k.1 : ℝ) / L₁ = (2 * Real.pi / L₁) * (k.1 : ℝ) by ring, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hL₁ (le_max_left _ _)) 2
      have h2 : (2 * Real.pi / max L₁ L₂) ^ 2 * (k.2 : ℝ) ^ 2 ≤ (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2 := by
        rw [show 2 * Real.pi * (k.2 : ℝ) / L₂ = (2 * Real.pi / L₂) * (k.2 : ℝ) by ring, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hL₂ (le_max_right _ _)) 2
      unfold lapEigRect; dsimp [c]
      nlinarith [sq_nonneg (2 * Real.pi / max L₁ L₂)]
    have hlam : 0 < lapEigRect L₁ L₂ k := lapEigRect_pos hL₁ hL₂ hk
    have hprod_ge : (c * modeWeight k) ^ 2 ≤ lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + schwingerMass e ^ 2) := by
      calc (c * modeWeight k) ^ 2
          ≤ (lapEigRect L₁ L₂ k) ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (modeWeight_pos k).le) hlap_ge 2
        _ ≤ lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + schwingerMass e ^ 2) := by
            nlinarith [sq_nonneg (schwingerMass e)]
    have hrpow : ((modeWeight k) ^ 2)⁻¹ = modeWeight k ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (modeWeight_pos k).le, Real.rpow_natCast]
    calc (lapEigRect L₁ L₂ k * (lapEigRect L₁ L₂ k + schwingerMass e ^ 2))⁻¹
        ≤ ((c * modeWeight k) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos (mul_pos hc (modeWeight_pos k))) hprod_ge
      _ = (c ^ 2)⁻¹ * modeWeight k ^ (-2 : ℝ) := by rw [mul_pow, mul_inv, hrpow]

/-- Finite-box truncated oscillating-field point variance `K_N(L₁, L₂, e)`. -/
def oscPointVarTrunc (L₁ L₂ e : ℝ) (N : ℕ) : ℝ :=
  (1 / (L₁ * L₂)) * ∑ k ∈ box2D N, (schwingerHodgeVarRect L₁ L₂ e k : ℝ)

/-- Exact UV-finite continuum oscillating-field point variance on `T²(L₁, L₂)`:
`K(L₁, L₂, e) = (1 / (L₁ L₂)) ∑'_{k ≠ 0} (λ_k (λ_k + e²/π))⁻¹`. -/
def oscPointVar (L₁ L₂ e : ℝ) : ℝ :=
  (1 / (L₁ * L₂)) * ∑' k : ℤ × ℤ, (schwingerHodgeVarRect L₁ L₂ e k : ℝ)

/-- Truncated two-point covariance `G_N(L₁, L₂, e; d)` of the oscillating field `φ`. -/
def oscGreenTrunc (L₁ L₂ e : ℝ) (N : ℕ) (d : ℝ × ℝ) : ℝ :=
  (1 / (L₁ * L₂)) * ∑ k ∈ box2D N,
    (schwingerHodgeVarRect L₁ L₂ e k : ℝ) *
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))

/-- Exact continuum two-point covariance `G(L₁, L₂, e; d)` of the oscillating field `φ`. -/
def oscGreen (L₁ L₂ e : ℝ) (d : ℝ × ℝ) : ℝ :=
  (1 / (L₁ * L₂)) * ∑' k : ℤ × ℤ,
    (schwingerHodgeVarRect L₁ L₂ e k : ℝ) *
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))

theorem oscPointVar_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    0 < oscPointVar L₁ L₂ e := by
  unfold oscPointVar
  refine mul_pos (by positivity) ?_
  have hsum := summable_schwingerHodgeVarRect hL₁ hL₂ e
  have h1 : 0 < (schwingerHodgeVarRect L₁ L₂ e (1, 0) : ℝ) := by
    rw [schwingerHodgeVarRect_coe, if_neg (by decide)]
    have hl : 0 < lapEigRect L₁ L₂ (1, 0) := lapEigRect_pos hL₁ hL₂ (by decide)
    exact inv_pos.mpr (mul_pos hl (by linarith [sq_nonneg (schwingerMass e)]))
  exact lt_of_lt_of_le h1 (hsum.le_tsum (1, 0) fun k _ => (schwingerHodgeVarRect L₁ L₂ e k).2)

/-- Exact modular `S`-invariance (`L₁ ↔ L₂`) of `oscPointVar`. -/
theorem oscPointVar_modular_S (L₁ L₂ e : ℝ) : oscPointVar L₁ L₂ e = oscPointVar L₂ L₁ e := by
  unfold oscPointVar
  rw [mul_comm L₂ L₁]
  congr 1
  have h := (Equiv.prodComm ℤ ℤ).tsum_eq (fun k : ℤ × ℤ => (schwingerHodgeVarRect L₂ L₁ e k : ℝ))
  rw [← h]
  exact tsum_congr fun k => (schwingerHodgeVarRect_swap L₁ L₂ e k).symm

lemma tendsto_box2D_atTop : Tendsto box2D atTop (atTop : Filter (Finset (ℤ × ℤ))) := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup (fun k => max k.1.natAbs k.2.natAbs), fun N hN k hk => ?_⟩
  have hle : max k.1.natAbs k.2.natAbs ≤ N :=
    le_trans (Finset.le_sup (f := fun j : ℤ × ℤ => max j.1.natAbs j.2.natAbs) hk) hN
  have h1 : k.1.natAbs ≤ N := le_trans (le_max_left _ _) hle
  have h2 : k.2.natAbs ≤ N := le_trans (le_max_right _ _) hle
  simp only [box2D, Finset.mem_product, Finset.mem_Icc]
  omega

theorem tendsto_oscPointVarTrunc {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    Tendsto (oscPointVarTrunc L₁ L₂ e) atTop (nhds (oscPointVar L₁ L₂ e)) :=
  ((summable_schwingerHodgeVarRect hL₁ hL₂ e).hasSum.comp tendsto_box2D_atTop).const_mul (1 / (L₁ * L₂))

theorem tendsto_oscGreenTrunc {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) (d : ℝ × ℝ) :
    Tendsto (fun N => oscGreenTrunc L₁ L₂ e N d) atTop (nhds (oscGreen L₁ L₂ e d)) := by
  have hsum : Summable (fun k : ℤ × ℤ =>
      (schwingerHodgeVarRect L₁ L₂ e k : ℝ) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) :=
    (summable_schwingerHodgeVarRect hL₁ hL₂ e).of_norm_bounded fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (Real.abs_cos_le_one _)
  exact (hsum.hasSum.comp tendsto_box2D_atTop).const_mul (1 / (L₁ * L₂))

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
