/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.Anomaly
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetMaxwell

/-!
# Full `T²` `U(1)` Gauge-Field Space: Fourier Hodge Decomposition, Topological Flux Sectors & Flat Holonomies

Formalizes the exact Fourier-mode Hodge decomposition on `T²` together with `U(1)` connections
parameterized in Hodge-flux form on the unit two-torus `T² = [0, 1]²`:
`A_μ(x) = A_flux,μ(Q; x) + h_μ + ∂_μ χ(x) + ε_{μν} ∂_ν φ(x)`, where:
- `Q ∈ ℤ` is the quantized topological Chern / magnetic flux number (`(e / (2π)) ∫_{T²} F_{01} = Q`),
- `h = (h₀, h₁) ∈ ℝ²` is the constant flat-connection harmonic mode (modulo large gauge
  transformations `h_μ ↦ h_μ + (2π / e) n_μ`), and
- `(χ, φ)` are the periodic pure-gauge and non-constant transverse Hodge scalar potentials.

Main results:
1. **Exact Fourier-Mode Hodge Decomposition (`fourier_hodge_decomposition_unique`):** proves that
   EVERY Fourier 1-form `Â_μ(m)` (`m ∈ ℤ²`) on `T²` decomposes uniquely into a constant harmonic
   mode `h_μ = Â_μ(0)` plus `hodgeFourierGauge χ̂ φ̂` with zero-mean longitudinal and transverse
   potentials `(χ̂, φ̂)`, preserving the reality condition `conj(Â_μ(m)) = Â_μ(-m)`.
2. **Constant-curvature flux connection (`fluxGaugeField`, `fieldStrength2D_fluxGaugeField`,
   `fieldStrength2D_fullHodgeGaugeField`):** proves exact curvature `F_{01} = 2π Q / e - Δφ` for
   connections parameterized in Hodge-flux form, independent of flat holonomy `h` and pure gauge `χ`.
3. **Flux quantization from single-valued `U(1)` transition cocycles
   (`fluxTransitionCocycle_singleValued_iff`, `fullHodge_topological_charge_quantized`):** proves
   that the bundle transition function `g(x₁) = exp(2π i q x₁)` is periodic on `S¹` if and only if
   `q ∈ ℤ`, and evaluates the quantized topological charge `(e / (2π)) ∫_{T²} F_{01} = Q`.
4. **Orthogonal Maxwell action decomposition (`maxwellAction_orthogonal_decomp`,
   `maxwellActionFullCutoff`):** proves that constant flux and zero-mean oscillating curvature
   fluctuations are `L²(T²)`-orthogonal, giving `S_Maxwell = 2π² Q² / e² + (1/2) ∫ δF²`,
   independent of flat holonomies `h` and pure gauge `χ`, and strictly increasing in `|Q|`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open MeasureTheory
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Exact Fourier-Mode Hodge Decomposition on `T²` -/

/-- **Exact Unique Fourier-Mode Hodge Decomposition on `T²`:**
every Fourier 1-form `Ahat : Fin 2 → (ℤ × ℤ) → ℂ` on `T²` decomposes uniquely into a constant
harmonic flat-connection mode `h_μ = Ahat μ (0, 0)` plus `hodgeFourierGauge χhat φhat` with
zero-mean longitudinal (`χhat`) and transverse (`φhat`) potentials. Moreover, if `Ahat` is real
(`conj(Ahat μ m) = Ahat μ (-m)`), then `h`, `χhat`, and `φhat` are real. -/
theorem fourier_hodge_decomposition_unique (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) :
    ∃ (h : Fin 2 → ℂ) (χhat φhat : (ℤ × ℤ) → ℂ),
      χhat (0, 0) = 0 ∧ φhat (0, 0) = 0 ∧
      (∀ μ m, Ahat μ m = (if m = (0, 0) then h μ else 0) + hodgeFourierGauge χhat φhat μ m) ∧
      (∀ (h' : Fin 2 → ℂ) (χ' φ' : (ℤ × ℤ) → ℂ),
        χ' (0, 0) = 0 → φ' (0, 0) = 0 →
        (∀ μ m, Ahat μ m = (if m = (0, 0) then h' μ else 0) + hodgeFourierGauge χ' φ' μ m) →
        h' = h ∧ χ' = χhat ∧ φ' = φhat) ∧
      ((∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) →
        (∀ μ, conj (h μ) = h μ) ∧
        (∀ m, conj (χhat m) = χhat (-m)) ∧
        (∀ m, conj (φhat m) = φhat (-m))) := by
  let h : Fin 2 → ℂ := fun μ => Ahat μ (0, 0)
  let denom : (ℤ × ℤ) → ℂ := fun m =>
    Complex.I * (2 * Real.pi : ℂ) * (((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 : ℝ) : ℂ)
  let χhat : (ℤ × ℤ) → ℂ := fun m =>
    if m = (0, 0) then 0 else ((m.1 : ℂ) * Ahat 0 m + (m.2 : ℂ) * Ahat 1 m) / denom m
  let φhat : (ℤ × ℤ) → ℂ := fun m =>
    if m = (0, 0) then 0 else ((m.2 : ℂ) * Ahat 0 m - (m.1 : ℂ) * Ahat 1 m) / denom m
  have hsq_ne : ∀ {m : ℤ × ℤ}, m ≠ (0, 0) → ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2) ≠ 0 := fun {m} hm => by
    have hsq_pos : (0 : ℝ) < (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := by
      have hne : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hm (Prod.ext hc.1 hc.2)
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h1)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h2))
    have h := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    simpa using h
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdecomp : ∀ μ m, Ahat μ m = (if m = (0, 0) then h μ else 0) + hodgeFourierGauge χhat φhat μ m := by
    intro μ m
    by_cases hm : m = (0, 0)
    · subst hm; fin_cases μ <;> simp [h, hodgeFourierGauge]
    · have hs := hsq_ne hm
      fin_cases μ <;>
        simp only [hm, ↓reduceIte, zero_add, hodgeFourierGauge, χhat, φhat, denom] <;>
        push_cast <;> field_simp [hs, Complex.I_ne_zero, hpi_ne] <;> ring
  refine ⟨h, χhat, φhat, if_pos rfl, if_pos rfl, hdecomp, ?_, ?_⟩
  · intro h' χ' φ' hχ0 hφ0 heq
    have hh : h' = h := funext fun μ => by
      have h0 := heq μ (0, 0)
      fin_cases μ <;> simpa [h, hodgeFourierGauge] using h0.symm
    have hχ : χ' = χhat := funext fun m => by
      by_cases hm : m = (0, 0)
      · subst hm; rw [hχ0]; simp [χhat]
      · have hs := hsq_ne hm
        have h0 := heq 0 m; have h1 := heq 1 m
        simp only [hm, ↓reduceIte, zero_add, hodgeFourierGauge] at h0 h1
        simp only [χhat, hm, ↓reduceIte]
        rw [h0, h1]; dsimp [denom]; push_cast; field_simp [hs, Complex.I_ne_zero, hpi_ne]; ring
    have hφ : φ' = φhat := funext fun m => by
      by_cases hm : m = (0, 0)
      · subst hm; rw [hφ0]; simp [φhat]
      · have hs := hsq_ne hm
        have h0 := heq 0 m; have h1 := heq 1 m
        simp only [hm, ↓reduceIte, zero_add, hodgeFourierGauge] at h0 h1
        simp only [φhat, hm, ↓reduceIte]
        rw [h0, h1]; dsimp [denom]; push_cast; field_simp [hs, Complex.I_ne_zero, hpi_ne]; ring
    exact ⟨hh, hχ, hφ⟩
  · intro hreal
    refine ⟨fun μ => by simpa [h] using hreal μ (0, 0), fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = (0, 0)
      · subst hm; simp [χhat]
      · have hnm : -m ≠ (0, 0) := fun hc => hm (neg_eq_zero.mp hc)
        simp only [χhat, hm, hnm, ↓reduceIte, denom, map_div₀, map_add, map_mul, map_ofNat,
          Complex.conj_I, Complex.conj_ofReal, map_intCast, hreal, Prod.fst_neg,
          Prod.snd_neg, Int.cast_neg, neg_sq]
        ring
    · by_cases hm : m = (0, 0)
      · subst hm; simp [φhat]
      · have hnm : -m ≠ (0, 0) := fun hc => hm (neg_eq_zero.mp hc)
        simp only [φhat, hm, hnm, ↓reduceIte, denom, map_div₀, map_sub, map_mul, map_ofNat,
          Complex.conj_I, Complex.conj_ofReal, map_intCast, hreal, Prod.fst_neg,
          Prod.snd_neg, Int.cast_neg, neg_sq]
        ring

/-! ### 2. Hodge-Flux Parameterization of `U(1)` Connections on `T²` -/

/-- Constant-curvature Landau-gauge flux potential on `T² = [0, 1]²` carrying topological flux `Q ∈ ℤ`:
`A_flux,0(x) = 0`, `A_flux,1(x) = (2π Q / e) x₀`. -/
def fluxGaugeField (e : ℝ) (Q : ℤ) : Fin 2 → (Fin 2 → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => (2 * Real.pi * (Q : ℝ) / e) * x 0

/-- Full Hodge decomposition of a `U(1)` connection on `T²`:
`A_μ(x) = A_flux,μ(Q; x) + h_μ + ∂_μ χ(x) + ∑_ν ε_{μν} ∂_ν φ(x)`. -/
def fullHodgeGaugeField (e : ℝ) (Q : ℤ) (h : Fin 2 → ℝ)
    (χ φ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  fluxGaugeField e Q μ x + h μ + hodgeGaugeField χ φ μ x

/-- Normalized holonomy coordinates `a_μ = e h_μ / (2π) ∈ ℝ` (periodic modulo `ℤ²`). -/
def holonomyCoords (e : ℝ) (h : Fin 2 → ℝ) : ℝ × ℝ :=
  (e * h 0 / (2 * Real.pi), e * h 1 / (2 * Real.pi))

/-- Large gauge transformation shifting the constant flat connection `h` by `(2π / e) n`. -/
def largeGaugeShift (e : ℝ) (n : ℤ × ℤ) (h : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => h 0 + (2 * Real.pi / e) * (n.1 : ℝ)
  | 1 => h 1 + (2 * Real.pi / e) * (n.2 : ℝ)

theorem holonomyCoords_largeGaugeShift {e : ℝ} (he : e ≠ 0) (n : ℤ × ℤ) (h : Fin 2 → ℝ) :
    holonomyCoords e (largeGaugeShift e n h) =
      ((holonomyCoords e h).1 + (n.1 : ℝ), (holonomyCoords e h).2 + (n.2 : ℝ)) := by
  unfold holonomyCoords largeGaugeShift
  ext <;> field_simp [he, Real.pi_ne_zero]

private lemma pderiv2D_fluxGaugeField_one (e : ℝ) (Q : ℤ) (x : Fin 2 → ℝ) :
    pderiv2D 0 (fluxGaugeField e Q 1) x = 2 * Real.pi * (Q : ℝ) / e := by
  have hproj : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hd : HasFDerivAt (fluxGaugeField e Q 1)
      ((2 * Real.pi * (Q : ℝ) / e) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    hproj.const_mul (2 * Real.pi * (Q : ℝ) / e)
  unfold pderiv2D
  rw [hd.fderiv]
  simp [eBasis2D]

private lemma pderiv2D_fluxGaugeField_zero (e : ℝ) (Q : ℤ) (x : Fin 2 → ℝ) :
    pderiv2D 1 (fluxGaugeField e Q 0) x = 0 := by
  have hd : HasFDerivAt (fluxGaugeField e Q 0) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const (0 : ℝ) x
  unfold pderiv2D
  rw [hd.fderiv]; simp

/-- Constant curvature of `fluxGaugeField e Q`: `F_{01} = 2π Q / e` everywhere on `ℝ²`. -/
theorem fieldStrength2D_fluxGaugeField (e : ℝ) (Q : ℤ) (x : Fin 2 → ℝ) :
    fieldStrength2D (fluxGaugeField e Q) x = 2 * Real.pi * (Q : ℝ) / e := by
  unfold fieldStrength2D
  rw [pderiv2D_fluxGaugeField_one, pderiv2D_fluxGaugeField_zero, sub_zero]

/-- **Exact Curvature of the Full `T²` Hodge Decomposition:**
for `C²` potentials `χ, φ`, the field strength `F_{01}` of `fullHodgeGaugeField e Q h χ φ`
equals `2π Q / e - Δφ`, independently of both the flat connection `h` and the pure gauge `χ`. -/
theorem fieldStrength2D_fullHodgeGaugeField (e : ℝ) (Q : ℤ) (h : Fin 2 → ℝ)
    {χ φ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hχ : ContDiffAt ℝ 2 χ x) (hφ : ContDiffAt ℝ 2 φ x) :
    fieldStrength2D (fullHodgeGaugeField e Q h χ φ) x =
      2 * Real.pi * (Q : ℝ) / e - laplacian2D φ x := by
  have hd_hodge : ∀ μ : Fin 2, DifferentiableAt ℝ (hodgeGaugeField χ φ μ) x := fun μ => by
    have hd_pd : ∀ {f : (Fin 2 → ℝ) → ℝ}, ContDiffAt ℝ 2 f x → ∀ ν : Fin 2,
        DifferentiableAt ℝ (pderiv2D ν f) x := fun hf ν =>
      ((ContinuousLinearMap.apply ℝ ℝ (eBasis2D ν)).differentiableAt).comp x
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hfun : hodgeGaugeField χ φ μ = fun y =>
        pderiv2D μ χ y + (eps2DR μ 0 * pderiv2D 0 φ y + eps2DR μ 1 * pderiv2D 1 φ y) := by
      funext y; simp [hodgeGaugeField, Fin.sum_univ_two]
    rw [hfun]
    exact (hd_pd hχ μ).add (((hd_pd hφ 0).const_mul _).add ((hd_pd hφ 1).const_mul _))
  have hd_flux0 : DifferentiableAt ℝ (fluxGaugeField e Q 0) x := differentiableAt_const (0 : ℝ)
  have hd_flux1 : DifferentiableAt ℝ (fluxGaugeField e Q 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt).const_mul _
  have h1 : pderiv2D 0 (fullHodgeGaugeField e Q h χ φ 1) x =
      pderiv2D 0 (fluxGaugeField e Q 1) x + pderiv2D 0 (hodgeGaugeField χ φ 1) x := by
    unfold pderiv2D fullHodgeGaugeField
    rw [fderiv_fun_add (hd_flux1.fun_add (differentiableAt_const (h 1))) (hd_hodge 1),
      fderiv_add_const]
    rfl
  have h0 : pderiv2D 1 (fullHodgeGaugeField e Q h χ φ 0) x =
      pderiv2D 1 (fluxGaugeField e Q 0) x + pderiv2D 1 (hodgeGaugeField χ φ 0) x := by
    unfold pderiv2D fullHodgeGaugeField
    rw [fderiv_fun_add (hd_flux0.fun_add (differentiableAt_const (h 0))) (hd_hodge 0),
      fderiv_add_const]
    rfl
  unfold fieldStrength2D
  rw [h1, h0, pderiv2D_fluxGaugeField_one, pderiv2D_fluxGaugeField_zero, zero_add]
  have hfs := fieldStrength2D_hodgeGaugeField hχ hφ
  unfold fieldStrength2D at hfs
  linarith

/-! ### 2. `U(1)` Bundle Cocycle Flux Quantization on `T²` -/

/-- `U(1)` bundle transition function `g_q(x₁) = exp(2π i q x₁)` patching `x₀ = 0` to `x₀ = 1`
for constant curvature `F_{01} = 2π q / e`. -/
def fluxTransitionCocycle (q x₁ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (x₁ : ℂ))

/-- Under `x₀ ↦ x₀ + 1`, the Landau-gauge flux potential shifts by the pure gauge gradient
`∂₁ (2π Q x₁ / e) = 2π Q / e`. -/
theorem fluxGaugeField_cocycle_shift (e : ℝ) (Q : ℤ) (x : Fin 2 → ℝ) :
    fluxGaugeField e Q 0 (x + eBasis2D 0) = fluxGaugeField e Q 0 x ∧
    fluxGaugeField e Q 1 (x + eBasis2D 0) - fluxGaugeField e Q 1 x = 2 * Real.pi * (Q : ℝ) / e := by
  refine ⟨rfl, ?_⟩
  simp only [fluxGaugeField, Pi.add_apply, eBasis2D, Pi.single_eq_same]
  ring

/-- **Exact `U(1)` Bundle Flux Quantization Theorem on `T²`:**
the transition cocycle `g_q(x₁) = exp(2π i q x₁)` is single-valued on `S¹` (`g_q(x₁ + 1) = g_q(x₁)`
for all `x₁ ∈ ℝ`) **if and only if** the total magnetic flux `q` is an integer `Q ∈ ℤ`. -/
theorem fluxTransitionCocycle_singleValued_iff (q : ℝ) :
    (∀ x₁ : ℝ, fluxTransitionCocycle q (x₁ + 1) = fluxTransitionCocycle q x₁) ↔
      ∃ Q : ℤ, q = (Q : ℝ) := by
  have hmul : ∀ x₁ : ℝ, fluxTransitionCocycle q (x₁ + 1) =
      fluxTransitionCocycle q x₁ * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) := fun x₁ => by
    unfold fluxTransitionCocycle
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · intro hper
    have h0 := hper 0
    rw [hmul 0] at h0
    have hne : fluxTransitionCocycle q 0 ≠ 0 := Complex.exp_ne_zero _
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 :=
      mul_left_cancel₀ hne (by simpa [mul_one] using h0)
    rw [Complex.exp_eq_one_iff] at hexp1
    rcases hexp1 with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hQ' : (q : ℂ) * (2 * Real.pi * Complex.I) = (Q : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hQ
    have hcq : (q : ℂ) = (Q : ℂ) := mul_right_cancel₀ h2piI hQ'
    exact_mod_cast hcq
  · rintro ⟨Q, rfl⟩ x₁
    rw [hmul x₁]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((Q : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨Q, by push_cast; ring⟩
    rw [hexp1, mul_one]

/-- Exact quantized topological charge on the unit torus `[0, 1]²` for constant flux `Q ∈ ℤ`
plus any zero-mean periodic curvature fluctuation `δF`. -/
theorem fullHodge_topological_charge_quantized {e : ℝ} (he : e ≠ 0) (Q : ℤ)
    (δF : ℝ → ℝ → ℝ)
    (hδF_int : ∀ x₀, IntervalIntegrable (δF x₀) volume 0 1)
    (hδF_outer : IntervalIntegrable (fun x₀ => ∫ x₁ in (0 : ℝ)..1, δF x₀ x₁) volume 0 1)
    (hδF_zero : ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, δF x₀ x₁ = 0) :
    (e / (2 * Real.pi)) *
      ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        (2 * Real.pi * (Q : ℝ) / e + δF x₀ x₁) = (Q : ℝ) := by
  have h := torus_chiral_anomaly_quantized one_ne_zero one_ne_zero he Q δF hδF_int hδF_outer hδF_zero
  simpa [mul_one] using h

/-! ### 3. Orthogonal Euclidean Maxwell Action Decomposition on `T²` -/

/-- Exact classical Euclidean Maxwell instanton / flux action `(1/2) ∫_{T²} (2π Q / e)² = 2π² Q² / e²`. -/
def fluxMaxwellAction (e : ℝ) (Q : ℤ) : ℝ :=
  2 * Real.pi ^ 2 * (Q : ℝ) ^ 2 / e ^ 2

/-- Full finite-mode Euclidean Maxwell action `S_Maxwell(Q, h, ω)` on `T²` (independent of flat
holonomies `h` and pure gauge `χ`, and equal to `fluxMaxwellAction e Q + (1/2) ∑ λ_k² ω_k²`). -/
def maxwellActionFullCutoff (e : ℝ) (Q : ℤ) (N : ℕ) (ω : GFFSample) : ℝ :=
  fluxMaxwellAction e Q + (1 / 2) * ∑ k ∈ box2D N, (lapEig k) ^ 2 * (ω k) ^ 2

theorem fluxMaxwellAction_nonneg (e : ℝ) (Q : ℤ) : 0 ≤ fluxMaxwellAction e Q := by
  unfold fluxMaxwellAction; positivity

theorem fluxMaxwellAction_zero (e : ℝ) : fluxMaxwellAction e 0 = 0 := by
  simp [fluxMaxwellAction]

theorem fluxMaxwellAction_pos {e : ℝ} (he : e ≠ 0) {Q : ℤ} (hQ : Q ≠ 0) :
    0 < fluxMaxwellAction e Q := by
  unfold fluxMaxwellAction
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hQ)
  positivity

theorem fluxMaxwellAction_strictMono_abs {e : ℝ} (he : e ≠ 0) {Q₁ Q₂ : ℤ}
    (hlt : |Q₁| < |Q₂|) :
    fluxMaxwellAction e Q₁ < fluxMaxwellAction e Q₂ := by
  unfold fluxMaxwellAction
  have h1 : (|Q₁| : ℝ) < (|Q₂| : ℝ) := by exact_mod_cast hlt
  have h2 : ((Q₁ : ℝ) ^ 2) < ((Q₂ : ℝ) ^ 2) := by
    have hnn : (0 : ℝ) ≤ (|Q₁| : ℝ) := by positivity
    have hsq : (|Q₁| : ℝ) ^ 2 < (|Q₂| : ℝ) ^ 2 := by nlinarith
    simpa only [Int.cast_abs, sq_abs] using hsq
  have hc : 0 < 2 * Real.pi ^ 2 / e ^ 2 := by positivity
  calc 2 * Real.pi ^ 2 * (Q₁ : ℝ) ^ 2 / e ^ 2
      = (2 * Real.pi ^ 2 / e ^ 2) * (Q₁ : ℝ) ^ 2 := by ring
    _ < (2 * Real.pi ^ 2 / e ^ 2) * (Q₂ : ℝ) ^ 2 := mul_lt_mul_of_pos_left h2 hc
    _ = 2 * Real.pi ^ 2 * (Q₂ : ℝ) ^ 2 / e ^ 2 := by ring

/-- **Exact `L²(T²)` Orthogonality of Flux and Oscillating Curvature in the Maxwell Action:**
for constant flux curvature `F₀ = 2π Q / e` plus any zero-mean oscillating curvature `δF`,
`(1/2) ∫_{T²} (F₀ + δF)² = 2π² Q² / e² + (1/2) ∫_{T²} (δF)²`. -/
theorem maxwellAction_orthogonal_decomp (e : ℝ) (Q : ℤ) (δF : ℝ → ℝ → ℝ)
    (hδF_int : ∀ x₀, IntervalIntegrable (δF x₀) volume 0 1)
    (hδF_sq_int : ∀ x₀, IntervalIntegrable (fun x₁ => (δF x₀ x₁) ^ 2) volume 0 1)
    (hδF_outer : IntervalIntegrable (fun x₀ => ∫ x₁ in (0 : ℝ)..1, δF x₀ x₁) volume 0 1)
    (hδF_sq_outer : IntervalIntegrable (fun x₀ => ∫ x₁ in (0 : ℝ)..1, (δF x₀ x₁) ^ 2) volume 0 1)
    (hδF_zero : ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, δF x₀ x₁ = 0) :
    (1 / 2) * ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, (2 * Real.pi * (Q : ℝ) / e + δF x₀ x₁) ^ 2 =
      fluxMaxwellAction e Q +
        (1 / 2) * ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, (δF x₀ x₁) ^ 2 := by
  set F₀ : ℝ := 2 * Real.pi * (Q : ℝ) / e
  have hinner : ∀ x₀, ∫ x₁ in (0 : ℝ)..1, (F₀ + δF x₀ x₁) ^ 2 =
      F₀ ^ 2 + 2 * F₀ * (∫ x₁ in (0 : ℝ)..1, δF x₀ x₁) + ∫ x₁ in (0 : ℝ)..1, (δF x₀ x₁) ^ 2 := by
    intro x₀
    have hexp : (fun x₁ => (F₀ + δF x₀ x₁) ^ 2) =
        fun x₁ => (F₀ ^ 2 + 2 * F₀ * δF x₀ x₁) + (δF x₀ x₁) ^ 2 := funext fun _ => by ring
    rw [hexp, intervalIntegral.integral_add
        (intervalIntegrable_const.add ((hδF_int x₀).const_mul (2 * F₀))) (hδF_sq_int x₀),
      intervalIntegral.integral_add intervalIntegrable_const ((hδF_int x₀).const_mul (2 * F₀)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add (hδF_outer.const_mul (2 * F₀))) hδF_sq_outer,
    intervalIntegral.integral_add intervalIntegrable_const (hδF_outer.const_mul (2 * F₀)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hδF_zero]
  simp only [sub_zero, one_smul, mul_zero, add_zero, F₀, fluxMaxwellAction]
  ring

/-- Concrete non-vacuity sanity check at `e = 1, Q = 1`: verifies constant flux curvature `2π`,
single-valued transition cocycle at `Q = 1` vs non-single-valued at `q = 1/2`, and strictly
positive instanton Maxwell action `2π²`. -/
theorem hodgeFluxSpace_nonvacuity_check :
    fieldStrength2D (fluxGaugeField 1 1) (fun _ => 0) = 2 * Real.pi ∧
    (∀ x₁ : ℝ, fluxTransitionCocycle 1 (x₁ + 1) = fluxTransitionCocycle 1 x₁) ∧
    (¬ ∀ x₁ : ℝ, fluxTransitionCocycle (1 / 2) (x₁ + 1) = fluxTransitionCocycle (1 / 2) x₁) ∧
    fluxMaxwellAction 1 1 = 2 * Real.pi ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fieldStrength2D_fluxGaugeField]; norm_num
  · exact (fluxTransitionCocycle_singleValued_iff 1).mpr ⟨1, by norm_num⟩
  · intro h
    obtain ⟨Q, hQ⟩ := (fluxTransitionCocycle_singleValued_iff (1 / 2)).mp h
    have h2 : (1 : ℝ) = 2 * (Q : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * Q := by exact_mod_cast h2
    omega
  · unfold fluxMaxwellAction; norm_num

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
