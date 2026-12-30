/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.Anomaly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Twisted 2D Euclidean Dirac Spectrum on `T²(L₁, L₂)` & Large-Gauge Intertwining

Constructs the `L²([0, L₁] × [0, L₂])`-orthonormal discrete Fourier chiral spinor basis for the
2D Euclidean Dirac operator `D_a = diracOp2E e (constFlatConn a)` coupled to a constant flat `U(1)`
connection `a = (a₁, a₂)` on the rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`) with spin structure
`ν = (ν₁, ν₂)`:

1. **Orthonormal Basis & Exact Eigenvalues (`torusChiralSpinor_orthonormal`,
   `diracOp2E_torusChiralSpinor`):** proves exact `L²(T²(L₁, L₂))` orthonormality and the chiral
   off-diagonal action `D_a e_{m, n, +} = (-i λ_{m, n}(a)) e_{m, n, -}`,
   `D_a e_{m, n, -} = (-i conj(λ_{m, n}(a))) e_{m, n, +}` with
   `λ_{m, n}(a) = (2π / L₁)(m + ν₁ + α₁) + i (2π / L₂)(n + ν₂ + α₂)`.
2. **Large-Gauge Periodicity & Unitary Intertwining (`holonomyPhase_largeGaugeShiftRect`,
   `diracEigRect_largeGaugeShift`, `diracOp2E_largeGauge_intertwine`):** proves that shifting
   `a₁ ↦ a₁ + 2π p / (e L₁)`, `a₂ ↦ a₂ + 2π q / (e L₂)` is unitarily implemented by
   `U_{p, q}(x) = exp(2π i (p x₀ / L₁ + q x₁ / L₂))` and shifts `(m, n) ↦ (m + p, n + q)`.
3. **Exact Zero-Mode Criterion (`diracEigRect_zero_iff`):** proves
   `(∃ m n : ℤ, λ_{m, n}(a) = 0) ↔ (ν₁ + α₁, ν₂ + α₂) ∈ ℤ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real BigOperators ComplexConjugate
open MeasureTheory
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-- Constant flat `U(1)` gauge connection `A_μ(x) = a_μ` on `T²(L₁, L₂)`. -/
def constFlatConn (a : Fin 2 → ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun μ _ => a μ

/-- Dimensionless holonomy phases `(α₁, α₂) = (e L₁ a₁ / (2π), e L₂ a₂ / (2π))`. -/
def holonomyPhase (L₁ L₂ e : ℝ) (a : Fin 2 → ℝ) : ℝ × ℝ :=
  (e * L₁ * a 0 / (2 * Real.pi), e * L₂ * a 1 / (2 * Real.pi))

/-- Large gauge shift `a₁ ↦ a₁ + 2π p / (e L₁)`, `a₂ ↦ a₂ + 2π q / (e L₂)` on `T²(L₁, L₂)`. -/
def largeGaugeShiftRect (L₁ L₂ e : ℝ) (p q : ℤ) (a : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => a 0 + 2 * Real.pi * (p : ℝ) / (e * L₁)
  | 1 => a 1 + 2 * Real.pi * (q : ℝ) / (e * L₂)

/-- Large gauge unitary phase `U_{p, q}(x) = exp(2π i (p x₀ / L₁ + q x₁ / L₂))` on `T²(L₁, L₂)`. -/
def largeGaugePhaseRect (L₁ L₂ : ℝ) (p q : ℤ) (x : Fin 2 → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((((p : ℝ) * x 0 / L₁ + (q : ℝ) * x 1 / L₂ : ℝ)) : ℂ))

/-- Exact chiral Dirac eigenvalue `λ_{m, n}(ν, α) = (2π/L₁)(m + ν₁ + α₁) + i (2π/L₂)(n + ν₂ + α₂)`. -/
def diracEigRect (L₁ L₂ : ℝ) (ν α : ℝ × ℝ) (m n : ℤ) : ℂ :=
  (((2 * Real.pi / L₁) * ((m : ℝ) + ν.1 + α.1) : ℝ) : ℂ) +
    Complex.I * (((2 * Real.pi / L₂) * ((n : ℝ) + ν.2 + α.2) : ℝ) : ℂ)

/-- `L²([0, L₁] × [0, L₂])`-normalized twisted scalar Fourier mode with spin structure `ν`. -/
def torusFourierMode (L₁ L₂ : ℝ) (ν : ℝ × ℝ) (m n : ℤ) (x : Fin 2 → ℝ) : ℂ :=
  ((1 / Real.sqrt (L₁ * L₂) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((((m : ℝ) + ν.1) * x 0 / L₁ + ((n : ℝ) + ν.2) * x 1 / L₂ : ℝ)) : ℂ))

/-- Discrete Fourier chiral basis spinors `e_{m, n, σ}` (`σ : Fin 2`) on `T²(L₁, L₂)`. -/
def torusChiralSpinor (L₁ L₂ : ℝ) (ν : ℝ × ℝ) (m n : ℤ) (σ : Fin 2) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  fun i => if i = σ then torusFourierMode L₁ L₂ ν m n x else 0

/-- Exact holonomy shift under a large gauge transformation: `α(a') = (α₁ + p, α₂ + q)`. -/
theorem holonomyPhase_largeGaugeShiftRect {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (p q : ℤ) (a : Fin 2 → ℝ) :
    holonomyPhase L₁ L₂ e (largeGaugeShiftRect L₁ L₂ e p q a) =
      ((holonomyPhase L₁ L₂ e a).1 + (p : ℝ), (holonomyPhase L₁ L₂ e a).2 + (q : ℝ)) := by
  unfold holonomyPhase largeGaugeShiftRect
  ext <;> field_simp [he, hL₁.ne', hL₂.ne', Real.pi_ne_zero]

/-- Exact spectral shift under a large gauge transformation: `λ_{m, n}(a') = λ_{m+p, n+q}(a)`. -/
theorem diracEigRect_largeGaugeShift {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (ν : ℝ × ℝ) (p q : ℤ) (a : Fin 2 → ℝ) (m n : ℤ) :
    diracEigRect L₁ L₂ ν (holonomyPhase L₁ L₂ e (largeGaugeShiftRect L₁ L₂ e p q a)) m n =
      diracEigRect L₁ L₂ ν (holonomyPhase L₁ L₂ e a) (m + p) (n + q) := by
  rw [holonomyPhase_largeGaugeShiftRect hL₁ hL₂ he]
  unfold diracEigRect; push_cast; ring

/-- Exact Fourier orthogonality integral on `[0, L]`: `∫₀^L exp(2π i k (t + c) / L) dt = L δ_{k, 0}`. -/
lemma intervalIntegral_cexp_two_pi_I_int {L : ℝ} (hL : 0 < L) (k : ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (t + c) / L : ℝ) : ℂ)) =
      if k = 0 then (L : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · set ω : ℂ := 2 * Real.pi * Complex.I * ((k : ℂ) / (L : ℂ))
    have hω : ω ≠ 0 := by
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      simp [ω, Real.pi_ne_zero, Complex.I_ne_zero, hkC, hLC]
    let F : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (t + c) / L : ℝ) : ℂ)) / ω
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt F (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (t + c) / L : ℝ) : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * (s + c) / L) ((k : ℝ) / L) t := by
        have := (((hasDerivAt_id t).add_const c).const_mul (k : ℝ)).div_const L
        simpa using this
      have h2 : HasDerivAt (fun s : ℝ => (((k : ℝ) * (s + c) / L : ℝ) : ℂ)) (((k : ℝ) / L : ℝ) : ℂ) t :=
        h1.ofReal_comp
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * (((k : ℝ) * (s + c) / L : ℝ) : ℂ)) ω t := by
        have hmul := h2.const_mul (2 * Real.pi * Complex.I)
        have hωeq : 2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) = ω := by
          dsimp [ω]; push_cast; ring
        rwa [hωeq] at hmul
      have h3 := (hlin.cexp).div_const ω
      have h3eq : Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (t + c) / L : ℝ) : ℂ)) * ω / ω =
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (t + c) / L : ℝ) : ℂ)) :=
        mul_div_cancel_right₀ _ hω
      rwa [h3eq] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (t + c) / L : ℝ) : ℂ))) volume 0 L :=
      (by fun_prop : Continuous _).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have heq : F L = F 0 := by
      dsimp [F]; congr 1
      have ha : 2 * Real.pi * Complex.I * (((k : ℝ) * (L + c) / L : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (((k : ℝ) * (0 + c) / L : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
        push_cast; field_simp [hLC]; ring
      rw [ha, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [heq, sub_self]

/-- **Exact `L²([0, L₁] × [0, L₂])` Orthonormality of the Discrete Fourier Chiral Spinor Basis.** -/
theorem torusChiralSpinor_orthonormal {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) (m n m' n' : ℤ) (σ σ' : Fin 2) :
    (∫ x₀ in (0 : ℝ)..L₁, ∫ x₁ in (0 : ℝ)..L₂,
      ∑ i : Fin 2, conj (torusChiralSpinor L₁ L₂ ν m n σ ![x₀, x₁] i) *
        torusChiralSpinor L₁ L₂ ν m' n' σ' ![x₀, x₁] i) =
      if m = m' ∧ n = n' ∧ σ = σ' then 1 else 0 := by
  by_cases hσ : σ = σ'
  · subst hσ
    have hsum : ∀ x₀ x₁ : ℝ,
        (∑ i : Fin 2, conj (torusChiralSpinor L₁ L₂ ν m n σ ![x₀, x₁] i) *
          torusChiralSpinor L₁ L₂ ν m' n' σ ![x₀, x₁] i) =
        ((1 / (L₁ * L₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - m' : ℤ) : ℝ) * (x₀ + 0) / L₁ : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((n - n' : ℤ) : ℝ) * (x₁ + 0) / L₂ : ℝ) : ℂ)) := fun x₀ x₁ => by
      rw [Finset.sum_eq_single σ (fun i _ hi => by simp [torusChiralSpinor, hi]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [torusChiralSpinor, ↓reduceIte, torusFourierMode, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
        Complex.conj_I, map_ofNat]
      have hsq : ((1 / Real.sqrt (L₁ * L₂) : ℝ) : ℂ) * ((1 / Real.sqrt (L₁ * L₂) : ℝ) : ℂ) =
          ((1 / (L₁ * L₂) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
      have hexp : Complex.exp (-2 * (Real.pi : ℂ) * (-Complex.I) *
            (((((m : ℝ) + ν.1) * x₀ / L₁ + ((n : ℝ) + ν.2) * x₁ / L₂ : ℝ)) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((((m' : ℝ) + ν.1) * x₀ / L₁ + ((n' : ℝ) + ν.2) * x₁ / L₂ : ℝ)) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((((m - m' : ℤ) : ℝ) * (x₀ + 0) / L₁ : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((n - n' : ℤ) : ℝ) * (x₁ + 0) / L₂ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      set c₀ : ℂ := ((1 / Real.sqrt (L₁ * L₂) : ℝ) : ℂ)
      set e₁ : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * (-Complex.I) *
            (((((m : ℝ) + ν.1) * x₀ / L₁ + ((n : ℝ) + ν.2) * x₁ / L₂ : ℝ)) : ℂ))
      set e₂ : ℂ := Complex.exp (-2 * Real.pi * Complex.I *
            (((((m' : ℝ) + ν.1) * x₀ / L₁ + ((n' : ℝ) + ν.2) * x₁ / L₂ : ℝ)) : ℂ))
      calc c₀ * e₁ * (c₀ * e₂) = (c₀ * c₀) * (e₁ * e₂) := by ring
        _ = _ := by rw [hsq, hexp]; ring
    simp_rw [hsum, intervalIntegral.integral_const_mul, intervalIntegral_cexp_two_pi_I_int hL₂ (n - n') 0,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral_cexp_two_pi_I_int hL₁ (m - m') 0]
    by_cases hm : m = m'
    · by_cases hn : n = n'
      · subst hm; subst hn
        simp only [sub_self, ↓reduceIte, and_self]
        have hL1 : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁.ne'
        have hL2 : (L₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₂.ne'
        push_cast; field_simp [hL1, hL2]
      · have hne : n - n' ≠ 0 := sub_ne_zero.mpr hn
        simp [hn, hne]
    · have hne : m - m' ≠ 0 := sub_ne_zero.mpr hm
      simp [hm, hne]
  · have hzero : ∀ x₀ x₁ : ℝ,
        (∑ i : Fin 2, conj (torusChiralSpinor L₁ L₂ ν m n σ ![x₀, x₁] i) *
          torusChiralSpinor L₁ L₂ ν m' n' σ' ![x₀, x₁] i) = 0 := fun x₀ x₁ =>
      Finset.sum_eq_zero fun i _ => by
        by_cases hi : i = σ
        · subst hi; simp [torusChiralSpinor, hσ]
        · simp [torusChiralSpinor, hi]
    simp_rw [hzero, intervalIntegral.integral_zero]
    simp [hσ]

private lemma pderiv2D_torusFourierMode {L₁ L₂ : ℝ} (ν : ℝ × ℝ) (m n : ℤ) (x : Fin 2 → ℝ) :
    pderiv2D 0 (torusFourierMode L₁ L₂ ν m n) x =
      (-Complex.I * (((2 * Real.pi / L₁) * ((m : ℝ) + ν.1) : ℝ) : ℂ)) * torusFourierMode L₁ L₂ ν m n x ∧
    pderiv2D 1 (torusFourierMode L₁ L₂ ν m n) x =
      (-Complex.I * (((2 * Real.pi / L₂) * ((n : ℝ) + ν.2) : ℝ) : ℂ)) * torusFourierMode L₁ L₂ ν m n x := by
  have hproj0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hproj1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => ((m : ℝ) + ν.1) * y 0 / L₁)
      ((((m : ℝ) + ν.1) / L₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x := by
    have h := hproj0.const_mul (((m : ℝ) + ν.1) / L₁)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => ((n : ℝ) + ν.2) * y 1 / L₂)
      ((((n : ℝ) + ν.2) / L₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x := by
    have h := hproj1.const_mul (((n : ℝ) + ν.2) / L₂)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
  have harg : HasFDerivAt
      (fun y : Fin 2 → ℝ => -2 * Real.pi * Complex.I *
        (((((m : ℝ) + ν.1) * y 0 / L₁ + ((n : ℝ) + ν.2) * y 1 / L₂ : ℝ)) : ℂ))
      ((-2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp
        ((((m : ℝ) + ν.1) / L₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
         (((n : ℝ) + ν.2) / L₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (h0.add h1)).const_mul (-2 * Real.pi * Complex.I)
  have hfd : HasFDerivAt (torusFourierMode L₁ L₂ ν m n)
      (((1 / Real.sqrt (L₁ * L₂) : ℝ) : ℂ) •
        (Complex.exp (-2 * Real.pi * Complex.I *
          (((((m : ℝ) + ν.1) * x 0 / L₁ + ((n : ℝ) + ν.2) * x 1 / L₂ : ℝ)) : ℂ)) •
          ((-2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp
            ((((m : ℝ) + ν.1) / L₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
             (((n : ℝ) + ν.2) / L₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))))) x := by
    unfold torusFourierMode
    exact (harg.cexp).const_mul _
  constructor <;>
    · unfold pderiv2D; rw [hfd.fderiv]
      simp [torusFourierMode, eBasis2D]; ring

/-- **Exact Action of `diracOp2E` on the Twisted Fourier Chiral Basis of `T²(L₁, L₂)`:**
`D_a e_{m, n, +} = (-i λ_{m, n}(a)) e_{m, n, -}` and
`D_a e_{m, n, -} = (-i conj(λ_{m, n}(a))) e_{m, n, +}`. -/
theorem diracOp2E_torusChiralSpinor {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (a : Fin 2 → ℝ) (ν : ℝ × ℝ) (m n : ℤ) (x : Fin 2 → ℝ) :
    diracOp2E e (constFlatConn a) (torusChiralSpinor L₁ L₂ ν m n 0) x =
      (-Complex.I * diracEigRect L₁ L₂ ν (holonomyPhase L₁ L₂ e a) m n) •
        torusChiralSpinor L₁ L₂ ν m n 1 x ∧
    diracOp2E e (constFlatConn a) (torusChiralSpinor L₁ L₂ ν m n 1) x =
      (-Complex.I * conj (diracEigRect L₁ L₂ ν (holonomyPhase L₁ L₂ e a) m n)) •
        torusChiralSpinor L₁ L₂ ν m n 0 x := by
  have hpd := pderiv2D_torusFourierMode (L₁ := L₁) (L₂ := L₂) ν m n x
  have hdiff_mode : DifferentiableAt ℝ (torusFourierMode L₁ L₂ ν m n) x := by
    unfold torusFourierMode
    have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => ((m : ℝ) + ν.1) * y 0 / L₁) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt.const_mul
        (((m : ℝ) + ν.1) / L₁)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
          simp only [ContinuousLinearMap.proj_apply]; ring)
    have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => ((n : ℝ) + ν.2) * y 1 / L₂) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt.const_mul
        (((n : ℝ) + ν.2) / L₂)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
          simp only [ContinuousLinearMap.proj_apply]; ring)
    exact (Complex.differentiable_exp.differentiableAt.comp x
      ((Complex.ofRealCLM.differentiableAt.comp x (h0.add h1)).const_mul _)).const_mul _
  have hpd_spin : ∀ (σ : Fin 2) (μ : Fin 2) (i : Fin 2),
      pderiv2D μ (torusChiralSpinor L₁ L₂ ν m n σ) x i =
        if i = σ then pderiv2D μ (torusFourierMode L₁ L₂ ν m n) x else 0 := fun σ μ i => by
    have hdiff_s : DifferentiableAt ℝ (torusChiralSpinor L₁ L₂ ν m n σ) x := by
      rw [differentiableAt_pi]; intro j
      by_cases hj : j = σ
      · simpa [torusChiralSpinor, hj] using hdiff_mode
      · simp [torusChiralSpinor, hj, differentiableAt_const]
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp x
      hdiff_s.hasFDerivAt).fderiv
    have heq : pderiv2D μ (torusChiralSpinor L₁ L₂ ν m n σ) x i =
        pderiv2D μ (fun y => torusChiralSpinor L₁ L₂ ν m n σ y i) x := by
      unfold pderiv2D
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i)
        ((fderiv ℝ (torusChiralSpinor L₁ L₂ ν m n σ) x) (eBasis2D μ)) =
        (fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i) ∘
          torusChiralSpinor L₁ L₂ ν m n σ) x) (eBasis2D μ)
      rw [hcomp]; rfl
    rw [heq]
    by_cases hi : i = σ
    · simp [torusChiralSpinor, hi]
    · simp [torusChiralSpinor, hi, pderiv2D]
  have ha0 : (2 * Real.pi / L₁) * (e * L₁ * a 0 / (2 * Real.pi)) = e * a 0 := by
    field_simp [hL₁.ne', Real.pi_ne_zero]
  have ha1 : (2 * Real.pi / L₂) * (e * L₂ * a 1 / (2 * Real.pi)) = e * a 1 := by
    field_simp [hL₂.ne', Real.pi_ne_zero]
  constructor
  · ext i; fin_cases i
    · change diracOp2E e (constFlatConn a) (torusChiralSpinor L₁ L₂ ν m n 0) x 0 = _
      simp [diracOp2E, constFlatConn, γ2E, Fin.sum_univ_two, hpd_spin, torusChiralSpinor,
        Matrix.mulVec, dotProduct]
    · change diracOp2E e (constFlatConn a) (torusChiralSpinor L₁ L₂ ν m n 0) x 1 = _
      simp only [diracOp2E, constFlatConn, γ2E, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', hpd_spin, hpd.1, hpd.2,
        torusChiralSpinor, ↓reduceIte, one_ne_zero, mul_zero, sub_zero, add_zero,
        diracEigRect, holonomyPhase]
      have h1 : ((2 * Real.pi / L₁) * ((m : ℝ) + ν.1 + e * L₁ * a 0 / (2 * Real.pi))) =
          (2 * Real.pi / L₁) * ((m : ℝ) + ν.1) + e * a 0 := by linarith [ha0]
      have h2 : ((2 * Real.pi / L₂) * ((n : ℝ) + ν.2 + e * L₂ * a 1 / (2 * Real.pi))) =
          (2 * Real.pi / L₂) * ((n : ℝ) + ν.2) + e * a 1 := by linarith [ha1]
      rw [h1, h2]; push_cast; ring_nf
  · ext i; fin_cases i
    · change diracOp2E e (constFlatConn a) (torusChiralSpinor L₁ L₂ ν m n 1) x 0 = _
      simp only [diracOp2E, constFlatConn, γ2E, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', hpd_spin, hpd.1, hpd.2,
        torusChiralSpinor, ↓reduceIte, zero_ne_one, mul_zero, sub_zero, zero_add,
        diracEigRect, holonomyPhase, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h1 : ((2 * Real.pi / L₁) * ((m : ℝ) + ν.1 + e * L₁ * a 0 / (2 * Real.pi))) =
          (2 * Real.pi / L₁) * ((m : ℝ) + ν.1) + e * a 0 := by linarith [ha0]
      have h2 : ((2 * Real.pi / L₂) * ((n : ℝ) + ν.2 + e * L₂ * a 1 / (2 * Real.pi))) =
          (2 * Real.pi / L₂) * ((n : ℝ) + ν.2) + e * a 1 := by linarith [ha1]
      rw [h1, h2]; push_cast; ring_nf
    · change diracOp2E e (constFlatConn a) (torusChiralSpinor L₁ L₂ ν m n 1) x 1 = _
      simp [diracOp2E, constFlatConn, γ2E, Fin.sum_univ_two, hpd_spin, torusChiralSpinor,
        Matrix.mulVec, dotProduct]

/-- **Exact Unitary Large-Gauge Intertwining of `D_a` on `T²(L₁, L₂)`:**
multiplying any `C¹` spinor `ψ` by `U_{p, q}(x) = exp(2π i (p x₀ / L₁ + q x₁ / L₂))`
intertwines `D_a` with `D_{a + (2π p/(e L₁), 2π q/(e L₂))}`. -/
theorem diracOp2E_largeGauge_intertwine {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (p q : ℤ) (a : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 2 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    diracOp2E e (constFlatConn (largeGaugeShiftRect L₁ L₂ e p q a))
        (fun y => largeGaugePhaseRect L₁ L₂ p q y • ψ y) x =
      largeGaugePhaseRect L₁ L₂ p q x • diracOp2E e (constFlatConn a) ψ x := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => (p : ℝ) * y 0 / L₁)
      (((p : ℝ) / L₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.const_mul
      ((p : ℝ) / L₁)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp only [ContinuousLinearMap.proj_apply]; ring)
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => (q : ℝ) * y 1 / L₂)
      (((q : ℝ) / L₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.const_mul
      ((q : ℝ) / L₂)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp only [ContinuousLinearMap.proj_apply]; ring)
  have hphase_fd : HasFDerivAt (largeGaugePhaseRect L₁ L₂ p q)
      (largeGaugePhaseRect L₁ L₂ p q x •
        ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp
          (((p : ℝ) / L₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
           ((q : ℝ) / L₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)))) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x (h0.add h1)).const_mul (2 * Real.pi * Complex.I)).cexp
  have hprod_fd : HasFDerivAt (fun y => largeGaugePhaseRect L₁ L₂ p q y • ψ y) _ x :=
    hphase_fd.smul hψ.hasFDerivAt
  have hpd_smul : ∀ μ : Fin 2,
      pderiv2D μ (fun y => largeGaugePhaseRect L₁ L₂ p q y • ψ y) x -
        (Complex.I * ((e * largeGaugeShiftRect L₁ L₂ e p q a μ : ℝ) : ℂ)) •
          (largeGaugePhaseRect L₁ L₂ p q x • ψ x) =
      largeGaugePhaseRect L₁ L₂ p q x •
        (pderiv2D μ ψ x - (Complex.I * ((e * a μ : ℝ) : ℂ)) • ψ x) := fun μ => by
    unfold pderiv2D; rw [hprod_fd.fderiv]
    fin_cases μ
    · ext i
      simp [eBasis2D, largeGaugeShiftRect]
      have hcan : (e : ℂ) * (2 * (Real.pi : ℂ) * (p : ℂ) / ((e : ℂ) * (L₁ : ℂ))) =
          2 * (Real.pi : ℂ) * ((p : ℂ) / (L₁ : ℂ)) := by
        field_simp [Complex.ofReal_ne_zero.mpr he, Complex.ofReal_ne_zero.mpr hL₁.ne']
      rw [mul_add, hcan]; ring
    · ext i
      simp [eBasis2D, largeGaugeShiftRect]
      have hcan2 : (e : ℂ) * (2 * (Real.pi : ℂ) * (q : ℂ) / ((e : ℂ) * (L₂ : ℂ))) =
          2 * (Real.pi : ℂ) * ((q : ℂ) / (L₂ : ℂ)) := by
        field_simp [Complex.ofReal_ne_zero.mpr he, Complex.ofReal_ne_zero.mpr hL₂.ne']
      rw [mul_add, hcan2]; ring
  unfold diracOp2E constFlatConn
  simp_rw [hpd_smul, Matrix.mulVec_smul, Finset.smul_sum]

/-- **Exact Zero-Mode Criterion for `D_a` on `T²(L₁, L₂)`:**
`D_a` has a zero mode `(m, n) ∈ ℤ²` if and only if `(ν₁ + α₁, ν₂ + α₂) ∈ ℤ²`. -/
theorem diracEigRect_zero_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ν α : ℝ × ℝ) :
    (∃ m n : ℤ, diracEigRect L₁ L₂ ν α m n = 0) ↔
      (∃ m : ℤ, ν.1 + α.1 = (m : ℝ)) ∧ (∃ n : ℤ, ν.2 + α.2 = (n : ℝ)) := by
  constructor
  · rintro ⟨m, n, h0⟩
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [diracEigRect, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
      sub_zero, add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
    have hc1 : (2 * Real.pi / L₁) ≠ 0 := by positivity
    have hc2 : (2 * Real.pi / L₂) ≠ 0 := by positivity
    have h1 : (m : ℝ) + ν.1 + α.1 = 0 := (mul_eq_zero.mp hre).resolve_left hc1
    have h2 : (n : ℝ) + ν.2 + α.2 = 0 := (mul_eq_zero.mp him).resolve_left hc2
    exact ⟨⟨-m, by push_cast; linarith⟩, ⟨-n, by push_cast; linarith⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨-m, -n, ?_⟩
    unfold diracEigRect
    have h1 : (((-m : ℤ) : ℝ) + ν.1 + α.1) = 0 := by push_cast; linarith
    have h2 : (((-n : ℤ) : ℝ) + ν.2 + α.2) = 0 := by push_cast; linarith
    rw [h1, h2]; simp

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
