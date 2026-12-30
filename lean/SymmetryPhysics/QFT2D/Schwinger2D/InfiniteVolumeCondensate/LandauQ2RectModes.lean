/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.SchwingerThetaVacuumMaster

/-!
# General Rectangular-Torus `T²(L₁, L₂)` Continuum `Q = +2` Landau Zero Modes & Dirac PDE

Constructs the physical `Q = +2` continuum Dirac Landau zero modes on EVERY rectangular Euclidean
2-torus `T²(L₁, L₂)` (`L₁ > 0, L₂ > 0`, area `A = L₁ L₂`), generalizing `FluxTwoSlaterDet.lean`
from `L₁ = L₂ = 1` to arbitrary aspect ratio `L₂ / L₁`:

1. **Rectangular-Torus `Q = +2` Modes & Holonomy Shifts (`landauQ2NormRect`,
   `landauQ2ModeRectTerm`, `landauQ2ModeRect`, `landauQ2ModeRect0`, `landauQ2ModeRect1`,
   `landauQ2HolModeRect0`, `landauQ2HolModeRect1`):**
   defines
   `ψ_{L₁, L₂, j}(x₀, x₁) = (4 / (L₁ L₂³))^{1/4} ∑'_{k : ℤ} exp(-2π / (L₁ L₂) (x₀ + (k + j/2) L₁)²)
     exp(-i (2π / L₂)(2k + j) x₁)`
   for `j ∈ {0, 1}`, and its flat-holonomy translations `(x₁, x₂) ↦ (x₁ + α₁ L₁ / 2, x₂ + α₂ L₂ / 2)`.
   Proves exact agreement with `landauQ2Mode0`/`landauQ2Mode1` and
   `landauQ2HolMode0`/`landauQ2HolMode1` at `L₁ = L₂ = 1`.
2. **Uniform Gaussian Decay, Continuity & Magnetic Periodicity (`norm_landauQ2ModeRectTerm`,
   `summable_landauQ2ModeRectTerm`, `continuous_landauQ2ModeRect`, `landauQ2ModeRect_periodic_x1`,
   `landauQ2ModeRect_magnetic_x0`):**
   proves `L₂`-periodicity in `x₁` and magnetic cocycle `exp(4π i x₁ / L₂)` under `x₀ ↦ x₀ + L₁`.
3. **Exact Continuum Rectangular-Torus Dirac Zero-Mode PDE (`landauQ2ModeRect_dirac_zero_mode_pde`):**
   proves term-by-term differentiability and `(∂₀ + i ∂₁ + 4π x₀ / (L₁ L₂)) ψ_{L₁, L₂, j} = 0`
   on all of `ℝ²` for every `L₁, L₂ > 0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

open scoped Real BigOperators ComplexConjugate
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Physical `Q = +2` Rectangular-Torus Landau Zero Modes -/

/-- Exact `L²([0, L₁] × [0, L₂])` normalization constant `(4 / (L₁ L₂³))^{1/4}` for `Q = +2`
Landau zero modes on `T²(L₁, L₂)`. -/
def landauQ2NormRect (L₁ L₂ : ℝ) : ℝ :=
  (4 / (L₁ * L₂ ^ 3)) ^ (1 / 4 : ℝ)

lemma landauQ2NormRect_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    0 < landauQ2NormRect L₁ L₂ :=
  Real.rpow_pos_of_pos (by positivity) _

lemma landauQ2NormRect_unit : landauQ2NormRect 1 1 = landauNormConst 2 0 := by
  unfold landauQ2NormRect landauNormConst
  norm_num

/-- Single `k`-th Gaussian-Fourier summand of the `j`-th `Q = +2` continuum Landau zero mode on
`T²(L₁, L₂)`. -/
def landauQ2ModeRectTerm (L₁ L₂ : ℝ) (j : Fin 2) (k : ℤ) (x : ℝ × ℝ) : ℂ :=
  ((landauQ2NormRect L₁ L₂ *
    Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ) *
  Complex.exp (-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * x.2 / L₂ : ℝ) : ℂ))

/-- Physical `j`-th `Q = +2` continuum Dirac Landau zero mode `ψ_{L₁, L₂, j}` on `T²(L₁, L₂)`. -/
def landauQ2ModeRect (L₁ L₂ : ℝ) (j : Fin 2) (x : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ, landauQ2ModeRectTerm L₁ L₂ j k x

/-- First `Q = +2` continuum Dirac Landau zero mode on `T²(L₁, L₂)`. -/
def landauQ2ModeRect0 (L₁ L₂ : ℝ) (x : ℝ × ℝ) : ℂ :=
  landauQ2ModeRect L₁ L₂ ⟨0, by decide⟩ x

/-- Second `Q = +2` continuum Dirac Landau zero mode on `T²(L₁, L₂)`. -/
def landauQ2ModeRect1 (L₁ L₂ : ℝ) (x : ℝ × ℝ) : ℂ :=
  landauQ2ModeRect L₁ L₂ ⟨1, by decide⟩ x

/-- Flat-holonomy-shifted first `Q = +2` continuum Landau zero mode on `T²(L₁, L₂)`
(constant flat holonomy `α = (α₁, α₂)` shifts `(x₁, x₂) ↦ (x₁ + α₁ L₁ / 2, x₂ + α₂ L₂ / 2)`). -/
def landauQ2HolModeRect0 (L₁ L₂ : ℝ) (α x : ℝ × ℝ) : ℂ :=
  landauQ2ModeRect0 L₁ L₂ (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)

/-- Flat-holonomy-shifted second `Q = +2` continuum Landau zero mode on `T²(L₁, L₂)`. -/
def landauQ2HolModeRect1 (L₁ L₂ : ℝ) (α x : ℝ × ℝ) : ℂ :=
  landauQ2ModeRect1 L₁ L₂ (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)

/-- Exact agreement with `FluxTwoSlaterDet`'s unit-torus modes at `L₁ = L₂ = 1`. -/
theorem landauQ2ModeRect_unit (x : ℝ × ℝ) :
    landauQ2ModeRect0 1 1 x = landauQ2Mode0 x ∧
    landauQ2ModeRect1 1 1 x = landauQ2Mode1 x := by
  have hterm : ∀ (j : Fin 2) (k : ℤ),
      landauQ2ModeRectTerm 1 1 j k x = landauModeTerm 2 0 j k ![x.1, x.2] := fun j k => by
    unfold landauQ2ModeRectTerm landauModeTerm fluxSign
    rw [landauQ2NormRect_unit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, physHermite_zero, mul_one,
      show (0 : ℤ) < 2 by decide, ↓reduceIte, show (2 : ℤ).natAbs = 2 by decide]
    congr 1
    · congr 1; congr 1; congr 1; ring
    · congr 1; congr 1; push_cast; ring
  exact ⟨tsum_congr (hterm ⟨0, by decide⟩), tsum_congr (hterm ⟨1, by decide⟩)⟩

theorem landauQ2HolModeRect_unit (α x : ℝ × ℝ) :
    landauQ2HolModeRect0 1 1 α x = landauQ2HolMode0 α x ∧
    landauQ2HolModeRect1 1 1 α x = landauQ2HolMode1 α x := by
  unfold landauQ2HolModeRect0 landauQ2HolModeRect1 landauQ2HolMode0 landauQ2HolMode1
  simpa only [mul_one] using landauQ2ModeRect_unit (x.1 + α.1 / 2, x.2 + α.2 / 2)

/-! ### 2. Uniform Gaussian Decay, Continuity & Magnetic Periodicity -/

lemma norm_landauQ2ModeRectTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (j : Fin 2) (k : ℤ) (x : ℝ × ℝ) :
    ‖landauQ2ModeRectTerm L₁ L₂ j k x‖ =
      landauQ2NormRect L₁ L₂ *
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) := by
  unfold landauQ2ModeRectTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (landauQ2NormRect_pos hL₁ hL₂) (Real.exp_pos _)),
    show -Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * x.2 / L₂ : ℝ) : ℂ) =
      ((-(2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * x.2 / L₂) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma gaussian_shift_bound {L₁ L₂ R : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (j : Fin 2) (k : ℤ) {x₀ : ℝ} (hx : |x₀| ≤ R) :
    Real.exp (-2 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) ≤
      Real.exp (2 * Real.pi / (L₁ * L₂) * (R + L₁) ^ 2) *
        Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2) := by
  set c : ℝ := x₀ + (j.1 : ℝ) / 2 * L₁
  have hj_le : |(j.1 : ℝ) / 2 * L₁| ≤ L₁ := by
    rw [abs_of_nonneg (by positivity)]
    have hj : (j.1 : ℝ) ≤ 2 := by exact_mod_cast (show j.1 ≤ 2 by omega)
    nlinarith
  have hc_le : |c| ≤ R + L₁ := by
    calc |x₀ + (j.1 : ℝ) / 2 * L₁|
        ≤ |x₀| + |(j.1 : ℝ) / 2 * L₁| := abs_add_le _ _
      _ ≤ R + L₁ := add_le_add hx hj_le
  have hcsq : c ^ 2 ≤ (R + L₁) ^ 2 := by
    rw [← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) hc_le 2
  have harg : x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁ = c + (k : ℝ) * L₁ := by dsimp [c]; ring
  have hquad : ((k : ℝ) * L₁) ^ 2 / 2 - (R + L₁) ^ 2 ≤ (c + (k : ℝ) * L₁) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) * L₁ / 2 + c), hcsq]
  have hfac : 0 < 2 * Real.pi / (L₁ * L₂) := by positivity
  rw [harg, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcoef : (2 * Real.pi / (L₁ * L₂)) * (((k : ℝ) * L₁) ^ 2 / 2) = (Real.pi * L₁ / L₂) * (k : ℝ) ^ 2 := by
    field_simp [hL₁.ne', hL₂.ne']
  have hneg : -2 * Real.pi / (L₁ * L₂) = -(2 * Real.pi / (L₁ * L₂)) := by ring
  rw [hneg]
  nlinarith

private lemma summable_exp_neg_sq_int {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
  simpa using summable_poly_exp_neg_sq ha 0

theorem summable_landauQ2ModeRectTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (j : Fin 2) (x : ℝ × ℝ) :
    Summable (fun k : ℤ => landauQ2ModeRectTerm L₁ L₂ j k x) := by
  refine Summable.of_norm ?_
  have hdom := (summable_exp_neg_sq_int (by positivity : 0 < Real.pi * L₁ / L₂)).mul_left
    (landauQ2NormRect L₁ L₂ * Real.exp (2 * Real.pi / (L₁ * L₂) * (|x.1| + L₁) ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  rw [norm_landauQ2ModeRectTerm hL₁ hL₂ j k x, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (gaussian_shift_bound hL₁ hL₂ j k le_rfl)
    (landauQ2NormRect_pos hL₁ hL₂).le

theorem continuous_landauQ2ModeRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (j : Fin 2) :
    Continuous (landauQ2ModeRect L₁ L₂ j) := by
  rw [continuous_iff_continuousAt]
  intro x
  let S : Set (ℝ × ℝ) := Metric.ball x 1
  have hS_nhds : S ∈ nhds x := Metric.ball_mem_nhds x zero_lt_one
  set R : ℝ := |x.1| + 1
  let u : ℤ → ℝ := fun k =>
    landauQ2NormRect L₁ L₂ * Real.exp (2 * Real.pi / (L₁ * L₂) * (R + L₁) ^ 2) *
      Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2)
  have hu_sum : Summable u :=
    (summable_exp_neg_sq_int (by positivity : 0 < Real.pi * L₁ / L₂)).mul_left _
  have hcont_on : ContinuousOn (fun y : ℝ × ℝ => ∑' k : ℤ, landauQ2ModeRectTerm L₁ L₂ j k y) S :=
    continuousOn_tsum (f := fun (k : ℤ) (y : ℝ × ℝ) => landauQ2ModeRectTerm L₁ L₂ j k y)
      (fun k => by unfold landauQ2ModeRectTerm; fun_prop)
      hu_sum
      (fun k y hy => by
        rw [norm_landauQ2ModeRectTerm hL₁ hL₂ j k y]
        have hy1 : |y.1| ≤ R := by
          have hd : |y.1 - x.1| < 1 := by
            have := Metric.mem_ball.mp hy
            rw [Prod.dist_eq, Real.dist_eq] at this
            exact lt_of_le_of_lt (le_max_left _ _) this
          dsimp [R]; linarith [abs_sub_abs_le_abs_sub y.1 x.1]
        dsimp [u]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (gaussian_shift_bound hL₁ hL₂ j k hy1)
          (landauQ2NormRect_pos hL₁ hL₂).le)
  exact hcont_on.continuousAt hS_nhds

theorem continuous_landauQ2ModeRect0 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    Continuous (landauQ2ModeRect0 L₁ L₂) :=
  continuous_landauQ2ModeRect hL₁ hL₂ ⟨0, by decide⟩

theorem continuous_landauQ2ModeRect1 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    Continuous (landauQ2ModeRect1 L₁ L₂) :=
  continuous_landauQ2ModeRect hL₁ hL₂ ⟨1, by decide⟩

/-- Exact `x₁`-periodicity of period `L₂`: `ψ_{L₁, L₂, j}(x₀, x₁ + L₂) = ψ_{L₁, L₂, j}(x₀, x₁)`. -/
theorem landauQ2ModeRect_periodic_x1 {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (j : Fin 2) (x₀ x₁ : ℝ) :
    landauQ2ModeRect L₁ L₂ j (x₀, x₁ + L₂) = landauQ2ModeRect L₁ L₂ j (x₀, x₁) := by
  unfold landauQ2ModeRect
  refine tsum_congr fun k => ?_
  unfold landauQ2ModeRectTerm
  congr 1
  let m : ℤ := -(2 * k + (j.1 : ℤ))
  have hsplit : -Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * (x₁ + L₂) / L₂ : ℝ) : ℂ) =
      -Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * x₁ / L₂ : ℝ) : ℂ) +
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [m]; push_cast; field_simp [hL₂.ne']; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact magnetic `x₀`-cocycle periodicity of period `L₁`:
`ψ_{L₁, L₂, j}(x₀ + L₁, x₁) = exp(4π i x₁ / L₂) ψ_{L₁, L₂, j}(x₀, x₁)`. -/
theorem landauQ2ModeRect_magnetic_x0 {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (j : Fin 2) (x₀ x₁ : ℝ) :
    landauQ2ModeRect L₁ L₂ j (x₀ + L₁, x₁) =
      Complex.exp (Complex.I * ((4 * Real.pi * x₁ / L₂ : ℝ) : ℂ)) *
        landauQ2ModeRect L₁ L₂ j (x₀, x₁) := by
  unfold landauQ2ModeRect
  rw [← tsum_mul_left]
  let e : ℤ ≃ ℤ := Equiv.addRight (-1 : ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun k => ?_
  have he : ((e k : ℤ) : ℝ) = (k : ℝ) - 1 := by simp [e, sub_eq_add_neg]
  unfold landauQ2ModeRectTerm
  rw [he, show x₀ + L₁ + ((k : ℝ) - 1 + (j.1 : ℝ) / 2) * L₁ = x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁ by ring,
    mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; field_simp [hL₂.ne']; ring

/-! ### 3. Exact Continuum Rectangular-Torus Dirac Zero-Mode PDE -/

private lemma norm_d0_term_le {L₁ L₂ R : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 ≤ R)
    (j : Fin 2) (k : ℤ) {t x₁ : ℝ} (ht : |t| ≤ R) :
    ‖((-(4 * Real.pi / (L₁ * L₂) * (t + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) : ℝ) : ℂ) *
      landauQ2ModeRectTerm L₁ L₂ j k (t, x₁)‖ ≤
    ((4 * Real.pi / (L₁ * L₂)) * (R + L₁ + L₁) * landauQ2NormRect L₁ L₂ *
      Real.exp (2 * Real.pi / (L₁ * L₂) * (R + L₁) ^ 2)) *
      ((1 + |(k : ℝ)|) * Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    norm_landauQ2ModeRectTerm hL₁ hL₂ j k (t, x₁)]
  have hlin : |4 * Real.pi / (L₁ * L₂) * (t + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)| ≤
      (4 * Real.pi / (L₁ * L₂)) * (R + L₁ + L₁) * (1 + |(k : ℝ)|) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / (L₁ * L₂)),
      mul_assoc (4 * Real.pi / (L₁ * L₂))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hj : |(j.1 : ℝ) / 2 * L₁| ≤ L₁ := by
      rw [abs_of_nonneg (by positivity)]
      have : (j.1 : ℝ) ≤ 2 := by exact_mod_cast (show j.1 ≤ 2 by omega)
      nlinarith
    have hrew : t + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁ = (t + (k : ℝ) * L₁) + (j.1 : ℝ) / 2 * L₁ := by ring
    rw [hrew]
    have h1 : |(t + (k : ℝ) * L₁) + (j.1 : ℝ) / 2 * L₁| ≤ |t| + |(k : ℝ)| * L₁ + L₁ := by
      calc |(t + (k : ℝ) * L₁) + (j.1 : ℝ) / 2 * L₁|
          ≤ |t + (k : ℝ) * L₁| + |(j.1 : ℝ) / 2 * L₁| := abs_add_le _ _
        _ ≤ |t| + |(k : ℝ) * L₁| + L₁ := by linarith [abs_add_le t ((k : ℝ) * L₁), hj]
        _ = |t| + |(k : ℝ)| * L₁ + L₁ := by rw [abs_mul, abs_of_pos hL₁]
    nlinarith [abs_nonneg (k : ℝ)]
  have hgb := gaussian_shift_bound hL₁ hL₂ j k ht
  calc |4 * Real.pi / (L₁ * L₂) * (t + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)| *
        (landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (t + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2))
      ≤ ((4 * Real.pi / (L₁ * L₂)) * (R + L₁ + L₁) * (1 + |(k : ℝ)|)) *
        (landauQ2NormRect L₁ L₂ *
          (Real.exp (2 * Real.pi / (L₁ * L₂) * (R + L₁) ^ 2) *
            Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2))) :=
        mul_le_mul hlin (mul_le_mul_of_nonneg_left hgb (landauQ2NormRect_pos hL₁ hL₂).le)
          (mul_nonneg (landauQ2NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

private lemma norm_d1_term_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (j : Fin 2) (k : ℤ) (x₀ t : ℝ) :
    ‖(-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ : ℝ) : ℂ)) *
      landauQ2ModeRectTerm L₁ L₂ j k (x₀, t)‖ ≤
    ((4 * Real.pi / L₂) * landauQ2NormRect L₁ L₂ *
      Real.exp (2 * Real.pi / (L₁ * L₂) * (|x₀| + L₁) ^ 2)) *
      ((1 + |(k : ℝ)|) * Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2)) := by
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_landauQ2ModeRectTerm hL₁ hL₂ j k (x₀, t)]
  have hlin : |2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂| ≤ (4 * Real.pi / L₂) * (1 + |(k : ℝ)|) := by
    rw [show 2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ = (2 * Real.pi / L₂) * (2 * (k : ℝ) + (j.1 : ℝ)) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L₂)]
    have hj : |(j.1 : ℝ)| ≤ 2 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (show j.1 ≤ 2 by omega)
    have h1 : |2 * (k : ℝ) + (j.1 : ℝ)| ≤ 2 * |(k : ℝ)| + 2 := by
      calc |2 * (k : ℝ) + (j.1 : ℝ)| ≤ |2 * (k : ℝ)| + |(j.1 : ℝ)| := abs_add_le _ _
        _ = 2 * |(k : ℝ)| + |(j.1 : ℝ)| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |(k : ℝ)| + 2 := by linarith
    have hfac : 0 < 2 * Real.pi / L₂ := by positivity
    have h4 : 4 * Real.pi / L₂ = 2 * (2 * Real.pi / L₂) := by ring
    rw [h4]; nlinarith
  have hgb := gaussian_shift_bound (x₀ := x₀) hL₁ hL₂ j k le_rfl
  calc |2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂| *
        (landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2))
      ≤ ((4 * Real.pi / L₂) * (1 + |(k : ℝ)|)) *
        (landauQ2NormRect L₁ L₂ *
          (Real.exp (2 * Real.pi / (L₁ * L₂) * (|x₀| + L₁) ^ 2) *
            Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2))) :=
        mul_le_mul hlin (mul_le_mul_of_nonneg_left hgb (landauQ2NormRect_pos hL₁ hL₂).le)
          (mul_nonneg (landauQ2NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-- **Exact Continuum Rectangular-Torus Dirac Zero-Mode PDE:**
for EVERY `L₁, L₂ > 0`, `j ∈ {0, 1}`, and `x = (x₀, x₁) ∈ ℝ²`,
`(∂₀ + i ∂₁ + 4π x₀ / (L₁ L₂)) ψ_{L₁, L₂, j}(x₀, x₁) = 0`. -/
theorem landauQ2ModeRect_dirac_zero_mode_pde {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (j : Fin 2) (x : ℝ × ℝ) :
    let d0 : ℂ := ∑' k : ℤ,
      ((-(4 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) : ℝ) : ℂ) *
        landauQ2ModeRectTerm L₁ L₂ j k x
    let d1 : ℂ := ∑' k : ℤ,
      (-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ : ℝ) : ℂ)) *
        landauQ2ModeRectTerm L₁ L₂ j k x
    HasDerivAt (fun t : ℝ => landauQ2ModeRect L₁ L₂ j (t, x.2)) d0 x.1 ∧
    HasDerivAt (fun t : ℝ => landauQ2ModeRect L₁ L₂ j (x.1, t)) d1 x.2 ∧
    d0 + Complex.I * d1 + ((4 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) * landauQ2ModeRect L₁ L₂ j x = 0 := by
  intro d0 d1
  have hpoly_sum : Summable (fun k : ℤ => (1 + |(k : ℝ)|) * Real.exp (-(Real.pi * L₁ / L₂) * (k : ℝ) ^ 2)) := by
    simpa [pow_one] using summable_poly_exp_neg_sq (by positivity : 0 < Real.pi * L₁ / L₂) 1
  have hterm_d0 : ∀ (k : ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ => landauQ2ModeRectTerm L₁ L₂ j k (s, x.2))
        (((-(4 * Real.pi / (L₁ * L₂) * (t + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) : ℝ) : ℂ) *
          landauQ2ModeRectTerm L₁ L₂ j k (t, x.2)) t := fun k t => by
    unfold landauQ2ModeRectTerm
    set c : ℝ := ((k : ℝ) + (j.1 : ℝ) / 2) * L₁
    have hd_arg : HasDerivAt (fun s : ℝ => -2 * Real.pi / (L₁ * L₂) * (s + c) ^ 2)
        (-4 * Real.pi / (L₁ * L₂) * (t + c)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s + c) ^ 2) (2 * (t + c)) t := by
        simpa [Function.comp_def, pow_one] using
          (hasDerivAt_pow 2 (t + c)).comp t ((hasDerivAt_id t).add_const c)
      have h2 := h1.const_mul (-2 * Real.pi / (L₁ * L₂))
      have hval : -2 * Real.pi / (L₁ * L₂) * (2 * (t + c)) = -4 * Real.pi / (L₁ * L₂) * (t + c) := by ring
      rwa [hval] at h2
    have hd_real : HasDerivAt (fun s : ℝ => landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (s + c) ^ 2))
        (-(4 * Real.pi / (L₁ * L₂) * (t + c)) *
          (landauQ2NormRect L₁ L₂ * Real.exp (-2 * Real.pi / (L₁ * L₂) * (t + c) ^ 2))) t := by
      have h1 := hd_arg.exp.const_mul (landauQ2NormRect L₁ L₂)
      have hval : landauQ2NormRect L₁ L₂ * (Real.exp (-2 * Real.pi / (L₁ * L₂) * (t + c) ^ 2) *
          (-4 * Real.pi / (L₁ * L₂) * (t + c))) =
          -(4 * Real.pi / (L₁ * L₂) * (t + c)) *
          (landauQ2NormRect L₁ L₂ * Real.exp (-2 * Real.pi / (L₁ * L₂) * (t + c) ^ 2)) := by ring
      rwa [hval] at h1
    have hd_c := hd_real.ofReal_comp.mul_const
      (Complex.exp (-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * x.2 / L₂ : ℝ) : ℂ)))
    simpa only [Complex.ofReal_mul, mul_assoc] using hd_c
  have hterm_d1 : ∀ (k : ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ => landauQ2ModeRectTerm L₁ L₂ j k (x.1, s))
        ((-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ : ℝ) : ℂ)) *
          landauQ2ModeRectTerm L₁ L₂ j k (x.1, t)) t := fun k t => by
    unfold landauQ2ModeRectTerm
    dsimp only
    set ω : ℝ := 2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂
    have harg_pt : ∀ s : ℝ,
        -Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) * s / L₂ : ℝ) : ℂ) =
        (-Complex.I * (ω : ℂ)) * (s : ℂ) := fun s => by dsimp [ω]; push_cast; ring
    simp_rw [harg_pt]
    have hd_lin : HasDerivAt (fun s : ℝ => (-Complex.I * (ω : ℂ)) * (s : ℂ)) (-Complex.I * (ω : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ω : ℂ))
    have hd_c := hd_lin.cexp.const_mul
      ((landauQ2NormRect L₁ L₂ *
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ)
    have hval : ((landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ) *
        (Complex.exp ((-Complex.I * (ω : ℂ)) * (t : ℂ)) * (-Complex.I * (ω : ℂ))) =
        (-Complex.I * (ω : ℂ)) *
        (((landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((-Complex.I * (ω : ℂ)) * (t : ℂ))) := by ring
    rwa [hval] at hd_c
  have hd0 : HasDerivAt (fun t : ℝ => landauQ2ModeRect L₁ L₂ j (t, x.2)) d0 x.1 := by
    set R : ℝ := |x.1| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    exact hasDerivAt_tsum_of_isPreconnected (t := Metric.ball x.1 1)
      (hpoly_sum.mul_left _) Metric.isOpen_ball (convex_ball x.1 1).isPreconnected
      (fun k t _ => hterm_d0 k t)
      (fun k t ht => norm_d0_term_le hL₁ hL₂ hR j k (by
        have hd := Metric.mem_ball.mp ht
        rw [Real.dist_eq] at hd; dsimp [R]; linarith [abs_sub_abs_le_abs_sub t x.1]))
      (Metric.mem_ball_self zero_lt_one)
      (summable_landauQ2ModeRectTerm hL₁ hL₂ j x)
      (Metric.mem_ball_self zero_lt_one)
  have hd1 : HasDerivAt (fun t : ℝ => landauQ2ModeRect L₁ L₂ j (x.1, t)) d1 x.2 :=
    hasDerivAt_tsum_of_isPreconnected (t := Metric.ball x.2 1)
      (hpoly_sum.mul_left _) Metric.isOpen_ball (convex_ball x.2 1).isPreconnected
      (fun k t _ => hterm_d1 k t)
      (fun k t _ => norm_d1_term_le hL₁ hL₂ j k x.1 t)
      (Metric.mem_ball_self zero_lt_one)
      (summable_landauQ2ModeRectTerm hL₁ hL₂ j x)
      (Metric.mem_ball_self zero_lt_one)
  have hs_d0 : Summable (fun k : ℤ =>
      ((-(4 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) : ℝ) : ℂ) *
        landauQ2ModeRectTerm L₁ L₂ j k x) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_d0_term_le hL₁ hL₂ (abs_nonneg x.1) j k le_rfl) (hpoly_sum.mul_left _))
  have hs_d1 : Summable (fun k : ℤ =>
      Complex.I * ((-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ : ℝ) : ℂ)) *
        landauQ2ModeRectTerm L₁ L₂ j k x)) :=
    (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_d1_term_le hL₁ hL₂ j k x.1 x.2) (hpoly_sum.mul_left _))).mul_left Complex.I
  have hs_psi : Summable (fun k : ℤ =>
      ((4 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) * landauQ2ModeRectTerm L₁ L₂ j k x) :=
    (summable_landauQ2ModeRectTerm hL₁ hL₂ j x).mul_left _
  refine ⟨hd0, hd1, ?_⟩
  dsimp only [d0, d1, landauQ2ModeRect]
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs_d0.tsum_add hs_d1, ← (hs_d0.add hs_d1).tsum_add hs_psi]
  have hzero : ∀ k : ℤ,
      ((-(4 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) : ℝ) : ℂ) *
        landauQ2ModeRectTerm L₁ L₂ j k x +
      Complex.I * ((-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ : ℝ) : ℂ)) *
        landauQ2ModeRectTerm L₁ L₂ j k x) +
      ((4 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) * landauQ2ModeRectTerm L₁ L₂ j k x = 0 := fun k => by
    have hcoeff :
        ((-(4 * Real.pi / (L₁ * L₂) * (x.1 + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) : ℝ) : ℂ) +
        Complex.I * (-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + (j.1 : ℝ)) / L₂ : ℝ) : ℂ)) +
        ((4 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) = 0 := by
      have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [← mul_assoc, hII, one_mul]; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    linear_combination landauQ2ModeRectTerm L₁ L₂ j k x * hcoeff
  simp_rw [hzero, tsum_zero]

end

end SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
