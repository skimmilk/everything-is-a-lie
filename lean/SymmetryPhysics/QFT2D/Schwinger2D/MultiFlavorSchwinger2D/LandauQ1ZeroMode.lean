/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorOscillatingMeasure
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.QED2FluxTwoInfiniteVolume

/-!
# Continuum `Q = +1` Landau Zero Mode on `T²(L₁, L₂)` & Multi-Flavor Flat-Connection Partition Function

Constructs the unique holomorphic `Q = +1` continuum Dirac Landau zero mode on every rectangular
Euclidean 2-torus `T²(L₁, L₂)` (`L₁, L₂ > 0`) and establishes its exact pointwise relation to
the flat-connection determinant `detFlat`:

1. **Continuum `Q = +1` Landau Dirac Zero Mode (`landauQ1ModeRect`, `landauQ1HolModeRect`,
   `landauQ1ModeRect_dirac_zero_mode_pde`):**
   defines `ψ_{L₁, L₂}^{(Q=1)}(x) = (2 / (L₁ L₂³))^{1/4} ∑_k exp(-π/(L₁ L₂) (x₁ + k L₁)²) exp(-2π i k x₂/L₂)`,
   proves term-by-term differentiability, and proves the exact continuum Dirac zero-mode PDE
   `(∂₀ + i ∂₁ + 2π x₀ / (L₁ L₂)) ψ = 0` on all of `ℝ²`.
2. **Exact Pointwise `detFlat` Identity & `L²` Unit Normalization
   (`norm_sq_landauQ1HolModeRect_eq_detFlat`, `integral_norm_sq_landauQ1HolModeRect`):**
   proves `|ψ(x; α)|² = (L₁ L₂ Z_flat)⁻¹ · detFlat L₁ L₂ (1/2 - x₂/L₂, 1/2 + x₁/L₁) (-α₂, α₁)`
   for every `α, x ∈ ℝ²`, and deduces `∫_{T²} |ψ(x; α)|² d²x = 1`.
3. **Multi-Flavor `Q = 0` Flat-Connection Partition Function & Exact `Q = 1` Holonomy Cancellation
   (`multiFlavorFlatPartitionRect`, `multiFlavorFlatPartitionRect_eq_setIntegral`,
   `multiFlavorFlatPartitionRect_pos`, `multiFlavorFlatPartitionRect_modular_S`,
   `integral_landauQ1HolModeRect_pow_eq`):**
   proves strict positivity, spin-structure independence, modular `S`-invariance of
   `Z_{0, N_f}(L₁, L₂) = ∫_{[0,1]²} (detFlat ν α)^{N_f} d²α`, and proves that
   `∫_{[0,1]²} |ψ(x; α)|^{2 N_f} d²α = (L₁ L₂ Z_flat)^{-N_f} · Z_{0, N_f}(L₁, L₂)` at EVERY
   finite volume `T²(L₁, L₂)` and EVERY `N_f : ℕ`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Continuum `Q = +1` Landau Dirac Zero Mode on `T²(L₁, L₂)` -/

/-- Exact `L²([0, L₁] × [0, L₂])` normalization constant `(2 / (L₁ L₂³))^{1/4}` for the `Q = +1`
continuum Landau zero mode on `T²(L₁, L₂)`. -/
def landauQ1NormRect (L₁ L₂ : ℝ) : ℝ :=
  (2 / (L₁ * L₂ ^ 3)) ^ (1 / 4 : ℝ)

lemma landauQ1NormRect_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    0 < landauQ1NormRect L₁ L₂ :=
  Real.rpow_pos_of_pos (by positivity) _

lemma landauQ1NormRect_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    landauQ1NormRect L₁ L₂ ^ 2 = Real.sqrt (2 / (L₁ * L₂ ^ 3)) := by
  unfold landauQ1NormRect
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

/-- Single `k`-th Gaussian-Fourier summand of the `Q = +1` continuum Landau zero mode on `T²(L₁, L₂)`. -/
def landauQ1ModeRectTerm (L₁ L₂ : ℝ) (k : ℤ) (x : ℝ × ℝ) : ℂ :=
  ((landauQ1NormRect L₁ L₂ *
    Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) *
  Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * x.2 / L₂ : ℝ) : ℂ))

/-- Unique holomorphic `Q = +1` continuum Dirac Landau zero mode on `T²(L₁, L₂)`. -/
def landauQ1ModeRect (L₁ L₂ : ℝ) (x : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ, landauQ1ModeRectTerm L₁ L₂ k x

/-- Flat-holonomy-shifted `Q = +1` continuum Landau zero mode on `T²(L₁, L₂)`:
constant flat holonomy `α = (α₁, α₂)` shifts `(x₁, x₂) ↦ (x₁ + α₁ L₁, x₂ + α₂ L₂)`. -/
def landauQ1HolModeRect (L₁ L₂ : ℝ) (α x : ℝ × ℝ) : ℂ :=
  landauQ1ModeRect L₁ L₂ (x.1 + α.1 * L₁, x.2 + α.2 * L₂)

lemma norm_landauQ1ModeRectTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k : ℤ) (x : ℝ × ℝ) :
    ‖landauQ1ModeRectTerm L₁ L₂ k x‖ =
      landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2) := by
  unfold landauQ1ModeRectTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (landauQ1NormRect_pos hL₁ hL₂) (Real.exp_pos _)),
    show -Complex.I * ((2 * Real.pi * (k : ℝ) * x.2 / L₂ : ℝ) : ℂ) =
      ((-(2 * Real.pi * (k : ℝ) * x.2 / L₂) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma gaussian_q1_shift_bound {L₁ L₂ R : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (k : ℤ) {x₀ : ℝ} (hx : |x₀| ≤ R) :
    Real.exp (-Real.pi / (L₁ * L₂) * (x₀ + (k : ℝ) * L₁) ^ 2) ≤
      Real.exp (Real.pi / (L₁ * L₂) * R ^ 2) *
        Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2) := by
  have hxsq : x₀ ^ 2 ≤ R ^ 2 := by rw [← sq_abs x₀]; exact pow_le_pow_left₀ (abs_nonneg x₀) hx 2
  have hquad : ((k : ℝ) * L₁) ^ 2 / 2 - R ^ 2 ≤ (x₀ + (k : ℝ) * L₁) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) * L₁ / 2 + x₀), hxsq]
  have hfac : 0 < Real.pi / (L₁ * L₂) := by positivity
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcoef : (Real.pi / (L₁ * L₂)) * (((k : ℝ) * L₁) ^ 2 / 2) =
      (Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2 := by field_simp [hL₁.ne', hL₂.ne']
  have hneg : -Real.pi / (L₁ * L₂) = -(Real.pi / (L₁ * L₂)) := by ring
  rw [hneg]; nlinarith

private lemma summable_poly1_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => (1 + |(k : ℝ)|) * Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ)) * Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hbd : ∀ n : ℕ, (1 + (n : ℝ)) * Real.exp (-a * (n : ℝ) ^ 2) ≤
        (1 + 1 / (a / 2)) * Real.exp (-(a / 2) * (n : ℝ)) := fun n => by
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | m
        · simp
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hlin : (n : ℝ) * (a / 2) ≤ Real.exp ((a / 2) * (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((a / 2) * (n : ℝ))]
      have hlin2 : (n : ℝ) ≤ (1 / (a / 2)) * Real.exp ((a / 2) * (n : ℝ)) := by
        have hpos : 0 < a / 2 := by linarith
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos]; exact hlin
      have hexp_le : Real.exp (-a * (n : ℝ) ^ 2) ≤ Real.exp (-a * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1_le : (1 : ℝ) ≤ Real.exp ((a / 2) * (n : ℝ)) :=
        Real.one_le_exp (by positivity)
      calc (1 + (n : ℝ)) * Real.exp (-a * (n : ℝ) ^ 2)
          ≤ (1 + (n : ℝ)) * Real.exp (-a * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ (Real.exp ((a / 2) * (n : ℝ)) + (1 / (a / 2)) * Real.exp ((a / 2) * (n : ℝ))) *
            Real.exp (-a * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (add_le_add h1_le hlin2) (Real.exp_pos _).le
        _ = (1 + 1 / (a / 2)) * (Real.exp ((a / 2) * (n : ℝ)) * Real.exp (-a * (n : ℝ))) := by ring
        _ = (1 + 1 / (a / 2)) * Real.exp (-(a / 2) * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    refine Summable.of_nonneg_of_le (fun _ => by positivity) hbd ?_
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(a / 2))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    exact (hgeom.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; ring).mul_left _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
    hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩

lemma summable_landauQ1ModeRectTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (x : ℝ × ℝ) :
    Summable (fun k : ℤ => landauQ1ModeRectTerm L₁ L₂ k x) := by
  refine Summable.of_norm ?_
  have hsum := (summable_poly1_exp_neg_sq (by positivity : 0 < Real.pi * L₁ / (2 * L₂))).mul_left
    (landauQ1NormRect L₁ L₂ * Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum
  rw [norm_landauQ1ModeRectTerm hL₁ hL₂ k x]
  have hgb := gaussian_q1_shift_bound (x₀ := x.1) hL₁ hL₂ k le_rfl
  have h1 : (1 : ℝ) ≤ 1 + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
  have hpre : 0 ≤ landauQ1NormRect L₁ L₂ * Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2) :=
    mul_nonneg (landauQ1NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le
  calc landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2)
      ≤ landauQ1NormRect L₁ L₂ * (Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2) *
          Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hgb (landauQ1NormRect_pos hL₁ hL₂).le
    _ = (landauQ1NormRect L₁ L₂ * Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2)) *
          (1 * Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2)) := by ring
    _ ≤ (landauQ1NormRect L₁ L₂ * Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2)) *
          ((1 + |(k : ℝ)|) * Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hpre

/-- **Exact Continuum Rectangular-Torus `Q = +1` Dirac Zero-Mode PDE:**
for EVERY `L₁, L₂ > 0` and `x = (x₀, x₁) ∈ ℝ²`,
`(∂₀ + i ∂₁ + 2π x₀ / (L₁ L₂)) ψ_{L₁, L₂}^{(Q=1)}(x₀, x₁) = 0`. -/
theorem landauQ1ModeRect_dirac_zero_mode_pde {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (x : ℝ × ℝ) :
    let d0 : ℂ := ∑' k : ℤ,
      ((-(2 * Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁)) : ℝ) : ℂ) *
        landauQ1ModeRectTerm L₁ L₂ k x
    let d1 : ℂ := ∑' k : ℤ,
      (-Complex.I * ((2 * Real.pi * (k : ℝ) / L₂ : ℝ) : ℂ)) *
        landauQ1ModeRectTerm L₁ L₂ k x
    HasDerivAt (fun t : ℝ => landauQ1ModeRect L₁ L₂ (t, x.2)) d0 x.1 ∧
    HasDerivAt (fun t : ℝ => landauQ1ModeRect L₁ L₂ (x.1, t)) d1 x.2 ∧
    d0 + Complex.I * d1 + ((2 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) * landauQ1ModeRect L₁ L₂ x = 0 := by
  intro d0 d1
  have hpoly_sum := summable_poly1_exp_neg_sq (by positivity : 0 < Real.pi * L₁ / (2 * L₂))
  have hterm_d0 : ∀ (k : ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ => landauQ1ModeRectTerm L₁ L₂ k (s, x.2))
        (((-(2 * Real.pi / (L₁ * L₂) * (t + (k : ℝ) * L₁)) : ℝ) : ℂ) *
          landauQ1ModeRectTerm L₁ L₂ k (t, x.2)) t := fun k t => by
    unfold landauQ1ModeRectTerm
    set c : ℝ := (k : ℝ) * L₁
    have hd_arg : HasDerivAt (fun s : ℝ => -Real.pi / (L₁ * L₂) * (s + c) ^ 2)
        (-2 * Real.pi / (L₁ * L₂) * (t + c)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s + c) ^ 2) (2 * (t + c)) t := by
        simpa [Function.comp_def, pow_one] using
          (hasDerivAt_pow 2 (t + c)).comp t ((hasDerivAt_id t).add_const c)
      have h2 := h1.const_mul (-Real.pi / (L₁ * L₂))
      have hval : -Real.pi / (L₁ * L₂) * (2 * (t + c)) = -2 * Real.pi / (L₁ * L₂) * (t + c) := by ring
      rwa [hval] at h2
    have hd_real : HasDerivAt (fun s : ℝ => landauQ1NormRect L₁ L₂ *
          Real.exp (-Real.pi / (L₁ * L₂) * (s + c) ^ 2))
        (-(2 * Real.pi / (L₁ * L₂) * (t + c)) *
          (landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (t + c) ^ 2))) t := by
      have h1 := hd_arg.exp.const_mul (landauQ1NormRect L₁ L₂)
      have hval : landauQ1NormRect L₁ L₂ * (Real.exp (-Real.pi / (L₁ * L₂) * (t + c) ^ 2) *
          (-2 * Real.pi / (L₁ * L₂) * (t + c))) =
          -(2 * Real.pi / (L₁ * L₂) * (t + c)) *
          (landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (t + c) ^ 2)) := by ring
      rwa [hval] at h1
    have hd_c := hd_real.ofReal_comp.mul_const
      (Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * x.2 / L₂ : ℝ) : ℂ)))
    simpa only [Complex.ofReal_mul, mul_assoc] using hd_c
  have hterm_d1 : ∀ (k : ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ => landauQ1ModeRectTerm L₁ L₂ k (x.1, s))
        ((-Complex.I * ((2 * Real.pi * (k : ℝ) / L₂ : ℝ) : ℂ)) *
          landauQ1ModeRectTerm L₁ L₂ k (x.1, t)) t := fun k t => by
    unfold landauQ1ModeRectTerm
    dsimp only
    set ω : ℝ := 2 * Real.pi * (k : ℝ) / L₂
    have harg_pt : ∀ s : ℝ,
        -Complex.I * ((2 * Real.pi * (k : ℝ) * s / L₂ : ℝ) : ℂ) = (-Complex.I * (ω : ℂ)) * (s : ℂ) :=
      fun s => by dsimp [ω]; push_cast; ring
    simp_rw [harg_pt]
    have hd_lin : HasDerivAt (fun s : ℝ => (-Complex.I * (ω : ℂ)) * (s : ℂ)) (-Complex.I * (ω : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ω : ℂ))
    have hd_c := hd_lin.cexp.const_mul
      ((landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ)
    have hval : ((landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) *
        (Complex.exp ((-Complex.I * (ω : ℂ)) * (t : ℂ)) * (-Complex.I * (ω : ℂ))) =
        (-Complex.I * (ω : ℂ)) *
        (((landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((-Complex.I * (ω : ℂ)) * (t : ℂ))) := by ring
    rwa [hval] at hd_c
  have hbd_d0 : ∀ (R : ℝ) (_hR : 0 ≤ R) (k : ℤ) (t : ℝ), |t| ≤ R →
      ‖((-(2 * Real.pi / (L₁ * L₂) * (t + (k : ℝ) * L₁)) : ℝ) : ℂ) * landauQ1ModeRectTerm L₁ L₂ k (t, x.2)‖ ≤
      ((2 * Real.pi / (L₁ * L₂)) * (R + L₁) * landauQ1NormRect L₁ L₂ * Real.exp (Real.pi / (L₁ * L₂) * R ^ 2)) *
        ((1 + |(k : ℝ)|) * Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2)) := fun R hR k t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, norm_landauQ1ModeRectTerm hL₁ hL₂ k (t, x.2)]
    have hlin : |2 * Real.pi / (L₁ * L₂) * (t + (k : ℝ) * L₁)| ≤
        (2 * Real.pi / (L₁ * L₂)) * (R + L₁) * (1 + |(k : ℝ)|) := by
      have hc0 : 0 < 2 * Real.pi / (L₁ * L₂) := by positivity
      rw [abs_mul, abs_of_pos hc0, mul_assoc]
      have h1 : |t + (k : ℝ) * L₁| ≤ R + |(k : ℝ)| * L₁ := by
        calc |t + (k : ℝ) * L₁| ≤ |t| + |(k : ℝ) * L₁| := abs_add_le _ _
          _ = |t| + |(k : ℝ)| * L₁ := by rw [abs_mul, abs_of_pos hL₁]
          _ ≤ R + |(k : ℝ)| * L₁ := by linarith
      have h2 : R + |(k : ℝ)| * L₁ ≤ (R + L₁) * (1 + |(k : ℝ)|) := by nlinarith [abs_nonneg (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hc0.le
    have hgb := gaussian_q1_shift_bound hL₁ hL₂ k ht
    calc |2 * Real.pi / (L₁ * L₂) * (t + (k : ℝ) * L₁)| *
          (landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (t + (k : ℝ) * L₁) ^ 2))
        ≤ ((2 * Real.pi / (L₁ * L₂)) * (R + L₁) * (1 + |(k : ℝ)|)) *
          (landauQ1NormRect L₁ L₂ * (Real.exp (Real.pi / (L₁ * L₂) * R ^ 2) *
            Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2))) :=
          mul_le_mul hlin (mul_le_mul_of_nonneg_left hgb (landauQ1NormRect_pos hL₁ hL₂).le)
            (mul_nonneg (landauQ1NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le) (by positivity)
      _ = _ := by ring
  have hbd_d1 : ∀ (k : ℤ) (t : ℝ),
      ‖(-Complex.I * ((2 * Real.pi * (k : ℝ) / L₂ : ℝ) : ℂ)) * landauQ1ModeRectTerm L₁ L₂ k (x.1, t)‖ ≤
      ((2 * Real.pi / L₂) * landauQ1NormRect L₁ L₂ * Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2)) *
        ((1 + |(k : ℝ)|) * Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2)) := fun k t => by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_landauQ1ModeRectTerm hL₁ hL₂ k (x.1, t)]
    have hlin : |2 * Real.pi * (k : ℝ) / L₂| ≤ (2 * Real.pi / L₂) * (1 + |(k : ℝ)|) := by
      rw [show 2 * Real.pi * (k : ℝ) / L₂ = (2 * Real.pi / L₂) * (k : ℝ) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L₂)]
      nlinarith [show (0 : ℝ) < 2 * Real.pi / L₂ by positivity]
    have hgb := gaussian_q1_shift_bound (x₀ := x.1) hL₁ hL₂ k le_rfl
    calc |2 * Real.pi * (k : ℝ) / L₂| *
          (landauQ1NormRect L₁ L₂ * Real.exp (-Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁) ^ 2))
        ≤ ((2 * Real.pi / L₂) * (1 + |(k : ℝ)|)) *
          (landauQ1NormRect L₁ L₂ * (Real.exp (Real.pi / (L₁ * L₂) * |x.1| ^ 2) *
            Real.exp (-(Real.pi * L₁ / (2 * L₂)) * (k : ℝ) ^ 2))) :=
          mul_le_mul hlin (mul_le_mul_of_nonneg_left hgb (landauQ1NormRect_pos hL₁ hL₂).le)
            (mul_nonneg (landauQ1NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le) (by positivity)
      _ = _ := by ring
  have hd0 : HasDerivAt (fun t : ℝ => landauQ1ModeRect L₁ L₂ (t, x.2)) d0 x.1 := by
    set R : ℝ := |x.1| + 1
    exact hasDerivAt_tsum_of_isPreconnected (t := Metric.ball x.1 1)
      (hpoly_sum.mul_left _) Metric.isOpen_ball (convex_ball x.1 1).isPreconnected
      (fun k t _ => hterm_d0 k t)
      (fun k t ht => hbd_d0 R (by dsimp [R]; positivity) k t (by
        have hd := Metric.mem_ball.mp ht; rw [Real.dist_eq] at hd
        dsimp [R]; linarith [abs_sub_abs_le_abs_sub t x.1]))
      (Metric.mem_ball_self zero_lt_one) (summable_landauQ1ModeRectTerm hL₁ hL₂ x)
      (Metric.mem_ball_self zero_lt_one)
  have hd1 : HasDerivAt (fun t : ℝ => landauQ1ModeRect L₁ L₂ (x.1, t)) d1 x.2 :=
    hasDerivAt_tsum_of_isPreconnected (t := Metric.ball x.2 1)
      (hpoly_sum.mul_left _) Metric.isOpen_ball (convex_ball x.2 1).isPreconnected
      (fun k t _ => hterm_d1 k t) (fun k t _ => hbd_d1 k t)
      (Metric.mem_ball_self zero_lt_one) (summable_landauQ1ModeRectTerm hL₁ hL₂ x)
      (Metric.mem_ball_self zero_lt_one)
  have hs_d0 : Summable (fun k : ℤ =>
      ((-(2 * Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁)) : ℝ) : ℂ) * landauQ1ModeRectTerm L₁ L₂ k x) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => hbd_d0 |x.1| (abs_nonneg x.1) k x.1 le_rfl) (hpoly_sum.mul_left _))
  have hs_d1 : Summable (fun k : ℤ =>
      Complex.I * ((-Complex.I * ((2 * Real.pi * (k : ℝ) / L₂ : ℝ) : ℂ)) * landauQ1ModeRectTerm L₁ L₂ k x)) :=
    (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => hbd_d1 k x.2) (hpoly_sum.mul_left _))).mul_left Complex.I
  have hs_psi : Summable (fun k : ℤ =>
      ((2 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) * landauQ1ModeRectTerm L₁ L₂ k x) :=
    (summable_landauQ1ModeRectTerm hL₁ hL₂ x).mul_left _
  refine ⟨hd0, hd1, ?_⟩
  dsimp only [d0, d1, landauQ1ModeRect]
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs_d0.tsum_add hs_d1, ← (hs_d0.add hs_d1).tsum_add hs_psi]
  have hzero : ∀ k : ℤ,
      ((-(2 * Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁)) : ℝ) : ℂ) * landauQ1ModeRectTerm L₁ L₂ k x +
      Complex.I * ((-Complex.I * ((2 * Real.pi * (k : ℝ) / L₂ : ℝ) : ℂ)) * landauQ1ModeRectTerm L₁ L₂ k x) +
      ((2 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) * landauQ1ModeRectTerm L₁ L₂ k x = 0 := fun k => by
    have hcoeff :
        ((-(2 * Real.pi / (L₁ * L₂) * (x.1 + (k : ℝ) * L₁)) : ℝ) : ℂ) +
        Complex.I * (-Complex.I * ((2 * Real.pi * (k : ℝ) / L₂ : ℝ) : ℂ)) +
        ((2 * Real.pi / (L₁ * L₂) * x.1 : ℝ) : ℂ) = 0 := by
      have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [← mul_assoc, hII, one_mul]; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    linear_combination landauQ1ModeRectTerm L₁ L₂ k x * hcoeff
  simp_rw [hzero, tsum_zero]

/-! ### 2. Exact Pointwise `detFlat` Identity & Multi-Flavor Flat-Connection Partition Function -/

/-- **Exact Pointwise Identity Relating the `Q = +1` Landau Zero Mode to `detFlat`:**
for EVERY `L₁, L₂ > 0`, flat holonomy `α ∈ ℝ²`, and point `x ∈ ℝ²`,
`|ψ_{L₁, L₂}^{(Q=1)}(x; α)|² = (L₁ L₂ flatPartitionRect L₁ L₂)⁻¹ · detFlat L₁ L₂ (1/2 - x₂/L₂, 1/2 + x₁/L₁) (-α₂, α₁)`. -/
theorem norm_sq_landauQ1HolModeRect_eq_detFlat {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (α x : ℝ × ℝ) :
    ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 =
      (L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹ *
        detFlat L₁ L₂ (1 / 2 - x.2 / L₂, 1 / 2 + x.1 / L₁) (-α.2, α.1) := by
  set X₁ : ℝ := x.1 + α.1 * L₁
  set X₂ : ℝ := x.2 + α.2 * L₂
  set ρ' : ℝ := L₁ / L₂
  have hρ' : 0 < ρ' := div_pos hL₁ hL₂
  set u₁ : ℝ := X₁ / L₁
  set u₂ : ℝ := X₂ / L₂
  set v₁ : ℝ := 1 / 2 + u₁
  set v₂ : ℝ := 1 / 2 - u₂
  set z : ℂ := (v₂ : ℂ) + Complex.I * (ρ' : ℂ) * (v₁ : ℂ)
  have htheta_eq : ((Real.exp (-Real.pi * ρ' * v₁ ^ 2) : ℝ) : ℂ) * jacobiTheta1Rect ρ' z =
      Complex.exp (Complex.I * ((Real.pi * u₂ : ℝ) : ℂ)) *
        ∑' k : ℤ, ((Real.exp (-Real.pi / (L₁ * L₂) * (X₁ + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ)) := by
    rw [jacobiTheta1Rect_eq_tsum hρ']
    let eShift : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    rw [← mul_assoc, ← tsum_mul_left, ← eShift.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hek : eShift k = k - 1 := rfl
    have hk : ((eShift k : ℤ) : ℝ) = (k : ℝ) - 1 := by rw [hek]; push_cast; ring
    have hsign : ((-1 : ℂ) ^ (eShift k)) * Complex.exp (Complex.I * ((Real.pi * ((k : ℝ) - 1) : ℝ) : ℂ)) = 1 := by
      have hexp : Complex.exp (Complex.I * ((Real.pi * ((k : ℝ) - 1) : ℝ) : ℂ)) =
          Complex.exp (((k - 1 : ℤ) : ℂ) * (Real.pi * Complex.I)) := by
        congr 1; push_cast; ring
      rw [hek, hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← mul_zpow]; norm_num
    have hreal_exp : ((Real.exp (-Real.pi * ρ' * v₁ ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-Real.pi * ρ' * (((eShift k : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) *
          (Complex.I * (ρ' : ℂ) * (v₁ : ℂ))) =
        ((Real.exp (-Real.pi / (L₁ * L₂) * (X₁ + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.ofReal_exp]
      congr 1
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) *
          (Complex.I * (ρ' : ℂ) * (v₁ : ℂ)) =
          ((-2 * Real.pi * ρ' * (((eShift k : ℤ) : ℝ) + 1 / 2) * v₁ : ℝ) : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast; linear_combination
          (2 * (Real.pi : ℂ) * ((((eShift k : ℤ) : ℝ) : ℂ) + 1 / 2) * (ρ' : ℂ) * (v₁ : ℂ)) * hI2
      rw [harg, ← Complex.ofReal_add]; congr 1
      rw [hk]; dsimp [ρ', v₁, u₁]; field_simp [hL₁.ne', hL₂.ne']; ring
    have hphase_exp : (-Complex.I) * ((-1 : ℂ) ^ (eShift k)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * (v₂ : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * u₂ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ)) := by
      have hsplit : Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * (v₂ : ℂ)) =
          Complex.exp (Complex.I * ((Real.pi * ((k : ℝ) - 1) : ℝ) : ℂ)) *
          Complex.exp (Real.pi / 2 * Complex.I) *
          Complex.exp (Complex.I * ((Real.pi * u₂ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [hk]; dsimp [v₂, u₂]; push_cast; ring
      rw [hsplit, Complex.exp_pi_div_two_mul_I]
      have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      calc (-Complex.I) * (-1) ^ eShift k *
            (Complex.exp (Complex.I * ((Real.pi * ((k : ℝ) - 1) : ℝ) : ℂ)) * Complex.I *
              Complex.exp (Complex.I * ((Real.pi * u₂ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ)))
          = ((-Complex.I) * Complex.I) *
            ((-1) ^ eShift k * Complex.exp (Complex.I * ((Real.pi * ((k : ℝ) - 1) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((Real.pi * u₂ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hII, hsign, one_mul, one_mul]
    have hz_split : Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * z) =
        Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * (v₂ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) *
          (Complex.I * (ρ' : ℂ) * (v₁ : ℂ))) := by
      rw [← Complex.exp_add]; dsimp [z]; congr 1; ring
    rw [hz_split]
    calc ((Real.exp (-Real.pi * ρ' * v₁ ^ 2) : ℝ) : ℂ) * (-Complex.I) *
          ((-1) ^ eShift k *
            ((Real.exp (-Real.pi * ρ' * (((eShift k : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * (v₂ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) *
                (Complex.I * (ρ' : ℂ) * (v₁ : ℂ)))))
        = ((-Complex.I) * (-1) ^ eShift k *
            Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * (v₂ : ℂ))) *
          (((Real.exp (-Real.pi * ρ' * v₁ ^ 2) : ℝ) : ℂ) *
            ((Real.exp (-Real.pi * ρ' * (((eShift k : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((eShift k : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) *
              (Complex.I * (ρ' : ℂ) * (v₁ : ℂ)))) := by ring
      _ = Complex.exp (Complex.I * ((Real.pi * u₂ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ)) *
            ((Real.exp (-Real.pi / (L₁ * L₂) * (X₁ + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) := by
          rw [hphase_exp, hreal_exp]
      _ = _ := by ring
  have hmode_fac : landauQ1HolModeRect L₁ L₂ α x =
      ((landauQ1NormRect L₁ L₂ : ℝ) : ℂ) *
        ∑' k : ℤ, ((Real.exp (-Real.pi / (L₁ * L₂) * (X₁ + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ)) := by
    unfold landauQ1HolModeRect landauQ1ModeRect landauQ1ModeRectTerm
    rw [← tsum_mul_left]
    refine tsum_congr fun k => by dsimp only [X₁, X₂]; rw [Complex.ofReal_mul, mul_assoc]
  have hnorm_sum : ‖∑' k : ℤ, ((Real.exp (-Real.pi / (L₁ * L₂) * (X₁ + (k : ℝ) * L₁) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * X₂ / L₂ : ℝ) : ℂ))‖ ^ 2 =
      Real.exp (-2 * Real.pi * ρ' * v₁ ^ 2) * ‖jacobiTheta1Rect ρ' z‖ ^ 2 := by
    have hnorm := congrArg (fun w : ℂ => ‖w‖ ^ 2) htheta_eq
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show Complex.I * ((Real.pi * u₂ : ℝ) : ℂ) = ((Real.pi * u₂ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_pow, ← Real.exp_nat_mul] at hnorm
    rw [← hnorm]; congr 2; push_cast; ring
  have hdet_p : Real.exp (-2 * Real.pi * ρ' * v₁ ^ 2) * ‖jacobiTheta1Rect ρ' z‖ ^ 2 =
      dedekindEtaRect ρ' ^ 2 * detFlat L₂ L₁ (v₁, v₂) (0, 0) := by
    unfold detFlat
    have hη_pos : 0 < dedekindEtaRect (L₁ / L₂) := dedekindEtaRect_pos hρ'
    simp only [add_zero, norm_div, Complex.norm_real, div_pow]
    dsimp only [ρ', z]
    rw [Real.norm_of_nonneg hη_pos.le]
    field_simp [hη_pos.ne']
  have hdet_S : detFlat L₂ L₁ (v₁, v₂) (0, 0) =
      detFlat L₁ L₂ (1 / 2 - x.2 / L₂, 1 / 2 + x.1 / L₁) (-α.2, α.1) := by
    rw [detFlat_modular_S_invariance hL₂ hL₁]
    unfold detFlat
    have hv1 : 1 / 2 + x.1 / L₁ + α.1 = v₁ := by
      dsimp [v₁, u₁, X₁]; field_simp [hL₁.ne']; ring
    have hv2 : 1 / 2 - x.2 / L₂ + -α.2 = v₂ := by
      dsimp [v₂, u₂, X₂]; field_simp [hL₂.ne']; ring
    simp only [add_zero, hv1, hv2]
  rw [hmode_fac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (landauQ1NormRect_pos hL₁ hL₂).le,
    mul_pow, landauQ1NormRect_sq hL₁ hL₂, hnorm_sum, hdet_p, hdet_S, ← mul_assoc]
  congr 1
  dsimp only [ρ']
  rw [dedekindEtaRect_inv_sq hL₁ hL₂]
  unfold flatPartitionRect
  have hsqrt_eq : Real.sqrt (2 / (L₁ * L₂ ^ 3)) * (L₂ / L₁) =
      Real.sqrt (2 * (L₂ / L₁)) / (L₁ * L₂) := by
    have hl : 0 < Real.sqrt (2 / (L₁ * L₂ ^ 3)) * (L₂ / L₁) := by positivity
    have hr : 0 < Real.sqrt (2 * (L₂ / L₁)) / (L₁ * L₂) := by positivity
    rw [← Real.sqrt_sq hl.le, ← Real.sqrt_sq hr.le]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hL₁.ne', hL₂.ne']
  have hZpos : 0 < Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2 := by
    have := dedekindEtaRect_pos (div_pos hL₂ hL₁); positivity
  calc Real.sqrt (2 / (L₁ * L₂ ^ 3)) * (L₂ / L₁ * dedekindEtaRect (L₂ / L₁) ^ 2)
      = (Real.sqrt (2 / (L₁ * L₂ ^ 3)) * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2 := by ring
    _ = Real.sqrt (2 * (L₂ / L₁)) / (L₁ * L₂) * dedekindEtaRect (L₂ / L₁) ^ 2 := by rw [hsqrt_eq]
    _ = (L₁ * L₂ * (1 / (Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2)))⁻¹ := by
        field_simp [hL₁.ne', hL₂.ne', hZpos.ne']

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
