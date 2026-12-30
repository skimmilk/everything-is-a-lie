/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.LandauZeroModes
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.PhysHermite

/-!
# Continuum Higher Landau-Level Eigenfunctions of `diracOp2E` on `T²`

Constructs the orthonormal tower of continuum higher Landau-level scalar modes
`landauMode Q n j` (`n : ℕ`, `j ∈ Fin |Q|`) on the unit torus `T²` in constant-curvature flux
sector `Q ∈ ℤ \ {0}` (orthonormality is proved here; `L²` density/completeness of their span is
not proved), and proves that the continuum 2D Euclidean Dirac operator
`diracOp2E e (fluxGaugeField e Q)` acts on them by the exact raising/lowering ladder relations
with eigenvalues `±√(4π |Q| n)`:

1. **Higher Landau-Level Modes (`landauNormConst`, `landauModeTerm`, `landauMode`):** proves
   `n = 0` reproduces `(2|Q|)^{1/4} landauZeroMode Q j`, exact `x₁`-periodicity, exact magnetic
   `x₀`-cocycle periodicity `fluxTransitionCocycle Q (x 1)`, and exact `L²([0, 1]²)`
   orthonormality `⟨landauMode Q m j, landauMode Q n l⟩ = δ_{m, n} δ_{j, l}`.
2. **Exact Continuum Dirac Ladder Action (`landauMode_ladder_pdes`):** differentiates the
   `ℤ`-series term-by-term via `hasFDerivAt_tsum_of_isPreconnected` and proves the exact
   continuum PDEs:
   - `(∂₀ + s · i ∂₁ + 2π |Q| x₀) ψ_{Q, 0, j} = 0`,
   - `(∂₀ + s · i ∂₁ + 2π |Q| x₀) ψ_{Q, n+1, j} = √(4π |Q| (n+1)) ψ_{Q, n, j}`,
   - `(∂₀ - s · i ∂₁ - 2π |Q| x₀) ψ_{Q, n, j} = -√(4π |Q| (n+1)) ψ_{Q, n+1, j}`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Higher Landau-Level Wavefunctions on `T²` & Magnetic Periodicity -/

/-- Normalization factor `c_n(Q) = (2|Q|)^{1/4} / √(2^n n!)` giving unit `L²([0, 1]²)` norm. -/
def landauNormConst (Q : ℤ) (n : ℕ) : ℝ :=
  (2 * (Q.natAbs : ℝ)) ^ (1 / 4 : ℝ) / Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ))

lemma landauNormConst_pos {Q : ℤ} (hQ : Q ≠ 0) (n : ℕ) : 0 < landauNormConst Q n := by
  unfold landauNormConst
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  have hf : (0 : ℝ) < (2 : ℝ) ^ n * (n.factorial : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hf)

/-- Single `k`-th Gaussian-Hermite-Fourier term of the `n`-th Landau level mode on `T²`. -/
def landauModeTerm (Q : ℤ) (n : ℕ) (j : Fin Q.natAbs) (k : ℤ) (x : Fin 2 → ℝ) : ℂ :=
  let q : ℝ := (Q.natAbs : ℝ)
  let ξ : ℝ := Real.sqrt (2 * Real.pi * q) * (x 0 + (k : ℝ) + (j.1 : ℝ) / q)
  ((landauNormConst Q n * physHermite n ξ *
    Real.exp (-Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) : ℝ) : ℂ) *
  Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ))

/-- Normalized `n`-th Landau level scalar wavefunction `ψ_{Q, n, j}(x)` on `T²`. -/
def landauMode (Q : ℤ) (n : ℕ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) : ℂ :=
  ∑' k : ℤ, landauModeTerm Q n j k x

/-- At `n = 0`, `landauMode Q 0 j` is `(2|Q|)^{1/4} landauZeroMode Q j`. -/
theorem landauMode_zero_eq (Q : ℤ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    landauMode Q 0 j x = (((2 * (Q.natAbs : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * landauZeroMode Q j x := by
  unfold landauMode landauZeroMode; rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold landauModeTerm landauZeroTerm landauNormConst
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, div_one,
    physHermite_zero, Complex.ofReal_mul, mul_assoc]

theorem norm_landauModeTerm (Q : ℤ) (n : ℕ) (j : Fin Q.natAbs) (k : ℤ) (x : Fin 2 → ℝ) :
    let q : ℝ := (Q.natAbs : ℝ)
    let ξ : ℝ := Real.sqrt (2 * Real.pi * q) * (x 0 + (k : ℝ) + (j.1 : ℝ) / q)
    ‖landauModeTerm Q n j k x‖ =
      |landauNormConst Q n * physHermite n ξ| *
        Real.exp (-Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) := by
  intro q ξ
  unfold landauModeTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ) =
      ((-(2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * x 1) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem summable_landauModeTerm {Q : ℤ} (hQ : Q ≠ 0) (n : ℕ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    Summable (fun k : ℤ => landauModeTerm Q n j k x) := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  obtain ⟨Cn, hCn, hn⟩ := abs_physHermite_le n
  let q : ℝ := (Q.natAbs : ℝ)
  let c : ℝ := x 0 + (j.1 : ℝ) / q
  let s : ℝ := Real.sqrt (2 * Real.pi * q)
  have hbd : ∀ k : ℤ, ‖landauModeTerm Q n j k x‖ ≤
      (|landauNormConst Q n| * Cn * (1 + s * |c| + s) ^ n * Real.exp (Real.pi * q * c ^ 2)) *
        ((1 + |(k : ℝ)|) ^ n * Real.exp (-(Real.pi * q / 2) * (k : ℝ) ^ 2)) := fun k => by
    rw [norm_landauModeTerm, abs_mul]
    have hxi : 1 + |s * (x 0 + (k : ℝ) + (j.1 : ℝ) / q)| ≤ (1 + s * |c| + s) * (1 + |(k : ℝ)|) := by
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have h1 : |s * (c + (k : ℝ))| ≤ s * |c| + s * |(k : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hs_nn]
        exact (mul_le_mul_of_nonneg_left (abs_add_le c (k : ℝ)) hs_nn).trans_eq (mul_add _ _ _)
      have hpos : 0 ≤ s * |c| * |(k : ℝ)| := by positivity
      rw [show x 0 + (k : ℝ) + (j.1 : ℝ) / q = c + (k : ℝ) by dsimp [c]; ring]
      nlinarith [abs_nonneg (k : ℝ), abs_nonneg c, hs_nn, hpos, h1]
    have hH : |physHermite n (s * (x 0 + (k : ℝ) + (j.1 : ℝ) / q))| ≤
        Cn * (1 + s * |c| + s) ^ n * (1 + |(k : ℝ)|) ^ n := by
      refine (hn _).trans ?_; rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxi n) hCn.le
    have hsq : -Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2 ≤
        -(Real.pi * q / 2) * (k : ℝ) ^ 2 + Real.pi * q * c ^ 2 := by
      have h1 : (c + (k : ℝ)) ^ 2 ≥ (k : ℝ) ^ 2 / 2 - c ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) / 2 + c)]
      have hpq : 0 < Real.pi * q := mul_pos Real.pi_pos hq
      rw [show x 0 + (k : ℝ) + (j.1 : ℝ) / q = c + (k : ℝ) by dsimp [c]; ring]
      nlinarith [hpq, h1]
    have hexp := (Real.exp_le_exp.mpr hsq).trans_eq (Real.exp_add _ _)
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hH (abs_nonneg (landauNormConst Q n))) hexp
      (Real.exp_pos _).le (by positivity)
    exact hstep.trans_eq (by ring)
  exact Summable.of_norm (((summable_poly_exp_neg_sq (by positivity : 0 < Real.pi * q / 2) n).mul_left _).of_nonneg_of_le
    (fun _ => norm_nonneg _) hbd)

/-- Exact `x₁`-periodicity `ψ_{Q, n, j}(x + e₁) = ψ_{Q, n, j}(x)`. -/
theorem landauMode_periodic_x1 (Q : ℤ) (n : ℕ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    landauMode Q n j (x + eBasis2D 1) = landauMode Q n j x := by
  unfold landauMode; refine tsum_congr fun k => ?_; dsimp only [landauModeTerm]
  have hx0 : (x + eBasis2D 1) 0 = x 0 := by simp [eBasis2D]
  have hx1 : (x + eBasis2D 1) 1 = x 1 + 1 := by simp [eBasis2D]
  rw [hx0, hx1]; congr 1
  let m : ℤ := -(if 0 < Q then (1 : ℤ) else -1) * ((Q.natAbs : ℤ) * k + (j.1 : ℤ))
  have hsplit : -Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (k : ℝ) + (j.1 : ℝ)) * (x 1 + 1) : ℝ) : ℂ) =
      -Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (k : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ) +
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [m, fluxSign]; split_ifs <;>
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] <;> ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact magnetic `x₀`-periodicity `ψ_{Q, n, j}(x + e₀) = fluxTransitionCocycle Q (x 1) * ψ_{Q, n, j}(x)`. -/
theorem landauMode_magnetic_x0 (Q : ℤ) (n : ℕ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    landauMode Q n j (x + eBasis2D 0) = fluxTransitionCocycle (Q : ℝ) (x 1) * landauMode Q n j x := by
  unfold landauMode; rw [← tsum_mul_left]
  let e : ℤ ≃ ℤ := Equiv.addRight (-1 : ℤ)
  rw [← e.tsum_eq]; refine tsum_congr fun k => ?_
  have he : ((e k : ℤ) : ℝ) = (k : ℝ) - 1 := by simp [e, sub_eq_add_neg]
  have hx0 : (x + eBasis2D 0) 0 = x 0 + 1 := by simp [eBasis2D]
  have hx1 : (x + eBasis2D 0) 1 = x 1 := by simp [eBasis2D]
  dsimp only [landauModeTerm, fluxTransitionCocycle]
  rw [hx0, hx1, he, show x 0 + 1 + ((k : ℝ) - 1) + (j.1 : ℝ) / (Q.natAbs : ℝ) =
    x 0 + (k : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) by ring, mul_left_comm, ← Complex.exp_add]
  congr 2
  have hfq : ((fluxSign Q : ℝ) : ℂ) * ((Q.natAbs : ℝ) : ℂ) = (Q : ℂ) := by
    rw [← Complex.ofReal_mul, fluxSign_mul_natAbs Q]; push_cast; rfl
  push_cast at hfq ⊢; linear_combination (2 * (Real.pi : ℂ) * Complex.I * (x 1 : ℂ)) * hfq

/-! ### 2. Exact `L²([0, 1]²)` Orthonormality of All Landau Levels -/

private lemma continuous_landauModeTerm_x1 (Q : ℤ) (n : ℕ) (j : Fin Q.natAbs) (k : ℤ) (x₀ : ℝ) :
    Continuous (fun x₁ : ℝ => landauModeTerm Q n j k ![x₀, x₁]) := by
  unfold landauModeTerm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

/-- **Exact `L²([0, 1]²)` Orthonormality of All Landau Levels:**
`∫₀¹ ∫₀¹ conj(ψ_{Q, m, j}(x₀, x₁)) ψ_{Q, n, l}(x₀, x₁) dx₁ dx₀ = δ_{m, n} δ_{j, l}`. -/
theorem landauMode_orthonormal_L2 {Q : ℤ} (hQ : Q ≠ 0) (m n : ℕ) (j l : Fin Q.natAbs) :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      conj (landauMode Q m j ![x₀, x₁]) * landauMode Q n l ![x₀, x₁]) =
      if m = n ∧ j = l then (1 : ℂ) else 0 := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  let q : ℝ := (Q.natAbs : ℝ)
  let s : ℝ := Real.sqrt (2 * Real.pi * q)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hint_cexp : ∀ k : ℤ, (∫ x₁ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x₁ : ℂ))) =
      if k = 0 then 1 else 0 := fun k => by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk]
      let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
      have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      have h1 : Complex.exp c = 1 := by
        dsimp [c]; rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      simp [h1]
  have hinner : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..1, conj (landauMode Q m j ![x₀, x₁]) * landauMode Q n l ![x₀, x₁]) =
      if j = l then
        ((∑' k : ℤ, landauNormConst Q m * landauNormConst Q n *
          physHermite m (s * (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) *
          physHermite n (s * (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) *
          Real.exp (-2 * Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) : ℝ) : ℂ)
      else 0 := fun x₀ => by
    let a : ℤ → ℝ := fun k => landauNormConst Q m * physHermite m (s * (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) *
      Real.exp (-Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2)
    let b : ℤ → ℝ := fun k => landauNormConst Q n * physHermite n (s * (x₀ + (k : ℝ) + (l.1 : ℝ) / q)) *
      Real.exp (-Real.pi * q * (x₀ + (k : ℝ) + (l.1 : ℝ) / q) ^ 2)
    have ha_sum : Summable (fun k => |a k|) :=
      ((summable_landauModeTerm hQ m j ![x₀, 0]).norm).congr fun k => by
        rw [norm_landauModeTerm]; simp only [a, s, q, Matrix.cons_val_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb_sum : Summable (fun k => |b k|) :=
      ((summable_landauModeTerm hQ n l ![x₀, 0]).norm).congr fun k => by
        rw [norm_landauModeTerm]; simp only [b, s, q, Matrix.cons_val_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hprod_sum : Summable (fun p : ℤ × ℤ => |a p.1| * |b p.2|) :=
      ha_sum.mul_of_nonneg hb_sum (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    have hexpand : ∀ x₁ : ℝ, conj (landauMode Q m j ![x₀, x₁]) * landauMode Q n l ![x₀, x₁] =
        ∑' p : ℤ × ℤ, conj (landauModeTerm Q m j p.1 ![x₀, x₁]) * landauModeTerm Q n l p.2 ![x₀, x₁] := fun x₁ => by
      unfold landauMode; rw [Complex.conj_tsum]
      exact tsum_mul_tsum_of_summable_norm ((summable_landauModeTerm hQ m j ![x₀, x₁]).norm.congr fun k =>
        (Complex.norm_conj _).symm) (summable_landauModeTerm hQ n l ![x₀, x₁]).norm
    simp_rw [hexpand]
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_tsum (f := fun (p : ℤ × ℤ) (x₁ : ℝ) =>
        conj (landauModeTerm Q m j p.1 ![x₀, x₁]) * landauModeTerm Q n l p.2 ![x₀, x₁])
        (fun p => ((Complex.continuous_conj.comp (continuous_landauModeTerm_x1 Q m j p.1 x₀)).mul
          (continuous_landauModeTerm_x1 Q n l p.2 x₀)).aestronglyMeasurable)
        (by
          have hpt : ∀ p : ℤ × ℤ, (∫⁻ x₁ in Set.Ioc (0 : ℝ) 1,
              ‖conj (landauModeTerm Q m j p.1 ![x₀, x₁]) * landauModeTerm Q n l p.2 ![x₀, x₁]‖ₑ) =
              ENNReal.ofReal (|a p.1| * |b p.2|) := fun p => by
            have hconst : ∀ x₁ : ℝ, ‖conj (landauModeTerm Q m j p.1 ![x₀, x₁]) * landauModeTerm Q n l p.2 ![x₀, x₁]‖ₑ =
                ENNReal.ofReal (|a p.1| * |b p.2|) := fun x₁ => by
              rw [← ofReal_norm, norm_mul, Complex.norm_conj, norm_landauModeTerm, norm_landauModeTerm]
              simp only [a, b, s, q, Matrix.cons_val_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
            simp_rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
          simp_rw [hpt]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod_sum]
          exact ENNReal.ofReal_ne_top)]
    have hterm : ∀ p : ℤ × ℤ,
        (∫ x₁ in Set.Ioc (0 : ℝ) 1, conj (landauModeTerm Q m j p.1 ![x₀, x₁]) * landauModeTerm Q n l p.2 ![x₀, x₁]) =
        if p.1 = p.2 ∧ j = l then ((a p.1 * b p.2 : ℝ) : ℂ) else 0 := fun p => by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      let freq : ℤ := (if 0 < Q then 1 else -1) * (((Q.natAbs : ℤ) * p.1 + (j.1 : ℤ)) - ((Q.natAbs : ℤ) * p.2 + (l.1 : ℤ)))
      have hrew : (fun x₁ : ℝ => conj (landauModeTerm Q m j p.1 ![x₀, x₁]) * landauModeTerm Q n l p.2 ![x₀, x₁]) =
          fun x₁ : ℝ => ((a p.1 * b p.2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (freq : ℂ) * (x₁ : ℂ)) := funext fun x₁ => by
        unfold landauModeTerm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
        rw [mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_mul]
        congr 2; dsimp only [freq, fluxSign]
        split_ifs <;> simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg,
          Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg,
          Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] <;> ring
      rw [hrew, intervalIntegral.integral_const_mul, hint_cexp freq]
      have hk_iff : freq = 0 ↔ p.1 = p.2 ∧ j = l := by
        dsimp only [freq]
        have hsign_ne : (if 0 < Q then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> norm_num
        rw [mul_eq_zero, or_iff_right hsign_ne, sub_eq_zero]
        refine ⟨fun heq => ?_, fun ⟨hp, hjl⟩ => by rw [hp, hjl]⟩
        have hj_lt : (j.1 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast j.2
        have hl_lt : (l.1 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast l.2
        have hq_pos : (0 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hQ
        have h1 : (Q.natAbs : ℤ) * (p.1 - p.2) = (l.1 : ℤ) - (j.1 : ℤ) := by linarith
        have hp : p.1 = p.2 := by
          by_contra hne
          have habs : (Q.natAbs : ℤ) ≤ |(Q.natAbs : ℤ) * (p.1 - p.2)| := by
            rw [abs_mul, abs_of_pos hq_pos]; nlinarith [Int.one_le_abs (sub_ne_zero.mpr hne)]
          rw [h1] at habs; have hlt : |(l.1 : ℤ) - (j.1 : ℤ)| < (Q.natAbs : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩; omega
        exact ⟨hp, Fin.ext (by rw [hp] at heq; omega)⟩
      by_cases h : p.1 = p.2 ∧ j = l
      · rw [if_pos (hk_iff.mpr h), if_pos h, mul_one]
      · rw [if_neg (mt hk_iff.mp h), if_neg h, mul_zero]
    simp_rw [hterm]
    by_cases hjl : j = l
    · subst hjl; rw [if_pos rfl]
      have hdiag : (∑' p : ℤ × ℤ, if p.1 = p.2 ∧ j = j then ((a p.1 * b p.2 : ℝ) : ℂ) else 0) =
          ∑' k : ℤ, ((a k * b k : ℝ) : ℂ) := by
        rw [(Summable.of_norm (hprod_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _))).tsum_prod'
          (fun k => summable_of_ne_finset_zero (s := {k}) fun r hr =>
            if_neg fun h => hr (Finset.mem_singleton.mpr h.1.symm))]
        refine tsum_congr fun k => ?_
        rw [tsum_eq_single k (fun r hr => if_neg fun h => hr h.1.symm), if_pos ⟨rfl, rfl⟩]
      rw [hdiag, Complex.ofReal_tsum]
      exact tsum_congr fun k => by
        dsimp only [a, b]; congr 1
        have he : Real.exp (-Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) *
            Real.exp (-Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) =
            Real.exp (-2 * Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = landauNormConst Q m * landauNormConst Q n *
              physHermite m (s * (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) *
              physHermite n (s * (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) *
              (Real.exp (-Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) *
               Real.exp (-Real.pi * q * (x₀ + (k : ℝ) + (j.1 : ℝ) / q) ^ 2)) := by ring
          _ = _ := by rw [he]
    · rw [if_neg hjl]
      exact (tsum_congr fun p => if_neg fun h => hjl h.2).trans tsum_zero
  simp_rw [hinner]
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte, and_true]
    rw [intervalIntegral.integral_ofReal]
    let g : ℝ → ℝ := fun u => landauNormConst Q m * landauNormConst Q n *
      physHermite m (s * u) * physHermite n (s * u) * Real.exp (-2 * Real.pi * q * u ^ 2)
    have hg_cont : Continuous g :=
      ((((continuous_const.mul ((continuous_physHermite m).comp (continuous_const.mul continuous_id))).mul
        ((continuous_physHermite n).comp (continuous_const.mul continuous_id)))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))
    have hg_int : Integrable g volume := by
      have h1 := (integrable_physHermite_mul_exp m n).comp_mul_left' hs_pos.ne'
      refine (h1.const_mul (landauNormConst Q m * landauNormConst Q n)).congr (Eventually.of_forall fun u => ?_)
      dsimp only [g, Function.comp_apply]
      have hs2 : -(s * u) ^ 2 = -2 * Real.pi * q * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hs2]; ring
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ =>
        Set.Ioc ((k : ℝ) + (j.1 : ℝ) / q) ((k : ℝ) + (j.1 : ℝ) / q + 1)) := by
      intro a b hab; dsimp only [Function.onFun]; rw [Set.disjoint_iff]; rintro u ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
    have hunion : (⋃ k : ℤ, Set.Ioc ((k : ℝ) + (j.1 : ℝ) / q) ((k : ℝ) + (j.1 : ℝ) / q + 1)) = Set.univ := by
      ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
      let c := (j.1 : ℝ) / q
      exact ⟨⌈u - c⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one (u - c)],
        by push_cast; linarith [Int.le_ceil (u - c)]⟩
    have hshift : ∀ k : ℤ,
        (∫ x₀ in Set.Ioc (0 : ℝ) 1, g (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) =
        ∫ u in Set.Ioc ((k : ℝ) + (j.1 : ℝ) / q) ((k : ℝ) + (j.1 : ℝ) / q + 1), g u := fun k => by
      let c : ℝ := (k : ℝ) + (j.1 : ℝ) / q
      have h1 := intervalIntegral.integral_comp_add_right (f := g) (a := (0 : ℝ)) (b := 1) c
      rw [zero_add, add_comm (1 : ℝ) c] at h1
      rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1), ← h1]
      exact intervalIntegral.integral_congr fun x₀ _ => by dsimp only [c]; ring_nf
    have htsum_eq : ∫ x₀ in Set.Ioc (0 : ℝ) 1, (∑' k : ℤ, g (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) =
        ∑' k : ℤ, ∫ x₀ in Set.Ioc (0 : ℝ) 1, g (x₀ + (k : ℝ) + (j.1 : ℝ) / q) := by
      refine integral_tsum (fun k => (hg_cont.comp ((continuous_id.add continuous_const).add continuous_const)).aestronglyMeasurable) ?_
      have hlin_shift : ∀ k : ℤ,
          (∫⁻ x₀ in Set.Ioc (0 : ℝ) 1, ‖g (x₀ + (k : ℝ) + (j.1 : ℝ) / q)‖ₑ) =
          ∫⁻ u in Set.Ioc ((k : ℝ) + (j.1 : ℝ) / q) ((k : ℝ) + (j.1 : ℝ) / q + 1), ‖g u‖ₑ := fun k => by
        let c : ℝ := (k : ℝ) + (j.1 : ℝ) / q
        have h1 : (∫⁻ x₀ in Set.Ioc (0 : ℝ) 1, ‖g (x₀ + c)‖ₑ) =
            ∫⁻ u in Set.Ioc c (c + 1), ‖g u‖ₑ := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
            ← MeasureTheory.lintegral_add_right_eq_self ((Set.Ioc c (c + 1)).indicator fun u => ‖g u‖ₑ) c]
          refine lintegral_congr fun x₀ => ?_
          by_cases hx : x₀ ∈ Set.Ioc (0 : ℝ) 1
          · have hxc : x₀ + c ∈ Set.Ioc c (c + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxc]
          · have hxc : x₀ + c ∉ Set.Ioc c (c + 1) := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxc]
        simpa [c, add_assoc] using h1
      simp_rw [hlin_shift]
      rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion, Measure.restrict_univ]
      exact hg_int.2.ne
    have hfold : ∫ x₀ in (0 : ℝ)..1, (∑' k : ℤ, g (x₀ + (k : ℝ) + (j.1 : ℝ) / q)) = ∫ u : ℝ, g u := by
      rw [intervalIntegral.integral_of_le zero_le_one, htsum_eq]
      simp_rw [hshift]
      rw [← integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rw [hunion]; exact hg_int.integrableOn),
        hunion, setIntegral_univ]
    have hval : ∫ u : ℝ, g u = if m = n then 1 else 0 := by
      have hsub : ∫ u : ℝ, g u =
          landauNormConst Q m * landauNormConst Q n * s⁻¹ *
            ∫ ξ : ℝ, physHermite m ξ * physHermite n ξ * Real.exp (-(ξ ^ 2)) := by
        have h1 := Measure.integral_comp_mul_left (g := fun ξ : ℝ => physHermite m ξ * physHermite n ξ * Real.exp (-(ξ ^ 2))) s
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)] at h1
        have hrew : (fun u : ℝ => g u) = fun u => (landauNormConst Q m * landauNormConst Q n) *
            (physHermite m (s * u) * physHermite n (s * u) * Real.exp (-((s * u) ^ 2))) := funext fun u => by
          dsimp [g]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring_nf
        rw [hrew, integral_const_mul, h1]; ring
      rw [hsub, integral_physHermite_mul_exp_neg_sq m n]
      by_cases hmn : m = n
      · subst hmn; rw [if_pos rfl, if_pos rfl]; unfold landauNormConst
        have hq2 : 0 < 2 * q := by positivity
        have hf : 0 < (2 : ℝ) ^ m * (m.factorial : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos m))
        have hrpow : (2 * q) ^ (1 / 4 : ℝ) * (2 * q) ^ (1 / 4 : ℝ) = Real.sqrt (2 * q) := by
          rw [← Real.rpow_add hq2, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        have hs_eq : s = Real.sqrt (2 * q) * Real.sqrt Real.pi := by
          dsimp [s]; rw [← Real.sqrt_mul hq2.le]; congr 1; ring
        have hsq_f : Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
            (2 : ℝ) ^ m * (m.factorial : ℝ) := Real.mul_self_sqrt hf.le
        have hne1 : Real.sqrt (2 * q) ≠ 0 := (Real.sqrt_pos.mpr hq2).ne'
        have hne2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hne3 : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := hf.ne'
        calc ((2 * q) ^ (1 / 4 : ℝ) / Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
              ((2 * q) ^ (1 / 4 : ℝ) / Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ))) * s⁻¹ *
              ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi)
            = ((2 * q) ^ (1 / 4 : ℝ) * (2 * q) ^ (1 / 4 : ℝ)) /
              (Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
              s⁻¹ * ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) := by ring
          _ = Real.sqrt (2 * q) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (Real.sqrt (2 * q) * Real.sqrt Real.pi)⁻¹ *
              ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) := by rw [hrpow, hsq_f, hs_eq]
          _ = 1 := by field_simp [hne1, hne2, hne3]
      · rw [if_neg hmn, if_neg hmn, mul_zero]
    have hfold_c : ((∫ x₀ in (0 : ℝ)..1, ∑' k : ℤ, g (x₀ + (k : ℝ) + (j.1 : ℝ) / q) : ℝ) : ℂ) =
        if m = n then (1 : ℂ) else 0 := by rw [hfold, hval]; split_ifs <;> simp
    simpa [g] using hfold_c
  · simp [hjl]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
