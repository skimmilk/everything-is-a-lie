/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.LandauHigherLevels

/-!
# Exact Continuum Dirac Ladder PDEs for Higher Landau Levels on `T²`

Differentiates the `ℤ`-series `landauMode Q n j` term-by-term via
`hasFDerivAt_tsum_of_isPreconnected` and proves the exact continuum raising and lowering
ladder PDEs:
- `(∂₀ + s · i ∂₁ + 2π |Q| x₀) ψ_{Q, 0, j} = 0`,
- `(∂₀ + s · i ∂₁ + 2π |Q| x₀) ψ_{Q, n+1, j} = √(4π |Q| (n+1)) ψ_{Q, n, j}`,
- `(∂₀ - s · i ∂₁ - 2π |Q| x₀) ψ_{Q, n, j} = -√(4π |Q| (n+1)) ψ_{Q, n+1, j}`,
where `s = fluxSign Q`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

private lemma hasFDerivAt_and_summable_landauMode {Q : ℤ} (hQ : Q ≠ 0) (n : ℕ)
    (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    let q : ℝ := (Q.natAbs : ℝ)
    let s : ℝ := Real.sqrt (2 * Real.pi * q)
    let L0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    let L1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    let d0 : ℤ → (Fin 2 → ℝ) → ℂ := fun k y =>
      let ξ := s * (y 0 + (k : ℝ) + (j.1 : ℝ) / q)
      let hp := if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) ξ
      ((landauNormConst Q n * (s * hp - 2 * Real.pi * q * (y 0 + (k : ℝ) + (j.1 : ℝ) / q) * physHermite n ξ) *
        Real.exp (-Real.pi * q * (y 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ))
    let d1 : ℤ → (Fin 2 → ℝ) → ℂ := fun k y =>
      landauModeTerm Q n j k y * (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ))
    HasFDerivAt (landauMode Q n j) (∑' k : ℤ, (d0 k x • L0 + d1 k x • L1)) x ∧
    Summable (fun k : ℤ => d0 k x • L0 + d1 k x • L1) := by
  intro q s L0 L1 d0 d1
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  have hterm_fd : ∀ (k : ℤ) (y : Fin 2 → ℝ),
      HasFDerivAt (landauModeTerm Q n j k) (d0 k y • L0 + d1 k y • L1) y := fun k y => by
    let u : (Fin 2 → ℝ) → ℝ := fun z => z 0 + (k : ℝ) + (j.1 : ℝ) / q
    have hu : HasFDerivAt u (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := y)
      simpa [u] using (hp.add_const (k : ℝ)).add_const ((j.1 : ℝ) / q)
    have hH : HasFDerivAt (fun z => physHermite n (s * u z))
        ((s * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * u y))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
      ((hasDerivAt_physHermite n (s * u y)).hasFDerivAt.comp y (hu.const_mul s)).congr_fderiv (by
        ext v; split_ifs
        · simp
        · simp; ring)
    have hE : HasFDerivAt (fun z => Real.exp (-Real.pi * q * (u z) ^ 2))
        ((-2 * Real.pi * q * u y * Real.exp (-Real.pi * q * (u y) ^ 2)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
      (((hu.pow 2).const_mul (-Real.pi * q)).exp).congr_fderiv (by ext v; simp; ring)
    have hA : HasFDerivAt (fun z => ((landauNormConst Q n * physHermite n (s * u z) *
        Real.exp (-Real.pi * q * (u z) ^ 2) : ℝ) : ℂ))
        (((landauNormConst Q n * (s * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * u y)) -
            2 * Real.pi * q * u y * physHermite n (s * u y)) * Real.exp (-Real.pi * q * (u y) ^ 2) : ℝ) : ℂ) • L0) y := by
      have hmul := (hH.const_mul (landauNormConst Q n)).mul hE
      refine (Complex.ofRealCLM.hasFDerivAt.comp y hmul).congr_fderiv (by
        ext v; split_ifs <;> simp [L0] <;> ring)
    have hB : HasFDerivAt (fun z : Fin 2 → ℝ =>
        Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * z 1 : ℝ) : ℂ)))
        ((Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ)) *
          (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ))) • L1) y := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := y)
      have hlin : HasFDerivAt (fun z : Fin 2 → ℝ =>
          -Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * z 1 : ℝ) : ℂ))
          ((-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)) • L1) y :=
        ((Complex.ofRealCLM.hasFDerivAt.comp y (hp.const_mul (2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ))))).const_mul (-Complex.I)).congr_fderiv
          (by ext v; simp [L1]; ring)
      exact hlin.cexp.congr_fderiv (by ext v; simp [L1]; ring)
    exact (hA.mul hB).congr_fderiv (by
      ext v
      change (((landauNormConst Q n * physHermite n (s * u y) * Real.exp (-Real.pi * q * (u y) ^ 2) : ℝ) : ℂ)) *
          ((Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ)) *
            (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ))) * (v 1 : ℂ)) +
          Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ)) *
          (((landauNormConst Q n * (s * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * u y)) -
              2 * Real.pi * q * u y * physHermite n (s * u y)) * Real.exp (-Real.pi * q * (u y) ^ 2) : ℝ) : ℂ) * (v 0 : ℂ)) =
        d0 k y * (v 0 : ℂ) + d1 k y * (v 1 : ℂ)
      dsimp only [d0, d1, landauModeTerm, u, s, q]; ring)
  obtain ⟨Cn, hCn, hn⟩ := abs_physHermite_le n
  obtain ⟨Cp, hCp, hp⟩ := abs_physHermite_le (n - 1)
  let R : ℝ := |x 0| + 2
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  let A_c : ℝ := |landauNormConst Q n| * (s * (2 * (n : ℝ) * Cp) + 2 * Real.pi * q * Cn * (R + 1) +
      2 * Real.pi * q * Cn * 2) * (1 + s * R + s) ^ n * Real.exp (Real.pi * q * R ^ 2)
  let u_bd : ℤ → ℝ := fun k => A_c * ((1 + |(k : ℝ)|) ^ (n + 1) * Real.exp (-(Real.pi * q / 2) * (k : ℝ) ^ 2))
  have hu : Summable u_bd := (summable_poly_exp_neg_sq (by positivity : 0 < Real.pi * q / 2) (n + 1)).mul_left A_c
  have hL0_le : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp only [L0, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      Complex.norm_real, one_mul]; exact norm_le_pi_norm v 0
  have hL1_le : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp only [L1, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      Complex.norm_real, one_mul]; exact norm_le_pi_norm v 1
  have hbd : ∀ (k : ℤ) (y : Fin 2 → ℝ), y ∈ Metric.ball x 1 → ‖d0 k y • L0 + d1 k y • L1‖ ≤ u_bd k := fun k y hy => by
    have hy0 : |y 0 + (j.1 : ℝ) / q| ≤ R := by
      have hd : |y 0 - x 0| < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - x) 0) (Metric.mem_ball.mp hy)
      have hjq : |(j.1 : ℝ) / q| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one hq]; dsimp only [q]; exact_mod_cast j.2.le
      have h1 : |y 0| ≤ |x 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (y 0) (x 0)]
      dsimp [R]; linarith [abs_add_le (y 0) ((j.1 : ℝ) / q)]
    let c : ℝ := y 0 + (j.1 : ℝ) / q
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hxi : 1 + |s * (c + (k : ℝ))| ≤ (1 + s * R + s) * (1 + |(k : ℝ)|) := by
      have h1 : |s * (c + (k : ℝ))| ≤ s * |c| + s * |(k : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hs_nn]; exact (mul_le_mul_of_nonneg_left (abs_add_le c (k : ℝ)) hs_nn).trans_eq (mul_add _ _ _)
      have hpos : 0 ≤ s * R * |(k : ℝ)| := by positivity
      nlinarith [abs_nonneg (k : ℝ), hy0, hs_nn, hpos, h1]
    have hpow_ge1 : (1 : ℝ) ≤ 1 + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
    have hpow_R : (1 : ℝ) ≤ 1 + s * R + s := by nlinarith [hs_nn, hR_nn]
    have hexp_le : Real.exp (-Real.pi * q * (c + (k : ℝ)) ^ 2) ≤
        Real.exp (-(Real.pi * q / 2) * (k : ℝ) ^ 2) * Real.exp (Real.pi * q * R ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : (c + (k : ℝ)) ^ 2 ≥ (k : ℝ) ^ 2 / 2 - c ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) / 2 + c)]
      have h2 : c ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg c]) hy0
      have hpq : 0 < Real.pi * q := mul_pos Real.pi_pos hq
      nlinarith [hpq, h1, h2]
    have hHn : |physHermite n (s * (c + (k : ℝ)))| ≤ Cn * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ n := by
      refine (hn _).trans ?_; rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxi n) hCn.le
    have hHp : |if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * (c + (k : ℝ)))| ≤
        2 * (n : ℝ) * Cp * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ n := by
      split_ifs with hn0
      · simp [hn0]
      · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
        have hstep := (hp (s * (c + (k : ℝ)))).trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hxi (n - 1)).trans (pow_le_pow_right₀ (by nlinarith [hpow_R, hpow_ge1]) (Nat.sub_le n 1))) hCp.le)
        rw [mul_pow] at hstep
        exact (mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))).trans_eq (by ring)
    have hck : |c + (k : ℝ)| ≤ (R + 1) * (1 + |(k : ℝ)|) := by
      have := abs_add_le c (k : ℝ); nlinarith [abs_nonneg (k : ℝ), hy0, hR_nn]
    have hqkj : |q * (k : ℝ) + (j.1 : ℝ)| ≤ q * (1 + |(k : ℝ)|) := by
      have hjq : (j.1 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast j.2.le
      have h1 := abs_add_le (q * (k : ℝ)) (j.1 : ℝ)
      have h2 : |q * (k : ℝ)| = q * |(k : ℝ)| := by rw [abs_mul, abs_of_pos hq]
      have h3 : |(j.1 : ℝ)| = (j.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg j.1)
      linarith
    have heq_y : y 0 + (k : ℝ) + (j.1 : ℝ) / q = c + (k : ℝ) := by dsimp [c]; ring
    have hd0_le : ‖d0 k y‖ ≤ |landauNormConst Q n| *
        (s * (2 * (n : ℝ) * Cp) + 2 * Real.pi * q * Cn * (R + 1)) * (1 + s * R + s) ^ n *
        (1 + |(k : ℝ)|) ^ (n + 1) * Real.exp (-Real.pi * q * (c + (k : ℝ)) ^ 2) := by
      dsimp only [d0]; rw [heq_y, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _),
        show -Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ) =
          ((-(2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * y 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have htri : |s * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * (c + (k : ℝ)))) -
          2 * Real.pi * q * (c + (k : ℝ)) * physHermite n (s * (c + (k : ℝ)))| ≤
          (s * (2 * (n : ℝ) * Cp) + 2 * Real.pi * q * Cn * (R + 1)) * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hs_nn, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * q)]
        have h1 : s * |if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * (c + (k : ℝ)))| ≤
            s * (2 * (n : ℝ) * Cp) * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1) := by
          have ha := mul_le_mul_of_nonneg_left hHp hs_nn
          have hb : (1 + |(k : ℝ)|) ^ n ≤ (1 + |(k : ℝ)|) ^ (n + 1) := pow_le_pow_right₀ hpow_ge1 (Nat.le_succ n)
          have hnn : 0 ≤ s * (2 * (n : ℝ) * Cp) * (1 + s * R + s) ^ n := by positivity
          calc _ ≤ s * (2 * (n : ℝ) * Cp) * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ n := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left hb hnn
        have h2 : 2 * Real.pi * q * |c + (k : ℝ)| * |physHermite n (s * (c + (k : ℝ)))| ≤
            2 * Real.pi * q * Cn * (R + 1) * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1) := by
          have ha := mul_le_mul hck hHn (abs_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * Real.pi * q)
          rw [pow_succ]; linarith
        linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri (abs_nonneg (landauNormConst Q n)))
        (Real.exp_pos _).le).trans_eq (by ring)
    have hd1_le : ‖d1 k y‖ ≤ |landauNormConst Q n| * (2 * Real.pi * q * Cn * 2) * (1 + s * R + s) ^ n *
        (1 + |(k : ℝ)|) ^ (n + 1) * Real.exp (-Real.pi * q * (c + (k : ℝ)) ^ 2) := by
      dsimp only [d1]; rw [norm_mul, norm_landauModeTerm, abs_mul, heq_y, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        show |fluxSign Q| = 1 by unfold fluxSign; split_ifs <;> norm_num, mul_one]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hHn (abs_nonneg (landauNormConst Q n))) hqkj (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.pi))
        (Real.exp_pos (-Real.pi * q * (c + (k : ℝ)) ^ 2)).le
      have h3 : 2 * Real.pi * q * Cn * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1) ≤
          2 * Real.pi * q * Cn * 2 * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1) := by
        have : 0 ≤ 2 * Real.pi * q * Cn * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1) := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg (landauNormConst Q n)))
        (Real.exp_pos (-Real.pi * q * (c + (k : ℝ)) ^ 2)).le
      have hps : (1 + |(k : ℝ)|) ^ (n + 1) = (1 + |(k : ℝ)|) ^ n * (1 + |(k : ℝ)|) := pow_succ _ n
      rw [hps] at h4 ⊢; dsimp only [s, q] at h2 h4 ⊢; linarith
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
    have hs1 := (mul_le_mul_of_nonneg_left hL0_le (norm_nonneg (d0 k y))).trans_eq (mul_one _)
    have hs2 := (mul_le_mul_of_nonneg_left hL1_le (norm_nonneg (d1 k y))).trans_eq (mul_one _)
    have hfinal := mul_le_mul_of_nonneg_left hexp_le
      (by positivity : 0 ≤ |landauNormConst Q n| * (s * (2 * (n : ℝ) * Cp) + 2 * Real.pi * q * Cn * (R + 1) +
        2 * Real.pi * q * Cn * 2) * (1 + s * R + s) ^ n * (1 + |(k : ℝ)|) ^ (n + 1))
    dsimp only [u_bd, A_c]; linarith
  exact ⟨hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball x 1).isPreconnected
      (fun k y _ => hterm_fd k y) hbd (Metric.mem_ball_self zero_lt_one)
      (summable_landauModeTerm hQ n j x) (Metric.mem_ball_self zero_lt_one),
    Summable.of_norm_bounded hu fun k => hbd k x (Metric.mem_ball_self zero_lt_one)⟩

theorem differentiableAt_landauMode {Q : ℤ} (hQ : Q ≠ 0) (n : ℕ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (landauMode Q n j) x :=
  (hasFDerivAt_and_summable_landauMode hQ n j x).1.differentiableAt

/-- **Exact Continuum Scalar Landau Ladder PDEs:**
for every `Q ≠ 0`, `n : ℕ`, `j ∈ Fin |Q|`, and `x ∈ ℝ²`:
1. Lowering: `(∂₀ + s · i ∂₁ + 2π |Q| x₀) ψ_{Q, 0, j} = 0`, and
   `(∂₀ + s · i ∂₁ + 2π |Q| x₀) ψ_{Q, n+1, j} = √(4π |Q| (n+1)) ψ_{Q, n, j}`;
2. Raising: `(∂₀ - s · i ∂₁ - 2π |Q| x₀) ψ_{Q, n, j} = -√(4π |Q| (n+1)) ψ_{Q, n+1, j}`. -/
theorem landauMode_ladder_pdes {Q : ℤ} (hQ : Q ≠ 0) (n : ℕ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    (pderiv2D 0 (landauMode Q n j) x +
      ((fluxSign Q : ℝ) : ℂ) * Complex.I * pderiv2D 1 (landauMode Q n j) x +
      ((2 * Real.pi * (Q.natAbs : ℝ) * x 0 : ℝ) : ℂ) * landauMode Q n j x =
      if n = 0 then 0 else ((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * (n : ℝ)) : ℝ) : ℂ) * landauMode Q (n - 1) j x) ∧
    (pderiv2D 0 (landauMode Q n j) x -
      ((fluxSign Q : ℝ) : ℂ) * Complex.I * pderiv2D 1 (landauMode Q n j) x -
      ((2 * Real.pi * (Q.natAbs : ℝ) * x 0 : ℝ) : ℂ) * landauMode Q n j x =
      -(((Real.sqrt (4 * Real.pi * (Q.natAbs : ℝ) * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * landauMode Q (n + 1) j x)) := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  have hq_ne : (Q.natAbs : ℝ) ≠ 0 := hq.ne'
  let q : ℝ := (Q.natAbs : ℝ)
  let s : ℝ := Real.sqrt (2 * Real.pi * q)
  obtain ⟨hfd, hsum_f'⟩ := hasFDerivAt_and_summable_landauMode hQ n j x
  let d0 : ℤ → ℂ := fun k =>
    let ξ := s * (x 0 + (k : ℝ) + (j.1 : ℝ) / q)
    let hp := if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) ξ
    ((landauNormConst Q n * (s * hp - 2 * Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) * physHermite n ξ) *
      Real.exp (-Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ))
  let d1 : ℤ → ℂ := fun k =>
    landauModeTerm Q n j k x * (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ))
  have hpd0 : pderiv2D 0 (landauMode Q n j) x = ∑' k : ℤ, d0 k := by
    unfold pderiv2D; rw [hfd.fderiv]
    change (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)) (∑' k : ℤ, _) = _
    rw [(ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)).map_tsum hsum_f']
    exact tsum_congr fun k => by simp [eBasis2D, d0, q, s]
  have hpd1 : pderiv2D 1 (landauMode Q n j) x = ∑' k : ℤ, d1 k := by
    unfold pderiv2D; rw [hfd.fderiv]
    change (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)) (∑' k : ℤ, _) = _
    rw [(ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)).map_tsum hsum_f']
    exact tsum_congr fun k => by simp [eBasis2D, d1, q]
  have hsum0 : Summable d0 := ((ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)).summable hsum_f').congr fun k => by
    simp [eBasis2D, d0, q, s]
  have hsum1 : Summable d1 := ((ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)).summable hsum_f').congr fun k => by
    simp [eBasis2D, d1, q]
  have hfs2 : ((fluxSign Q : ℝ) : ℂ) ^ 2 = 1 := by unfold fluxSign; split_ifs <;> norm_num
  have hmid : ∀ k : ℤ,
      ((fluxSign Q : ℝ) : ℂ) * Complex.I * (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)) =
      ((2 * Real.pi * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ) := fun k => by
    push_cast
    linear_combination -(2 * (Real.pi : ℂ) * ((q : ℂ) * (k : ℂ) + (j.1 : ℂ))) * (((fluxSign Q : ℝ) : ℂ) ^ 2 * Complex.I_mul_I) +
      (2 * (Real.pi : ℂ) * ((q : ℂ) * (k : ℂ) + (j.1 : ℂ))) * hfs2
  have hrat : ∀ m : ℕ, s * (2 * ((m + 1 : ℕ) : ℝ)) * landauNormConst Q (m + 1) =
      Real.sqrt (4 * Real.pi * q * ((m + 1 : ℕ) : ℝ)) * landauNormConst Q m := fun m => by
    unfold landauNormConst
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hf : (0 : ℝ) < (2 : ℝ) ^ m * (m.factorial : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hfac : Real.sqrt ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) =
        Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
    have hsq1 : Real.sqrt (4 * Real.pi * q * ((m + 1 : ℕ) : ℝ)) = s * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
      dsimp [s]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hne1 : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : 2 * ((m + 1 : ℕ) : ℝ) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
      rw [div_eq_iff hne1, Real.mul_self_sqrt (by positivity)]
    rw [hfac, hsq1]
    calc s * (2 * ((m + 1 : ℕ) : ℝ)) * ((2 * q) ^ (1 / 4 : ℝ) /
            (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ))))
        = s * (2 * ((m + 1 : ℕ) : ℝ) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ))) *
            ((2 * q) ^ (1 / 4 : ℝ) / Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ))) := by ring
      _ = s * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
            ((2 * q) ^ (1 / 4 : ℝ) / Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ))) := by rw [hdiv]
  have hrat2 : s * landauNormConst Q n =
      Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) * landauNormConst Q (n + 1) := by
    have h1 := hrat n
    have hm1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsq : Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) * Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) =
        4 * Real.pi * q * ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    have hs2 : s * s = 2 * Real.pi * q := Real.mul_self_sqrt (by positivity)
    have hne : Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    apply mul_left_cancel₀ hne
    have hlhs : Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) * (s * landauNormConst Q n) =
        s * (Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) * landauNormConst Q n) := by ring
    rw [hlhs, ← h1]; linear_combination (2 * ((n + 1 : ℕ) : ℝ) * landauNormConst Q (n + 1)) * hs2 -
      landauNormConst Q (n + 1) * hsq
  have hmid_r : ∀ k : ℤ,
      (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)) * (((fluxSign Q : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * (q * (k : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ) := fun k => (mul_comm _ _).trans (hmid k)
  constructor
  · rw [hpd0, hpd1, landauMode, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsum0 (hsum1.mul_left _),
      ← Summable.tsum_add (hsum0.add (hsum1.mul_left _)) ((summable_landauModeTerm hQ n j x).mul_left _)]
    cases n with
    | zero =>
      rw [if_pos rfl]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      dsimp only [d0, d1]; rw [if_pos rfl, ← mul_assoc, mul_comm (((fluxSign Q : ℝ) : ℂ) * Complex.I),
        mul_assoc (landauModeTerm Q 0 j k x)]
      try rw [hmid k]
      try rw [hmid_r k]
      dsimp only [landauModeTerm]; rw [mul_right_comm _ (Complex.exp _), ← mul_assoc _ _ (Complex.exp _),
        ← add_mul, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
      have h0 : landauNormConst Q 0 * (s * 0 - 2 * Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) *
          physHermite 0 (s * (x 0 + (k : ℝ) + (j.1 : ℝ) / q))) *
          Real.exp (-Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) +
          landauNormConst Q 0 * physHermite 0 (s * (x 0 + (k : ℝ) + (j.1 : ℝ) / q)) *
          Real.exp (-Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2) * (2 * Real.pi * (q * (k : ℝ) + (j.1 : ℝ))) +
          2 * Real.pi * q * x 0 * (landauNormConst Q 0 * physHermite 0 (s * (x 0 + (k : ℝ) + (j.1 : ℝ) / q)) *
          Real.exp (-Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) ^ 2)) = 0 := by
        dsimp only [q]; field_simp [hq_ne]; ring
      rw [h0, Complex.ofReal_zero, zero_mul]
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, landauMode, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      dsimp only [d0, d1]; rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, ← mul_assoc,
        mul_comm (((fluxSign Q : ℝ) : ℂ) * Complex.I), mul_assoc (landauModeTerm Q (m + 1) j k x)]
      try rw [hmid k]
      try rw [hmid_r k]
      dsimp only [landauModeTerm]; rw [mul_right_comm _ (Complex.exp _), ← mul_assoc _ _ (Complex.exp _),
        ← mul_assoc _ _ (Complex.exp _), ← add_mul, ← add_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
      congr 2
      have h1 : 2 * Real.pi * q * (x 0 + (k : ℝ) + (j.1 : ℝ) / q) =
          2 * Real.pi * (q * (k : ℝ) + (j.1 : ℝ)) + 2 * Real.pi * q * x 0 := by
        dsimp only [q]; field_simp [hq_ne]; ring
      dsimp only [q, s] at h1 ⊢
      have hrat' := hrat m; dsimp only [q, s] at hrat'
      linear_combination (physHermite m (Real.sqrt (2 * Real.pi * (Q.natAbs : ℝ)) * (x 0 + (k : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ))) *
        Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x 0 + (k : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)) * hrat' -
        (landauNormConst Q (m + 1) * physHermite (m + 1) (Real.sqrt (2 * Real.pi * (Q.natAbs : ℝ)) * (x 0 + (k : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ))) *
          Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x 0 + (k : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)) * h1
  · rw [hpd0, hpd1, landauMode, landauMode, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg,
      ← Summable.tsum_sub hsum0 (hsum1.mul_left _),
      ← Summable.tsum_sub (hsum0.sub (hsum1.mul_left _)) ((summable_landauModeTerm hQ n j x).mul_left _)]
    refine tsum_congr fun k => ?_
    dsimp only [d0, d1]; rw [← mul_assoc, mul_comm (((fluxSign Q : ℝ) : ℂ) * Complex.I),
      mul_assoc (landauModeTerm Q n j k x)]
    try rw [hmid k]
    try rw [hmid_r k]
    dsimp only [landauModeTerm]; rw [mul_right_comm _ (Complex.exp _), ← mul_assoc _ _ (Complex.exp _),
      ← mul_assoc _ _ (Complex.exp _), ← sub_mul, ← sub_mul, ← neg_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_neg]
    congr 2
    let u : ℝ := x 0 + (k : ℝ) + (j.1 : ℝ) / q
    have h1 : 2 * Real.pi * q * u = 2 * Real.pi * (q * (k : ℝ) + (j.1 : ℝ)) + 2 * Real.pi * q * x 0 := by
      dsimp only [u, q]; field_simp [hq_ne]; ring
    have hs2 : 2 * Real.pi * q = s * s := (Real.mul_self_sqrt (by positivity)).symm
    have hlad := physHermite_ladder n (s * u)
    have h3 : (s * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * u)) - 4 * Real.pi * q * u * physHermite n (s * u)) =
        -(s * physHermite (n + 1) (s * u)) := by
      linear_combination -s * hlad - (2 * u * physHermite n (s * u)) * hs2
    have h4 : landauNormConst Q n * (s * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) (s * u)) -
        2 * Real.pi * q * u * physHermite n (s * u)) -
        landauNormConst Q n * physHermite n (s * u) * (2 * Real.pi * (q * (k : ℝ) + (j.1 : ℝ))) -
        2 * Real.pi * q * x 0 * (landauNormConst Q n * physHermite n (s * u)) =
        -(Real.sqrt (4 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) * landauNormConst Q (n + 1) * physHermite (n + 1) (s * u)) := by
      linear_combination landauNormConst Q n * h3 + (landauNormConst Q n * physHermite n (s * u)) * h1 -
        physHermite (n + 1) (s * u) * hrat2
    linear_combination Real.exp (-Real.pi * q * u ^ 2) * h4

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
