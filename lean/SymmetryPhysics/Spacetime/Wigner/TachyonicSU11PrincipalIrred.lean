/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11IrredCore
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Topological Irreducibility of `SU(1, 1)` Principal Series (`P_s^0` and `P_s^{1/2}`)

Proves topological irreducibility for the continuous principal-series representations of `SU(1, 1)`
by parametric differentiation of `t ↦ ⟪e_{k ± 1}, su11PrincipalRep s ε (su11Boost t) e_k⟫` at `t = 0`:
1. `su11PrincipalRep_even_isIrreducible`: `su11PrincipalRep s false` (`P_s^0`) is topologically
   irreducible for every `s : ℝ`.
2. `su11PrincipalRep_odd_isIrreducible`: `su11PrincipalRep s true` (`P_s^{1/2}`) is topologically
   irreducible for every `s ≠ 0` (complementing the orthogonal split `P_0^{1/2} = D_{1/2}^+ ⊕ D_{1/2}^-`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

private lemma su11Denom_boost_neg (t : ℝ) (z : ℂ) :
    su11Denom (su11Boost t)⁻¹ z = (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * z := by
  rw [su11Boost_inv]
  simp only [su11Denom, mobiusDenom, su11Boost, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg]
  ring

private lemma su11Act_boost_neg (t : ℝ) (z : ℂ) :
    su11Act (su11Boost t)⁻¹ z = ((Real.cosh t : ℂ) * z - (Real.sinh t : ℂ)) / ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * z) := by
  have hden := su11Denom_boost_neg t z
  change (((su11Boost t)⁻¹).1.1 0 0 * z + ((su11Boost t)⁻¹).1.1 0 1) / su11Denom (su11Boost t)⁻¹ z = _
  rw [hden, su11Boost_inv]
  simp only [su11Boost, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg]
  ring

private lemma su11Denom_boost_ne_zero (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * z ≠ 0 := by
  rw [← su11Denom_boost_neg]; exact su11Denom_ne_zero (su11Boost t)⁻¹ hz.le

private lemma su11Act_boost_ne_zero (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((Real.cosh t : ℂ) * z - (Real.sinh t : ℂ)) / ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * z) ≠ 0 := by
  rw [← su11Act_boost_neg]
  exact norm_ne_zero_iff.mp (by rw [su11Act_norm_eq_one _ hz]; exact one_ne_zero)

private lemma hasDerivAt_su11Principal_matrix_elem (s : ℝ) (ε : Bool) (k j : ℤ) :
    HasDerivAt (fun t : ℝ => ⟪su11FourierVec j, su11PrincipalRep s ε (su11Boost t) (su11FourierVec k)⟫_ℂ)
      ((if j = k + 1 then (k : ℂ) + (if ε then 1 else 1 / 2) + I * (s : ℂ) else 0) +
       (if j = k - 1 then -(k : ℂ) + (if ε then 0 else 1 / 2) + I * (s : ℂ) else 0)) 0 := by
  let w : ℝ → SU11Circle → ℂ := fun t x => (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x
  let q : ℝ → SU11Circle → ℝ := fun t x =>
    Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re + Real.sinh t ^ 2
  let r : ℝ → SU11Circle → ℝ := fun t x => Real.sqrt (q t x)
  let a : ℝ → SU11Circle → ℂ := fun t x => (((r t x)⁻¹ : ℝ) : ℂ)
  let b : ℝ → SU11Circle → ℂ := fun t x => Complex.exp (I * ((-2 * s * Real.log (r t x) : ℝ) : ℂ))
  let c : ℝ → SU11Circle → ℂ := fun t x => if ε then star (w t x) / ((r t x : ℝ) : ℂ) else 1
  let u : ℝ → SU11Circle → ℂ := fun t x => ((Real.cosh t : ℂ) * circleToℂ x - (Real.sinh t : ℂ)) / w t x
  let v : ℝ → SU11Circle → ℂ := fun t x => (u t x) ^ k
  let F : ℝ → SU11Circle → ℂ := fun t x => star ((circleToℂ x) ^ j) * (a t x * b t x * c t x * v t x)
  have hq_pos (t : ℝ) (x : SU11Circle) : 0 < q t x := by
    have hq : q t x = ‖w t x‖ ^ 2 := (su11_boost_denom_norm_sq t (circleToℂ_norm x)).symm
    rw [hq]; exact sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_boost_ne_zero t (circleToℂ_norm x)))
  have hr_eq (t : ℝ) (x : SU11Circle) : r t x = ‖w t x‖ := by
    dsimp only [r, q, w]; rw [← su11_boost_denom_norm_sq t (circleToℂ_norm x), Real.sqrt_sq (norm_nonneg _)]
  have hr_pos (t : ℝ) (x : SU11Circle) : 0 < r t x := Real.sqrt_pos.mpr (hq_pos t x)
  have hinner_eq (t : ℝ) :
      ⟪su11FourierVec j, su11PrincipalRep s ε (su11Boost t) (su11FourierVec k)⟫_ℂ =
        ∫ x : SU11Circle, F t x ∂AddCircle.haarAddCircle := by
    rw [L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := j),
      su11PrincipalRep_coeFn s ε (su11Boost t) (su11FourierVec k),
      (qmp_su11CircleMap (su11Boost t)⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := k))] with x hfj hact hfk
    simp only [Function.comp_apply] at hfk
    rw [hfj, hact, hfk, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, circleToℂ_su11CircleMap,
      RCLike.inner_apply, mul_comm, su11Denom_boost_neg, su11Act_boost_neg]
    have hwne : w t x ≠ 0 := su11Denom_boost_ne_zero t (circleToℂ_norm x)
    have hw_def : (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x = w t x := rfl
    rw [hw_def]
    simp only [F, a, b, c, u, v, su11PSChar, hwne, ↓reduceIte, ← hr_eq, Complex.star_def]
  -- Explicit continuous derivatives `w', q', r', a', b', c', u', v', F'`
  let w' : ℝ → SU11Circle → ℂ := fun t x => (Real.sinh t : ℂ) - (Real.cosh t : ℂ) * circleToℂ x
  let q' : ℝ → SU11Circle → ℝ := fun t x =>
    4 * Real.cosh t * Real.sinh t - 2 * (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (circleToℂ x).re
  let r' : ℝ → SU11Circle → ℝ := fun t x => q' t x / (2 * r t x)
  let a' : ℝ → SU11Circle → ℂ := fun t x => (((-(r' t x / r t x ^ 2) : ℝ) : ℂ))
  let b' : ℝ → SU11Circle → ℂ := fun t x => b t x * (I * ((-2 * s * (r' t x / r t x) : ℝ) : ℂ))
  let c' : ℝ → SU11Circle → ℂ := fun t x =>
    if ε then (star (w' t x) * ((r t x : ℝ) : ℂ) - star (w t x) * ((r' t x : ℝ) : ℂ)) / ((r t x : ℝ) : ℂ) ^ 2 else 0
  let u' : ℝ → SU11Circle → ℂ := fun t x =>
    (((Real.sinh t : ℂ) * circleToℂ x - (Real.cosh t : ℂ)) * w t x -
      ((Real.cosh t : ℂ) * circleToℂ x - (Real.sinh t : ℂ)) * w' t x) / (w t x) ^ 2
  let v' : ℝ → SU11Circle → ℂ := fun t x => (k : ℂ) * (u t x) ^ (k - 1) * u' t x
  let F' : ℝ → SU11Circle → ℂ := fun t x =>
    star ((circleToℂ x) ^ j) *
      ((((a' t x * b t x + a t x * b' t x) * c t x + (a t x * b t x) * c' t x) * v t x) +
        (a t x * b t x * c t x) * v' t x)
  have hderiv_pt (t : ℝ) (x : SU11Circle) : HasDerivAt (fun y => F y x) (F' t x) t := by
    have hcosh : HasDerivAt (fun y : ℝ => (Real.cosh y : ℂ)) (Real.sinh t : ℂ) t := (Real.hasDerivAt_cosh t).ofReal_comp
    have hsinh : HasDerivAt (fun y : ℝ => (Real.sinh y : ℂ)) (Real.cosh t : ℂ) t := (Real.hasDerivAt_sinh t).ofReal_comp
    have hw : HasDerivAt (fun y => w y x) (w' t x) t := hcosh.sub (hsinh.mul_const _)
    have hq : HasDerivAt (fun y => q y x) (q' t x) t := by
      have h1 := ((Real.hasDerivAt_cosh t).pow 2).sub
        (((((Real.hasDerivAt_cosh t).const_mul 2).mul (Real.hasDerivAt_sinh t)).mul_const (circleToℂ x).re)) |>.add
        ((Real.hasDerivAt_sinh t).pow 2)
      exact h1.congr_deriv (by dsimp only [q']; ring)
    have hr : HasDerivAt (fun y => r y x) (r' t x) t := hq.sqrt (hq_pos t x).ne'
    have ha : HasDerivAt (fun y => a y x) (a' t x) t := by
      have h1 := (hr.inv (hr_pos t x).ne').ofReal_comp
      exact h1.congr_deriv (by dsimp only [a']; push_cast; ring)
    have hb : HasDerivAt (fun y => b y x) (b' t x) t := by
      have hlog : HasDerivAt (fun y => -2 * s * Real.log (r y x)) (-2 * s * (r' t x / r t x)) t := by
        simpa [div_eq_mul_inv] using (hr.log (hr_pos t x).ne').const_mul (-2 * s)
      exact ((hlog.ofReal_comp).const_mul I).cexp
    have hc : HasDerivAt (fun y => c y x) (c' t x) t := by
      cases ε
      · simp only [c, c', Bool.false_eq_true, ↓reduceIte]; exact hasDerivAt_const t (1 : ℂ)
      · simp only [c, c', ↓reduceIte]
        have hws : HasDerivAt (fun y => star (w y x)) (star (w' t x)) t :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hw
        exact hws.div hr.ofReal_comp (Complex.ofReal_ne_zero.mpr (hr_pos t x).ne')
    have hu : HasDerivAt (fun y => u y x) (u' t x) t :=
      ((hcosh.mul_const _).sub hsinh).div hw (su11Denom_boost_ne_zero t (circleToℂ_norm x))
    have hv : HasDerivAt (fun y => v y x) (v' t x) t := by
      have h1 := HasDerivAt.scomp t (hasDerivAt_zpow k (u t x) (Or.inl (su11Act_boost_ne_zero t (circleToℂ_norm x)))) hu
      exact h1.congr_deriv (by dsimp only [v']; rw [smul_eq_mul]; ring)
    exact ((((ha.mul hb).mul hc).mul hv).const_mul _)
  -- Joint continuity of `F'` on `ℝ × S¹` gives a uniform constant dominating bound on `[-1, 1] × S¹`!
  have hF'_cont : Continuous fun p : ℝ × SU11Circle => F' p.1 p.2 := by
    have hch : Continuous fun p : ℝ × SU11Circle => (Real.cosh p.1 : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_fst)
    have hsh : Continuous fun p : ℝ × SU11Circle => (Real.sinh p.1 : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_sinh.comp continuous_fst)
    have hcz : Continuous fun p : ℝ × SU11Circle => circleToℂ p.2 := continuous_circleToℂ.comp continuous_snd
    have hw_c : Continuous fun p : ℝ × SU11Circle => w p.1 p.2 := hch.sub (hsh.mul hcz)
    have hw'_c : Continuous fun p : ℝ × SU11Circle => w' p.1 p.2 := hsh.sub (hch.mul hcz)
    have hq_c : Continuous fun p : ℝ × SU11Circle => q p.1 p.2 :=
      (((Real.continuous_cosh.comp continuous_fst).pow 2).sub
        (((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).mul (Real.continuous_sinh.comp continuous_fst)).mul
          (Complex.continuous_re.comp hcz))).add ((Real.continuous_sinh.comp continuous_fst).pow 2)
    have hq'_c : Continuous fun p : ℝ × SU11Circle => q' p.1 p.2 :=
      ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).mul (Real.continuous_sinh.comp continuous_fst)).sub
        ((continuous_const.mul (((Real.continuous_sinh.comp continuous_fst).pow 2).add ((Real.continuous_cosh.comp continuous_fst).pow 2))).mul
          (Complex.continuous_re.comp hcz))
    have hr_c : Continuous fun p : ℝ × SU11Circle => r p.1 p.2 := Real.continuous_sqrt.comp hq_c
    have hr'_c : Continuous fun p : ℝ × SU11Circle => r' p.1 p.2 :=
      hq'_c.div (continuous_const.mul hr_c) fun p => mul_ne_zero two_ne_zero (hr_pos p.1 p.2).ne'
    have ha_c : Continuous fun p : ℝ × SU11Circle => a p.1 p.2 :=
      Complex.continuous_ofReal.comp (hr_c.inv₀ fun p => (hr_pos p.1 p.2).ne')
    have ha'_c : Continuous fun p : ℝ × SU11Circle => a' p.1 p.2 :=
      Complex.continuous_ofReal.comp (hr'_c.div (hr_c.pow 2) fun p => pow_ne_zero 2 (hr_pos p.1 p.2).ne').neg
    have hb_c : Continuous fun p : ℝ × SU11Circle => b p.1 p.2 :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (hr_c.log fun p => (hr_pos p.1 p.2).ne'))))
    have hb'_c : Continuous fun p : ℝ × SU11Circle => b' p.1 p.2 :=
      hb_c.mul (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (hr'_c.div hr_c fun p => (hr_pos p.1 p.2).ne'))))
    have hc_c : Continuous fun p : ℝ × SU11Circle => c p.1 p.2 := by
      cases ε
      · exact continuous_const
      · exact hw_c.star.div (Complex.continuous_ofReal.comp hr_c) fun p => Complex.ofReal_ne_zero.mpr (hr_pos p.1 p.2).ne'
    have hc'_c : Continuous fun p : ℝ × SU11Circle => c' p.1 p.2 := by
      cases ε
      · exact continuous_const
      · exact ((hw'_c.star.mul (Complex.continuous_ofReal.comp hr_c)).sub (hw_c.star.mul (Complex.continuous_ofReal.comp hr'_c))).div
          ((Complex.continuous_ofReal.comp hr_c).pow 2) fun p => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hr_pos p.1 p.2).ne')
    have hu_c : Continuous fun p : ℝ × SU11Circle => u p.1 p.2 :=
      ((hch.mul hcz).sub hsh).div hw_c fun p => su11Denom_boost_ne_zero p.1 (circleToℂ_norm p.2)
    have hu'_c : Continuous fun p : ℝ × SU11Circle => u' p.1 p.2 :=
      ((((hsh.mul hcz).sub hch).mul hw_c).sub (((hch.mul hcz).sub hsh).mul hw'_c)).div
        (hw_c.pow 2) fun p => pow_ne_zero 2 (su11Denom_boost_ne_zero p.1 (circleToℂ_norm p.2))
    have hv_c : Continuous fun p : ℝ × SU11Circle => v p.1 p.2 :=
      hu_c.zpow₀ k fun p => Or.inl (su11Act_boost_ne_zero p.1 (circleToℂ_norm p.2))
    have hv'_c : Continuous fun p : ℝ × SU11Circle => v' p.1 p.2 :=
      (continuous_const.mul (hu_c.zpow₀ (k - 1) fun p => Or.inl (su11Act_boost_ne_zero p.1 (circleToℂ_norm p.2)))).mul hu'_c
    have hzj : Continuous fun p : ℝ × SU11Circle => star ((circleToℂ p.2) ^ j) :=
      (hcz.zpow₀ j fun p => Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero))).star
    exact hzj.mul (((((ha'_c.mul hb_c).add (ha_c.mul hb'_c)).mul hc_c).add ((ha_c.mul hb_c).mul hc'_c)).mul hv_c |>.add
      (((ha_c.mul hb_c).mul hc_c).mul hv'_c))
  have hF_cont (t : ℝ) : Continuous fun x : SU11Circle => F t x := by
    have hch : Continuous fun _ : SU11Circle => (Real.cosh t : ℂ) := continuous_const
    have hsh : Continuous fun _ : SU11Circle => (Real.sinh t : ℂ) := continuous_const
    have hw_c : Continuous fun x : SU11Circle => w t x := hch.sub (hsh.mul continuous_circleToℂ)
    have hq_c : Continuous fun x : SU11Circle => q t x :=
      (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp continuous_circleToℂ))).add continuous_const
    have hr_c : Continuous fun x : SU11Circle => r t x := Real.continuous_sqrt.comp hq_c
    have ha_c : Continuous fun x : SU11Circle => a t x :=
      Complex.continuous_ofReal.comp (hr_c.inv₀ fun x => (hr_pos t x).ne')
    have hb_c : Continuous fun x : SU11Circle => b t x :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (hr_c.log fun x => (hr_pos t x).ne'))))
    have hc_c : Continuous fun x : SU11Circle => c t x := by
      cases ε
      · exact continuous_const
      · exact hw_c.star.div (Complex.continuous_ofReal.comp hr_c) fun x => Complex.ofReal_ne_zero.mpr (hr_pos t x).ne'
    have hu_c : Continuous fun x : SU11Circle => u t x :=
      ((hch.mul continuous_circleToℂ).sub hsh).div hw_c fun x => su11Denom_boost_ne_zero t (circleToℂ_norm x)
    have hv_c : Continuous fun x : SU11Circle => v t x :=
      hu_c.zpow₀ k fun x => Or.inl (su11Act_boost_ne_zero t (circleToℂ_norm x))
    exact ((continuous_circleToℂ.zpow₀ j fun x => Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero))).star).mul
      (((ha_c.mul hb_c).mul hc_c).mul hv_c)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := AddCircle.haarAddCircle)
    (F := F) (F' := F') (bound := fun _ : SU11Circle => M)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x t ht => hM (t, x) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ x⟩)
    (integrable_const (μ := AddCircle.haarAddCircle) M)
    (ae_of_all _ fun x t _ => hderiv_pt t x)).2
  simp_rw [hinner_eq]
  refine hderiv_int.congr_deriv ?_
  -- Evaluate `∫ x, F' 0 x ∂AddCircle.haarAddCircle` explicitly!
  have hF'0 (x : SU11Circle) :
      F' 0 x = (((k : ℂ) + (if ε then 1 else 1 / 2) + I * (s : ℂ)) * (star ((circleToℂ x) ^ j) * (circleToℂ x) ^ (k + 1))) +
               ((-(k : ℂ) + (if ε then 0 else 1 / 2) + I * (s : ℂ)) * (star ((circleToℂ x) ^ j) * (circleToℂ x) ^ (k - 1))) := by
    set z : ℂ := circleToℂ x
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero)
    have hzbar : star z = z⁻¹ := by
      have h1 : z * star z = 1 := by rw [Complex.star_def, Complex.mul_conj', circleToℂ_norm, Complex.ofReal_one, one_pow]
      exact eq_inv_of_mul_eq_one_right h1
    have hzre : (z.re : ℂ) = (z + z⁻¹) / 2 := by
      have h1 : z + star z = 2 * (z.re : ℂ) := by rw [Complex.star_def, Complex.add_conj]; push_cast; ring
      rw [hzbar] at h1; linear_combination -h1 / 2
    have hzk1 : z ^ (k + 1) = z ^ k * z := by rw [zpow_add₀ hz_ne, zpow_one]
    have hzk_1 : z ^ (k - 1) = z ^ k * z⁻¹ := by rw [sub_eq_add_neg, zpow_add₀ hz_ne, _root_.zpow_neg_one]
    have hval : F' 0 x = star (z ^ j) * (((z.re : ℂ) + I * (2 * (s : ℂ) * (z.re : ℂ)) +
        (if ε then -star z + (z.re : ℂ) else 0)) * z ^ k + (k : ℂ) * z ^ (k - 1) * (z ^ 2 - 1)) := by
      dsimp only [F', w, w', q, q', r, r', a, a', b, b', c, c', u, u', v, v']
      congr 1
      cases ε <;> (simp [Real.cosh_zero, Real.sinh_zero, z]; ring)
    rw [hval, hzbar, hzre, hzk1, hzk_1]
    cases ε <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (field_simp [hz_ne]; ring)
  have horth (m : ℤ) : ∫ x : SU11Circle, star ((circleToℂ x) ^ j) * (circleToℂ x) ^ m ∂AddCircle.haarAddCircle =
      if j = m then 1 else 0 := by
    have h1 : ∫ x : SU11Circle, star ((circleToℂ x) ^ j) * (circleToℂ x) ^ m ∂AddCircle.haarAddCircle =
        ⟪su11FourierVec j, su11FourierVec m⟫_ℂ := by
      rw [L2.inner_def (𝕜 := ℂ)]; refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := j),
        coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := m)] with x h1 h2
      rw [h1, h2, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [h1]
    by_cases hjm : j = m
    · subst hjm; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, (orthonormal_fourier (T := 2 * Real.pi)).1 _]; simp
    · rw [if_neg hjm, (orthonormal_fourier (T := 2 * Real.pi)).2 hjm]
  have hint_m (m : ℤ) : Integrable (fun x : SU11Circle => star ((circleToℂ x) ^ j) * (circleToℂ x) ^ m) AddCircle.haarAddCircle :=
    ((continuous_circleToℂ.zpow₀ j fun x => Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero))).star.mul
      (continuous_circleToℂ.zpow₀ m fun x => Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hF'0]
  rw [integral_add ((hint_m (k + 1)).const_mul _) ((hint_m (k - 1)).const_mul _),
    integral_const_mul, integral_const_mul, horth (k + 1), horth (k - 1)]
  split_ifs <;> simp

private lemma su11FourierVec_dense :
    (Submodule.span ℂ (Set.range (su11FourierVec : ℤ → SU11CircleL2))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro φ _
  rw [← (Submodule.span ℂ (Set.range (su11FourierVec : ℤ → SU11CircleL2))).topologicalClosure.orthogonal_orthogonal]
  intro u hu
  have hu0 : u = 0 := by
    apply (fourierBasis (T := 2 * Real.pi)).repr.injective; ext n
    rw [HilbertBasis.repr_apply_apply, map_zero]
    have hEq : fourierBasis (T := 2 * Real.pi) n = su11FourierVec n := by simp [su11FourierVec, fourierBasis]
    rw [hEq]
    exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  rw [hu0, inner_zero_left]

/-- **Topological Irreducibility of Even Principal Series `P_s^0` (`s : ℝ`).** -/
theorem su11PrincipalRep_even_isIrreducible (s : ℝ) :
    IsUnitaryIrreducible (su11PrincipalRep s false) := by
  refine su11_irred_of_ladder_step (su11PrincipalRep s false) (su11PrincipalRep_strongly_continuous s false)
    su11FourierVec (fun k : ℤ => -k) 0 (fun i j h => by dsimp only at h; omega)
    (fun k h0 => by have h := (orthonormal_fourier (T := 2 * Real.pi)).1 k; change ‖su11FourierVec k‖ = 1 at h; rw [h0, norm_zero] at h; norm_num at h)
    (fun i j hij => (orthonormal_fourier (T := 2 * Real.pi)).2 hij)
    su11FourierVec_dense (fun k θ => by simpa using su11PrincipalRep_rot s false k θ) ?_ ?_
  · intro k
    refine ⟨(k : ℂ) + 1 / 2 + I * (s : ℂ), ?_, ?_⟩
    · intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.intCast_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
        add_zero, Complex.zero_re] at hre
      have h2 : (2 * k + 1 : ℤ) = 0 := by
        have h2r : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast h2r
      omega
    · have hd := hasDerivAt_su11Principal_matrix_elem s false k (k + 1)
      have hne : k + 1 ≠ k - 1 := by omega
      simpa [hne] using hd
  · intro k
    refine ⟨-(k : ℂ) + 1 / 2 + I * (s : ℂ), ?_, ?_⟩
    · intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_self, add_zero, Complex.zero_re] at hre
      have h2 : (-2 * k + 1 : ℤ) = 0 := by
        have h2r : ((-2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast h2r
      omega
    · have hd := hasDerivAt_su11Principal_matrix_elem s false k (k - 1)
      have hne : k - 1 ≠ k + 1 := by omega
      simpa [hne] using hd

/-- **Topological Irreducibility of Odd Principal Series `P_s^{1/2}` (`s ≠ 0`).** -/
theorem su11PrincipalRep_odd_isIrreducible {s : ℝ} (hs : s ≠ 0) :
    IsUnitaryIrreducible (su11PrincipalRep s true) := by
  refine su11_irred_of_ladder_step (su11PrincipalRep s true) (su11PrincipalRep_strongly_continuous s true)
    su11FourierVec (fun k : ℤ => -k) (-(1 / 2 : ℝ)) (fun i j h => by dsimp only at h; omega)
    (fun k h0 => by have h := (orthonormal_fourier (T := 2 * Real.pi)).1 k; change ‖su11FourierVec k‖ = 1 at h; rw [h0, norm_zero] at h; norm_num at h)
    (fun i j hij => (orthonormal_fourier (T := 2 * Real.pi)).2 hij)
    su11FourierVec_dense (fun k θ => by simpa using su11PrincipalRep_rot s true k θ) ?_ ?_
  · intro k
    refine ⟨(k : ℂ) + 1 + I * (s : ℂ), ?_, ?_⟩
    · intro h0
      have him := congr_arg Complex.im h0
      simp at him; exact hs him
    · have hd := hasDerivAt_su11Principal_matrix_elem s true k (k + 1)
      have hne : k + 1 ≠ k - 1 := by omega
      simpa [hne] using hd
  · intro k
    refine ⟨-(k : ℂ) + I * (s : ℂ), ?_, ?_⟩
    · intro h0
      have him := congr_arg Complex.im h0
      simp at him; exact hs him
    · have hd := hasDerivAt_su11Principal_matrix_elem s true k (k - 1)
      have hne : k - 1 ≠ k + 1 := by omega
      simpa [hne] using hd

end
end SymmetryPhysics.Spacetime.Wigner
