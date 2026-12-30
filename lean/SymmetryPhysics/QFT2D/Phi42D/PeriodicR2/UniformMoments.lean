/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessTileLapGFF
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ProductChessboard

/-!
# Explicit Scaled Bump Family and Volume-Uniform Interacting Moment Bounds on `T²_{2^k}`

Constructs an explicit smooth, nonnegative, reflection-symmetric, unit-integral scaled bump
`scaledBumpR2 ε : TestFnR2` (`0 < ε ≤ 1`) supported in `[1/4, 3/4]²` and combines
`Phi42DChessTileGFF`, `Phi42DChessTileLapGFF`, and `chessboard_wick_moment_integrable_and_le`
(`Phi42DProductChessboard`) to establish the four `k`-independent (`∀ k ≥ 3`) interacting moment
bounds on `T²_{2^k}`:

1. `torus_moment_phi_massiveLap_le`: `∫ φ(h_ε)⁴ ∂μ_k ≤ momentConstH m lam * ε ^ (-8 : ℝ)`
2. `torus_moment_phi_cube_le`: `∫ φ(g_ε³)² ∂μ_k ≤ momentConst1 m lam * ε ^ (-8 - 1 / 6 : ℝ)`
3. `torus_moment_quad_sq_le`: `∫ :φ²:(g_ε²)⁴ ∂μ_k ≤ momentConst2 m lam * ε ^ (-8 - 2 / 3 : ℝ)`
4. `torus_moment_cubic_le`: `∫ :φ³:(g_ε)⁴ ∂μ_k ≤ momentConst3 m lam * ε ^ (-1 : ℝ)`
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Explicit Symmetric Normalized Scaled Bump `scaledBumpR2 ε` -/

private def baseBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
private def symm1D (t : ℝ) : ℝ := baseBump1D t + baseBump1D (-t)

private lemma symm1D_nonneg (t : ℝ) : 0 ≤ symm1D t := add_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)
private lemma symm1D_neg (t : ℝ) : symm1D (-t) = symm1D t := by unfold symm1D; rw [neg_neg, add_comm]
private lemma symm1D_zero_pos : 0 < symm1D 0 := by
  unfold symm1D; rw [neg_zero]
  have h1 : baseBump1D 0 = 1 := baseBump1D.one_of_mem_closedBall (x := 0) (by simp [baseBump1D])
  linarith
private lemma symm1D_eq_zero_of_abs {t : ℝ} (ht : 1 / 4 ≤ |t|) : symm1D t = 0 := by
  unfold symm1D
  rw [baseBump1D.zero_of_le_dist (by simpa [baseBump1D, Real.dist_eq] using ht),
    baseBump1D.zero_of_le_dist (by simpa [baseBump1D, Real.dist_eq, abs_neg] using ht), add_zero]

private def rawBumpR2 : TestFnR2 where
  toFun := fun x => symm1D x.1 * symm1D x.2
  contDiff := ((baseBump1D.contDiff.comp contDiff_fst).add (baseBump1D.contDiff.comp contDiff_fst.neg)).mul
    ((baseBump1D.contDiff.comp contDiff_snd).add (baseBump1D.contDiff.comp contDiff_snd.neg))
  hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))
    fun x hx => by
      by_contra hnot; simp only [Set.mem_prod, Set.mem_Icc] at hnot
      by_cases h1 : 1 / 4 ≤ |x.1|
      · exact hx (by simp [symm1D_eq_zero_of_abs h1])
      · by_cases h2 : 1 / 4 ≤ |x.2|
        · exact hx (by simp [symm1D_eq_zero_of_abs h2])
        · push Not at h1 h2; exact hnot ⟨abs_le.mp h1.le, abs_le.mp h2.le⟩

private lemma rawBumpR2_integral_pos : 0 < ∫ x : ℝ × ℝ, rawBumpR2.toFun x := by
  have hnn : ∀ x : ℝ × ℝ, 0 ≤ rawBumpR2.toFun x := fun x => mul_nonneg (symm1D_nonneg x.1) (symm1D_nonneg x.2)
  have hne : rawBumpR2.toFun (0, 0) ≠ 0 := (mul_pos symm1D_zero_pos symm1D_zero_pos).ne'
  exact (integral_pos_iff_support_of_nonneg hnn rawBumpR2.integrable).mpr
    ((rawBumpR2.continuous.isOpen_support).measure_pos volume ⟨(0, 0), hne⟩)

/-- Fixed smooth nonnegative reflection-symmetric bump supported in `[-1/4, 1/4]²` with `∫ ρ = 1`. -/
def unitBumpR2 : TestFnR2 := (∫ x : ℝ × ℝ, rawBumpR2.toFun x)⁻¹ • rawBumpR2

theorem unitBumpR2_nonneg (x : ℝ × ℝ) : 0 ≤ unitBumpR2.toFun x :=
  mul_nonneg (inv_nonneg.mpr rawBumpR2_integral_pos.le) (mul_nonneg (symm1D_nonneg x.1) (symm1D_nonneg x.2))

theorem unitBumpR2_zero_pos : 0 < unitBumpR2.toFun (0, 0) :=
  mul_pos (inv_pos.mpr rawBumpR2_integral_pos) (mul_pos symm1D_zero_pos symm1D_zero_pos)

theorem unitBumpR2_integral : ∫ x : ℝ × ℝ, unitBumpR2.toFun x = 1 := by
  change ∫ x : ℝ × ℝ, (∫ y : ℝ × ℝ, rawBumpR2.toFun y)⁻¹ * rawBumpR2.toFun x = 1
  rw [integral_const_mul, inv_mul_cancel₀ rawBumpR2_integral_pos.ne']

theorem unitBumpR2_symm1 (x : ℝ × ℝ) : unitBumpR2.toFun (-x.1, x.2) = unitBumpR2.toFun x := by
  change _ * (symm1D (-x.1) * symm1D x.2) = _ * (symm1D x.1 * symm1D x.2); rw [symm1D_neg]

theorem unitBumpR2_symm2 (x : ℝ × ℝ) : unitBumpR2.toFun (x.1, -x.2) = unitBumpR2.toFun x := by
  change _ * (symm1D x.1 * symm1D (-x.2)) = _ * (symm1D x.1 * symm1D x.2); rw [symm1D_neg]

theorem unitBumpR2_eq_zero_of_abs {x : ℝ × ℝ} (hx : 1 / 4 ≤ |x.1| ∨ 1 / 4 ≤ |x.2|) :
    unitBumpR2.toFun x = 0 := by
  change _ * (symm1D x.1 * symm1D x.2) = 0
  rcases hx with h | h <;> [rw [symm1D_eq_zero_of_abs h]; rw [symm1D_eq_zero_of_abs h]] <;> ring

def bumpL2 : ℝ := ∫ x : ℝ × ℝ, (unitBumpR2.toFun x) ^ 2
def bumpL3 : ℝ := ∫ x : ℝ × ℝ, (unitBumpR2.toFun x) ^ 3
def bumpL4 : ℝ := ∫ x : ℝ × ℝ, (unitBumpR2.toFun x) ^ 4

private lemma bumpPow_pos {r : ℕ} (hr : 1 ≤ r) : 0 < ∫ x : ℝ × ℝ, (unitBumpR2.toFun x) ^ r := by
  have hint : Integrable (fun x : ℝ × ℝ => (unitBumpR2.toFun x) ^ r) volume :=
    (unitBumpR2.continuous.pow r).integrable_of_hasCompactSupport
      (unitBumpR2.hasCompactSupport.comp_left (zero_pow (by omega : r ≠ 0)))
  exact (integral_pos_iff_support_of_nonneg (fun x => pow_nonneg (unitBumpR2_nonneg x) r) hint).mpr
    (((unitBumpR2.continuous.pow r).isOpen_support).measure_pos volume ⟨(0, 0), (pow_pos unitBumpR2_zero_pos r).ne'⟩)

theorem bumpL2_pos : 0 < bumpL2 := bumpPow_pos (by omega)
theorem bumpL3_pos : 0 < bumpL3 := bumpPow_pos (by omega)
theorem bumpL4_pos : 0 < bumpL4 := bumpPow_pos (by omega)

/-- Explicit constant bounding `⟨g_ε, (-Δ + m²) g_ε⟩_{L²} ≤ bumpLapBound m * ε⁻⁴` for `ε ∈ (0, 1]`. -/
def bumpLapBound (m : ℝ) : ℝ :=
  |∫ x : ℝ × ℝ, unitBumpR2.toFun x * (-(unitBumpR2.partial1.partial1.toFun x + unitBumpR2.partial2.partial2.toFun x))| +
    m ^ 2 * bumpL2

theorem bumpLapBound_nonneg (m : ℝ) : 0 ≤ bumpLapBound m :=
  add_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg m) bumpL2_pos.le)

/-- Smooth nonnegative unit-integral scaled bump centered at `(1/2, 1/2)` and supported in `[1/4, 3/4]²`
for every `ε ∈ (0, 1]`: `g_ε(x) = ε⁻² ρ((x - (1/2, 1/2)) / ε)`. -/
def scaledBumpR2 (ε : ℝ) (hε : 0 < ε) : TestFnR2 where
  toFun := fun x => (ε ^ 2)⁻¹ * unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
  contDiff := contDiff_const.mul (unitBumpR2.contDiff.comp
    (((contDiff_fst.sub contDiff_const).div_const ε).prodMk ((contDiff_snd.sub contDiff_const).div_const ε)))
  hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 / 2 - ε / 4) (1 / 2 + ε / 4) ×ˢ Set.Icc (1 / 2 - ε / 4) (1 / 2 + ε / 4)))
    fun x hx => by
      by_contra hnot; simp only [Set.mem_prod, Set.mem_Icc] at hnot
      by_cases h1 : 1 / 4 ≤ |(x.1 - 1 / 2) / ε|
      · exact hx (by dsimp only; rw [unitBumpR2_eq_zero_of_abs (x := ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) (Or.inl h1), mul_zero])
      · by_cases h2 : 1 / 4 ≤ |(x.2 - 1 / 2) / ε|
        · exact hx (by dsimp only; rw [unitBumpR2_eq_zero_of_abs (x := ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) (Or.inr h2), mul_zero])
        · push Not at h1 h2; rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at h1 h2
          have ha1 := abs_le.mp h1.le; have ha2 := abs_le.mp h2.le
          exact hnot ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem scaledBumpR2_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) : 0 ≤ (scaledBumpR2 ε hε).toFun x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (unitBumpR2_nonneg _)

theorem scaledBumpR2_le {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    (scaledBumpR2 ε hε).toFun x ≤ unitBumpR2.supNorm / ε ^ 2 := by
  change (ε ^ 2)⁻¹ * unitBumpR2.toFun _ ≤ unitBumpR2.supNorm / ε ^ 2
  rw [show unitBumpR2.supNorm / ε ^ 2 = (ε ^ 2)⁻¹ * unitBumpR2.supNorm by ring]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (unitBumpR2.abs_le_supNorm _)) (inv_nonneg.mpr (sq_nonneg ε))

theorem scaledBumpR2_eq_zero_outside {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ × ℝ}
    (hx : x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (scaledBumpR2 ε hε).toFun x = 0 := by
  change (ε ^ 2)⁻¹ * unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) = 0
  suffices h : unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) = 0 by rw [h, mul_zero]
  simp only [Set.mem_prod, Set.mem_Icc] at hx; refine unitBumpR2_eq_zero_of_abs ?_
  by_contra hnot; push Not at hnot; dsimp only at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at h1 h2
  have ha1 := abs_le.mp h1.le; have ha2 := abs_le.mp h2.le
  exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem scaledBumpR2_supportedIn {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (scaledBumpR2 ε hε).SupportedIn 1 := fun x hx =>
  scaledBumpR2_eq_zero_outside hε hε1 fun hm => by
    simp only [Set.mem_prod, Set.mem_Icc] at hm; simp only [Nat.cast_one] at hx
    rcases hx with h | h | h | h <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2]

theorem scaledBumpR2_symm1 {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    (scaledBumpR2 ε hε).toFun (1 - x.1, x.2) = (scaledBumpR2 ε hε).toFun x := by
  change (ε ^ 2)⁻¹ * unitBumpR2.toFun (((1 - x.1) - 1 / 2) / ε, (x.2 - 1 / 2) / ε) = _
  rw [show ((1 - x.1) - 1 / 2) / ε = -((x.1 - 1 / 2) / ε) by ring,
    unitBumpR2_symm1 ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)]; rfl

theorem scaledBumpR2_symm2 {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    (scaledBumpR2 ε hε).toFun (x.1, 1 - x.2) = (scaledBumpR2 ε hε).toFun x := by
  change (ε ^ 2)⁻¹ * unitBumpR2.toFun ((x.1 - 1 / 2) / ε, ((1 - x.2) - 1 / 2) / ε) = _
  rw [show ((1 - x.2) - 1 / 2) / ε = -((x.2 - 1 / 2) / ε) by ring,
    unitBumpR2_symm2 ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)]; rfl

private lemma integral_comp_affineR2 {ε : ℝ} (hε : 0 < ε) {F : ℝ × ℝ → ℝ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∫ x : ℝ × ℝ, F ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) = ε ^ 2 * ∫ u : ℝ × ℝ, F u := by
  let e1 : ℝ ≃ₜ ℝ := (Homeomorph.subRight (1 / 2 : ℝ)).trans (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero hε.ne'))
  let e2 : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := e1.prodCongr e1
  have hF : Integrable F volume := hFc.integrable_of_hasCompactSupport hFs
  have h1 : Integrable (fun x : ℝ × ℝ => F ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) volume :=
    ((hFc.comp e2.continuous).integrable_of_hasCompactSupport (hFs.comp_homeomorph e2)).congr
      (Eventually.of_forall fun x => by
        change F (e1 x.1, e1 x.2) = F ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
        dsimp [e1]; simp only [div_eq_mul_inv])
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]), integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, F ((x - 1 / 2) / ε, (y - 1 / 2) / ε) = ε * ∫ v : ℝ, F ((x - 1 / 2) / ε, v) := fun x => by
    calc ∫ y : ℝ, F ((x - 1 / 2) / ε, (y - 1 / 2) / ε)
        = ∫ s : ℝ, F ((x - 1 / 2) / ε, s / ε) := integral_sub_right_eq_self (fun s => F ((x - 1 / 2) / ε, s / ε)) (1 / 2)
      _ = ε * ∫ v : ℝ, F ((x - 1 / 2) / ε, v) := by rw [Measure.integral_comp_div (fun v => F ((x - 1 / 2) / ε, v)) ε, abs_of_pos hε, smul_eq_mul]
  simp_rw [hinner, integral_const_mul]
  calc ε * ∫ x : ℝ, ∫ v : ℝ, F ((x - 1 / 2) / ε, v)
      = ε * ∫ s : ℝ, ∫ v : ℝ, F (s / ε, v) := congrArg (ε * ·) (integral_sub_right_eq_self (fun s => ∫ v : ℝ, F (s / ε, v)) (1 / 2))
    _ = ε * (ε * ∫ u : ℝ, ∫ v : ℝ, F (u, v)) := by
        rw [Measure.integral_comp_div (fun u => ∫ v : ℝ, F (u, v)) ε, abs_of_pos hε, smul_eq_mul]
    _ = _ := by ring

theorem scaledBumpR2_integral_pow {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : 1 ≤ r) :
    ∫ x : ℝ × ℝ, ((scaledBumpR2 ε hε).toFun x) ^ r = (ε ^ 2)⁻¹ ^ r * ε ^ 2 * ∫ u : ℝ × ℝ, (unitBumpR2.toFun u) ^ r := by
  rw [show (fun x : ℝ × ℝ => ((scaledBumpR2 ε hε).toFun x) ^ r) =
      fun x => (ε ^ 2)⁻¹ ^ r * (unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) ^ r from funext fun _ => mul_pow _ _ r,
    integral_const_mul, integral_comp_affineR2 hε (F := fun u => (unitBumpR2.toFun u) ^ r) (unitBumpR2.continuous.pow r)
      (unitBumpR2.hasCompactSupport.comp_left (zero_pow (by omega : r ≠ 0)))]; ring

theorem scaledBumpR2_integral_one {ε : ℝ} (hε : 0 < ε) : ∫ x : ℝ × ℝ, (scaledBumpR2 ε hε).toFun x = 1 := by
  have h := scaledBumpR2_integral_pow hε (r := 1) le_rfl; simp only [pow_one, unitBumpR2_integral, mul_one] at h
  rw [h, inv_mul_cancel₀ (sq_pos_of_pos hε).ne']

theorem scaledBumpR2_integral_sq {ε : ℝ} (hε : 0 < ε) : ∫ x : ℝ × ℝ, ((scaledBumpR2 ε hε).toFun x) ^ 2 = bumpL2 / ε ^ 2 := by
  rw [scaledBumpR2_integral_pow hε (by omega : 1 ≤ 2)]; dsimp [bumpL2]; field_simp [hε.ne']

theorem scaledBumpR2_integral_cube {ε : ℝ} (hε : 0 < ε) : ∫ x : ℝ × ℝ, ((scaledBumpR2 ε hε).toFun x) ^ 3 = bumpL3 / ε ^ 4 := by
  rw [scaledBumpR2_integral_pow hε (by omega : 1 ≤ 3)]; dsimp [bumpL3]; field_simp [hε.ne']

theorem scaledBumpR2_integral_four {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ × ℝ, ((scaledBumpR2 ε hε).toFun x) ^ 4 = bumpL4 * ε ^ (-(6 : ℝ)) := by
  rw [scaledBumpR2_integral_pow hε (by omega : 1 ≤ 4),
    show ε ^ (-(6 : ℝ)) = (ε ^ 6)⁻¹ by rw [Real.rpow_neg hε.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  dsimp [bumpL4]; field_simp [hε.ne']

private lemma scaledBumpR2_partial1 {ε : ℝ} (_hε : 0 < ε) (f g : TestFnR2) (c : ℝ)
    (hg : ∀ x, g.toFun x = c * f.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) (x : ℝ × ℝ) :
    g.partial1.toFun x = (c * ε⁻¹) * f.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := by
  have hlin : HasDerivAt (fun s : ℝ => (s - 1 / 2) / ε) ε⁻¹ x.1 := by
    simpa [one_div] using ((hasDerivAt_id x.1).sub_const (1 / 2 : ℝ)).div_const ε
  have hf1 : HasDerivAt (fun t : ℝ => f.toFun (t, (x.2 - 1 / 2) / ε))
      (f.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) ((x.1 - 1 / 2) / ε) :=
    f.hasDerivAt_fst ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
  have hmul : HasDerivAt (fun s => c * f.toFun ((s - 1 / 2) / ε, (x.2 - 1 / 2) / ε))
      (c * (f.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) * ε⁻¹)) x.1 := by
    simpa only [Function.comp_def] using (hf1.comp x.1 hlin).const_mul c
  have hmul' : HasDerivAt (fun s => g.toFun (s, x.2)) (c * (f.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) * ε⁻¹)) x.1 :=
    hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => hg (s, x.2))
  rw [(g.hasDerivAt_fst x).unique hmul']; ring

private lemma scaledBumpR2_partial2 {ε : ℝ} (_hε : 0 < ε) (f g : TestFnR2) (c : ℝ)
    (hg : ∀ x, g.toFun x = c * f.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) (x : ℝ × ℝ) :
    g.partial2.toFun x = (c * ε⁻¹) * f.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := by
  have hlin : HasDerivAt (fun s : ℝ => (s - 1 / 2) / ε) ε⁻¹ x.2 := by
    simpa [one_div] using ((hasDerivAt_id x.2).sub_const (1 / 2 : ℝ)).div_const ε
  have hf2 : HasDerivAt (fun t : ℝ => f.toFun ((x.1 - 1 / 2) / ε, t))
      (f.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) ((x.2 - 1 / 2) / ε) :=
    f.hasDerivAt_snd ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
  have hmul : HasDerivAt (fun s => c * f.toFun ((x.1 - 1 / 2) / ε, (s - 1 / 2) / ε))
      (c * (f.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) * ε⁻¹)) x.2 := by
    simpa only [Function.comp_def] using (hf2.comp x.2 hlin).const_mul c
  have hmul' : HasDerivAt (fun s => g.toFun (x.1, s)) (c * (f.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) * ε⁻¹)) x.2 :=
    hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => hg (x.1, s))
  rw [(g.hasDerivAt_snd x).unique hmul']; ring

theorem l2Inner_scaledBumpR2_massiveLap_le {m ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    TestFnR2.l2Inner (scaledBumpR2 ε hε) ((scaledBumpR2 ε hε).massiveLap m) ≤ bumpLapBound m * ε ^ (-(4 : ℝ)) := by
  let g := scaledBumpR2 ε hε
  have hp11 : ∀ x, g.partial1.partial1.toFun x = (ε ^ 4)⁻¹ * unitBumpR2.partial1.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := fun x => by
    rw [scaledBumpR2_partial1 hε unitBumpR2.partial1 g.partial1 ((ε ^ 2)⁻¹ * ε⁻¹) (scaledBumpR2_partial1 hε unitBumpR2 g (ε ^ 2)⁻¹ fun _ => rfl) x]
    field_simp [hε.ne']
  have hp22 : ∀ x, g.partial2.partial2.toFun x = (ε ^ 4)⁻¹ * unitBumpR2.partial2.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := fun x => by
    rw [scaledBumpR2_partial2 hε unitBumpR2.partial2 g.partial2 ((ε ^ 2)⁻¹ * ε⁻¹) (scaledBumpR2_partial2 hε unitBumpR2 g (ε ^ 2)⁻¹ fun _ => rfl) x]
    field_simp [hε.ne']
  have hrew : TestFnR2.l2Inner g (g.massiveLap m) =
      (∫ x : ℝ × ℝ, g.toFun x * (-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x))) + m ^ 2 * ∫ x : ℝ × ℝ, (g.toFun x) ^ 2 := by
    unfold TestFnR2.l2Inner
    have hi1 : Integrable (fun x : ℝ × ℝ => g.toFun x * (-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x))) volume :=
      TestFnR2.integrable_mul g (-(g.partial1.partial1 + g.partial2.partial2))
    have hi2 : Integrable (fun x : ℝ × ℝ => g.toFun x * (m ^ 2 * g.toFun x)) volume :=
      TestFnR2.integrable_mul g ((m ^ 2) • g)
    have hpt : (fun x => g.toFun x * (g.massiveLap m).toFun x) =
        fun x => g.toFun x * (-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x)) + g.toFun x * (m ^ 2 * g.toFun x) :=
      funext fun x => by change g.toFun x * (-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x) + m ^ 2 * g.toFun x) = _; ring
    rw [hpt, integral_add hi1 hi2,
      show (fun x => g.toFun x * (m ^ 2 * g.toFun x)) = fun x => m ^ 2 * (g.toFun x) ^ 2 from funext fun _ => by ring, integral_const_mul]
  have hterm1 : ∫ x : ℝ × ℝ, g.toFun x * (-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x)) =
      (ε ^ 4)⁻¹ * ∫ u : ℝ × ℝ, unitBumpR2.toFun u * (-(unitBumpR2.partial1.partial1.toFun u + unitBumpR2.partial2.partial2.toFun u)) := by
    let lapU : TestFnR2 := -(unitBumpR2.partial1.partial1 + unitBumpR2.partial2.partial2)
    rw [show (fun x => g.toFun x * (-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x))) =
        fun x => ((ε ^ 2)⁻¹ * (ε ^ 4)⁻¹) * (unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) *
          (-(unitBumpR2.partial1.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) +
            unitBumpR2.partial2.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)))) from
      funext fun x => by rw [hp11 x, hp22 x]; change (ε ^ 2)⁻¹ * unitBumpR2.toFun _ * _ = _; ring,
      integral_const_mul, integral_comp_affineR2 hε
        (F := fun u => unitBumpR2.toFun u * (-(unitBumpR2.partial1.partial1.toFun u + unitBumpR2.partial2.partial2.toFun u)))
        (unitBumpR2.continuous.mul lapU.continuous) (unitBumpR2.hasCompactSupport.mul_right)]
    field_simp [hε.ne']
  rw [hrew, hterm1, scaledBumpR2_integral_sq hε,
    show ε ^ (-(4 : ℝ)) = (ε ^ 4)⁻¹ by rw [Real.rpow_neg hε.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  have hε24 : (ε ^ 2)⁻¹ ≤ (ε ^ 4)⁻¹ := inv_anti₀ (by positivity) (by
    have hsq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ε])
  have hle1 := mul_le_mul_of_nonneg_left (le_abs_self (∫ u : ℝ × ℝ, unitBumpR2.toFun u *
    (-(unitBumpR2.partial1.partial1.toFun u + unitBumpR2.partial2.partial2.toFun u)))) (by positivity : 0 ≤ (ε ^ 4)⁻¹)
  have hle2 : m ^ 2 * (bumpL2 / ε ^ 2) ≤ (m ^ 2 * bumpL2) * (ε ^ 4)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hε24 (mul_nonneg (sq_nonneg m) bumpL2_pos.le)
  unfold bumpLapBound; linarith

/-! ### 2. The Four Volume-Uniform Interacting Moment Bounds on `T²_{2^k}` (`k ≥ 3`) -/

private lemma torusEmbed_integral_eq_r2 {k : ℕ} (hk3 : 3 ≤ k) {f : TestFnR2}
    (hf_supp : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → f.toFun x = 0) :
    ∫ y in unitSquare, ((2 ^ k : ℕ) : ℝ) ^ 2 * unitCellEmbed (2 ^ k) f.toFun y = ∫ x : ℝ × ℝ, f.toFun x := by
  let L : ℕ := 2 ^ k
  have hL6 : 2 * 2 + 2 ≤ L := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3; omega
  have hf2 : f.SupportedIn 2 := fun x hx => hf_supp x fun hm => by
    simp only [Set.mem_prod, Set.mem_Icc] at hm; simp only [Nat.cast_ofNat] at hx; rcases hx with h | h | h | h <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2]
  have h1 := integral_torusEmbed_mul_eq_l2Inner L 2 hL6 f (TestFnR2.smoothBumpR2 1) hf2 (TestFnR2.smoothBumpR2_supportedIn 1)
  have hmul : ∀ x : ℝ × ℝ, f.toFun x * (TestFnR2.smoothBumpR2 1).toFun x = f.toFun x := fun x => by
    by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)
    · simp only [Set.mem_prod, Set.mem_Icc] at hx
      rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp only [Nat.cast_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
        (by simp only [Nat.cast_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩), mul_one]
    · rw [hf_supp x hx, zero_mul]
  have hL_eq : ∫ y in unitSquare, ((L : ℝ) ^ 2) * unitCellEmbed L f.toFun y =
      ((L : ℝ) ^ 2) * ∫ y in unitSquare, torusEmbed L f.toFun y * torusEmbed L (TestFnR2.smoothBumpR2 1).toFun y := by
    rw [integral_const_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_unitSquare fun y hy => by simp [unitCellEmbed, hy, ← torusEmbed_mul, hmul]
  rw [hL_eq, h1]; unfold TestFnR2.l2Inner; exact integral_congr_ae (Eventually.of_forall hmul)

private lemma torus_scaled_wick_moment_le {k : ℕ} (hk3 : 3 ≤ k) {m lam B α ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hB : 0 ≤ B) (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d₀ p : ℕ} (hd1 : 1 ≤ d₀) (hd3 : d₀ ≤ 3) (hp : 1 ≤ p)
    {f : TestFnR2} (hf_nn : ∀ x, 0 ≤ f.toFun x)
    (hf_supp : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → f.toFun x = 0)
    (hf_sym1 : ∀ x, f.toFun (1 - x.1, x.2) = f.toFun x) (hf_sym2 : ∀ x, f.toFun (x.1, 1 - x.2) = f.toFun x)
    (hf_int : ∫ x : ℝ × ℝ, f.toFun x = α) (hf_bd : ∀ x, f.toFun x ≤ α * (B / ε ^ 2))
    {F : GFFSample → ℝ} (hF_ae : F =ᵐ[torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm]
      fun ω => ((2 ^ k : ℕ) : ℝ) ^ 2 * (wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos Nat.one_le_two_pow hm) hd1
        (measurable_torusEmbed (2 ^ k) f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le (2 ^ k) f.abs_le_supNorm y) : GFFSample → ℝ) ω) :
    ∫ ω, (F ω) ^ (2 * p) ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
      Real.sqrt (neuExpBound m (2 * lam) 0) * α ^ (2 * p) *
        ((d₀ : ℝ) * (4 * p : ℕ) * (diagBumpConst m B + farCellSumConst m)) ^ (p * d₀) *
          ε ^ (-((p * d₀ : ℕ) : ℝ) / 6) := by
  let L : ℕ := 2 ^ k; let cL : ℝ := (L : ℝ) ^ 2; let mL : ℝ := torusMass L m; have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  let μ := torusMeasure L (pow2_ge_one k) m hm lam hlam.le
  have hpr := unitCellEmbed_props (k := k) (by omega) hf_supp hf_sym1 hf_sym2
  let u : ℝ × ℝ → ℝ := fun y => α⁻¹ * unitCellEmbed L f.toFun y
  have hu_m : Measurable u := hpr.1.const_mul α⁻¹
  have hu_nn : ∀ y, 0 ≤ u y := fun y => mul_nonneg (inv_nonneg.mpr hα.le) (by
    unfold unitCellEmbed; by_cases hy : y ∈ unitSquare
    · rw [Set.indicator_of_mem hy]; exact hf_nn _
    · rw [Set.indicator_of_notMem hy])
  have hu_bd : ∀ y ∈ unitSquare, u y ≤ B / ε ^ 2 := fun y hy => by
    dsimp only [u]; unfold unitCellEmbed; rw [Set.indicator_of_mem hy]
    exact (mul_le_mul_of_nonneg_left (hf_bd _) (inv_nonneg.mpr hα.le)).trans_eq (inv_mul_cancel_left₀ hα.ne' _)
  have hu_abd : ∀ y ∈ unitSquare, |u y| ≤ B / ε ^ 2 := fun y hy => by rw [abs_of_nonneg (hu_nn y)]; exact hu_bd y hy
  have hu_int : ∫ y in unitSquare, cL * u y = 1 := by
    rw [show (fun y => cL * u y) = fun y => α⁻¹ * (cL * unitCellEmbed L f.toFun y) from funext fun _ => by dsimp [u]; ring,
      integral_const_mul, torusEmbed_integral_eq_r2 hk3 hf_supp, hf_int, inv_mul_cancel₀ hα.ne']
  let W : Fin L → Fin L → GFFSample → ℝ := fun i j =>
    wickLimitRep mL hmL hd1 (measurable_chessTile k hu_m i j) (div_nonneg hB (sq_nonneg ε))
      (fun y _ => abs_chessTile_le k (div_nonneg hB (sq_nonneg ε)) hu_abd i j y)
  have hGFF := gff_prod_chessTile_wick_le k hm hB hε0 hε1 hd1 hd3 hp hu_m hu_nn
    (fun y hy => by dsimp [u]; rw [hpr.2.2.1 y hy, mul_zero]) hu_int hu_bd
    (fun y a b c d => by dsimp [u]; rw [hpr.2.2.2.2.2.1 y a b c d]) (fun y a b c d => by dsimp [u]; rw [hpr.2.2.2.2.2.2 y a b c d])
    W (fun i j => measurable_wickLimitRep _ _ _ _ _ _) (fun i j => wickLimitRep_ae_eq _ _ _ _ _ _)
  let S : ℝ := (4 * p : ℕ) * (diagBumpConst m B + farCellSumConst m) * ε ^ (-(1 : ℝ) / 6)
  have hS_nn : 0 ≤ S := by have := diagBumpConst_pos hm hB; have := farCellSumConst_pos hm; dsimp [S]; positivity
  have hcb := (chessboard_wick_moment_integrable_and_le k hm hlam hd1 hd3 hp cL hu_m (div_nonneg hB (sq_nonneg ε)) hu_abd
    (fun y hy h1 => by dsimp [u]; rw [hpr.2.2.2.1 y hy h1, mul_zero])
    (fun y hy h2 => by dsimp [u]; rw [hpr.2.2.2.2.1 y hy h2, mul_zero])
    W (fun i j => measurable_wickLimitRep _ _ _ _ _ _) (fun i j => wickLimitRep_ae_eq _ _ _ _ _ _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg d₀) hS_nn) _) hGFF).2
  have hF_eq : F =ᵐ[μ] fun ω => α * (cL * W ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ ω) := by
    refine ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le ?_
    have h1 := wickSmearedLimit_chessTile_zero_zero k hmL hd1 hu_m (div_nonneg hB (sq_nonneg ε)) hu_abd
      (fun y hy h1 => by dsimp [u]; rw [hpr.2.2.2.1 y hy h1, mul_zero]) (fun y hy h2 => by dsimp [u]; rw [hpr.2.2.2.2.1 y hy h2, mul_zero])
    have h2 : (wickSmearedLimit mL hmL hd1 (hpr.1.const_mul α⁻¹) (mul_nonneg (abs_nonneg α⁻¹) f.supNorm_nonneg)
        (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpr.2.1 y) (abs_nonneg α⁻¹)) : GFFSample → ℝ) =ᵐ[gffMeasure mL hmL]
        fun ω => α⁻¹ * (wickSmearedLimit mL hmL hd1 hpr.1 f.supNorm_nonneg (fun y _ => hpr.2.1 y) : GFFSample → ℝ) ω := by
      rw [wickSmearedLimit_const_mul hmL hd1 α⁻¹ hpr.1 f.supNorm_nonneg (fun y _ => hpr.2.1 y)]
      exact (Lp.coeFn_smul α⁻¹ (wickSmearedLimit mL hmL hd1 hpr.1 f.supNorm_nonneg (fun y _ => hpr.2.1 y))).mono
        fun _ ha => by rw [Pi.smul_apply, smul_eq_mul] at ha; exact ha
    have h3 := wickSmearedLimit_ae_eq_of_ae_test hmL hd1 hu_m (hpr.1.const_mul α⁻¹) (div_nonneg hB (sq_nonneg ε))
      (mul_nonneg (abs_nonneg α⁻¹) f.supNorm_nonneg) hu_abd
      (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpr.2.1 y) (abs_nonneg α⁻¹)) (Eventually.of_forall fun _ => rfl)
    have h4 := wickSmearedLimit_ae_eq_of_ae_test hmL hd1 hpr.1 (measurable_torusEmbed L f.measurable) f.supNorm_nonneg f.supNorm_nonneg
      (fun y _ => hpr.2.1 y) (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y)
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by rw [unitCellEmbed, Set.indicator_of_mem hy])
    filter_upwards [hF_ae, wickLimitRep_ae_eq mL hmL hd1 (measurable_chessTile k hu_m ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩)
      (div_nonneg hB (sq_nonneg ε)) (fun y _ => abs_chessTile_le k (div_nonneg hB (sq_nonneg ε)) hu_abd ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ y),
      h2] with ω hf hw he2
    dsimp only [W]; rw [hf, hw, h1, h3, he2, h4]; field_simp [hα.ne']; rfl
  have hint_eq : ∫ ω, (F ω) ^ (2 * p) ∂μ = α ^ (2 * p) * ∫ ω, (cL * W ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ ω) ^ (2 * p) ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (hF_eq.mono fun ω hω => by dsimp only; rw [hω, mul_pow])
  rw [hint_eq]
  refine (mul_le_mul_of_nonneg_left hcb (pow_nonneg hα.le _)).trans_eq ?_
  rw [Real.sqrt_mul (neuExpBound_pos m (2 * lam) 0).le,
    show ((d₀ : ℝ) * S) ^ (2 * p * d₀) = (((d₀ : ℝ) * S) ^ (p * d₀)) ^ 2 by rw [← pow_mul]; congr 1; ring,
    Real.sqrt_sq (pow_nonneg (mul_nonneg (Nat.cast_nonneg d₀) hS_nn) _)]
  have hS_fac : (d₀ : ℝ) * S = ((d₀ : ℝ) * (4 * p : ℕ) * (diagBumpConst m B + farCellSumConst m)) * ε ^ (-(1 : ℝ) / 6) := by dsimp [S]; ring
  rw [hS_fac, mul_pow, ← Real.rpow_natCast (ε ^ (-(1 : ℝ) / 6)) (p * d₀), ← Real.rpow_mul hε0.le,
    show -(1 : ℝ) / 6 * ((p * d₀ : ℕ) : ℝ) = -((p * d₀ : ℕ) : ℝ) / 6 by ring]; ring

/-- Explicit volume-uniform constants for the four interacting moments on `T²_{2^k}` (`k ≥ 3`). -/
def momentConstH (m lam : ℝ) : ℝ := Real.sqrt (neuExpBound m (2 * lam) 0) * (8 * bumpLapBound m) ^ 2
def momentConst1 (m lam : ℝ) : ℝ := Real.sqrt (neuExpBound m (2 * lam) 0) * bumpL3 ^ 2 *
  (4 * (diagBumpConst m (unitBumpR2.supNorm ^ 3 / bumpL3) + farCellSumConst m))
def momentConst2 (m lam : ℝ) : ℝ := Real.sqrt (neuExpBound m (2 * lam) 0) * bumpL2 ^ 4 *
  (16 * (diagBumpConst m (unitBumpR2.supNorm ^ 2 / bumpL2) + farCellSumConst m)) ^ 4
def momentConst3 (m lam : ℝ) : ℝ := Real.sqrt (neuExpBound m (2 * lam) 0) *
  (24 * (diagBumpConst m unitBumpR2.supNorm + farCellSumConst m)) ^ 6

theorem momentConstH_nonneg (m lam : ℝ) : 0 ≤ momentConstH m lam := by unfold momentConstH; positivity
theorem momentConst1_nonneg {m : ℝ} (hm : 0 < m) (lam : ℝ) : 0 ≤ momentConst1 m lam := by
  have := diagBumpConst_pos hm (div_nonneg (pow_nonneg unitBumpR2.supNorm_nonneg 3) bumpL3_pos.le)
  have := farCellSumConst_pos hm; unfold momentConst1; positivity
theorem momentConst2_nonneg {m : ℝ} (hm : 0 < m) (lam : ℝ) : 0 ≤ momentConst2 m lam := by
  have := diagBumpConst_pos hm (div_nonneg (sq_nonneg unitBumpR2.supNorm) bumpL2_pos.le)
  have := farCellSumConst_pos hm; unfold momentConst2; positivity
theorem momentConst3_nonneg {m : ℝ} (hm : 0 < m) (lam : ℝ) : 0 ≤ momentConst3 m lam := by
  have := diagBumpConst_pos hm unitBumpR2.supNorm_nonneg
  have := farCellSumConst_pos hm; unfold momentConst3; positivity

private lemma phiTorusFn_ae_eq_mul_wick (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) :
    let L : ℕ := 2 ^ k; let cL : ℝ := (L : ℝ) ^ 2
    let mL : ℝ := torusMass L m; have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
    phiTorusFn k hm f =ᵐ[torusGFFMeasure L Nat.one_le_two_pow m hm]
      fun ω => cL * (wickSmearedLimit mL hmL le_rfl (measurable_torusEmbed L f.measurable) f.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) : GFFSample → ℝ) ω := by
  intro L cL mL hmL
  have h1 := phiSmeared_ae_eq mL hmL ((measurable_torusEmbed L f.measurable).const_mul cL)
    (mul_nonneg (sq_nonneg _) f.supNorm_nonneg)
    (fun y _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (sq_nonneg _))
  have h12 := wickSmearedLimit_ae_eq_of_ae_test hmL le_rfl
    ((measurable_torusEmbed L f.measurable).const_mul cL) ((measurable_torusEmbed L f.measurable).const_mul cL)
    (mul_nonneg (sq_nonneg _) f.supNorm_nonneg) (mul_nonneg (abs_nonneg cL) f.supNorm_nonneg)
    (fun y _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (sq_nonneg _))
    (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_nonneg cL))
    (Eventually.of_forall fun _ => rfl)
  have h2 : (wickSmearedLimit mL hmL le_rfl ((measurable_torusEmbed L f.measurable).const_mul cL) (mul_nonneg (abs_nonneg cL) f.supNorm_nonneg)
      (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_nonneg cL)) : GFFSample → ℝ) =ᵐ[gffMeasure mL hmL]
      fun ω => cL * (wickSmearedLimit mL hmL le_rfl (measurable_torusEmbed L f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) : GFFSample → ℝ) ω := by
    rw [wickSmearedLimit_const_mul hmL le_rfl cL (measurable_torusEmbed L f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y)]
    exact (Lp.coeFn_smul cL (wickSmearedLimit mL hmL le_rfl (measurable_torusEmbed L f.measurable) f.supNorm_nonneg
      (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y))).mono fun _ ha => by rw [Pi.smul_apply, smul_eq_mul] at ha; exact ha
  filter_upwards [h1, h2] with ω a1 a2
  change phiSmeared mL hmL _ _ _ ω = _; rw [a1, h12, a2]

theorem torus_moment_phi_massiveLap_le {k : ℕ} (hk3 : 3 ≤ k) {m lam ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ ω, (phiTorusFn k hm ((scaledBumpR2 ε hε0).massiveLap m) ω) ^ 4
      ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤ momentConstH m lam * ε ^ (-(8 : ℝ)) := by
  let g := scaledBumpR2 ε hε0; let h := g.massiveLap m; let L : ℕ := 2 ^ k; let cL : ℝ := (L : ℝ) ^ 2
  let mL : ℝ := torusMass L m; have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  have hpr := unitCellEmbed_props (k := k) (by omega) (f := h) (massiveLap_eq_zero_outside (m := m) (fun _ hx => scaledBumpR2_eq_zero_outside hε0 hε1 hx))
    (massiveLap_symm (m := m) (scaledBumpR2_symm1 hε0) (scaledBumpR2_symm2 hε0)).1
    (massiveLap_symm (m := m) (scaledBumpR2_symm1 hε0) (scaledBumpR2_symm2 hε0)).2
  let W : Fin L → Fin L → GFFSample → ℝ := fun i j =>
    wickLimitRep mL hmL le_rfl (measurable_chessTile k hpr.1 i j) h.supNorm_nonneg
      (fun y _ => abs_chessTile_le k h.supNorm_nonneg (fun z _ => hpr.2.1 z) i j y)
  have hGFF := gff_prod_chessTile_massiveLap_le hk3 hm (fun _ hx => scaledBumpR2_eq_zero_outside hε0 hε1 hx)
    (scaledBumpR2_symm1 hε0) (scaledBumpR2_symm2 hε0) W (fun i j => measurable_wickLimitRep _ _ _ _ _ _)
    (fun i j => wickLimitRep_ae_eq _ _ _ _ _ _)
  have hcb := (chessboard_wick_moment_integrable_and_le k hm hlam le_rfl (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) cL
    hpr.1 h.supNorm_nonneg (fun y _ => hpr.2.1 y) hpr.2.2.2.1 hpr.2.2.2.2.1 W
    (fun i j => measurable_wickLimitRep _ _ _ _ _ _) (fun i j => wickLimitRep_ae_eq _ _ _ _ _ _)
    (pow_nonneg (mul_nonneg (by norm_num) (l2Inner_massiveLap_nonneg hm g)) 4) hGFF).2
  have hae : phiTorusFn k hm h =ᵐ[torusMeasure L (pow2_ge_one k) m hm lam hlam.le]
      fun ω => cL * W ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ ω := by
    refine ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le ?_
    have h3 := wickSmearedLimit_ae_eq_of_ae_test hmL le_rfl (measurable_torusEmbed L h.measurable) hpr.1 h.supNorm_nonneg h.supNorm_nonneg
      (fun y _ => abs_torusEmbed_le L h.abs_le_supNorm y) (fun y _ => hpr.2.1 y)
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by rw [unitCellEmbed, Set.indicator_of_mem hy])
    have h4 := wickSmearedLimit_chessTile_zero_zero k hmL le_rfl hpr.1 h.supNorm_nonneg (fun y _ => hpr.2.1 y) hpr.2.2.2.1 hpr.2.2.2.2.1
    filter_upwards [phiTorusFn_ae_eq_mul_wick k hm h,
      wickLimitRep_ae_eq mL hmL le_rfl (measurable_chessTile k hpr.1 ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩)
      h.supNorm_nonneg (fun y _ => abs_chessTile_le k h.supNorm_nonneg (fun z _ => hpr.2.1 z) ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ y)] with ω a1 a5
    rw [a1, h3, ← h4, ← a5]
  rw [integral_congr_ae (hae.mono fun ω hω => congrArg (· ^ 4) hω)]
  refine hcb.trans ?_
  rw [Real.sqrt_mul (neuExpBound_pos m (2 * lam) 0).le, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
  have hsq : (8 * TestFnR2.l2Inner g h) ^ 2 ≤ (8 * bumpLapBound m) ^ 2 * ε ^ (-(8 : ℝ)) := by
    calc (8 * TestFnR2.l2Inner g h) ^ 2 ≤ (8 * (bumpLapBound m * ε ^ (-(4 : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (l2Inner_massiveLap_nonneg hm g))
            (mul_le_mul_of_nonneg_left (l2Inner_scaledBumpR2_massiveLap_le (m := m) hε0 hε1) (by norm_num)) 2
      _ = (8 * bumpLapBound m) ^ 2 * (ε ^ (-(4 : ℝ))) ^ 2 := by ring
      _ = (8 * bumpLapBound m) ^ 2 * ε ^ (-(8 : ℝ)) := by rw [← Real.rpow_natCast (ε ^ (-(4 : ℝ))) 2, ← Real.rpow_mul hε0.le]; norm_num
  unfold momentConstH; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)

theorem torus_moment_phi_cube_le {k : ℕ} (hk3 : 3 ≤ k) {m lam ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let g := scaledBumpR2 ε hε0
    ∫ ω, (phiTorusFn k hm (g * g * g) ω) ^ 2 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
      momentConst1 m lam * ε ^ (-(8 : ℝ) - 1 / 6) := by
  intro g; let f := g * g * g
  have hmain := torus_scaled_wick_moment_le hk3 hm hlam (div_nonneg (pow_nonneg unitBumpR2.supNorm_nonneg 3) bumpL3_pos.le)
    (div_pos bumpL3_pos (pow_pos hε0 4)) hε0 hε1 (d₀ := 1) (p := 1) le_rfl (by omega) le_rfl (f := f)
    (fun x => mul_nonneg (mul_nonneg (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_nonneg hε0 x)) (scaledBumpR2_nonneg hε0 x))
    (fun x hx => by simp [f, g, scaledBumpR2_eq_zero_outside hε0 hε1 hx])
    (fun x => by simp [f, g, scaledBumpR2_symm1 hε0]) (fun x => by simp [f, g, scaledBumpR2_symm2 hε0])
    (by rw [show (fun x => f.toFun x) = fun x => (g.toFun x) ^ 3 from funext fun _ => by simp [f]; ring]; exact scaledBumpR2_integral_cube hε0)
    (fun x => by
      have hle := pow_le_pow_left₀ (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_le hε0 x) 3
      rw [div_pow] at hle; rw [show f.toFun x = (g.toFun x) ^ 3 by simp [f]; ring]
      refine hle.trans_eq ?_; field_simp [hε0.ne', bumpL3_pos.ne']) (phiTorusFn_ae_eq_mul_wick k hm f)
  refine hmain.trans_eq ?_
  have hpow : (bumpL3 / ε ^ 4) ^ 2 * ε ^ (-((1 * 1 : ℕ) : ℝ) / 6) = bumpL3 ^ 2 * ε ^ (-(8 : ℝ) - 1 / 6) := by
    rw [div_pow, div_eq_mul_inv, mul_assoc, ← pow_mul, show ((1 * 1 : ℕ) : ℝ) = 1 by norm_num,
      show (ε ^ (4 * 2))⁻¹ = ε ^ (-(8 : ℝ)) by rw [Real.rpow_neg hε0.le, show (8 : ℝ) = ((4 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_add hε0]; ring_nf
  unfold momentConst1
  calc _ = Real.sqrt (neuExpBound m (2 * lam) 0) * (4 * (diagBumpConst m (unitBumpR2.supNorm ^ 3 / bumpL3) + farCellSumConst m)) *
          ((bumpL3 / ε ^ 4) ^ 2 * ε ^ (-((1 * 1 : ℕ) : ℝ) / 6)) := by simp only [mul_one, pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat]; ring
    _ = _ := by rw [hpow]; ring

theorem torus_moment_quad_sq_le {k : ℕ} (hk3 : 3 ≤ k) {m lam ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let g := scaledBumpR2 ε hε0
    ∫ ω, (quadTorusFn k hm (g * g) ω) ^ 4 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
      momentConst2 m lam * ε ^ (-(8 : ℝ) - 2 / 3) := by
  intro g; let f := g * g; let L : ℕ := 2 ^ k; let cL : ℝ := (L : ℝ) ^ 2
  have hF_ae : quadTorusFn k hm f =ᵐ[torusGFFMeasure L Nat.one_le_two_pow m hm]
      fun ω => cL * (wickSmearedLimit (torusMass L m) (torusMass_pos Nat.one_le_two_pow hm) (by omega : 1 ≤ 2)
        (measurable_torusEmbed L f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) : GFFSample → ℝ) ω :=
    (wickSmeared2LimitRep_ae_eq _ _ _ _ _).mono fun ω hω => by unfold quadTorusFn; dsimp [cL]; rw [hω]
  have hmain := torus_scaled_wick_moment_le hk3 hm hlam (div_nonneg (sq_nonneg unitBumpR2.supNorm) bumpL2_pos.le)
    (div_pos bumpL2_pos (sq_pos_of_pos hε0)) hε0 hε1 (d₀ := 2) (p := 2) (by omega) (by omega) (by omega) (f := f)
    (fun x => mul_nonneg (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_nonneg hε0 x))
    (fun x hx => by simp [f, g, scaledBumpR2_eq_zero_outside hε0 hε1 hx])
    (fun x => by simp [f, g, scaledBumpR2_symm1 hε0]) (fun x => by simp [f, g, scaledBumpR2_symm2 hε0])
    (by rw [show (fun x => f.toFun x) = fun x => (g.toFun x) ^ 2 from funext fun _ => by simp [f]; ring]; exact scaledBumpR2_integral_sq hε0)
    (fun x => by
      have hle := pow_le_pow_left₀ (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_le hε0 x) 2
      rw [div_pow] at hle; rw [show f.toFun x = (g.toFun x) ^ 2 by simp [f]; ring]
      refine hle.trans_eq ?_; field_simp [hε0.ne', bumpL2_pos.ne']) hF_ae
  refine hmain.trans_eq ?_
  have hpow : (bumpL2 / ε ^ 2) ^ 4 * ε ^ (-((2 * 2 : ℕ) : ℝ) / 6) = bumpL2 ^ 4 * ε ^ (-(8 : ℝ) - 2 / 3) := by
    rw [div_pow, div_eq_mul_inv, mul_assoc, ← pow_mul,
      show (ε ^ (2 * 4))⁻¹ = ε ^ (-(8 : ℝ)) by rw [Real.rpow_neg hε0.le, show (8 : ℝ) = ((2 * 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_add hε0]; norm_num
  unfold momentConst2
  calc _ = Real.sqrt (neuExpBound m (2 * lam) 0) * ((2 : ℝ) * (8 : ℝ) * (diagBumpConst m (unitBumpR2.supNorm ^ 2 / bumpL2) + farCellSumConst m)) ^ 4 *
          ((bumpL2 / ε ^ 2) ^ 4 * ε ^ (-((2 * 2 : ℕ) : ℝ) / 6)) := by norm_num; ring
    _ = _ := by rw [hpow]; ring

theorem torus_moment_cubic_le {k : ℕ} (hk3 : 3 ≤ k) {m lam ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ ω, (cubicTorusFn k hm (scaledBumpR2 ε hε0) ω) ^ 4 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
      momentConst3 m lam * ε ^ (-(1 : ℝ)) := by
  let g := scaledBumpR2 ε hε0; let L : ℕ := 2 ^ k; let cL : ℝ := (L : ℝ) ^ 2
  have hF_ae : cubicTorusFn k hm g =ᵐ[torusGFFMeasure L Nat.one_le_two_pow m hm]
      fun ω => cL * (wickSmearedLimit (torusMass L m) (torusMass_pos Nat.one_le_two_pow hm) (by omega : 1 ≤ 3)
        (measurable_torusEmbed L g.measurable) g.supNorm_nonneg (fun y _ => abs_torusEmbed_le L g.abs_le_supNorm y) : GFFSample → ℝ) ω :=
    (wickSmeared3LimitRep_ae_eq _ _ _ _ _).mono fun ω hω => by unfold cubicTorusFn cubicTorus; dsimp [cL]; rw [hω]
  have hmain := torus_scaled_wick_moment_le hk3 hm hlam unitBumpR2.supNorm_nonneg zero_lt_one hε0 hε1
    (d₀ := 3) (p := 2) (by omega) le_rfl (by omega) (f := g) (scaledBumpR2_nonneg hε0)
    (fun _ hx => scaledBumpR2_eq_zero_outside hε0 hε1 hx) (scaledBumpR2_symm1 hε0) (scaledBumpR2_symm2 hε0)
    (scaledBumpR2_integral_one hε0) (fun x => by rw [one_mul]; exact scaledBumpR2_le hε0 x) hF_ae
  refine hmain.trans_eq ?_
  unfold momentConst3; norm_num

end

end SymmetryPhysics.QFT2D.Phi42D
