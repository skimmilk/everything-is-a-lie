/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DQuadWickCutoff

/-!
# Continuum Degree-2 Wick Power `:φ²:` and Continuum Torus Stein Identities

Defines pointwise multiplication on `TestFnR2`, the canonical measurable representative
`wickSmeared2LimitRep` of the continuum degree-2 Wick power `:φ²:`, and the scaled torus
observable `quadTorusFn` on every dyadic periodic torus `T²_{2^k}`. Establishes `torusMeasure`
moment integrability for `phiTorusFn`, `quadTorusFn`, and `cubicTorusFn`, passes the generalized
UV-cutoff Stein identity to `N → ∞` (`torus_stein_wick_mul_pow`), and derives the four exact
continuum torus Stein identities:

1. `torus_stein_cubic_linear` (`F = :φ³:(g)`)
2. `torus_stein_cubic_linear_sq` (`F = :φ³:(g) φ(h)²`)
3. `torus_stein_quad_linear` (`F = :φ²:(g²) φ(h)`)
4. `torus_stein_linear_cube` (`F = φ(g³)`)
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Pointwise Multiplication on `TestFnR2`, Degree-2 Wick Power, and Integrability -/

/-- Pointwise product of two smooth compactly supported test functions on `ℝ²`. -/
def TestFnR2.mul (f g : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun x * g.toFun x
  contDiff := f.contDiff.mul g.contDiff
  hasCompactSupport := f.hasCompactSupport.mul_right

instance : Mul TestFnR2 := ⟨TestFnR2.mul⟩

@[simp] theorem TestFnR2.mul_toFun (f g : TestFnR2) (x : ℝ × ℝ) :
    (f * g).toFun x = f.toFun x * g.toFun x := rfl

theorem TestFnR2.supportedIn_mul {f g : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (f * g).SupportedIn R := fun x hx => by simp [hf x hx]

theorem torusEmbed_mul (L : ℕ) (f g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    torusEmbed L (fun x => f x * g x) y = torusEmbed L f y * torusEmbed L g y := rfl

/-- Canonical measurable representative of the continuum `L²` smeared degree-2 Wick power `:φ²:(g)`. -/
def wickSmeared2LimitRep (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (wickSmearedLimit m hm (by omega : 1 ≤ 2) hg_meas hM hg_bd)).mk _

theorem measurable_wickSmeared2LimitRep (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) :
    Measurable (wickSmeared2LimitRep m hm hg_meas hM hg_bd) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem wickSmeared2LimitRep_ae_eq (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) :
    wickSmeared2LimitRep m hm hg_meas hM hg_bd =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 2) hg_meas hM hg_bd : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- Smeared degree-2 Wick power `:φ²:_{T²_{2^k}}(f)` for `f : TestFnR2`. -/
def quadTorusFn (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) : GFFSample → ℝ :=
  fun ω => ((2 ^ k : ℕ) : ℝ) ^ 2 *
    wickSmeared2LimitRep (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)
      (measurable_torusEmbed (2 ^ k) f.measurable) f.supNorm_nonneg
      (fun y _ => abs_torusEmbed_le (2 ^ k) f.abs_le_supNorm y) ω

theorem measurable_quadTorusFn (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) :
    Measurable (quadTorusFn k hm f) :=
  (measurable_wickSmeared2LimitRep _ _ _ _ _).const_mul _

theorem integrable_phiTorusFn_pow (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (phiTorusFn k hm f ω) ^ r)
      (torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam) := by
  have hmL := torusMass_pos (pow2_ge_one k) hm
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  exact integrable_phi4Measure_pow_of_gff hmL (torusCoupling_nonneg _ hlam) (measurable_phiTorusFn k hm f) r
    (tendsto_wickSmeared_pow2q (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 1) (max r 1) (le_max_right _ _)
      ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg (sq_nonneg _) f.supNorm_nonneg)
      (fun y _ => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) (sq_nonneg _))
      (measurable_phiTorusFn k hm f) (phiSmeared_ae_eq _ _ _ _ _)).1

theorem integrable_quadTorusFn_pow (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (quadTorusFn k hm f ω) ^ r)
      (torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam) := by
  have hmL := torusMass_pos (pow2_ge_one k) hm
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hbase := (tendsto_wickSmeared_pow2q (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 2) (max r 1) (le_max_right _ _)
    (measurable_torusEmbed (2 ^ k) f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le _ f.abs_le_supNorm y)
    (measurable_wickSmeared2LimitRep _ _ _ _ _) (wickSmeared2LimitRep_ae_eq _ _ _ _ _)).1
  exact integrable_phi4Measure_pow_of_gff hmL (torusCoupling_nonneg _ hlam) (measurable_quadTorusFn k hm f) r
    ((hbase.const_mul (cL ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
      unfold quadTorusFn; dsimp only [cL]; rw [mul_pow]))

theorem integrable_cubicTorusFn_pow (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (cubicTorusFn k hm f ω) ^ r)
      (torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam) := by
  have hmL := torusMass_pos (pow2_ge_one k) hm
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hbase := (tendsto_wickSmeared_pow2q (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 3) (max r 1) (le_max_right _ _)
    (measurable_torusEmbed (2 ^ k) f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le _ f.abs_le_supNorm y)
    (measurable_wickSmeared3LimitRep _ _ _ _ _) (wickSmeared3LimitRep_ae_eq _ _ _ _ _)).1
  exact integrable_phi4Measure_pow_of_gff hmL (torusCoupling_nonneg _ hlam) (measurable_cubicTorusFn k hm f) r
    ((hbase.const_mul (cL ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
      unfold cubicTorusFn cubicTorus; dsimp only [cL]; rw [mul_pow]))

/-! ### 2. Unified Continuum Torus Stein Identity (`n ∈ {2, 3}`, `p ≤ 2`) -/

/-- Unified continuum torus Stein identity on `torusMeasure (2^k)` for `n ∈ {2, 3}` and `p ≤ 2`. -/
theorem torus_stein_wick_mul_pow {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (f g : TestFnR2)
    (_hf : f.SupportedIn R) (hg : g.SupportedIn R) {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3)
    (p : ℕ) (hp : p ≤ 2) {W_curr W_prev : GFFSample → ℝ}
    (hWc_m : Measurable W_curr) (hWp_m : Measurable W_prev)
    (hWc_ae : W_curr =ᵐ[gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)]
      fun ω => ((2 ^ k : ℕ) : ℝ) ^ 2 * (wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)
        (by omega : 1 ≤ n) (measurable_torusEmbed (2 ^ k) f.measurable) f.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le (2 ^ k) f.abs_le_supNorm y) : GFFSample → ℝ) ω)
    (hWp_ae : W_prev =ᵐ[gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)]
      fun ω => ((2 ^ k : ℕ) : ℝ) ^ 2 * (wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)
        (by omega : 1 ≤ n - 1)
        (show Measurable (fun y => torusEmbed (2 ^ k) f.toFun y * torusEmbed (2 ^ k) g.toFun y) from
          (measurable_torusEmbed (2 ^ k) f.measurable).mul (measurable_torusEmbed (2 ^ k) g.measurable))
        (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)
        (fun y _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_torusEmbed_le (2 ^ k) f.abs_le_supNorm y)
            (abs_torusEmbed_le (2 ^ k) g.abs_le_supNorm y) (abs_nonneg _) f.supNorm_nonneg) : GFFSample → ℝ) ω) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam
    let h := g.massiveLap m
    ∫ ω, phiTorusFn k hm h ω * (W_curr ω * (phiTorusFn k hm h ω) ^ p) ∂μ =
      (n : ℝ) * ∫ ω, W_prev ω * (phiTorusFn k hm h ω) ^ p ∂μ +
      (p : ℝ) * TestFnR2.l2Inner g h * ∫ ω, W_curr ω * (phiTorusFn k hm h ω) ^ (p - 1) ∂μ -
      4 * lam * ∫ ω, cubicTorusFn k hm g ω * W_curr ω * (phiTorusFn k hm h ω) ^ p ∂μ := by
  intro μ h
  let L : ℕ := 2 ^ k
  let mL : ℝ := torusMass L m
  have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  let lamL : ℝ := torusCoupling L lam
  have hlamL : 0 ≤ lamL := torusCoupling_nonneg L hlam
  let cL : ℝ := (L : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hcL_pos : 0 < cL := sq_pos_of_pos (Nat.cast_pos.mpr (pow2_ge_one k))
  let u := torusEmbed L g.toFun
  let v := torusEmbed L f.toFun
  let Lu := torusEmbed L h.toFun
  let LLu := fun y => cL * Lu y
  have hu_m : Measurable u := measurable_torusEmbed L g.measurable
  have hv_m : Measurable v := measurable_torusEmbed L f.measurable
  have hLu_m : Measurable Lu := measurable_torusEmbed L h.measurable
  have hLLu_m : Measurable LLu := hLu_m.const_mul cL
  have hv_bd : ∀ y ∈ unitSquare, |v y| ≤ f.supNorm := fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y
  have hLLu_bd : ∀ y ∈ unitSquare, |LLu y| ≤ cL * h.supNorm := fun y _ => by
    dsimp only [LLu]; rw [abs_mul, abs_of_nonneg hcL]
    exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L h.abs_le_supNorm y) hcL
  have hcut : ∀ N : ℕ,
      ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ (p + 1)) *
          (cL * wickSmeared mL N n v ω) ∂gffMeasure mL hmL +
        4 * lam * ∫ ω, ((Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) *
          (cL * wickSmeared mL N n v ω)) * (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ∂gffMeasure mL hmL =
      (n : ℝ) * ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) *
          (cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω) ∂gffMeasure mL hmL +
        (p : ℝ) * (cL * ∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D Lu j) *
          ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ (p - 1)) *
            (cL * wickSmeared mL N n v ω) ∂gffMeasure mL hmL := fun N =>
    torus_stein_wick_mul_pow_cutoff hk hm hlam f g hg hn2 hn3 p N
  -- Step 2: Pass N → ∞ via L², L⁴, and L⁸ convergence
  have hexp_pow : ∀ (r : ℕ) (x : ℝ), Real.exp (-(r * lamL) * x) = (Real.exp (-lamL * x)) ^ r := fun r x => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hE_m : ∀ N, Measurable (fun ω => Real.exp (-lamL * wickAction mL N 4 ω)) := fun N =>
    Real.continuous_exp.measurable.comp ((measurable_wickSmeared_box2D mL N 4 measurable_const zero_le_one (fun _ _ => by simp)).const_mul (-lamL))
  have hE0_m : Measurable (fun ω => Real.exp (-lamL * wickActionLimitRep mL hmL ω)) :=
    Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep mL hmL).const_mul (-lamL))
  have hE_int : ∀ (r : ℕ) (N : ℕ), Integrable (fun ω => (Real.exp (-lamL * wickAction mL N 4 ω)) ^ r) (gffMeasure mL hmL) := fun r N =>
    (integrable_exp_neg_wickAction_uniform mL hmL N (α := r * lamL) (by positivity)).1.congr
      (Eventually.of_forall fun ω => hexp_pow r _)
  have hE0_int : ∀ r : ℕ, Integrable (fun ω => (Real.exp (-lamL * wickActionLimitRep mL hmL ω)) ^ r) (gffMeasure mL hmL) := fun r =>
    (integrable_exp_neg_wickActionLimit mL hmL (α := r * lamL) (by positivity)).1.congr
      (Eventually.of_forall fun ω => hexp_pow r _)
  have hE_L : ∀ q : ℕ, 1 ≤ q → Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) -
      Real.exp (-lamL * wickActionLimitRep mL hmL ω)) ^ (2 * q) ∂gffMeasure mL hmL) atTop (nhds 0) := fun q hq =>
    (tendsto_integral_abs_exp_sub_pow mL hmL hlamL (2 * q) (by omega)).congr fun N =>
      integral_congr_ae (Eventually.of_forall fun ω => by rw [pow_mul, sq_abs, ← pow_mul])
  have hEW_L2 : ∀ r : ℕ, r ≤ 3 →
      Integrable (fun ω => (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ r) ^ 2) (gffMeasure mL hmL) ∧
      (∀ N, Integrable (fun ω => (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ r) ^ 2) (gffMeasure mL hmL)) ∧
      Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ r -
        Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ r) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := fun r hr => by
    have hWr := tendsto_wickSmeared_one_pow_L4 mL hmL hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd r hr
    refine ⟨(integrable_mul_of_sq' (hE0_m.pow_const 2) (((measurable_phiTorusFn k hm h).pow_const r).pow_const 2)
        ((hE0_int 4).congr (Eventually.of_forall fun _ => by ring))
        (hWr.1.congr (Eventually.of_forall fun _ => by unfold phiTorusFn phiTorus; dsimp only [mL, L, cL, LLu, Lu]; ring))).congr
          (Eventually.of_forall fun _ => by ring),
      fun N => (integrable_mul_of_sq' ((hE_m N).pow_const 2)
        (((measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const r).pow_const 2)
        ((hE_int 4 N).congr (Eventually.of_forall fun _ => by ring))
        ((memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd) (r * 4) 1 (by simp))).congr
          (Eventually.of_forall fun _ => by dsimp only; ring))).congr (Eventually.of_forall fun _ => by ring),
      tendsto_L2_mul_of_L4 hE_m hE0_m
        (fun N => (measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const r)
        ((measurable_phiTorusFn k hm h).pow_const r) (hE_int 4) (hE0_int 4)
        (fun N => memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
          (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd) r) 4 1 (by simp)))
        hWr.1 (hE_L 2 (by omega)) hWr.2⟩
  have hWc_scaled : ∀ q : ℕ, 1 ≤ q →
      Integrable (fun ω => (W_curr ω) ^ (2 * q)) (gffMeasure mL hmL) ∧
      Tendsto (fun N => ∫ ω, (cL * wickSmeared mL N n v ω - W_curr ω) ^ (2 * q) ∂gffMeasure mL hmL) atTop (nhds 0) := fun q hq => by
    have hbase := tendsto_wickSmeared_pow2q mL hmL (by omega : 1 ≤ n) q hq hv_m f.supNorm_nonneg hv_bd
      (hWc_m.const_mul cL⁻¹) (hWc_ae.mono fun ω hω => by
        dsimp only [cL, L] at *; rw [hω, ← mul_assoc, inv_mul_cancel₀ hcL_pos.ne', one_mul])
    refine ⟨(hbase.1.const_mul (cL ^ (2 * q))).congr (Eventually.of_forall fun ω => by
        dsimp only; rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hcL_pos.ne', one_mul]), ?_⟩
    have hrew : ∀ N, ∫ ω, (cL * wickSmeared mL N n v ω - W_curr ω) ^ (2 * q) ∂gffMeasure mL hmL =
        cL ^ (2 * q) * ∫ ω, (wickSmeared mL N n v ω - cL⁻¹ * W_curr ω) ^ (2 * q) ∂gffMeasure mL hmL := fun N => by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [← mul_pow]; congr 1; field_simp [hcL_pos.ne']
    simp_rw [hrew]; simpa [mul_zero] using hbase.2.const_mul (cL ^ (2 * q))
  have hWc2 := hWc_scaled 1 le_rfl
  have hWc4 := hWc_scaled 2 (by omega)
  have hWc_mN : ∀ N, Measurable (fun ω => cL * wickSmeared mL N n v ω) := fun N =>
    (measurable_wickSmeared_box2D mL N n hv_m f.supNorm_nonneg hv_bd).const_mul cL
  have hWc_sqN : ∀ N, Integrable (fun ω => (cL * wickSmeared mL N n v ω) ^ 2) (gffMeasure mL hmL) := fun N =>
    ((memLp_wickSmeared mL hmL N n hv_m f.supNorm_nonneg hv_bd 2 (by simp)).integrable_sq.const_mul (cL ^ 2)).congr
      (Eventually.of_forall fun _ => by ring)
  have hWc_4N : ∀ N, Integrable (fun ω => (cL * wickSmeared mL N n v ω) ^ 4) (gffMeasure mL hmL) := fun N =>
    ((memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N n hv_m f.supNorm_nonneg hv_bd) 4 1 (by simp))).const_mul (cL ^ 4)).congr
      (Eventually.of_forall fun _ => by ring)
  -- Limit 1 (LHS term 1)
  have hEW_p1 := hEW_L2 (p + 1) (by omega)
  have hlim1 := tendsto_integral_mul_of_L2
    (fun N => (hE_m N).mul ((measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const (p + 1)))
    (hE0_m.mul ((measurable_phiTorusFn k hm h).pow_const (p + 1))) hWc_mN hWc_m
    hEW_p1.2.1 hEW_p1.1 hWc_sqN hWc2.1 hEW_p1.2.2 hWc2.2
  -- Limit 2 (LHS term 2: 4 lam * ...)
  have hWp_L8 := tendsto_wickSmeared_one_pow_L8 mL hmL hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd p hp
  have hEWp_L4 : Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p -
      Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ p) ^ 4 ∂gffMeasure mL hmL) atTop (nhds 0) :=
    tendsto_L2q_mul_of_L4q 2 hE_m hE0_m
      (fun N => (measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const p)
      ((measurable_phiTorusFn k hm h).pow_const p) (hE_int 8) (hE0_int 8)
      (fun N => memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd) p) 8 1 (by simp)))
      hWp_L8.1 (hE_L 4 (by omega)) hWp_L8.2
  have hEWp_4N : ∀ N, Integrable (fun ω => (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) ^ 4) (gffMeasure mL hmL) := fun N =>
    (integrable_mul_of_sq' ((hE_m N).pow_const 4)
      (((measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const p).pow_const 4)
      ((hE_int 8 N).congr (Eventually.of_forall fun _ => by ring))
      ((memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd) (p * 8) 1 (by simp))).congr
        (Eventually.of_forall fun _ => by dsimp only; ring))).congr (Eventually.of_forall fun _ => by ring)
  have hEWp_40 : Integrable (fun ω => (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ p) ^ 4) (gffMeasure mL hmL) :=
    (integrable_mul_of_sq' (hE0_m.pow_const 4) (((measurable_phiTorusFn k hm h).pow_const p).pow_const 4)
      ((hE0_int 8).congr (Eventually.of_forall fun _ => by ring))
      (hWp_L8.1.congr (Eventually.of_forall fun _ => by unfold phiTorusFn phiTorus; dsimp only [mL, L, cL, LLu, Lu]; ring))).congr
        (Eventually.of_forall fun _ => by ring)
  have hEWpWc_L2 := tendsto_L2_mul_of_L4
    (fun N => (hE_m N).mul ((measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const p))
    (hE0_m.mul ((measurable_phiTorusFn k hm h).pow_const p)) hWc_mN hWc_m
    hEWp_4N hEWp_40 hWc_4N hWc4.1 hEWp_L4 hWc4.2
  have hP_bd : ∀ N, Continuous (fourierPartialSum N u) ∧ ∃ C ≥ 0, ∀ y ∈ unitSquare, |fourierPartialSum N u y| ≤ C := fun N => by
    have hc : Continuous (fourierPartialSum N u) := continuous_finsetSum (box2D N) fun j _ => continuous_const.mul (continuous_fourierBasis2D j)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨hc, max C 0, le_max_right _ _, fun y hy => (by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _)⟩
  have hW3_L2_base := tendsto_wickSmeared_three_fourierPartialSum_L2 L R hk mL hmL g hg
  have hW3_mN : ∀ N, Measurable (fun ω => cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) := fun N => by
    obtain ⟨hc, C, hCnn, hC⟩ := hP_bd N
    exact (measurable_wickSmeared_box2D mL N 3 hc.measurable hCnn hC).const_mul cL
  have hW3_sqN : ∀ N, Integrable (fun ω => (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ^ 2) (gffMeasure mL hmL) := fun N => by
    obtain ⟨hc, C, hCnn, hC⟩ := hP_bd N
    exact ((memLp_wickSmeared mL hmL N 3 hc.measurable hCnn hC 2 (by simp)).integrable_sq.const_mul (cL ^ 2)).congr
      (Eventually.of_forall fun _ => by ring)
  have hW3_sq0 : Integrable (fun ω => (cubicTorusFn k hm g ω) ^ 2) (gffMeasure mL hmL) := by
    have hb : Integrable (fun ω => (wickSmeared3LimitRep mL hmL hu_m g.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L g.abs_le_supNorm y) ω) ^ 2) (gffMeasure mL hmL) :=
      (Lp.memLp (wickSmearedLimit mL hmL (by omega : 1 ≤ 3) hu_m g.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L g.abs_le_supNorm y))).integrable_sq.congr
        ((wickSmeared3LimitRep_ae_eq mL hmL hu_m g.supNorm_nonneg
          (fun y _ => abs_torusEmbed_le L g.abs_le_supNorm y)).symm.mono fun ω hω => by dsimp only; rw [hω])
    exact (hb.const_mul (cL ^ 2)).congr (Eventually.of_forall fun ω => by unfold cubicTorusFn cubicTorus; dsimp only [cL, L]; ring)
  have hW3_L2 : Tendsto (fun N => ∫ ω, (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω - cubicTorusFn k hm g ω) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := by
    have hrew : ∀ N, ∫ ω, (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω - cubicTorusFn k hm g ω) ^ 2 ∂gffMeasure mL hmL =
        cL ^ 2 * ∫ ω, (wickSmeared mL N 3 (fourierPartialSum N u) ω -
          wickSmeared3LimitRep mL hmL hu_m g.supNorm_nonneg (fun y _ => abs_torusEmbed_le L g.abs_le_supNorm y) ω) ^ 2 ∂gffMeasure mL hmL := fun N => by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by unfold cubicTorusFn cubicTorus; dsimp only [cL, L, u]; ring)
    simp_rw [hrew]; simpa [mul_zero] using hW3_L2_base.const_mul (cL ^ 2)
  have hEWp_mN : ∀ N, Measurable (fun ω => Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) := fun N =>
    (hE_m N).mul ((measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const p)
  have hEWp_m0 : Measurable (fun ω => Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ p) :=
    hE0_m.mul ((measurable_phiTorusFn k hm h).pow_const p)
  have hlim2 := tendsto_integral_mul_of_L2 (X := fun N ω => (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) * (cL * wickSmeared mL N n v ω))
    (X₀ := fun ω => (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ p) * W_curr ω)
    (fun N => (hEWp_mN N).mul (hWc_mN N)) (hEWp_m0.mul hWc_m) hW3_mN (measurable_cubicTorusFn k hm g)
    (fun N => (integrable_mul_of_sq' ((hEWp_mN N).pow_const 2) ((hWc_mN N).pow_const 2)
      ((hEWp_4N N).congr (Eventually.of_forall fun _ => by dsimp only; ring))
      ((hWc_4N N).congr (Eventually.of_forall fun _ => by dsimp only; ring))).congr (Eventually.of_forall fun _ => by dsimp only; ring))
    ((integrable_mul_of_sq' (hEWp_m0.pow_const 2) (hWc_m.pow_const 2)
      (hEWp_40.congr (Eventually.of_forall fun _ => by dsimp only; ring))
      (hWc4.1.congr (Eventually.of_forall fun _ => by dsimp only; ring))).congr (Eventually.of_forall fun _ => by dsimp only; ring))
    hW3_sqN hW3_sq0 hEWpWc_L2 hW3_L2
  -- Limit 3 (RHS term 1: n * ...)
  have hEW_p := hEW_L2 p (by omega)
  have hWprev_L2_base := tendsto_wickSmeared_mul_fourierPartialSum_L2 L R hk mL hmL (by omega : 1 ≤ n - 1) f g hg
    (hWp_m.const_mul cL⁻¹) (hWp_ae.mono fun ω hω => by
      dsimp only [cL, L] at *; rw [hω, ← mul_assoc, inv_mul_cancel₀ hcL_pos.ne', one_mul])
  have hWprev_L2 : Tendsto (fun N => ∫ ω, (cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω - W_prev ω) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := by
    have hrew : ∀ N, ∫ ω, (cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω - W_prev ω) ^ 2 ∂gffMeasure mL hmL =
        cL ^ 2 * ∫ ω, (wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω - cL⁻¹ * W_prev ω) ^ 2 ∂gffMeasure mL hmL := fun N => by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [← mul_pow]; congr 1; field_simp [hcL_pos.ne']
    simp_rw [hrew]; simpa [mul_zero] using hWprev_L2_base.const_mul (cL ^ 2)
  have hWp_mN : ∀ N, Measurable (fun ω => cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω) := fun N => by
    obtain ⟨hc, C, hCnn, hC⟩ := hP_bd N
    exact (measurable_wickSmeared_box2D mL N (n - 1) (show Measurable (fun y => v y * fourierPartialSum N u y) from hv_m.mul hc.measurable)
      (mul_nonneg f.supNorm_nonneg hCnn)
      (fun y hy => by rw [abs_mul]; exact mul_le_mul (hv_bd y hy) (hC y hy) (abs_nonneg _) f.supNorm_nonneg)).const_mul cL
  have hWp_sqN : ∀ N, Integrable (fun ω => (cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω) ^ 2) (gffMeasure mL hmL) := fun N => by
    obtain ⟨hc, C, hCnn, hC⟩ := hP_bd N
    exact ((memLp_wickSmeared mL hmL N (n - 1) (show Measurable (fun y => v y * fourierPartialSum N u y) from hv_m.mul hc.measurable)
      (mul_nonneg f.supNorm_nonneg hCnn)
      (fun y hy => by rw [abs_mul]; exact mul_le_mul (hv_bd y hy) (hC y hy) (abs_nonneg _) f.supNorm_nonneg) 2 (by simp)).integrable_sq.const_mul (cL ^ 2)).congr
      (Eventually.of_forall fun _ => by ring)
  have hWp_sq0 : Integrable (fun ω => (W_prev ω) ^ 2) (gffMeasure mL hmL) :=
    (((Lp.memLp (wickSmearedLimit mL hmL (by omega : 1 ≤ n - 1)
      (show Measurable (fun y => v y * u y) from hv_m.mul hu_m) (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)
      (fun y _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y)
          (abs_torusEmbed_le L g.abs_le_supNorm y) (abs_nonneg _) f.supNorm_nonneg))).integrable_sq).const_mul (cL ^ 2)).congr
      (hWp_ae.symm.mono fun ω hω => by dsimp only [mL, cL, L, v, u] at *; rw [← hω, mul_pow])
  have hlim3 := tendsto_integral_mul_of_L2 (X := fun N ω => Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p)
    (X₀ := fun ω => Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ p)
    hEWp_mN hEWp_m0 hWp_mN hWp_m hEW_p.2.1 hEW_p.1 hWp_sqN hWp_sq0 hEW_p.2.2 hWprev_L2
  -- Limit 4 (RHS term 2: p * l2Inner g h * ...)
  have hEW_pm := hEW_L2 (p - 1) (by omega)
  have hlim4 := tendsto_integral_mul_of_L2
    (X := fun N ω => Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ (p - 1))
    (X₀ := fun ω => Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm h ω) ^ (p - 1))
    (fun N => (hE_m N).mul ((measurable_wickSmeared_box2D mL N 1 hLLu_m (mul_nonneg hcL h.supNorm_nonneg) hLLu_bd).pow_const (p - 1)))
    (hE0_m.mul ((measurable_phiTorusFn k hm h).pow_const (p - 1))) hWc_mN hWc_m
    hEW_pm.2.1 hEW_pm.1 hWc_sqN hWc2.1 hEW_pm.2.2 hWc2.2
  -- Combine limits and divide by partition function Z
  have heq_gff := tendsto_nhds_unique ((hlim1.add (hlim2.const_mul (4 * lam))).congr hcut)
    ((hlim3.const_mul (n : ℝ)).add (((tendsto_sum_fourierCoeff2D_mul L R hk g h hg (TestFnR2.massiveLap_supportedIn m hg)).const_mul (p : ℝ)).mul hlim4))
  simp only [Pi.mul_apply] at heq_gff
  have hmul := congrArg ((phi4Partition mL hmL lamL)⁻¹ * ·) heq_gff
  have hr : ∀ (F G : GFFSample → ℝ), (∀ ω, F ω = Real.exp (-lamL * wickActionLimitRep mL hmL ω) * G ω) →
      (phi4Partition mL hmL lamL)⁻¹ * ∫ ω, F ω ∂gffMeasure mL hmL = ∫ ω, G ω ∂μ := fun F G hFG => by
    dsimp only [μ]; unfold torusMeasure; rw [integral_phi4Measure_eq]; congr 1
    exact integral_congr_ae (Eventually.of_forall hFG)
  rw [mul_add, mul_add, ← mul_assoc _ (4 * lam), mul_comm _ (4 * lam), mul_assoc (4 * lam),
    ← mul_assoc _ (n : ℝ), mul_comm _ (n : ℝ), mul_assoc (n : ℝ),
    ← mul_assoc _ ((p : ℝ) * TestFnR2.l2Inner g h), mul_comm _ ((p : ℝ) * TestFnR2.l2Inner g h),
    mul_assoc ((p : ℝ) * TestFnR2.l2Inner g h),
    hr _ (fun ω => phiTorusFn k hm h ω * (W_curr ω * (phiTorusFn k hm h ω) ^ p)) (fun _ => by rw [pow_succ]; ring),
    hr _ (fun ω => cubicTorusFn k hm g ω * W_curr ω * (phiTorusFn k hm h ω) ^ p) (fun _ => by ring),
    hr _ (fun ω => W_prev ω * (phiTorusFn k hm h ω) ^ p) (fun _ => by ring),
    hr _ (fun ω => W_curr ω * (phiTorusFn k hm h ω) ^ (p - 1)) (fun _ => by ring)] at hmul
  linarith

/-! ### 3. The Four Continuum Torus Stein Identities -/

private lemma quadTorusFn_sq_ae_eq (k : ℕ) {m : ℝ} (hm : 0 < m) (g : TestFnR2) :
    quadTorusFn k hm (g * g) =ᵐ[gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)]
      fun ω => ((2 ^ k : ℕ) : ℝ) ^ 2 * (wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)
        (by omega : 1 ≤ 3 - 1)
        (show Measurable (fun y => torusEmbed (2 ^ k) g.toFun y * torusEmbed (2 ^ k) g.toFun y) from
          (measurable_torusEmbed (2 ^ k) g.measurable).mul (measurable_torusEmbed (2 ^ k) g.measurable))
        (mul_nonneg g.supNorm_nonneg g.supNorm_nonneg)
        (fun y _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_torusEmbed_le (2 ^ k) g.abs_le_supNorm y)
            (abs_torusEmbed_le (2 ^ k) g.abs_le_supNorm y) (abs_nonneg _) g.supNorm_nonneg) : GFFSample → ℝ) ω := by
  have hLp : wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm) (by omega : 1 ≤ 2)
      (measurable_torusEmbed (2 ^ k) (g * g).measurable) (g * g).supNorm_nonneg
      (fun y _ => abs_torusEmbed_le (2 ^ k) (g * g).abs_le_supNorm y) =
      wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm) (by omega : 1 ≤ 3 - 1)
        (show Measurable (fun y => torusEmbed (2 ^ k) g.toFun y * torusEmbed (2 ^ k) g.toFun y) from
          (measurable_torusEmbed (2 ^ k) g.measurable).mul (measurable_torusEmbed (2 ^ k) g.measurable))
        (mul_nonneg g.supNorm_nonneg g.supNorm_nonneg)
        (fun y _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_torusEmbed_le (2 ^ k) g.abs_le_supNorm y)
            (abs_torusEmbed_le (2 ^ k) g.abs_le_supNorm y) (abs_nonneg _) g.supNorm_nonneg) :=
    wickSmearedLimit_ae_eq_of_ae_test _ _ _ _ _ _ _ _ (Eventually.of_forall fun _ => rfl)
  exact (wickSmeared2LimitRep_ae_eq _ _ _ _ _).mono fun ω hω => by unfold quadTorusFn; dsimp only; rw [hω, hLp]

/-- **(a) Cubic-Linear Continuum Torus Stein Identity (`F = :φ³:(g)`):**
`∫ φ(h) :φ³:(g) = 3 ∫ :φ²:(g²) - 4 lam ∫ (:φ³:(g))²`. -/
theorem torus_stein_cubic_linear {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam
    let h := g.massiveLap m
    ∫ ω, phiTorusFn k hm h ω * cubicTorusFn k hm g ω ∂μ =
      3 * ∫ ω, quadTorusFn k hm (g * g) ω ∂μ -
      4 * lam * ∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ := by
  intro μ h
  have hst := torus_stein_wick_mul_pow hk hm hlam g g hg hg (n := 3) (by omega) le_rfl 0 (by omega)
    (measurable_cubicTorusFn k hm g) (measurable_quadTorusFn k hm (g * g))
    ((wickSmeared3LimitRep_ae_eq _ _ _ _ _).mono fun ω hω => by unfold cubicTorusFn cubicTorus; dsimp only; rw [hω])
    (quadTorusFn_sq_ae_eq k hm g)
  simp only [pow_zero, mul_one, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at hst
  simpa only [sq] using hst

/-- **(b) Cubic-Quadratic-Linear Continuum Torus Stein Identity (`F = :φ³:(g) φ(h)²`):**
`∫ φ(h) (:φ³:(g) φ(h)²) = 3 ∫ :φ²:(g²) φ(h)² + 2 ⟨g, h⟩ ∫ :φ³:(g) φ(h) - 4 lam ∫ :φ³:(g)² φ(h)²`. -/
theorem torus_stein_cubic_linear_sq {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam
    let h := g.massiveLap m
    ∫ ω, phiTorusFn k hm h ω * (cubicTorusFn k hm g ω * (phiTorusFn k hm h ω) ^ 2) ∂μ =
      3 * ∫ ω, quadTorusFn k hm (g * g) ω * (phiTorusFn k hm h ω) ^ 2 ∂μ +
      2 * TestFnR2.l2Inner g h * ∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ -
      4 * lam * ∫ ω, (cubicTorusFn k hm g ω) ^ 2 * (phiTorusFn k hm h ω) ^ 2 ∂μ := by
  intro μ h
  have hst := torus_stein_wick_mul_pow hk hm hlam g g hg hg (n := 3) (by omega) le_rfl 2 le_rfl
    (measurable_cubicTorusFn k hm g) (measurable_quadTorusFn k hm (g * g))
    ((wickSmeared3LimitRep_ae_eq _ _ _ _ _).mono fun ω hω => by unfold cubicTorusFn cubicTorus; dsimp only; rw [hω])
    (quadTorusFn_sq_ae_eq k hm g)
  simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hst
  simpa only [sq] using hst

/-- **(c) Quad-Linear Continuum Torus Stein Identity (`F = :φ²:(g²) φ(h)`):**
`∫ φ(h) (:φ²:(g²) φ(h)) = 2 ∫ φ(g³) φ(h) + ⟨g, h⟩ ∫ :φ²:(g²) - 4 lam ∫ :φ²:(g²) :φ³:(g) φ(h)`. -/
theorem torus_stein_quad_linear {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam
    let h := g.massiveLap m
    ∫ ω, phiTorusFn k hm h ω * (quadTorusFn k hm (g * g) ω * phiTorusFn k hm h ω) ∂μ =
      2 * ∫ ω, phiTorusFn k hm (g * g * g) ω * phiTorusFn k hm h ω ∂μ +
      TestFnR2.l2Inner g h * ∫ ω, quadTorusFn k hm (g * g) ω ∂μ -
      4 * lam * ∫ ω, quadTorusFn k hm (g * g) ω * cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ := by
  intro μ h
  have hmL := torusMass_pos (pow2_ge_one k) hm
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hprod_m : Measurable (fun y => torusEmbed (2 ^ k) (g * g).toFun y * torusEmbed (2 ^ k) g.toFun y) :=
    (measurable_torusEmbed (2 ^ k) (g * g).measurable).mul (measurable_torusEmbed (2 ^ k) g.measurable)
  have hprod_bd : ∀ y ∈ unitSquare, |torusEmbed (2 ^ k) (g * g).toFun y * torusEmbed (2 ^ k) g.toFun y| ≤
      (g * g).supNorm * g.supNorm := fun y _ => by
    rw [abs_mul]
    exact mul_le_mul (abs_torusEmbed_le (2 ^ k) (g * g).abs_le_supNorm y)
      (abs_torusEmbed_le (2 ^ k) g.abs_le_supNorm y) (abs_nonneg _) (g * g).supNorm_nonneg
  have hg3_ae : phiTorusFn k hm (g * g * g) =ᵐ[gffMeasure (torusMass (2 ^ k) m) hmL]
      fun ω => cL * (wickSmearedLimit (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 2 - 1)
        hprod_m (mul_nonneg (g * g).supNorm_nonneg g.supNorm_nonneg) hprod_bd : GFFSample → ℝ) ω := by
    have hLp : wickSmearedLimit (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 1)
        ((measurable_torusEmbed (2 ^ k) (g * g * g).measurable).const_mul cL) (mul_nonneg hcL (g * g * g).supNorm_nonneg)
        (fun y _ => by
          rw [abs_mul, abs_of_nonneg hcL]
          exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (g * g * g).abs_le_supNorm y) hcL) =
        cL • wickSmearedLimit (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 1)
          hprod_m (mul_nonneg (g * g).supNorm_nonneg g.supNorm_nonneg) hprod_bd := by
      rw [← wickSmearedLimit_const_mul hmL (by omega : 1 ≤ 1) cL]
      exact wickSmearedLimit_ae_eq_of_ae_test hmL (by omega : 1 ≤ 1) _ _ _ _ _ _
        (Eventually.of_forall fun _ => rfl)
    filter_upwards [phiSmeared_ae_eq _ hmL _ _ _,
      Lp.coeFn_smul cL (wickSmearedLimit (torusMass (2 ^ k) m) hmL (by omega : 1 ≤ 1)
        hprod_m (mul_nonneg (g * g).supNorm_nonneg g.supNorm_nonneg) hprod_bd)] with ω h1 h2
    unfold phiTorusFn phiTorus; rw [h1, hLp, h2, Pi.smul_apply, smul_eq_mul]
  have hst := torus_stein_wick_mul_pow hk hm hlam (g * g) g (TestFnR2.supportedIn_mul hg) hg (n := 2) le_rfl (by omega) 1 (by omega)
    (measurable_quadTorusFn k hm (g * g)) (measurable_phiTorusFn k hm (g * g * g))
    ((wickSmeared2LimitRep_ae_eq _ _ _ _ _).mono fun ω hω => by unfold quadTorusFn; dsimp only; rw [hω]) hg3_ae
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Nat.sub_self, pow_one, pow_zero, mul_one] at hst
  have hcomm : ∫ ω, cubicTorusFn k hm g ω * quadTorusFn k hm (g * g) ω * phiTorusFn k hm h ω ∂μ =
      ∫ ω, quadTorusFn k hm (g * g) ω * cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rwa [hcomm] at hst

/-- **(d) Linear-Cube Continuum Torus Stein Identity (`F = φ(g³)`):**
`∫ φ(h) φ(g³) = ∫ g⁴ - 4 lam ∫ φ(g³) :φ³:(g)`. -/
theorem torus_stein_linear_cube {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam
    let h := g.massiveLap m
    ∫ ω, phiTorusFn k hm h ω * phiTorusFn k hm (g * g * g) ω ∂μ =
      (∫ x : ℝ × ℝ, (g.toFun x) ^ 4) -
      4 * lam * ∫ ω, phiTorusFn k hm (g * g * g) ω * cubicTorusFn k hm g ω ∂μ := by
  intro μ h
  have hsd := torus_schwinger_dyson_gff hk hm hlam g (g * g * g) hg
    (TestFnR2.supportedIn_mul (TestFnR2.supportedIn_mul hg)) 1 le_rfl (by omega)
  have hmL := torusMass_pos (pow2_ge_one k) hm
  have hlamL := torusCoupling_nonneg (2 ^ k) hlam
  have hZ := phi4Partition_pos (torusMass (2 ^ k) m) hmL hlamL
  have hmul := congrArg ((phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam))⁻¹ * ·) hsd
  simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_one, pow_zero, mul_one] at hmul
  rw [mul_add, ← mul_assoc, mul_comm _ (4 * lam), mul_assoc,
    ← mul_assoc _ (TestFnR2.l2Inner g (g * g * g)), mul_comm _ (TestFnR2.l2Inner g (g * g * g)), mul_assoc,
    show ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hmL ω)
      ∂gffMeasure (torusMass (2 ^ k) m) hmL = phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam) from rfl,
    mul_assoc, inv_mul_cancel₀ hZ.ne', mul_one] at hmul
  have hl2 : TestFnR2.l2Inner g (g * g * g) = ∫ x : ℝ × ℝ, (g.toFun x) ^ 4 := by
    unfold TestFnR2.l2Inner; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [TestFnR2.mul_toFun]; ring)
  have h1 : (phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam))⁻¹ *
      ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hmL ω) *
        (phiTorusFn k hm h ω * phiTorusFn k hm (g * g * g) ω) ∂gffMeasure (torusMass (2 ^ k) m) hmL =
      ∫ ω, phiTorusFn k hm h ω * phiTorusFn k hm (g * g * g) ω ∂μ := by
    dsimp only [μ]; unfold torusMeasure; rw [integral_phi4Measure_eq]
  have h2 : (phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam))⁻¹ *
      ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hmL ω) *
        (cubicTorusFn k hm g ω * phiTorusFn k hm (g * g * g) ω) ∂gffMeasure (torusMass (2 ^ k) m) hmL =
      ∫ ω, phiTorusFn k hm (g * g * g) ω * cubicTorusFn k hm g ω ∂μ := by
    dsimp only [μ]; unfold torusMeasure; rw [integral_phi4Measure_eq]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [h1, h2, hl2] at hmul; linarith

end

end EverythingIsALie.Bridge.Phi42D
