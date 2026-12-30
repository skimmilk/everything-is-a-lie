/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SimpleC1LoopApprox

/-!
# Genuinely Non-Star-Shaped Smooth `C¹` Simple Closed Loop Witness (`horseshoeC1Loop`)

Constructs an explicit smooth `C¹` curved horseshoe (C-shaped tubular loop around a circular arc of
angle `5 π / 3 > π`):
`u(t) = 2 + (1 / 4) cos(2 π t)`, `θ(t) = (5 π / 6) sin(2 π t)`,
`γ(t) = (u(t) cos θ(t), u(t) sin θ(t))`.

Proves:
1. `horseshoeC1Loop : SimpleC1ClosedLoop` (smooth `1`-periodic, everywhere nonzero velocity
   including at closure `γ'(0) = γ'(1) ≠ 0`, injective on `[0, 1)`).
2. Exact open interior `horseshoeInterior` with `isOpen_horseshoeInterior` and
   `frontier_horseshoeInterior : frontier horseshoeInterior = Set.range horseshoeC1Loop.pos`.
3. **Genuine non-star-shapedness (`horseshoeInterior_not_starShaped`):**
   `¬ ∃ p : ℝ × ℝ, ∀ x ∈ horseshoeInterior, closedSeg p x ⊆ horseshoeInterior` — NO point in `ℝ²`
   sees every point of the interior without crossing the curve.
4. Exact curved area `curvedSignedArea horseshoeC1Loop = 5 * π ^ 2 / 12` via FTC, and instantiation
   of `tendsto_simpleC1_inscribed_masterField` giving the `N → ∞` then `n → ∞` limit
   `Real.exp (-5 * π ^ 2 / 24)` for every phase-shift sequence.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

/-! ### 1. Parametrization, Derivatives, Velocity Nonvanishing, and Injectivity -/

/-- Radial profile `u(t) = 2 + (1 / 4) cos(2 π t) ∈ [7/4, 9/4]` of the curved horseshoe loop. -/
def horseshoeRad (t : ℝ) : ℝ := 2 + (1 / 4 : ℝ) * Real.cos (2 * π * t)

/-- Angular profile `θ(t) = (5 π / 6) sin(2 π t) ∈ [-5π/6, 5π/6]` of the curved horseshoe loop. -/
def horseshoeAng (t : ℝ) : ℝ := (5 * π / 6 : ℝ) * Real.sin (2 * π * t)

/-- Position map `(u(t) cos θ(t), u(t) sin θ(t))` of the smooth curved horseshoe loop. -/
def horseshoePos (t : ℝ) : ℝ × ℝ :=
  (horseshoeRad t * Real.cos (horseshoeAng t), horseshoeRad t * Real.sin (horseshoeAng t))

/-- Exact derivative of `horseshoeRad`. -/
def horseshoeRad' (t : ℝ) : ℝ := -(π / 2 : ℝ) * Real.sin (2 * π * t)

/-- Exact derivative of `horseshoeAng`. -/
def horseshoeAng' (t : ℝ) : ℝ := (5 * π ^ 2 / 3 : ℝ) * Real.cos (2 * π * t)

/-- Exact velocity map `γ'(t)` of the smooth curved horseshoe loop. -/
def horseshoeVel (t : ℝ) : ℝ × ℝ :=
  (horseshoeRad' t * Real.cos (horseshoeAng t) - horseshoeRad t * Real.sin (horseshoeAng t) * horseshoeAng' t,
   horseshoeRad' t * Real.sin (horseshoeAng t) + horseshoeRad t * Real.cos (horseshoeAng t) * horseshoeAng' t)

private lemma horseshoeRad_bounds (t : ℝ) : (7 / 4 : ℝ) ≤ horseshoeRad t ∧ horseshoeRad t ≤ 9 / 4 := by
  unfold horseshoeRad
  have h1 := Real.neg_one_le_cos (2 * π * t)
  have h2 := Real.cos_le_one (2 * π * t)
  constructor <;> linarith

private lemma horseshoeAng_abs_le (t : ℝ) : |horseshoeAng t| ≤ 5 * π / 6 := by
  unfold horseshoeAng
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * π / 6)]
  nlinarith [Real.abs_sin_le_one (2 * π * t), Real.pi_pos]

private lemma horseshoe_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => (horseshoePos s).1) (horseshoeVel t).1 t ∧
    HasDerivAt (fun s => (horseshoePos s).2) (horseshoeVel t).2 t := by
  have h2π : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hrad : HasDerivAt horseshoeRad (horseshoeRad' t) t :=
    ((h2π.cos.const_mul (1 / 4 : ℝ)).const_add 2).congr_deriv (by unfold horseshoeRad'; ring)
  have hang : HasDerivAt horseshoeAng (horseshoeAng' t) t :=
    (h2π.sin.const_mul (5 * π / 6 : ℝ)).congr_deriv (by unfold horseshoeAng'; ring)
  exact ⟨(hrad.mul hang.cos).congr_deriv (by unfold horseshoeVel; ring),
    (hrad.mul hang.sin).congr_deriv (by unfold horseshoeVel; ring)⟩

private lemma horseshoe_periodic (t : ℝ) : horseshoePos (t + 1) = horseshoePos t := by
  have hrew : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  unfold horseshoePos horseshoeRad horseshoeAng
  rw [hrew, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma horseshoe_vel_ne_zero (t : ℝ) : horseshoeVel t ≠ (0, 0) := by
  intro h0
  have hns : normSq2 (horseshoeVel t) = 0 := by rw [h0]; simp [normSq2]
  have hpolar : normSq2 (horseshoeVel t) =
      horseshoeRad' t ^ 2 + (horseshoeRad t * horseshoeAng' t) ^ 2 := by
    unfold normSq2 horseshoeVel
    linear_combination (horseshoeRad' t ^ 2 + (horseshoeRad t * horseshoeAng' t) ^ 2) *
      Real.sin_sq_add_cos_sq (horseshoeAng t)
  have hrad_ge := (horseshoeRad_bounds t).1
  have hpi : 3 < π := Real.pi_gt_three
  have hlb1 : (π / 2) ^ 2 * Real.sin (2 * π * t) ^ 2 ≤ horseshoeRad' t ^ 2 := by
    unfold horseshoeRad'; nlinarith
  have hlb2 : (π / 2) ^ 2 * Real.cos (2 * π * t) ^ 2 ≤ (horseshoeRad t * horseshoeAng' t) ^ 2 := by
    unfold horseshoeAng'
    have hcoeff : π / 2 ≤ horseshoeRad t * (5 * π ^ 2 / 3) := by nlinarith
    have hsq : (π / 2) ^ 2 ≤ (horseshoeRad t * (5 * π ^ 2 / 3)) ^ 2 := by nlinarith
    have hrew : (horseshoeRad t * (5 * π ^ 2 / 3 * Real.cos (2 * π * t))) ^ 2 =
        (horseshoeRad t * (5 * π ^ 2 / 3)) ^ 2 * Real.cos (2 * π * t) ^ 2 := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum_pos : 0 < (π / 2) ^ 2 := by positivity
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]

lemma angle_eq_of_cos_sin_eq {a b : ℝ} (hc : Real.cos a = Real.cos b)
    (hs : Real.sin a = Real.sin b) (hdiff : |a - b| < 2 * π) : a = b := by
  have hsin0 : Real.sin (a - b) = 0 := by rw [Real.sin_sub, hc, hs]; ring
  have hcos1 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
  have hpi : 0 < π := Real.pi_pos
  have hk_abs : |(k : ℝ)| < 2 := by
    have h1 : |(k : ℝ) * π| < 2 * π := by rw [hk]; exact hdiff
    rw [abs_mul, abs_of_pos hpi] at h1; nlinarith
  have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
    have h1 := abs_lt.mp hk_abs
    have hlo : (-2 : ℤ) < k := by exact_mod_cast h1.1
    have hhi : k < (2 : ℤ) := by exact_mod_cast h1.2
    omega
  rcases hk_int with rfl | rfl | rfl
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hk
    rw [← hk, Real.cos_neg, Real.cos_pi] at hcos1; norm_num at hcos1
  · rw [Int.cast_zero, zero_mul] at hk; linarith
  · rw [Int.cast_one, one_mul] at hk; rw [← hk, Real.cos_pi] at hcos1; norm_num at hcos1

private lemma horseshoe_injOn_Ico {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (heq : horseshoePos s = horseshoePos t) : s = t := by
  have hrad_sq : horseshoeRad s ^ 2 = horseshoeRad t ^ 2 := by
    have h1 : (horseshoePos s).1 ^ 2 + (horseshoePos s).2 ^ 2 =
        (horseshoePos t).1 ^ 2 + (horseshoePos t).2 ^ 2 := by rw [heq]
    have hL : (horseshoePos s).1 ^ 2 + (horseshoePos s).2 ^ 2 = horseshoeRad s ^ 2 := by
      unfold horseshoePos; linear_combination horseshoeRad s ^ 2 * Real.sin_sq_add_cos_sq (horseshoeAng s)
    have hR : (horseshoePos t).1 ^ 2 + (horseshoePos t).2 ^ 2 = horseshoeRad t ^ 2 := by
      unfold horseshoePos; linear_combination horseshoeRad t ^ 2 * Real.sin_sq_add_cos_sq (horseshoeAng t)
    linarith
  have hrad_pos_s : 0 < horseshoeRad s := by linarith [(horseshoeRad_bounds s).1]
  have hrad_pos_t : 0 < horseshoeRad t := by linarith [(horseshoeRad_bounds t).1]
  have hrad_eq : horseshoeRad s = horseshoeRad t := by nlinarith
  have hcos_2π : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by unfold horseshoeRad at hrad_eq; linarith
  have hcos_θ : Real.cos (horseshoeAng s) = Real.cos (horseshoeAng t) := by
    have h1 : horseshoeRad s * Real.cos (horseshoeAng s) = horseshoeRad t * Real.cos (horseshoeAng t) :=
      congrArg Prod.fst heq
    rw [hrad_eq] at h1
    exact mul_left_cancel₀ hrad_pos_t.ne' h1
  have hsin_θ : Real.sin (horseshoeAng s) = Real.sin (horseshoeAng t) := by
    have h1 : horseshoeRad s * Real.sin (horseshoeAng s) = horseshoeRad t * Real.sin (horseshoeAng t) :=
      congrArg Prod.snd heq
    rw [hrad_eq] at h1
    exact mul_left_cancel₀ hrad_pos_t.ne' h1
  have hθ_eq : horseshoeAng s = horseshoeAng t := by
    apply angle_eq_of_cos_sin_eq hcos_θ hsin_θ
    linarith [abs_sub (horseshoeAng s) (horseshoeAng t), horseshoeAng_abs_le s, horseshoeAng_abs_le t, Real.pi_pos]
  have hsin_2π : Real.sin (2 * π * s) = Real.sin (2 * π * t) :=
    mul_left_cancel₀ (by positivity : (5 * π / 6 : ℝ) ≠ 0) hθ_eq
  have h2π_eq : 2 * π * s = 2 * π * t := by
    apply angle_eq_of_cos_sin_eq hcos_2π hsin_2π
    have hst : |s - t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show 2 * π * s - 2 * π * t = (2 * π) * (s - t) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [hst, Real.pi_pos]
  exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h2π_eq

/-- Smooth `C¹` curved horseshoe simple closed loop in `ℝ²`. -/
def horseshoeC1Loop : SimpleC1ClosedLoop where
  pos := horseshoePos
  vel := horseshoeVel
  periodic := horseshoe_periodic
  hasDeriv := horseshoe_hasDerivAt
  cont_vel := by unfold horseshoeVel horseshoeRad horseshoeRad' horseshoeAng horseshoeAng'; fun_prop
  vel_ne_zero := horseshoe_vel_ne_zero
  injOn_Ico := fun s hs t ht heq => horseshoe_injOn_Ico hs.1 hs.2 ht.1 ht.2 heq

/-! ### 2. Open Interior, Exact Frontier, and Proof of Non-Star-Shapedness -/

private def toC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

private lemma continuous_toC : Continuous toC := by
  have h : toC = fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I :=
    funext fun q => by apply Complex.ext <;> simp [toC]
  rw [h]; fun_prop

private lemma norm_toC (q : ℝ × ℝ) : ‖toC q‖ = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [toC, sq]

/-- Polar-ellipse level function `16 (r - 2)² + (arg(x, y) / (5 π / 6))²` on `ℝ²`. -/
def horseshoeLevel (p : ℝ × ℝ) : ℝ :=
  16 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 2) ^ 2 +
    (Complex.arg (toC p) / (5 * π / 6 : ℝ)) ^ 2

/-- Open interior of the smooth curved horseshoe loop in `ℝ²`. -/
def horseshoeInterior : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (0 < p.1 ∨ p.2 ≠ 0) ∧ horseshoeLevel p < 1}

private lemma continuousAt_horseshoeLevel {p : ℝ × ℝ} (hp : 0 < p.1 ∨ p.2 ≠ 0) :
    ContinuousAt horseshoeLevel p := by
  have harg : ContinuousAt (fun q : ℝ × ℝ => Complex.arg (toC q)) p :=
    (Complex.continuousAt_arg hp).comp continuous_toC.continuousAt
  have hrad : ContinuousAt (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt
  exact (((hrad.sub continuousAt_const).pow 2).const_mul 16).add
    ((harg.div_const (5 * π / 6 : ℝ)).pow 2)

lemma isOpen_horseshoeInterior : IsOpen horseshoeInterior := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∨ p.2 ≠ 0}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_fst).union
    (isOpen_ne_fun continuous_snd continuous_const)
  have hcont_on : ContinuousOn horseshoeLevel U := fun _ hp => (continuousAt_horseshoeLevel hp).continuousWithinAt
  exact hcont_on.isOpen_inter_preimage hU_open isOpen_Iio

private lemma horseshoeLevel_polar {r θ : ℝ} (hr : 0 < r) (hθ : |θ| < π) :
    horseshoeLevel (r * Real.cos θ, r * Real.sin θ) =
      16 * (r - 2) ^ 2 + (θ / (5 * π / 6 : ℝ)) ^ 2 := by
  unfold horseshoeLevel
  have hsq : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [h1, Real.sqrt_sq hr.le]
  have harg : Complex.arg (toC (r * Real.cos θ, r * Real.sin θ)) = θ := by
    have hz : toC (r * Real.cos θ, r * Real.sin θ) =
        (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
      apply Complex.ext <;> simp [toC, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hz, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩]
  rw [hsq, harg]

private lemma horseshoeLevel_eq_one_on_curve (t : ℝ) :
    horseshoeLevel (horseshoePos t) = 1 := by
  have hrad_pos : 0 < horseshoeRad t := by linarith [(horseshoeRad_bounds t).1]
  have hθ_lt : |horseshoeAng t| < π := (horseshoeAng_abs_le t).trans_lt (by linarith [Real.pi_pos])
  unfold horseshoePos; rw [horseshoeLevel_polar hrad_pos hθ_lt]
  unfold horseshoeRad horseshoeAng
  rw [mul_div_cancel_left₀ _ (by positivity : (5 * π / 6 : ℝ) ≠ 0)]
  linear_combination Real.cos_sq_add_sin_sq (2 * π * t)

/-- Exact topological frontier of `horseshoeInterior` equals `Set.range horseshoeC1Loop.pos`. -/
theorem frontier_horseshoeInterior :
    frontier horseshoeInterior = Set.range horseshoeC1Loop.pos := by
  have hcl_sub : closure horseshoeInterior ⊆ {p : ℝ × ℝ | (0 < p.1 ∨ p.2 ≠ 0) ∧ horseshoeLevel p ≤ 1} := by
    let F : Set (ℝ × ℝ) := {p : ℝ × ℝ | (0 < p.1 ∨ p.2 ≠ 0) ∧ horseshoeLevel p ≤ 1}
    have hF_closed : IsClosed F := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro p hp
      by_cases hU : 0 < p.1 ∨ p.2 ≠ 0
      · have hgt : 1 < horseshoeLevel p := by
          have : ¬ horseshoeLevel p ≤ 1 := fun hle => hp ⟨hU, hle⟩
          linarith
        rcases Metric.eventually_nhds_iff.mp ((continuousAt_horseshoeLevel hU).eventually (Ioi_mem_nhds hgt)) with ⟨ε, hε, hball⟩
        exact ⟨ε, hε, fun q hq ⟨_, hle⟩ => by linarith [hball hq]⟩
      · have hp1 : p.1 ≤ 0 := by push Not at hU; exact hU.1
        have hp2 : p.2 = 0 := by push Not at hU; exact hU.2
        refine ⟨1 / 2, by norm_num, fun q hq ⟨_, hle⟩ => ?_⟩
        have hrad_ge : 7 / 4 ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
          have h1 : 16 * (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - 2) ^ 2 ≤ 1 := by
            unfold horseshoeLevel at hle; nlinarith [sq_nonneg (Complex.arg (toC q) / (5 * π / 6 : ℝ))]
          nlinarith
        have harg_le : |Complex.arg (toC q)| ≤ 5 * π / 6 := by
          have h1 : (Complex.arg (toC q) / (5 * π / 6 : ℝ)) ^ 2 ≤ 1 := by
            unfold horseshoeLevel at hle; nlinarith [sq_nonneg (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - 2)]
          have h2 : |Complex.arg (toC q) / (5 * π / 6 : ℝ)| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * π / 6)] at h2
          exact (div_le_one (by positivity)).mp h2
        have hq_dist : |q.1 - p.1| < 1 / 2 ∧ |q.2 - p.2| < 1 / 2 := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
          exact ⟨by simpa [Real.dist_eq] using hq.1, by simpa [Real.dist_eq] using hq.2⟩
        have hq2_lt : |q.2| < 1 / 2 := by simpa [hp2] using hq_dist.2
        have hq1_lt : q.1 < 1 / 2 := by linarith [(abs_lt.mp hq_dist.1).2, hp1]
        have hq_sq : (7 / 4 : ℝ) ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q.1 ^ 2 + q.2 ^ 2), hrad_ge]
        have hq1_neg : q.1 < -(3 / 2 : ℝ) := by
          have h2 : q.2 ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hq2_lt]
          by_contra hge; push Not at hge; nlinarith
        have htoC_ne : toC q ≠ 0 := fun h0 => by
          have : q.1 = 0 := congrArg Complex.re h0; linarith
        have hsin_sq : Real.sin (Complex.arg (toC q)) ^ 2 < 1 / 4 := by
          rw [Complex.sin_arg, norm_toC, div_pow]
          have hq2_sq : q.2 ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hq2_lt]
          rw [div_lt_iff₀ (by positivity)]
          change q.2 ^ 2 < 1 / 4 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2; nlinarith
        have hcos_neg : Real.cos (Complex.arg (toC q)) < 0 := by
          rw [Complex.cos_arg htoC_ne, norm_toC]
          change q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) < 0
          exact div_neg_of_neg_of_pos (by linarith) (by linarith)
        have hcos_lt : Real.cos (Complex.arg (toC q)) < -Real.sqrt 3 / 2 := by
          have hsq : Real.cos (Complex.arg (toC q)) ^ 2 > 3 / 4 := by
            linarith [Real.sin_sq_add_cos_sq (Complex.arg (toC q)), hsin_sq]
          have hsq3 : (-Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 3]
        have hcos_ge : -Real.sqrt 3 / 2 ≤ Real.cos (Complex.arg (toC q)) := by
          rw [← Real.cos_abs (Complex.arg (toC q))]
          have hmono := Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, harg_le.trans (by linarith [Real.pi_pos])⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
          have h56 : Real.cos (5 * π / 6) = -Real.sqrt 3 / 2 := by
            rw [show (5 * π / 6 : ℝ) = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
          linarith
        linarith
    exact closure_minimal (fun _ hp => ⟨hp.1, hp.2.le⟩) hF_closed
  have hrange_sub_cl : Set.range horseshoeC1Loop.pos ⊆ closure horseshoeInterior := by
    rintro _ ⟨t, rfl⟩
    let r₀ := horseshoeRad t
    let θ₀ := horseshoeAng t
    let seq : ℕ → ℝ × ℝ := fun k =>
      let s : ℝ := 1 - 1 / ((k : ℝ) + 2)
      ((2 + s * (r₀ - 2)) * Real.cos (s * θ₀), (2 + s * (r₀ - 2)) * Real.sin (s * θ₀))
    have hseq_tendsto : Tendsto seq atTop (nhds (horseshoePos t)) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun k => by dsimp only [Function.comp_def]; push_cast; ring_nf
      have hs_lim : Tendsto (fun k : ℕ => 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hr_lim : Tendsto (fun k : ℕ => 2 + (1 - (1 : ℝ) / ((k : ℝ) + 2)) * (r₀ - 2)) atTop (nhds r₀) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hs_lim.mul (tendsto_const_nhds (x := r₀ - 2)))
      have hθ_lim : Tendsto (fun k : ℕ => (1 - (1 : ℝ) / ((k : ℝ) + 2)) * θ₀) atTop (nhds θ₀) := by
        simpa using hs_lim.mul (tendsto_const_nhds (x := θ₀))
      exact (hr_lim.mul (Real.continuous_cos.continuousAt.tendsto.comp hθ_lim)).prodMk_nhds
        (hr_lim.mul (Real.continuous_sin.continuousAt.tendsto.comp hθ_lim))
    refine mem_closure_of_tendsto hseq_tendsto (Filter.Eventually.of_forall fun k => ?_)
    set s : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hs0 : 0 < s := by
      have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hs1 : s < 1 := by linarith
    have hrk_pos : 0 < 2 + s * (r₀ - 2) := by nlinarith [horseshoeRad_bounds t]
    have hθk_lt : |s * θ₀| < π := by
      rw [abs_mul, abs_of_pos hs0]; nlinarith [horseshoeAng_abs_le t, Real.pi_pos]
    have hlev_eq : horseshoeLevel (seq k) = s ^ 2 := by
      dsimp only [seq]; rw [horseshoeLevel_polar hrk_pos hθk_lt]
      have h1 : 16 * (r₀ - 2) ^ 2 + (θ₀ / (5 * π / 6 : ℝ)) ^ 2 = 1 := by
        dsimp only [r₀, θ₀, horseshoeRad, horseshoeAng]
        rw [mul_div_cancel_left₀ _ (by positivity : (5 * π / 6 : ℝ) ≠ 0)]
        linear_combination Real.cos_sq_add_sin_sq (2 * π * t)
      linear_combination s ^ 2 * h1
    have hU_mem : 0 < (seq k).1 ∨ (seq k).2 ≠ 0 := by
      by_contra hneg; push Not at hneg
      have hsin0 : Real.sin (s * θ₀) = 0 := (mul_eq_zero.mp hneg.2).resolve_left hrk_pos.ne'
      have hcos_le : Real.cos (s * θ₀) ≤ 0 := by nlinarith [hneg.1]
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
      have hm0 : m = 0 := by
        have h1 := abs_lt.mp hθk_lt; rw [← hm] at h1
        have hlo : (-1 : ℤ) < m := by
          have : -(1 : ℝ) * π < (m : ℝ) * π := by linarith
          exact_mod_cast (lt_of_mul_lt_mul_right this Real.pi_pos.le)
        have hhi : m < (1 : ℤ) := by
          have : (m : ℝ) * π < (1 : ℝ) * π := by linarith
          exact_mod_cast (lt_of_mul_lt_mul_right this Real.pi_pos.le)
        omega
      rw [hm0, Int.cast_zero, zero_mul] at hm; rw [← hm, Real.cos_zero] at hcos_le; linarith
    exact ⟨hU_mem, by rw [hlev_eq]; nlinarith⟩
  rw [frontier, isOpen_horseshoeInterior.interior_eq]
  ext p; constructor
  · rintro ⟨hp_cl, hp_nint⟩
    have hpF := hcl_sub hp_cl
    have hlev1 : horseshoeLevel p = 1 := by by_contra hne; exact hp_nint ⟨hpF.1, lt_of_le_of_ne hpF.2 hne⟩
    set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    set θ := Complex.arg (toC p)
    set c : ℝ := 4 * (r - 2)
    set s : ℝ := θ / (5 * π / 6 : ℝ)
    have hcs : c ^ 2 + s ^ 2 = 1 := by unfold horseshoeLevel at hlev1; dsimp only [c, s]; linarith
    set z : ℂ := ⟨c, s⟩
    have hz_norm : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, hcs]
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    have hcos_arg : Real.cos (Complex.arg z) = c := by rw [Complex.cos_arg hz_ne]; simp [z, hz_norm]
    have hsin_arg : Real.sin (Complex.arg z) = s := by rw [Complex.sin_arg]; simp [z, hz_norm]
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have h2π : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp [Real.pi_ne_zero]
    have hr_eq : horseshoeRad (Complex.arg z / (2 * π)) = r := by unfold horseshoeRad; rw [h2π, hcos_arg]; dsimp only [c]; ring
    have hθ_eq : horseshoeAng (Complex.arg z / (2 * π)) = θ := by unfold horseshoeAng; rw [h2π, hsin_arg]; dsimp only [s]; field_simp [Real.pi_ne_zero]
    have hr_pos : 0 < r := by
      have : c ^ 2 ≤ 1 := by linarith [sq_nonneg s]
      dsimp only [c] at this; nlinarith
    have hp_ne : toC p ≠ 0 := fun h0 => by
      have : ‖toC p‖ = 0 := by rw [h0, norm_zero]
      rw [norm_toC] at this; linarith
    change (horseshoeRad _ * Real.cos (horseshoeAng _), horseshoeRad _ * Real.sin (horseshoeAng _)) = p
    rw [hr_eq, hθ_eq]
    ext
    · rw [Complex.cos_arg hp_ne, norm_toC]; change r * (p.1 / r) = p.1; field_simp [hr_pos.ne']
    · rw [Complex.sin_arg, norm_toC]; change r * (p.2 / r) = p.2; field_simp [hr_pos.ne']
  · rintro ⟨t, rfl⟩
    have hlev : horseshoeLevel (horseshoeC1Loop.pos t) = 1 := horseshoeLevel_eq_one_on_curve t
    exact ⟨hrange_sub_cl ⟨t, rfl⟩, fun hp_int => by linarith [hp_int.2, hlev]⟩

/-- **Genuine Non-Star-Shapedness of `horseshoeInterior`:**
NO point `p ∈ ℝ²` sees every point of `horseshoeInterior` via straight line segments inside
`horseshoeInterior`. -/
theorem horseshoeInterior_not_starShaped :
    ¬ ∃ p : ℝ × ℝ, ∀ x ∈ horseshoeInterior, closedSeg p x ⊆ horseshoeInterior := by
  rintro ⟨p, hstar⟩
  have hpi : 0 < π := Real.pi_pos
  have hq0 : ((2 : ℝ), (0 : ℝ)) ∈ horseshoeInterior := by
    refine ⟨Or.inl (by norm_num), ?_⟩
    rw [show ((2 : ℝ), (0 : ℝ)) = (2 * Real.cos 0, 2 * Real.sin 0) by simp,
      horseshoeLevel_polar (by norm_num) (by simpa using hpi)]; norm_num
  have hqP : (-Real.sqrt 2, Real.sqrt 2) ∈ horseshoeInterior := by
    refine ⟨Or.inr (Real.sqrt_pos.mpr (by norm_num)).ne', ?_⟩
    have h1 : (-Real.sqrt 2, Real.sqrt 2) = (2 * Real.cos (3 * π / 4), 2 * Real.sin (3 * π / 4)) := by
      rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four]; ext <;> ring
    rw [h1, horseshoeLevel_polar (by norm_num) (by rw [abs_of_pos (by positivity)]; linarith),
      show (3 * π / 4 : ℝ) / (5 * π / 6 : ℝ) = 9 / 10 by field_simp [Real.pi_ne_zero]; ring]; norm_num
  have hqM : (-Real.sqrt 2, -Real.sqrt 2) ∈ horseshoeInterior := by
    refine ⟨Or.inr (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'), ?_⟩
    have h1 : (-Real.sqrt 2, -Real.sqrt 2) = (2 * Real.cos (-(3 * π / 4)), 2 * Real.sin (-(3 * π / 4))) := by
      rw [Real.cos_neg, Real.sin_neg, show (3 * π / 4 : ℝ) = π - π / 4 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ext <;> ring
    rw [h1, horseshoeLevel_polar (by norm_num) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith),
      show (-(3 * π / 4 : ℝ)) / (5 * π / 6 : ℝ) = -(9 / 10) by field_simp [Real.pi_ne_zero]; ring]; norm_num
  have hp_int : p ∈ horseshoeInterior := hstar _ hq0 (left_mem_closedSeg p (2, 0))
  have hp_norm_lt : p.1 ^ 2 + p.2 ^ 2 < (9 / 4 : ℝ) ^ 2 := by
    have h1 : 16 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 2) ^ 2 < 1 := by
      have := hp_int.2; unfold horseshoeLevel at this; nlinarith [sq_nonneg (Complex.arg (toC p) / (5 * π / 6 : ℝ))]
    have h3 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < 9 / 4 := by nlinarith
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2), Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]
  by_cases hpx : p.1 < 0
  · have hpy_ne : p.2 ≠ 0 := hp_int.1.resolve_left (by linarith)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    by_cases hpy : 0 < p.2
    · let s : ℝ := p.2 / (p.2 + Real.sqrt 2)
      have hz := hstar _ hqM ⟨s, ⟨div_nonneg hpy.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, rfl⟩
      have hzy : (segPos p (-Real.sqrt 2, -Real.sqrt 2) s).2 = 0 := by
        unfold segPos; dsimp only [s]; field_simp [(by linarith : p.2 + Real.sqrt 2 ≠ 0)]; ring
      have hzx : (segPos p (-Real.sqrt 2, -Real.sqrt 2) s).1 < 0 := by
        unfold segPos; dsimp only
        have hs1 : 0 < 1 - s := by dsimp only [s]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        nlinarith [div_pos hpy (by linarith : 0 < p.2 + Real.sqrt 2)]
      rcases hz.1 with h1 | h2
      · linarith
      · exact h2 hzy
    · have hpy_neg : p.2 < 0 := lt_of_le_of_ne (not_lt.mp hpy) hpy_ne
      let s : ℝ := (-p.2) / (-p.2 + Real.sqrt 2)
      have hz := hstar _ hqP ⟨s, ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, rfl⟩
      have hzy : (segPos p (-Real.sqrt 2, Real.sqrt 2) s).2 = 0 := by
        unfold segPos; dsimp only [s]; field_simp [(by linarith : -p.2 + Real.sqrt 2 ≠ 0)]; ring
      have hzx : (segPos p (-Real.sqrt 2, Real.sqrt 2) s).1 < 0 := by
        unfold segPos; dsimp only
        have hs1 : 0 < 1 - s := by dsimp only [s]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        nlinarith [div_pos (by linarith : 0 < -p.2) (by linarith : 0 < -p.2 + Real.sqrt 2)]
      rcases hz.1 with h1 | h2
      · linarith
      · exact h2 hzy
  · push Not at hpx
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    by_cases hpy : p.2 ≤ 0
    · have hz := hstar _ hqP ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      set z := segPos p (-Real.sqrt 2, Real.sqrt 2) (1 / 2)
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 < (7 / 4 : ℝ) ^ 2 := by
        have hrew : z.1 ^ 2 + z.2 ^ 2 =
            (p.1 ^ 2 + p.2 ^ 2 + 2 * Real.sqrt 2 ^ 2 + 2 * (-Real.sqrt 2 * p.1 + Real.sqrt 2 * p.2)) / 4 := by
          dsimp only [z, segPos]; ring
        have hdot : -Real.sqrt 2 * p.1 + Real.sqrt 2 * p.2 ≤ 0 := by nlinarith
        nlinarith
      have hz_r : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr hz_sq
      have : 1 < horseshoeLevel z := by
        unfold horseshoeLevel; nlinarith [sq_nonneg (Complex.arg (toC z) / (5 * π / 6 : ℝ))]
      linarith [hz.2]
    · push Not at hpy
      have hz := hstar _ hqM ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      set z := segPos p (-Real.sqrt 2, -Real.sqrt 2) (1 / 2)
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 < (7 / 4 : ℝ) ^ 2 := by
        have hrew : z.1 ^ 2 + z.2 ^ 2 =
            (p.1 ^ 2 + p.2 ^ 2 + 2 * Real.sqrt 2 ^ 2 + 2 * (-Real.sqrt 2 * p.1 - Real.sqrt 2 * p.2)) / 4 := by
          dsimp only [z, segPos]; ring
        have hdot : -Real.sqrt 2 * p.1 - Real.sqrt 2 * p.2 ≤ 0 := by nlinarith
        nlinarith
      have hz_r : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr hz_sq
      have : 1 < horseshoeLevel z := by
        unfold horseshoeLevel; nlinarith [sq_nonneg (Complex.arg (toC z) / (5 * π / 6 : ℝ))]
      linarith [hz.2]

/-! ### 3. Exact Curved Signed Area and Inscribed-Polygon Master-Field Limit -/

/-- Exact Green's-theorem signed area `curvedSignedArea horseshoeC1Loop = 5 * π ^ 2 / 12`. -/
theorem horseshoeC1Loop_curvedSignedArea :
    horseshoeC1Loop.curvedSignedArea = 5 * π ^ 2 / 12 := by
  unfold RegularC1ClosedCurve.curvedSignedArea RegularC1ClosedCurve.curvedArcSignedArea
  let F : ℝ → ℝ := fun t =>
    (5 * π / 6 : ℝ) * (4 * Real.sin (2 * π * t) + Real.sin (4 * π * t) / 4 +
      (1 / 16 : ℝ) * (Real.sin (2 * π * t) - Real.sin (2 * π * t) ^ 3 / 3)) + (5 * π ^ 2 / 6 : ℝ) * t
  have hderiv : ∀ t : ℝ, HasDerivAt F (cross2 (horseshoeC1Loop.pos t) (horseshoeC1Loop.vel t)) t := by
    intro t
    have h2π : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by simpa using (hasDerivAt_id t).const_mul (2 * π)
    have h4π : HasDerivAt (fun s : ℝ => 4 * π * s) (4 * π) t := by simpa using (hasDerivAt_id t).const_mul (4 * π)
    have hs2 := h2π.sin
    have hs4 := h4π.sin
    have hs3 := hs2.pow 3
    have hF := (((hs2.const_mul 4).add (hs4.div_const 4)).add
      ((hs2.sub (hs3.div_const 3)).const_mul (1 / 16 : ℝ))).const_mul (5 * π / 6 : ℝ)
      |>.add ((hasDerivAt_id t).const_mul (5 * π ^ 2 / 6 : ℝ))
    refine hF.congr_deriv ?_
    change _ = cross2 (horseshoePos t) (horseshoeVel t)
    have hpolar : cross2 (horseshoePos t) (horseshoeVel t) = horseshoeRad t ^ 2 * horseshoeAng' t := by
      unfold cross2 horseshoePos horseshoeVel
      linear_combination horseshoeRad t ^ 2 * horseshoeAng' t * Real.sin_sq_add_cos_sq (horseshoeAng t)
    rw [hpolar]; unfold horseshoeRad horseshoeAng'
    have hcos4 : Real.cos (4 * π * t) = 2 * Real.cos (2 * π * t) ^ 2 - 1 := by
      rw [show (4 * π * t : ℝ) = 2 * (2 * π * t) by ring, Real.cos_two_mul]
    have hsin2 : Real.sin (2 * π * t) ^ 2 = 1 - Real.cos (2 * π * t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * π * t)]
    rw [hcos4, hsin2]; ring
  have hint : IntervalIntegrable (fun t => cross2 (horseshoeC1Loop.pos t) (horseshoeC1Loop.vel t)) volume 0 1 := by
    unfold cross2
    exact (((continuous_fst.comp horseshoeC1Loop.cont_pos).mul (continuous_snd.comp horseshoeC1Loop.cont_vel)).sub
      ((continuous_snd.comp horseshoeC1Loop.cont_pos).mul (continuous_fst.comp horseshoeC1Loop.cont_vel))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
  dsimp only [F]
  have hs0 : Real.sin (2 * π * 0) = 0 := by simp
  have hs1 : Real.sin (2 * π * 1) = 0 := by simp [Real.sin_two_pi]
  have hs40 : Real.sin (4 * π * 0) = 0 := by simp
  have hs41 : Real.sin (4 * π * 1) = 0 := by
    rw [mul_one, show (4 * π : ℝ) = 2 * (2 * π) by ring, Real.sin_two_mul, Real.sin_two_pi]; ring
  rw [hs0, hs1, hs40, hs41]; ring

/-- **Inscribed-Polygon Master-Field Limit for the Non-Star-Shaped Curved Horseshoe Loop:**
for every phase-shift sequence `α : ℕ → ℝ`, the inscribed `n`-gons are simple generic polygons for
all `n ≥ N₀` with `U(N)`/`SU(N)` large-`N` limits converging as `n → ∞` to `exp(-5 π² / 24)`. -/
theorem horseshoeC1Loop_inscribed_masterField :
    horseshoeC1Loop.curvedSignedArea = 5 * π ^ 2 / 12 ∧
    (¬ ∃ p : ℝ × ℝ, ∀ x ∈ horseshoeInterior, closedSeg p x ⊆ horseshoeInterior) ∧
    ∀ (α : ℕ → ℝ), ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∃ P : (n : ℕ) → N₀ ≤ n → GenericPolygonalLoop,
        (∀ (n : ℕ) (hn : N₀ ≤ n),
          let Pn := P n hn
          let A_n := RegularC1ClosedCurve.polyShoelaceArea Pn.numVertices_pos Pn.vertex
          Pn.numVertices = n ∧
          Pn.vertex = horseshoeC1Loop.inscribedPolygonShift (α n) Pn.numVertices ∧
          (∀ i j, ¬ Pn.Crosses i j) ∧
          Pn.toPlanarMap.masterField Pn.canonicalWalk = Real.exp (-|A_n| / 2) ∧
          Tendsto (fun N : ℕ => Pn.toPlanarMap.uNLoopExpect N [Pn.canonicalWalk]) atTop
            (nhds ((Real.exp (-|A_n| / 2) : ℝ) : ℂ)) ∧
          Tendsto (fun N : ℕ => if h2 : 2 ≤ N then Pn.toPlanarMap.suNLoopExpect N h2 [Pn.canonicalWalk] else 0)
            atTop (nhds ((Real.exp (-|A_n| / 2) : ℝ) : ℂ))) ∧
        Tendsto (fun n : ℕ => if hn : N₀ ≤ n then (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk else 0)
          atTop (nhds (Real.exp (-5 * π ^ 2 / 24))) := by
  refine ⟨horseshoeC1Loop_curvedSignedArea, horseshoeInterior_not_starShaped, fun α => ?_⟩
  obtain ⟨_, N₀, hN₀, P, hpoly, _, hmf⟩ := horseshoeC1Loop.tendsto_simpleC1_inscribed_masterField α
  refine ⟨N₀, hN₀, P, fun n hn => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, _, _, _, _, h4, h5, h6⟩ := hpoly n hn
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hval : Real.exp (-|horseshoeC1Loop.curvedSignedArea| / 2) = Real.exp (-5 * π ^ 2 / 24) := by
      rw [horseshoeC1Loop_curvedSignedArea, abs_of_pos (by positivity : (0 : ℝ) < 5 * π ^ 2 / 12)]
      congr 1; ring
    rwa [hval] at hmf

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
