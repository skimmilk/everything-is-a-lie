/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessFigureEightBase

/-!
# Curved `C¹` Witness (d): Two-Circle Overlapping Lens (`V = 2, E = 4, F = 4`)

Constructs the multi-face curved two-circle overlapping lens — two unit circles centered at
`(±1 / 2, 0)` crossing transversely at `(0, ±√3 / 2)` (`V = 2` vertices, `E = 4` circular `C¹`
arcs, `F = 4` faces, `2 - 4 + 4 = 2`):

- **`twoCircleLensGraph : EmbeddedPiecewiseC1Graph (Fin 2) (Fin 4)`:**
  purely geometric circular arcs with canonical tangent-angle rotation system `(α, σ_ccw, σ, φ)`
  computed directly from `Complex.arg` at `±π/6, ±5π/6`;
- **`twoCircleLensMap : PlanarPiecewiseC1Map (Fin 2) (Fin 4)`:**
  proves `2 - 4 + 4 = 2` and exact positive boundary line-integral face areas:
  - Right crescent `f_R`: `π / 3 + √3 / 2 > 0`;
  - Middle lens `f_M`: `2 * π / 3 - √3 / 2 > 0`;
  - Left crescent `f_L`: `π / 3 + √3 / 2 > 0`;
  - Exterior face `f_∞`: `-(4 * π / 3 + √3 / 2) < 0`;
- **`twoCircleLens_additivity_and_limits`:**
  proves exact multi-face area additivity (`Area(f_R) + Area(f_M) = π`,
  `Area(f_L) + Area(f_M) = π`, `Area(f_R) + Area(f_M) + Area(f_L) = -Area(f_∞)`), exact `U(N)`
  and `SU(N)` large-`N` single-face area laws for all three bounded faces, and exact `U(N)`/`SU(N)`
  convergence for the composite right unit circle `C_R = [(0, true), (2, true)]` (`signedArea = π`).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction

noncomputable section

/-! ### 1. Circular `C¹` Arcs and Exact Trig Helper Lemmas -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma sin_five_pi_div_three : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]

private lemma cos_five_pi_div_six : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]

private lemma sin_five_pi_div_six : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- Unit-circle `C¹` arc `u ↦ (cx + cos(θ₀ + (θ₁ - θ₀) u), sin(θ₀ + (θ₁ - θ₀) u))` for
`0 < θ₁ - θ₀ < 2 π`. -/
def unitCircleArc (cx θ₀ θ₁ : ℝ) (hpos : 0 < θ₁ - θ₀) (hlt : θ₁ - θ₀ < 2 * Real.pi) :
    PiecewiseC1Arc :=
  let Δ := θ₁ - θ₀
  { pos := fun u => (cx + Real.cos (θ₀ + Δ * u), Real.sin (θ₀ + Δ * u))
    vel := fun u => (-Δ * Real.sin (θ₀ + Δ * u), Δ * Real.cos (θ₀ + Δ * u))
    hasDeriv := fun u _ => by
      have ha : HasDerivAt (fun s => θ₀ + Δ * s) Δ u := by
        simpa using ((hasDerivAt_id u).const_mul Δ).const_add θ₀
      exact ⟨(ha.cos.const_add cx).congr_deriv (by ring), ha.sin.congr_deriv (by ring)⟩
    cont_vel := by fun_prop
    vel_ne_zero := fun u _ h => by
      have h1 : -Δ * Real.sin (θ₀ + Δ * u) = 0 := congrArg Prod.fst h
      have h2 : Δ * Real.cos (θ₀ + Δ * u) = 0 := congrArg Prod.snd h
      have hsq : Δ ^ 2 = 0 := by
        linear_combination (-Δ * Real.sin (θ₀ + Δ * u)) * h1 +
          (Δ * Real.cos (θ₀ + Δ * u)) * h2 - Δ ^ 2 * Real.sin_sq_add_cos_sq (θ₀ + Δ * u)
      nlinarith
    injOn_Ioo := fun u₁ hu₁ u₂ hu₂ heq => by
      have hcos : Real.cos (θ₀ + Δ * u₁) = Real.cos (θ₀ + Δ * u₂) := by
        linarith [congrArg Prod.fst heq]
      have hsin : Real.sin (θ₀ + Δ * u₁) = Real.sin (θ₀ + Δ * u₂) := congrArg Prod.snd heq
      have hdiff : Real.cos (Δ * (u₂ - u₁)) = 1 := by
        rw [show Δ * (u₂ - u₁) = (θ₀ + Δ * u₂) - (θ₀ + Δ * u₁) by ring, Real.cos_sub, ← hcos, ← hsin]
        simpa [sq] using Real.cos_sq_add_sin_sq (θ₀ + Δ * u₁)
      have habs : |Δ * (u₂ - u₁)| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
      by_contra hne
      have hd_ne : Δ * (u₂ - u₁) ≠ 0 := mul_ne_zero hpos.ne' (sub_ne_zero.mpr (Ne.symm hne))
      have habs_pos : 0 < |Δ * (u₂ - u₁)| := abs_pos.mpr hd_ne
      have hcos_abs : Real.cos |Δ * (u₂ - u₁)| = 1 := by rw [Real.cos_abs, hdiff]
      by_cases hpi : |Δ * (u₂ - u₁)| ≤ Real.pi
      · have := Real.strictAntiOn_cos.injOn ⟨habs_pos.le, hpi⟩ ⟨le_rfl, Real.pi_pos.le⟩
          (by rw [hcos_abs, Real.cos_zero])
        linarith
      · have := Real.strictAntiOn_cos.injOn
          ⟨show 0 ≤ 2 * Real.pi - |Δ * (u₂ - u₁)| by linarith,
           show 2 * Real.pi - |Δ * (u₂ - u₁)| ≤ Real.pi by linarith⟩
          ⟨le_rfl, Real.pi_pos.le⟩
          (by rw [Real.cos_two_pi_sub, hcos_abs, Real.cos_zero])
        linarith }

lemma arcGreenIntegral_unitCircleArc (cx θ₀ θ₁ : ℝ) (hpos : 0 < θ₁ - θ₀)
    (hlt : θ₁ - θ₀ < 2 * Real.pi) :
    arcGreenIntegral (unitCircleArc cx θ₀ θ₁ hpos hlt) =
      (1 / 2 : ℝ) * ((θ₁ - θ₀) + cx * (Real.sin θ₁ - Real.sin θ₀)) := by
  let Δ := θ₁ - θ₀
  unfold arcGreenIntegral
  have hrew : ∀ u : ℝ,
      ((unitCircleArc cx θ₀ θ₁ hpos hlt).pos u).1 * ((unitCircleArc cx θ₀ θ₁ hpos hlt).vel u).2 -
      ((unitCircleArc cx θ₀ θ₁ hpos hlt).pos u).2 * ((unitCircleArc cx θ₀ θ₁ hpos hlt).vel u).1 =
      Δ * (1 + cx * Real.cos (θ₀ + Δ * u)) := fun u => by
    simp only [unitCircleArc]
    linear_combination Δ * Real.sin_sq_add_cos_sq (θ₀ + Δ * u)
  rw [intervalIntegral.integral_congr fun u _ => hrew u]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => (θ₀ + Δ * u) + cx * Real.sin (θ₀ + Δ * u))
    (f' := fun u => Δ * (1 + cx * Real.cos (θ₀ + Δ * u))) (a := 0) (b := 1)
    (fun u _ => by
      have ha : HasDerivAt (fun s => θ₀ + Δ * s) Δ u := by
        simpa using ((hasDerivAt_id u).const_mul Δ).const_add θ₀
      exact (ha.add (ha.sin.const_mul cx)).congr_deriv (by ring))
    ((continuous_const.mul (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id)))))).intervalIntegrable _ _)
  rw [hftc]; congr 1
  simp only [Δ, mul_one, mul_zero, add_zero, add_sub_cancel]; ring

/-! ### 2. The Two-Circle Overlapping Lens Graph (`V = 2, E = 4`) -/

def lensArc : Fin 4 → PiecewiseC1Arc
  | ⟨0, _⟩ => unitCircleArc (1 / 2) (-(2 * Real.pi / 3)) (2 * Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  | ⟨1, _⟩ => unitCircleArc (-(1 / 2)) (-(Real.pi / 3)) (Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  | ⟨2, _⟩ => unitCircleArc (1 / 2) (2 * Real.pi / 3) (4 * Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  | ⟨3, _⟩ => unitCircleArc (-(1 / 2)) (Real.pi / 3) (5 * Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private def lensSrc : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

private def lensTgt : Fin 4 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

private def lensVertexPos : Fin 2 → ℝ × ℝ
  | ⟨0, _⟩ => (0, -(Real.sqrt 3 / 2))
  | ⟨1, _⟩ => (0, Real.sqrt 3 / 2)

private lemma lensArc_interior_props (e : Fin 4) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    match e with
    | ⟨0, _⟩ => 0 < ((lensArc e).pos u).1 ∧
        (((lensArc e).pos u).1 + 1 / 2) ^ 2 + ((lensArc e).pos u).2 ^ 2 > 1
    | ⟨1, _⟩ => 0 < ((lensArc e).pos u).1 ∧
        (((lensArc e).pos u).1 + 1 / 2) ^ 2 + ((lensArc e).pos u).2 ^ 2 = 1
    | ⟨2, _⟩ => ((lensArc e).pos u).1 < 0 ∧
        (((lensArc e).pos u).1 - 1 / 2) ^ 2 + ((lensArc e).pos u).2 ^ 2 = 1
    | ⟨3, _⟩ => ((lensArc e).pos u).1 < 0 ∧
        (((lensArc e).pos u).1 - 1 / 2) ^ 2 + ((lensArc e).pos u).2 ^ 2 > 1 := by
  fin_cases e
  · simp only [lensArc, unitCircleArc]
    let θ := -(2 * Real.pi / 3) + (2 * Real.pi / 3 - -(2 * Real.pi / 3)) * u
    have hθ_abs : |θ| < 2 * Real.pi / 3 := abs_lt.mpr
      ⟨by dsimp only [θ]; nlinarith [hu.1, Real.pi_pos], by dsimp only [θ]; nlinarith [hu.2, Real.pi_pos]⟩
    have hcos : -(1 / 2) < Real.cos θ := by
      have h := Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [hθ_abs, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_abs
      rwa [Real.cos_abs, cos_two_pi_div_three] at h
    refine ⟨by linarith, ?_⟩
    have hsq : (1 / 2 + Real.cos θ + 1 / 2) ^ 2 + Real.sin θ ^ 2 = 2 + 2 * Real.cos θ := by
      linear_combination Real.sin_sq_add_cos_sq θ
    rw [hsq]; linarith
  · simp only [lensArc, unitCircleArc]
    let θ := -(Real.pi / 3) + (Real.pi / 3 - -(Real.pi / 3)) * u
    have hθ_abs : |θ| < Real.pi / 3 := abs_lt.mpr
      ⟨by dsimp only [θ]; nlinarith [hu.1, Real.pi_pos], by dsimp only [θ]; nlinarith [hu.2, Real.pi_pos]⟩
    have hcos : 1 / 2 < Real.cos θ := by
      have h := Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [hθ_abs, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_abs
      rwa [Real.cos_abs, Real.cos_pi_div_three] at h
    refine ⟨by linarith, ?_⟩
    linear_combination Real.sin_sq_add_cos_sq θ
  · simp only [lensArc, unitCircleArc]
    let θ := 2 * Real.pi / 3 + (4 * Real.pi / 3 - 2 * Real.pi / 3) * u
    have hθ_abs : |θ - Real.pi| < Real.pi / 3 := abs_lt.mpr
      ⟨by dsimp only [θ]; nlinarith [hu.1, Real.pi_pos], by dsimp only [θ]; nlinarith [hu.2, Real.pi_pos]⟩
    have hcos : Real.cos θ < -(1 / 2) := by
      have h := Real.strictAntiOn_cos ⟨abs_nonneg (θ - Real.pi), by linarith [hθ_abs, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_abs
      rw [Real.cos_abs, Real.cos_sub_pi, Real.cos_pi_div_three] at h; linarith
    refine ⟨by linarith, ?_⟩
    linear_combination Real.sin_sq_add_cos_sq θ
  · simp only [lensArc, unitCircleArc]
    let θ := Real.pi / 3 + (5 * Real.pi / 3 - Real.pi / 3) * u
    have hθ_abs : |θ - Real.pi| < 2 * Real.pi / 3 := abs_lt.mpr
      ⟨by dsimp only [θ]; nlinarith [hu.1, Real.pi_pos], by dsimp only [θ]; nlinarith [hu.2, Real.pi_pos]⟩
    have hcos : Real.cos θ < 1 / 2 := by
      have h := Real.strictAntiOn_cos ⟨abs_nonneg (θ - Real.pi), by linarith [hθ_abs, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_abs
      rw [Real.cos_abs, Real.cos_sub_pi, cos_two_pi_div_three] at h; linarith
    refine ⟨by linarith, ?_⟩
    have hsq : (-(1 / 2) + Real.cos θ - 1 / 2) ^ 2 + Real.sin θ ^ 2 = 2 - 2 * Real.cos θ := by
      linear_combination Real.sin_sq_add_cos_sq θ
    rw [hsq]; linarith

private lemma lens_vel_angle :
    tangentAngle ((lensArc 0).vel 0) = -(Real.pi / 6) ∧
    tangentAngle (-((lensArc 0).vel 1).1, -((lensArc 0).vel 1).2) = Real.pi / 6 ∧
    tangentAngle ((lensArc 1).vel 0) = Real.pi / 6 ∧
    tangentAngle (-((lensArc 1).vel 1).1, -((lensArc 1).vel 1).2) = -(Real.pi / 6) ∧
    tangentAngle ((lensArc 2).vel 0) = -(5 * Real.pi / 6) ∧
    tangentAngle (-((lensArc 2).vel 1).1, -((lensArc 2).vel 1).2) = 5 * Real.pi / 6 ∧
    tangentAngle ((lensArc 3).vel 0) = 5 * Real.pi / 6 ∧
    tangentAngle (-((lensArc 3).vel 1).1, -((lensArc 3).vel 1).2) = -(5 * Real.pi / 6) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0t : ((lensArc 0).vel 0) =
      (4 * Real.pi / 3 * Real.cos (-(Real.pi / 6)), 4 * Real.pi / 3 * Real.sin (-(Real.pi / 6))) := by
    simp only [lensArc, unitCircleArc, mul_zero, add_zero, Real.sin_neg, Real.cos_neg,
      sin_two_pi_div_three, cos_two_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ext <;> ring
  have h0f : (-((lensArc 0).vel 1).1, -((lensArc 0).vel 1).2) =
      (4 * Real.pi / 3 * Real.cos (Real.pi / 6), 4 * Real.pi / 3 * Real.sin (Real.pi / 6)) := by
    simp only [lensArc, unitCircleArc, mul_one, add_sub_cancel, sin_two_pi_div_three,
      cos_two_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ext <;> ring
  have h1t : ((lensArc 1).vel 0) =
      (2 * Real.pi / 3 * Real.cos (Real.pi / 6), 2 * Real.pi / 3 * Real.sin (Real.pi / 6)) := by
    simp only [lensArc, unitCircleArc, mul_zero, add_zero, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ext <;> ring
  have h1f : (-((lensArc 1).vel 1).1, -((lensArc 1).vel 1).2) =
      (2 * Real.pi / 3 * Real.cos (-(Real.pi / 6)), 2 * Real.pi / 3 * Real.sin (-(Real.pi / 6))) := by
    simp only [lensArc, unitCircleArc, mul_one, add_sub_cancel, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ext <;> ring
  have h2t : ((lensArc 2).vel 0) =
      (2 * Real.pi / 3 * Real.cos (-(5 * Real.pi / 6)), 2 * Real.pi / 3 * Real.sin (-(5 * Real.pi / 6))) := by
    simp only [lensArc, unitCircleArc, mul_zero, add_zero, Real.sin_neg, Real.cos_neg,
      sin_two_pi_div_three, cos_two_pi_div_three, cos_five_pi_div_six, sin_five_pi_div_six]
    ext <;> ring
  have h2f : (-((lensArc 2).vel 1).1, -((lensArc 2).vel 1).2) =
      (2 * Real.pi / 3 * Real.cos (5 * Real.pi / 6), 2 * Real.pi / 3 * Real.sin (5 * Real.pi / 6)) := by
    simp only [lensArc, unitCircleArc, mul_one, add_sub_cancel, sin_four_pi_div_three,
      cos_four_pi_div_three, cos_five_pi_div_six, sin_five_pi_div_six]
    ext <;> ring
  have h3t : ((lensArc 3).vel 0) =
      (4 * Real.pi / 3 * Real.cos (5 * Real.pi / 6), 4 * Real.pi / 3 * Real.sin (5 * Real.pi / 6)) := by
    simp only [lensArc, unitCircleArc, mul_zero, add_zero, Real.sin_pi_div_three,
      Real.cos_pi_div_three, cos_five_pi_div_six, sin_five_pi_div_six]
    ext <;> ring
  have h3f : (-((lensArc 3).vel 1).1, -((lensArc 3).vel 1).2) =
      (4 * Real.pi / 3 * Real.cos (-(5 * Real.pi / 6)), 4 * Real.pi / 3 * Real.sin (-(5 * Real.pi / 6))) := by
    simp only [lensArc, unitCircleArc, mul_one, add_sub_cancel, Real.sin_neg, Real.cos_neg,
      sin_five_pi_div_three, cos_five_pi_div_three, cos_five_pi_div_six, sin_five_pi_div_six]
    ext <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0t]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h0f]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h1t]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h1f]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h2t]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h2f]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h3t]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩
  · rw [h3f]; exact tangentAngle_of_cos_sin (by positivity) ⟨by linarith, by linarith⟩

/-- Embedded piecewise-`C¹` plane graph of the two-circle overlapping lens (`V = 2, E = 4`). -/
def twoCircleLensGraph : EmbeddedPiecewiseC1Graph (Fin 2) (Fin 4) where
  nonempty_edges := ⟨0⟩
  vertexPos := lensVertexPos
  vertexPos_inj := fun u v h => by
    have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases u <;> fin_cases v <;> simp [lensVertexPos] at h ⊢ <;> linarith
  src := lensSrc
  tgt := lensTgt
  arc := lensArc
  arc_src := fun e => by
    fin_cases e <;>
      simp [lensArc, unitCircleArc, lensSrc, lensVertexPos, Real.cos_neg, Real.sin_neg,
        cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_three]
  arc_tgt := fun e => by
    fin_cases e <;>
      simp [lensArc, unitCircleArc, lensTgt, lensVertexPos, cos_two_pi_div_three,
        sin_two_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_three,
        cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three]
  arc_interiors_disjoint := fun {e₁ e₂} hne t₁ ht₁ t₂ ht₂ heq => by
    have h1 := lensArc_interior_props e₁ ht₁
    have h2 := lensArc_interior_props e₂ ht₂
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all <;> linarith [congrArg Prod.fst heq]
  arc_interior_disjoint_vertices := fun e t ht v heq => by
    have h := lensArc_interior_props e ht
    fin_cases e <;> fin_cases v <;> simp [lensVertexPos] at h heq <;>
      linarith [congrArg Prod.fst heq]
  connected := fun u v => by
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  transverse_crossings := fun d₁ d₂ hv hne => by
    obtain ⟨ha0t, ha0f, ha1t, ha1f, ha2t, ha2f, ha3t, ha3f⟩ := lens_vel_angle
    have hpi : 0 < Real.pi := Real.pi_pos
    have hne_vel : ∀ d : Fin 4 × Bool,
        (if d.2 then (lensArc d.1).vel 0 else (-((lensArc d.1).vel 1).1, -((lensArc d.1).vel 1).2)) ≠ (0, 0) := by
      rintro ⟨e, b⟩; cases b
      · intro h; apply (lensArc e).vel_ne_zero 1 ⟨zero_le_one, le_rfl⟩
        exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h))
      · exact (lensArc e).vel_ne_zero 0 ⟨le_rfl, zero_le_one⟩
    rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
    fin_cases e₁ <;> cases b₁ <;> fin_cases e₂ <;> cases b₂ <;>
      simp [lensSrc, lensTgt] at hv hne <;>
      exact unitTangent_ne_of_tangentAngle_ne (hne_vel _) (hne_vel _) (by simp_all; try linarith)

/-! ### 3. Geometric Rotation System `φ`, Face Areas, and Planar Map (`2 - 4 + 4 = 2`) -/

lemma twoCircleLens_φ_values :
    twoCircleLensGraph.φ (0, true) = (1, false) ∧
    twoCircleLensGraph.φ (1, false) = (0, true) ∧
    twoCircleLensGraph.φ (1, true) = (2, true) ∧
    twoCircleLensGraph.φ (2, true) = (1, true) ∧
    twoCircleLensGraph.φ (2, false) = (3, true) ∧
    twoCircleLensGraph.φ (3, true) = (2, false) ∧
    twoCircleLensGraph.φ (0, false) = (3, false) ∧
    twoCircleLensGraph.φ (3, false) = (0, false) := by
  obtain ⟨ha0t, ha0f, ha1t, ha1f, ha2t, ha2f, ha3t, ha3f⟩ := lens_vel_angle
  have hpi : 0 < Real.pi := Real.pi_pos
  let L0 : List (Fin 4 × Bool) := [(3, false), (0, true), (1, true), (2, false)]
  let L1 : List (Fin 4 × Bool) := [(2, true), (1, false), (0, false), (3, true)]
  have hL0 : twoCircleLensGraph.fiberList 0 = L0 := by
    refine list_eq_of_pairwise_lt (twoCircleLensGraph.fiberList_pairwise_lt 0) ?_ fun d => ?_
    · simp [L0, EmbeddedPiecewiseC1Graph.dartAngle, EmbeddedPiecewiseC1Graph.dartVel,
        twoCircleLensGraph, ha0t, ha1t, ha2f, ha3f]
      exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    · rcases d with ⟨e, b⟩; rw [twoCircleLensGraph.mem_fiberList_iff]
      fin_cases e <;> cases b <;> simp [L0, EmbeddedPiecewiseC1Graph.dartVertex, twoCircleLensGraph, lensSrc, lensTgt]
  have hL1 : twoCircleLensGraph.fiberList 1 = L1 := by
    refine list_eq_of_pairwise_lt (twoCircleLensGraph.fiberList_pairwise_lt 1) ?_ fun d => ?_
    · simp [L1, EmbeddedPiecewiseC1Graph.dartAngle, EmbeddedPiecewiseC1Graph.dartVel,
        twoCircleLensGraph, ha0f, ha1f, ha2t, ha3t]
      exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    · rcases d with ⟨e, b⟩; rw [twoCircleLensGraph.mem_fiberList_iff]
      fin_cases e <;> cases b <;> simp [L1, EmbeddedPiecewiseC1Graph.dartVertex, twoCircleLensGraph, lensSrc, lensTgt]
  have hnd0 : L0.Nodup := hL0 ▸ twoCircleLensGraph.fiberList_nodup 0
  have hnd1 : L1.Nodup := hL1 ▸ twoCircleLensGraph.fiberList_nodup 1
  have hccw0 : ∀ i : ℕ, (hi : i < L0.length) →
      twoCircleLensGraph.σ_ccw (L0[i]'hi) = L0[(i + 1) % L0.length]'(Nat.mod_lt _ (by omega)) := fun i hi => by
    have hv : twoCircleLensGraph.dartVertex (L0[i]'hi) = 0 := by
      have hi4 : i < 4 := by simpa [L0] using hi
      interval_cases i <;> rfl
    change cycleOfList (twoCircleLensGraph.fiberList (twoCircleLensGraph.dartVertex (L0[i]'hi))) (L0[i]'hi) = _
    rw [hv, hL0, cycleOfList_getElem hnd0 i hi]
  have hccw1 : ∀ i : ℕ, (hi : i < L1.length) →
      twoCircleLensGraph.σ_ccw (L1[i]'hi) = L1[(i + 1) % L1.length]'(Nat.mod_lt _ (by omega)) := fun i hi => by
    have hv : twoCircleLensGraph.dartVertex (L1[i]'hi) = 1 := by
      have hi4 : i < 4 := by simpa [L1] using hi
      interval_cases i <;> rfl
    change cycleOfList (twoCircleLensGraph.fiberList (twoCircleLensGraph.dartVertex (L1[i]'hi))) (L1[i]'hi) = _
    rw [hv, hL1, cycleOfList_getElem hnd1 i hi]
  have hσ_of : ∀ x y, twoCircleLensGraph.σ_ccw x = y → twoCircleLensGraph.σ y = x := fun x y h =>
    Equiv.Perm.inv_eq_iff_eq.mpr h.symm
  refine ⟨hσ_of _ _ (by simpa [L1] using hccw1 1 (by simp [L1])),
    hσ_of _ _ (by simpa [L0] using hccw0 1 (by simp [L0])),
    hσ_of _ _ (by simpa [L1] using hccw1 0 (by simp [L1])),
    hσ_of _ _ (by simpa [L0] using hccw0 2 (by simp [L0])),
    hσ_of _ _ (by simpa [L1] using hccw1 3 (by simp [L1])),
    hσ_of _ _ (by simpa [L0] using hccw0 3 (by simp [L0])),
    hσ_of _ _ (by simpa [L0] using hccw0 0 (by simp [L0])),
    hσ_of _ _ (by simpa [L1] using hccw1 2 (by simp [L1]))⟩

lemma twoCircleLens_faceAreas :
    twoCircleLensGraph.faceSignedArea (permOrbitMk twoCircleLensGraph.φ (0, true)) =
      Real.pi / 3 + Real.sqrt 3 / 2 ∧
    twoCircleLensGraph.faceSignedArea (permOrbitMk twoCircleLensGraph.φ (1, true)) =
      2 * Real.pi / 3 - Real.sqrt 3 / 2 ∧
    twoCircleLensGraph.faceSignedArea (permOrbitMk twoCircleLensGraph.φ (2, false)) =
      Real.pi / 3 + Real.sqrt 3 / 2 ∧
    twoCircleLensGraph.faceSignedArea (permOrbitMk twoCircleLensGraph.φ (0, false)) =
      -(4 * Real.pi / 3 + Real.sqrt 3 / 2) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoCircleLens_φ_values
  have hi0 : arcGreenIntegral (twoCircleLensGraph.arc 0) = 2 * Real.pi / 3 + Real.sqrt 3 / 4 := by
    dsimp only [twoCircleLensGraph, lensArc]
    rw [arcGreenIntegral_unitCircleArc, Real.sin_neg, sin_two_pi_div_three]; ring
  have hi1 : arcGreenIntegral (twoCircleLensGraph.arc 1) = Real.pi / 3 - Real.sqrt 3 / 4 := by
    dsimp only [twoCircleLensGraph, lensArc]
    rw [arcGreenIntegral_unitCircleArc, Real.sin_neg, Real.sin_pi_div_three]; ring
  have hi2 : arcGreenIntegral (twoCircleLensGraph.arc 2) = Real.pi / 3 - Real.sqrt 3 / 4 := by
    dsimp only [twoCircleLensGraph, lensArc]
    rw [arcGreenIntegral_unitCircleArc, sin_four_pi_div_three, sin_two_pi_div_three]; ring
  have hi3 : arcGreenIntegral (twoCircleLensGraph.arc 3) = 2 * Real.pi / 3 + Real.sqrt 3 / 4 := by
    dsimp only [twoCircleLensGraph, lensArc]
    rw [arcGreenIntegral_unitCircleArc, sin_five_pi_div_three, Real.sin_pi_div_three]; ring
  have hpair_area : ∀ d₁ d₂ : Fin 4 × Bool, d₁ ≠ d₂ →
      twoCircleLensGraph.φ d₁ = d₂ → twoCircleLensGraph.φ d₂ = d₁ →
      twoCircleLensGraph.faceSignedArea (permOrbitMk twoCircleLensGraph.φ d₁) =
        twoCircleLensGraph.dartGreenIntegral d₁ + twoCircleLensGraph.dartGreenIntegral d₂ := by
    intro d₁ d₂ hne hφ1 hφ2
    have hpow : ∀ n : ℕ, (twoCircleLensGraph.φ ^ n) d₁ = if Even n then d₁ else d₂ := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        by_cases he : Even n
        · simp only [he, show ¬Even (n + 1) by rwa [Nat.even_add_one, not_not], ↓reduceIte]; exact hφ1
        · simp only [he, show Even (n + 1) by rwa [Nat.even_add_one], ↓reduceIte]; exact hφ2
    unfold EmbeddedPiecewiseC1Graph.faceSignedArea
    have hfilt : Finset.univ.filter (fun d' : Fin 4 × Bool =>
        permOrbitMk twoCircleLensGraph.φ d' = permOrbitMk twoCircleLensGraph.φ d₁) = {d₁, d₂} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        permOrbitMk_eq_iff]
      constructor
      · intro hr; rcases permReach_symm _ hr with ⟨n, hn⟩
        rw [hpow n] at hn; split_ifs at hn
        · left; exact hn.symm
        · right; exact hn.symm
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simpa using hφ2⟩
    rw [hfilt, Finset.sum_pair hne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpair_area (0, true) (1, false) (by decide) h1 h2]
    change arcGreenIntegral (twoCircleLensGraph.arc 0) +
      arcGreenIntegral (twoCircleLensGraph.arc 1).reverse = _
    rw [arcGreenIntegral_reverse, hi0, hi1]; ring
  · rw [hpair_area (1, true) (2, true) (by decide) h3 h4]
    change arcGreenIntegral (twoCircleLensGraph.arc 1) +
      arcGreenIntegral (twoCircleLensGraph.arc 2) = _
    rw [hi1, hi2]; ring
  · rw [hpair_area (2, false) (3, true) (by decide) h5 h6]
    change arcGreenIntegral (twoCircleLensGraph.arc 2).reverse +
      arcGreenIntegral (twoCircleLensGraph.arc 3) = _
    rw [arcGreenIntegral_reverse, hi2, hi3]; ring
  · rw [hpair_area (0, false) (3, false) (by decide) h7 h8]
    change arcGreenIntegral (twoCircleLensGraph.arc 0).reverse +
      arcGreenIntegral (twoCircleLensGraph.arc 3).reverse = _
    rw [arcGreenIntegral_reverse, arcGreenIntegral_reverse, hi0, hi3]; ring

/-- Planar piecewise-`C¹` map of the two-circle overlapping lens (`V = 2, E = 4, F = 4`,
`2 - 4 + 4 = 2`) with strictly positive areas on all three bounded faces. -/
def twoCircleLensMap : PlanarPiecewiseC1Map (Fin 2) (Fin 4) where
  toEmbeddedPiecewiseC1Graph := twoCircleLensGraph
  euler_planar := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoCircleLens_φ_values
    let label : Fin 4 × Bool → Fin 4 := fun
      | (0, true) | (1, false) => 0
      | (1, true) | (2, true) => 1
      | (2, false) | (3, true) => 2
      | (0, false) | (3, false) => 3
    have hF : Nat.card twoCircleLensGraph.Face = 4 := by
      rw [natCard_permOrbit_of_label twoCircleLensGraph.φ label
        (fun k => by
          fin_cases k
          · exact ⟨(0, true), rfl⟩
          · exact ⟨(1, true), rfl⟩
          · exact ⟨(2, false), rfl⟩
          · exact ⟨(0, false), rfl⟩)
        (fun ⟨e, b⟩ => by
          fin_cases e <;> cases b <;> simp [label, h1, h2, h3, h4, h5, h6, h7, h8])
        (fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h => by
          fin_cases e₁ <;> cases b₁ <;> fin_cases e₂ <;> cases b₂ <;> simp [label] at h
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using h7⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using h1⟩
          · exact ⟨1, by simpa using h2⟩
          · exact ⟨0, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using h3⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using h5⟩
          · exact ⟨1, by simpa using h4⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using h8⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using h6⟩
          · exact ⟨0, rfl⟩)]
      simp
    change (Fintype.card (Fin 2) : ℤ) - (Fintype.card (Fin 4) : ℤ) + (Nat.card twoCircleLensGraph.Face : ℤ) = 2
    rw [hF]; norm_num
  outerFace := permOrbitMk twoCircleLensGraph.φ (0, false)
  boundedFace_area_pos := by
    intro f hf
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoCircleLens_φ_values
    obtain ⟨hR, hM, hL, _⟩ := twoCircleLens_faceAreas
    obtain ⟨⟨e, b⟩, rfl⟩ := permOrbitMk_surjective twoCircleLensGraph.φ f
    have hsq3_lt2 : Real.sqrt 3 < 2 := by
      have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hM_pos : 0 < 2 * Real.pi / 3 - Real.sqrt 3 / 2 := by linarith [Real.pi_gt_three]
    have hR_pos : 0 < Real.pi / 3 + Real.sqrt 3 / 2 := by positivity
    have he_cases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by fin_cases e <;> simp
    rcases he_cases with rfl | rfl | rfl | rfl <;> cases b
    · exact absurd rfl hf
    · rw [hR]; exact hR_pos
    · have : permOrbitMk twoCircleLensGraph.φ (1, false) = permOrbitMk twoCircleLensGraph.φ (0, true) :=
        (permOrbitMk_eq_iff _).mpr ⟨1, by simpa using h2⟩
      rw [this, hR]; exact hR_pos
    · rw [hM]; exact hM_pos
    · rw [hL]; exact hR_pos
    · have : permOrbitMk twoCircleLensGraph.φ (2, true) = permOrbitMk twoCircleLensGraph.φ (1, true) :=
        (permOrbitMk_eq_iff _).mpr ⟨1, by simpa using h4⟩
      rw [this, hM]; exact hM_pos
    · exfalso; apply hf
      exact (permOrbitMk_eq_iff _).mpr ⟨1, by simpa using h8⟩
    · have : permOrbitMk twoCircleLensGraph.φ (3, true) = permOrbitMk twoCircleLensGraph.φ (2, false) :=
        (permOrbitMk_eq_iff _).mpr ⟨1, by simpa using h6⟩
      rw [this, hL]; exact hR_pos

/-- **Headline Witness (d): Two-Circle Overlapping Lens (`2 - 4 + 4 = 2`)** — proves exact
multi-face area additivity (`Area(f_R) + Area(f_M) = π`, `Area(f_L) + Area(f_M) = π`,
`Area(f_R) + Area(f_M) + Area(f_L) = -Area(f_∞)`), exact `U(N)` and `SU(N)` large-`N` single-face
area laws for all three bounded faces, and exact `U(N)`/`SU(N)` large-`N` convergence for the
composite right unit circle `C_R = [(0, true), (2, true)]` (`signedArea C_R = π`). -/
theorem twoCircleLens_additivity_and_limits :
    let P := twoCircleLensMap
    let G := twoCircleLensGraph
    let fR := permOrbitMk G.φ (0, true)
    let fM := permOrbitMk G.φ (1, true)
    let fL := permOrbitMk G.φ (2, false)
    let fInf := permOrbitMk G.φ (0, false)
    let CR : List (Fin 4 × Bool) := [(0, true), (2, true)]
    G.faceSignedArea fR + G.faceSignedArea fM = Real.pi ∧
    G.faceSignedArea fL + G.faceSignedArea fM = Real.pi ∧
    G.faceSignedArea fR + G.faceSignedArea fM + G.faceSignedArea fL = -G.faceSignedArea fInf ∧
    G.IsClosedCycle 0 CR ∧
    G.signedArea CR = Real.pi ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [CR]) atTop (nhds (P.masterField CR : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [CR] else 0) atTop
      (nhds (P.masterField CR : ℂ)) ∧
    (∀ i : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
      let C := permOrbitList G.φ (P.toCombinatorialPlanarMap.peeledAnchorDart i)
      let A := P.toPlanarGraph.area i
      P.masterField C = Real.exp (-A / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [C]) atTop (nhds (Real.exp (-A / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [C] else 0) atTop
        (nhds (Real.exp (-A / 2) : ℂ))) := by
  intro P G fR fM fL fInf CR
  obtain ⟨hR, hM, hL, hInf⟩ := twoCircleLens_faceAreas
  have hCR_closed : G.IsClosedCycle 0 CR := ⟨rfl, rfl, rfl⟩
  have hCR_area : G.signedArea CR = Real.pi := by
    have hi0 : arcGreenIntegral (G.arc 0) = 2 * Real.pi / 3 + Real.sqrt 3 / 4 := by
      dsimp only [G, twoCircleLensGraph, lensArc]
      rw [arcGreenIntegral_unitCircleArc, Real.sin_neg, sin_two_pi_div_three]; ring
    have hi2 : arcGreenIntegral (G.arc 2) = Real.pi / 3 - Real.sqrt 3 / 4 := by
      dsimp only [G, twoCircleLensGraph, lensArc]
      rw [arcGreenIntegral_unitCircleArc, sin_four_pi_div_three, sin_two_pi_div_three]; ring
    simp only [EmbeddedPiecewiseC1Graph.signedArea, CR, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    change arcGreenIntegral (G.arc 0) + arcGreenIntegral (G.arc 2) = _
    rw [hi0, hi2]; ring
  have hCR_lim := (P.driver_reduction_and_levy_factorization [CR]
    (fun C hC => by rw [List.mem_singleton.mp hC]; exact ⟨0, hCR_closed⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hCR_lim
  refine ⟨by rw [hR, hM]; ring, by rw [hL, hM]; ring, by rw [hR, hM, hL, hInf]; ring,
    hCR_closed, hCR_area, hCR_lim.1, hCR_lim.2, fun i => ?_⟩
  let C := permOrbitList G.φ (P.toCombinatorialPlanarMap.peeledAnchorDart i)
  have hmf : P.masterField C = Real.exp (-P.toPlanarGraph.area i / 2) :=
    P.masterField_peeledFaceBoundary i
  have hlim := (P.driver_reduction_and_levy_factorization [C]
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, G.permOrbitList_φ_isClosedCycle _⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hlim
  rw [hmf] at hlim
  exact ⟨hmf, hlim.1, hlim.2⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
