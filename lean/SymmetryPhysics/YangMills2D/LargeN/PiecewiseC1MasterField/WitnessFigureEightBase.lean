/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PlaneRegionArea

/-!
# Curved `C¹` Immersed Witness (b): Smooth Figure-Eight of Arbitrary Lobe Areas `s, t > 0`

Constructs the second mandatory smooth curved `C¹` immersed loop witness — a Gerono-type
figure-eight with arbitrary positive lobe areas `s, t > 0`, zero corners, and one 90° transverse
self-crossing at `(0, 0)` — purely from its `ℝ²` parametrization (no graph or rotation system
supplied as input):

- **`figureEightImmersedLoop s t hs ht`:** smooth `C¹` immersed loop with right-lobe area `s` and
  left-lobe area `t`.
- **`figureEightPlanarMap s t hs ht`:** induced planar map (`V = 1, E = 2, F = 3`, `1 - 2 + 3 = 2`)
  with exact geometric tangent-angle rotation system `(α, σ_ccw, σ, φ)` computed directly from
  `Complex.arg` at `±π/4, ±3π/4`.
- **`figureEightRightEnclosure` & `figureEightLeftEnclosure`:** pairwise-disjoint open lobe
  regions `Ω_R, Ω_L ⊆ ℝ²` certifying `frontier Ω_R = faceBoundaryImage f_R`,
  `frontier Ω_L = faceBoundaryImage f_L`, `volume Ω_R = ENNReal.ofReal s`, and
  `volume Ω_L = ENNReal.ofReal t`.
- **`figureEightImmersedLoop_masterField_limit`:** proves `⟨W_γ⟩_N → exp(-(s + t) / 2)` as
  `N → ∞` for both `U(N)` and `SU(N)`, together with the exact Makeenko–Migdal crossing identity.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction

noncomputable section

/-! ### 1. Helper Lemmas for Tangent Angles & Gerono Calculus -/

lemma tangentAngle_of_cos_sin {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    tangentAngle (r * Real.cos θ, r * Real.sin θ) = θ := by
  unfold tangentAngle
  have hvc : vecToComplex (r * Real.cos θ, r * Real.sin θ) =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [vecToComplex, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, mul_zero, sub_zero, zero_mul,
        add_zero, mul_one]
    · simp only [vecToComplex, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_im, mul_zero, sub_zero, zero_mul,
        add_zero, zero_add, mul_one]
  rw [hvc, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I hθ]

lemma unitTangent_ne_of_tangentAngle_ne {v₁ v₂ : ℝ × ℝ} (h₁ : v₁ ≠ (0, 0)) (h₂ : v₂ ≠ (0, 0))
    (hne : tangentAngle v₁ ≠ tangentAngle v₂) : unitTangent v₁ ≠ unitTangent v₂ :=
  fun hu => hne ((tangentAngle_eq_iff_unitTangent_eq h₁ h₂).mpr hu)

lemma gerono_sin_cube_integral :
    ∫ u in (0 : ℝ)..1, Real.pi * (Real.sin (Real.pi * u)) ^ 3 = 4 / 3 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => -(Real.cos (Real.pi * u) - (Real.cos (Real.pi * u)) ^ 3 / 3))
    (f' := fun u => Real.pi * (Real.sin (Real.pi * u)) ^ 3)
    (a := (0 : ℝ)) (b := 1)
    (fun u _ => by
      have ha : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi u := by
        simpa using (hasDerivAt_id u).const_mul Real.pi
      have hc : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * u) * Real.pi) u :=
        (Real.hasDerivAt_cos (Real.pi * u)).comp u ha
      have h3 : HasDerivAt (fun x : ℝ => (Real.cos (Real.pi * x)) ^ 3 / 3)
          (((3 : ℕ) : ℝ) * (Real.cos (Real.pi * u)) ^ 2 * (-Real.sin (Real.pi * u) * Real.pi) / 3) u :=
        (hc.pow 3).div_const 3
      refine ((hc.sub h3).neg).congr_deriv ?_
      push_cast
      linear_combination -(Real.pi * Real.sin (Real.pi * u)) * Real.sin_sq_add_cos_sq (Real.pi * u))
    ((continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 3)).intervalIntegrable _ _)
  rw [hftc]
  simp [Real.cos_pi, Real.cos_zero]
  ring

private lemma gerono_inj_on_Ioo {a : ℝ} (ha : 0 < a) {τ₁ τ₂ : ℝ}
    (h₁ : τ₁ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (h₂ : τ₂ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hsin : Real.sin (2 * Real.pi * τ₁) = Real.sin (2 * Real.pi * τ₂))
    (hsin2 : Real.sin (4 * Real.pi * τ₁) = Real.sin (4 * Real.pi * τ₂)) :
    τ₁ = τ₂ := by
  have _ := ha
  have h1_pos : 0 < Real.sin (2 * Real.pi * τ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [h₁.1, Real.pi_pos]) (by nlinarith [h₁.2, Real.pi_pos])
  have hcos_eq : Real.cos (2 * Real.pi * τ₁) = Real.cos (2 * Real.pi * τ₂) := by
    have h41 : Real.sin (4 * Real.pi * τ₁) =
        2 * Real.sin (2 * Real.pi * τ₁) * Real.cos (2 * Real.pi * τ₁) := by
      rw [show 4 * Real.pi * τ₁ = 2 * (2 * Real.pi * τ₁) by ring, Real.sin_two_mul]
    have h42 : Real.sin (4 * Real.pi * τ₂) =
        2 * Real.sin (2 * Real.pi * τ₂) * Real.cos (2 * Real.pi * τ₂) := by
      rw [show 4 * Real.pi * τ₂ = 2 * (2 * Real.pi * τ₂) by ring, Real.sin_two_mul]
    rw [h41, h42, hsin] at hsin2
    have hne : 2 * Real.sin (2 * Real.pi * τ₂) ≠ 0 := by rw [← hsin]; positivity
    exact mul_left_cancel₀ hne hsin2
  have hcos_inj := Real.strictAntiOn_cos.injOn
    (show 2 * Real.pi * τ₁ ∈ Set.Icc 0 Real.pi by constructor <;> nlinarith [h₁.1, h₁.2, Real.pi_pos])
    (show 2 * Real.pi * τ₂ ∈ Set.Icc 0 Real.pi by constructor <;> nlinarith [h₂.1, h₂.2, Real.pi_pos])
    hcos_eq
  exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hcos_inj

/-! ### 2. Smooth Figure-Eight Immersed Loop (`figureEightImmersedLoop s t hs ht`) -/

/-- Smooth figure-eight (Gerono lemniscate) immersed loop with arbitrary positive right-lobe area
`s > 0` and left-lobe area `t > 0`, zero corners, and one 90° transverse self-crossing at `(0, 0)`. -/
def figureEightImmersedLoop (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : ImmersedPiecewiseC1Loop :=
  let a₁ := Real.sqrt (3 * s / 2)
  let a₂ := Real.sqrt (3 * t / 2)
  { pos := fun τ =>
      let a := if τ ≤ 1 / 2 then a₁ else a₂
      (a * Real.sin (2 * Real.pi * τ), -(a / 2) * Real.sin (4 * Real.pi * τ))
    closed := by
      simp [show 4 * Real.pi * (1 : ℝ) = 2 * (2 * Real.pi) by ring, Real.sin_two_mul]
    knots := [0, 1 / 2, 1]
    knots_ge_two := by decide
    knots_head := rfl
    knots_last := rfl
    knots_strictMono := by norm_num
    piecePos := fun i τ =>
      let a := if i.1 = 0 then a₁ else a₂
      (a * Real.sin (2 * Real.pi * τ), -(a / 2) * Real.sin (4 * Real.pi * τ))
    piecePos_eq := fun i τ hτ => by
      fin_cases i
      · simp only [↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ] at hτ ⊢
        rw [if_pos hτ.2]
      · simp only [one_ne_zero, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ] at hτ ⊢
        by_cases hhalf : τ ≤ 1 / 2
        · have heq : τ = 1 / 2 := le_antisymm hhalf hτ.1
          subst heq
          have h1 : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
            rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
          have h2 : Real.sin (4 * Real.pi * (1 / 2 : ℝ)) = 0 := by
            rw [show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi]
          rw [if_pos le_rfl, h1, h2]
          simp
        · rw [if_neg hhalf]
    pieceVel := fun i τ =>
      let a := if i.1 = 0 then a₁ else a₂
      (2 * Real.pi * a * Real.cos (2 * Real.pi * τ),
        -(2 * Real.pi * a) * Real.cos (4 * Real.pi * τ))
    piece_hasDeriv := fun i τ _ => by
      have ha1 : HasDerivAt (fun u => 2 * Real.pi * u) (2 * Real.pi) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
      have ha2 : HasDerivAt (fun u => 4 * Real.pi * u) (4 * Real.pi) τ := by
        simpa using (hasDerivAt_id τ).const_mul (4 * Real.pi)
      exact ⟨((Real.hasDerivAt_sin _).comp τ ha1).const_mul _ |>.congr_deriv (by ring),
        ((Real.hasDerivAt_sin _).comp τ ha2).const_mul _ |>.congr_deriv (by ring)⟩
    piece_contVel := fun i => by fin_cases i <;> (simp; fun_prop)
    piece_vel_ne_zero := fun i τ _ h => by
      have ha_pos : 0 < (if i.1 = 0 then a₁ else a₂) := by
        split_ifs <;> exact Real.sqrt_pos.mpr (by positivity)
      have h1 : 2 * Real.pi * (if i.1 = 0 then a₁ else a₂) * Real.cos (2 * Real.pi * τ) = 0 :=
        congrArg Prod.fst h
      have h2 : -(2 * Real.pi * (if i.1 = 0 then a₁ else a₂)) * Real.cos (4 * Real.pi * τ) = 0 :=
        congrArg Prod.snd h
      have hcos1 : Real.cos (2 * Real.pi * τ) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (by positivity)
      have hcos2 : Real.cos (4 * Real.pi * τ) = 0 :=
        (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (by positivity))
      have hdouble : Real.cos (4 * Real.pi * τ) = 2 * (Real.cos (2 * Real.pi * τ)) ^ 2 - 1 := by
        rw [show 4 * Real.pi * τ = 2 * (2 * Real.pi * τ) by ring, Real.cos_two_mul]
      rw [hcos1, hcos2] at hdouble; norm_num at hdouble
    selfIntersections_subset_knots := by
      intro τ₁ τ₂ h₁ h₂ hne hpos
      have ha₁ : 0 < a₁ := Real.sqrt_pos.mpr (by positivity)
      have ha₂ : 0 < a₂ := Real.sqrt_pos.mpr (by positivity)
      have hnot_open : ∀ τ ∈ Set.Ico (0 : ℝ) 1, τ ∉ ([0, 1 / 2, 1] : List ℝ) →
          (τ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < (if τ ≤ 1 / 2 then a₁ else a₂) * Real.sin (2 * Real.pi * τ)) ∨
          (τ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ (if τ ≤ 1 / 2 then a₁ else a₂) * Real.sin (2 * Real.pi * τ) < 0) := by
        intro τ hτ hnot
        have h0 : τ ≠ 0 := fun h => hnot (by simp [h])
        have hh : τ ≠ 1 / 2 := fun h => hnot (by simp [h])
        rcases lt_or_gt_of_ne hh with hlt | hgt
        · left
          refine ⟨⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩, ?_⟩
          rw [if_pos hlt.le]
          exact mul_pos ha₁ (Real.sin_pos_of_pos_of_lt_pi
            (by nlinarith [lt_of_le_of_ne hτ.1 (Ne.symm h0), Real.pi_pos]) (by nlinarith [hlt, Real.pi_pos]))
        · right
          refine ⟨⟨hgt, hτ.2⟩, ?_⟩
          rw [if_neg (not_le.mpr hgt)]
          have hsin_neg : Real.sin (2 * Real.pi * τ) < 0 := by
            have heq : Real.sin (2 * Real.pi * τ) = -Real.sin (2 * Real.pi * τ - Real.pi) := by
              conv_lhs => rw [show 2 * Real.pi * τ = (2 * Real.pi * τ - Real.pi) + Real.pi by ring]
              exact Real.sin_add_pi _
            rw [heq, neg_lt_zero]
            exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hgt, Real.pi_pos])
              (by nlinarith [hτ.2, Real.pi_pos])
          exact mul_neg_of_pos_of_neg ha₂ hsin_neg
      have hknot_zero : ∀ τ ∈ ([0, 1 / 2, 1] : List ℝ),
          (if τ ≤ 1 / 2 then a₁ else a₂) * Real.sin (2 * Real.pi * τ) = 0 := by
        intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · simp
        · rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, mul_zero]
        · rw [mul_one, Real.sin_two_pi, mul_zero]
      have hx := congrArg Prod.fst hpos
      have hy := congrArg Prod.snd hpos
      dsimp only at hx hy
      by_cases hk1 : τ₁ ∈ ([0, 1 / 2, 1] : List ℝ)
      · refine ⟨hk1, ?_⟩
        by_contra hk2
        rw [hknot_zero τ₁ hk1] at hx
        rcases hnot_open τ₂ h₂ hk2 with ⟨_, hgt0⟩ | ⟨_, hlt0⟩ <;> linarith
      · exfalso
        by_cases hk2 : τ₂ ∈ ([0, 1 / 2, 1] : List ℝ)
        · rw [hknot_zero τ₂ hk2] at hx
          rcases hnot_open τ₁ h₁ hk1 with ⟨_, hgt0⟩ | ⟨_, hlt0⟩ <;> linarith
        · rcases hnot_open τ₁ h₁ hk1 with ⟨ho1, hp1⟩ | ⟨ho1, hn1⟩ <;>
          rcases hnot_open τ₂ h₂ hk2 with ⟨ho2, hp2⟩ | ⟨ho2, hn2⟩
          · rw [if_pos ho1.2.le, if_pos ho2.2.le] at hx hy
            exact hne (gerono_inj_on_Ioo ha₁ ho1 ho2 (mul_left_cancel₀ ha₁.ne' hx)
              (mul_left_cancel₀ (neg_ne_zero.mpr (by positivity)) hy))
          · linarith
          · linarith
          · rw [if_neg (not_le.mpr ho1.1), if_neg (not_le.mpr ho2.1)] at hx hy
            have hsin : Real.sin (2 * Real.pi * (τ₁ - 1 / 2)) = Real.sin (2 * Real.pi * (τ₂ - 1 / 2)) := by
              have h1' : Real.sin (2 * Real.pi * (τ₁ - 1 / 2)) = -Real.sin (2 * Real.pi * τ₁) := by
                rw [show 2 * Real.pi * (τ₁ - 1 / 2) = 2 * Real.pi * τ₁ - Real.pi by ring, Real.sin_sub_pi]
              have h2' : Real.sin (2 * Real.pi * (τ₂ - 1 / 2)) = -Real.sin (2 * Real.pi * τ₂) := by
                rw [show 2 * Real.pi * (τ₂ - 1 / 2) = 2 * Real.pi * τ₂ - Real.pi by ring, Real.sin_sub_pi]
              rw [h1', h2', mul_left_cancel₀ ha₂.ne' hx]
            have hsin2 : Real.sin (4 * Real.pi * (τ₁ - 1 / 2)) = Real.sin (4 * Real.pi * (τ₂ - 1 / 2)) := by
              have h1' : Real.sin (4 * Real.pi * (τ₁ - 1 / 2)) = Real.sin (4 * Real.pi * τ₁) := by
                rw [show 4 * Real.pi * (τ₁ - 1 / 2) = 4 * Real.pi * τ₁ - 2 * Real.pi by ring,
                  Real.sin_sub_two_pi]
              have h2' : Real.sin (4 * Real.pi * (τ₂ - 1 / 2)) = Real.sin (4 * Real.pi * τ₂) := by
                rw [show 4 * Real.pi * (τ₂ - 1 / 2) = 4 * Real.pi * τ₂ - 2 * Real.pi by ring,
                  Real.sin_sub_two_pi]
              rw [h1', h2', mul_left_cancel₀ (neg_ne_zero.mpr (by positivity)) hy]
            have heq := gerono_inj_on_Ioo ha₂ ⟨by linarith [ho1.1], by linarith [ho1.2]⟩
              ⟨by linarith [ho2.1], by linarith [ho2.2]⟩ hsin hsin2
            exact hne (by linarith)
    no_corner_on_crossing := fun i _ => by
      have ha₁ : 0 < 2 * Real.pi * a₁ := by positivity
      have ha₂ : 0 < 2 * Real.pi * a₂ := by positivity
      have hcos4 : Real.cos (4 * Real.pi) = 1 := by
        rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.cos_two_mul,
          Real.cos_two_pi]; norm_num
      have hmod1 : (1 : ℕ) % 2 = 1 := by decide
      fin_cases i
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add,
          hmod1, ↓reduceIte, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ, mul_zero,
          Real.cos_zero, mul_one, Real.cos_two_pi, hcos4]
        have h1 : unitTangent (2 * Real.pi * a₁, -(2 * Real.pi * a₁)) = unitTangent (1, -1) := by
          simpa [mul_one, mul_neg] using unitTangent_scale_pos ha₁ (1, -1)
        have h2 : unitTangent (2 * Real.pi * a₂, -(2 * Real.pi * a₂)) = unitTangent (1, -1) := by
          simpa [mul_one, mul_neg] using unitTangent_scale_pos ha₂ (1, -1)
        rw [h1, h2]
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.mod_self,
          one_ne_zero, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
          show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
          show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi,
          mul_neg_one, mul_one]
        have h1 : unitTangent (-(2 * Real.pi * a₂), -(2 * Real.pi * a₂)) = unitTangent (-1, -1) := by
          simpa [mul_neg, mul_one] using unitTangent_scale_pos ha₂ (-1, -1)
        have h2 : unitTangent (-(2 * Real.pi * a₁), -(2 * Real.pi * a₁)) = unitTangent (-1, -1) := by
          simpa [mul_neg, mul_one] using unitTangent_scale_pos ha₁ (-1, -1)
        rw [h1, h2]
    no_cusp := fun i => by
      have ha₁ : 0 < 2 * Real.pi * a₁ := by positivity
      have ha₂ : 0 < 2 * Real.pi * a₂ := by positivity
      have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hcos4 : Real.cos (4 * Real.pi) = 1 := by
        rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.cos_two_mul,
          Real.cos_two_pi]; norm_num
      have hmod1 : (1 : ℕ) % 2 = 1 := by decide
      fin_cases i
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add,
          hmod1, ↓reduceIte, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ, mul_zero,
          Real.cos_zero, mul_one, Real.cos_two_pi, hcos4, neg_neg]
        have h1 : unitTangent (2 * Real.pi * a₁, -(2 * Real.pi * a₁)) = unitTangent (1, -1) := by
          simpa [mul_one, mul_neg] using unitTangent_scale_pos ha₁ (1, -1)
        have h2 : unitTangent (-(2 * Real.pi * a₂), 2 * Real.pi * a₂) = unitTangent (-1, 1) := by
          simpa [mul_one, mul_neg] using unitTangent_scale_pos ha₂ (-1, 1)
        rw [h1, h2]
        intro heq
        have hfst := congrArg Prod.fst heq
        simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at hfst
        norm_num at hfst
        have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hrt
        have hneg : -1 / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hrt
        linarith
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.mod_self,
          one_ne_zero, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
          show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
          show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi,
          mul_neg_one, mul_one, neg_neg]
        have h1 : unitTangent (-(2 * Real.pi * a₂), -(2 * Real.pi * a₂)) = unitTangent (-1, -1) := by
          simpa [mul_neg, mul_one] using unitTangent_scale_pos ha₂ (-1, -1)
        have h2 : unitTangent (2 * Real.pi * a₁, 2 * Real.pi * a₁) = unitTangent (1, 1) := by
          simpa [mul_one] using unitTangent_scale_pos ha₁ (1, 1)
        rw [h1, h2]
        intro heq
        have hfst := congrArg Prod.fst heq
        simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at hfst
        norm_num at hfst
        have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hrt
        have hneg : -1 / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hrt
        linarith
    transverse_crossings := fun i j hne _ => by
      have ha₁ : 0 < 2 * Real.pi * a₁ := by positivity
      have ha₂ : 0 < 2 * Real.pi * a₂ := by positivity
      have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hrt
      have hneg : -1 / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hrt
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · simp only [↓reduceIte, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ,
          mul_zero, Real.cos_zero, mul_one, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
          show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi,
          mul_neg_one]
        have h1 : unitTangent (2 * Real.pi * a₁, -(2 * Real.pi * a₁)) = unitTangent (1, -1) := by
          simpa [mul_one, mul_neg] using unitTangent_scale_pos ha₁ (1, -1)
        have h2 : unitTangent (-(2 * Real.pi * a₂), -(2 * Real.pi * a₂)) = unitTangent (-1, -1) := by
          simpa [mul_neg, mul_one] using unitTangent_scale_pos ha₂ (-1, -1)
        rw [h1, h2]
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have hfst := congrArg Prod.fst heq
          simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at hfst
          norm_num at hfst; linarith
        · have hsnd := congrArg Prod.snd heq
          simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at hsnd
          norm_num at hsnd; linarith
      · simp only [↓reduceIte, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ,
          mul_zero, Real.cos_zero, mul_one, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
          show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi,
          mul_neg_one]
        have h1 : unitTangent (-(2 * Real.pi * a₂), -(2 * Real.pi * a₂)) = unitTangent (-1, -1) := by
          simpa [mul_neg, mul_one] using unitTangent_scale_pos ha₂ (-1, -1)
        have h2 : unitTangent (2 * Real.pi * a₁, -(2 * Real.pi * a₁)) = unitTangent (1, -1) := by
          simpa [mul_one, mul_neg] using unitTangent_scale_pos ha₁ (1, -1)
        rw [h1, h2]
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have hfst := congrArg Prod.fst heq
          simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at hfst
          norm_num at hfst; linarith
        · have hsnd := congrArg Prod.snd heq
          simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at hsnd
          norm_num at hsnd; linarith
      · exact absurd rfl hne }

/-! ### 3. Geometric Rotation System, Face Areas, Enclosures, and Large-`N` Master-Field Limit -/

lemma fig8_numPieces (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (figureEightImmersedLoop s t hs ht).numPieces = 2 := rfl

def fig8Edge0 (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : (figureEightImmersedLoop s t hs ht).Edge :=
  ⟨0, by rw [fig8_numPieces]; decide⟩

def fig8Edge1 (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : (figureEightImmersedLoop s t hs ht).Edge :=
  ⟨1, by rw [fig8_numPieces]; decide⟩

lemma fig8_edge_cases {s t : ℝ} {hs : 0 < s} {ht : 0 < t}
    (e : (figureEightImmersedLoop s t hs ht).Edge) :
    e = fig8Edge0 s t hs ht ∨ e = fig8Edge1 s t hs ht := by
  have hlt : e.1 < 2 := e.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left; exact Fin.ext (by change e.1 = 0; omega)
  · right; exact Fin.ext h1

lemma fig8_vertex_unique {s t : ℝ} {hs : 0 < s} {ht : 0 < t}
    (v : (figureEightImmersedLoop s t hs ht).Vertex) :
    v = (figureEightImmersedLoop s t hs ht).vertexOfKnot (fig8Edge0 s t hs ht) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp v.2
  apply Subtype.ext
  rw [← hi]
  rcases fig8_edge_cases i with rfl | rfl
  · rfl
  · simp only [ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.vertexOfKnot,
      fig8Edge0, fig8Edge1, figureEightImmersedLoop, List.getElem_cons_zero,
      List.getElem_cons_succ, mul_zero, Real.sin_zero,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sin_pi, Real.sin_two_pi]

lemma fig8_dartAngles (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let G := (figureEightImmersedLoop s t hs ht).toPlaneGraph
    G.dartAngle (fig8Edge1 s t hs ht, true) = -(3 * Real.pi / 4) ∧
    G.dartAngle (fig8Edge0 s t hs ht, true) = -(Real.pi / 4) ∧
    G.dartAngle (fig8Edge0 s t hs ht, false) = Real.pi / 4 ∧
    G.dartAngle (fig8Edge1 s t hs ht, false) = 3 * Real.pi / 4 := by
  intro G
  have ha₁ : 0 < Real.pi * Real.sqrt (3 * s / 2) := by positivity
  have ha₂ : 0 < Real.pi * Real.sqrt (3 * t / 2) := by positivity
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    linarith
  have hcos_p4 : Real.sqrt 2 * Real.cos (Real.pi / 4) = 1 := by rw [Real.cos_pi_div_four]; exact hsq2
  have hsin_p4 : Real.sqrt 2 * Real.sin (Real.pi / 4) = 1 := by rw [Real.sin_pi_div_four]; exact hsq2
  have h1 : tangentAngle (-1, -1) = -(3 * Real.pi / 4) := by
    have h := tangentAngle_of_cos_sin hrt (θ := -(3 * Real.pi / 4))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc : Real.sqrt 2 * Real.cos (-(3 * Real.pi / 4)) = -1 := by
      rw [Real.cos_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        mul_neg, hcos_p4]
    have hsi : Real.sqrt 2 * Real.sin (-(3 * Real.pi / 4)) = -1 := by
      rw [Real.sin_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        mul_neg, hsin_p4]
    rwa [hc, hsi] at h
  have h2 : tangentAngle (1, -1) = -(Real.pi / 4) := by
    have h := tangentAngle_of_cos_sin hrt (θ := -(Real.pi / 4))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rwa [Real.cos_neg, Real.sin_neg, mul_neg, hcos_p4, hsin_p4] at h
  have h3 : tangentAngle (1, 1) = Real.pi / 4 := by
    have h := tangentAngle_of_cos_sin hrt (θ := Real.pi / 4)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rwa [hcos_p4, hsin_p4] at h
  have h4 : tangentAngle (-1, 1) = 3 * Real.pi / 4 := by
    have h := tangentAngle_of_cos_sin hrt (θ := 3 * Real.pi / 4)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc : Real.sqrt 2 * Real.cos (3 * Real.pi / 4) = -1 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, mul_neg, hcos_p4]
    have hsi : Real.sqrt 2 * Real.sin (3 * Real.pi / 4) = 1 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, hsin_p4]
    rwa [hc, hsi] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold EmbeddedPiecewiseC1Graph.dartAngle EmbeddedPiecewiseC1Graph.dartVel
    simp only [G, ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, fig8Edge1, figureEightImmersedLoop, ↓reduceIte, one_ne_zero,
      List.getElem_cons_zero, List.getElem_cons_succ, zero_mul, add_zero,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi]
    have hs1 : ((1 - 1 / 2) * (2 * Real.pi * Real.sqrt (3 * t / 2) * -1),
        (1 - 1 / 2) * (-(2 * Real.pi * Real.sqrt (3 * t / 2)) * 1)) =
        (Real.pi * Real.sqrt (3 * t / 2) * -1, Real.pi * Real.sqrt (3 * t / 2) * -1) :=
      Prod.ext (by ring) (by ring)
    rw [hs1, tangentAngle_scale_pos ha₂ (-1, -1), h1]
  · unfold EmbeddedPiecewiseC1Graph.dartAngle EmbeddedPiecewiseC1Graph.dartVel
    simp only [G, ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, fig8Edge0, figureEightImmersedLoop, ↓reduceIte,
      List.getElem_cons_zero, List.getElem_cons_succ, zero_mul, add_zero, mul_zero,
      Real.cos_zero, mul_one]
    have hs1 : ((1 / 2 - 0) * (2 * Real.pi * Real.sqrt (3 * s / 2)),
        (1 / 2 - 0) * -(2 * Real.pi * Real.sqrt (3 * s / 2))) =
        (Real.pi * Real.sqrt (3 * s / 2) * 1, Real.pi * Real.sqrt (3 * s / 2) * -1) :=
      Prod.ext (by ring) (by ring)
    rw [hs1, tangentAngle_scale_pos ha₁ (1, -1), h2]
  · unfold EmbeddedPiecewiseC1Graph.dartAngle EmbeddedPiecewiseC1Graph.dartVel
    simp only [G, ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, fig8Edge0, figureEightImmersedLoop, Bool.false_eq_true,
      ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, one_mul, add_sub_cancel,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi]
    have hs1 : (-((1 / 2 - 0) * (2 * Real.pi * Real.sqrt (3 * s / 2) * -1)),
        -((1 / 2 - 0) * (-(2 * Real.pi * Real.sqrt (3 * s / 2)) * 1))) =
        (Real.pi * Real.sqrt (3 * s / 2) * 1, Real.pi * Real.sqrt (3 * s / 2) * 1) :=
      Prod.ext (by ring) (by ring)
    rw [hs1, tangentAngle_scale_pos ha₁ (1, 1), h3]
  · unfold EmbeddedPiecewiseC1Graph.dartAngle EmbeddedPiecewiseC1Graph.dartVel
    have hcos4 : Real.cos (4 * Real.pi) = 1 := by
      rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.cos_two_mul, Real.cos_two_pi]; norm_num
    simp only [G, ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, fig8Edge1, figureEightImmersedLoop, Bool.false_eq_true,
      ↓reduceIte, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ, one_mul,
      add_sub_cancel, mul_one, Real.cos_two_pi, hcos4]
    have hs1 : (-((1 - 1 / 2) * (2 * Real.pi * Real.sqrt (3 * t / 2))),
        -((1 - 1 / 2) * -(2 * Real.pi * Real.sqrt (3 * t / 2)))) =
        (Real.pi * Real.sqrt (3 * t / 2) * -1, Real.pi * Real.sqrt (3 * t / 2) * 1) :=
      Prod.ext (by ring) (by ring)
    rw [hs1, tangentAngle_scale_pos ha₂ (-1, 1), h4]

/-- Exact face-boundary permutation `φ` of `figureEightImmersedLoop s t hs ht`, computed directly
from the sorted tangent angles `-3π/4 < -π/4 < π/4 < 3π/4`. -/
lemma fig8_φ_values (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let G := (figureEightImmersedLoop s t hs ht).toPlaneGraph
    let e0 := fig8Edge0 s t hs ht
    let e1 := fig8Edge1 s t hs ht
    G.φ (e0, true) = (e0, true) ∧
    G.φ (e1, false) = (e1, false) ∧
    G.φ (e0, false) = (e1, true) ∧
    G.φ (e1, true) = (e0, false) := by
  intro G e0 e1
  set v₀ := (figureEightImmersedLoop s t hs ht).vertexOfKnot e0
  obtain ⟨ha1, ha2, ha3, ha4⟩ := fig8_dartAngles s t hs ht
  let L0 : List ((figureEightImmersedLoop s t hs ht).Edge × Bool) :=
    [(e1, true), (e0, true), (e0, false), (e1, false)]
  have hfib : G.fiberList v₀ = L0 := by
    refine list_eq_of_pairwise_lt (G.fiberList_pairwise_lt v₀) ?_ fun d => ?_
    · simp [L0, G, e0, e1, ha1, ha2, ha3, ha4]
      exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by linarith [Real.pi_pos]⟩
    · rw [G.mem_fiberList_iff]
      constructor
      · intro _; rcases d with ⟨e, b⟩
        rcases fig8_edge_cases e with rfl | rfl <;> cases b <;> simp [L0, e0, e1]
      · intro _; exact fig8_vertex_unique _
  have hnd : L0.Nodup := hfib ▸ G.fiberList_nodup v₀
  have hσ_ccw : ∀ i : ℕ, (hi : i < L0.length) →
      G.σ_ccw (L0[i]'hi) = L0[(i + 1) % L0.length]'(Nat.mod_lt _ (by omega)) := fun i hi => by
    change cycleOfList (G.fiberList (G.dartVertex (L0[i]'hi))) (L0[i]'hi) = _
    rw [fig8_vertex_unique (G.dartVertex (L0[i]'hi)), hfib, cycleOfList_getElem hnd i hi]
  have hs0 : G.σ_ccw (e1, true) = (e0, true) := by simpa [L0] using hσ_ccw 0 (by simp [L0])
  have hs1 : G.σ_ccw (e0, true) = (e0, false) := by simpa [L0] using hσ_ccw 1 (by simp [L0])
  have hs2 : G.σ_ccw (e0, false) = (e1, false) := by simpa [L0] using hσ_ccw 2 (by simp [L0])
  have hs3 : G.σ_ccw (e1, false) = (e1, true) := by simpa [L0] using hσ_ccw 3 (by simp [L0])
  have hσ : G.σ (e0, false) = (e0, true) ∧ G.σ (e1, true) = (e1, false) ∧
      G.σ (e0, true) = (e1, true) ∧ G.σ (e1, false) = (e0, false) :=
    ⟨Equiv.Perm.inv_eq_iff_eq.mpr hs1.symm, Equiv.Perm.inv_eq_iff_eq.mpr hs3.symm,
     Equiv.Perm.inv_eq_iff_eq.mpr hs0.symm, Equiv.Perm.inv_eq_iff_eq.mpr hs2.symm⟩
  exact ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
