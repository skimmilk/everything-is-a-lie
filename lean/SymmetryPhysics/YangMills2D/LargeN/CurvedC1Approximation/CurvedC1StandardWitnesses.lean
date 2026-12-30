/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SimpleC1LoopApprox
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1PlanarLimit
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalFaceEval

/-!
# Smooth Circle and Curved Figure-Eight Witnesses for Inscribed-Polygon Convergence

Instantiates the general curved `C¹` inscribed-polygon approximation theorems on two standard
analytic benchmark curves (noting that piecewise-`C¹` circle, figure-eight, and double-winding
witnesses are already verified in `PiecewiseC1MasterFieldMaster.lean`; here we verify their
inscribed-polygon approximation limits from `SimpleC1LoopApprox` and `ImmersedC1PlanarLimit`):

1. **Smooth Circle (`circleC1Loop r hr : SimpleC1ClosedLoop`):**
   exact `curvedSignedArea = π * r ^ 2`, recovering `Real.exp (-π * r ^ 2 / 2)` as `N → ∞` then
   `n → ∞` for every phase-shift sequence.
2. **Smooth Curved Figure-Eight (`figureEightC1Loop : GenericImmersedC1Loop`):**
   `γ(t) = (sin(2 π t), sin(4 π t))` with `1` transverse self-intersection at `(0, 1 / 2)`
   (`cross2 (vel 0) (vel (1 / 2)) = 16 π² > 0`), total signed area `0`, individual bounded face
   areas `4 / 3` and `4 / 3`, outer face area `-8 / 3`, explicit admissible shift sequence
   `α n = 1 / (4 * n)` (`c_gap = 1 / 4`), exact intrinsic master field
   `(figureEightC1Loop.toPlanarMap _).masterField figureEightC1Loop.canonicalWalk = Real.exp (-4 / 3)`,
   and convergence of EVERY individual face area and the polygonal master field (`N → ∞` then
   `n → ∞`) to `Real.exp (-4 / 3)` for every admissible shift sequence.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

private lemma angle_eq_of_cos_sin_eq' {a b : ℝ} (hc : Real.cos a = Real.cos b)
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

/-! ### 1. Smooth Circle Witness (`circleC1Loop`) -/

/-- Smooth `C¹` circle of radius `r > 0`: `γ(t) = (r cos(2 π t), r sin(2 π t))`. -/
def circleC1Loop (r : ℝ) (hr : 0 < r) : SimpleC1ClosedLoop where
  pos t := (r * Real.cos (2 * π * t), r * Real.sin (2 * π * t))
  vel t := (-2 * π * r * Real.sin (2 * π * t), 2 * π * r * Real.cos (2 * π * t))
  periodic t := by
    have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    ext <;> simp [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  hasDeriv t := by
    have h2π : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact ⟨(h2π.cos.const_mul r).congr_deriv (by ring), (h2π.sin.const_mul r).congr_deriv (by ring)⟩
  cont_vel := by fun_prop
  vel_ne_zero t h0 := by
    have hns : normSq2 (-2 * π * r * Real.sin (2 * π * t), 2 * π * r * Real.cos (2 * π * t)) = 0 := by
      rw [h0]; simp [normSq2]
    have h1 : normSq2 (-2 * π * r * Real.sin (2 * π * t), 2 * π * r * Real.cos (2 * π * t)) =
        (2 * π * r) ^ 2 := by
      unfold normSq2; linear_combination (2 * π * r) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)
    have hpos : 0 < (2 * π * r) ^ 2 := by positivity
    linarith
  injOn_Ico := by
    intro s hs t ht heq
    have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) :=
      mul_left_cancel₀ hr.ne' (congrArg Prod.fst heq)
    have hsin : Real.sin (2 * π * s) = Real.sin (2 * π * t) :=
      mul_left_cancel₀ hr.ne' (congrArg Prod.snd heq)
    have h2π : 2 * π * s = 2 * π * t := by
      apply angle_eq_of_cos_sin_eq' hc hsin
      rw [show 2 * π * s - 2 * π * t = (2 * π) * (s - t) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hst : |s - t| < 1 := abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      nlinarith [Real.pi_pos]
    exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h2π

/-- Exact Green's-theorem signed area `curvedSignedArea (circleC1Loop r hr) = π * r ^ 2`. -/
theorem circleC1Loop_curvedSignedArea (r : ℝ) (hr : 0 < r) :
    (circleC1Loop r hr).curvedSignedArea = π * r ^ 2 := by
  unfold RegularC1ClosedCurve.curvedSignedArea RegularC1ClosedCurve.curvedArcSignedArea
  have hfun : (fun t : ℝ => cross2 ((circleC1Loop r hr).pos t) ((circleC1Loop r hr).vel t)) =
      fun _ => 2 * π * r ^ 2 := funext fun t => by
    change cross2 (r * Real.cos (2 * π * t), r * Real.sin (2 * π * t))
      (-2 * π * r * Real.sin (2 * π * t), 2 * π * r * Real.cos (2 * π * t)) = _
    unfold cross2; linear_combination 2 * π * r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)
  rw [hfun, intervalIntegral.integral_const]; simp; ring

/-- Inscribed-polygon master-field limit for a smooth circle of radius `r > 0` (`exp(-π r² / 2)`). -/
theorem circleC1Loop_inscribed_masterField (r : ℝ) (hr : 0 < r) :
    (circleC1Loop r hr).curvedSignedArea = π * r ^ 2 ∧
    ∀ (α : ℕ → ℝ), ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∃ P : (n : ℕ) → N₀ ≤ n → GenericPolygonalLoop,
        (∀ (n : ℕ) (hn : N₀ ≤ n),
          let Pn := P n hn
          let A_n := RegularC1ClosedCurve.polyShoelaceArea Pn.numVertices_pos Pn.vertex
          Pn.numVertices = n ∧
          Pn.vertex = (circleC1Loop r hr).inscribedPolygonShift (α n) Pn.numVertices ∧
          (∀ i j, ¬ Pn.Crosses i j) ∧
          Pn.toPlanarMap.masterField Pn.canonicalWalk = Real.exp (-|A_n| / 2) ∧
          Tendsto (fun N : ℕ => Pn.toPlanarMap.uNLoopExpect N [Pn.canonicalWalk]) atTop
            (nhds ((Real.exp (-|A_n| / 2) : ℝ) : ℂ)) ∧
          Tendsto (fun N : ℕ => if h2 : 2 ≤ N then Pn.toPlanarMap.suNLoopExpect N h2 [Pn.canonicalWalk] else 0)
            atTop (nhds ((Real.exp (-|A_n| / 2) : ℝ) : ℂ))) ∧
        Tendsto (fun n : ℕ => if hn : N₀ ≤ n then (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk else 0)
          atTop (nhds (Real.exp (-π * r ^ 2 / 2))) := by
  refine ⟨circleC1Loop_curvedSignedArea r hr, fun α => ?_⟩
  obtain ⟨_, N₀, hN₀, P, hpoly, _, hmf⟩ := (circleC1Loop r hr).tendsto_simpleC1_inscribed_masterField α
  refine ⟨N₀, hN₀, P, fun n hn => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, _, _, _, _, h4, h5, h6⟩ := hpoly n hn
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hval : Real.exp (-|(circleC1Loop r hr).curvedSignedArea| / 2) = Real.exp (-π * r ^ 2 / 2) := by
      rw [circleC1Loop_curvedSignedArea, abs_of_pos (by positivity : (0 : ℝ) < π * r ^ 2)]
      congr 1; ring
    rwa [hval] at hmf

/-! ### 2. Smooth Curved Figure-Eight Witness (`figureEightC1Loop`) -/

/-- Smooth `C¹` Lissajous figure-eight loop `γ(t) = (sin(2 π t), sin(4 π t))` with a single
transverse self-intersection at `(0, 1 / 2)` (`γ(0) = γ(1 / 2) = (0, 0)`). -/
def figureEightC1Loop : GenericImmersedC1Loop where
  pos t := (Real.sin (2 * π * t), Real.sin (4 * π * t))
  vel t := (2 * π * Real.cos (2 * π * t), 4 * π * Real.cos (4 * π * t))
  periodic t := by
    have h1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    have h2 : 4 * π * (t + 1) = (4 * π * t + 2 * π) + 2 * π := by ring
    ext <;> simp [h1, h2, Real.sin_add_two_pi]
  hasDeriv t := by
    have h2π : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by simpa using (hasDerivAt_id t).const_mul (2 * π)
    have h4π : HasDerivAt (fun s : ℝ => 4 * π * s) (4 * π) t := by simpa using (hasDerivAt_id t).const_mul (4 * π)
    exact ⟨h2π.sin.congr_deriv (by ring), h4π.sin.congr_deriv (by ring)⟩
  cont_vel := by fun_prop
  vel_ne_zero t h0 := by
    have hc2 : Real.cos (2 * π * t) = 0 := by
      have h1 : 2 * π * Real.cos (2 * π * t) = 0 := congrArg Prod.fst h0
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hc4 : Real.cos (4 * π * t) = 0 := by
      have h2 : 4 * π * Real.cos (4 * π * t) = 0 := congrArg Prod.snd h0
      exact (mul_eq_zero.mp h2).resolve_left (by positivity)
    have hdbl : Real.cos (4 * π * t) = 2 * Real.cos (2 * π * t) ^ 2 - 1 := by
      rw [show (4 * π * t : ℝ) = 2 * (2 * π * t) by ring, Real.cos_two_mul]
    rw [hc2, hc4] at hdbl; norm_num at hdbl
  crossings := [(0, 1 / 2)]
  crossings_spec c hc := by
    rw [List.mem_singleton.mp hc]
    have hpi : 0 < π := Real.pi_pos
    refine ⟨le_rfl, by norm_num, by norm_num, ?_, ?_⟩
    · ext
      · simp only [mul_zero, Real.sin_zero]
        rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi]
      · simp only [mul_zero, Real.sin_zero]
        rw [show 4 * π * (1 / 2 : ℝ) = 2 * π by ring, Real.sin_two_pi]
    · unfold cross2
      simp only [mul_zero, Real.cos_zero, mul_one, show 2 * π * (1 / 2 : ℝ) = π by ring,
        show 4 * π * (1 / 2 : ℝ) = 2 * π by ring, Real.cos_pi, Real.cos_two_pi]
      have hval : 2 * π * (4 * π) - 4 * π * (2 * π * -1) = 16 * π ^ 2 := by ring
      rw [hval]; positivity
  crossingParams_nodup := by simp
  selfIntersections_complete := by
    intro s t hs0 hst ht1 heq
    have hs_eq : Real.sin (2 * π * s) = Real.sin (2 * π * t) := congrArg Prod.fst heq
    have h4_eq : Real.sin (4 * π * s) = Real.sin (4 * π * t) := congrArg Prod.snd heq
    have hdbl : ∀ x : ℝ, Real.sin (4 * π * x) = 2 * Real.sin (2 * π * x) * Real.cos (2 * π * x) := fun x => by
      rw [show (4 * π * x : ℝ) = 2 * (2 * π * x) by ring, Real.sin_two_mul]
    rw [hdbl s, hdbl t, hs_eq] at h4_eq
    have hsin0 : Real.sin (2 * π * t) = 0 := by
      by_contra hne0
      have hc_eq : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
        have hmul : (2 * Real.sin (2 * π * t)) * Real.cos (2 * π * s) =
            (2 * Real.sin (2 * π * t)) * Real.cos (2 * π * t) := h4_eq
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne0) hmul
      have h2π : 2 * π * s = 2 * π * t := by
        apply angle_eq_of_cos_sin_eq' hc_eq hs_eq
        rw [show 2 * π * s - 2 * π * t = (2 * π) * (s - t) by ring, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have hdiff : |s - t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith [Real.pi_pos]
      have : s = t := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h2π
      linarith
    have hsin_s0 : Real.sin (2 * π * s) = 0 := hs_eq.trans hsin0
    have hzero_half : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.sin (2 * π * x) = 0 → x = 0 ∨ x = 1 / 2 := by
      intro x hx0 hx1 hzx
      rcases Real.sin_eq_zero_iff.mp hzx with ⟨k, hk⟩
      have h2x : (k : ℝ) = 2 * x := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have hk_ge : (0 : ℤ) ≤ k := by
        have : (0 : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast this
      have hk_lt : k < 2 := by
        have : (k : ℝ) < (2 : ℝ) := by linarith
        exact_mod_cast this
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · left; norm_num at h2x; linarith
      · right; norm_num at h2x; linarith
    rcases hzero_half s hs0 (hst.trans ht1) hsin_s0 with rfl | rfl <;>
      rcases hzero_half t (hs0.trans hst.le) ht1 hsin0 with rfl | rfl <;>
      try linarith
    exact List.mem_singleton.mpr rfl

lemma figureEightC1Loop_ne_nil : figureEightC1Loop.crossings ≠ [] := by
  simp [figureEightC1Loop]

/-- Explicit admissible shift sequence `α n = 1 / (4 * n)` with margin `c_gap = 1 / 4` for all `n ≥ 1`. -/
theorem figureEightC1Loop_admissible_shift (n : ℕ) (hn : 1 ≤ n) :
    figureEightC1Loop.IsAdmissibleShift (1 / 4) n (1 / (4 * (n : ℝ))) := by
  intro t ht k
  have hmem : t = 0 ∨ t = 1 / 2 := by
    simpa [GenericImmersedC1Loop.crossingParams, figureEightC1Loop] using ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h14 : (1 / 4 : ℝ) / (n : ℝ) = 1 / (4 * (n : ℝ)) := by ring
  rw [h14]
  rcases hmem with rfl | rfl
  · have hrew : 1 / (4 * (n : ℝ)) + (k : ℝ) / (n : ℝ) - 0 =
        ((4 * k + 1 : ℤ) : ℝ) / (4 * (n : ℝ)) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (1 : ℤ) ≤ |4 * k + 1| := Int.one_le_abs (by omega)
    exact_mod_cast h1
  · have hrew : 1 / (4 * (n : ℝ)) + (k : ℝ) / (n : ℝ) - (1 / 2 : ℝ) =
        ((4 * k + 1 - 2 * (n : ℤ) : ℤ) : ℝ) / (4 * (n : ℝ)) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (1 : ℤ) ≤ |4 * k + 1 - 2 * (n : ℤ)| := Int.one_le_abs (by omega)
    exact_mod_cast h1

/-- Exact Green's-theorem arc integrals on the two lobes of `figureEightC1Loop`:
`-4 / 3` on `[0, 1 / 2]` and `+4 / 3` on `[1 / 2, 1]` (total signed area `0`). -/
theorem figureEightC1Loop_lobe_areas :
    figureEightC1Loop.curvedArcSignedArea 0 (1 / 2) = -(4 / 3) ∧
    figureEightC1Loop.curvedArcSignedArea (1 / 2) 1 = 4 / 3 ∧
    figureEightC1Loop.curvedSignedArea = 0 := by
  let F : ℝ → ℝ := fun t => 2 * Real.cos (2 * π * t) - (2 / 3 : ℝ) * Real.cos (2 * π * t) ^ 3
  have hderiv : ∀ t : ℝ, HasDerivAt F (cross2 (figureEightC1Loop.pos t) (figureEightC1Loop.vel t)) t := by
    intro t
    have h2π : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hc := h2π.cos
    have hc3 := hc.pow 3
    refine ((hc.const_mul 2).sub (hc3.const_mul (2 / 3 : ℝ))).congr_deriv ?_
    change _ = cross2 (Real.sin (2 * π * t), Real.sin (4 * π * t))
      (2 * π * Real.cos (2 * π * t), 4 * π * Real.cos (4 * π * t))
    unfold cross2
    have hs4 : Real.sin (4 * π * t) = 2 * Real.sin (2 * π * t) * Real.cos (2 * π * t) := by
      rw [show (4 * π * t : ℝ) = 2 * (2 * π * t) by ring, Real.sin_two_mul]
    have hc4 : Real.cos (4 * π * t) = 2 * Real.cos (2 * π * t) ^ 2 - 1 := by
      rw [show (4 * π * t : ℝ) = 2 * (2 * π * t) by ring, Real.cos_two_mul]
    rw [hs4, hc4]; ring
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t => cross2 (figureEightC1Loop.pos t) (figureEightC1Loop.vel t)) volume a b := fun a b => by
    unfold cross2
    exact (((continuous_fst.comp figureEightC1Loop.cont_pos).mul (continuous_snd.comp figureEightC1Loop.cont_vel)).sub
      ((continuous_snd.comp figureEightC1Loop.cont_pos).mul (continuous_fst.comp figureEightC1Loop.cont_vel))).intervalIntegrable a b
  have hF0 : F 0 = 4 / 3 := by dsimp only [F]; simp; norm_num
  have hFh : F (1 / 2) = -(4 / 3) := by
    dsimp only [F]; rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]; norm_num
  have hF1 : F 1 = 4 / 3 := by dsimp only [F]; rw [mul_one, Real.cos_two_pi]; norm_num
  have h1 : figureEightC1Loop.curvedArcSignedArea 0 (1 / 2) = -(4 / 3) := by
    unfold RegularC1ClosedCurve.curvedArcSignedArea
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hint _ _), hFh, hF0]; ring
  have h2 : figureEightC1Loop.curvedArcSignedArea (1 / 2) 1 = 4 / 3 := by
    unfold RegularC1ClosedCurve.curvedArcSignedArea
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hint _ _), hF1, hFh]; ring
  have h3 : figureEightC1Loop.curvedSignedArea = 0 := by
    unfold RegularC1ClosedCurve.curvedSignedArea RegularC1ClosedCurve.curvedArcSignedArea
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hint _ _), hF1, hF0]; ring
  exact ⟨h1, h2, h3⟩

/-- **Exact Intrinsic Master Field of `figureEightC1Loop`:**
`(figureEightC1Loop.toPlanarMap figureEightC1Loop_ne_nil).masterField figureEightC1Loop.canonicalWalk = Real.exp (-4 / 3)`,
matching the exact sum `4 / 3 + 4 / 3 = 8 / 3` of its two bounded lobe areas. -/
theorem figureEightC1Loop_masterField_eq :
    (figureEightC1Loop.toPlanarMap figureEightC1Loop_ne_nil).masterField figureEightC1Loop.canonicalWalk =
      Real.exp (-4 / 3) := by
  set γ := figureEightC1Loop
  set hne := figureEightC1Loop_ne_nil
  set P := γ.toPlanarMap hne
  set G := γ.toPlaneGraph hne
  set M := P.toCombinatorialPlanarMap
  have hK : γ.crossings.length = 1 := rfl
  have h2K : 2 * γ.crossings.length = 2 := rfl
  let e0 : Fin (2 * γ.crossings.length) := ⟨0, by omega⟩
  let e1 : Fin (2 * γ.crossings.length) := ⟨1, by omega⟩
  have he0_lt_e1 : e0 < e1 := Fin.lt_def.mpr (by dsimp only [e0, e1]; omega)
  have htau0 : γ.tau e0 = 0 := by
    have hlt := γ.tau_strictMono he0_lt_e1
    have hm0 := γ.tau_mem_crossingParams e0
    have hm1 := γ.tau_mem_crossingParams e1
    have h0' : γ.tau e0 = 0 ∨ γ.tau e0 = 1 / 2 := by simpa [GenericImmersedC1Loop.crossingParams, γ, figureEightC1Loop] using hm0
    have h1' : γ.tau e1 = 0 ∨ γ.tau e1 = 1 / 2 := by simpa [GenericImmersedC1Loop.crossingParams, γ, figureEightC1Loop] using hm1
    rcases h0' with h | h <;> rcases h1' with h' | h' <;> linarith
  have htau1 : γ.tau e1 = 1 / 2 := by
    have hlt := γ.tau_strictMono he0_lt_e1
    have hm1 := γ.tau_mem_crossingParams e1
    have h1' : γ.tau e1 = 0 ∨ γ.tau e1 = 1 / 2 := by simpa [GenericImmersedC1Loop.crossingParams, γ, figureEightC1Loop] using hm1
    rcases h1' with h' | h' <;> linarith
  have htn0 : γ.tauNext hne e0 = 1 / 2 := by
    unfold GenericImmersedC1Loop.tauNext
    rw [dif_pos (show e0.1 + 1 < 2 * γ.crossings.length by dsimp only [e0]; omega)]
    exact htau1
  have htn1 : γ.tauNext hne e1 = 1 := by
    unfold GenericImmersedC1Loop.tauNext
    rw [dif_neg (show ¬ e1.1 + 1 < 2 * γ.crossings.length by dsimp only [e1]; omega)]
    change γ.tau e0 + 1 = 1; rw [htau0]; ring
  -- Exact rotation `σ` at the unique crossing vertex `v₀ = ⟨0, _⟩`:
  let v0 : Fin γ.crossings.length := ⟨0, by omega⟩
  have hpos_cr : (0 : ℝ) < cross2 (γ.vel (γ.crossings[v0.1].1)) (γ.vel (γ.crossings[v0.1].2)) := by
    change (0 : ℝ) < cross2 (figureEightC1Loop.vel 0) (figureEightC1Loop.vel (1 / 2))
    unfold figureEightC1Loop cross2
    simp only [mul_zero, Real.cos_zero, mul_one, show 2 * π * (1 / 2 : ℝ) = π by ring,
      show 4 * π * (1 / 2 : ℝ) = 2 * π by ring, Real.cos_pi, Real.cos_two_pi]
    have hval : 2 * π * (4 * π) - 4 * π * (2 * π * -1) = 16 * π ^ 2 := by ring
    rw [hval]; positivity
  have hσ := (γ.toPlaneGraph_σ_at_crossing hne v0).1 hpos_cr
  have hr1 : γ.paramIdx ((γ.mem_crossingParams_iff (γ.crossings[v0.1].1)).mpr ⟨γ.crossings[v0.1], List.getElem_mem _, Or.inl rfl⟩) = e0 :=
    γ.tau_injective ((γ.tau_paramIdx _).trans htau0.symm)
  have hr2 : γ.paramIdx ((γ.mem_crossingParams_iff (γ.crossings[v0.1].2)).mpr ⟨γ.crossings[v0.1], List.getElem_mem _, Or.inr rfl⟩) = e1 :=
    γ.tau_injective ((γ.tau_paramIdx _).trans htau1.symm)
  have hp0 : finPrev (by omega : 0 < 2 * γ.crossings.length) e0 = e1 := by
    apply Fin.ext; simp [finPrev, e0, e1, h2K]
  have hp1 : finPrev (by omega : 0 < 2 * γ.crossings.length) e1 = e0 := by
    apply Fin.ext; simp [finPrev, e0, e1, h2K]
  rw [hr1, hr2, hp0, hp1] at hσ
  -- Exact `φ`-orbits: `(e0, false)` and `(e1, true)` are fixed points; `(e0, true) ↔ (e1, false)` is a 2-cycle!
  have hφ_0f : G.φ (e0, false) = (e0, false) := hσ.2.2.2
  have hφ_1t : G.φ (e1, true) = (e1, true) := hσ.2.1
  have hφ_0t : G.φ (e0, true) = (e1, false) := hσ.2.2.1
  have hφ_1f : G.φ (e1, false) = (e0, true) := hσ.1
  have horb_fix : ∀ x, G.φ x = x → permOrbitList G.φ x = [x] := by
    intro x hx
    have hper : permPeriod G.φ x = 1 := by
      have hpos := permPeriod_pos G.φ x
      by_contra hne1
      have hge2 : 2 ≤ permPeriod G.φ x := by omega
      have hnd := permOrbitList_nodup G.φ x
      have hlen : (permOrbitList G.φ x).length = permPeriod G.φ x := by simp [permOrbitList]
      have h0 : (permOrbitList G.φ x)[0]'(by omega) = x := by simp [permOrbitList]
      have h1 : (permOrbitList G.φ x)[1]'(by omega) = x := by simp [permOrbitList, hx]
      have heq := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (h0.trans h1.symm)
      exact absurd (congrArg Fin.val heq) (by norm_num)
    simp [permOrbitList, hper]
  have horb_0f : permOrbitList G.φ (e0, false) = [(e0, false)] := horb_fix _ hφ_0f
  have horb_1t : permOrbitList G.φ (e1, true) = [(e1, true)] := horb_fix _ hφ_1t
  -- Exact face areas: `faceSignedArea f₁ = 4/3 > 0`, `faceSignedArea f₂ = 4/3 > 0`:
  have hA1 : G.faceSignedArea (permOrbitMk G.φ (e0, false)) = 4 / 3 := by
    rw [G.faceSignedArea_eq_signedArea_orbitList, horb_0f]
    simp only [EmbeddedPiecewiseC1Graph.signedArea, List.map_singleton, List.sum_singleton]
    change arcGreenIntegral (γ.arcOfIdx hne e0).reverse = 4 / 3
    rw [arcGreenIntegral_reverse, γ.arcGreenIntegral_arcOfIdx hne e0, htau0, htn0, figureEightC1Loop_lobe_areas.1]
    ring
  have hA2 : G.faceSignedArea (permOrbitMk G.φ (e1, true)) = 4 / 3 := by
    rw [G.faceSignedArea_eq_signedArea_orbitList, horb_1t]
    simp only [EmbeddedPiecewiseC1Graph.signedArea, List.map_singleton, List.sum_singleton]
    change arcGreenIntegral (γ.arcOfIdx hne e1) = 4 / 3
    rw [γ.arcGreenIntegral_arcOfIdx hne e1, htau1, htn1, figureEightC1Loop_lobe_areas.2.1]
  have hf1_ne_out : permOrbitMk G.φ (e0, false) ≠ P.outerFace := fun h => by
    have hneg := γ.toPlanarMap_outerFace_neg hne; rw [← h, hA1] at hneg; norm_num at hneg
  have hf2_ne_out : permOrbitMk G.φ (e1, true) ≠ P.outerFace := fun h => by
    have hneg := γ.toPlanarMap_outerFace_neg hne; rw [← h, hA2] at hneg; norm_num at hneg
  have hf1_ne_f2 : permOrbitMk G.φ (e0, false) ≠ permOrbitMk G.φ (e1, true) := fun h => by
    have hm := (mem_permOrbitList_iff G.φ (e0, false) (e1, true)).mpr h.symm
    rw [horb_0f] at hm; simp at hm
  obtain ⟨i₁, hi₁, hAi₁⟩ := PlanarPiecewiseC1Map.exists_peeledIndex P hf1_ne_out
  obtain ⟨i₂, hi₂, hAi₂⟩ := PlanarPiecewiseC1Map.exists_peeledIndex P hf2_ne_out
  have hi_ne : i₁ ≠ i₂ := fun h => hf1_ne_f2 (hi₁.symm.trans (h ▸ hi₂))
  have hanch1 : M.peeledAnchorDart i₁ = (e0, false) := by
    have hm : M.peeledAnchorDart i₁ ∈ permOrbitList G.φ (e0, false) :=
      (mem_permOrbitList_iff G.φ _ _).mpr ((M.faceOf_peeledAnchorDart i₁).trans hi₁)
    rw [horb_0f, List.mem_singleton] at hm; exact hm
  have hanch2 : M.peeledAnchorDart i₂ = (e1, true) := by
    have hm : M.peeledAnchorDart i₂ ∈ permOrbitList G.φ (e1, true) :=
      (mem_permOrbitList_iff G.φ _ _).mpr ((M.faceOf_peeledAnchorDart i₂).trans hi₂)
    rw [horb_1t, List.mem_singleton] at hm; exact hm
  have horb_0f' : permOrbitList P.φ (e0, false) = [(e0, false)] := horb_0f
  have horb_1t' : permOrbitList P.φ (e1, true) = [(e1, true)] := horb_1t
  have hA1' : P.faceSignedArea (permOrbitMk G.φ (e0, false)) = 4 / 3 := hA1
  have hA2' : P.faceSignedArea (permOrbitMk G.φ (e1, true)) = 4 / 3 := hA2
  have hw1 : PlanarPiecewiseC1Map.dartListWord P [(e0, false)] = [(i₁, true)] := by
    have h := PlanarPiecewiseC1Map.dartListWord_peeledAnchorDart P i₁
    dsimp only at h; rw [hanch1, horb_0f'] at h
    simpa [PlanarPiecewiseC1Map.dartListWord_nil, wordInv] using h
  have hw1_t : PlanarPiecewiseC1Map.dartListWord P [(e0, true)] = [(i₁, false)] := by
    have h := PlanarPiecewiseC1Map.dartListWord_dart_α P (e0, false)
    change PlanarPiecewiseC1Map.dartListWord P [(e0, true)] = wordInv (PlanarPiecewiseC1Map.dartListWord P [(e0, false)]) at h
    rw [h, hw1]; rfl
  have hw2 : PlanarPiecewiseC1Map.dartListWord P [(e1, true)] = [(i₂, true)] := by
    have h := PlanarPiecewiseC1Map.dartListWord_peeledAnchorDart P i₂
    dsimp only at h; rw [hanch2, horb_1t'] at h
    simpa [PlanarPiecewiseC1Map.dartListWord_nil, wordInv] using h
  have hcan_eq : γ.canonicalWalk = [(e0, true), (e1, true)] := by
    unfold GenericImmersedC1Loop.canonicalWalk
    change (List.finRange 2).map (fun r => (r, true)) = [(e0, true), (e1, true)]
    rfl
  have hw_can : PlanarPiecewiseC1Map.dartListWord P γ.canonicalWalk = [(i₁, false), (i₂, true)] := by
    rw [hcan_eq, show [(e0, true), (e1, true)] = [(e0, true)] ++ [(e1, true)] from rfl,
      PlanarPiecewiseC1Map.dartListWord_append, hw1_t, hw2]; rfl
  rw [PlanarPiecewiseC1Map.masterField_eq_levy, hw_can,
    levyMasterField_no_repeat _ _ (fun p q hpq => by fin_cases p <;> fin_cases q <;> simp_all)]
  simp only [wordArea, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hAi₁, hAi₂, hA1', hA2']
  congr 1; ring

/-- **Inscribed-Polygon Master-Field Limit for the Smooth Curved Figure-Eight (`exp(-4 / 3)`):**
with the explicit admissible shift `α n = 1 / (4 * n)` (`c_gap = 1 / 4`), every fine inscribed
`n`-gon has `V = n + 1`, `E = n + 2`, `F = 3`, every individual face area converges (`4/3`, `4/3`,
`-8/3`), and the polygonal `U(N)`/`SU(N)` large-`N` limits converge as `n → ∞` to `exp(-4 / 3)`. -/
theorem figureEightC1Loop_inscribed_masterField :
    figureEightC1Loop.curvedSignedArea = 0 ∧
    (figureEightC1Loop.toPlanarMap figureEightC1Loop_ne_nil).masterField figureEightC1Loop.canonicalWalk =
      Real.exp (-4 / 3) ∧
    ∃ N_stab : ℕ, 4 ≤ N_stab ∧
      ∃ (P : (n : ℕ) → N_stab ≤ n → GenericPolygonalLoop)
        (e : (n : ℕ) → (hn : N_stab ≤ n) →
          (figureEightC1Loop.toPlaneGraph figureEightC1Loop_ne_nil).Face ≃
            (P n hn).toStraightLineGraph.Face),
        (∀ (n : ℕ) (hn : N_stab ≤ n),
          (P n hn).numVertices = n ∧
          (P n hn).vertex = figureEightC1Loop.inscribedPolygonShift (1 / (4 * (n : ℝ))) (P n hn).numVertices ∧
          Fintype.card (P n hn).Vertex = n + 1 ∧
          Fintype.card (P n hn).Edge = n + 2 ∧
          Nat.card (P n hn).toStraightLineGraph.Face = 3 ∧
          Tendsto (fun N : ℕ => (P n hn).toPlanarMap.uNLoopExpect N [(P n hn).canonicalWalk])
            atTop (nhds (((P n hn).toPlanarMap.masterField (P n hn).canonicalWalk : ℝ) : ℂ)) ∧
          Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
              (P n hn).toPlanarMap.suNLoopExpect N h2 [(P n hn).canonicalWalk] else 0)
            atTop (nhds (((P n hn).toPlanarMap.masterField (P n hn).canonicalWalk : ℝ) : ℂ))) ∧
        (∀ f : (figureEightC1Loop.toPlaneGraph figureEightC1Loop_ne_nil).Face,
          Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then (P n hn).toStraightLineGraph.faceShoelaceArea (e n hn f) else 0)
            atTop (nhds ((figureEightC1Loop.toPlaneGraph figureEightC1Loop_ne_nil).faceSignedArea f))) ∧
        Tendsto (fun n : ℕ =>
          if hn : N_stab ≤ n then (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk else 0)
          atTop (nhds (Real.exp (-4 / 3))) := by
  refine ⟨figureEightC1Loop_lobe_areas.2.2, figureEightC1Loop_masterField_eq, ?_⟩
  obtain ⟨N_stab, hN_stab, hlim⟩ :=
    figureEightC1Loop.tendsto_immersedC1_inscribed_masterField figureEightC1Loop_ne_nil
      (c_gap := 1 / 4) (by norm_num)
  obtain ⟨P, e, hpoly, hface, hmf⟩ := hlim (fun n => 1 / (4 * (n : ℝ)))
    (fun n hn => figureEightC1Loop_admissible_shift n (by omega))
  refine ⟨N_stab, hN_stab, P, e, fun n hn => ?_, hface, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ := hpoly n hn
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rwa [figureEightC1Loop_masterField_eq] at hmf

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
