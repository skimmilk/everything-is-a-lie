/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PolarRegionArea
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessFigureEightBase

/-!
# Curved `C¹` Immersed Witness (c): Smooth Double-Winding Limaçon Base & Rotation System

Constructs the third mandatory smooth curved `C¹` immersed loop witness — the smooth self-crossing
limaçon `w(θ) = R (1 + 2 c cos θ) (cos θ, sin θ)` (`c > 1/2, R > 0`), which has zero corners and
one transverse self-crossing at `(0, 0)`, winding twice around an inner lobe of area `t(c, R) > 0`
and once around an outer crescent of area `s(c, R) > 0` — purely from its `ℝ²` parametrization:

- **`limaconImmersedLoop c R hc hR : ImmersedPiecewiseC1Loop`** (zero graph/rotation-system input);
- Exact tangent angles `-θ₀ < θ₀ - π < π - θ₀ < θ₀` at `(0, 0)` computed directly via `Complex.arg`;
- Exact geometric rotation system `(α, σ_ccw, σ, φ)` yielding the three face cycles:
  inner face `[(e₀, true)]`, outer crescent `[(e₁, true), (e₀, false)]`, and outer face `[(e₁, false)]`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation

noncomputable section

/-! ### 1. Limaçon Geometry, Crossing Angle `θ₀`, and Self-Intersection Analysis -/

/-- Crossing parameter angle `θ₀(c) = arccos (-1 / (2 c)) ∈ (π / 2, π)` for `c > 1 / 2`. -/
def limaconTheta (c : ℝ) : ℝ := Real.arccos (-1 / (2 * c))

lemma limaconTheta_cos {c : ℝ} (hc : 1 / 2 < c) :
    Real.cos (limaconTheta c) = -1 / (2 * c) :=
  Real.cos_arccos (by rw [le_div_iff₀ (by positivity)]; linarith)
    (by rw [div_le_iff₀ (by positivity)]; linarith)

lemma limaconTheta_gt_pi_div_two {c : ℝ} (hc : 1 / 2 < c) :
    Real.pi / 2 < limaconTheta c := by
  have hlt : -1 / (2 * c) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by rw [le_div_iff₀ (by positivity)]; linarith) hlt zero_le_one

lemma limaconTheta_lt_pi {c : ℝ} (hc : 1 / 2 < c) :
    limaconTheta c < Real.pi := by
  have hlt : (-1 : ℝ) < -1 / (2 * c) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  rw [← Real.arccos_neg_one]
  exact Real.arccos_lt_arccos le_rfl hlt (by rw [div_le_iff₀ (by positivity)]; linarith)

lemma limaconTheta_sin_pos {c : ℝ} (hc : 1 / 2 < c) :
    0 < Real.sin (limaconTheta c) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [limaconTheta_gt_pi_div_two hc, Real.pi_pos])
    (limaconTheta_lt_pi hc)

/-- Smooth limaçon curve `w(θ) = R (1 + 2 c cos θ) (cos θ, sin θ)` in `ℝ²`. -/
def limaconPos (c R θ : ℝ) : ℝ × ℝ :=
  (R * (1 + 2 * c * Real.cos θ) * Real.cos θ, R * (1 + 2 * c * Real.cos θ) * Real.sin θ)

/-- Angular derivative `dw/dθ` of `limaconPos c R`. -/
def limaconVelTheta (c R θ : ℝ) : ℝ × ℝ :=
  (R * (-2 * c * Real.sin θ * Real.cos θ - (1 + 2 * c * Real.cos θ) * Real.sin θ),
   R * (-2 * c * Real.sin θ * Real.sin θ + (1 + 2 * c * Real.cos θ) * Real.cos θ))

lemma limaconPos_hasDerivAt (c R θ : ℝ) :
    HasDerivAt (fun s => (limaconPos c R s).1) (limaconVelTheta c R θ).1 θ ∧
    HasDerivAt (fun s => (limaconPos c R s).2) (limaconVelTheta c R θ).2 θ := by
  have hr : HasDerivAt (fun s => R * (1 + 2 * c * Real.cos s)) (R * (2 * c * -Real.sin θ)) θ :=
    (((Real.hasDerivAt_cos θ).const_mul (2 * c)).const_add 1).const_mul R
  constructor
  · refine (hr.mul (Real.hasDerivAt_cos θ)).congr_deriv ?_; simp only [limaconVelTheta]; ring
  · refine (hr.mul (Real.hasDerivAt_sin θ)).congr_deriv ?_; simp only [limaconVelTheta]; ring

lemma limaconVelTheta_norm_sq (c R θ : ℝ) :
    (limaconVelTheta c R θ).1 ^ 2 + (limaconVelTheta c R θ).2 ^ 2 =
      R ^ 2 * ((2 * c * Real.sin θ) ^ 2 + (1 + 2 * c * Real.cos θ) ^ 2) := by
  simp only [limaconVelTheta]
  linear_combination
    R ^ 2 * ((2 * c * Real.sin θ) ^ 2 + (1 + 2 * c * Real.cos θ) ^ 2) *
      Real.sin_sq_add_cos_sq θ

lemma limaconVelTheta_ne_zero {c R : ℝ} (hc : 1 / 2 < c) (hR : 0 < R) (θ : ℝ) :
    limaconVelTheta c R θ ≠ (0, 0) := by
  intro h
  have hsq : (limaconVelTheta c R θ).1 ^ 2 + (limaconVelTheta c R θ).2 ^ 2 = 0 := by
    rw [congrArg Prod.fst h, congrArg Prod.snd h]; norm_num
  rw [limaconVelTheta_norm_sq] at hsq
  have hge : 0 < (2 * c - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hinner : (2 * c - 1) ^ 2 ≤ (2 * c * Real.sin θ) ^ 2 + (1 + 2 * c * Real.cos θ) ^ 2 := by
    have hrew : (2 * c * Real.sin θ) ^ 2 + (1 + 2 * c * Real.cos θ) ^ 2 =
        4 * c ^ 2 + 1 + 4 * c * Real.cos θ := by
      linear_combination (4 * c ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [hrew]; nlinarith
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  nlinarith

private lemma cos_eq_limaconTheta_iff {c θ : ℝ} (hc : 1 / 2 < c)
    (hθ : θ ∈ Set.Icc (limaconTheta c) (limaconTheta c + 2 * Real.pi))
    (hcos : Real.cos θ = Real.cos (limaconTheta c)) :
    θ = limaconTheta c ∨ θ = 2 * Real.pi - limaconTheta c ∨ θ = limaconTheta c + 2 * Real.pi := by
  have hθ0_lo := limaconTheta_gt_pi_div_two hc
  have hθ0_hi := limaconTheta_lt_pi hc
  have hθ0_mem : limaconTheta c ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], hθ0_hi.le⟩
  by_cases h1 : θ ≤ Real.pi
  · left
    exact Real.strictAntiOn_cos.injOn ⟨by linarith [hθ.1, Real.pi_pos], h1⟩ hθ0_mem hcos
  · by_cases h2 : θ ≤ 2 * Real.pi
    · right; left
      have hsub : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hce : Real.cos (2 * Real.pi - θ) = Real.cos (limaconTheta c) := by
        rw [Real.cos_two_pi_sub, hcos]
      linarith [Real.strictAntiOn_cos.injOn hsub hθ0_mem hce]
    · right; right
      have hsub : θ - 2 * Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hθ.2]⟩
      have hce : Real.cos (θ - 2 * Real.pi) = Real.cos (limaconTheta c) := by
        rw [Real.cos_sub_two_pi, hcos]
      linarith [Real.strictAntiOn_cos.injOn hsub hθ0_mem hce]

private lemma limacon_self_intersections {c R θ₁ θ₂ : ℝ} (hc : 1 / 2 < c) (hR : 0 < R)
    (h₁ : θ₁ ∈ Set.Icc (limaconTheta c) (limaconTheta c + 2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Icc (limaconTheta c) (limaconTheta c + 2 * Real.pi))
    (hneq : θ₁ ≠ θ₂) (heq : limaconPos c R θ₁ = limaconPos c R θ₂) :
    (θ₁ = limaconTheta c ∨ θ₁ = 2 * Real.pi - limaconTheta c ∨ θ₁ = limaconTheta c + 2 * Real.pi) ∧
    (θ₂ = limaconTheta c ∨ θ₂ = 2 * Real.pi - limaconTheta c ∨ θ₂ = limaconTheta c + 2 * Real.pi) := by
  let r₁ := 1 + 2 * c * Real.cos θ₁
  let r₂ := 1 + 2 * c * Real.cos θ₂
  have hfx : r₁ * Real.cos θ₁ = r₂ * Real.cos θ₂ := by
    have h := congrArg Prod.fst heq
    simp only [limaconPos] at h
    exact mul_left_cancel₀ hR.ne' (by simpa [r₁, r₂, mul_assoc] using h)
  have hfy : r₁ * Real.sin θ₁ = r₂ * Real.sin θ₂ := by
    have h := congrArg Prod.snd heq
    simp only [limaconPos] at h
    exact mul_left_cancel₀ hR.ne' (by simpa [r₁, r₂, mul_assoc] using h)
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
    linear_combination (r₁ * Real.cos θ₁ + r₂ * Real.cos θ₂) * hfx +
      (r₁ * Real.sin θ₁ + r₂ * Real.sin θ₂) * hfy -
      r₁ ^ 2 * Real.sin_sq_add_cos_sq θ₁ + r₂ ^ 2 * Real.sin_sq_add_cos_sq θ₂
  by_cases hr1 : r₁ = 0
  · have hr2 : r₂ = 0 := sq_eq_zero_iff.mp (by rw [← hr_sq, hr1]; norm_num)
    have hc1 : Real.cos θ₁ = Real.cos (limaconTheta c) := by
      rw [limaconTheta_cos hc]; dsimp only [r₁] at hr1; field_simp [show c ≠ 0 by linarith]; linarith
    have hc2 : Real.cos θ₂ = Real.cos (limaconTheta c) := by
      rw [limaconTheta_cos hc]; dsimp only [r₂] at hr2; field_simp [show c ≠ 0 by linarith]; linarith
    exact ⟨cos_eq_limaconTheta_iff hc h₁ hc1, cos_eq_limaconTheta_iff hc h₂ hc2⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with hreq | hrneg
    · have hce : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr1 (by rw [hfx, hreq])
      have hse : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr1 (by rw [hfy, hreq])
      have hcos_diff : Real.cos (θ₂ - θ₁) = 1 := by
        rw [Real.cos_sub, ← hce, ← hse]; simpa [sq] using Real.cos_sq_add_sin_sq θ₁
      have hdiff_lo : -(2 * Real.pi) ≤ θ₂ - θ₁ := by linarith [h₁.2, h₂.1]
      have hdiff_hi : θ₂ - θ₁ ≤ 2 * Real.pi := by linarith [h₁.1, h₂.2]
      by_cases hfull1 : θ₂ - θ₁ = 2 * Real.pi
      · exact ⟨Or.inl (by linarith [h₁.1, h₂.2]), Or.inr (Or.inr (by linarith [h₁.1, h₂.2]))⟩
      · by_cases hfull2 : θ₂ - θ₁ = -(2 * Real.pi)
        · exact ⟨Or.inr (Or.inr (by linarith [h₂.1, h₁.2])), Or.inl (by linarith [h₂.1, h₁.2])⟩
        · exfalso
          have hlt1 : θ₂ - θ₁ < 2 * Real.pi := lt_of_le_of_ne hdiff_hi hfull1
          have hgt1 : -(2 * Real.pi) < θ₂ - θ₁ := lt_of_le_of_ne hdiff_lo (Ne.symm hfull2)
          have hne0 : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr hneq.symm
          have habs_pos : 0 < |θ₂ - θ₁| := abs_pos.mpr hne0
          have habs_lt : |θ₂ - θ₁| < 2 * Real.pi := abs_lt.mpr ⟨hgt1, hlt1⟩
          have hcos_abs : Real.cos |θ₂ - θ₁| = 1 := by rw [Real.cos_abs, hcos_diff]
          by_cases hpi : |θ₂ - θ₁| ≤ Real.pi
          · have := Real.strictAntiOn_cos.injOn ⟨habs_pos.le, hpi⟩ ⟨le_rfl, Real.pi_pos.le⟩
              (by rw [hcos_abs, Real.cos_zero])
            linarith
          · have := Real.strictAntiOn_cos.injOn
              ⟨show 0 ≤ 2 * Real.pi - |θ₂ - θ₁| by linarith,
               show 2 * Real.pi - |θ₂ - θ₁| ≤ Real.pi by linarith⟩
              ⟨le_rfl, Real.pi_pos.le⟩
              (by rw [Real.cos_two_pi_sub, hcos_abs, Real.cos_zero])
            linarith
    · exfalso
      have hce : Real.cos θ₁ = -Real.cos θ₂ := mul_left_cancel₀ hr1 (by rw [hfx, hrneg]; ring)
      have hsum : r₁ + r₂ = 0 := by linarith
      dsimp only [r₁, r₂] at hsum; rw [hce] at hsum; linarith

/-! ### 2. Smooth Double-Winding Limaçon (`limaconImmersedLoop c R hc hR`) -/

/-- Knot midpoint `τ_mid = (π - θ₀) / π ∈ (0, 1 / 2)` where the limaçon returns to `(0, 0)`. -/
def limaconMid (c : ℝ) : ℝ := (Real.pi - limaconTheta c) / Real.pi

lemma limaconMid_pos {c : ℝ} (hc : 1 / 2 < c) : 0 < limaconMid c :=
  div_pos (sub_pos.mpr (limaconTheta_lt_pi hc)) Real.pi_pos

lemma limaconMid_lt_one {c : ℝ} (hc : 1 / 2 < c) : limaconMid c < 1 := by
  dsimp only [limaconMid]; rw [div_lt_one Real.pi_pos]; linarith [limaconTheta_gt_pi_div_two hc, Real.pi_pos]

private lemma unitTangent_neg_eq (v : ℝ × ℝ) :
    (-(unitTangent v).1, -(unitTangent v).2) = unitTangent (-v.1, -v.2) := by
  have hnorm_eq : ‖vecToComplex (-v.1, -v.2)‖ = ‖vecToComplex v‖ := by
    have : vecToComplex (-v.1, -v.2) = -(vecToComplex v) := by
      apply Complex.ext <;> simp [vecToComplex]
    rw [this, norm_neg]
  simp only [unitTangent, hnorm_eq, neg_div]

private lemma unitTangent_ne_neg {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    unitTangent v ≠ unitTangent (-v.1, -v.2) := by
  intro h
  have hnorm_eq : ‖vecToComplex (-v.1, -v.2)‖ = ‖vecToComplex v‖ := by
    have : vecToComplex (-v.1, -v.2) = -(vecToComplex v) := by
      apply Complex.ext <;> simp [vecToComplex]
    rw [this, norm_neg]
  have hnorm_pos : 0 < ‖vecToComplex v‖ := by
    rw [norm_pos_iff]; intro hz
    apply hv; exact Prod.ext (by simpa [vecToComplex] using congrArg Complex.re hz)
      (by simpa [vecToComplex] using congrArg Complex.im hz)
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  simp only [unitTangent, hnorm_eq] at hf hs
  have hv1 : v.1 = 0 := by
    rw [neg_div] at hf
    have h0 : v.1 / ‖vecToComplex v‖ = 0 := by linarith
    exact (div_eq_zero_iff.mp h0).resolve_right hnorm_pos.ne'
  have hv2 : v.2 = 0 := by
    rw [neg_div] at hs
    have h0 : v.2 / ‖vecToComplex v‖ = 0 := by linarith
    exact (div_eq_zero_iff.mp h0).resolve_right hnorm_pos.ne'
  exact hv (Prod.ext hv1 hv2)

/-- Smooth double-winding limaçon `ImmersedPiecewiseC1Loop` for any `c > 1 / 2, R > 0`.
It has zero corners and a single transverse self-crossing at `(0, 0)` separating the inner loop
`e₀` (`τ ∈ [0, τ_mid]`) from the outer loop `e₁` (`τ ∈ [τ_mid, 1]`). -/
def limaconImmersedLoop (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) : ImmersedPiecewiseC1Loop :=
  let θ₀ := limaconTheta c
  let τm := limaconMid c
  let θf : ℝ → ℝ := fun τ => θ₀ + 2 * Real.pi * τ
  { pos := fun τ => limaconPos c R (θf τ)
    closed := by
      simp only [limaconPos, θf, mul_zero, add_zero, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    knots := [0, τm, 1]
    knots_ge_two := by simp
    knots_head := rfl
    knots_last := rfl
    knots_strictMono := by
      simp [τm, limaconMid_pos hc, limaconMid_lt_one hc]
    piecePos := fun _ τ => limaconPos c R (θf τ)
    piecePos_eq := fun _ _ _ => rfl
    pieceVel := fun _ τ => (2 * Real.pi * (limaconVelTheta c R (θf τ)).1,
      2 * Real.pi * (limaconVelTheta c R (θf τ)).2)
    piece_hasDeriv := fun _ τ _ => by
      have hθ : HasDerivAt θf (2 * Real.pi) τ := by
        simpa [θf] using ((hasDerivAt_id τ).const_mul (2 * Real.pi)).const_add θ₀
      obtain ⟨h1, h2⟩ := limaconPos_hasDerivAt c R (θf τ)
      exact ⟨(h1.comp τ hθ).congr_deriv (by ring), (h2.comp τ hθ).congr_deriv (by ring)⟩
    piece_contVel := fun _ => by
      have h1 : Continuous (fun τ => 2 * Real.pi * (limaconVelTheta c R (θf τ)).1) := by
        dsimp only [limaconVelTheta, θf]; fun_prop
      have h2 : Continuous (fun τ => 2 * Real.pi * (limaconVelTheta c R (θf τ)).2) := by
        dsimp only [limaconVelTheta, θf]; fun_prop
      exact (h1.prodMk h2).continuousOn
    piece_vel_ne_zero := fun _ τ _ h => by
      apply limaconVelTheta_ne_zero hc hR (θf τ)
      exact Prod.ext
        (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa using congrArg Prod.fst h))
        (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa using congrArg Prod.snd h))
    selfIntersections_subset_knots := fun {τ₁ τ₂} h₁ h₂ hneq heq => by
      have hθ1 : θf τ₁ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) :=
        ⟨by dsimp only [θf]; nlinarith [h₁.1, Real.pi_pos],
         by dsimp only [θf]; nlinarith [h₁.2, Real.pi_pos]⟩
      have hθ2 : θf τ₂ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) :=
        ⟨by dsimp only [θf]; nlinarith [h₂.1, Real.pi_pos],
         by dsimp only [θf]; nlinarith [h₂.2, Real.pi_pos]⟩
      have hθneq : θf τ₁ ≠ θf τ₂ := fun h => hneq (by dsimp only [θf] at h; nlinarith [Real.pi_pos])
      obtain ⟨hc1, hc2⟩ := limacon_self_intersections hc hR hθ1 hθ2 hθneq heq
      have hmem : ∀ τ : ℝ, (θf τ = θ₀ ∨ θf τ = 2 * Real.pi - θ₀ ∨ θf τ = θ₀ + 2 * Real.pi) →
          τ ∈ ([0, τm, 1] : List ℝ) := fun τ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases h with h | h | h
        · left; dsimp only [θf] at h; nlinarith [Real.pi_pos]
        · right; left; dsimp only [θf, τm, limaconMid] at h ⊢
          field_simp [Real.pi_pos.ne']; linarith
        · right; right; dsimp only [θf] at h; nlinarith [Real.pi_pos]
      exact ⟨hmem τ₁ hc1, hmem τ₂ hc2⟩
    no_corner_on_crossing := fun i _ => by
      have hmod1 : (1 : ℕ) % 2 = 1 := by decide
      fin_cases i
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add,
          hmod1, List.getElem_cons_zero, List.getElem_cons_succ, θf, mul_zero, add_zero, mul_one,
          limaconVelTheta, Real.cos_add_two_pi, Real.sin_add_two_pi]
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.mod_self,
          List.getElem_cons_zero, List.getElem_cons_succ]
    no_cusp := fun i => by
      have hmod1 : (1 : ℕ) % 2 = 1 := by decide
      have hv_ne : ∀ θ : ℝ, (2 * Real.pi * (limaconVelTheta c R θ).1,
          2 * Real.pi * (limaconVelTheta c R θ).2) ≠ (0, 0) := fun θ hz =>
        limaconVelTheta_ne_zero hc hR θ (Prod.ext
          (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa using congrArg Prod.fst hz))
          (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa using congrArg Prod.snd hz)))
      fin_cases i
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add,
          hmod1, List.getElem_cons_zero, List.getElem_cons_succ, θf, mul_zero, add_zero, mul_one,
          limaconVelTheta, Real.cos_add_two_pi, Real.sin_add_two_pi]
        exact unitTangent_ne_neg (hv_ne θ₀)
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.mod_self,
          List.getElem_cons_zero, List.getElem_cons_succ]
        exact unitTangent_ne_neg (hv_ne (θf τm))
    transverse_crossings := fun i j hij _ => by
      have hθ0_lo := limaconTheta_gt_pi_div_two hc
      have hθ0_hi := limaconTheta_lt_pi hc
      have hsin0 := limaconTheta_sin_pos hc
      have hcos0 := limaconTheta_cos hc
      have hr0 : 0 < 4 * Real.pi * R * c * Real.sin θ₀ := by positivity
      have h1_0 : 1 + 2 * c * Real.cos θ₀ = 0 := by rw [hcos0]; field_simp [show c ≠ 0 by linarith]; ring
      have hθm : θf τm = 2 * Real.pi - θ₀ := by
        dsimp only [θf, τm, limaconMid]; field_simp [Real.pi_pos.ne']; ring
      have h1_m : 1 + 2 * c * Real.cos (2 * Real.pi - θ₀) = 0 := by
        rw [Real.cos_two_pi_sub, hcos0]; field_simp [show c ≠ 0 by linarith]; ring
      have hvel0 : (2 * Real.pi * (limaconVelTheta c R θ₀).1,
          2 * Real.pi * (limaconVelTheta c R θ₀).2) =
          (4 * Real.pi * R * c * Real.sin θ₀ * Real.cos (θ₀ - Real.pi),
           4 * Real.pi * R * c * Real.sin θ₀ * Real.sin (θ₀ - Real.pi)) := by
        simp only [limaconVelTheta, h1_0, zero_mul, sub_zero, add_zero, Real.cos_sub_pi, Real.sin_sub_pi]
        ext <;> ring
      have hvelm : (2 * Real.pi * (limaconVelTheta c R (θf τm)).1,
          2 * Real.pi * (limaconVelTheta c R (θf τm)).2) =
          (4 * Real.pi * R * c * Real.sin θ₀ * Real.cos (-θ₀),
           4 * Real.pi * R * c * Real.sin θ₀ * Real.sin (-θ₀)) := by
        rw [hθm]
        simp only [limaconVelTheta, Real.cos_two_pi_sub, Real.sin_two_pi_sub, h1_0,
          zero_mul, sub_zero, add_zero, Real.cos_neg, Real.sin_neg]
        ext <;> ring
      have hneg_vel0 : (-(2 * Real.pi * (limaconVelTheta c R θ₀).1),
          -(2 * Real.pi * (limaconVelTheta c R θ₀).2)) =
          (4 * Real.pi * R * c * Real.sin θ₀ * Real.cos θ₀,
           4 * Real.pi * R * c * Real.sin θ₀ * Real.sin θ₀) := by
        have hf0 : 2 * Real.pi * (limaconVelTheta c R θ₀).1 =
            4 * Real.pi * R * c * Real.sin θ₀ * Real.cos (θ₀ - Real.pi) := congrArg Prod.fst hvel0
        have hs0 : 2 * Real.pi * (limaconVelTheta c R θ₀).2 =
            4 * Real.pi * R * c * Real.sin θ₀ * Real.sin (θ₀ - Real.pi) := congrArg Prod.snd hvel0
        rw [hf0, hs0, Real.cos_sub_pi, Real.sin_sub_pi]
        ext <;> ring
      have hneg_velm : (-(2 * Real.pi * (limaconVelTheta c R (θf τm)).1),
          -(2 * Real.pi * (limaconVelTheta c R (θf τm)).2)) =
          (4 * Real.pi * R * c * Real.sin θ₀ * Real.cos (Real.pi - θ₀),
           4 * Real.pi * R * c * Real.sin θ₀ * Real.sin (Real.pi - θ₀)) := by
        have hfm : 2 * Real.pi * (limaconVelTheta c R (θf τm)).1 =
            4 * Real.pi * R * c * Real.sin θ₀ * Real.cos (-θ₀) := congrArg Prod.fst hvelm
        have hsm : 2 * Real.pi * (limaconVelTheta c R (θf τm)).2 =
            4 * Real.pi * R * c * Real.sin θ₀ * Real.sin (-θ₀) := congrArg Prod.snd hvelm
        rw [hfm, hsm, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
        ext <;> ring
      have hang0 : tangentAngle (2 * Real.pi * (limaconVelTheta c R θ₀).1,
          2 * Real.pi * (limaconVelTheta c R θ₀).2) = θ₀ - Real.pi := by
        rw [hvel0]; exact tangentAngle_of_cos_sin hr0 ⟨by linarith, by linarith⟩
      have hangm : tangentAngle (2 * Real.pi * (limaconVelTheta c R (θf τm)).1,
          2 * Real.pi * (limaconVelTheta c R (θf τm)).2) = -θ₀ := by
        rw [hvelm]; exact tangentAngle_of_cos_sin hr0 ⟨by linarith, by linarith⟩
      have hang_neg0 : tangentAngle (-(2 * Real.pi * (limaconVelTheta c R θ₀).1),
          -(2 * Real.pi * (limaconVelTheta c R θ₀).2)) = θ₀ := by
        rw [hneg_vel0]; exact tangentAngle_of_cos_sin hr0 ⟨by linarith, by linarith⟩
      have hang_negm : tangentAngle (-(2 * Real.pi * (limaconVelTheta c R (θf τm)).1),
          -(2 * Real.pi * (limaconVelTheta c R (θf τm)).2)) = Real.pi - θ₀ := by
        rw [hneg_velm]; exact tangentAngle_of_cos_sin hr0 ⟨by linarith, by linarith⟩
      have hv_ne : ∀ θ : ℝ, (2 * Real.pi * (limaconVelTheta c R θ).1,
          2 * Real.pi * (limaconVelTheta c R θ).2) ≠ (0, 0) := fun θ hz =>
        limaconVelTheta_ne_zero hc hR θ (Prod.ext
          (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa using congrArg Prod.fst hz))
          (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa using congrArg Prod.snd hz)))
      have hv0_ne := hv_ne θ₀
      have hvm_ne := hv_ne (θf τm)
      have hneg0_ne : (-(2 * Real.pi * (limaconVelTheta c R θ₀).1),
          -(2 * Real.pi * (limaconVelTheta c R θ₀).2)) ≠ (0, 0) :=
        fun h => hv0_ne (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h)))
      have hnegm_ne : (-(2 * Real.pi * (limaconVelTheta c R (θf τm)).1),
          -(2 * Real.pi * (limaconVelTheta c R (θf τm)).2)) ≠ (0, 0) :=
        fun h => hvm_ne (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h)))
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, θf, mul_zero, add_zero]
        exact ⟨unitTangent_ne_of_tangentAngle_ne hv0_ne hvm_ne (by rw [hang0, hangm]; linarith),
          by rw [unitTangent_neg_eq]; exact unitTangent_ne_of_tangentAngle_ne hv0_ne hnegm_ne (by rw [hang0, hang_negm]; linarith)⟩
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, θf, mul_zero, add_zero]
        exact ⟨unitTangent_ne_of_tangentAngle_ne hvm_ne hv0_ne (by rw [hangm, hang0]; linarith),
          by rw [unitTangent_neg_eq]; exact unitTangent_ne_of_tangentAngle_ne hvm_ne hneg0_ne (by rw [hangm, hang_neg0]; linarith)⟩
      · exact absurd rfl hij }

/-! ### 3. Vertices, Edges, Tangent Angles, and Exact Geometric Rotation System `φ` -/

lemma limacon_numPieces (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    (limaconImmersedLoop c R hc hR).numPieces = 2 := rfl

def limaconEdge0 (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    (limaconImmersedLoop c R hc hR).Edge :=
  ⟨0, by rw [limacon_numPieces]; decide⟩

def limaconEdge1 (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    (limaconImmersedLoop c R hc hR).Edge :=
  ⟨1, by rw [limacon_numPieces]; decide⟩

lemma limacon_edge_cases {c R : ℝ} {hc : 1 / 2 < c} {hR : 0 < R}
    (e : (limaconImmersedLoop c R hc hR).Edge) :
    e = limaconEdge0 c R hc hR ∨ e = limaconEdge1 c R hc hR := by
  have hlt : e.1 < 2 := e.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left; exact Fin.ext (by change e.1 = 0; omega)
  · right; exact Fin.ext h1

def limaconVertex0 (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    (limaconImmersedLoop c R hc hR).Vertex :=
  (limaconImmersedLoop c R hc hR).vertexOfKnot (limaconEdge0 c R hc hR)

lemma limacon_vertex_eq (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R)
    (v : (limaconImmersedLoop c R hc hR).Vertex) : v = limaconVertex0 c R hc hR := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp v.2
  apply Subtype.ext
  rw [← hi]
  rcases limacon_edge_cases i with rfl | rfl
  · rfl
  · have hθm : limaconTheta c + 2 * Real.pi * limaconMid c = 2 * Real.pi - limaconTheta c := by
      dsimp only [limaconMid]; field_simp [Real.pi_pos.ne']; ring
    have h1_0 : 1 + 2 * c * Real.cos (limaconTheta c) = 0 := by
      rw [limaconTheta_cos hc]; field_simp [show c ≠ 0 by linarith]; ring
    have h1_m : 1 + 2 * c * Real.cos (2 * Real.pi - limaconTheta c) = 0 := by
      rw [Real.cos_two_pi_sub, limaconTheta_cos hc]; field_simp [show c ≠ 0 by linarith]; ring
    simp only [ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.vertexOfKnot,
      limaconVertex0, limaconEdge0, limaconEdge1, limaconImmersedLoop, limaconPos,
      List.getElem_cons_zero, List.getElem_cons_succ, mul_zero, add_zero, hθm,
      Real.cos_two_pi_sub, h1_0, zero_mul]

lemma limacon_dartAngles (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    let G := (limaconImmersedLoop c R hc hR).toPlaneGraph
    G.dartAngle (limaconEdge1 c R hc hR, true) = -limaconTheta c ∧
    G.dartAngle (limaconEdge0 c R hc hR, true) = limaconTheta c - Real.pi ∧
    G.dartAngle (limaconEdge0 c R hc hR, false) = Real.pi - limaconTheta c ∧
    G.dartAngle (limaconEdge1 c R hc hR, false) = limaconTheta c := by
  intro G
  have hθ0_lo := limaconTheta_gt_pi_div_two hc
  have hθ0_hi := limaconTheta_lt_pi hc
  have hsin0 := limaconTheta_sin_pos hc
  have hcos0 := limaconTheta_cos hc
  have hmid_pos := limaconMid_pos hc
  have hmid_lt1 := limaconMid_lt_one hc
  have h1_0 : 1 + 2 * c * Real.cos (limaconTheta c) = 0 := by
    rw [hcos0]; field_simp [show c ≠ 0 by linarith]; ring
  have hθm : limaconTheta c + 2 * Real.pi * limaconMid c = 2 * Real.pi - limaconTheta c := by
    dsimp only [limaconMid]; field_simp [Real.pi_pos.ne']; ring
  have h1_m : 1 + 2 * c * Real.cos (2 * Real.pi - limaconTheta c) = 0 := by
    rw [Real.cos_two_pi_sub, hcos0]; field_simp [show c ≠ 0 by linarith]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr : 0 < (1 - limaconMid c) * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) :=
      mul_pos (sub_pos.mpr hmid_lt1) (by positivity)
    have hvel : G.dartVel (limaconEdge1 c R hc hR, true) =
        ((1 - limaconMid c) * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.cos (-limaconTheta c),
         (1 - limaconMid c) * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.sin (-limaconTheta c)) := by
      simp only [G, EmbeddedPiecewiseC1Graph.dartVel, ↓reduceIte,
        ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, limaconEdge1, limaconImmersedLoop,
        List.getElem_cons_succ, List.getElem_cons_zero, zero_mul, add_zero, hθm,
        limaconVelTheta, Real.cos_two_pi_sub, Real.sin_two_pi_sub, h1_0, Real.cos_neg, Real.sin_neg]
      ext <;> ring
    rw [EmbeddedPiecewiseC1Graph.dartAngle, hvel]
    exact tangentAngle_of_cos_sin hr ⟨by linarith, by linarith⟩
  · have hr : 0 < limaconMid c * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) :=
      mul_pos hmid_pos (by positivity)
    have hvel : G.dartVel (limaconEdge0 c R hc hR, true) =
        (limaconMid c * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.cos (limaconTheta c - Real.pi),
         limaconMid c * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.sin (limaconTheta c - Real.pi)) := by
      simp only [G, EmbeddedPiecewiseC1Graph.dartVel, ↓reduceIte,
        ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, limaconEdge0, limaconImmersedLoop,
        List.getElem_cons_succ, List.getElem_cons_zero, sub_zero, zero_mul, add_zero, mul_zero,
        limaconVelTheta, h1_0, Real.cos_sub_pi, Real.sin_sub_pi]
      ext <;> ring
    rw [EmbeddedPiecewiseC1Graph.dartAngle, hvel]
    exact tangentAngle_of_cos_sin hr ⟨by linarith, by linarith⟩
  · have hr : 0 < limaconMid c * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) :=
      mul_pos hmid_pos (by positivity)
    have hvel : G.dartVel (limaconEdge0 c R hc hR, false) =
        (limaconMid c * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.cos (Real.pi - limaconTheta c),
         limaconMid c * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.sin (Real.pi - limaconTheta c)) := by
      simp only [G, EmbeddedPiecewiseC1Graph.dartVel, Bool.false_eq_true, ↓reduceIte,
        ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, limaconEdge0, limaconImmersedLoop,
        List.getElem_cons_succ, List.getElem_cons_zero, sub_zero, one_mul, zero_add, hθm,
        limaconVelTheta, Real.cos_two_pi_sub, Real.sin_two_pi_sub, h1_0,
        Real.cos_pi_sub, Real.sin_pi_sub]
      ext <;> ring
    rw [EmbeddedPiecewiseC1Graph.dartAngle, hvel]
    exact tangentAngle_of_cos_sin hr ⟨by linarith, by linarith⟩
  · have hr : 0 < (1 - limaconMid c) * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) :=
      mul_pos (sub_pos.mpr hmid_lt1) (by positivity)
    have hvel : G.dartVel (limaconEdge1 c R hc hR, false) =
        ((1 - limaconMid c) * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.cos (limaconTheta c),
         (1 - limaconMid c) * (4 * Real.pi * R * c * Real.sin (limaconTheta c)) * Real.sin (limaconTheta c)) := by
      have hsub1 : limaconMid c + 1 * (1 - limaconMid c) = 1 := by ring
      simp only [G, EmbeddedPiecewiseC1Graph.dartVel, Bool.false_eq_true, ↓reduceIte,
        ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, limaconEdge1, limaconImmersedLoop,
        List.getElem_cons_succ, List.getElem_cons_zero, hsub1, mul_one,
        limaconVelTheta, Real.cos_add_two_pi, Real.sin_add_two_pi, h1_0]
      ext <;> ring
    rw [EmbeddedPiecewiseC1Graph.dartAngle, hvel]
    exact tangentAngle_of_cos_sin hr ⟨by linarith, by linarith⟩

lemma limacon_φ_values (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    let G := (limaconImmersedLoop c R hc hR).toPlaneGraph
    G.φ (limaconEdge0 c R hc hR, true) = (limaconEdge0 c R hc hR, true) ∧
    G.φ (limaconEdge1 c R hc hR, true) = (limaconEdge0 c R hc hR, false) ∧
    G.φ (limaconEdge0 c R hc hR, false) = (limaconEdge1 c R hc hR, true) ∧
    G.φ (limaconEdge1 c R hc hR, false) = (limaconEdge1 c R hc hR, false) := by
  intro G
  let e0 := limaconEdge0 c R hc hR
  let e1 := limaconEdge1 c R hc hR
  let v0 := limaconVertex0 c R hc hR
  let L0 : List ((limaconImmersedLoop c R hc hR).Edge × Bool) :=
    [(e1, true), (e0, true), (e0, false), (e1, false)]
  obtain ⟨ha1, ha2, ha3, ha4⟩ := limacon_dartAngles c R hc hR
  have hθ0_lo := limaconTheta_gt_pi_div_two hc
  have hθ0_hi := limaconTheta_lt_pi hc
  have hL_eq : G.fiberList v0 = L0 := by
    refine list_eq_of_pairwise_lt (G.fiberList_pairwise_lt v0) ?_ fun d => ?_
    · simp [L0, G, e0, e1, ha1, ha2, ha3, ha4]
      exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by linarith [Real.pi_pos]⟩
    · rw [G.mem_fiberList_iff]
      constructor
      · intro _; rcases d with ⟨e, b⟩
        rcases limacon_edge_cases e with rfl | rfl <;> cases b <;> simp [L0, e0, e1]
      · intro _; exact limacon_vertex_eq c R hc hR _
  have hL_nd : L0.Nodup := hL_eq ▸ G.fiberList_nodup v0
  have hσccw_step : ∀ i : ℕ, (hi : i < L0.length) →
      G.σ_ccw (L0[i]'hi) = L0[(i + 1) % L0.length]'(Nat.mod_lt _ (by omega)) := fun i hi => by
    change cycleOfList (G.fiberList (G.dartVertex (L0[i]'hi))) (L0[i]'hi) = _
    rw [limacon_vertex_eq c R hc hR (G.dartVertex (L0[i]'hi)), hL_eq, cycleOfList_getElem hL_nd i hi]
  have hccw0 : G.σ_ccw (e1, true) = (e0, true) := by simpa [L0] using hσccw_step 0 (by simp [L0])
  have hccw1 : G.σ_ccw (e0, true) = (e0, false) := by simpa [L0] using hσccw_step 1 (by simp [L0])
  have hccw2 : G.σ_ccw (e0, false) = (e1, false) := by simpa [L0] using hσccw_step 2 (by simp [L0])
  have hccw3 : G.σ_ccw (e1, false) = (e1, true) := by simpa [L0] using hσccw_step 3 (by simp [L0])
  have hσ : G.σ (e0, false) = (e0, true) ∧ G.σ (e1, false) = (e0, false) ∧
      G.σ (e0, true) = (e1, true) ∧ G.σ (e1, true) = (e1, false) :=
    ⟨Equiv.Perm.inv_eq_iff_eq.mpr hccw1.symm, Equiv.Perm.inv_eq_iff_eq.mpr hccw2.symm,
     Equiv.Perm.inv_eq_iff_eq.mpr hccw0.symm, Equiv.Perm.inv_eq_iff_eq.mpr hccw3.symm⟩
  exact ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
