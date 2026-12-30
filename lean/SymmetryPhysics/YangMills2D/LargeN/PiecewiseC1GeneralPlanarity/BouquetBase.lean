/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.StarShapedLoop

/-!
# Shared Polar-Petal Arcs and Disjoint Sector Enclosures for `m`-Petal Bouquets

Provides the reusable analytic and topological building blocks shared by both the general
`m`-petal transverse polar bouquet (`BouquetGraph.lean`, all `m ≥ 1`) and the corner-free odd
`m`-petal immersed rose loop (`OddRoseLoop.lean`, all odd `m = 2k + 1 ≥ 1`):

1. **Disjoint Sector Geometry (`bouquetCenter`, `bouquetHalfWidth`, `bouquetStart`, `bouquetEnd`):**
   places `m` sectors `[a_j, b_j]` strictly inside `(-π, π)` with `a_0 < b_0 < a_1 < b_1 < ... < b_{m-1}`
   so that every outgoing tangent angle at `(0, 0)` lies in `(-π, π)` with zero branch-cut wrap-around.
2. **Regular `C¹` Polar Petal Arc (`petalArc m hm j A hA`):**
   `s ↦ c * sin(π s) * (cos(a_j + s π / m), sin(a_j + s π / m))` with `c = √(4 m A / π)` has
   nonvanishing velocity on `[0, 1]`, injective interior `(0, 1)`, outgoing tangent angles `a_j` and
   `b_j`, and exact Green's-theorem line integral `arcGreenIntegral = A`.
3. **Open Polar Sector `polarSector a b ρ` and `petalRegion m hm j A hA`:**
   proves `IsOpen`, exact `frontier = petalArc([0, 1])`, exact 2D Lebesgue measure
   `volume (petalRegion m hm j A hA) = ENNReal.ofReal A`, and pairwise disjointness for `j₁ ≠ j₂`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Disjoint Sector Angles Strictly Inside `(-π, π)` -/

/-- Center angle `θ_j = -π + (2j + 1) π / m` of petal `j : Fin m`. -/
def bouquetCenter (m : ℕ) (j : Fin m) : ℝ :=
  -Real.pi + (2 * (j.1 : ℝ) + 1) * Real.pi / (m : ℝ)

/-- Half-angular width `δ_m = π / (2m)` of each petal in an `m`-petal bouquet. -/
def bouquetHalfWidth (m : ℕ) : ℝ :=
  Real.pi / (2 * (m : ℝ))

/-- Lower boundary ray `a_j = θ_j - δ_m = -π + (4j + 1) π / (2m)` of petal `j`. -/
def bouquetStart (m : ℕ) (j : Fin m) : ℝ :=
  bouquetCenter m j - bouquetHalfWidth m

/-- Upper boundary ray `b_j = θ_j + δ_m = -π + (4j + 3) π / (2m)` of petal `j`. -/
def bouquetEnd (m : ℕ) (j : Fin m) : ℝ :=
  bouquetCenter m j + bouquetHalfWidth m

lemma bouquetHalfWidth_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bouquetHalfWidth m := by
  unfold bouquetHalfWidth; positivity

lemma bouquetHalfWidth_lt_pi {m : ℕ} (hm : 1 ≤ m) : bouquetHalfWidth m < Real.pi := by
  unfold bouquetHalfWidth
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

lemma bouquetStart_eq (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
    bouquetStart m j = -Real.pi + (4 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by
  unfold bouquetStart bouquetCenter bouquetHalfWidth
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  field_simp [hm_ne]; ring

lemma bouquetEnd_eq (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
    bouquetEnd m j = -Real.pi + (4 * (j.1 : ℝ) + 3) * Real.pi / (2 * (m : ℝ)) := by
  unfold bouquetEnd bouquetCenter bouquetHalfWidth
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  field_simp [hm_ne]; ring

lemma bouquetEnd_sub_start (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
    bouquetEnd m j - bouquetStart m j = Real.pi / (m : ℝ) := by
  unfold bouquetEnd bouquetStart bouquetHalfWidth
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  field_simp [hm_ne]; ring

lemma neg_pi_lt_bouquetStart {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    -Real.pi < bouquetStart m j := by
  rw [bouquetStart_eq m hm j]
  have : 0 < (4 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by positivity
  linarith

lemma bouquetStart_lt_bouquetEnd {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    bouquetStart m j < bouquetEnd m j := by
  unfold bouquetStart bouquetEnd; linarith [bouquetHalfWidth_pos hm]

lemma bouquetEnd_lt_pi {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    bouquetEnd m j < Real.pi := by
  rw [bouquetEnd_eq m hm j]
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
  have hlt : (4 * (j.1 : ℝ) + 3) * Real.pi / (2 * (m : ℝ)) < 2 * Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  linarith

lemma bouquetEnd_lt_bouquetStart_of_lt {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : Fin m} (h : j₁ < j₂) :
    bouquetEnd m j₁ < bouquetStart m j₂ := by
  rw [bouquetEnd_eq m hm j₁, bouquetStart_eq m hm j₂]
  have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have hden : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hnum : (4 * (j₁.1 : ℝ) + 3) * Real.pi < (4 * (j₂.1 : ℝ) + 1) * Real.pi := by
    nlinarith [Real.pi_pos]
  linarith [div_lt_div_of_pos_right hnum hden]

/-! ### 2. Regular `C¹` Polar Petal Arc of Arbitrary Area `A > 0` -/

/-- Radial amplitude `c = √(4 m A / π)` giving a sine-petal of exact enclosed area `A > 0`. -/
def petalAmp (m : ℕ) (A : ℝ) : ℝ :=
  Real.sqrt (4 * (m : ℝ) * A / Real.pi)

lemma petalAmp_pos {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 < A) : 0 < petalAmp m A :=
  Real.sqrt_pos.mpr (by positivity)

lemma petalAmp_sq {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 < A) :
    petalAmp m A ^ 2 = 4 * (m : ℝ) * A / Real.pi :=
  Real.sq_sqrt (by positivity)

lemma polar_pair_eq_of_Ioo {r₁ φ₁ r₂ φ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hφ₁ : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ₂ : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (heq : (r₁ * Real.cos φ₁, r₁ * Real.sin φ₁) = (r₂ * Real.cos φ₂, r₂ * Real.sin φ₂)) :
    r₁ = r₂ ∧ φ₁ = φ₂ := by
  have ht1 : (r₁, φ₁) ∈ polarCoord.target := ⟨hr₁, hφ₁⟩
  have ht2 : (r₂, φ₂) ∈ polarCoord.target := ⟨hr₂, hφ₂⟩
  have h := congrArg polarCoord heq
  change polarCoord (polarCoord.symm (r₁, φ₁)) = polarCoord (polarCoord.symm (r₂, φ₂)) at h
  rw [polarCoord.right_inv ht1, polarCoord.right_inv ht2] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Regular `C¹` petal arc in sector `[a_j, b_j]` starting and ending at `(0, 0)`,
enclosing exact area `A > 0`. -/
def petalArc (m : ℕ) (hm : 1 ≤ m) (j : Fin m) (A : ℝ) (hA : 0 < A) : PiecewiseC1Arc :=
  let c := petalAmp m A
  let a := bouquetStart m j
  let ω := Real.pi / (m : ℝ)
  { pos := fun s =>
      (c * Real.sin (Real.pi * s) * Real.cos (a + ω * s),
       c * Real.sin (Real.pi * s) * Real.sin (a + ω * s))
    vel := fun s =>
      (c * Real.pi * Real.cos (Real.pi * s) * Real.cos (a + ω * s) -
        c * ω * Real.sin (Real.pi * s) * Real.sin (a + ω * s),
       c * Real.pi * Real.cos (Real.pi * s) * Real.sin (a + ω * s) +
        c * ω * Real.sin (Real.pi * s) * Real.cos (a + ω * s))
    hasDeriv := fun s _ => by
      have hp : HasDerivAt (fun u => Real.pi * u) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      have ha : HasDerivAt (fun u => a + ω * u) ω s := by
        simpa using ((hasDerivAt_id s).const_mul ω).const_add a
      have hr : HasDerivAt (fun u => c * Real.sin (Real.pi * u))
          (c * Real.pi * Real.cos (Real.pi * s)) s :=
        (((Real.hasDerivAt_sin (Real.pi * s)).comp s hp).const_mul c).congr_deriv (by ring)
      have hc : HasDerivAt (fun u => Real.cos (a + ω * u)) (-Real.sin (a + ω * s) * ω) s := ha.cos
      have hs : HasDerivAt (fun u => Real.sin (a + ω * u)) (Real.cos (a + ω * s) * ω) s := ha.sin
      exact ⟨(hr.mul hc).congr_deriv (by ring), (hr.mul hs).congr_deriv (by ring)⟩
    cont_vel := by fun_prop
    vel_ne_zero := fun s _ h => by
      have hc : 0 < c := petalAmp_pos hm hA
      have hω : 0 < ω := by positivity
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      have hsq : (c * Real.pi * Real.cos (Real.pi * s)) ^ 2 +
          (c * ω * Real.sin (Real.pi * s)) ^ 2 = 0 := by
        linear_combination
          (c * Real.pi * Real.cos (Real.pi * s) * Real.cos (a + ω * s) -
            c * ω * Real.sin (Real.pi * s) * Real.sin (a + ω * s)) * h1 +
          (c * Real.pi * Real.cos (Real.pi * s) * Real.sin (a + ω * s) +
            c * ω * Real.sin (Real.pi * s) * Real.cos (a + ω * s)) * h2 -
          ((c * Real.pi * Real.cos (Real.pi * s)) ^ 2 + (c * ω * Real.sin (Real.pi * s)) ^ 2) *
            Real.sin_sq_add_cos_sq (a + ω * s)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hω_le : ω ≤ Real.pi := div_le_self Real.pi_pos.le hm1
      have hmin_pos : 0 < (c * ω) ^ 2 := by positivity
      have hsq_le : (c * ω) ^ 2 ≤ (c * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (mul_pos hc hω).le (mul_le_mul_of_nonneg_left hω_le hc.le) 2
      have hge : (c * ω) ^ 2 * ((Real.cos (Real.pi * s)) ^ 2 + (Real.sin (Real.pi * s)) ^ 2) ≤
          (c * Real.pi * Real.cos (Real.pi * s)) ^ 2 + (c * ω * Real.sin (Real.pi * s)) ^ 2 := by
        have h1 : (c * ω) ^ 2 * (Real.cos (Real.pi * s)) ^ 2 ≤
            (c * Real.pi) ^ 2 * (Real.cos (Real.pi * s)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        nlinarith
      rw [Real.cos_sq_add_sin_sq, mul_one] at hge
      linarith
    injOn_Ioo := fun s₁ hs₁ s₂ hs₂ heq => by
      have hc : 0 < c := petalAmp_pos hm hA
      have hω : 0 < ω := by positivity
      have hr₁ : 0 < c * Real.sin (Real.pi * s₁) :=
        mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs₁.1, Real.pi_pos])
          (by nlinarith [hs₁.2, Real.pi_pos]))
      have hr₂ : 0 < c * Real.sin (Real.pi * s₂) :=
        mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs₂.1, Real.pi_pos])
          (by nlinarith [hs₂.2, Real.pi_pos]))
      have hab : a + ω = bouquetEnd m j := by
        dsimp only [a, ω]; linarith [bouquetEnd_sub_start m hm j]
      have hφ₁ : a + ω * s₁ ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [neg_pi_lt_bouquetStart hm j, mul_pos hω hs₁.1],
         by nlinarith [bouquetEnd_lt_pi hm j, hs₁.2]⟩
      have hφ₂ : a + ω * s₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [neg_pi_lt_bouquetStart hm j, mul_pos hω hs₂.1],
         by nlinarith [bouquetEnd_lt_pi hm j, hs₂.2]⟩
      have hφ_eq := (polar_pair_eq_of_Ioo hr₁ hr₂ hφ₁ hφ₂ heq).2
      exact mul_left_cancel₀ hω.ne' (add_left_cancel hφ_eq) }

lemma petalArc_pos_zero {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    (petalArc m hm j A hA).pos 0 = (0, 0) := by
  simp [petalArc]

lemma petalArc_pos_one {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    (petalArc m hm j A hA).pos 1 = (0, 0) := by
  simp [petalArc, Real.sin_pi]

lemma petalArc_angle_zero {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    tangentAngle ((petalArc m hm j A hA).vel 0) = bouquetStart m j := by
  have hc : 0 < petalAmp m A * Real.pi := mul_pos (petalAmp_pos hm hA) Real.pi_pos
  have hvel : (petalArc m hm j A hA).vel 0 =
      (petalAmp m A * Real.pi * Real.cos (bouquetStart m j),
       petalAmp m A * Real.pi * Real.sin (bouquetStart m j)) := by
    simp [petalArc]
  rw [hvel, tangentAngle, vecToComplex_polar, Complex.arg_real_mul _ hc]
  exact Complex.arg_cos_add_sin_mul_I
    ⟨neg_pi_lt_bouquetStart hm j, (bouquetStart_lt_bouquetEnd hm j).le.trans (bouquetEnd_lt_pi hm j).le⟩

lemma petalArc_angle_one_neg {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    tangentAngle (-((petalArc m hm j A hA).vel 1).1, -((petalArc m hm j A hA).vel 1).2) =
      bouquetEnd m j := by
  have hc : 0 < petalAmp m A * Real.pi := mul_pos (petalAmp_pos hm hA) Real.pi_pos
  have hab : bouquetStart m j + Real.pi / (m : ℝ) * 1 = bouquetEnd m j := by
    linarith [bouquetEnd_sub_start m hm j]
  have hvel : (-((petalArc m hm j A hA).vel 1).1, -((petalArc m hm j A hA).vel 1).2) =
      (petalAmp m A * Real.pi * Real.cos (bouquetEnd m j),
       petalAmp m A * Real.pi * Real.sin (bouquetEnd m j)) := by
    simp only [petalArc, mul_one, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul, sub_zero, add_zero,
      mul_neg]
    rw [show bouquetStart m j + Real.pi / (m : ℝ) = bouquetEnd m j by linarith [bouquetEnd_sub_start m hm j]]
    exact Prod.ext (by ring) (by ring)
  rw [hvel, tangentAngle, vecToComplex_polar, Complex.arg_real_mul _ hc]
  exact Complex.arg_cos_add_sin_mul_I
    ⟨(neg_pi_lt_bouquetStart hm j).trans (bouquetStart_lt_bouquetEnd hm j), (bouquetEnd_lt_pi hm j).le⟩

lemma petalArc_interior_polar {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let r := petalAmp m A * Real.sin (Real.pi * s)
    let φ := bouquetStart m j + (Real.pi / (m : ℝ)) * s
    0 < r ∧ φ ∈ Set.Ioo (bouquetStart m j) (bouquetEnd m j) ∧
    (petalArc m hm j A hA).pos s = (r * Real.cos φ, r * Real.sin φ) := by
  have hω : 0 < Real.pi / (m : ℝ) := by positivity
  refine ⟨mul_pos (petalAmp_pos hm hA) (Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [hs.1, Real.pi_pos]) (by nlinarith [hs.2, Real.pi_pos])),
    ⟨by nlinarith [hs.1], by nlinarith [hs.2, bouquetEnd_sub_start m hm j]⟩, rfl⟩

lemma petalArc_interiors_disjoint {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) :
    (petalArc m hm j₁ A₁ hA₁).pos s₁ ≠ (petalArc m hm j₂ A₂ hA₂).pos s₂ := by
  intro heq
  obtain ⟨hr₁, hφ₁, hp₁⟩ := petalArc_interior_polar hm j₁ hA₁ hs₁
  obtain ⟨hr₂, hφ₂, hp₂⟩ := petalArc_interior_polar hm j₂ hA₂ hs₂
  rw [hp₁, hp₂] at heq
  have hφ_eq := (polar_pair_eq_of_Ioo hr₁ hr₂
    ⟨(neg_pi_lt_bouquetStart hm j₁).trans hφ₁.1, hφ₁.2.trans (bouquetEnd_lt_pi hm j₁)⟩
    ⟨(neg_pi_lt_bouquetStart hm j₂).trans hφ₂.1, hφ₂.2.trans (bouquetEnd_lt_pi hm j₂)⟩ heq).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hφ₁.2, hφ₂.1, bouquetEnd_lt_bouquetStart_of_lt hm hlt]
  · linarith [hφ₂.2, hφ₁.1, bouquetEnd_lt_bouquetStart_of_lt hm hgt]

lemma arcGreenIntegral_petalArc {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    arcGreenIntegral (petalArc m hm j A hA) = A := by
  unfold arcGreenIntegral
  have hrew : ∀ s : ℝ,
      ((petalArc m hm j A hA).pos s).1 * ((petalArc m hm j A hA).vel s).2 -
      ((petalArc m hm j A hA).pos s).2 * ((petalArc m hm j A hA).vel s).1 =
      (petalAmp m A ^ 2 * (Real.pi / (m : ℝ))) * (Real.sin (Real.pi * s)) ^ 2 := fun s => by
    simp only [petalArc]
    linear_combination (petalAmp m A ^ 2 * (Real.pi / (m : ℝ)) * Real.sin (Real.pi * s) ^ 2) *
      Real.sin_sq_add_cos_sq (bouquetStart m j + Real.pi / (m : ℝ) * s)
  rw [intervalIntegral.integral_congr fun s _ => hrew s, intervalIntegral.integral_const_mul]
  have hint : ∫ s in (0 : ℝ)..1, (Real.sin (Real.pi * s)) ^ 2 = 1 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s / 2 - Real.sin (2 * Real.pi * s) / (4 * Real.pi))
      (f' := fun s => (Real.sin (Real.pi * s)) ^ 2) (a := 0) (b := 1)
      (fun s _ => by
        have d1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
        have h2p : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
        have d2 : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x) / (4 * Real.pi))
            (Real.cos (2 * Real.pi * s) / 2) s :=
          (((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h2p).div_const (4 * Real.pi)).congr_deriv
            (by field_simp [Real.pi_pos.ne']; ring)
        refine (d1.sub d2).congr_deriv ?_
        rw [show 2 * Real.pi * s = 2 * (Real.pi * s) by ring, Real.cos_two_mul']
        linear_combination -(1 / 2 : ℝ) * Real.sin_sq_add_cos_sq (Real.pi * s))
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id) |>.pow 2).intervalIntegrable _ _)
    rw [hftc]; simp [Real.sin_two_pi]
  rw [hint, petalAmp_sq hm hA]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  field_simp [Real.pi_pos.ne', hm_ne]; ring

/-! ### 3. Open Polar Petal Region, Exact Frontier, Exact 2D Lebesgue Measure, and Disjointness -/

/-- Counterclockwise rotation by angle `θ` as a homeomorphism `ℝ² ≃ₜ ℝ²`. -/
def rotVecHomeomorph (θ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := PiecewiseC1Arc.rotVec θ
  invFun := PiecewiseC1Arc.rotVec (-θ)
  left_inv p := by
    simp only [PiecewiseC1Arc.rotVec, Real.cos_neg, Real.sin_neg]
    refine Prod.ext ?_ ?_
    · linear_combination p.1 * Real.sin_sq_add_cos_sq θ
    · linear_combination p.2 * Real.sin_sq_add_cos_sq θ
  right_inv p := by
    simp only [PiecewiseC1Arc.rotVec, Real.cos_neg, Real.sin_neg]
    refine Prod.ext ?_ ?_
    · linear_combination p.1 * Real.sin_sq_add_cos_sq θ
    · linear_combination p.2 * Real.sin_sq_add_cos_sq θ
  continuous_toFun := by unfold PiecewiseC1Arc.rotVec; fun_prop
  continuous_invFun := by unfold PiecewiseC1Arc.rotVec; fun_prop

/-- Open polar petal region `Ω_j` for petal `j : Fin m` of area `A > 0` in sector `(a_j, b_j)`. -/
def petalRegion (m : ℕ) (j : Fin m) (A : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p ∈ polarCoord.source ∧
    bouquetStart m j < (polarCoord p).2 ∧ (polarCoord p).2 < bouquetEnd m j ∧
    (polarCoord p).1 < petalAmp m A * Real.cos ((m : ℝ) * ((polarCoord p).2 - bouquetCenter m j)) }

private lemma rotVec_polar (θ r ψ : ℝ) :
    PiecewiseC1Arc.rotVec θ (r * Real.cos ψ, r * Real.sin ψ) =
      (r * Real.cos (θ + ψ), r * Real.sin (θ + ψ)) := by
  simp only [PiecewiseC1Arc.rotVec, Real.cos_add, Real.sin_add]
  exact Prod.ext (by ring) (by ring)

lemma petalRegion_eq_rotVec_image {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (A : ℝ) :
    petalRegion m j A =
      rotVecHomeomorph (bouquetCenter m j) ''
        polarRegion (bouquetHalfWidth m) (fun ψ => petalAmp m A * Real.cos ((m : ℝ) * ψ)) := by
  ext p
  simp only [Set.mem_image]
  constructor
  · rintro ⟨hsrc, hlo, hhi, hrad⟩
    have htgt := polarCoord.map_source hsrc
    have hinv := polarCoord.left_inv hsrc
    set r := (polarCoord p).1
    set φ := (polarCoord p).2
    refine ⟨(r * Real.cos (φ - bouquetCenter m j), r * Real.sin (φ - bouquetCenter m j)), ?_, ?_⟩
    · rw [mem_polarRegion_iff (bouquetHalfWidth_lt_pi hm)]
      exact ⟨r, φ - bouquetCenter m j, htgt.1, by unfold bouquetStart at hlo; linarith,
        by unfold bouquetEnd at hhi; linarith, hrad, rfl⟩
    · change PiecewiseC1Arc.rotVec (bouquetCenter m j) _ = p
      rw [rotVec_polar, add_sub_cancel]
      exact hinv
  · rintro ⟨q, hq, rfl⟩
    rcases (mem_polarRegion_iff (bouquetHalfWidth_lt_pi hm) q).mp hq with
      ⟨r, ψ, hr, hlo, hhi, hrad, rfl⟩
    change (PiecewiseC1Arc.rotVec (bouquetCenter m j) (r * Real.cos ψ, r * Real.sin ψ)) ∈
      petalRegion m j A
    rw [rotVec_polar]
    have hφ_lo : bouquetStart m j < bouquetCenter m j + ψ := by unfold bouquetStart; linarith
    have hφ_hi : bouquetCenter m j + ψ < bouquetEnd m j := by unfold bouquetEnd; linarith
    have htgt : (r, bouquetCenter m j + ψ) ∈ polarCoord.target :=
      ⟨hr, (neg_pi_lt_bouquetStart hm j).trans hφ_lo, hφ_hi.trans (bouquetEnd_lt_pi hm j)⟩
    have hright := polarCoord.right_inv htgt
    refine ⟨polarCoord.map_target htgt, ?_, ?_, ?_⟩
    · change bouquetStart m j < (polarCoord (polarCoord.symm (r, bouquetCenter m j + ψ))).2
      rw [hright]; exact hφ_lo
    · change (polarCoord (polarCoord.symm (r, bouquetCenter m j + ψ))).2 < bouquetEnd m j
      rw [hright]; exact hφ_hi
    · change (polarCoord (polarCoord.symm (r, bouquetCenter m j + ψ))).1 <
        petalAmp m A * Real.cos ((m : ℝ) *
          ((polarCoord (polarCoord.symm (r, bouquetCenter m j + ψ))).2 - bouquetCenter m j))
      rw [hright, add_sub_cancel_left]; exact hrad

lemma isOpen_petalRegion {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (A : ℝ) :
    IsOpen (petalRegion m j A) := by
  rw [petalRegion_eq_rotVec_image hm j A]
  exact (rotVecHomeomorph (bouquetCenter m j)).isOpen_image.mpr (isOpen_polarRegion (by fun_prop))

lemma frontier_petalRegion {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    frontier (petalRegion m j A) =
      { p : ℝ × ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, (petalArc m hm j A hA).pos s = p } := by
  rw [petalRegion_eq_rotVec_image hm j A, ← (rotVecHomeomorph (bouquetCenter m j)).image_frontier]
  have hcos_neg : petalAmp m A * Real.cos ((m : ℝ) * -bouquetHalfWidth m) = 0 := by
    unfold bouquetHalfWidth
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [show (m : ℝ) * -(Real.pi / (2 * (m : ℝ))) = -(Real.pi / 2) by field_simp [hm_ne],
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hcos_pos_end : petalAmp m A * Real.cos ((m : ℝ) * bouquetHalfWidth m) = 0 := by
    unfold bouquetHalfWidth
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [show (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 by field_simp [hm_ne],
      Real.cos_pi_div_two, mul_zero]
  have hcos_pos : ∀ ψ ∈ Set.Ioo (-bouquetHalfWidth m) (bouquetHalfWidth m),
      0 < petalAmp m A * Real.cos ((m : ℝ) * ψ) := fun ψ hψ => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h1 : -(Real.pi / 2) < (m : ℝ) * ψ := by
      have := mul_lt_mul_of_pos_left hψ.1 hm_pos
      rwa [show (m : ℝ) * -bouquetHalfWidth m = -(Real.pi / 2) by
        unfold bouquetHalfWidth; field_simp [hm_ne]] at this
    have h2 : (m : ℝ) * ψ < Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left hψ.2 hm_pos
      rwa [show (m : ℝ) * bouquetHalfWidth m = Real.pi / 2 by
        unfold bouquetHalfWidth; field_simp [hm_ne]] at this
    exact mul_pos (petalAmp_pos hm hA) (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
  rw [frontier_polarRegion (bouquetHalfWidth_pos hm) (bouquetHalfWidth_lt_pi hm)
    (by fun_prop) hcos_neg hcos_pos_end hcos_pos]
  ext p
  simp only [Set.mem_image, polarCurve, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    let s := (ψ + bouquetHalfWidth m) / (Real.pi / (m : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h2δ : 2 * bouquetHalfWidth m = Real.pi / (m : ℝ) := by
      unfold bouquetHalfWidth; field_simp [hm_ne]
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [s]
      exact ⟨div_nonneg (by linarith [hψ.1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [hψ.2, h2δ])⟩
    refine ⟨s, hs_mem, ?_⟩
    change (petalArc m hm j A hA).pos s = PiecewiseC1Arc.rotVec (bouquetCenter m j) _
    rw [rotVec_polar]
    have hφ : bouquetStart m j + Real.pi / (m : ℝ) * s = bouquetCenter m j + ψ := by
      dsimp only [s, bouquetStart]
      rw [mul_div_cancel₀ _ (by positivity)]
      ring
    have hsin : Real.sin (Real.pi * s) = Real.cos ((m : ℝ) * ψ) := by
      have harg : Real.pi * s = (m : ℝ) * ψ + Real.pi / 2 := by
        dsimp only [s, bouquetHalfWidth]; field_simp [hm_ne, Real.pi_pos.ne']
      rw [harg, Real.sin_add_pi_div_two]
    simp only [petalArc, hφ, hsin]
  · rintro ⟨s, hs, rfl⟩
    let ψ := (s - 1 / 2) * (Real.pi / (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hψ_mem : ψ ∈ Set.Icc (-bouquetHalfWidth m) (bouquetHalfWidth m) := by
      have h2δ : bouquetHalfWidth m = (1 / 2 : ℝ) * (Real.pi / (m : ℝ)) := by
        unfold bouquetHalfWidth; field_simp [hm_ne]
      exact ⟨by dsimp only [ψ]; rw [h2δ]; nlinarith [hs.1, show (0 : ℝ) < Real.pi / (m : ℝ) by positivity],
        by dsimp only [ψ]; rw [h2δ]; nlinarith [hs.2, show (0 : ℝ) < Real.pi / (m : ℝ) by positivity]⟩
    refine ⟨(petalAmp m A * Real.cos ((m : ℝ) * ψ) * Real.cos ψ,
        petalAmp m A * Real.cos ((m : ℝ) * ψ) * Real.sin ψ), ⟨ψ, hψ_mem, rfl⟩, ?_⟩
    change PiecewiseC1Arc.rotVec (bouquetCenter m j) _ = (petalArc m hm j A hA).pos s
    rw [rotVec_polar]
    have hφ : bouquetCenter m j + ψ = bouquetStart m j + Real.pi / (m : ℝ) * s := by
      dsimp only [ψ, bouquetStart, bouquetHalfWidth]; field_simp [hm_ne]; ring
    have hcos : Real.cos ((m : ℝ) * ψ) = Real.sin (Real.pi * s) := by
      have harg : (m : ℝ) * ψ = Real.pi * s - Real.pi / 2 := by
        dsimp only [ψ]; field_simp [hm_ne]
      rw [harg, Real.cos_sub_pi_div_two]
    simp only [petalArc, hφ, hcos]

lemma volume_petalRegion {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {A : ℝ} (hA : 0 < A) :
    volume (petalRegion m j A) = ENNReal.ofReal A := by
  let S := petalRegion m j A
  let ρ : ℝ → ℝ := fun φ => petalAmp m A * Real.cos ((m : ℝ) * (φ - bouquetCenter m j))
  have hmeas : MeasurableSet S := (isOpen_petalRegion hm j A).measurableSet
  rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm]
  let B : Set (ℝ × ℝ) :=
    { q : ℝ × ℝ | 0 < q.1 ∧ bouquetStart m j < q.2 ∧ q.2 < bouquetEnd m j ∧ q.1 < ρ q.2 }
  have hB_eq : B = (polarCoord.symm ⁻¹' S) ∩ polarCoord.target := by
    ext ⟨r, φ⟩
    constructor
    · rintro ⟨hr, hlo, hhi, hlt⟩
      have htgt : (r, φ) ∈ polarCoord.target :=
        ⟨hr, (neg_pi_lt_bouquetStart hm j).trans hlo, hhi.trans (bouquetEnd_lt_pi hm j)⟩
      have hright := polarCoord.right_inv htgt
      refine ⟨⟨polarCoord.map_target htgt, ?_, ?_, ?_⟩, htgt⟩
      · rw [hright]; exact hlo
      · rw [hright]; exact hhi
      · change (polarCoord (polarCoord.symm (r, φ))).1 < ρ (polarCoord (polarCoord.symm (r, φ))).2
        rw [hright]; exact hlt
    · rintro ⟨hmS, htgt⟩
      have hright := polarCoord.right_inv htgt
      have h2 := hmS.2
      rw [hright] at h2
      exact ⟨htgt.1, h2.1, h2.2.1, h2.2.2⟩
  have hB_meas : MeasurableSet B :=
    hB_eq ▸ (continuous_polarCoord_symm.measurable hmeas).inter polarCoord.open_target.measurableSet
  have hind : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S.indicator 1 (polarCoord.symm q) =
        B.indicator (fun q => ENNReal.ofReal q.1) q := fun q htgt => by
    have hiff : polarCoord.symm q ∈ S ↔ q ∈ B := by
      rw [hB_eq]; exact ⟨fun h => ⟨h, htgt⟩, fun h => h.1⟩
    by_cases hB : q ∈ B
    · rw [Set.indicator_of_mem (hiff.mpr hB), Set.indicator_of_mem hB]; simp
    · rw [Set.indicator_of_notMem (mt hiff.mp hB), Set.indicator_of_notMem hB]; simp
  have hsub : B ⊆ polarCoord.target := hB_eq ▸ Set.inter_subset_right
  have hcongr : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • S.indicator 1 (polarCoord.symm q) =
      ∫⁻ q : ℝ × ℝ, B.indicator (fun q => ENNReal.ofReal q.1) q := by
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
      setLIntegral_indicator hB_meas, Set.inter_eq_left.mpr hsub, ← lintegral_indicator hB_meas]
  rw [hcongr, Measure.volume_eq_prod,
    lintegral_prod_symm (f := B.indicator (fun q => ENNReal.ofReal q.1))
      ((ENNReal.continuous_ofReal.comp continuous_fst).measurable.indicator hB_meas).aemeasurable]
  have hρ_nn : ∀ φ ∈ Set.Ioo (bouquetStart m j) (bouquetEnd m j), 0 ≤ ρ φ := fun φ hφ => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hlo : -(Real.pi / 2) ≤ (m : ℝ) * (φ - bouquetCenter m j) := by
      have h1 : -bouquetHalfWidth m ≤ φ - bouquetCenter m j := by unfold bouquetStart at hφ; linarith [hφ.1]
      have := mul_le_mul_of_nonneg_left h1 hm_pos.le
      rwa [show (m : ℝ) * -bouquetHalfWidth m = -(Real.pi / 2) by
        unfold bouquetHalfWidth; field_simp [hm_ne]] at this
    have hhi : (m : ℝ) * (φ - bouquetCenter m j) ≤ Real.pi / 2 := by
      have h1 : φ - bouquetCenter m j ≤ bouquetHalfWidth m := by unfold bouquetEnd at hφ; linarith [hφ.2]
      have := mul_le_mul_of_nonneg_left h1 hm_pos.le
      rwa [show (m : ℝ) * bouquetHalfWidth m = Real.pi / 2 by
        unfold bouquetHalfWidth; field_simp [hm_ne]] at this
    exact mul_nonneg (petalAmp_pos hm hA).le (Real.cos_nonneg_of_mem_Icc ⟨hlo, hhi⟩)
  have hinner : ∀ φ : ℝ,
      ∫⁻ r : ℝ, B.indicator (fun q => ENNReal.ofReal q.1) (r, φ) =
        Set.indicator (Set.Ioo (bouquetStart m j) (bouquetEnd m j))
          (fun φ => ENNReal.ofReal ((1 / 2 : ℝ) * (ρ φ) ^ 2)) φ := by
    intro φ
    by_cases hφ : φ ∈ Set.Ioo (bouquetStart m j) (bouquetEnd m j)
    · rw [Set.indicator_of_mem hφ]
      have hslice : (fun r : ℝ => B.indicator (fun q => ENNReal.ofReal q.1) (r, φ)) =
          Set.indicator (Set.Ioo (0 : ℝ) (ρ φ)) (fun r => ENNReal.ofReal r) := by
        funext r
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) (ρ φ)
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (r, φ) ∈ B from ⟨hr.1, hφ.1, hφ.2, hr.2⟩)]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun h => hr ⟨h.1, h.2.2.2⟩)]
      rw [hslice, lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint : IntegrableOn (fun r : ℝ => r) (Set.Ioc 0 (ρ φ)) volume :=
        continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 (ρ φ))), 0 ≤ r := by
        rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall fun r hr => hr.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le (hρ_nn φ hφ)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ => (1 / 2 : ℝ) * r ^ 2) (f' := fun r => r) (a := 0) (b := ρ φ)
        (fun r _ => (((hasDerivAt_id r).pow 2).const_mul (1 / 2)).congr_deriv (by simp only [id]; ring))
        (continuous_id.intervalIntegrable _ _)
      rw [hftc]; congr 1; ring
    · rw [Set.indicator_of_notMem hφ]
      have hzero : (fun r : ℝ => B.indicator (fun q => ENNReal.ofReal q.1) (r, φ)) = fun _ => (0 : ENNReal) :=
        funext fun r => Set.indicator_of_notMem (f := fun q : ℝ × ℝ => ENNReal.ofReal q.1)
          (fun h => hφ ⟨h.2.1, h.2.2.1⟩)
      rw [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint2 : IntegrableOn (fun φ => (1 / 2 : ℝ) * (ρ φ) ^ 2)
      (Set.Ioc (bouquetStart m j) (bouquetEnd m j)) volume :=
    ((by fun_prop : Continuous (fun φ => (1 / 2 : ℝ) * (ρ φ) ^ 2)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hnn2 : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (bouquetStart m j) (bouquetEnd m j))),
      0 ≤ (1 / 2 : ℝ) * (ρ φ) ^ 2 := Eventually.of_forall fun φ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2,
    ← intervalIntegral.integral_of_le (bouquetStart_lt_bouquetEnd hm j).le,
    intervalIntegral.integral_const_mul]
  congr 1
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun φ : ℝ => petalAmp m A ^ 2 *
      ((φ - bouquetCenter m j) / 2 + Real.sin (2 * (m : ℝ) * (φ - bouquetCenter m j)) / (4 * (m : ℝ))))
    (f' := fun φ => (ρ φ) ^ 2) (a := bouquetStart m j) (b := bouquetEnd m j)
    (fun φ _ => by
      have d1 : HasDerivAt (fun x : ℝ => (x - bouquetCenter m j) / 2) (1 / 2) φ :=
        ((hasDerivAt_id φ).sub_const _).div_const 2
      have harg : HasDerivAt (fun x : ℝ => 2 * (m : ℝ) * (x - bouquetCenter m j)) (2 * (m : ℝ)) φ := by
        simpa using ((hasDerivAt_id φ).sub_const _).const_mul (2 * (m : ℝ))
      have d2 : HasDerivAt (fun x : ℝ => Real.sin (2 * (m : ℝ) * (x - bouquetCenter m j)) / (4 * (m : ℝ)))
          (Real.cos (2 * (m : ℝ) * (φ - bouquetCenter m j)) / 2) φ :=
        (((Real.hasDerivAt_sin _).comp φ harg).div_const (4 * (m : ℝ))).congr_deriv
          (by field_simp [hm_ne]; ring)
      refine ((d1.add d2).const_mul (petalAmp m A ^ 2)).congr_deriv ?_
      dsimp only [ρ]
      rw [show 2 * (m : ℝ) * (φ - bouquetCenter m j) = 2 * ((m : ℝ) * (φ - bouquetCenter m j)) by ring,
        Real.cos_two_mul]
      ring)
    ((by fun_prop : Continuous (fun φ => (ρ φ) ^ 2)).intervalIntegrable _ _)
  rw [hftc, petalAmp_sq hm hA]
  have hs1 : Real.sin (2 * (m : ℝ) * (bouquetEnd m j - bouquetCenter m j)) = 0 := by
    unfold bouquetEnd bouquetHalfWidth
    rw [add_sub_cancel_left, show 2 * (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi by field_simp [hm_ne],
      Real.sin_pi]
  have hs2 : Real.sin (2 * (m : ℝ) * (bouquetStart m j - bouquetCenter m j)) = 0 := by
    unfold bouquetStart bouquetHalfWidth
    rw [sub_sub_cancel_left, show 2 * (m : ℝ) * -(Real.pi / (2 * (m : ℝ))) = -Real.pi by field_simp [hm_ne],
      Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2, zero_div, add_zero, add_zero]
  have hmd : (m : ℝ) * (bouquetEnd m j - bouquetStart m j) = Real.pi := by
    rw [bouquetEnd_sub_start m hm j, mul_div_cancel₀ _ hm_ne]
  field_simp [Real.pi_pos.ne', hm_ne]
  linarith [hmd]

lemma petalRegion_disjoint {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (A₁ A₂ : ℝ) :
    Disjoint (petalRegion m j₁ A₁) (petalRegion m j₂ A₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hp₁.2.2.1, hp₂.2.1, bouquetEnd_lt_bouquetStart_of_lt hm hlt]
  · linarith [hp₂.2.2.1, hp₁.2.1, bouquetEnd_lt_bouquetStart_of_lt hm hgt]

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
