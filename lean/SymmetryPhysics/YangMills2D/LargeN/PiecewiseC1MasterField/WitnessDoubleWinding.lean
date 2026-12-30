/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessDoubleWindingMap

/-!
# Curved `C¹` Immersed Witness (c): Per-Face Enclosures & Universal `(s, t) > 0` Existence

Completes the third mandatory smooth curved `C¹` immersed loop witness — the smooth double-winding
limaçon winding twice around an inner face of arbitrary area `t > 0` and once around an outer
crescent face of arbitrary area `s > 0`:

1. **`limaconInnerEnclosure` & `limaconOuterEnclosure`:**
   disjoint open polar-coordinate regions `Ω_in, Ω_out ⊆ ℝ²` certifying
   `frontier Ω_in = faceBoundaryImage f_in`, `frontier Ω_out = faceBoundaryImage f_out`,
   `volume Ω_in = ENNReal.ofReal (limaconInnerArea c R)`, and
   `volume Ω_out = ENNReal.ofReal (limaconOuterArea c R)`.
2. **`exists_limacon_params_for_areas`:**
   proves via the Intermediate Value Theorem on `c ↦ limaconInnerArea c 1 / limaconOuterArea c 1`
   over `[1 / 2, ∞)` plus radial scaling `R > 0` that EVERY pair `(s, t) ∈ (0, ∞)²` is realized
   exactly as `(limaconOuterArea c R, limaconInnerArea c R)` for some `c > 1 / 2, R > 0`.
3. **`exists_doubleWinding_limacon_masterField_limit`:**
   headline theorem delivering for every `s > 0, t > 0` a smooth `C¹` immersed double-winding loop
   with exact face areas `t, s`, disjoint `FaceEnclosure` Lebesgue-area certificates, genuine
   `U(N)` and `SU(N)` large-`N` limits `⟨W_γ⟩_N → exp(-s / 2 - t) * (1 - t)`, and the exact
   Makeenko–Migdal crossing identity `2 ∂_s Φ - ∂_t Φ = exp(-t / 2) * exp(-(s + t) / 2)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField

noncomputable section

/-! ### 1. Polar-Coordinate Curves and Per-Face Geometric Enclosures -/

private def limaconRhoIn (c R φ : ℝ) : ℝ := R * (2 * c * Real.cos φ - 1)
private def limaconRhoBig (c R φ : ℝ) : ℝ := R * (1 + 2 * c * Real.cos φ)

private lemma limaconRhoIn_pos {c R φ : ℝ} (hc : 1 / 2 < c) (hR : 0 < R)
    (hφ : φ ∈ Set.Ioo (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c)) :
    0 < limaconRhoIn c R φ := by
  have hθ0_lo := limaconTheta_gt_pi_div_two hc
  have hθ0_hi := limaconTheta_lt_pi hc
  have habs : |φ| < Real.pi - limaconTheta c := abs_lt.mpr hφ
  have hcos_gt : Real.cos (Real.pi - limaconTheta c) < Real.cos |φ| :=
    Real.strictAntiOn_cos ⟨abs_nonneg φ, by linarith⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ habs
  rw [Real.cos_abs, Real.cos_pi_sub, limaconTheta_cos hc] at hcos_gt
  have h1 : 1 / (2 * c) < Real.cos φ := by simpa [neg_div] using hcos_gt
  have h2 : 0 < 2 * c * Real.cos φ - 1 := by
    have := (div_lt_iff₀ (show 0 < 2 * c by positivity)).mp h1; linarith
  exact mul_pos hR h2

private lemma limaconRhoBig_pos {c R φ : ℝ} (hc : 1 / 2 < c) (hR : 0 < R)
    (hφ : φ ∈ Set.Ioo (-limaconTheta c) (limaconTheta c)) :
    0 < limaconRhoBig c R φ := by
  have hθ0_hi := limaconTheta_lt_pi hc
  have habs : |φ| < limaconTheta c := abs_lt.mpr hφ
  have hcos_gt : Real.cos (limaconTheta c) < Real.cos |φ| :=
    Real.strictAntiOn_cos ⟨abs_nonneg φ, by linarith⟩
      ⟨by linarith [limaconTheta_gt_pi_div_two hc, Real.pi_pos], hθ0_hi.le⟩ habs
  rw [Real.cos_abs, limaconTheta_cos hc] at hcos_gt
  have h1 : 0 < 1 + 2 * c * Real.cos φ := by
    have := (div_lt_iff₀ (show 0 < 2 * c by positivity)).mp hcos_gt; linarith
  exact mul_pos hR h1

private lemma limaconRhoIn_end {c R : ℝ} (hc : 1 / 2 < c) :
    limaconRhoIn c R (-(Real.pi - limaconTheta c)) = 0 ∧
    limaconRhoIn c R (Real.pi - limaconTheta c) = 0 := by
  have h1 : 2 * c * Real.cos (Real.pi - limaconTheta c) - 1 = 0 := by
    rw [Real.cos_pi_sub, limaconTheta_cos hc]; field_simp [show c ≠ 0 by linarith]; ring
  constructor
  · rw [limaconRhoIn, Real.cos_neg, h1, mul_zero]
  · rw [limaconRhoIn, h1, mul_zero]

private lemma limaconRhoBig_end {c R : ℝ} (hc : 1 / 2 < c) :
    limaconRhoBig c R (-limaconTheta c) = 0 ∧ limaconRhoBig c R (limaconTheta c) = 0 := by
  have h1 : 1 + 2 * c * Real.cos (limaconTheta c) = 0 := by
    rw [limaconTheta_cos hc]; field_simp [show c ≠ 0 by linarith]; ring
  constructor
  · simp [limaconRhoBig, Real.cos_neg, h1]
  · simp [limaconRhoBig, h1]

private lemma polarCurve_in_eq_arc0_image (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    polarCurve (Real.pi - limaconTheta c) (limaconRhoIn c R) =
      { p : ℝ × ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1,
        ((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).pos u = p } := by
  let θ₀ := limaconTheta c
  let α := Real.pi - θ₀
  have hα : 0 < α := sub_pos.mpr (limaconTheta_lt_pi hc)
  ext p
  simp only [polarCurve, Set.mem_ofPred_eq, ImmersedPiecewiseC1Loop.toPlaneGraph,
    ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
    ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, limaconEdge0,
    limaconImmersedLoop, List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    let u := (φ + α) / (2 * α)
    refine ⟨u, ⟨div_nonneg (by linarith [hφ.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [hφ.2])⟩, ?_⟩
    have hθ : θ₀ + 2 * Real.pi * (u * limaconMid c) = φ + Real.pi := by
      have hα_ne : Real.pi - limaconTheta c ≠ 0 := hα.ne'
      dsimp only [u, α, θ₀, limaconMid]; field_simp [Real.pi_pos.ne', hα_ne]; ring
    rw [hθ]
    simp only [limaconPos, limaconRhoIn, Real.cos_add_pi, Real.sin_add_pi]
    ext <;> ring
  · rintro ⟨u, hu, rfl⟩
    let φ := -α + 2 * α * u
    refine ⟨φ, ⟨by dsimp only [φ]; nlinarith [hu.1], by dsimp only [φ]; nlinarith [hu.2]⟩, ?_⟩
    have hθ : θ₀ + 2 * Real.pi * (u * limaconMid c) = φ + Real.pi := by
      dsimp only [φ, α, θ₀, limaconMid]; field_simp [Real.pi_pos.ne']; ring
    rw [hθ]
    simp only [limaconPos, limaconRhoIn, Real.cos_add_pi, Real.sin_add_pi]
    ext <;> ring

private lemma polarCurve_big_eq_arc1_image (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    polarCurve (limaconTheta c) (limaconRhoBig c R) =
      { p : ℝ × ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1,
        ((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge1 c R hc hR)).pos u = p } := by
  let θ₀ := limaconTheta c
  have hθ₀ : 0 < θ₀ := by linarith [limaconTheta_gt_pi_div_two hc, Real.pi_pos]
  ext p
  simp only [polarCurve, Set.mem_ofPred_eq, ImmersedPiecewiseC1Loop.toPlaneGraph,
    ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
    ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, limaconEdge1,
    limaconImmersedLoop, List.getElem_cons_zero, List.getElem_cons_succ]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    let u := (φ + θ₀) / (2 * θ₀)
    refine ⟨u, ⟨div_nonneg (by linarith [hφ.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [hφ.2])⟩, ?_⟩
    have hθ : θ₀ + 2 * Real.pi * (limaconMid c + u * (1 - limaconMid c)) = φ + 2 * Real.pi := by
      have hθ_ne : limaconTheta c ≠ 0 := hθ₀.ne'
      dsimp only [u, θ₀, limaconMid]; field_simp [Real.pi_pos.ne', hθ_ne]; ring
    rw [hθ]
    simp only [limaconPos, limaconRhoBig, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rintro ⟨u, hu, rfl⟩
    let φ := -θ₀ + 2 * θ₀ * u
    refine ⟨φ, ⟨by dsimp only [φ]; nlinarith [hu.1], by dsimp only [φ]; nlinarith [hu.2]⟩, ?_⟩
    have hθ : θ₀ + 2 * Real.pi * (limaconMid c + u * (1 - limaconMid c)) = φ + 2 * Real.pi := by
      dsimp only [φ, θ₀, limaconMid]; field_simp [Real.pi_pos.ne']; ring
    rw [hθ]
    simp only [limaconPos, limaconRhoBig, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polar_integral_in (c R : ℝ) (hc : 1 / 2 < c) :
    (1 / 2 : ℝ) * ∫ φ in (-(Real.pi - limaconTheta c))..(Real.pi - limaconTheta c),
      (limaconRhoIn c R φ) ^ 2 = limaconInnerArea c R := by
  let θ₀ := limaconTheta c
  let α := Real.pi - θ₀
  let F : ℝ → ℝ := fun φ =>
    (1 / 2 : ℝ) * R ^ 2 * ((1 + 2 * c ^ 2) * φ - 4 * c * Real.sin φ + c ^ 2 * Real.sin (2 * φ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (f' := fun φ => (1 / 2 : ℝ) * (limaconRhoIn c R φ) ^ 2) (a := -α) (b := α)
    (fun φ _ => by
      have h1 : HasDerivAt (fun x : ℝ => (1 + 2 * c ^ 2) * x) (1 + 2 * c ^ 2) φ := by
        simpa using (hasDerivAt_id φ).const_mul (1 + 2 * c ^ 2)
      have h2 : HasDerivAt (fun x : ℝ => 4 * c * Real.sin x) (4 * c * Real.cos φ) φ :=
        (Real.hasDerivAt_sin φ).const_mul (4 * c)
      have h3 : HasDerivAt (fun x : ℝ => c ^ 2 * Real.sin (2 * x)) (c ^ 2 * (Real.cos (2 * φ) * 2)) φ := by
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
        exact ((Real.hasDerivAt_sin (2 * φ)).comp φ h2x).const_mul (c ^ 2)
      refine (((h1.sub h2).add h3).const_mul ((1 / 2 : ℝ) * R ^ 2)).congr_deriv ?_
      simp only [limaconRhoIn]; rw [Real.cos_two_mul]; ring)
    ((continuous_const.mul ((continuous_const.mul ((continuous_const.mul Real.continuous_cos).sub continuous_const)).pow 2)).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_const_mul, hftc]
  have hcos_α : Real.cos α = 1 / (2 * c) := by
    dsimp only [α, θ₀]; rw [Real.cos_pi_sub, limaconTheta_cos hc]; ring
  have hsin_α : Real.sin α = Real.sin θ₀ := by dsimp only [α, θ₀]; rw [Real.sin_pi_sub]
  have hsin2 : c ^ 2 * Real.sin (2 * α) = c * Real.sin θ₀ := by
    rw [Real.sin_two_mul, hsin_α, hcos_α]; field_simp [show c ≠ 0 by linarith]
  simp only [F, mul_neg, Real.sin_neg]
  unfold limaconInnerArea
  linear_combination R ^ 2 * hsin2 - 4 * R ^ 2 * c * hsin_α

private lemma polar_integral_big (c R : ℝ) (hc : 1 / 2 < c) :
    (1 / 2 : ℝ) * ∫ φ in (-limaconTheta c)..(limaconTheta c),
      (limaconRhoBig c R φ) ^ 2 = limaconTotalArea c R := by
  let θ₀ := limaconTheta c
  let F : ℝ → ℝ := fun φ =>
    (1 / 2 : ℝ) * R ^ 2 * ((1 + 2 * c ^ 2) * φ + 4 * c * Real.sin φ + c ^ 2 * Real.sin (2 * φ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (f' := fun φ => (1 / 2 : ℝ) * (limaconRhoBig c R φ) ^ 2) (a := -θ₀) (b := θ₀)
    (fun φ _ => by
      have h1 : HasDerivAt (fun x : ℝ => (1 + 2 * c ^ 2) * x) (1 + 2 * c ^ 2) φ := by
        simpa using (hasDerivAt_id φ).const_mul (1 + 2 * c ^ 2)
      have h2 : HasDerivAt (fun x : ℝ => 4 * c * Real.sin x) (4 * c * Real.cos φ) φ :=
        (Real.hasDerivAt_sin φ).const_mul (4 * c)
      have h3 : HasDerivAt (fun x : ℝ => c ^ 2 * Real.sin (2 * x)) (c ^ 2 * (Real.cos (2 * φ) * 2)) φ := by
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
        exact ((Real.hasDerivAt_sin (2 * φ)).comp φ h2x).const_mul (c ^ 2)
      refine (((h1.add h2).add h3).const_mul ((1 / 2 : ℝ) * R ^ 2)).congr_deriv ?_
      simp only [limaconRhoBig]; rw [Real.cos_two_mul]; ring)
    ((continuous_const.mul ((continuous_const.mul (continuous_const.add (continuous_const.mul Real.continuous_cos))).pow 2)).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_const_mul, hftc]
  have hsin2 : c ^ 2 * Real.sin (2 * θ₀) = -c * Real.sin θ₀ := by
    rw [Real.sin_two_mul, limaconTheta_cos hc]; field_simp [show c ≠ 0 by linarith]
  simp only [F, mul_neg, Real.sin_neg]
  unfold limaconTotalArea
  linear_combination R ^ 2 * hsin2

/-- **Per-Face Geometric Enclosure for the Inner Lobe (`Ω_in`) of the Double-Winding Limaçon:**
open polar region with exact `frontier Ω_in = faceBoundaryImage f_in` and exact 2D Lebesgue measure
`limaconInnerArea c R`. -/
def limaconInnerEnclosure (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    (limaconImmersedLoop c R hc hR).toPlaneGraph.FaceEnclosure
      (permOrbitMk (limaconImmersedLoop c R hc hR).toPlaneGraph.φ (limaconEdge0 c R hc hR, true)) where
  region := polarRegion (Real.pi - limaconTheta c) (limaconRhoIn c R)
  isOpen := isOpen_polarRegion (by unfold limaconRhoIn; fun_prop)
  frontier_eq := by
    have hα_pos : 0 < Real.pi - limaconTheta c := sub_pos.mpr (limaconTheta_lt_pi hc)
    have hα_lt : Real.pi - limaconTheta c < Real.pi := by
      linarith [limaconTheta_gt_pi_div_two hc, Real.pi_pos]
    have hcont : ContinuousOn (limaconRhoIn c R) (Set.Icc (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c)) := by
      unfold limaconRhoIn; fun_prop
    rw [frontier_polarRegion hα_pos hα_lt hcont (limaconRhoIn_end hc).1 (limaconRhoIn_end hc).2
        (fun φ hφ => limaconRhoIn_pos hc hR hφ),
      polarCurve_in_eq_arc0_image c R hc hR]
    obtain ⟨hφ1, _, _, _⟩ := limacon_φ_values c R hc hR
    ext p; simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(limaconEdge0 c R hc hR, true), rfl, u, hu, rfl⟩
    · rintro ⟨d, hd, u, hu, rfl⟩
      have hd_eq : d = (limaconEdge0 c R hc hR, true) := by
        rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hd) with ⟨n, hn⟩
        have hfix : ∀ k : ℕ, ((limaconImmersedLoop c R hc hR).toPlaneGraph.φ ^ k)
            (limaconEdge0 c R hc hR, true) = (limaconEdge0 c R hc hR, true) := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ1]
        rw [hfix n] at hn; exact hn.symm
      subst hd_eq; exact ⟨u, hu, rfl⟩
  area_eq := by
    have hα_pos : 0 < Real.pi - limaconTheta c := sub_pos.mpr (limaconTheta_lt_pi hc)
    have hα_lt : Real.pi - limaconTheta c < Real.pi := by
      linarith [limaconTheta_gt_pi_div_two hc, Real.pi_pos]
    have hcont : ContinuousOn (limaconRhoIn c R) (Set.Icc (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c)) := by
      unfold limaconRhoIn; fun_prop
    rw [volume_polarRegion hα_pos hα_lt hcont (fun φ hφ => (limaconRhoIn_pos hc hR hφ).le),
      polar_integral_in c R hc, (limacon_faceAreas c R hc hR).1]

/-- **Per-Face Geometric Enclosure for the Outer Crescent (`Ω_out = Ω_big \ closure Ω_in`):**
open crescent region disjoint from `Ω_in`, with exact `frontier Ω_out = faceBoundaryImage f_out`
and exact 2D Lebesgue measure `limaconOuterArea c R`. -/
def limaconOuterEnclosure (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    (limaconImmersedLoop c R hc hR).toPlaneGraph.FaceEnclosure
      (permOrbitMk (limaconImmersedLoop c R hc hR).toPlaneGraph.φ (limaconEdge1 c R hc hR, true)) where
  region := polarRegion (limaconTheta c) (limaconRhoBig c R) \
    closure (polarRegion (Real.pi - limaconTheta c) (limaconRhoIn c R))
  isOpen := (isOpen_polarRegion (by unfold limaconRhoBig; fun_prop)).sdiff isClosed_closure
  frontier_eq := by
    have hα_in : 0 < Real.pi - limaconTheta c := sub_pos.mpr (limaconTheta_lt_pi hc)
    have hα_lt : Real.pi - limaconTheta c < limaconTheta c := by
      linarith [limaconTheta_gt_pi_div_two hc]
    have hα_big : limaconTheta c < Real.pi := limaconTheta_lt_pi hc
    have hcont_in : ContinuousOn (limaconRhoIn c R) (Set.Icc (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c)) := by
      unfold limaconRhoIn; fun_prop
    have hcont_big : ContinuousOn (limaconRhoBig c R) (Set.Icc (-limaconTheta c) (limaconTheta c)) := by
      unfold limaconRhoBig; fun_prop
    have hstrict : ∀ φ ∈ Set.Ioo (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c),
        limaconRhoIn c R φ < limaconRhoBig c R φ := fun φ _ => by
      unfold limaconRhoIn limaconRhoBig; nlinarith
    rw [frontier_nested_polarRegion hα_in hα_lt hα_big hcont_in (limaconRhoIn_end hc).1
        (limaconRhoIn_end hc).2 (fun φ hφ => limaconRhoIn_pos hc hR hφ)
        hcont_big (limaconRhoBig_end hc).1 (limaconRhoBig_end hc).2
        (fun φ hφ => limaconRhoBig_pos hc hR hφ) hstrict,
      polarCurve_big_eq_arc1_image c R hc hR, polarCurve_in_eq_arc0_image c R hc hR]
    obtain ⟨_, hφ2, hφ3, _⟩ := limacon_φ_values c R hc hR
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨(limaconEdge1 c R hc hR, true), rfl, u, hu, rfl⟩
      · refine ⟨(limaconEdge0 c R hc hR, false),
          (permOrbitMk_eq_iff _).mpr ⟨1, by simpa using hφ3⟩,
          1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        simp [EmbeddedPiecewiseC1Graph.dartArc, PiecewiseC1Arc.reverse]
    · rintro ⟨d, hd, u, hu, rfl⟩
      have hd_mem : d = (limaconEdge1 c R hc hR, true) ∨ d = (limaconEdge0 c R hc hR, false) := by
        rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hd) with ⟨n, hn⟩
        have hswap : ∀ k : ℕ, ((limaconImmersedLoop c R hc hR).toPlaneGraph.φ ^ k)
            (limaconEdge1 c R hc hR, true) =
            if Even k then (limaconEdge1 c R hc hR, true) else (limaconEdge0 c R hc hR, false) := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            by_cases he : Even k
            · simp only [he, show ¬Even (k + 1) by rwa [Nat.even_add_one, not_not], ↓reduceIte]; exact hφ2
            · simp only [he, show Even (k + 1) by rwa [Nat.even_add_one], ↓reduceIte]; exact hφ3
        rw [hswap n] at hn
        split_ifs at hn
        · left; exact hn.symm
        · right; exact hn.symm
      rcases hd_mem with rfl | rfl
      · left; exact ⟨u, hu, rfl⟩
      · right; refine ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        simp [EmbeddedPiecewiseC1Graph.dartArc, PiecewiseC1Arc.reverse]
  area_eq := by
    have hα_in : 0 < Real.pi - limaconTheta c := sub_pos.mpr (limaconTheta_lt_pi hc)
    have hα_lt : Real.pi - limaconTheta c < limaconTheta c := by
      linarith [limaconTheta_gt_pi_div_two hc]
    have hα_big : limaconTheta c < Real.pi := limaconTheta_lt_pi hc
    have hcont_in : ContinuousOn (limaconRhoIn c R) (Set.Icc (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c)) := by
      unfold limaconRhoIn; fun_prop
    have hcont_big : ContinuousOn (limaconRhoBig c R) (Set.Icc (-limaconTheta c) (limaconTheta c)) := by
      unfold limaconRhoBig; fun_prop
    have hstrict : ∀ φ ∈ Set.Ioo (-(Real.pi - limaconTheta c)) (Real.pi - limaconTheta c),
        limaconRhoIn c R φ < limaconRhoBig c R φ := fun φ _ => by
      unfold limaconRhoIn limaconRhoBig; nlinarith
    rw [volume_nested_polarRegion hα_in hα_lt hα_big hcont_in (limaconRhoIn_end hc).1
        (limaconRhoIn_end hc).2 (fun φ hφ => limaconRhoIn_pos hc hR hφ) hcont_big hstrict,
      volume_polarRegion (hα_in.trans hα_lt) hα_big hcont_big (fun φ hφ => (limaconRhoBig_pos hc hR hφ).le),
      volume_polarRegion hα_in (hα_lt.trans hα_big) hcont_in (fun φ hφ => (limaconRhoIn_pos hc hR hφ).le),
      polar_integral_big c R hc, polar_integral_in c R hc,
      ← ENNReal.ofReal_sub _ (limaconInnerArea_pos hc hR).le,
      limaconTotalArea_eq_add, add_sub_cancel_left, (limacon_faceAreas c R hc hR).2]

lemma limacon_enclosures_disjoint (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    Disjoint (limaconInnerEnclosure c R hc hR).region (limaconOuterEnclosure c R hc hR).region :=
  Set.disjoint_of_subset_left subset_closure disjoint_sdiff_self_right

/-! ### 2. Realizing Arbitrary Positive Face Areas `(s, t) ∈ (0, ∞)²` via IVT -/

private lemma le_two_mul_sin_of_mem {φ : ℝ} (h0 : 0 ≤ φ) (hhi : φ ≤ Real.pi / 3) :
    φ ≤ 2 * Real.sin φ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => 2 * Real.sin x - x) (f' := fun x => 2 * Real.cos x - 1) (a := 0) (b := φ)
    (fun x _ => ((Real.hasDerivAt_sin x).const_mul 2).sub (hasDerivAt_id x))
    (((continuous_const.mul Real.continuous_cos).sub continuous_const).intervalIntegrable _ _)
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..φ, (2 * Real.cos x - 1) :=
    intervalIntegral.integral_nonneg h0 fun x hx => by
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos x :=
        Real.strictAntiOn_cos.antitoneOn ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hx.2.trans hhi)
      rw [Real.cos_pi_div_three] at hcos; linarith
  rw [hftc, Real.sin_zero] at hnn; linarith

/-- Every pair of positive face areas `s > 0, t > 0` is realized exactly by a smooth double-winding
limaçon `limaconImmersedLoop c R hc hR` (`limaconInnerArea c R = t`, `limaconOuterArea c R = s`). -/
theorem exists_limacon_params_for_areas {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ (c R : ℝ) (_ : 1 / 2 < c) (_ : 0 < R),
      limaconInnerArea c R = t ∧ limaconOuterArea c R = s := by
  let q : ℝ → ℝ := fun c => limaconInnerArea c 1 / limaconOuterArea c 1
  let c_hi : ℝ := max 4 (12 * (t / s) + 1)
  have hchi_ge4 : (4 : ℝ) ≤ c_hi := le_max_left _ _
  have hchi_gt : 1 / 2 < c_hi := by linarith
  have hs_pos_Icc : ∀ c ∈ Set.Icc (1 / 2 : ℝ) c_hi, 0 < limaconOuterArea c 1 := fun c hc => by
    rcases eq_or_lt_of_le hc.1 with rfl | hgt
    · have hθ : limaconTheta (1 / 2) = Real.pi := by
        unfold limaconTheta; norm_num
      unfold limaconOuterArea; rw [hθ, Real.sin_pi]; nlinarith [Real.pi_pos]
    · exact limaconOuterArea_pos hgt one_pos
  have hq_cont : ContinuousOn q (Set.Icc (1 / 2 : ℝ) c_hi) := by
    have hθ_cont : ContinuousOn limaconTheta (Set.Icc (1 / 2 : ℝ) c_hi) := by
      unfold limaconTheta
      refine Real.continuous_arccos.comp_continuousOn ?_
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun c hc => by linarith [hc.1])
    have hin_cont : ContinuousOn (fun c => limaconInnerArea c 1) (Set.Icc (1 / 2 : ℝ) c_hi) := by
      unfold limaconInnerArea
      exact continuousOn_const.mul (((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).mul
        (continuousOn_const.sub hθ_cont)).sub ((continuousOn_const.mul continuousOn_id).mul
          (Real.continuous_sin.comp_continuousOn hθ_cont)))
    have hout_cont : ContinuousOn (fun c => limaconOuterArea c 1) (Set.Icc (1 / 2 : ℝ) c_hi) := by
      unfold limaconOuterArea
      exact continuousOn_const.mul (((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).mul
        ((continuousOn_const.mul hθ_cont).sub continuousOn_const)).add ((continuousOn_const.mul continuousOn_id).mul
          (Real.continuous_sin.comp_continuousOn hθ_cont)))
    exact hin_cont.div hout_cont fun c hc => (hs_pos_Icc c hc).ne'
  have hq_lo : q (1 / 2) = 0 := by
    have hθ : limaconTheta (1 / 2) = Real.pi := by unfold limaconTheta; norm_num
    have hin0 : limaconInnerArea (1 / 2) 1 = 0 := by
      unfold limaconInnerArea; rw [hθ, Real.sin_pi]; ring
    dsimp only [q]; rw [hin0, zero_div]
  have hq_hi : t / s < q c_hi := by
    have hθ_lo := limaconTheta_gt_pi_div_two hchi_gt
    have hθ_hi := limaconTheta_lt_pi hchi_gt
    let φ := limaconTheta c_hi - Real.pi / 2
    have hφ_pos : 0 < φ := sub_pos.mpr hθ_lo
    have hφ_lt : φ < Real.pi / 2 := by dsimp only [φ]; linarith
    have hsinφ : Real.sin φ = 1 / (2 * c_hi) := by
      dsimp only [φ]; rw [Real.sin_sub_pi_div_two, limaconTheta_cos hchi_gt]; ring
    have hφ_le_pi6 : φ ≤ Real.pi / 6 := by
      by_contra hgt
      have hlt : Real.sin (Real.pi / 6) < Real.sin φ :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hφ_lt.le⟩ (lt_of_not_ge hgt)
      rw [Real.sin_pi_div_six, hsinφ] at hlt
      have : (1 / 2 : ℝ) * (2 * c_hi) < 1 := (lt_div_iff₀ (by positivity)).mp hlt
      linarith
    have hφ_le_inv : φ ≤ 1 / c_hi := by
      have h := le_two_mul_sin_of_mem hφ_pos.le (hφ_le_pi6.trans (by linarith [Real.pi_pos]))
      rw [hsinφ] at h; field_simp [show c_hi ≠ 0 by linarith] at h ⊢; linarith
    have hsin_le1 : Real.sin (limaconTheta c_hi) ≤ 1 := Real.sin_le_one _
    have hout_le : limaconOuterArea c_hi 1 ≤ 12 * c_hi := by
      unfold limaconOuterArea
      have h2φ : 2 * limaconTheta c_hi - Real.pi = 2 * φ := by dsimp only [φ]; ring
      rw [one_pow, one_mul, h2φ]
      have h1 : (1 + 2 * c_hi ^ 2) * (2 * φ) ≤ (1 + 2 * c_hi ^ 2) * (2 / c_hi) :=
        mul_le_mul_of_nonneg_left (by rw [show (2 : ℝ) / c_hi = 2 * (1 / c_hi) by ring]; linarith) (by positivity)
      have h2 : (1 + 2 * c_hi ^ 2) * (2 / c_hi) = 2 / c_hi + 4 * c_hi := by
        field_simp [show c_hi ≠ 0 by linarith]; ring
      have h3 : 2 / c_hi ≤ 2 * c_hi := by rw [div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    have hin_ge : c_hi ^ 2 ≤ limaconInnerArea c_hi 1 := by
      unfold limaconInnerArea
      have hpi_sub : 1 ≤ Real.pi - limaconTheta c_hi := by
        have : Real.pi / 3 ≤ Real.pi - limaconTheta c_hi := by dsimp only [φ] at hφ_le_pi6; linarith
        linarith [Real.pi_gt_three]
      rw [one_pow, one_mul]
      nlinarith
    have hdiv_ge : c_hi / 12 ≤ q c_hi := by
      dsimp only [q]
      rw [div_le_div_iff₀ (by norm_num) (limaconOuterArea_pos hchi_gt one_pos)]
      nlinarith
    have hchi_gt2 : 12 * (t / s) < c_hi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith
  have hmem : t / s ∈ Set.Ioo (q (1 / 2)) (q c_hi) := ⟨by rw [hq_lo]; positivity, hq_hi⟩
  obtain ⟨c, hc_mem, hqc⟩ := intermediate_value_Ioo hchi_gt.le hq_cont hmem
  have hc : 1 / 2 < c := hc_mem.1
  have hin1 : 0 < limaconInnerArea c 1 := limaconInnerArea_pos hc one_pos
  have hout1 : 0 < limaconOuterArea c 1 := limaconOuterArea_pos hc one_pos
  let R := Real.sqrt (t / limaconInnerArea c 1)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos ht hin1)
  have hR_sq : R ^ 2 = t / limaconInnerArea c 1 := Real.sq_sqrt (div_nonneg ht.le hin1.le)
  have hscale_in : limaconInnerArea c R = R ^ 2 * limaconInnerArea c 1 := by
    unfold limaconInnerArea; ring
  have hscale_out : limaconOuterArea c R = R ^ 2 * limaconOuterArea c 1 := by
    unfold limaconOuterArea; ring
  refine ⟨c, R, hc, hR, ?_, ?_⟩
  · rw [hscale_in, hR_sq, div_mul_cancel₀ _ hin1.ne']
  · rw [hscale_out, hR_sq]
    have hratio : limaconInnerArea c 1 * s = t * limaconOuterArea c 1 := by
      dsimp only [q] at hqc
      exact (div_eq_div_iff hout1.ne' hs.ne').mp hqc
    field_simp [hin1.ne']; linarith

/-- **Headline Witness (c): Smooth Double-Winding Loop of Arbitrary Face Areas `s, t > 0`** —
for every `s > 0, t > 0`, delivers a smooth `C¹` immersed double-winding limaçon `γ` (zero graph
or rotation-system input) winding twice around an inner face `f_in` of exact 2D Lebesgue area `t`
and once around a disjoint outer crescent `f_out` of exact 2D Lebesgue area `s`, proving:
1. Per-face geometric enclosures (`frontier = faceBoundaryImage`, exact 2D `volume`);
2. Genuine `U(N)` and `SU(N)` large-`N` limits `⟨W_γ⟩_N → exp(-s / 2 - t) * (1 - t)`;
3. Exact Makeenko–Migdal crossing identity
   `2 ∂_s Φ(s, t) - ∂_t Φ(s, t) = exp(-t / 2) * exp(-(s + t) / 2)`. -/
theorem exists_doubleWinding_limacon_masterField_limit (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∃ (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R),
      let γ := limaconImmersedLoop c R hc hR
      let P := limaconPlanarMap c R hc hR
      limaconInnerArea c R = t ∧
      limaconOuterArea c R = s ∧
      Disjoint (limaconInnerEnclosure c R hc hR).region (limaconOuterEnclosure c R hc hR).region ∧
      volume (limaconInnerEnclosure c R hc hR).region = ENNReal.ofReal t ∧
      volume (limaconOuterEnclosure c R hc hR).region = ENNReal.ofReal s ∧
      P.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
        atTop (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
      (2 * deriv (fun a => Real.exp (-a / 2 - t) * (1 - t)) s -
        deriv (fun b => Real.exp (-s / 2 - b) * (1 - b)) t =
          Real.exp (-t / 2) * Real.exp (-(s + t) / 2)) := by
  obtain ⟨c, R, hc, hR, htin, hsout⟩ := exists_limacon_params_for_areas hs ht
  refine ⟨c, R, hc, hR, htin, hsout, limacon_enclosures_disjoint c R hc hR, ?_, ?_, ?_⟩
  · rw [(limaconInnerEnclosure c R hc hR).area_eq, (limacon_faceAreas c R hc hR).1, htin]
  · rw [(limaconOuterEnclosure c R hc hR).area_eq, (limacon_faceAreas c R hc hR).2, hsout]
  · obtain ⟨hmf, hu, hsu⟩ := limaconImmersedLoop_masterField_limit c R hc hR
    rw [htin, hsout] at hmf hu hsu
    refine ⟨hmf, hu, hsu, ?_⟩
    have hds : HasDerivAt (fun a : ℝ => Real.exp (-a / 2 - t) * (1 - t))
        (-(1 / 2) * Real.exp (-s / 2 - t) * (1 - t)) s := by
      have hl : HasDerivAt (fun a : ℝ => -a / 2 - t) (-(1 / 2)) s := by
        exact (((hasDerivAt_id s).neg.div_const 2).sub_const t).congr_deriv (by ring)
      exact ((hl.exp).mul_const (1 - t)).congr_deriv (by ring)
    have hdt : HasDerivAt (fun b : ℝ => Real.exp (-s / 2 - b) * (1 - b))
        (Real.exp (-s / 2 - t) * (t - 2)) t := by
      have hl : HasDerivAt (fun b : ℝ => -s / 2 - b) (-1) t := by
        exact ((hasDerivAt_const t (-s / 2)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hf : HasDerivAt (fun b : ℝ => 1 - b) (-1) t := by
        exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact ((hl.exp).mul hf).congr_deriv (by ring)
    rw [hds.deriv, hdt.deriv, ← Real.exp_add]
    have hexp : -t / 2 + -(s + t) / 2 = -s / 2 - t := by ring
    rw [hexp]; ring

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
