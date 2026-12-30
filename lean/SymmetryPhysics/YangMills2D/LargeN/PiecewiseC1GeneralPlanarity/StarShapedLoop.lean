/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PolarRegionArea

/-!
# Family 1: Automatic Planarity and All-`k` Winding Master-Field Limits for Arbitrary Star-Shaped `C¹` Loops

Given ANY positive `2π`-periodic `C¹` radial profile `r : ℝ → ℝ` (`r > 0`), constructs the simple
closed smooth loop
`γ_r(s) = (r(2πs) cos(2πs), r(2πs) sin(2πs))`
purely as an `ImmersedPiecewiseC1Loop` (zero graph or rotation-system input) and proves
automatically for every such `r`:

1. **Automatic Planarity (`toPlanarMap`):**
   `V = 1, E = 1, F = 2` (`1 - 1 + 2 = 2`) with exact inner face signed area
   `faceSignedArea innerFace = (1 / 2) * ∫ θ in 0..(2π), (r θ) ^ 2 > 0`.
2. **All-`k` Winding Biane/Laguerre Large-`N` Master-Field Limits (`kWinding_masterField_limit`):**
   for EVERY winding number `k : ℕ`, proves directly as `U(N)` and `SU(N)` large-`N` limits that
   `⟨W_{γ_r^k}⟩_N → bianeMoment k (p.area)` as `N → ∞`, specializing to `k = 1: e^{-A/2}`,
   `k = 2: e^{-A}(1 - A)`, and `k = 3: e^{-3A/2}(1 - 3A + (3/2) A²)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Polar-Complex Helpers and `StarShapedRadialProfile` -/

lemma vecToComplex_polar (r₀ θ : ℝ) :
    vecToComplex (r₀ * Real.cos θ, r₀ * Real.sin θ) =
      (r₀ : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [vecToComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_mul, add_zero, zero_add, mul_one]

lemma norm_vecToComplex_polar {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (θ : ℝ) :
    ‖vecToComplex (r₀ * Real.cos θ, r₀ * Real.sin θ)‖ = r₀ := by
  rw [vecToComplex_polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀,
    Complex.norm_cos_add_sin_mul_I, mul_one]

/-- A positive `2π`-periodic `C¹` radial profile `r : ℝ → ℝ` defining a smooth star-shaped simple
closed curve `γ_r(s) = (r(2πs) cos(2πs), r(2πs) sin(2πs))` in `ℝ²`. -/
structure StarShapedRadialProfile where
  r : ℝ → ℝ
  dr : ℝ → ℝ
  hasDeriv : ∀ θ : ℝ, HasDerivAt r (dr θ) θ
  cont_dr : Continuous dr
  periodic : Function.Periodic r (2 * Real.pi)
  pos : ∀ θ : ℝ, 0 < r θ

namespace StarShapedRadialProfile

variable (p : StarShapedRadialProfile)

lemma cont_r : Continuous p.r :=
  continuous_iff_continuousAt.mpr fun θ => (p.hasDeriv θ).continuousAt

lemma dr_periodic : Function.Periodic p.dr (2 * Real.pi) := by
  intro θ
  have h1 : HasDerivAt (fun x : ℝ => p.r (x + 2 * Real.pi)) (p.dr (θ + 2 * Real.pi)) θ := by
    have h := (p.hasDeriv (θ + 2 * Real.pi)).comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
    rw [mul_one] at h
    exact h
  have hfun : (fun x : ℝ => p.r (x + 2 * Real.pi)) = p.r := funext p.periodic
  rw [hfun] at h1
  exact h1.unique (p.hasDeriv θ)

lemma r_add_int_mul_two_pi (θ : ℝ) (k : ℤ) : p.r (θ + k * (2 * Real.pi)) = p.r θ :=
  p.periodic.int_mul k θ

/-- Exact enclosed area `(1 / 2) ∫₀^{2π} r(θ)² dθ` of the star-shaped profile `p`. -/
def area : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (p.r θ) ^ 2

lemma area_pos : 0 < p.area := by
  unfold area
  have hint : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (p.r θ) ^ 2 :=
    intervalIntegral.integral_pos (by positivity) (p.cont_r.pow 2).continuousOn
      (fun θ _ => sq_nonneg _)
      ⟨0, ⟨le_rfl, by positivity⟩, sq_pos_of_pos (p.pos 0)⟩
  positivity

lemma exists_pos_lower_bound : ∃ m : ℝ, 0 < m ∧ ∀ θ : ℝ, m ≤ p.r θ := by
  obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) p.cont_r.continuousOn
  refine ⟨p.r θ₀, p.pos θ₀, fun θ => ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let φ : ℝ := θ - k * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hfl : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    exact ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩
  have hpeq : p.r θ = p.r φ := by
    have hrew : θ = φ + k * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [hrew, p.r_add_int_mul_two_pi]
  rw [hpeq]
  exact hmin hφ_mem

/-- For any real angle `θ`, `p.r (arg(cos θ + sin θ · i)) = p.r θ` by `2π`-periodicity. -/
lemma r_arg_cos_add_sin_mul_I (θ : ℝ) :
    p.r (Complex.arg (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)) = p.r θ := by
  set z : ℂ := Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I
  set α : ℝ := Complex.arg z
  have hz_eq : Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I = z := by
    have h := Complex.norm_mul_cos_add_sin_mul_I z
    rw [Complex.norm_cos_add_sin_mul_I] at h
    simpa [α] using h
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, hz_eq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hθ_eq : θ = α + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [← h2pi] at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero] at him
    linarith
  rw [hθ_eq, p.r_add_int_mul_two_pi]

lemma r_arg_polar (r₀ : ℝ) (hr₀ : 0 < r₀) (θ : ℝ) :
    p.r (Complex.arg (vecToComplex (r₀ * Real.cos θ, r₀ * Real.sin θ))) = p.r θ := by
  rw [vecToComplex_polar, Complex.arg_real_mul _ hr₀, p.r_arg_cos_add_sin_mul_I]

/-! ### 2. Automatic `ImmersedPiecewiseC1Loop` and `PlanarPiecewiseC1Map` Construction -/

/-- Simple closed star-shaped `C¹` loop `γ_r(s) = (r(2πs) cos(2πs), r(2πs) sin(2πs))`,
constructed purely as an `ImmersedPiecewiseC1Loop` with zero graph or rotation-system input. -/
def toImmersedLoop : ImmersedPiecewiseC1Loop where
  pos s := (p.r (2 * Real.pi * s) * Real.cos (2 * Real.pi * s),
    p.r (2 * Real.pi * s) * Real.sin (2 * Real.pi * s))
  closed := by
    have hper : p.r (2 * Real.pi) = p.r 0 := by simpa using p.periodic 0
    simp [Real.cos_two_pi, Real.sin_two_pi, hper]
  knots := [0, 1]
  knots_ge_two := le_rfl
  knots_head := rfl
  knots_last := rfl
  knots_strictMono := by simp
  piecePos _ s := (p.r (2 * Real.pi * s) * Real.cos (2 * Real.pi * s),
    p.r (2 * Real.pi * s) * Real.sin (2 * Real.pi * s))
  piecePos_eq _ _ _ := rfl
  pieceVel _ s :=
    let θ := 2 * Real.pi * s
    (2 * Real.pi * (p.dr θ * Real.cos θ - p.r θ * Real.sin θ),
     2 * Real.pi * (p.dr θ * Real.sin θ + p.r θ * Real.cos θ))
  piece_hasDeriv _ s _ := by
    have harg : HasDerivAt (fun u => 2 * Real.pi * u) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hr' : HasDerivAt (fun u => p.r (2 * Real.pi * u)) (p.dr (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (p.hasDeriv (2 * Real.pi * s)).comp s harg
    have hc' : HasDerivAt (fun u => Real.cos (2 * Real.pi * u)) (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s harg
    have hs' : HasDerivAt (fun u => Real.sin (2 * Real.pi * u)) (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s harg
    exact ⟨(hr'.mul hc').congr_deriv (by ring), (hr'.mul hs').congr_deriv (by ring)⟩
  piece_contVel _ := by
    have h1 : Continuous (fun s : ℝ => p.dr (2 * Real.pi * s)) := p.cont_dr.comp (by fun_prop)
    have h2 : Continuous (fun s : ℝ => p.r (2 * Real.pi * s)) := p.cont_r.comp (by fun_prop)
    have hc : Continuous (fun s : ℝ => Real.cos (2 * Real.pi * s)) := by fun_prop
    have hs : Continuous (fun s : ℝ => Real.sin (2 * Real.pi * s)) := by fun_prop
    exact (((continuous_const.mul ((h1.mul hc).sub (h2.mul hs))).prodMk
      (continuous_const.mul ((h1.mul hs).add (h2.mul hc)))).continuousOn)
  piece_vel_ne_zero _ s _ h := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have h1' : p.dr (2 * Real.pi * s) * Real.cos (2 * Real.pi * s) -
        p.r (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) = 0 :=
      (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hpi
    have h2' : p.dr (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) +
        p.r (2 * Real.pi * s) * Real.cos (2 * Real.pi * s) = 0 :=
      (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hpi
    have hsq : p.dr (2 * Real.pi * s) ^ 2 + p.r (2 * Real.pi * s) ^ 2 = 0 := by
      linear_combination
        (p.dr (2 * Real.pi * s) * Real.cos (2 * Real.pi * s) -
          p.r (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) * h1' +
        (p.dr (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) +
          p.r (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) * h2' -
        (p.dr (2 * Real.pi * s) ^ 2 + p.r (2 * Real.pi * s) ^ 2) *
          Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have hpos : 0 < p.r (2 * Real.pi * s) ^ 2 := sq_pos_of_pos (p.pos _)
    nlinarith [sq_nonneg (p.dr (2 * Real.pi * s))]
  selfIntersections_subset_knots := by
    intro s₁ s₂ hs₁ hs₂ hne hpos
    exfalso
    have hx : p.r (2 * Real.pi * s₁) * Real.cos (2 * Real.pi * s₁) =
        p.r (2 * Real.pi * s₂) * Real.cos (2 * Real.pi * s₂) := congrArg Prod.fst hpos
    have hy : p.r (2 * Real.pi * s₁) * Real.sin (2 * Real.pi * s₁) =
        p.r (2 * Real.pi * s₂) * Real.sin (2 * Real.pi * s₂) := congrArg Prod.snd hpos
    have hr1 : 0 < p.r (2 * Real.pi * s₁) := p.pos _
    have hr2 : 0 < p.r (2 * Real.pi * s₂) := p.pos _
    have hsq : p.r (2 * Real.pi * s₁) ^ 2 = p.r (2 * Real.pi * s₂) ^ 2 := by
      calc p.r (2 * Real.pi * s₁) ^ 2
          = (p.r (2 * Real.pi * s₁) * Real.cos (2 * Real.pi * s₁)) ^ 2 +
              (p.r (2 * Real.pi * s₁) * Real.sin (2 * Real.pi * s₁)) ^ 2 := by
            linear_combination -(p.r (2 * Real.pi * s₁) ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s₁)
        _ = (p.r (2 * Real.pi * s₂) * Real.cos (2 * Real.pi * s₂)) ^ 2 +
              (p.r (2 * Real.pi * s₂) * Real.sin (2 * Real.pi * s₂)) ^ 2 := by rw [hx, hy]
        _ = p.r (2 * Real.pi * s₂) ^ 2 := by
            linear_combination (p.r (2 * Real.pi * s₂) ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s₂)
    have hreq : p.r (2 * Real.pi * s₁) = p.r (2 * Real.pi * s₂) := by nlinarith
    rw [hreq] at hx hy
    have hcos : Real.cos (2 * Real.pi * s₁) = Real.cos (2 * Real.pi * s₂) := mul_left_cancel₀ hr2.ne' hx
    have hsin : Real.sin (2 * Real.pi * s₁) = Real.sin (2 * Real.pi * s₂) := mul_left_cancel₀ hr2.ne' hy
    have hcos_sub : Real.cos (2 * Real.pi * (s₁ - s₂)) = 1 := by
      rw [mul_sub, Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have hdiff : |s₁ - s₂| < 1 := abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
    have habs_pos : 0 < |2 * Real.pi * (s₁ - s₂)| :=
      abs_pos.mpr (mul_ne_zero (by positivity) (sub_ne_zero.mpr hne))
    have habs_lt : |2 * Real.pi * (s₁ - s₂)| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hlt1 : Real.cos |2 * Real.pi * (s₁ - s₂)| < 1 := by
      rcases le_or_gt |2 * Real.pi * (s₁ - s₂)| Real.pi with hle | hgt
      · rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨habs_pos.le, hle⟩ habs_pos
      · have hsym : Real.cos (2 * Real.pi - |2 * Real.pi * (s₁ - s₂)|) =
            Real.cos |2 * Real.pi * (s₁ - s₂)| := by rw [Real.cos_two_pi_sub]
        rw [← hsym, ← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_abs, hcos_sub] at hlt1
    exact lt_irrefl 1 hlt1
  no_corner_on_crossing i h := by
    rcases h with ⟨j, hne, _⟩
    exact absurd (Fin.ext (by
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_cons, List.length_nil] at hi hj; omega)) hne
  no_cusp i := by
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by
      have hlt := i.isLt; simp only [List.length_cons, List.length_nil] at hlt
      change i.1 = 0; omega)
    subst hi
    have hper_r : p.r (2 * Real.pi) = p.r 0 := by simpa using p.periodic 0
    have hper_dr : p.dr (2 * Real.pi) = p.dr 0 := by simpa using p.dr_periodic 0
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.zero_mod,
      List.getElem_cons_zero, List.getElem_cons_succ, mul_zero, Real.sin_zero, mul_one,
      Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, sub_zero, zero_add, hper_r, hper_dr]
    intro heq
    have h2nd := congrArg Prod.snd heq
    have hpos_r : 0 < 2 * Real.pi * p.r 0 := mul_pos (by positivity) (p.pos 0)
    have hvc : vecToComplex (-(2 * Real.pi * p.dr 0), -(2 * Real.pi * p.r 0)) =
        -vecToComplex (2 * Real.pi * p.dr 0, 2 * Real.pi * p.r 0) := by
      apply Complex.ext <;> simp [vecToComplex]
    have hn_pos : 0 < ‖vecToComplex (2 * Real.pi * p.dr 0, 2 * Real.pi * p.r 0)‖ := by
      rw [norm_pos_iff]
      intro h0
      have := congrArg Complex.im h0
      simp only [vecToComplex, Complex.zero_im] at this
      linarith
    simp only [unitTangent, hvc, norm_neg, neg_div] at h2nd
    have hdiv_pos : 0 < (2 * Real.pi * p.r 0) /
        ‖vecToComplex (2 * Real.pi * p.dr 0, 2 * Real.pi * p.r 0)‖ := div_pos hpos_r hn_pos
    linarith
  transverse_crossings i j hne _ :=
    absurd (Fin.ext (by
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_cons, List.length_nil] at hi hj; omega)) hne

/-- Unique edge of `p.toImmersedLoop`. -/
def edge0 : p.toImmersedLoop.Edge :=
  ⟨0, p.toImmersedLoop.numPieces_pos⟩

lemma edge_eq_edge0 (e : p.toImmersedLoop.Edge) : e = p.edge0 := by
  apply Fin.ext
  have hlt : e.1 < 1 := e.isLt
  change e.1 = 0
  omega

lemma arcGreen_eq_area :
    arcGreenIntegral (p.toImmersedLoop.toPlaneGraph.arc p.edge0) = p.area := by
  unfold arcGreenIntegral area
  congr 1
  have hrew : ∀ s : ℝ,
      ((p.toImmersedLoop.toPlaneGraph.arc p.edge0).pos s).1 *
        ((p.toImmersedLoop.toPlaneGraph.arc p.edge0).vel s).2 -
      ((p.toImmersedLoop.toPlaneGraph.arc p.edge0).pos s).2 *
        ((p.toImmersedLoop.toPlaneGraph.arc p.edge0).vel s).1 =
      (p.r (2 * Real.pi * s)) ^ 2 * (2 * Real.pi) := fun s => by
    simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, edge0, toImmersedLoop, List.getElem_cons_zero,
      List.getElem_cons_succ, sub_zero, zero_add, mul_one, one_mul]
    linear_combination (2 * Real.pi * p.r (2 * Real.pi * s) ^ 2) *
      Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [intervalIntegral.integral_congr fun s _ => hrew s]
  have hchg := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
    (f := fun s => 2 * Real.pi * s) (f' := fun _ => 2 * Real.pi)
    (g := fun θ => (p.r θ) ^ 2)
    (fun s _ => by simpa using (hasDerivAt_id s).const_mul (2 * Real.pi))
    continuousOn_const
    (p.cont_r.pow 2).continuousOn
  simpa [Function.comp_def, mul_zero, mul_one] using hchg

lemma toPlaneGraph_φ : p.toImmersedLoop.toPlaneGraph.φ = 1 := by
  let G := p.toImmersedLoop.toPlaneGraph
  have hσ_swap : ∀ d : p.toImmersedLoop.Edge × Bool, G.σ_ccw d = G.α d := by
    have hdv : ∀ d : p.toImmersedLoop.Edge × Bool,
        G.dartVertex d = G.dartVertex (p.edge0, true) := fun ⟨e, b⟩ => by
      rw [p.edge_eq_edge0 e]
      cases b
      · change p.toImmersedLoop.vertexOfKnot (p.toImmersedLoop.nextPiece p.edge0) =
          p.toImmersedLoop.vertexOfKnot p.edge0
        congr 1; exact p.edge_eq_edge0 _
      · rfl
    have hmem : ∀ d : p.toImmersedLoop.Edge × Bool,
        d ∈ G.fiberList (G.dartVertex (p.edge0, true)) := fun d =>
      (G.mem_fiberList_iff _ _).mpr (hdv d)
    have hlen : (G.fiberList (G.dartVertex (p.edge0, true))).length = 2 := by
      have hcard := List.toFinset_card_of_nodup (G.fiberList_nodup (G.dartVertex (p.edge0, true)))
      have hto : (G.fiberList (G.dartVertex (p.edge0, true))).toFinset = Finset.univ := by
        ext d; simp [hmem d]
      rw [hto, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
      have hnp : p.toImmersedLoop.numPieces = 1 := rfl
      omega
    intro d
    change cycleOfList (G.fiberList (G.dartVertex d)) d = G.α d
    rw [hdv d]
    set L := G.fiberList (G.dartVertex (p.edge0, true))
    have hnd := G.fiberList_nodup (G.dartVertex (p.edge0, true))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem d)
    rw [cycleOfList_getElem hnd i hi]
    have hne : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) ≠ L[i]'hi := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      rw [hlen] at hidx hi
      omega
    rcases h1 : L[i]'hi with ⟨e₁, b₁⟩
    rcases h2 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) with ⟨e₂, b₂⟩
    have he1 : e₁ = p.edge0 := p.edge_eq_edge0 e₁
    have he2 : e₂ = p.edge0 := p.edge_eq_edge0 e₂
    subst he1; subst he2
    cases b₁ <;> cases b₂ <;> simp_all
  exact Equiv.ext fun d => by
    change G.σ (G.α d) = d
    rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq]
    exact (hσ_swap d).symm

/-- Inner bounded face of `p.toImmersedLoop`. -/
def innerFace : p.toImmersedLoop.toPlaneGraph.Face :=
  permOrbitMk p.toImmersedLoop.toPlaneGraph.φ (p.edge0, true)

/-- Outer unbounded face of `p.toImmersedLoop`. -/
def outerFace : p.toImmersedLoop.toPlaneGraph.Face :=
  permOrbitMk p.toImmersedLoop.toPlaneGraph.φ (p.edge0, false)

lemma faceSignedArea_innerFace :
    p.toImmersedLoop.toPlaneGraph.faceSignedArea p.innerFace = p.area := by
  classical
  unfold EmbeddedPiecewiseC1Graph.faceSignedArea innerFace
  have hfilt : Finset.univ.filter (fun d' : p.toImmersedLoop.Edge × Bool =>
      permOrbitMk p.toImmersedLoop.toPlaneGraph.φ d' =
        permOrbitMk p.toImmersedLoop.toPlaneGraph.φ (p.edge0, true)) = {(p.edge0, true)} := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permOrbitMk_eq_iff, permReach]
    rw [p.toPlaneGraph_φ]
    simp
  rw [hfilt, Finset.sum_singleton]
  exact p.arcGreen_eq_area

lemma card_vertex : Fintype.card p.toImmersedLoop.Vertex = 1 := by
  have hsub : Subsingleton p.toImmersedLoop.Vertex := ⟨fun a b => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp b.2
    have hij : i = j := (p.edge_eq_edge0 i).trans (p.edge_eq_edge0 j).symm
    exact Subtype.ext (hi.symm.trans (hij ▸ hj))⟩
  exact Fintype.card_eq_one_iff.mpr ⟨p.toImmersedLoop.vertexOfKnot p.edge0, fun x => Subsingleton.elim x _⟩

lemma card_edge : Fintype.card p.toImmersedLoop.Edge = 1 := by
  rw [Fintype.card_fin]; rfl

lemma card_face : Nat.card p.toImmersedLoop.toPlaneGraph.Face = 2 := by
  rw [natCard_permOrbit_of_label p.toImmersedLoop.toPlaneGraph.φ id Function.surjective_id
    (fun d => by change p.toImmersedLoop.toPlaneGraph.φ d = d; rw [p.toPlaneGraph_φ]; rfl)
    (fun _ _ h => ⟨0, h⟩), Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rfl

/-- **Automatic Planar Map for Every Star-Shaped `C¹` Loop:**
proves `V = 1, E = 1, F = 2` (`1 - 1 + 2 = 2`) and strict positivity of `faceSignedArea innerFace`
automatically for every `StarShapedRadialProfile`. -/
def toPlanarMap :
    PlanarPiecewiseC1Map p.toImmersedLoop.Vertex p.toImmersedLoop.Edge where
  toEmbeddedPiecewiseC1Graph := p.toImmersedLoop.toPlaneGraph
  euler_planar := by
    rw [p.card_vertex, p.card_edge, p.card_face]; norm_num
  outerFace := p.outerFace
  boundedFace_area_pos := by
    intro f hf
    obtain ⟨⟨e, b⟩, rfl⟩ := permOrbitMk_surjective _ f
    rw [p.edge_eq_edge0 e] at hf ⊢
    cases b
    · exact absurd rfl hf
    · rw [← innerFace, p.faceSignedArea_innerFace]; exact p.area_pos

/-! ### 3. All-`k` Winding Biane/Laguerre Large-`N` Master-Field Limits -/

/-- The `k`-times wound closed cycle tracing `γ_r` `k` times counterclockwise. -/
def kWindingWalk (k : ℕ) : List (p.toImmersedLoop.Edge × Bool) :=
  List.replicate k (p.edge0, true)

lemma kWindingWalk_isClosedCycle (k : ℕ) :
    p.toImmersedLoop.toPlaneGraph.IsClosedCycle (p.toImmersedLoop.vertexOfKnot p.edge0) (p.kWindingWalk k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨rfl, ?_⟩
    change p.toImmersedLoop.toPlaneGraph.IsDartWalk
      (p.toImmersedLoop.vertexOfKnot (p.toImmersedLoop.nextPiece p.edge0)) _ _
    rw [p.edge_eq_edge0 (p.toImmersedLoop.nextPiece p.edge0)]
    exact ih

/-- **All-`k` Winding Biane/Laguerre Large-`N` Master-Field Theorem for Arbitrary Star-Shaped Loops:**
for EVERY positive `2π`-periodic `C¹` profile `p` and EVERY winding number `k : ℕ`,
`⟨W_{γ_r^k}⟩_N → bianeMoment k (p.area)` as `N → ∞` for both `U(N)` and `SU(N)`. -/
theorem kWinding_masterField_limit (k : ℕ) :
    let P := p.toPlanarMap
    let C := p.kWindingWalk k
    P.masterField C = bianeMoment k p.area ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [C]) atTop (nhds (bianeMoment k p.area : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [C] else 0)
      atTop (nhds (bianeMoment k p.area : ℂ)) := by
  classical
  intro P C
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  have hF : M.numFaces = 2 := by rw [P.numFaces_eq]; exact p.card_face
  let i₀ : Fin (M.numFaces - 1) := ⟨0, by omega⟩
  have hpeel : (M.peeledFace i₀).1 = p.innerFace := by
    have hne := (M.peeledFace i₀).2
    obtain ⟨⟨e, b⟩, hd⟩ := permOrbitMk_surjective p.toImmersedLoop.toPlaneGraph.φ (M.peeledFace i₀).1
    rw [p.edge_eq_edge0 e] at hd
    cases b
    · exact absurd hd.symm hne
    · exact hd.symm
  have hanch : M.peeledAnchorDart i₀ = (p.edge0, true) := by
    have hfa := M.faceOf_peeledAnchorDart i₀
    rw [hpeel] at hfa
    rcases (permOrbitMk_eq_iff p.toImmersedLoop.toPlaneGraph.φ).mp hfa with ⟨n, hn⟩
    rw [p.toPlaneGraph_φ, one_pow] at hn
    exact hn
  have hper : permPeriod M.φ (p.edge0, true) = 1 := by
    have h1 : 0 < 1 ∧ (M.φ ^ 1) (p.edge0, true) = (p.edge0, true) := by
      change 0 < 1 ∧ (p.toImmersedLoop.toPlaneGraph.φ ^ 1) (p.edge0, true) = (p.edge0, true)
      rw [p.toPlaneGraph_φ, one_pow]; exact ⟨zero_lt_one, rfl⟩
    exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ 1 h1) (permPeriod_pos _ _)
  have hsuf : Γ.faceSuffix i₀ = [] := by
    change extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
      (((List.range (permPeriod M.φ (M.peeledAnchorDart i₀) - 1)).map _).map _) = []
    rw [hanch, hper]; rfl
  have hnt : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf (p.edge0, true))) = false := by
    change M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf (p.edge0, true))) = false
    rw [← hanch]; unfold CombinatorialPlanarMap.isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart,
      decide_eq_false (M.peeledNonTree i₀).2]
  have hidx : Γ.nonTreeEdge.symm ⟨M.edgeEquiv (M.edgeOf (p.edge0, true)), hnt⟩ = i₀ := by
    apply Γ.nonTreeEdge.injective
    rw [Γ.nonTreeEdge.apply_symm_apply]
    apply Subtype.ext
    change M.edgeEquiv (M.edgeOf (p.edge0, true)) = (M.nonTreeEdgeEquiv i₀).1
    rw [M.nonTreeEdgeEquiv_val, ← hanch]
    exact congrArg M.edgeEquiv (M.edgeOf_peeledAnchorDart i₀)
  have hntWord : Γ.nonTreeToFaceWord i₀ = [(i₀, Γ.faceSign i₀)] := by
    rw [Γ.nonTreeToFaceWord_eq i₀, show Γ.facePrefix i₀ = [] from rfl, hsuf]
    cases Γ.faceSign i₀ <;> rfl
  have hsign : Γ.faceSign i₀ = M.dartDir (p.edge0, true) := by rw [← hanch]; rfl
  have hstep : Γ.loopToFaceWord [M.dartToFinStep (p.edge0, true)] = [(i₀, true)] := by
    unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
    rw [extractNonTree, dif_pos hnt, extractNonTree, hidx, Γ.expandNonTreeWord_cons,
      Γ.expandNonTreeWord_nil, List.append_nil, hntWord, ← hsign]
    cases Γ.faceSign i₀ <;> rfl
  have hword : Γ.loopToFaceWord (P.cycleToFinWalk C) = List.replicate k (i₀, true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change Γ.loopToFaceWord ([M.dartToFinStep (p.edge0, true)] ++ P.cycleToFinWalk (p.kWindingWalk k)) = _
      rw [Γ.loopToFaceWord_append, hstep, ih]; rfl
  have harea : Γ.area i₀ = p.area := by
    change p.toImmersedLoop.toPlaneGraph.faceSignedArea (M.peeledFace i₀).1 = p.area
    rw [hpeel, p.faceSignedArea_innerFace]
  have hmf : P.masterField C = bianeMoment k p.area := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk C)) Γ.area = _
    rw [hword, levyMasterField_replicate_eq_bianeMoment, harea]
  have hlim := (P.driver_reduction_and_levy_factorization [C]
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, p.kWindingWalk_isClosedCycle k⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  exact ⟨hmf, hlim.1, hlim.2⟩

end StarShapedRadialProfile

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
