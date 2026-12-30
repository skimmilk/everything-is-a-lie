/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PlaneRegionArea

/-!
# Curved `C¹` Immersed Witness (a): Simple Closed Circle of Arbitrary Area `t > 0`

Constructs the first mandatory smooth immersed witness purely from its `ℝ²` parametrization
(zero graph or rotation-system input):

- **`circleImmersedLoop t ht`:** circle of radius `R = √(t / π)` enclosing arbitrary area `t > 0`
  (specializing to the unit circle at `t = π`).
- **`circlePlanarMap t ht`:** induced planar map (`V = 1, E = 1, F = 2`, `1 - 1 + 2 = 2`) with
  inner face boundary-integral area `t`.
- **`circleFaceEnclosure t ht`:** certifies that the open disk `Ω_in = {p | x² + y² < t / π}` has
  topological boundary `frontier Ω_in = faceBoundaryImage innerFace` and exact 2D Lebesgue measure
  `volume Ω_in = ENNReal.ofReal t`.
- **`circleImmersedLoop_masterField_limit t ht`:** proves `⟨W_γ⟩_N → exp(-t / 2)` as `N → ∞` for
  both `U(N)` and `SU(N)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction

noncomputable section

/-- Simple closed circle of arbitrary positive enclosed area `t > 0` (radius `R = √(t / π)`),
constructed purely as an `ImmersedPiecewiseC1Loop` with zero graph or rotation-system input. -/
def circleImmersedLoop (t : ℝ) (ht : 0 < t) : ImmersedPiecewiseC1Loop where
  pos s :=
    let R := Real.sqrt (t / Real.pi)
    (R * Real.cos (2 * Real.pi * s), R * Real.sin (2 * Real.pi * s))
  closed := by simp [Real.cos_two_pi, Real.sin_two_pi]
  knots := [0, 1]
  knots_ge_two := le_rfl
  knots_head := rfl
  knots_last := rfl
  knots_strictMono := by simp
  piecePos _ s :=
    let R := Real.sqrt (t / Real.pi)
    (R * Real.cos (2 * Real.pi * s), R * Real.sin (2 * Real.pi * s))
  piecePos_eq _ _ _ := rfl
  pieceVel _ s :=
    let R := Real.sqrt (t / Real.pi)
    (-(2 * Real.pi * R) * Real.sin (2 * Real.pi * s),
      (2 * Real.pi * R) * Real.cos (2 * Real.pi * s))
  piece_hasDeriv _ s _ := by
    have harg : HasDerivAt (fun u => 2 * Real.pi * u) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    exact ⟨((Real.hasDerivAt_cos _).comp s harg).const_mul _ |>.congr_deriv (by ring),
      ((Real.hasDerivAt_sin _).comp s harg).const_mul _ |>.congr_deriv (by ring)⟩
  piece_contVel _ := by fun_prop
  piece_vel_ne_zero _ s _ h := by
    have hR : 0 < Real.sqrt (t / Real.pi) := Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have hsq : (2 * Real.pi * Real.sqrt (t / Real.pi)) ^ 2 = 0 := by
      linear_combination -(2 * Real.pi * Real.sqrt (t / Real.pi)) * Real.sin (2 * Real.pi * s) * h1 +
        (2 * Real.pi * Real.sqrt (t / Real.pi)) * Real.cos (2 * Real.pi * s) * h2 -
        (2 * Real.pi * Real.sqrt (t / Real.pi)) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have hpos : 0 < (2 * Real.pi * Real.sqrt (t / Real.pi)) ^ 2 := by positivity
    linarith
  selfIntersections_subset_knots := by
    intro s₁ s₂ hs₁ hs₂ hne hpos
    exfalso
    have hR : Real.sqrt (t / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)).ne'
    have hcos : Real.cos (2 * Real.pi * s₁) = Real.cos (2 * Real.pi * s₂) :=
      mul_left_cancel₀ hR (congrArg Prod.fst hpos)
    have hsin : Real.sin (2 * Real.pi * s₁) = Real.sin (2 * Real.pi * s₂) :=
      mul_left_cancel₀ hR (congrArg Prod.snd hpos)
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
    have hR : 0 < Real.sqrt (t / Real.pi) := Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)
    have hc : 0 < 2 * Real.pi * Real.sqrt (t / Real.pi) := by positivity
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add,
      Nat.zero_mod, List.getElem_cons_zero, List.getElem_cons_succ, mul_zero, Real.sin_zero,
      mul_one, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, neg_zero]
    have h1 : unitTangent (0, 2 * Real.pi * Real.sqrt (t / Real.pi)) = unitTangent (0, 1) := by
      simpa [mul_zero, mul_one] using unitTangent_scale_pos hc (0, 1)
    have h2 : unitTangent (0, -(2 * Real.pi * Real.sqrt (t / Real.pi))) = unitTangent (0, -1) := by
      simpa [mul_zero, mul_neg, mul_one] using unitTangent_scale_pos hc (0, -1)
    rw [h1, h2]
    intro heq
    have h2nd := congrArg Prod.snd heq
    simp only [unitTangent, vecToComplex, Complex.norm_def, Complex.normSq_apply] at h2nd
    norm_num at h2nd
  transverse_crossings i j hne _ :=
    absurd (Fin.ext (by
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_cons, List.length_nil] at hi hj; omega)) hne

lemma circleImmersedLoop_numPieces (t : ℝ) (ht : 0 < t) :
    (circleImmersedLoop t ht).numPieces = 1 := rfl

/-- Unique edge of `circleImmersedLoop t ht`. -/
def circleEdge0 (t : ℝ) (ht : 0 < t) : (circleImmersedLoop t ht).Edge :=
  ⟨0, (circleImmersedLoop t ht).numPieces_pos⟩

lemma circleEdge_eq_zero {t : ℝ} {ht : 0 < t} (e : (circleImmersedLoop t ht).Edge) :
    e = circleEdge0 t ht := by
  apply Fin.ext
  have hlt : e.1 < 1 := e.isLt
  change e.1 = 0
  omega

lemma circleImmersedLoop_arcGreen (t : ℝ) (ht : 0 < t) :
    arcGreenIntegral ((circleImmersedLoop t ht).toPlaneGraph.arc (circleEdge0 t ht)) = t := by
  unfold arcGreenIntegral
  have hconst : ∀ s : ℝ,
      (((circleImmersedLoop t ht).toPlaneGraph.arc (circleEdge0 t ht)).pos s).1 *
        (((circleImmersedLoop t ht).toPlaneGraph.arc (circleEdge0 t ht)).vel s).2 -
      (((circleImmersedLoop t ht).toPlaneGraph.arc (circleEdge0 t ht)).pos s).2 *
        (((circleImmersedLoop t ht).toPlaneGraph.arc (circleEdge0 t ht)).vel s).1 = 2 * t := by
    intro s
    simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, circleEdge0, circleImmersedLoop, List.getElem_cons_zero,
      List.getElem_cons_succ, sub_zero, zero_add, mul_one, one_mul]
    have hsq : Real.sqrt (t / Real.pi) ^ 2 = t / Real.pi :=
      Real.sq_sqrt (div_pos ht Real.pi_pos).le
    have h1 : (Real.sqrt (t / Real.pi) * Real.cos (2 * Real.pi * s)) *
        (2 * Real.pi * Real.sqrt (t / Real.pi) * Real.cos (2 * Real.pi * s)) -
      (Real.sqrt (t / Real.pi) * Real.sin (2 * Real.pi * s)) *
        (-(2 * Real.pi * Real.sqrt (t / Real.pi)) * Real.sin (2 * Real.pi * s)) =
      2 * Real.pi * (Real.sqrt (t / Real.pi) ^ 2) *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) := by ring
    rw [h1, hsq, Real.sin_sq_add_cos_sq, mul_one]
    field_simp [Real.pi_pos.ne']
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring

lemma circleImmersedLoop_φ (t : ℝ) (ht : 0 < t) :
    (circleImmersedLoop t ht).toPlaneGraph.φ = 1 := by
  let G := (circleImmersedLoop t ht).toPlaneGraph
  let e0 := circleEdge0 t ht
  have hσ_swap : ∀ d : (circleImmersedLoop t ht).Edge × Bool, G.σ_ccw d = G.α d := by
    have hdv : ∀ d : (circleImmersedLoop t ht).Edge × Bool,
        G.dartVertex d = G.dartVertex (e0, true) := fun ⟨e, b⟩ => by
      rw [circleEdge_eq_zero e]
      cases b
      · change (circleImmersedLoop t ht).vertexOfKnot ((circleImmersedLoop t ht).nextPiece e0) =
          (circleImmersedLoop t ht).vertexOfKnot e0
        congr 1; exact circleEdge_eq_zero _
      · rfl
    have hmem : ∀ d : (circleImmersedLoop t ht).Edge × Bool,
        d ∈ G.fiberList (G.dartVertex (e0, true)) := fun d =>
      (G.mem_fiberList_iff _ _).mpr (hdv d)
    have hlen : (G.fiberList (G.dartVertex (e0, true))).length = 2 := by
      have hcard := List.toFinset_card_of_nodup (G.fiberList_nodup (G.dartVertex (e0, true)))
      have hto : (G.fiberList (G.dartVertex (e0, true))).toFinset = Finset.univ := by
        ext d; simp [hmem d]
      rw [hto, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
      have hnp : (circleImmersedLoop t ht).numPieces = 1 := rfl
      omega
    intro d
    change cycleOfList (G.fiberList (G.dartVertex d)) d = G.α d
    rw [hdv d]
    set L := G.fiberList (G.dartVertex (e0, true))
    have hnd := G.fiberList_nodup (G.dartVertex (e0, true))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem d)
    rw [cycleOfList_getElem hnd i hi]
    have hne : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) ≠ L[i]'hi := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      rw [hlen] at hidx hi
      omega
    rcases h1 : L[i]'hi with ⟨e₁, b₁⟩
    rcases h2 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) with ⟨e₂, b₂⟩
    have he1 : e₁ = e0 := circleEdge_eq_zero e₁
    have he2 : e₂ = e0 := circleEdge_eq_zero e₂
    subst he1; subst he2
    cases b₁ <;> cases b₂ <;> simp_all
  exact Equiv.ext fun d => by
    change G.σ (G.α d) = d
    rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq]
    exact (hσ_swap d).symm

lemma circleImmersedLoop_innerArea (t : ℝ) (ht : 0 < t) :
    (circleImmersedLoop t ht).toPlaneGraph.faceSignedArea
      (permOrbitMk (circleImmersedLoop t ht).toPlaneGraph.φ (circleEdge0 t ht, true)) = t := by
  classical
  unfold EmbeddedPiecewiseC1Graph.faceSignedArea
  have hfilt : Finset.univ.filter (fun d' : (circleImmersedLoop t ht).Edge × Bool =>
      permOrbitMk (circleImmersedLoop t ht).toPlaneGraph.φ d' =
        permOrbitMk (circleImmersedLoop t ht).toPlaneGraph.φ (circleEdge0 t ht, true)) =
      {(circleEdge0 t ht, true)} := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permOrbitMk_eq_iff, permReach]
    rw [circleImmersedLoop_φ t ht]
    simp
  rw [hfilt, Finset.sum_singleton]
  exact circleImmersedLoop_arcGreen t ht

/-- Canonical `PlanarPiecewiseC1Map` constructed from `circleImmersedLoop t ht` (`1 - 1 + 2 = 2`). -/
def circlePlanarMap (t : ℝ) (ht : 0 < t) :
    PlanarPiecewiseC1Map (circleImmersedLoop t ht).Vertex (circleImmersedLoop t ht).Edge where
  toEmbeddedPiecewiseC1Graph := (circleImmersedLoop t ht).toPlaneGraph
  euler_planar := by
    let G := (circleImmersedLoop t ht).toPlaneGraph
    have hV : Fintype.card (circleImmersedLoop t ht).Vertex = 1 := by
      have hsub : Subsingleton (circleImmersedLoop t ht).Vertex := ⟨fun a b => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.2
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp b.2
        have hij : i = j := (circleEdge_eq_zero i).trans (circleEdge_eq_zero j).symm
        exact Subtype.ext (hi.symm.trans (hij ▸ hj))⟩
      exact Fintype.card_eq_one_iff.mpr ⟨(circleImmersedLoop t ht).vertexOfKnot (circleEdge0 t ht),
        fun x => Subsingleton.elim x _⟩
    have hE : Fintype.card (circleImmersedLoop t ht).Edge = 1 := by
      rw [Fintype.card_fin, circleImmersedLoop_numPieces]
    have hF : Nat.card G.Face = 2 := by
      rw [natCard_permOrbit_of_label G.φ id Function.surjective_id
        (fun d => by change G.φ d = d; rw [circleImmersedLoop_φ t ht]; rfl) (fun _ _ h => ⟨0, h⟩),
        Fintype.card_prod, Fintype.card_fin, circleImmersedLoop_numPieces, Fintype.card_bool]
    change (Fintype.card _ : ℤ) - (Fintype.card _ : ℤ) + (Nat.card G.Face : ℤ) = 2
    rw [hV, hE, hF]; norm_num
  outerFace := permOrbitMk (circleImmersedLoop t ht).toPlaneGraph.φ (circleEdge0 t ht, false)
  boundedFace_area_pos := by
    intro f hf
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective _ f
    rcases d with ⟨e, b⟩
    rw [circleEdge_eq_zero e] at hf ⊢
    cases b
    · exact absurd rfl hf
    · rw [circleImmersedLoop_innerArea t ht]; exact ht

/-- **Per-Face Geometric Enclosure for the Circle:** the open disk `Ω_in = {p | x² + y² < t / π}`
has `frontier Ω_in = faceBoundaryImage innerFace` and exact 2D Lebesgue measure `t`. -/
def circleFaceEnclosure (t : ℝ) (ht : 0 < t) :
    (circleImmersedLoop t ht).toPlaneGraph.FaceEnclosure
      (permOrbitMk (circleImmersedLoop t ht).toPlaneGraph.φ (circleEdge0 t ht, true)) := by
  let R := Real.sqrt (t / Real.pi)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)
  have hR_sq : R ^ 2 = t / Real.pi := Real.sq_sqrt (div_pos ht Real.pi_pos).le
  let h : ℝ → ℝ := fun x => Real.sqrt (R ^ 2 - x ^ 2)
  have hh_cont : ContinuousOn h (Set.Icc (-R) R) := by fun_prop
  have hh_pos : ∀ x ∈ Set.Ioo (-R) R, 0 < h x := fun x hx =>
    Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  refine ⟨symRegion (-R) R h, isOpen_symRegion (hh_cont.mono Set.Ioo_subset_Icc_self), ?_, ?_⟩
  · rw [frontier_symRegion (by linarith) hh_cont (by simp [h]) (by simp [h]) hh_pos]
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro ⟨hx, hy⟩
      have hsq : x ^ 2 + y ^ 2 = R ^ 2 := by
        have hnn : 0 ≤ R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
        rcases hy with rfl | rfl <;> (simp only [h, neg_sq, Real.sq_sqrt hnn]; ring)
      refine ⟨(circleEdge0 t ht, true), rfl, ?_⟩
      let θ := Complex.arg ⟨x, y⟩
      let s := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
      have hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [s]; split_ifs with h0
        · exact ⟨div_nonneg h0 (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
        · exact ⟨div_nonneg (by linarith [hθ.1]) (by positivity),
            (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
      refine ⟨s, hs_mem, ?_⟩
      have hnorm : ‖(⟨x, y⟩ : ℂ)‖ = R := by
        rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hsq, Real.sqrt_sq hR_pos.le]
      have hpolar := Complex.norm_mul_cos_add_sin_mul_I (⟨x, y⟩ : ℂ)
      rw [hnorm, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hpolar
      have hre : R * Real.cos θ = x := by
        have := congrArg Complex.re hpolar
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, mul_zero, sub_zero,
          zero_mul, add_zero, mul_one] at this
        exact this
      have him : R * Real.sin θ = y := by
        have := congrArg Complex.im hpolar
        simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_im, mul_zero, sub_zero,
          zero_mul, add_zero, zero_add, mul_one] at this
        exact this
      have hcs : Real.cos (2 * Real.pi * s) = Real.cos θ ∧ Real.sin (2 * Real.pi * s) = Real.sin θ := by
        dsimp only [s]; split_ifs
        · have heq : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp [Real.pi_pos.ne']
          rw [heq]; exact ⟨rfl, rfl⟩
        · have heq : 2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi)) = θ + 2 * Real.pi := by
            field_simp [Real.pi_pos.ne']
          rw [heq, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩
      simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, ImmersedPiecewiseC1Loop.toPlaneGraph,
        ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
        ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, circleEdge0,
        circleImmersedLoop, List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add,
        mul_one]
      exact Prod.ext (by rw [hcs.1, hre]) (by rw [hcs.2, him])
    · rintro ⟨d, hd, s, _, hpos⟩
      have hd_eq : d = (circleEdge0 t ht, true) := by
        rw [permOrbitMk_eq_iff] at hd
        rcases hd with ⟨n, hn⟩
        simpa [circleImmersedLoop_φ t ht] using hn
      subst hd_eq
      simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, ImmersedPiecewiseC1Loop.toPlaneGraph,
        ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
        ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, circleEdge0,
        circleImmersedLoop, List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add,
        mul_one] at hpos
      have hx_eq : x = R * Real.cos (2 * Real.pi * s) := (congrArg Prod.fst hpos).symm
      have hy_eq : y = R * Real.sin (2 * Real.pi * s) := (congrArg Prod.snd hpos).symm
      have hx_mem : x ∈ Set.Icc (-R) R :=
        ⟨by rw [hx_eq]; nlinarith [Real.neg_one_le_cos (2 * Real.pi * s)],
         by rw [hx_eq]; nlinarith [Real.cos_le_one (2 * Real.pi * s)]⟩
      have hsq : R ^ 2 - x ^ 2 = (R * Real.sin (2 * Real.pi * s)) ^ 2 := by
        rw [hx_eq]; linear_combination -(R ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      refine ⟨hx_mem, ?_⟩
      rw [hy_eq]; dsimp only [h]; rw [hsq, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (R * Real.sin (2 * Real.pi * s)) with hnn | hneg
      · left; exact (abs_of_nonneg hnn).symm
      · right; rw [abs_of_neg hneg, neg_neg]
  · rw [volume_symRegion (by linarith) hh_cont (fun x hx => (hh_pos x hx).le),
      circleImmersedLoop_innerArea t ht]
    congr 1
    rw [show ∫ x in (-R)..R, h x = Real.pi * R ^ 2 / 2 from integral_sqrt_sq_sub_sq_radius hR_pos.le,
      hR_sq]
    field_simp [Real.pi_pos.ne']

/-- **Headline Witness (a): Simple Closed Circle of Arbitrary Area `t > 0`** — proves directly as
`U(N)` and `SU(N)` large-`N` limits that `⟨W_γ⟩_N → exp(-t / 2)` as `N → ∞`. -/
theorem circleImmersedLoop_masterField_limit (t : ℝ) (ht : 0 < t) :
    let γ := circleImmersedLoop t ht
    let P := circlePlanarMap t ht
    P.masterField γ.canonicalWalk = Real.exp (-t / 2) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop (nhds (Real.exp (-t / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds (Real.exp (-t / 2) : ℂ)) := by
  intro γ P
  have hF : P.toCombinatorialPlanarMap.numFaces = 2 := by
    rw [P.numFaces_eq]
    change Nat.card (PermOrbit (circleImmersedLoop t ht).toPlaneGraph.φ) = 2
    rw [natCard_permOrbit_of_label (circleImmersedLoop t ht).toPlaneGraph.φ id Function.surjective_id
      (fun d => by change (circleImmersedLoop t ht).toPlaneGraph.φ d = d; rw [circleImmersedLoop_φ t ht]; rfl)
      (fun _ _ h => ⟨0, h⟩), Fintype.card_prod, Fintype.card_fin, circleImmersedLoop_numPieces,
      Fintype.card_bool]
  let i₀ : Fin (P.toCombinatorialPlanarMap.numFaces - 1) := ⟨0, by omega⟩
  have hpeel : (P.toCombinatorialPlanarMap.peeledFace i₀).1 =
      permOrbitMk γ.toPlaneGraph.φ (circleEdge0 t ht, true) := by
    have hne := (P.toCombinatorialPlanarMap.peeledFace i₀).2
    obtain ⟨d, hd⟩ := permOrbitMk_surjective γ.toPlaneGraph.φ (P.toCombinatorialPlanarMap.peeledFace i₀).1
    rcases d with ⟨e, b⟩
    rw [circleEdge_eq_zero e] at hd
    cases b
    · exact absurd hd.symm hne
    · exact hd.symm
  have hanch : P.toCombinatorialPlanarMap.peeledAnchorDart i₀ = (circleEdge0 t ht, true) := by
    have hfa := P.toCombinatorialPlanarMap.faceOf_peeledAnchorDart i₀
    rw [hpeel] at hfa
    rcases (permOrbitMk_eq_iff (circleImmersedLoop t ht).toPlaneGraph.φ).mp hfa with ⟨n, hn⟩
    rw [circleImmersedLoop_φ t ht, one_pow] at hn
    exact hn
  have horb : permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
      (P.toCombinatorialPlanarMap.peeledAnchorDart i₀) = γ.canonicalWalk := by
    rw [hanch]
    have hper : permPeriod P.toEmbeddedPiecewiseC1Graph.φ (circleEdge0 t ht, true) = 1 := by
      have h1 : 0 < 1 ∧ (P.toEmbeddedPiecewiseC1Graph.φ ^ 1) (circleEdge0 t ht, true) =
          (circleEdge0 t ht, true) := by
        change 0 < 1 ∧ ((circleImmersedLoop t ht).toPlaneGraph.φ ^ 1) (circleEdge0 t ht, true) =
          (circleEdge0 t ht, true)
        rw [circleImmersedLoop_φ t ht, one_pow]; exact ⟨zero_lt_one, rfl⟩
      exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ 1 h1) (permPeriod_pos _ _)
    unfold permOrbitList ImmersedPiecewiseC1Loop.canonicalWalk
    rw [hper]
    change [(circleEdge0 t ht, true)] = (List.finRange γ.numPieces).map fun i => (i, true)
    have hfr : List.finRange γ.numPieces = [circleEdge0 t ht] := by
      apply List.ext_getElem
      · rw [List.length_finRange, List.length_singleton]; exact circleImmersedLoop_numPieces t ht
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0; rfl
    rw [hfr]; rfl
  have harea : P.toPlanarGraph.area i₀ = t := by
    change γ.toPlaneGraph.faceSignedArea (P.toCombinatorialPlanarMap.peeledFace i₀).1 = t
    rw [hpeel, circleImmersedLoop_innerArea t ht]
  have hmf : P.masterField γ.canonicalWalk = Real.exp (-t / 2) := by
    rw [← horb, P.masterField_peeledFaceBoundary i₀, harea]
  have hlim := (P.driver_reduction_and_levy_factorization [γ.canonicalWalk]
    (fun C hC => by
      rw [List.mem_singleton.mp hC]
      exact ⟨_, γ.canonicalWalk_isClosedCycle⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  exact ⟨hmf, hlim.1, hlim.2⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
