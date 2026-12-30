/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessDoubleWindingBase
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldSummary

/-!
# Curved `C¹` Immersed Witness (c): Double-Winding Limaçon Planar Map & Large-`N` Master-Field Limit

Computes the exact per-face boundary line integrals `limaconInnerArea c R > 0` and
`limaconOuterArea c R > 0` of `limaconImmersedLoop c R hc hR`, proves Euler's formula
`1 - 2 + 3 = 2` (`limaconPlanarMap`), and proves as genuine `U(N)` and `SU(N)` large-`N` limits
that `lim_{N→∞} ⟨W_γ⟩_N = exp(-s / 2 - t) * (1 - t)` where `t = limaconInnerArea c R` and
`s = limaconOuterArea c R`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction

noncomputable section

/-! ### 1. Exact Boundary Line Integrals and Face Areas of the Limaçon -/

/-- Exact area `t(c, R) = R² ((1 + 2 c²)(π - θ₀) - 3 c sin θ₀)` of the inner limaçon face. -/
def limaconInnerArea (c R : ℝ) : ℝ :=
  R ^ 2 * ((1 + 2 * c ^ 2) * (Real.pi - limaconTheta c) - 3 * c * Real.sin (limaconTheta c))

/-- Exact area `s(c, R) = R² ((1 + 2 c²)(2 θ₀ - π) + 6 c sin θ₀)` of the outer crescent face. -/
def limaconOuterArea (c R : ℝ) : ℝ :=
  R ^ 2 * ((1 + 2 * c ^ 2) * (2 * limaconTheta c - Real.pi) + 6 * c * Real.sin (limaconTheta c))

/-- Exact total area `s(c, R) + t(c, R) = R² ((1 + 2 c²) θ₀ + 3 c sin θ₀)` enclosed by the outer loop. -/
def limaconTotalArea (c R : ℝ) : ℝ :=
  R ^ 2 * ((1 + 2 * c ^ 2) * limaconTheta c + 3 * c * Real.sin (limaconTheta c))

lemma limaconTotalArea_eq_add (c R : ℝ) :
    limaconTotalArea c R = limaconInnerArea c R + limaconOuterArea c R := by
  unfold limaconTotalArea limaconInnerArea limaconOuterArea; ring

private lemma limacon_cross_prod (c R θ : ℝ) :
    (limaconPos c R θ).1 * (limaconVelTheta c R θ).2 -
    (limaconPos c R θ).2 * (limaconVelTheta c R θ).1 =
      R ^ 2 * (1 + 2 * c * Real.cos θ) ^ 2 := by
  simp only [limaconPos, limaconVelTheta]
  linear_combination R ^ 2 * (1 + 2 * c * Real.cos θ) ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma limacon_antideriv_hasDerivAt (c R θ : ℝ) :
    HasDerivAt
      (fun x => (1 / 2 : ℝ) * R ^ 2 * ((1 + 2 * c ^ 2) * x + 4 * c * Real.sin x + c ^ 2 * Real.sin (2 * x)))
      ((1 / 2 : ℝ) * R ^ 2 * (1 + 2 * c * Real.cos θ) ^ 2) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (1 + 2 * c ^ 2) * x) (1 + 2 * c ^ 2) θ := by
    simpa using (hasDerivAt_id θ).const_mul (1 + 2 * c ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => 4 * c * Real.sin x) (4 * c * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (4 * c)
  have h3 : HasDerivAt (fun x : ℝ => c ^ 2 * Real.sin (2 * x)) (c ^ 2 * (Real.cos (2 * θ) * 2)) θ := by
    have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    exact ((Real.hasDerivAt_sin (2 * θ)).comp θ h2x).const_mul (c ^ 2)
  refine (((h1.add h2).add h3).const_mul ((1 / 2 : ℝ) * R ^ 2)).congr_deriv ?_
  rw [Real.cos_two_mul]; ring

lemma limacon_arcGreen (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    arcGreenIntegral ((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)) =
      limaconInnerArea c R ∧
    arcGreenIntegral ((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge1 c R hc hR)) =
      limaconTotalArea c R := by
  let θ₀ := limaconTheta c
  let τm := limaconMid c
  let F : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * R ^ 2 * ((1 + 2 * c ^ 2) * x + 4 * c * Real.sin x + c ^ 2 * Real.sin (2 * x))
  have hcos0 : Real.cos θ₀ = -1 / (2 * c) := limaconTheta_cos hc
  have hsin2 : c ^ 2 * Real.sin (2 * θ₀) = -c * Real.sin θ₀ := by
    rw [Real.sin_two_mul, hcos0]; field_simp [show c ≠ 0 by linarith]
  have hθm : θ₀ + 2 * Real.pi * τm = 2 * Real.pi - θ₀ := by
    dsimp only [τm, θ₀, limaconMid]; field_simp [Real.pi_pos.ne']; ring
  constructor
  · unfold arcGreenIntegral
    let θe : ℝ → ℝ := fun u => θ₀ + 2 * Real.pi * (u * τm)
    have hrew : ∀ u : ℝ,
        (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).pos u).1 *
          (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).vel u).2 -
        (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).pos u).2 *
          (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).vel u).1 =
        (2 * Real.pi * τm) * (R ^ 2 * (1 + 2 * c * Real.cos (θe u)) ^ 2) := fun u => by
      simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, limaconEdge0, limaconImmersedLoop,
        List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add]
      have hcp := limacon_cross_prod c R (θe u)
      linear_combination (2 * Real.pi * τm) * hcp
    rw [intervalIntegral.integral_congr fun u _ => hrew u, ← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => F (θe u))
      (f' := fun u => (1 / 2 : ℝ) * ((2 * Real.pi * τm) * (R ^ 2 * (1 + 2 * c * Real.cos (θe u)) ^ 2)))
      (a := (0 : ℝ)) (b := 1)
      (fun u _ => by
        have hθd : HasDerivAt θe (2 * Real.pi * τm) u := by
          simpa [θe, mul_assoc] using (((hasDerivAt_id u).mul_const τm).const_mul (2 * Real.pi)).const_add θ₀
        exact ((limacon_antideriv_hasDerivAt c R (θe u)).comp u hθd).congr_deriv (by ring))
      ((continuous_const.mul (continuous_const.mul (continuous_const.mul
        ((continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const)))))).pow 2)))).intervalIntegrable _ _)
    rw [hftc]
    have hθe0 : θe 0 = θ₀ := by simp [θe]
    have hθe1 : θe 1 = 2 * Real.pi - θ₀ := by simpa [θe] using hθm
    rw [hθe0, hθe1]
    simp only [F]
    have h2 : 2 * (2 * Real.pi - θ₀) = 4 * Real.pi - 2 * θ₀ := by ring
    have h4pi : Real.sin (4 * Real.pi - 2 * θ₀) = -Real.sin (2 * θ₀) := by
      rw [show 4 * Real.pi - 2 * θ₀ = -(2 * θ₀) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg]
    rw [h2, h4pi, Real.sin_two_pi_sub]
    unfold limaconInnerArea
    linear_combination -R ^ 2 * hsin2
  · unfold arcGreenIntegral
    let θe : ℝ → ℝ := fun u => θ₀ + 2 * Real.pi * (τm + u * (1 - τm))
    have hrew : ∀ u : ℝ,
        (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge1 c R hc hR)).pos u).1 *
          (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge1 c R hc hR)).vel u).2 -
        (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge1 c R hc hR)).pos u).2 *
          (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge1 c R hc hR)).vel u).1 =
        (2 * Real.pi * (1 - τm)) * (R ^ 2 * (1 + 2 * c * Real.cos (θe u)) ^ 2) := fun u => by
      simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, limaconEdge1, limaconImmersedLoop,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have hcp := limacon_cross_prod c R (θe u)
      linear_combination (2 * Real.pi * (1 - τm)) * hcp
    rw [intervalIntegral.integral_congr fun u _ => hrew u, ← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => F (θe u))
      (f' := fun u => (1 / 2 : ℝ) * ((2 * Real.pi * (1 - τm)) * (R ^ 2 * (1 + 2 * c * Real.cos (θe u)) ^ 2)))
      (a := (0 : ℝ)) (b := 1)
      (fun u _ => by
        have hθd : HasDerivAt θe (2 * Real.pi * (1 - τm)) u := by
          simpa [θe, mul_assoc] using ((((hasDerivAt_id u).mul_const (1 - τm)).const_add τm).const_mul (2 * Real.pi)).const_add θ₀
        exact ((limacon_antideriv_hasDerivAt c R (θe u)).comp u hθd).congr_deriv (by ring))
      ((continuous_const.mul (continuous_const.mul (continuous_const.mul
        ((continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))))))).pow 2)))).intervalIntegrable _ _)
    rw [hftc]
    have hθe0 : θe 0 = 2 * Real.pi - θ₀ := by simpa [θe] using hθm
    have hθe1 : θe 1 = θ₀ + 2 * Real.pi := by dsimp only [θe]; ring
    rw [hθe0, hθe1]
    simp only [F]
    have h2a : 2 * (θ₀ + 2 * Real.pi) = 2 * θ₀ + 2 * Real.pi + 2 * Real.pi := by ring
    have h2b : 2 * (2 * Real.pi - θ₀) = -(2 * θ₀) + 2 * Real.pi + 2 * Real.pi := by ring
    rw [h2a, h2b]
    simp only [Real.sin_add_two_pi, Real.sin_neg, Real.sin_two_pi_sub]
    unfold limaconTotalArea
    linear_combination R ^ 2 * hsin2

lemma limaconInnerArea_pos {c R : ℝ} (hc : 1 / 2 < c) (hR : 0 < R) :
    0 < limaconInnerArea c R := by
  let θ₀ := limaconTheta c
  let τm := limaconMid c
  let θe : ℝ → ℝ := fun u => θ₀ + 2 * Real.pi * (u * τm)
  have hτm : 0 < τm := limaconMid_pos hc
  have h1 := (limacon_arcGreen c R hc hR).1
  rw [← h1]
  unfold arcGreenIntegral
  have hrew : ∀ u : ℝ,
      (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).pos u).1 *
        (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).vel u).2 -
      (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).pos u).2 *
        (((limaconImmersedLoop c R hc hR).toPlaneGraph.arc (limaconEdge0 c R hc hR)).vel u).1 =
      (2 * Real.pi * τm) * (R ^ 2 * (1 + 2 * c * Real.cos (θe u)) ^ 2) := fun u => by
    simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
      ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
      ImmersedPiecewiseC1Loop.knotEnd, limaconEdge0, limaconImmersedLoop,
      List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add]
    linear_combination (2 * Real.pi * τm) * limacon_cross_prod c R (θe u)
  rw [intervalIntegral.integral_congr fun u _ => hrew u]
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_)
  · dsimp only [θe]; fun_prop
  · intro u _; positivity
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hθ_half : θe (1 / 2) = Real.pi := by
      dsimp only [θe, τm, θ₀, limaconMid]; field_simp [Real.pi_pos.ne']; ring
    rw [hθ_half, Real.cos_pi]
    have hsq : 0 < (1 + 2 * c * (-1)) ^ 2 := sq_pos_of_ne_zero (by linarith)
    positivity

lemma limaconOuterArea_pos {c R : ℝ} (hc : 1 / 2 < c) (hR : 0 < R) :
    0 < limaconOuterArea c R := by
  unfold limaconOuterArea
  have h1 : 0 < 2 * limaconTheta c - Real.pi := by linarith [limaconTheta_gt_pi_div_two hc]
  have h2 : 0 < Real.sin (limaconTheta c) := limaconTheta_sin_pos hc
  have h3 : 0 < c := by linarith
  positivity

private lemma limaconEdge0_ne_limaconEdge1 (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    limaconEdge0 c R hc hR ≠ limaconEdge1 c R hc hR := fun h => by
  have := congrArg Fin.val h; simp [limaconEdge0, limaconEdge1] at this

lemma limacon_faceAreas (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    let G := (limaconImmersedLoop c R hc hR).toPlaneGraph
    G.faceSignedArea (permOrbitMk G.φ (limaconEdge0 c R hc hR, true)) = limaconInnerArea c R ∧
    G.faceSignedArea (permOrbitMk G.φ (limaconEdge1 c R hc hR, true)) = limaconOuterArea c R := by
  classical
  intro G
  obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := limacon_φ_values c R hc hR
  obtain ⟨hg0, hg1⟩ := limacon_arcGreen c R hc hR
  have hpow_fix : ∀ d, G.φ d = d → ∀ n : ℕ, (G.φ ^ n) d = d := fun d hd n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd]
  have hpow_swap : ∀ n : ℕ, (G.φ ^ n) (limaconEdge1 c R hc hR, true) =
      if Even n then (limaconEdge1 c R hc hR, true) else (limaconEdge0 c R hc hR, false) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      by_cases h : Even n
      · simp only [h, show ¬Even (n + 1) by rwa [Nat.even_add_one, not_not], ↓reduceIte]; exact hφ2
      · simp only [h, show Even (n + 1) by rwa [Nat.even_add_one], ↓reduceIte]; exact hφ3
  have hne01 := limaconEdge0_ne_limaconEdge1 c R hc hR
  constructor
  · unfold EmbeddedPiecewiseC1Graph.faceSignedArea
    have hfilt : Finset.univ.filter (fun d' : (limaconImmersedLoop c R hc hR).Edge × Bool =>
        permOrbitMk G.φ d' = permOrbitMk G.φ (limaconEdge0 c R hc hR, true)) =
        {(limaconEdge0 c R hc hR, true)} := by
      ext ⟨e, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        permOrbitMk_eq_iff, permReach]
      rcases limacon_edge_cases e with rfl | rfl <;> cases b
      · constructor
        · intro h; rcases permReach_symm _ h with ⟨n, hn⟩
          rw [hpow_fix _ hφ1 n] at hn; simp at hn
        · intro h; simp at h
      · exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
      · constructor
        · intro h; rcases permReach_symm _ h with ⟨n, hn⟩
          rw [hpow_fix _ hφ1 n] at hn; simp [hne01] at hn
        · intro h; simp [hne01.symm] at h
      · constructor
        · intro h; rcases permReach_symm _ h with ⟨n, hn⟩
          rw [hpow_fix _ hφ1 n] at hn; simp [hne01] at hn
        · intro h; simp [hne01.symm] at h
    rw [hfilt, Finset.sum_singleton]; exact hg0
  · unfold EmbeddedPiecewiseC1Graph.faceSignedArea
    have hfilt : Finset.univ.filter (fun d' : (limaconImmersedLoop c R hc hR).Edge × Bool =>
        permOrbitMk G.φ d' = permOrbitMk G.φ (limaconEdge1 c R hc hR, true)) =
        {(limaconEdge1 c R hc hR, true), (limaconEdge0 c R hc hR, false)} := by
      ext ⟨e, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, permOrbitMk_eq_iff, permReach]
      rcases limacon_edge_cases e with rfl | rfl <;> cases b
      · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨1, by simpa using hφ3⟩⟩
      · constructor
        · rintro ⟨n, hn⟩; rw [hpow_fix _ hφ1 n] at hn; simp [hne01] at hn
        · rintro (h | h) <;> simp [hne01] at h
      · constructor
        · rintro ⟨n, hn⟩; rw [hpow_fix _ hφ4 n] at hn; simp at hn
        · rintro (h | h) <;> simp [hne01.symm] at h
      · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, rfl⟩⟩
    have hpair_ne : (limaconEdge1 c R hc hR, true) ≠ (limaconEdge0 c R hc hR, false) := by simp
    rw [hfilt, Finset.sum_pair hpair_ne]
    have hd1 : G.dartGreenIntegral (limaconEdge1 c R hc hR, true) = limaconTotalArea c R := hg1
    have hd0 : G.dartGreenIntegral (limaconEdge0 c R hc hR, false) = -limaconInnerArea c R := by
      change arcGreenIntegral ((G.arc (limaconEdge0 c R hc hR)).reverse) = _
      rw [arcGreenIntegral_reverse, hg0]
    rw [hd1, hd0, limaconTotalArea_eq_add]; ring

/-! ### 2. Induced Planar Map (`1 - 2 + 3 = 2`) and Exact Large-`N` Master-Field Limit -/

/-- Induced `PlanarPiecewiseC1Map` of `limaconImmersedLoop c R hc hR` (`V = 1, E = 2, F = 3`,
`1 - 2 + 3 = 2`) with `outerFace = [(e₁, false)]`, inner face `[(e₀, true)]` of area
`limaconInnerArea c R > 0`, and outer crescent `[(e₁, true), (e₀, false)]` of area
`limaconOuterArea c R > 0`. -/
def limaconPlanarMap (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    PlanarPiecewiseC1Map (limaconImmersedLoop c R hc hR).Vertex (limaconImmersedLoop c R hc hR).Edge where
  toEmbeddedPiecewiseC1Graph := (limaconImmersedLoop c R hc hR).toPlaneGraph
  euler_planar := by
    let G := (limaconImmersedLoop c R hc hR).toPlaneGraph
    obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := limacon_φ_values c R hc hR
    have hV : Fintype.card (limaconImmersedLoop c R hc hR).Vertex = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨limaconVertex0 c R hc hR, limacon_vertex_eq c R hc hR⟩
    have hE : Fintype.card (limaconImmersedLoop c R hc hR).Edge = 2 := by
      change Fintype.card (Fin 2) = 2; simp
    have hF : Nat.card G.Face = 3 := by
      let label : (limaconImmersedLoop c R hc hR).Edge × Bool → Fin 3 := fun d =>
        if d.1 = limaconEdge0 c R hc hR then if d.2 then 0 else 1
        else if d.2 then 1 else 2
      have hne01 := limaconEdge0_ne_limaconEdge1 c R hc hR
      rw [natCard_permOrbit_of_label G.φ label
        (fun k => by
          fin_cases k
          · exact ⟨(limaconEdge0 c R hc hR, true), by simp [label]⟩
          · exact ⟨(limaconEdge1 c R hc hR, true), by simp [label, hne01.symm]⟩
          · exact ⟨(limaconEdge1 c R hc hR, false), by simp [label, hne01.symm]⟩)
        (fun ⟨e, b⟩ => by
          dsimp only [G]
          rcases limacon_edge_cases e with rfl | rfl <;> cases b
          · rw [hφ3]; simp [label, hne01.symm]
          · rw [hφ1]
          · rw [hφ4]
          · rw [hφ2]; simp [label, hne01.symm])
        (fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h => by
          rcases limacon_edge_cases e₁ with rfl | rfl <;> cases b₁ <;>
          rcases limacon_edge_cases e₂ with rfl | rfl <;> cases b₂ <;>
          simp [label, hne01.symm] at h
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using hφ3⟩
          · exact ⟨0, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using hφ2⟩
          · exact ⟨0, rfl⟩)]
      simp
    change (Fintype.card _ : ℤ) - (Fintype.card _ : ℤ) + (Nat.card G.Face : ℤ) = 2
    rw [hV, hE, hF]; norm_num
  outerFace := permOrbitMk (limaconImmersedLoop c R hc hR).toPlaneGraph.φ
    (limaconEdge1 c R hc hR, false)
  boundedFace_area_pos := by
    intro f hf
    let G := (limaconImmersedLoop c R hc hR).toPlaneGraph
    obtain ⟨_, _, hφ3, _⟩ := limacon_φ_values c R hc hR
    obtain ⟨hAin, hAout⟩ := limacon_faceAreas c R hc hR
    obtain ⟨⟨e, b⟩, rfl⟩ := permOrbitMk_surjective G.φ f
    rcases limacon_edge_cases e with rfl | rfl <;> cases b
    · have heq : permOrbitMk G.φ (limaconEdge0 c R hc hR, false) =
          permOrbitMk G.φ (limaconEdge1 c R hc hR, true) :=
        (permOrbitMk_eq_iff G.φ).mpr ⟨1, by simpa using hφ3⟩
      rw [heq, hAout]; exact limaconOuterArea_pos hc hR
    · rw [hAin]; exact limaconInnerArea_pos hc hR
    · exact absurd rfl hf
    · rw [hAout]; exact limaconOuterArea_pos hc hR

/-- **Exact Large-`N` Master-Field Limit for the Smooth Double-Winding Limaçon:**
proves directly from `limaconImmersedLoop c R hc hR` as both `U(N)` and `SU(N)` large-`N` limits
that `⟨W_γ⟩_N → exp(-s / 2 - t) * (1 - t)` where `t = limaconInnerArea c R` and
`s = limaconOuterArea c R`. -/
theorem limaconImmersedLoop_masterField_limit (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R) :
    let γ := limaconImmersedLoop c R hc hR
    let P := limaconPlanarMap c R hc hR
    let t := limaconInnerArea c R
    let s := limaconOuterArea c R
    P.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) := by
  classical
  intro γ P t s
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := limacon_φ_values c R hc hR
  obtain ⟨hAin, hAout⟩ := limacon_faceAreas c R hc hR
  have hne01 := limaconEdge0_ne_limaconEdge1 c R hc hR
  have hfix : ∀ d, γ.toPlaneGraph.φ d = d → ∀ k : ℕ, (γ.toPlaneGraph.φ ^ k) d = d := fun d hd k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd]
  have hne_in : permOrbitMk γ.toPlaneGraph.φ (limaconEdge0 c R hc hR, true) ≠ P.outerFace := by
    intro h; rcases (permOrbitMk_eq_iff _).mp h with ⟨n, hn⟩
    rw [hfix _ hφ1 n] at hn; simp [hne01] at hn
  have hne_out : permOrbitMk γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true) ≠ P.outerFace := by
    intro h; rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp h) with ⟨n, hn⟩
    rw [hfix _ hφ4 n] at hn; simp at hn
  let iIn := M.boundedFaceEquiv.symm ⟨permOrbitMk γ.toPlaneGraph.φ (limaconEdge0 c R hc hR, true), hne_in⟩
  let iOut := M.boundedFaceEquiv.symm ⟨permOrbitMk γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true), hne_out⟩
  have hiIn_face : (M.peeledFace iIn).1 = permOrbitMk γ.toPlaneGraph.φ (limaconEdge0 c R hc hR, true) :=
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  have hiOut_face : (M.peeledFace iOut).1 = permOrbitMk γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true) :=
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  have hiIn_ne_iOut : iIn ≠ iOut := by
    intro heq
    have h1 : permOrbitMk γ.toPlaneGraph.φ (limaconEdge0 c R hc hR, true) =
        permOrbitMk γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true) := by
      rw [← hiIn_face, heq, hiOut_face]
    rcases (permOrbitMk_eq_iff _).mp h1 with ⟨n, hn⟩
    rw [hfix _ hφ1 n] at hn; simp [hne01] at hn
  -- Anchor dart and face word for the inner 1-dart face `iIn`
  have hanch_in : M.peeledAnchorDart iIn = (limaconEdge0 c R hc hR, true) := by
    have hfa := M.faceOf_peeledAnchorDart iIn
    rw [hiIn_face] at hfa
    rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hfa) with ⟨n, hn⟩
    change (γ.toPlaneGraph.φ ^ n) (limaconEdge0 c R hc hR, true) = M.peeledAnchorDart iIn at hn
    rw [hfix _ hφ1 n] at hn; exact hn.symm
  have hper_in : permPeriod M.φ (limaconEdge0 c R hc hR, true) = 1 :=
    le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ 1 ⟨zero_lt_one, by change γ.toPlaneGraph.φ _ = _; exact hφ1⟩)
      (permPeriod_pos _ _)
  have hnt_e0 : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf (limaconEdge0 c R hc hR, true))) = false := by
    change M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf (limaconEdge0 c R hc hR, true))) = false
    rw [← hanch_in]; unfold CombinatorialPlanarMap.isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart, decide_eq_false (M.peeledNonTree iIn).2]
  have hidx_e0 : Γ.nonTreeEdge.symm ⟨M.edgeEquiv (M.edgeOf (limaconEdge0 c R hc hR, true)), hnt_e0⟩ = iIn := by
    apply Γ.nonTreeEdge.injective; rw [Γ.nonTreeEdge.apply_symm_apply]; apply Subtype.ext
    change M.edgeEquiv (M.edgeOf (limaconEdge0 c R hc hR, true)) = (M.nonTreeEdgeEquiv iIn).1
    rw [M.nonTreeEdgeEquiv_val, ← hanch_in]; exact congrArg M.edgeEquiv (M.edgeOf_peeledAnchorDart iIn)
  have hsuf_in : Γ.faceSuffix iIn = [] := by
    change extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
      (((List.range (permPeriod M.φ (M.peeledAnchorDart iIn) - 1)).map _).map _) = []
    rw [hanch_in, hper_in]; rfl
  have hntWord_in : Γ.nonTreeToFaceWord iIn = [(iIn, Γ.faceSign iIn)] := by
    rw [Γ.nonTreeToFaceWord_eq iIn, show Γ.facePrefix iIn = [] from rfl, hsuf_in]
    cases Γ.faceSign iIn <;> rfl
  have hsign_in : Γ.faceSign iIn = M.dartDir (limaconEdge0 c R hc hR, true) := by rw [← hanch_in]; rfl
  have hw_e0_pos : Γ.loopToFaceWord [M.dartToFinStep (limaconEdge0 c R hc hR, true)] = [(iIn, true)] := by
    unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
    rw [extractNonTree, dif_pos hnt_e0, extractNonTree, hidx_e0, Γ.expandNonTreeWord_cons,
      Γ.expandNonTreeWord_nil, List.append_nil, hntWord_in, ← hsign_in]
    cases Γ.faceSign iIn <;> rfl
  have hw_e0_neg : Γ.loopToFaceWord [M.dartToFinStep (limaconEdge0 c R hc hR, false)] = [(iIn, false)] := by
    have hα : M.α (limaconEdge0 c R hc hR, true) = (limaconEdge0 c R hc hR, false) := rfl
    rw [← hα]
    unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
    rw [M.edgeOf_α, M.dartDir_α, extractNonTree, dif_pos hnt_e0, extractNonTree, hidx_e0,
      Γ.expandNonTreeWord_cons, Γ.expandNonTreeWord_nil, List.append_nil, hntWord_in, ← hsign_in]
    cases Γ.faceSign iIn <;> rfl
  -- Anchor dart and face word for the outer crescent face `iOut`
  have hanch_out : M.peeledAnchorDart iOut = (limaconEdge1 c R hc hR, true) := by
    have hfa := M.faceOf_peeledAnchorDart iOut
    rw [hiOut_face] at hfa
    rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hfa) with ⟨n, hn⟩
    have hswap : ∀ k : ℕ, (γ.toPlaneGraph.φ ^ k) (limaconEdge1 c R hc hR, true) =
        if Even k then (limaconEdge1 c R hc hR, true) else (limaconEdge0 c R hc hR, false) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        by_cases he : Even k
        · simp only [he, show ¬Even (k + 1) by rwa [Nat.even_add_one, not_not], ↓reduceIte]; exact hφ2
        · simp only [he, show Even (k + 1) by rwa [Nat.even_add_one], ↓reduceIte]; exact hφ3
    change (γ.toPlaneGraph.φ ^ n) (limaconEdge1 c R hc hR, true) = M.peeledAnchorDart iOut at hn
    rw [hswap n] at hn
    split_ifs at hn with he
    · exact hn.symm
    · exfalso
      have hedge_eq : M.edgeOf (M.peeledAnchorDart iOut) = M.edgeOf (M.peeledAnchorDart iIn) := by
        rw [← hn, hanch_in]
        have hα : (limaconEdge0 c R hc hR, false) = M.α (limaconEdge0 c R hc hR, true) := rfl
        rw [hα, M.edgeOf_α]
      rw [M.edgeOf_peeledAnchorDart, M.edgeOf_peeledAnchorDart] at hedge_eq
      have hnt_eq : M.nonTreeEdgeEquiv iOut = M.nonTreeEdgeEquiv iIn := Subtype.ext (by
        rw [M.nonTreeEdgeEquiv_val, M.nonTreeEdgeEquiv_val]
        exact congrArg M.edgeEquiv hedge_eq)
      exact hiIn_ne_iOut (M.nonTreeEdgeEquiv.injective hnt_eq).symm
  have hper_out : permPeriod M.φ (limaconEdge1 c R hc hR, true) = 2 := by
    have h2 : 0 < 2 ∧ (M.φ ^ 2) (limaconEdge1 c R hc hR, true) = (limaconEdge1 c R hc hR, true) := by
      refine ⟨by decide, ?_⟩
      change γ.toPlaneGraph.φ (γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true)) = _
      rw [hφ2, hφ3]
    have hle : permPeriod M.φ (limaconEdge1 c R hc hR, true) ≤ 2 :=
      @Nat.find_min' _ (Classical.decPred _) _ 2 h2
    have hne1 : permPeriod M.φ (limaconEdge1 c R hc hR, true) ≠ 1 := by
      intro h1
      have hpow1 := pow_permPeriod M.φ (limaconEdge1 c R hc hR, true)
      rw [h1, pow_one] at hpow1
      change γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true) = (limaconEdge1 c R hc hR, true) at hpow1
      rw [hφ2] at hpow1; simp at hpow1
    have hpos := permPeriod_pos M.φ (limaconEdge1 c R hc hR, true)
    omega
  have hsuf_out : Γ.faceSuffix iOut = [(iIn, M.dartDir (limaconEdge0 c R hc hR, false))] := by
    change extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
      (((List.range (permPeriod M.φ (M.peeledAnchorDart iOut) - 1)).map _).map _) = _
    rw [hanch_out, hper_out]
    change extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
      [M.dartToFinStep (γ.toPlaneGraph.φ (limaconEdge1 c R hc hR, true))] = _
    rw [hφ2]
    have hα : (limaconEdge0 c R hc hR, false) = M.α (limaconEdge0 c R hc hR, true) := rfl
    unfold CombinatorialPlanarMap.dartToFinStep
    have hnt0' : M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf (limaconEdge0 c R hc hR, false))) = false := by
      rw [hα, M.edgeOf_α]; exact hnt_e0
    rw [extractNonTree, dif_pos hnt0', extractNonTree]
    congr 2
    apply M.nonTreeEdgeEquiv.injective; rw [M.nonTreeEdgeEquiv.apply_symm_apply]; apply Subtype.ext
    change M.edgeEquiv (M.edgeOf (limaconEdge0 c R hc hR, false)) = (M.nonTreeEdgeEquiv iIn).1
    rw [hα, M.edgeOf_α, M.nonTreeEdgeEquiv_val, ← hanch_in]
    exact congrArg M.edgeEquiv (M.edgeOf_peeledAnchorDart iIn)
  have hexp_suf_out : Γ.expandNonTreeWord (Γ.faceSuffix iOut) = [(iIn, false)] := by
    rw [hsuf_out, Γ.expandNonTreeWord_cons, Γ.expandNonTreeWord_nil, List.append_nil, hntWord_in]
    have hdir : M.dartDir (limaconEdge0 c R hc hR, false) = !(Γ.faceSign iIn) := by
      rw [hsign_in]
      have hα : (limaconEdge0 c R hc hR, false) = M.α (limaconEdge0 c R hc hR, true) := rfl
      rw [hα, M.dartDir_α]
    rw [hdir]; cases Γ.faceSign iIn <;> rfl
  have hnt_e1 : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf (limaconEdge1 c R hc hR, true))) = false := by
    change M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf (limaconEdge1 c R hc hR, true))) = false
    rw [← hanch_out]; unfold CombinatorialPlanarMap.isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart, decide_eq_false (M.peeledNonTree iOut).2]
  have hidx_e1 : Γ.nonTreeEdge.symm ⟨M.edgeEquiv (M.edgeOf (limaconEdge1 c R hc hR, true)), hnt_e1⟩ = iOut := by
    apply Γ.nonTreeEdge.injective; rw [Γ.nonTreeEdge.apply_symm_apply]; apply Subtype.ext
    change M.edgeEquiv (M.edgeOf (limaconEdge1 c R hc hR, true)) = (M.nonTreeEdgeEquiv iOut).1
    rw [M.nonTreeEdgeEquiv_val, ← hanch_out]; exact congrArg M.edgeEquiv (M.edgeOf_peeledAnchorDart iOut)
  have hsign_out : Γ.faceSign iOut = M.dartDir (limaconEdge1 c R hc hR, true) := by rw [← hanch_out]; rfl
  have hw_e1_pos : Γ.loopToFaceWord [M.dartToFinStep (limaconEdge1 c R hc hR, true)] =
      [(iOut, true), (iIn, true)] := by
    unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
    rw [extractNonTree, dif_pos hnt_e1, extractNonTree, hidx_e1, Γ.expandNonTreeWord_cons,
      Γ.expandNonTreeWord_nil, List.append_nil, ← hsign_out, Γ.nonTreeToFaceWord_eq iOut,
      show Γ.facePrefix iOut = [] from rfl, Γ.expandNonTreeWord_nil, hexp_suf_out]
    cases Γ.faceSign iOut <;> rfl
  -- Canonical walk and face-word evaluation
  have hwalk_eq : γ.canonicalWalk = [(limaconEdge0 c R hc hR, true), (limaconEdge1 c R hc hR, true)] := by
    unfold ImmersedPiecewiseC1Loop.canonicalWalk
    have hfr : List.finRange γ.numPieces = [limaconEdge0 c R hc hR, limaconEdge1 c R hc hR] := by
      apply List.ext_getElem
      · rw [List.length_finRange]; rfl
      · intro k _ hk2
        have hk : k < 2 := by simpa using hk2
        interval_cases k <;> rfl
    rw [hfr]; rfl
  have hword_limacon : Γ.loopToFaceWord (P.cycleToFinWalk γ.canonicalWalk) =
      [(iIn, true), (iOut, true), (iIn, true)] := by
    rw [hwalk_eq]
    change Γ.loopToFaceWord ([M.dartToFinStep (limaconEdge0 c R hc hR, true)] ++
      [M.dartToFinStep (limaconEdge1 c R hc hR, true)]) = _
    rw [Γ.loopToFaceWord_append, hw_e0_pos, hw_e1_pos]; rfl
  have harea_in : Γ.area iIn = t := by
    change γ.toPlaneGraph.faceSignedArea (M.peeledFace iIn).1 = t; rw [hiIn_face, hAin]
  have harea_out : Γ.area iOut = s := by
    change γ.toPlaneGraph.faceSignedArea (M.peeledFace iOut).1 = s; rw [hiOut_face, hAout]
  -- Evaluate `levyMasterField [(iIn, true), (iOut, true), (iIn, true)] Γ.area` via `levyMasterField_nestedFig8`
  have hnumF : M.numFaces - 1 = 2 := by
    have hF3 : M.numFaces = 3 := by
      rw [P.numFaces_eq]
      have he : (Fintype.card γ.Vertex : ℤ) - (Fintype.card γ.Edge : ℤ) +
          (Nat.card P.toEmbeddedPiecewiseC1Graph.Face : ℤ) = 2 := P.euler_planar
      have hV : Fintype.card γ.Vertex = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨limaconVertex0 c R hc hR, limacon_vertex_eq c R hc hR⟩
      have hE : Fintype.card γ.Edge = 2 := by
        rw [Fintype.card_fin, limacon_numPieces]
      rw [hV, hE] at he
      omega
    omega
  have hi_lt : iIn < iOut := Γ.faceSuffix_lt iOut (iIn, M.dartDir (limaconEdge0 c R hc hR, false))
    (by rw [hsuf_out]; simp)
  have hmf : P.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk γ.canonicalWalk)) Γ.area = _
    rw [hword_limacon]
    -- Reindex `Fin (M.numFaces - 1)` to `Fin 2` via `Fin.cast hnumF`
    have hcast : ∀ (n : ℕ) (hn : n = 2) (a b : Fin n) (hab : a < b) (A : Fin n → ℝ)
        (hA_pos : ∀ i, 0 < A i),
        levyMasterField [(a, true), (b, true), (a, true)] A =
          Real.exp (-A b / 2 - A a) * (1 - A a) := by
      rintro _ rfl a b hab A hA_pos
      have ha0 : a = 0 := by fin_cases a <;> fin_cases b <;> simp_all
      have hb1 : b = 1 := by fin_cases a <;> fin_cases b <;> simp_all
      subst ha0; subst hb1
      have hA_eq : A = ![A 0, A 1] := by ext i; fin_cases i <;> rfl
      rw [show ([(0, true), (1, true), (0, true)] : FaceWord 2) =
          [(0, true), (1, true)] ++ [(0, true)] from rfl,
        levyMasterField_append_comm _ _ hA_pos]
      change levyMasterField ([(0, true), (0, true), (1, true)] : FaceWord 2) A = _
      rw [hA_eq, levyMasterField_nestedFig8 (A 0) (A 1)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hexp : -A 0 - A 1 / 2 = -A 1 / 2 - A 0 := by ring
      rw [hexp]; ring
    rw [hcast (M.numFaces - 1) hnumF iIn iOut hi_lt Γ.area Γ.area_pos, harea_in, harea_out]
  have hlim := (P.driver_reduction_and_levy_factorization [γ.canonicalWalk]
    (fun C hC => by rw [List.mem_singleton.mp hC]; exact ⟨_, γ.canonicalWalk_isClosedCycle⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  exact ⟨hmf, hlim.1, hlim.2⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
