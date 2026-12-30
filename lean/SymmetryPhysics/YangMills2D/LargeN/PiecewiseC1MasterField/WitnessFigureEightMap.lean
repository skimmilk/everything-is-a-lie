/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessFigureEightBase

/-!
# Curved `C¹` Immersed Witness (b): Figure-Eight Planar Map and Large-`N` Master-Field Limit

Computes the exact per-face boundary integrals, instantiates `figureEightPlanarMap` (`1 - 2 + 3 = 2`),
and proves `lim_{N→∞} ⟨W_γ⟩_N = exp(-(s + t) / 2)` for both `U(N)` and `SU(N)` along with the exact
Makeenko–Migdal crossing derivative identity.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction

noncomputable section

lemma fig8_arcGreen (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    arcGreenIntegral ((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge0 s t hs ht)) = s ∧
    arcGreenIntegral ((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge1 s t hs ht)) = -t := by
  have ha₁ : Real.sqrt (3 * s / 2) ^ 2 = 3 * s / 2 := Real.sq_sqrt (by positivity)
  have ha₂ : Real.sqrt (3 * t / 2) ^ 2 = 3 * t / 2 := Real.sq_sqrt (by positivity)
  constructor
  · unfold arcGreenIntegral
    have hrew : ∀ u : ℝ,
        (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge0 s t hs ht)).pos u).1 *
          (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge0 s t hs ht)).vel u).2 -
        (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge0 s t hs ht)).pos u).2 *
          (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge0 s t hs ht)).vel u).1 =
        (3 * s / 2) * (Real.pi * (Real.sin (Real.pi * u)) ^ 3) := by
      intro u
      simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, fig8Edge0, figureEightImmersedLoop, ↓reduceIte,
        List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add]
      have h2p : 2 * Real.pi * (u * (1 / 2)) = Real.pi * u := by ring
      have h4p : 4 * Real.pi * (u * (1 / 2)) = 2 * (Real.pi * u) := by ring
      rw [h2p, h4p, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (Real.pi * (Real.sin (Real.pi * u)) ^ 3) * ha₁ -
        (Real.pi * Real.sin (Real.pi * u) * Real.sqrt (3 * s / 2) ^ 2) *
          Real.sin_sq_add_cos_sq (Real.pi * u)
    rw [intervalIntegral.integral_congr fun u _ => hrew u, intervalIntegral.integral_const_mul,
      gerono_sin_cube_integral]; ring
  · unfold arcGreenIntegral
    have hrew : ∀ u : ℝ,
        (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge1 s t hs ht)).pos u).1 *
          (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge1 s t hs ht)).vel u).2 -
        (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge1 s t hs ht)).pos u).2 *
          (((figureEightImmersedLoop s t hs ht).toPlaneGraph.arc (fig8Edge1 s t hs ht)).vel u).1 =
        -(3 * t / 2) * (Real.pi * (Real.sin (Real.pi * u)) ^ 3) := by
      intro u
      simp only [ImmersedPiecewiseC1Loop.toPlaneGraph, ImmersedPiecewiseC1Loop.pieceArc,
        ImmersedPiecewiseC1Loop.pieceParam, ImmersedPiecewiseC1Loop.knotStart,
        ImmersedPiecewiseC1Loop.knotEnd, fig8Edge1, figureEightImmersedLoop, one_ne_zero, ↓reduceIte,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have h2p : 2 * Real.pi * (1 / 2 + u * (1 - 1 / 2)) = Real.pi * u + Real.pi := by ring
      have h4p : 4 * Real.pi * (1 / 2 + u * (1 - 1 / 2)) = 2 * (Real.pi * u) + 2 * Real.pi := by ring
      rw [h2p, h4p, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_two_pi, Real.cos_add_two_pi,
        Real.sin_two_mul, Real.cos_two_mul]
      linear_combination -(Real.pi * (Real.sin (Real.pi * u)) ^ 3) * ha₂ +
        (Real.pi * Real.sin (Real.pi * u) * Real.sqrt (3 * t / 2) ^ 2) *
          Real.sin_sq_add_cos_sq (Real.pi * u)
    rw [intervalIntegral.integral_congr fun u _ => hrew u, intervalIntegral.integral_const_mul,
      gerono_sin_cube_integral]; ring

private lemma fig8Edge0_ne_fig8Edge1 (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    fig8Edge0 s t hs ht ≠ fig8Edge1 s t hs ht := by
  intro h
  have := congrArg Fin.val h
  simp [fig8Edge0, fig8Edge1] at this

lemma fig8_faceAreas (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let G := (figureEightImmersedLoop s t hs ht).toPlaneGraph
    G.faceSignedArea (permOrbitMk G.φ (fig8Edge0 s t hs ht, true)) = s ∧
    G.faceSignedArea (permOrbitMk G.φ (fig8Edge1 s t hs ht, false)) = t := by
  classical
  intro G
  obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := fig8_φ_values s t hs ht
  obtain ⟨hg0, hg1⟩ := fig8_arcGreen s t hs ht
  have hpow_fix : ∀ d : (figureEightImmersedLoop s t hs ht).Edge × Bool, G.φ d = d →
      ∀ n : ℕ, (G.φ ^ n) d = d := fun d hd n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd]
  have hpow_swap : ∀ n : ℕ, (G.φ ^ n) (fig8Edge0 s t hs ht, false) =
      if Even n then (fig8Edge0 s t hs ht, false) else (fig8Edge1 s t hs ht, true) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      by_cases h : Even n
      · have h1 : ¬Even (n + 1) := by rwa [Nat.even_add_one, not_not]
        simp only [h, h1, ↓reduceIte]; exact hφ3
      · have h1 : Even (n + 1) := by rwa [Nat.even_add_one]
        simp only [h, h1, ↓reduceIte]; exact hφ4
  constructor
  · unfold EmbeddedPiecewiseC1Graph.faceSignedArea
    have hfilt : Finset.univ.filter (fun d' : (figureEightImmersedLoop s t hs ht).Edge × Bool =>
        permOrbitMk G.φ d' = permOrbitMk G.φ (fig8Edge0 s t hs ht, true)) =
        {(fig8Edge0 s t hs ht, true)} := by
      ext ⟨e, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        permOrbitMk_eq_iff, permReach]
      rcases fig8_edge_cases e with rfl | rfl <;> cases b
      · constructor
        · rintro ⟨n, hn⟩
          have := hpow_swap n; rw [hn] at this
          split_ifs at this <;> simp [fig8Edge0_ne_fig8Edge1 s t hs ht] at this
        · intro h; simp at h
      · exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
      · constructor
        · rintro ⟨n, hn⟩
          have := hpow_fix _ hφ2 n; rw [hn] at this; simp [fig8Edge0, fig8Edge1] at this
        · intro h; simp [fig8Edge0, fig8Edge1] at h
      · constructor
        · rintro ⟨n, hn⟩
          have h1 : (G.φ ^ (n + 1)) (fig8Edge0 s t hs ht, false) = (fig8Edge0 s t hs ht, true) := by
            rw [pow_succ, Equiv.Perm.mul_apply, hφ3, hn]
          have := hpow_swap (n + 1); rw [h1] at this
          split_ifs at this <;> simp [fig8Edge0_ne_fig8Edge1 s t hs ht] at this
        · intro h; simp [fig8Edge0, fig8Edge1] at h
    rw [hfilt, Finset.sum_singleton]; exact hg0
  · unfold EmbeddedPiecewiseC1Graph.faceSignedArea
    have hfilt : Finset.univ.filter (fun d' : (figureEightImmersedLoop s t hs ht).Edge × Bool =>
        permOrbitMk G.φ d' = permOrbitMk G.φ (fig8Edge1 s t hs ht, false)) =
        {(fig8Edge1 s t hs ht, false)} := by
      ext ⟨e, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        permOrbitMk_eq_iff, permReach]
      rcases fig8_edge_cases e with rfl | rfl <;> cases b
      · constructor
        · rintro ⟨n, hn⟩
          have := hpow_swap n; rw [hn] at this
          split_ifs at this <;> simp [fig8Edge0, fig8Edge1] at this
        · intro h; simp [fig8Edge0, fig8Edge1] at h
      · constructor
        · rintro ⟨n, hn⟩
          have := hpow_fix _ hφ1 n; rw [hn] at this; simp [fig8Edge0, fig8Edge1] at this
        · intro h; simp [fig8Edge0, fig8Edge1] at h
      · exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
      · constructor
        · rintro ⟨n, hn⟩
          have h1 : (G.φ ^ (n + 1)) (fig8Edge0 s t hs ht, false) = (fig8Edge1 s t hs ht, false) := by
            rw [pow_succ, Equiv.Perm.mul_apply, hφ3, hn]
          have := hpow_swap (n + 1); rw [h1] at this
          split_ifs at this <;> simp [fig8Edge0, fig8Edge1] at this
        · intro h; simp at h
    rw [hfilt, Finset.sum_singleton]
    have hrev : G.dartGreenIntegral (fig8Edge1 s t hs ht, false) =
        -arcGreenIntegral (G.arc (fig8Edge1 s t hs ht)) := arcGreenIntegral_reverse _
    rw [hrev, hg1, neg_neg]

/-- Canonical `PlanarPiecewiseC1Map` constructed from `figureEightImmersedLoop s t hs ht`
(`V = 1, E = 2, F = 3`, `1 - 2 + 3 = 2`). -/
def figureEightPlanarMap (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    PlanarPiecewiseC1Map (figureEightImmersedLoop s t hs ht).Vertex
      (figureEightImmersedLoop s t hs ht).Edge where
  toEmbeddedPiecewiseC1Graph := (figureEightImmersedLoop s t hs ht).toPlaneGraph
  euler_planar := by
    let G := (figureEightImmersedLoop s t hs ht).toPlaneGraph
    obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := fig8_φ_values s t hs ht
    have hV : Fintype.card (figureEightImmersedLoop s t hs ht).Vertex = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨_, fig8_vertex_unique⟩
    have hE : Fintype.card (figureEightImmersedLoop s t hs ht).Edge = 2 := by
      rw [Fintype.card_fin, fig8_numPieces]
    let label : (figureEightImmersedLoop s t hs ht).Edge × Bool → Fin 3 := fun d =>
      if d = (fig8Edge0 s t hs ht, true) then 0
      else if d = (fig8Edge1 s t hs ht, false) then 1 else 2
    have hF : Nat.card G.Face = 3 := by
      rw [natCard_permOrbit_of_label G.φ label
        (fun k => by
          fin_cases k
          · exact ⟨(fig8Edge0 s t hs ht, true), by simp [label]⟩
          · exact ⟨(fig8Edge1 s t hs ht, false), by simp [label, fig8Edge0, fig8Edge1]⟩
          · exact ⟨(fig8Edge0 s t hs ht, false), by simp [label, fig8Edge0, fig8Edge1]⟩)
        (fun ⟨e, b⟩ => by
          dsimp only [G]
          rcases fig8_edge_cases e with rfl | rfl <;> cases b
          · rw [hφ3]; simp [label, fig8Edge0, fig8Edge1]
          · rw [hφ1]
          · rw [hφ2]
          · rw [hφ4]; simp [label, fig8Edge0, fig8Edge1])
        (fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h => by
          rcases fig8_edge_cases e₁ with rfl | rfl <;> cases b₁ <;>
          rcases fig8_edge_cases e₂ with rfl | rfl <;> cases b₂ <;>
          simp [label, fig8Edge0, fig8Edge1] at h
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using hφ3⟩
          · exact ⟨0, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using hφ4⟩
          · exact ⟨0, rfl⟩)]
      simp
    change (Fintype.card _ : ℤ) - (Fintype.card _ : ℤ) + (Nat.card G.Face : ℤ) = 2
    rw [hV, hE, hF]; norm_num
  outerFace := permOrbitMk (figureEightImmersedLoop s t hs ht).toPlaneGraph.φ
    (fig8Edge0 s t hs ht, false)
  boundedFace_area_pos := by
    intro f hf
    let G := (figureEightImmersedLoop s t hs ht).toPlaneGraph
    obtain ⟨_, _, hφ3, _⟩ := fig8_φ_values s t hs ht
    obtain ⟨hA0, hA1⟩ := fig8_faceAreas s t hs ht
    obtain ⟨⟨e, b⟩, rfl⟩ := permOrbitMk_surjective G.φ f
    rcases fig8_edge_cases e with rfl | rfl <;> cases b
    · exact absurd rfl hf
    · rw [hA0]; exact hs
    · rw [hA1]; exact ht
    · exfalso; apply hf
      rw [permOrbitMk_eq_iff]; exact permReach_symm G.φ ⟨1, by simpa using hφ3⟩


/-- **Headline Witness (b): Smooth Figure-Eight of Arbitrary Lobe Areas `s, t > 0`** — proves
directly as `U(N)` and `SU(N)` large-`N` limits that `⟨W_γ⟩_N → exp(-(s + t) / 2)` as `N → ∞`,
along with the exact Makeenko–Migdal crossing area-derivative identity. -/
theorem figureEightImmersedLoop_masterField_limit (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let γ := figureEightImmersedLoop s t hs ht
    let P := figureEightPlanarMap s t hs ht
    P.masterField γ.canonicalWalk = Real.exp (-(s + t) / 2) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-(s + t) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds (Real.exp (-(s + t) / 2) : ℂ)) ∧
    (-(deriv (fun a => Real.exp (-(a + t) / 2)) s + deriv (fun b => Real.exp (-(s + b) / 2)) t) =
      P.masterField [(fig8Edge0 s t hs ht, true)] * P.masterField [(fig8Edge1 s t hs ht, false)]) := by
  classical
  intro γ P
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := fig8_φ_values s t hs ht
  obtain ⟨hA0, hA1⟩ := fig8_faceAreas s t hs ht
  have hne_R : permOrbitMk γ.toPlaneGraph.φ (fig8Edge0 s t hs ht, true) ≠ P.outerFace := by
    intro h
    have h1 := (permOrbitMk_eq_iff _).mp h
    rcases permReach_symm _ h1 with ⟨n, hn⟩
    have hswap : ∀ k : ℕ, (γ.toPlaneGraph.φ ^ k) (fig8Edge0 s t hs ht, false) =
        if Even k then (fig8Edge0 s t hs ht, false) else (fig8Edge1 s t hs ht, true) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        by_cases he : Even k
        · simp only [he, show ¬Even (k + 1) by rwa [Nat.even_add_one, not_not], ↓reduceIte]; exact hφ3
        · simp only [he, show Even (k + 1) by rwa [Nat.even_add_one], ↓reduceIte]; exact hφ4
    rw [hswap n] at hn; split_ifs at hn <;> simp [(fig8Edge0_ne_fig8Edge1 s t hs ht).symm] at hn
  have hne_L : permOrbitMk γ.toPlaneGraph.φ (fig8Edge1 s t hs ht, false) ≠ P.outerFace := by
    intro h
    rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp h) with ⟨n, hn⟩
    have hswap : ∀ k : ℕ, (γ.toPlaneGraph.φ ^ k) (fig8Edge0 s t hs ht, false) =
        if Even k then (fig8Edge0 s t hs ht, false) else (fig8Edge1 s t hs ht, true) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        by_cases he : Even k
        · simp only [he, show ¬Even (k + 1) by rwa [Nat.even_add_one, not_not], ↓reduceIte]; exact hφ3
        · simp only [he, show Even (k + 1) by rwa [Nat.even_add_one], ↓reduceIte]; exact hφ4
    rw [hswap n] at hn; split_ifs at hn <;> simp [fig8Edge0, fig8Edge1] at hn
  let iR := M.boundedFaceEquiv.symm ⟨permOrbitMk γ.toPlaneGraph.φ (fig8Edge0 s t hs ht, true), hne_R⟩
  let iL := M.boundedFaceEquiv.symm ⟨permOrbitMk γ.toPlaneGraph.φ (fig8Edge1 s t hs ht, false), hne_L⟩
  have hiR_face : (M.peeledFace iR).1 = permOrbitMk γ.toPlaneGraph.φ (fig8Edge0 s t hs ht, true) :=
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  have hiL_face : (M.peeledFace iL).1 = permOrbitMk γ.toPlaneGraph.φ (fig8Edge1 s t hs ht, false) :=
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  have hiR_ne_iL : iR ≠ iL := by
    intro heq
    have h1 : permOrbitMk γ.toPlaneGraph.φ (fig8Edge0 s t hs ht, true) =
        permOrbitMk γ.toPlaneGraph.φ (fig8Edge1 s t hs ht, false) := by
      rw [← hiR_face, heq, hiL_face]
    rcases (permOrbitMk_eq_iff _).mp h1 with ⟨n, hn⟩
    have hfix : ∀ k : ℕ, (γ.toPlaneGraph.φ ^ k) (fig8Edge0 s t hs ht, true) = (fig8Edge0 s t hs ht, true) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ1]
    rw [hfix n] at hn; simp [fig8Edge0, fig8Edge1] at hn
  -- Helper: any single-dart face (`φ d = d`) has `peeledAnchorDart = d` and `loopToFaceWord [dartToFinStep d] = [(i, true)]`
  have hsingle_dart_word : ∀ (i : Fin (M.numFaces - 1))
      (d : (figureEightImmersedLoop s t hs ht).Edge × Bool),
      γ.toPlaneGraph.φ d = d → (M.peeledFace i).1 = permOrbitMk γ.toPlaneGraph.φ d →
      M.peeledAnchorDart i = d ∧
      Γ.loopToFaceWord [M.dartToFinStep d] = [(i, true)] ∧
      Γ.loopToFaceWord [M.dartToFinStep (M.α d)] = [(i, false)] := by
    intro i d hd hface
    have hfix : ∀ k : ℕ, (γ.toPlaneGraph.φ ^ k) d = d := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd]
    have hanch : M.peeledAnchorDart i = d := by
      have hfa := M.faceOf_peeledAnchorDart i
      rw [hface] at hfa
      rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hfa) with ⟨n, hn⟩
      change (γ.toPlaneGraph.φ ^ n) d = M.peeledAnchorDart i at hn
      rw [hfix n] at hn; exact hn.symm
    have hper : permPeriod M.φ d = 1 := by
      have h1 : 0 < 1 ∧ (M.φ ^ 1) d = d := ⟨zero_lt_one, by change γ.toPlaneGraph.φ d = d; exact hd⟩
      exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ 1 h1) (permPeriod_pos _ _)
    have hsuf : Γ.faceSuffix i = [] := by
      change extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
        (((List.range (permPeriod M.φ (M.peeledAnchorDart i) - 1)).map _).map _) = []
      rw [hanch, hper]; rfl
    have hnt : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf d)) = false := by
      change M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf d)) = false
      rw [← hanch]; unfold CombinatorialPlanarMap.isTreeEdgeFin
      rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart,
        decide_eq_false (M.peeledNonTree i).2]
    have hidx : Γ.nonTreeEdge.symm ⟨M.edgeEquiv (M.edgeOf d), hnt⟩ = i := by
      apply Γ.nonTreeEdge.injective
      rw [Γ.nonTreeEdge.apply_symm_apply]
      apply Subtype.ext
      change M.edgeEquiv (M.edgeOf d) = (M.nonTreeEdgeEquiv i).1
      rw [M.nonTreeEdgeEquiv_val, ← hanch]
      exact congrArg M.edgeEquiv (M.edgeOf_peeledAnchorDart i)
    have hntWord : Γ.nonTreeToFaceWord i = [(i, Γ.faceSign i)] := by
      rw [Γ.nonTreeToFaceWord_eq i, show Γ.facePrefix i = [] from rfl, hsuf]
      cases Γ.faceSign i <;> rfl
    have hsign : Γ.faceSign i = M.dartDir d := by rw [← hanch]; rfl
    have hw_pos : Γ.loopToFaceWord [M.dartToFinStep d] = [(i, true)] := by
      unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
      rw [extractNonTree, dif_pos hnt, extractNonTree, hidx, Γ.expandNonTreeWord_cons,
        Γ.expandNonTreeWord_nil, List.append_nil, hntWord, ← hsign]
      cases Γ.faceSign i <;> rfl
    have hw_neg : Γ.loopToFaceWord [M.dartToFinStep (M.α d)] = [(i, false)] := by
      unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
      rw [M.edgeOf_α, M.dartDir_α, extractNonTree, dif_pos hnt, extractNonTree, hidx,
        Γ.expandNonTreeWord_cons, Γ.expandNonTreeWord_nil, List.append_nil, hntWord, ← hsign]
      cases Γ.faceSign i <;> rfl
    exact ⟨hanch, hw_pos, hw_neg⟩
  obtain ⟨_, hR_pos, _⟩ := hsingle_dart_word iR (fig8Edge0 s t hs ht, true) hφ1 hiR_face
  obtain ⟨_, hL_pos, hL_neg⟩ := hsingle_dart_word iL (fig8Edge1 s t hs ht, false) hφ2 hiL_face
  have hwalk_eq : γ.canonicalWalk = [(fig8Edge0 s t hs ht, true), (fig8Edge1 s t hs ht, true)] := by
    unfold ImmersedPiecewiseC1Loop.canonicalWalk
    have hfr : List.finRange γ.numPieces = [fig8Edge0 s t hs ht, fig8Edge1 s t hs ht] := by
      apply List.ext_getElem
      · rw [List.length_finRange]; rfl
      · intro k hk1 hk2
        have hk : k < 2 := by simpa using hk2
        interval_cases k <;> rfl
    rw [hfr]; rfl
  have hword_fig8 : Γ.loopToFaceWord (P.cycleToFinWalk γ.canonicalWalk) = [(iR, true), (iL, false)] := by
    rw [hwalk_eq]
    change Γ.loopToFaceWord ([M.dartToFinStep (fig8Edge0 s t hs ht, true)] ++
      [M.dartToFinStep (M.α (fig8Edge1 s t hs ht, false))]) = _
    rw [Γ.loopToFaceWord_append, hR_pos, hL_neg]; rfl
  have hareaR : Γ.area iR = s := by change γ.toPlaneGraph.faceSignedArea (M.peeledFace iR).1 = s; rw [hiR_face, hA0]
  have hareaL : Γ.area iL = t := by change γ.toPlaneGraph.faceSignedArea (M.peeledFace iL).1 = t; rw [hiL_face, hA1]
  have hmf : P.masterField γ.canonicalWalk = Real.exp (-(s + t) / 2) := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk γ.canonicalWalk)) Γ.area = _
    rw [hword_fig8, levyMasterField_no_repeat _ _ (fun p q hpq => by
      fin_cases p <;> fin_cases q <;> simp_all)]
    simp [wordArea, hareaR, hareaL]
  have hmfR : P.masterField [(fig8Edge0 s t hs ht, true)] = Real.exp (-s / 2) := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord [M.dartToFinStep (fig8Edge0 s t hs ht, true)]) Γ.area = _
    rw [hR_pos, levyMasterField_single, hareaR]
  have hmfL : P.masterField [(fig8Edge1 s t hs ht, false)] = Real.exp (-t / 2) := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord [M.dartToFinStep (fig8Edge1 s t hs ht, false)]) Γ.area = _
    rw [hL_pos, levyMasterField_single, hareaL]
  have hlim := (P.driver_reduction_and_levy_factorization [γ.canonicalWalk]
    (fun C hC => by rw [List.mem_singleton.mp hC]; exact ⟨_, γ.canonicalWalk_isClosedCycle⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  refine ⟨hmf, hlim.1, hlim.2, ?_⟩
  rw [hmfR, hmfL]
  have hd1 : HasDerivAt (fun a : ℝ => Real.exp (-(a + t) / 2)) (-(1 / 2) * Real.exp (-(s + t) / 2)) s := by
    have hl : HasDerivAt (fun a : ℝ => -(a + t) / 2) (-(1 / 2)) s := by
      exact (((hasDerivAt_id s).add_const t).neg.div_const 2).congr_deriv (by ring)
    exact (hl.exp).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun b : ℝ => Real.exp (-(s + b) / 2)) (-(1 / 2) * Real.exp (-(s + t) / 2)) t := by
    have hl : HasDerivAt (fun b : ℝ => -(s + b) / 2) (-(1 / 2)) t := by
      exact (((hasDerivAt_id t).const_add s).neg.div_const 2).congr_deriv (by ring)
    exact (hl.exp).congr_deriv (by ring)
  rw [hd1.deriv, hd2.deriv, ← Real.exp_add]
  have hexp : -s / 2 + -t / 2 = -(s + t) / 2 := by ring
  rw [hexp]; ring

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
