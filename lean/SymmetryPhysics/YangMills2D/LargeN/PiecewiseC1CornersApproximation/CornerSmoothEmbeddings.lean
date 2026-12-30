/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.Bowtie4Eval
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.CurvedC1HorseshoeWitness
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.CurvedC1StandardWitnesses

/-!
# Embedding Smooth `C¹` Loops into `GenericPiecewiseC1Loop`

Shows that smooth `C¹` closed curves (both simple and transversely self-intersecting, after placing
the `π`-angle closure joint away from crossings) are genuine special cases of
`GenericPiecewiseC1Loop` (`numPieces = 1`, smooth `π`-angle joint satisfying `no_cusp` with
`dot2 v (-v) = -normSq2 v < 0`):

1. `SimpleC1ClosedLoop.toGenericPiecewiseC1Loop`: general embedding for ALL simple `C¹` closed
   loops, preserving `curvedSignedArea` verbatim, and recovering:
   - **Smooth Circle (`circleC1Loop r hr`)** → `Real.exp (-π * r ^ 2 / 2)`,
   - **Non-Star-Shaped Curved Horseshoe (`horseshoeC1Loop`)** → `Real.exp (-5 * π ^ 2 / 24)`.
2. **Smooth Curved Figure-Eight (`figureEightShiftedPiecewiseC1Loop`)**:
   `γ(t) = (sin(2 π (t + 1/4)), sin(4 π (t + 1/4)))` with `numPieces = 1`, smooth `π`-angle joint
   at `t = 0/1` (`(1, 0)`), single transverse crossing `((0, 1/4), (0, 3/4))` at `(0, 0)`,
   bounded face areas `4 / 3` and `4 / 3`, and exact limit `Real.exp (-4 / 3)` via
   `tendsto_piecewiseC1_masterField`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

/-! ### 1. General Embedding of Every `SimpleC1ClosedLoop` -/

/-- Embed any smooth simple `C¹` closed loop as a `1`-piece `GenericPiecewiseC1Loop` with a
smooth `π`-angle closure joint (`no_cusp` holds because `dot2 v (-v) = -normSq2 v < 0`). -/
def _root_.SymmetryPhysics.YangMills2D.CurvedC1Approximation.SimpleC1ClosedLoop.toGenericPiecewiseC1Loop
    (γ : SimpleC1ClosedLoop) : GenericPiecewiseC1Loop where
  numPieces := 1
  numPieces_pos := Nat.zero_lt_one
  piecePos _ t := γ.pos t
  pieceVel _ t := γ.vel t
  piece_hasDeriv _ t _ := γ.hasDeriv t
  piece_contVel _ := γ.cont_vel.continuousOn
  piece_vel_ne_zero _ t _ := γ.vel_ne_zero t
  piece_join _ := by simpa using γ.periodic 0
  no_cusp _ := by
    intro v_out v_in _
    have hv1 : γ.vel 1 = γ.vel 0 := by simpa using γ.vel_periodic 0
    have hv_eq : v_in = (-v_out.1, -v_out.2) := by
      dsimp only [v_out, v_in]; rw [hv1]
    rw [hv_eq]
    have hpos : 0 < normSq2 v_out := (normSq2_pos_iff _).mpr (γ.vel_ne_zero 0)
    unfold dot2; unfold normSq2 at hpos; nlinarith only [hpos]
  crossings := []
  crossings_spec _ hc := by cases hc
  crossingParams_nodup := by simp
  selfIntersections_complete := by
    intro k₁ k₂ t₁ t₂ ht1_0 ht1_1 ht2_0 ht2_1 hlt heq
    fin_cases k₁; fin_cases k₂
    have heq_t : t₁ = t₂ := γ.injOn_Ico ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ heq
    linarith

lemma simpleC1_toGenericPiecewiseC1Loop_curvedSignedArea (γ : SimpleC1ClosedLoop) :
    γ.toGenericPiecewiseC1Loop.curvedSignedArea = γ.curvedSignedArea := by
  unfold GenericPiecewiseC1Loop.curvedSignedArea RegularC1ClosedCurve.curvedSignedArea
    RegularC1ClosedCurve.curvedArcSignedArea
  change ∑ _ : Fin 1, _ = _
  rw [Fin.sum_univ_one]; rfl

/-- Every simple `C¹` closed loop recovers `Real.exp (-|γ.curvedSignedArea| / 2)` through the
general corner-preserving piecewise-`C¹` pipeline for every corner-preserving partition sequence. -/
theorem simpleC1_piecewiseC1_masterField (γ : SimpleC1ClosedLoop) :
    γ.toGenericPiecewiseC1Loop.curvedSignedArea = γ.curvedSignedArea ∧
    γ.toGenericPiecewiseC1Loop.toPlanarMap.masterField γ.toGenericPiecewiseC1Loop.canonicalWalk =
      Real.exp (-|γ.curvedSignedArea| / 2) ∧
    ∀ (partSeq : ℕ → CornerPreservingPartition 1),
      Tendsto (fun n : ℕ => (partSeq n).mesh Nat.zero_lt_one) atTop (nhds 0) →
      ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n →
          γ.toGenericPiecewiseC1Loop.InscribedGenericCert (partSeq n)),
        (∀ (n : ℕ) (hn : N_stab ≤ n),
          let P := γ.toGenericPiecewiseC1Loop.inscribedPolygon (partSeq n) (hcert n hn)
          Tendsto (fun N : ℕ => P.toPlanarMap.uNLoopExpect N [P.canonicalWalk])
            atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ)) ∧
          Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.toPlanarMap.suNLoopExpect N h2 [P.canonicalWalk] else 0)
            atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ))) ∧
        Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then
              (γ.toGenericPiecewiseC1Loop.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                (γ.toGenericPiecewiseC1Loop.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
            else 0)
          atTop (nhds (Real.exp (-|γ.curvedSignedArea| / 2))) := by
  have hA := simpleC1_toGenericPiecewiseC1Loop_curvedSignedArea γ
  refine ⟨hA, ?_, fun partSeq hmesh => ?_⟩
  · rw [γ.toGenericPiecewiseC1Loop.masterField_simple_eq_exp rfl, hA]
  · obtain ⟨N_s, hcert, hN, hlim⟩ :=
      γ.toGenericPiecewiseC1Loop.tendsto_simple_piecewiseC1_masterField rfl partSeq hmesh
    rw [hA] at hlim
    exact ⟨N_s, hcert, hN, hlim⟩

/-- **Smooth Circle Witness via Piecewise-`C¹` Pipeline (`Real.exp (-π * r ^ 2 / 2)`).** -/
theorem circleC1Loop_piecewiseC1_masterField (r : ℝ) (hr : 0 < r) :
    let γ := (circleC1Loop r hr).toGenericPiecewiseC1Loop
    γ.curvedSignedArea = π * r ^ 2 ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-π * r ^ 2 / 2) ∧
    ∀ (partSeq : ℕ → CornerPreservingPartition 1),
      Tendsto (fun n : ℕ => (partSeq n).mesh Nat.zero_lt_one) atTop (nhds 0) →
      ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n)),
        Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then
              (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
            else 0)
          atTop (nhds (Real.exp (-π * r ^ 2 / 2))) := by
  have h := simpleC1_piecewiseC1_masterField (circleC1Loop r hr)
  have hA : (circleC1Loop r hr).curvedSignedArea = π * r ^ 2 := circleC1Loop_curvedSignedArea r hr
  have hexp : Real.exp (-|(circleC1Loop r hr).curvedSignedArea| / 2) = Real.exp (-π * r ^ 2 / 2) := by
    rw [hA, abs_of_pos (by positivity)]; congr 1; ring
  refine ⟨h.1.trans hA, h.2.1.trans hexp, fun partSeq hmesh => ?_⟩
  obtain ⟨N_s, hcert, _, hlim⟩ := h.2.2 partSeq hmesh
  exact ⟨N_s, hcert, hexp ▸ hlim⟩

/-- **Smooth Non-Star-Shaped Horseshoe Witness via Piecewise-`C¹` Pipeline (`Real.exp (-5 π² / 24)`).** -/
theorem horseshoeC1Loop_piecewiseC1_masterField :
    let γ := horseshoeC1Loop.toGenericPiecewiseC1Loop
    γ.curvedSignedArea = 5 * π ^ 2 / 12 ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-5 * π ^ 2 / 24) ∧
    ∀ (partSeq : ℕ → CornerPreservingPartition 1),
      Tendsto (fun n : ℕ => (partSeq n).mesh Nat.zero_lt_one) atTop (nhds 0) →
      ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n)),
        Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then
              (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
            else 0)
          atTop (nhds (Real.exp (-5 * π ^ 2 / 24))) := by
  have h := simpleC1_piecewiseC1_masterField horseshoeC1Loop
  have hA : horseshoeC1Loop.curvedSignedArea = 5 * π ^ 2 / 12 := horseshoeC1Loop_curvedSignedArea
  have hexp : Real.exp (-|horseshoeC1Loop.curvedSignedArea| / 2) = Real.exp (-5 * π ^ 2 / 24) := by
    rw [hA, abs_of_pos (by positivity)]; congr 1; ring
  refine ⟨h.1.trans hA, h.2.1.trans hexp, fun partSeq hmesh => ?_⟩
  obtain ⟨N_s, hcert, _, hlim⟩ := h.2.2 partSeq hmesh
  exact ⟨N_s, hcert, hexp ▸ hlim⟩

/-! ### 2. Smooth Curved Figure-Eight as a `1`-Piece `GenericPiecewiseC1Loop` (`K = 1`) -/

/-- Shifted smooth curved figure-eight `t ↦ figureEightC1Loop.pos (t + 1 / 4)` viewed as a
`1`-piece `GenericPiecewiseC1Loop`: smooth `π`-angle closure joint at `t = 0/1` (point `(1, 0)`),
and single transverse crossing `((0, 1 / 4), (0, 3 / 4))` strictly in `(0, 1)` at `(0, 0)`. -/
def figureEightShiftedLoop : GenericPiecewiseC1Loop where
  numPieces := 1
  numPieces_pos := Nat.zero_lt_one
  piecePos _ t := figureEightC1Loop.pos (t + 1 / 4)
  pieceVel _ t := figureEightC1Loop.vel (t + 1 / 4)
  piece_hasDeriv _ t _ := by
    have hsh : HasDerivAt (fun s : ℝ => s + 1 / 4) 1 t := (hasDerivAt_id t).add_const (1 / 4)
    have hd := figureEightC1Loop.hasDeriv (t + 1 / 4)
    exact ⟨by simpa [Function.comp_def] using hd.1.comp t hsh,
           by simpa [Function.comp_def] using hd.2.comp t hsh⟩
  piece_contVel _ := (figureEightC1Loop.cont_vel.comp (continuous_id.add continuous_const)).continuousOn
  piece_vel_ne_zero _ t _ := figureEightC1Loop.vel_ne_zero (t + 1 / 4)
  piece_join _ := by
    rw [show (1 + 1 / 4 : ℝ) = (0 + 1 / 4) + 1 by ring, figureEightC1Loop.periodic]
  no_cusp _ := by
    intro v_out v_in _
    have hv1 : figureEightC1Loop.vel (1 + 1 / 4) = figureEightC1Loop.vel (0 + 1 / 4) := by
      rw [show (1 + 1 / 4 : ℝ) = (0 + 1 / 4) + 1 by ring, figureEightC1Loop.vel_periodic]
    have hv_eq : v_in = (-v_out.1, -v_out.2) := by dsimp only [v_out, v_in]; rw [hv1]
    rw [hv_eq]
    have hpos : 0 < normSq2 v_out := (normSq2_pos_iff _).mpr (figureEightC1Loop.vel_ne_zero (0 + 1 / 4))
    unfold dot2; unfold normSq2 at hpos; nlinarith only [hpos]
  crossings := [(((0 : Fin 1), (1 / 4 : ℝ)), ((0 : Fin 1), (3 / 4 : ℝ)))]
  crossings_spec c hc := by
    rw [List.mem_singleton.mp hc]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · change figureEightC1Loop.pos (1 / 4 + 1 / 4) = figureEightC1Loop.pos (3 / 4 + 1 / 4)
      rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by ring, show (3 / 4 + 1 / 4 : ℝ) = 0 + 1 by ring,
        figureEightC1Loop.periodic]
      exact (figureEightC1Loop.crossings_spec (0, 1 / 2) (by simp [figureEightC1Loop])).2.2.2.1.symm
    · change cross2 (figureEightC1Loop.vel (1 / 4 + 1 / 4)) (figureEightC1Loop.vel (3 / 4 + 1 / 4)) ≠ 0
      rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by ring, show (3 / 4 + 1 / 4 : ℝ) = 0 + 1 by ring,
        figureEightC1Loop.vel_periodic]
      have hne := (figureEightC1Loop.crossings_spec (0, 1 / 2) (by simp [figureEightC1Loop])).2.2.2.2
      intro h0; apply hne
      have hanti : cross2 (figureEightC1Loop.vel 0) (figureEightC1Loop.vel (1 / 2)) =
          -cross2 (figureEightC1Loop.vel (1 / 2)) (figureEightC1Loop.vel 0) := by unfold cross2; ring
      linarith only [hanti, h0]
  crossingParams_nodup := by norm_num
  selfIntersections_complete := by
    intro k₁ k₂ t₁ t₂ ht1_0 ht1_1 ht2_0 ht2_1 hlt heq
    fin_cases k₁; fin_cases k₂
    simp only [Nat.cast_zero, zero_add] at hlt
    change figureEightC1Loop.pos (t₁ + 1 / 4) = figureEightC1Loop.pos (t₂ + 1 / 4) at heq
    have hreduce : ∀ u : ℝ, 0 ≤ u → u < 1 →
        let u' := if u < 3 / 4 then u + 1 / 4 else u - 3 / 4
        0 ≤ u' ∧ u' < 1 ∧ figureEightC1Loop.pos (u + 1 / 4) = figureEightC1Loop.pos u' := by
      intro u hu0 hu1; split_ifs with h
      · exact ⟨by linarith, by linarith, rfl⟩
      · refine ⟨by linarith, by linarith, ?_⟩
        rw [show u + 1 / 4 = (u - 3 / 4) + 1 by ring, figureEightC1Loop.periodic]
    obtain ⟨hs1_0, hs1_1, hs1_eq⟩ := hreduce t₁ ht1_0 ht1_1
    obtain ⟨hs2_0, hs2_1, hs2_eq⟩ := hreduce t₂ ht2_0 ht2_1
    set s₁ := if t₁ < 3 / 4 then t₁ + 1 / 4 else t₁ - 3 / 4
    set s₂ := if t₂ < 3 / 4 then t₂ + 1 / 4 else t₂ - 3 / 4
    have heq' : figureEightC1Loop.pos s₁ = figureEightC1Loop.pos s₂ := hs1_eq.symm.trans (heq.trans hs2_eq)
    have hs_ne : s₁ ≠ s₂ := by
      intro h; dsimp only [s₁, s₂] at h; split_ifs at h <;> linarith
    have hpair : (s₁ = 0 ∧ s₂ = 1 / 2) ∨ (s₁ = 1 / 2 ∧ s₂ = 0) := by
      rcases lt_or_gt_of_ne hs_ne with h12 | h21
      · have hm := figureEightC1Loop.selfIntersections_complete hs1_0 h12 hs2_1 heq'
        have h' : (s₁, s₂) = (0, 1 / 2) := by simpa [figureEightC1Loop] using hm
        exact Or.inl ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
      · have hm := figureEightC1Loop.selfIntersections_complete hs2_0 h21 hs1_1 heq'.symm
        have h' : (s₂, s₁) = (0, 1 / 2) := by simpa [figureEightC1Loop] using hm
        exact Or.inr ⟨congrArg Prod.snd h', congrArg Prod.fst h'⟩
    have ht_eq : t₁ = 1 / 4 ∧ t₂ = 3 / 4 := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (dsimp only [s₁, s₂] at h1 h2; split_ifs at h1 h2 <;> constructor <;> linarith)
    simp [ht_eq.1, ht_eq.2]

/-- Abstract `1`-piece, `1`-crossing figure-eight evaluation (`cross2 < 0` at crossing):
the 3 arcs decompose into a 1-arc bounded lobe `[(r1, true)]` of area `A₁ > 0`, a 2-arc bounded
lobe `[(r0, false), (r2, false)]` of area `A₂ > 0`, and a 3-arc outer face, giving
`masterField = Real.exp (-(A₁ + A₂) / 2)`. -/
private theorem figureEight1_masterField_eq_exp (γ : GenericPiecewiseC1Loop)
    (hnum : γ.numPieces = 1)
    {c₀ : (Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)}
    (hcr : γ.crossings = [c₀])
    (hneg_cr : cross2 (γ.pieceVel c₀.1.1 c₀.1.2) (γ.pieceVel c₀.2.1 c₀.2.2) < 0)
    {A₁ A₂ : ℝ} (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂)
    (hA₁_eq : (1 / 2 : ℝ) * ∫ t in c₀.1.2..c₀.2.2, cross2 (γ.piecePos c₀.1.1 t) (γ.pieceVel c₀.1.1 t) = A₁)
    (hA₂_eq : -((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..c₀.1.2, cross2 (γ.piecePos c₀.1.1 t) (γ.pieceVel c₀.1.1 t)) +
      -((1 / 2 : ℝ) * ∫ t in c₀.2.2..1, cross2 (γ.piecePos c₀.2.1 t) (γ.pieceVel c₀.2.1 t)) = A₂) :
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-(A₁ + A₂) / 2) := by
  let G := γ.toPlaneGraph
  let P := γ.toPlanarMap
  have hcl : γ.crossings.length = 1 := congrArg List.length hcr
  have hna : γ.numArcs = 3 := by unfold GenericPiecewiseC1Loop.numArcs; omega
  have hsp := γ.crossings_spec c₀ (by rw [hcr]; exact List.mem_singleton_self _)
  let k0 : Fin γ.numPieces := ⟨0, by omega⟩
  have hk0_eq : ∀ k : Fin γ.numPieces, k = k0 := fun k => Fin.ext (by have := k.2; dsimp [k0]; omega)
  let r0 : Fin γ.numArcs := ⟨0, by omega⟩
  let r1 : Fin γ.numArcs := ⟨1, by omega⟩
  let r2 : Fin γ.numArcs := ⟨2, by omega⟩
  have hknot_vals : γ.knot r0 = (k0, 0) ∧ γ.knot r1 = c₀.1 ∧ γ.knot r2 = c₀.2 := by
    have hm0 : (k0, 0) ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr (Or.inl rfl)
    have hm1 : c₀.1 ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨c₀, by rw [hcr]; simp, Or.inl rfl⟩))
    have hm2 : c₀.2 ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨c₀, by rw [hcr]; simp, Or.inr rfl⟩))
    let i0 := γ.knotIdx hm0; let i1 := γ.knotIdx hm1; let i2 := γ.knotIdx hm2
    have hlt_gp : ∀ {a b : Fin γ.numArcs}, γ.globalParam (γ.knot a) < γ.globalParam (γ.knot b) → a.1 < b.1 :=
      fun h => (γ.knot_strictMono.lt_iff_lt).mp h
    have h01 : i0.1 < i1.1 := hlt_gp (by
      rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam
      rw [hk0_eq c₀.1.1]; dsimp [k0]; linarith only [hsp.1])
    have h12 : i1.1 < i2.1 := hlt_gp (by
      rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam; exact hsp.2.2.2.2.1)
    have h2lt : i2.1 < 3 := by have := i2.2; omega
    have he0 : i0 = r0 := Fin.ext (by dsimp [r0]; omega)
    have he1 : i1 = r1 := Fin.ext (by dsimp [r1]; omega)
    have he2 : i2 = r2 := Fin.ext (by dsimp [r2]; omega)
    exact ⟨he0 ▸ γ.knot_knotIdx hm0, he1 ▸ γ.knot_knotIdx hm1, he2 ▸ γ.knot_knotIdx hm2⟩
  rcases hknot_vals with ⟨hk0, hk1, hk2⟩
  have hae0 : γ.arcEnd r0 = c₀.1.2 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r0]; omega)]
    have h1 : γ.knot ⟨r0.1 + 1, by dsimp [r0]; omega⟩ = γ.knot r1 := rfl
    rw [h1, hk0, hk1, hk0_eq c₀.1.1]; simp
  have hae1 : γ.arcEnd r1 = c₀.2.2 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r1]; omega)]
    have h1 : γ.knot ⟨r1.1 + 1, by dsimp [r1]; omega⟩ = γ.knot r2 := rfl
    rw [h1, hk1, hk2, hk0_eq c₀.1.1, hk0_eq c₀.2.1]; simp
  have hae2 : γ.arcEnd r2 = 1 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_neg (by dsimp [r2]; omega)]
  have hci : γ.cornerKnotIdx k0 = r0 := γ.knot_injective ((γ.knot_cornerKnotIdx k0).trans hk0.symm)
  have hp0 : finPrev γ.numArcs_pos r0 = r2 := Fin.ext (by simp [finPrev, r0, r2, hna])
  have hp1 : finPrev γ.numArcs_pos r1 = r0 := Fin.ext (by simp [finPrev, r1, r0, hna])
  have hp2 : finPrev γ.numArcs_pos r2 = r1 := Fin.ext (by simp [finPrev, r2, r1, hna])
  have hφ_2t : G.φ (r2, true) = (r0, true) := by simpa [G, hci, hp0] using (γ.toPlaneGraph_σ_at_corner k0).2.2.1
  have hφ_0f : G.φ (r0, false) = (r2, false) := by simpa [G, hci, hp0] using (γ.toPlaneGraph_σ_at_corner k0).2.2.2
  let v0 : Fin γ.crossings.length := ⟨0, by rw [hcr]; simp⟩
  have hcv0 : γ.crossings[v0.1]'v0.2 = c₀ := by simp [v0, hcr]
  have hcr_σ := (γ.toPlaneGraph_σ_at_crossing v0).2 (by rwa [hcv0])
  have hki1 : γ.knotIdx ((γ.mem_allKnotsList_iff (γ.crossings[v0.1]'v0.2).1).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem v0.2, Or.inl rfl⟩))) = r1 :=
    γ.knot_injective ((γ.knot_knotIdx _).trans (by rw [hcv0, hk1]))
  have hki2 : γ.knotIdx ((γ.mem_allKnotsList_iff (γ.crossings[v0.1]'v0.2).2).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem v0.2, Or.inr rfl⟩))) = r2 :=
    γ.knot_injective ((γ.knot_knotIdx _).trans (by rw [hcv0, hk2]))
  rw [hki1, hki2, hp1, hp2] at hcr_σ
  have hφ_1t : G.φ (r1, true) = (r1, true) := hcr_σ.1
  have hφ_0t : G.φ (r0, true) = (r1, false) := hcr_σ.2.1
  have hφ_2f : G.φ (r2, false) = (r0, false) := hcr_σ.2.2.1
  have hφ_1f : G.φ (r1, false) = (r2, true) := hcr_σ.2.2.2
  let B₁ : List (γ.GraphEdge × Bool) := [(r0, false), (r2, false)]
  let B₂ : List (γ.GraphEdge × Bool) := [(r1, true)]
  let Bout : List (γ.GraphEdge × Bool) := [(r0, true), (r1, false), (r2, true)]
  have hcyc1 := permOrbitList_of_cycle G.φ (L := B₁) (by simp [B₁]) (by simp [B₁, r0, r2]) (fun k hk => by
    simp only [B₁, List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp [B₁, hφ_0f, hφ_2f])
  have hcyc2 := permOrbitList_of_cycle G.φ (L := B₂) (by simp [B₂]) (by simp [B₂]) (fun k hk => by
    simp only [B₂, List.length_cons, List.length_nil] at hk
    interval_cases k; simp [B₂, hφ_1t])
  have hcyco := permOrbitList_of_cycle G.φ (L := Bout) (by simp [Bout]) (by simp [Bout, r0, r1, r2]) (fun k hk => by
    simp only [Bout, List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp [Bout, hφ_0t, hφ_1f, hφ_2t])
  have horb1 : permOrbitList G.φ (r0, false) = B₁ := hcyc1.2.1
  have horb2 : permOrbitList G.φ (r1, true) = B₂ := hcyc2.2.1
  have hfalse : ∀ r : Fin γ.numArcs, γ.toPlaneGraph.dartGreenIntegral (r, false) =
      -γ.toPlaneGraph.dartGreenIntegral (r, true) := fun r => arcGreenIntegral_reverse _
  have hA2 : G.faceSignedArea (permOrbitMk G.φ (r0, false)) = A₂ := by
    rw [G.faceSignedArea_eq_signedArea_orbitList, horb1]
    simp only [G, B₁, EmbeddedPiecewiseC1Graph.signedArea, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hfalse, γ.dartGreenIntegral_true_eq, hk0, hae0, hk2, hae2]
    rw [← hk0_eq c₀.1.1]; exact hA₂_eq
  have hA1 : G.faceSignedArea (permOrbitMk G.φ (r1, true)) = A₁ := by
    rw [G.faceSignedArea_eq_signedArea_orbitList, horb2]
    simp only [G, B₂, EmbeddedPiecewiseC1Graph.signedArea, List.map_singleton, List.sum_singleton,
      γ.dartGreenIntegral_true_eq, hk1, hae1]
    exact hA₁_eq
  have hf1_ne : permOrbitMk G.φ (r0, false) ≠ P.outerFace := fun h => by
    have hn := γ.toPlanarMap_outerFace_neg; rw [← h, hA2] at hn; linarith only [hn, hA₂_pos]
  have hf2_ne : permOrbitMk G.φ (r1, true) ≠ P.outerFace := fun h => by
    have hn := γ.toPlanarMap_outerFace_neg; rw [← h, hA1] at hn; linarith only [hn, hA₁_pos]
  have hne_12 : permOrbitMk G.φ (r0, false) ≠ permOrbitMk G.φ (r1, true) := fun h => by
    have hm := (hcyc2.1 (r0, false)).mp h; simp [B₂, r0, r1] at hm
  have hfout_eq : permOrbitMk G.φ (r0, true) = P.outerFace := by
    obtain ⟨⟨r, b⟩, hr⟩ := permOrbitMk_surjective G.φ P.outerFace
    have hr_cases : r = r0 ∨ r = r1 ∨ r = r2 := by
      have hlt : r.1 < 3 := by have := r.2; omega
      interval_cases hrv : r.1
      · exact Or.inl (Fin.ext hrv)
      · exact Or.inr (Or.inl (Fin.ext hrv))
      · exact Or.inr (Or.inr (Fin.ext hrv))
    have h6 : (r, b) ∈ B₁ ∨ (r, b) ∈ B₂ ∨ (r, b) ∈ Bout := by
      rcases hr_cases with rfl | rfl | rfl <;> cases b <;> simp [B₁, B₂, Bout]
    rcases h6 with hm1 | hm2 | hmo
    · exfalso; exact hf1_ne (((hcyc1.1 _).mpr hm1).symm.trans hr)
    · exfalso; exact hf2_ne (((hcyc2.1 _).mpr hm2).symm.trans hr)
    · exact (((hcyco.1 (r, b)).mpr hmo).symm.trans hr)
  have hcan_eq : γ.canonicalWalk = [(r0, true)] ++ [(r1, true)] ++ [(r2, true)] := by
    unfold GenericPiecewiseC1Loop.canonicalWalk
    have hfr : List.finRange γ.numArcs = [r0, r1, r2] := by
      apply List.ext_getElem (by simp [hna])
      intro n hn1 hn2; simp only [List.getElem_finRange]
      have hlt : n < 3 := by simp at hn2; exact hn2
      interval_cases n <;> rfl
    rw [hfr]; rfl
  rw [hcan_eq]
  have hmf := masterField_figureEight_split P
    (U₁ := [(r0, true)]) (Mid := [(r1, true)]) (U₂ := [(r2, true)])
    (B₁ := B₁) (B₂ := B₂)
    (f₁ := permOrbitMk G.φ (r0, false)) (f₂ := permOrbitMk G.φ (r1, true))
    hf1_ne hf2_ne hne_12
    (fun d hd => (hcyc1.1 d).mp hd)
    (fun d hd => (hcyc2.1 d).mp hd)
    (fun d hd => ⟨(hcyc1.1 d).mpr hd, ((hcyco.1 (G.α d)).mpr (by
      simp only [B₁, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [Bout, EmbeddedPiecewiseC1Graph.α])).trans hfout_eq⟩)
    (fun d hd => ⟨(hcyc2.1 d).mpr hd, ((hcyco.1 (G.α d)).mpr (by
      simp only [B₂, List.mem_singleton] at hd; rw [hd]; simp [Bout, EmbeddedPiecewiseC1Graph.α])).trans hfout_eq⟩)
    (fun U V d _ hUV => hcyc1.2.2 U V d hUV)
    (fun U V d _ hUV => hcyc2.2.2 U V d hUV)
    (Or.inr rfl) (Or.inl rfl)
  change P.masterField _ = _
  rw [hmf]
  change Real.exp (-(G.faceSignedArea (permOrbitMk G.φ (r0, false)) +
    G.faceSignedArea (permOrbitMk G.φ (r1, true))) / 2) = _
  rw [hA1, hA2]; congr 1; ring

/-- Exact intrinsic master field `Real.exp (-4 / 3)` and corner-preserving approximation limit
for the smooth curved figure-eight `figureEightShiftedLoop` (`m = 1`, `K = 1`, bounded face areas
`4 / 3` and `4 / 3`). -/
theorem figureEightShiftedLoop_masterField :
    figureEightShiftedLoop.toPlanarMap.masterField figureEightShiftedLoop.canonicalWalk =
      Real.exp (-4 / 3) ∧
    ∀ {c_gap : ℝ}, 0 < c_gap →
      ∃ δ_stab : ℝ, 0 < δ_stab ∧
        ∀ (partSeq : ℕ → CornerPreservingPartition 1),
          Tendsto (fun n : ℕ => (partSeq n).mesh Nat.zero_lt_one) atTop (nhds 0) →
          (∃ N_adm, ∀ n ≥ N_adm, figureEightShiftedLoop.IsAdmissiblePartition c_gap (partSeq n)) →
          ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n →
              figureEightShiftedLoop.InscribedGenericCert (partSeq n)),
            Tendsto (fun n : ℕ =>
                if hn : N_stab ≤ n then
                  (figureEightShiftedLoop.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                    (figureEightShiftedLoop.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
                else 0)
              atTop (nhds (Real.exp (-4 / 3))) := by
  have hint_sh : ∀ a b : ℝ, (1 / 2 : ℝ) * ∫ t in a..b,
      cross2 (figureEightC1Loop.pos (t + 1 / 4)) (figureEightC1Loop.vel (t + 1 / 4)) =
      (1 / 2 : ℝ) * ∫ u in (a + 1 / 4)..(b + 1 / 4),
        cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u) := fun a b => by
    rw [intervalIntegral.integral_comp_add_right
      (fun u => cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u)) (1 / 4 : ℝ)]
  have hper_f : Function.Periodic (fun u => cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u)) 1 :=
    fun u => by dsimp only; rw [figureEightC1Loop.periodic, figureEightC1Loop.vel_periodic]
  have hmf : figureEightShiftedLoop.toPlanarMap.masterField figureEightShiftedLoop.canonicalWalk =
      Real.exp (-4 / 3) := by
    have hneg : cross2 (figureEightShiftedLoop.pieceVel (0 : Fin 1) (1 / 4))
        (figureEightShiftedLoop.pieceVel (0 : Fin 1) (3 / 4)) < 0 := by
      change cross2 (figureEightC1Loop.vel (1 / 4 + 1 / 4)) (figureEightC1Loop.vel (3 / 4 + 1 / 4)) < 0
      rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by ring, show (3 / 4 + 1 / 4 : ℝ) = 0 + 1 by ring,
        figureEightC1Loop.vel_periodic]
      unfold figureEightC1Loop cross2
      simp only [mul_zero, Real.cos_zero, mul_one, show 2 * π * (1 / 2 : ℝ) = π by ring,
        show 4 * π * (1 / 2 : ℝ) = 2 * π by ring, Real.cos_pi, Real.cos_two_pi]
      have hval : 2 * π * -1 * (4 * π) - 4 * π * (2 * π) = -(16 * π ^ 2) := by ring
      rw [hval]; nlinarith [Real.pi_pos]
    have hA1 : (1 / 2 : ℝ) * ∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ),
        cross2 (figureEightShiftedLoop.piecePos (0 : Fin 1) t)
          (figureEightShiftedLoop.pieceVel (0 : Fin 1) t) = 4 / 3 := by
      change (1 / 2 : ℝ) * ∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ),
        cross2 (figureEightC1Loop.pos (t + 1 / 4)) (figureEightC1Loop.vel (t + 1 / 4)) = 4 / 3
      rw [hint_sh, show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by ring, show (3 / 4 + 1 / 4 : ℝ) = 1 by ring]
      exact figureEightC1Loop_lobe_areas.2.1
    have hA2 : -((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 4 : ℝ),
        cross2 (figureEightShiftedLoop.piecePos (0 : Fin 1) t)
          (figureEightShiftedLoop.pieceVel (0 : Fin 1) t)) +
      -((1 / 2 : ℝ) * ∫ t in (3 / 4 : ℝ)..(1 : ℝ),
        cross2 (figureEightShiftedLoop.piecePos (0 : Fin 1) t)
          (figureEightShiftedLoop.pieceVel (0 : Fin 1) t)) = 4 / 3 := by
      change -((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 4 : ℝ),
          cross2 (figureEightC1Loop.pos (t + 1 / 4)) (figureEightC1Loop.vel (t + 1 / 4))) +
        -((1 / 2 : ℝ) * ∫ t in (3 / 4 : ℝ)..(1 : ℝ),
          cross2 (figureEightC1Loop.pos (t + 1 / 4)) (figureEightC1Loop.vel (t + 1 / 4))) = 4 / 3
      rw [hint_sh, hint_sh, zero_add, show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by ring,
        show (3 / 4 + 1 / 4 : ℝ) = 1 by ring, show (1 + 1 / 4 : ℝ) = 1 / 4 + 1 by ring]
      have hshift1 : ∫ u in (1 : ℝ)..(1 / 4 + 1 : ℝ), cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u) =
          ∫ u in (0 : ℝ)..(1 / 4 : ℝ), cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u) := by
        have h := intervalIntegral.integral_comp_add_right
          (fun u => cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u)) (1 : ℝ)
          (a := (0 : ℝ)) (b := 1 / 4)
        rw [zero_add] at h
        rw [← h]; congr 1; funext u; exact hper_f u
      rw [hshift1]
      have hcont : Continuous (fun u => cross2 (figureEightC1Loop.pos u) (figureEightC1Loop.vel u)) := by
        unfold cross2
        exact ((continuous_fst.comp figureEightC1Loop.cont_pos).mul (continuous_snd.comp figureEightC1Loop.cont_vel)).sub
          ((continuous_snd.comp figureEightC1Loop.cont_pos).mul (continuous_fst.comp figureEightC1Loop.cont_vel))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 (1 / 4))
        (hcont.intervalIntegrable (μ := volume) (1 / 4) (1 / 2))
      have hlobe1 := figureEightC1Loop_lobe_areas.1
      unfold RegularC1ClosedCurve.curvedArcSignedArea at hlobe1
      linarith only [hadd, hlobe1]
    have hev := figureEight1_masterField_eq_exp figureEightShiftedLoop rfl
      (c₀ := (((0 : Fin 1), (1 / 4 : ℝ)), ((0 : Fin 1), (3 / 4 : ℝ)))) rfl hneg
      (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (0 : ℝ) < 4 / 3) hA1 hA2
    have hexp : Real.exp (-(4 / 3 + 4 / 3 : ℝ) / 2) = Real.exp (-4 / 3) := by congr 1; ring
    exact hev.trans hexp
  refine ⟨hmf, fun hc => ?_⟩
  obtain ⟨δ_s, hδ_s, hlim⟩ := figureEightShiftedLoop.tendsto_piecewiseC1_masterField hc
  refine ⟨δ_s, hδ_s, fun partSeq hmesh hadm => ?_⟩
  obtain ⟨N_s, hcert, _, _, _, hconv⟩ := hlim partSeq hmesh hadm
  exact ⟨N_s, hcert, hmf ▸ hconv⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
