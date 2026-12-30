/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerPlanarLimit
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalFaceEval

/-!
# Reusable Figure-Eight and 4-Piece Bowtie Master-Field Evaluation

1. `masterField_figureEight_split`: abstract spanning-tree-independent evaluation lemma for ANY
   `P : PlanarPiecewiseC1Map V E` and walk `W = U₁ ++ Mid ++ U₂` where `B₁ = U₂ ++ U₁` (forward or
   reverse) and `B₂ = Mid` (forward or reverse) bound two distinct bounded faces `f₁, f₂` whose
   edges all border `P.outerFace`, giving `P.masterField W = Real.exp (-(A₁ + A₂) / 2)`.
2. `bowtie4_masterField_eq_exp`: specialization to ANY `4`-piece, `1`-crossing
   `GenericPiecewiseC1Loop` with `crossings = [c₀]` where `c₀` crosses pieces `1` and `3` with
   `cross2 (v₁) (v₃) > 0`, giving exact bounded face areas `A₁, A₂` and
   `masterField = Real.exp (-(A₁ + A₂) / 2)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Abstract Cyclic-Split Figure-Eight Evaluation -/

/-- Abstract figure-eight master-field evaluation for a cyclically split walk `W = U₁ ++ Mid ++ U₂`:
if `B₁` and `B₂` are the `φ`-cycles of two distinct bounded faces `f₁, f₂` bordering `P.outerFace`,
`Mid` is either `B₂` or `B₂.reverse.map α`, and `U₂ ++ U₁` is either `B₁` or `B₁.reverse.map α`,
then `P.masterField (U₁ ++ Mid ++ U₂) = Real.exp (-(faceSignedArea f₁ + faceSignedArea f₂) / 2)`. -/
theorem masterField_figureEight_split {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (P : PlanarPiecewiseC1Map V E)
    {U₁ Mid U₂ B₁ B₂ : List (E × Bool)}
    {f₁ f₂ : P.toEmbeddedPiecewiseC1Graph.Face}
    (hf₁ : f₁ ≠ P.outerFace) (hf₂ : f₂ ≠ P.outerFace) (hne : f₁ ≠ f₂)
    (hcov₁ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ → d ∈ B₁)
    (hcov₂ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ → d ∈ B₂)
    (hface₁ : ∀ d ∈ B₁, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hface₂ : ∀ d ∈ B₂, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc₁ : ∀ U V d, d ∈ B₁ → B₁ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail = V ++ U)
    (hcyc₂ : ∀ U V d, d ∈ B₂ → B₂ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail = V ++ U)
    (hU : U₂ ++ U₁ = B₁ ∨ U₂ ++ U₁ = B₁.reverse.map P.toEmbeddedPiecewiseC1Graph.α)
    (hMid : Mid = B₂ ∨ Mid = B₂.reverse.map P.toEmbeddedPiecewiseC1Graph.α) :
    P.masterField (U₁ ++ Mid ++ U₂) =
      Real.exp (-(P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₁ +
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₂) / 2) := by
  obtain ⟨i₁, hi₁, hAi₁⟩ := PlanarPiecewiseC1Map.exists_peeledIndex P hf₁
  obtain ⟨i₂, hi₂, hAi₂⟩ := PlanarPiecewiseC1Map.exists_peeledIndex P hf₂
  have hi_ne : i₁ ≠ i₂ := fun h => hne (hi₁.symm.trans (h ▸ hi₂))
  have hwB1 : PlanarPiecewiseC1Map.dartListWord P B₁ = [(i₁, true)] := by
    have hm : P.toCombinatorialPlanarMap.peeledAnchorDart i₁ ∈ B₁ :=
      PlanarPiecewiseC1Map.peeledAnchorDart_mem_of_face_eq P fun d hd => hcov₁ d (hd.trans hi₁)
    have h := PlanarPiecewiseC1Map.dartListWord_outerChain_hit P (R := []) hm
      (fun d hd hne' => PlanarPiecewiseC1Map.dartListWord_eq_nil_of_outerChain_other P
        (hi₁.symm ▸ (hface₁ d hd).1) (hface₁ d hd).2 hne')
      (fun U V hUV => by simpa only [List.append_nil] using hcyc₁ U V _ hm hUV)
    simpa only [PlanarPiecewiseC1Map.dartListWord_nil, wordInv, List.map_nil, List.reverse_nil, List.append_nil] using h
  have hwB2 : PlanarPiecewiseC1Map.dartListWord P B₂ = [(i₂, true)] := by
    have hm : P.toCombinatorialPlanarMap.peeledAnchorDart i₂ ∈ B₂ :=
      PlanarPiecewiseC1Map.peeledAnchorDart_mem_of_face_eq P fun d hd => hcov₂ d (hd.trans hi₂)
    have h := PlanarPiecewiseC1Map.dartListWord_outerChain_hit P (R := []) hm
      (fun d hd hne' => PlanarPiecewiseC1Map.dartListWord_eq_nil_of_outerChain_other P
        (hi₂.symm ▸ (hface₂ d hd).1) (hface₂ d hd).2 hne')
      (fun U V hUV => by simpa only [List.append_nil] using hcyc₂ U V _ hm hUV)
    simpa only [PlanarPiecewiseC1Map.dartListWord_nil, wordInv, List.map_nil, List.reverse_nil, List.append_nil] using h
  have hwU : ∃ s₁ : Bool, PlanarPiecewiseC1Map.dartListWord P (U₂ ++ U₁) = [(i₁, s₁)] := by
    rcases hU with h | h
    · exact ⟨true, h ▸ hwB1⟩
    · refine ⟨false, ?_⟩; rw [h, PlanarPiecewiseC1Map.dartListWord_revWalk, hwB1]; rfl
  have hwMid : ∃ s₂ : Bool, PlanarPiecewiseC1Map.dartListWord P Mid = [(i₂, s₂)] := by
    rcases hMid with h | h
    · exact ⟨true, h ▸ hwB2⟩
    · refine ⟨false, ?_⟩; rw [h, PlanarPiecewiseC1Map.dartListWord_revWalk, hwB2]; rfl
  rcases hwU with ⟨s₁, hs₁⟩; rcases hwMid with ⟨s₂, hs₂⟩
  have hsplit : (PlanarPiecewiseC1Map.dartListWord P U₁ = [(i₁, s₁)] ∧
      PlanarPiecewiseC1Map.dartListWord P U₂ = []) ∨
      (PlanarPiecewiseC1Map.dartListWord P U₁ = [] ∧
      PlanarPiecewiseC1Map.dartListWord P U₂ = [(i₁, s₁)]) := by
    rw [PlanarPiecewiseC1Map.dartListWord_append] at hs₁
    cases h2 : PlanarPiecewiseC1Map.dartListWord P U₂ with
    | nil => rw [h2, List.nil_append] at hs₁; exact Or.inl ⟨hs₁, rfl⟩
    | cons x xs =>
      rw [h2, List.cons_append] at hs₁; injection hs₁ with hx htl
      have hxs := List.append_eq_nil_iff.mp htl
      exact Or.inr ⟨hxs.2, by rw [hx, hxs.1]⟩
  rw [PlanarPiecewiseC1Map.masterField_eq_levy,
    PlanarPiecewiseC1Map.dartListWord_append, PlanarPiecewiseC1Map.dartListWord_append, hs₂]
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, List.append_nil,
      show [(i₁, s₁)] ++ [(i₂, s₂)] = [(i₁, s₁), (i₂, s₂)] from rfl,
      levyMasterField_no_repeat _ _ (fun p q hpq => by fin_cases p <;> fin_cases q <;> simp_all)]
    simp only [wordArea, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hAi₁, hAi₂]
  · rw [h1, h2, List.nil_append,
      show [(i₂, s₂)] ++ [(i₁, s₁)] = [(i₂, s₂), (i₁, s₁)] from rfl,
      levyMasterField_no_repeat _ _ (fun p q hpq => by fin_cases p <;> fin_cases q <;> simp_all [hi_ne.symm])]
    simp only [wordArea, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hAi₁, hAi₂]
    congr 1; ring

/-! ### 2. Reusable 4-Piece Bowtie Master-Field Evaluation (`bowtie4_masterField_eq_exp`) -/

/-- For ANY `4`-piece, `1`-crossing `GenericPiecewiseC1Loop` with `crossings = [c₀]` where `c₀`
crosses pieces `1` and `3` with positive determinant `cross2 (v₁) (v₃) > 0`, the 6 curved arcs
form two 3-arc bounded lobes (`(5, 0, 1)` forward CCW and `(4, 3, 2)` backward CCW) and a 6-arc
outer face, and the exact intrinsic master field equals `Real.exp (-(A₁ + A₂) / 2)`. -/
theorem bowtie4_masterField_eq_exp (γ : GenericPiecewiseC1Loop)
    (hnum : γ.numPieces = 4)
    {c₀ : (Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)}
    (hcr : γ.crossings = [c₀])
    (hc1 : c₀.1.1.1 = 1) (hc2 : c₀.2.1.1 = 3)
    (hpos_cr : 0 < cross2 (γ.pieceVel c₀.1.1 c₀.1.2) (γ.pieceVel c₀.2.1 c₀.2.2))
    {A₁ A₂ : ℝ} (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂)
    (hA₁_eq :
      (1 / 2 : ℝ) * (∫ t in c₀.2.2..1, cross2 (γ.piecePos c₀.2.1 t) (γ.pieceVel c₀.2.1 t)) +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, cross2 (γ.piecePos ⟨0, by omega⟩ t) (γ.pieceVel ⟨0, by omega⟩ t)) +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..c₀.1.2, cross2 (γ.piecePos c₀.1.1 t) (γ.pieceVel c₀.1.1 t)) = A₁)
    (hA₂_eq :
      -((1 / 2 : ℝ) * (∫ t in c₀.1.2..1, cross2 (γ.piecePos c₀.1.1 t) (γ.pieceVel c₀.1.1 t)) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, cross2 (γ.piecePos ⟨2, by omega⟩ t) (γ.pieceVel ⟨2, by omega⟩ t)) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..c₀.2.2, cross2 (γ.piecePos c₀.2.1 t) (γ.pieceVel c₀.2.1 t))) = A₂) :
    let G := γ.toPlaneGraph
    let r0 : Fin γ.numArcs := ⟨0, γ.numArcs_pos⟩
    let r2 : Fin γ.numArcs := ⟨2, by
      have hcl : γ.crossings.length = 1 := congrArg List.length hcr
      unfold GenericPiecewiseC1Loop.numArcs; omega⟩
    G.faceSignedArea (permOrbitMk G.φ (r0, true)) = A₁ ∧
    G.faceSignedArea (permOrbitMk G.φ (r2, false)) = A₂ ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-(A₁ + A₂) / 2) := by
  let G := γ.toPlaneGraph
  let P := γ.toPlanarMap
  have hcl : γ.crossings.length = 1 := congrArg List.length hcr
  have hna : γ.numArcs = 6 := by unfold GenericPiecewiseC1Loop.numArcs; omega
  have hsp := γ.crossings_spec c₀ (by rw [hcr]; exact List.mem_singleton_self _)
  let k0 : Fin γ.numPieces := ⟨0, by omega⟩
  let k1 : Fin γ.numPieces := ⟨1, by omega⟩
  let k2 : Fin γ.numPieces := ⟨2, by omega⟩
  let k3 : Fin γ.numPieces := ⟨3, by omega⟩
  have hc1_eq : c₀.1.1 = k1 := Fin.ext hc1
  have hc2_eq : c₀.2.1 = k3 := Fin.ext hc2
  let r0 : Fin γ.numArcs := ⟨0, by omega⟩
  let r1 : Fin γ.numArcs := ⟨1, by omega⟩
  let r2 : Fin γ.numArcs := ⟨2, by omega⟩
  let r3 : Fin γ.numArcs := ⟨3, by omega⟩
  let r4 : Fin γ.numArcs := ⟨4, by omega⟩
  let r5 : Fin γ.numArcs := ⟨5, by omega⟩
  have hknot_vals :
      γ.knot r0 = (k0, 0) ∧ γ.knot r1 = (k1, 0) ∧ γ.knot r2 = c₀.1 ∧
      γ.knot r3 = (k2, 0) ∧ γ.knot r4 = (k3, 0) ∧ γ.knot r5 = c₀.2 := by
    have hm0 : (k0, 0) ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr (Or.inl rfl)
    have hm1 : (k1, 0) ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr (Or.inl rfl)
    have hm2 : c₀.1 ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨c₀, by rw [hcr]; simp, Or.inl rfl⟩))
    have hm3 : (k2, 0) ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr (Or.inl rfl)
    have hm4 : (k3, 0) ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr (Or.inl rfl)
    have hm5 : c₀.2 ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff _).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨c₀, by rw [hcr]; simp, Or.inr rfl⟩))
    let i0 := γ.knotIdx hm0; let i1 := γ.knotIdx hm1; let i2 := γ.knotIdx hm2
    let i3 := γ.knotIdx hm3; let i4 := γ.knotIdx hm4; let i5 := γ.knotIdx hm5
    have hlt_gp : ∀ {a b : Fin γ.numArcs}, γ.globalParam (γ.knot a) < γ.globalParam (γ.knot b) → a.1 < b.1 :=
      fun h => (γ.knot_strictMono.lt_iff_lt).mp h
    have h01 : i0.1 < i1.1 := hlt_gp (by rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam; norm_num [k0, k1])
    have h12 : i1.1 < i2.1 := hlt_gp (by rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam; simp [k1, hc1]; exact hsp.1)
    have h23 : i2.1 < i3.1 := hlt_gp (by rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam; simp [k2, hc1]; linarith only [hsp.2.1])
    have h34 : i3.1 < i4.1 := hlt_gp (by rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam; norm_num [k2, k3])
    have h45 : i4.1 < i5.1 := hlt_gp (by rw [γ.knot_knotIdx, γ.knot_knotIdx]; unfold GenericPiecewiseC1Loop.globalParam; simp [k3, hc2]; exact hsp.2.2.1)
    have h5lt : i5.1 < 6 := by have := i5.2; omega
    have he0 : i0 = r0 := Fin.ext (by dsimp only [r0]; omega)
    have he1 : i1 = r1 := Fin.ext (by dsimp only [r1]; omega)
    have he2 : i2 = r2 := Fin.ext (by dsimp only [r2]; omega)
    have he3 : i3 = r3 := Fin.ext (by dsimp only [r3]; omega)
    have he4 : i4 = r4 := Fin.ext (by dsimp only [r4]; omega)
    have he5 : i5 = r5 := Fin.ext (by dsimp only [r5]; omega)
    exact ⟨he0 ▸ γ.knot_knotIdx hm0, he1 ▸ γ.knot_knotIdx hm1, he2 ▸ γ.knot_knotIdx hm2,
           he3 ▸ γ.knot_knotIdx hm3, he4 ▸ γ.knot_knotIdx hm4, he5 ▸ γ.knot_knotIdx hm5⟩
  rcases hknot_vals with ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩
  have hae0 : γ.arcEnd r0 = 1 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r0]; omega)]
    have h1 : γ.knot ⟨r0.1 + 1, by dsimp [r0]; omega⟩ = γ.knot r1 := rfl
    rw [h1, hk0, hk1]; simp [k0, k1]
  have hae1 : γ.arcEnd r1 = c₀.1.2 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r1]; omega)]
    have h1 : γ.knot ⟨r1.1 + 1, by dsimp [r1]; omega⟩ = γ.knot r2 := rfl
    rw [h1, hk1, hk2, hc1_eq]; simp
  have hae2 : γ.arcEnd r2 = 1 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r2]; omega)]
    have h1 : γ.knot ⟨r2.1 + 1, by dsimp [r2]; omega⟩ = γ.knot r3 := rfl
    rw [h1, hk2, hk3, hc1_eq]; simp [k1, k2]
  have hae3 : γ.arcEnd r3 = 1 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r3]; omega)]
    have h1 : γ.knot ⟨r3.1 + 1, by dsimp [r3]; omega⟩ = γ.knot r4 := rfl
    rw [h1, hk3, hk4]; simp [k2, k3]
  have hae4 : γ.arcEnd r4 = c₀.2.2 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_pos (by dsimp [r4]; omega)]
    have h1 : γ.knot ⟨r4.1 + 1, by dsimp [r4]; omega⟩ = γ.knot r5 := rfl
    rw [h1, hk4, hk5, hc2_eq]; simp
  have hae5 : γ.arcEnd r5 = 1 := by
    unfold GenericPiecewiseC1Loop.arcEnd; rw [dif_neg (by dsimp [r5]; omega)]
  have hci0 : γ.cornerKnotIdx k0 = r0 := γ.knot_injective ((γ.knot_cornerKnotIdx k0).trans hk0.symm)
  have hci1 : γ.cornerKnotIdx k1 = r1 := γ.knot_injective ((γ.knot_cornerKnotIdx k1).trans hk1.symm)
  have hci2 : γ.cornerKnotIdx k2 = r3 := γ.knot_injective ((γ.knot_cornerKnotIdx k2).trans hk3.symm)
  have hci3 : γ.cornerKnotIdx k3 = r4 := γ.knot_injective ((γ.knot_cornerKnotIdx k3).trans hk4.symm)
  have hp0 : finPrev γ.numArcs_pos r0 = r5 := Fin.ext (by simp [finPrev, r0, r5, hna])
  have hp1 : finPrev γ.numArcs_pos r1 = r0 := Fin.ext (by simp [finPrev, r0, r1, hna])
  have hp2 : finPrev γ.numArcs_pos r2 = r1 := Fin.ext (by simp [finPrev, r1, r2, hna])
  have hp3 : finPrev γ.numArcs_pos r3 = r2 := Fin.ext (by simp [finPrev, r2, r3, hna])
  have hp4 : finPrev γ.numArcs_pos r4 = r3 := Fin.ext (by simp [finPrev, r3, r4, hna])
  have hp5 : finPrev γ.numArcs_pos r5 = r4 := Fin.ext (by simp [finPrev, r4, r5, hna])
  have hφ_5t : G.φ (r5, true) = (r0, true) := by simpa [G, hci0, hp0] using (γ.toPlaneGraph_σ_at_corner k0).2.2.1
  have hφ_0f : G.φ (r0, false) = (r5, false) := by simpa [G, hci0, hp0] using (γ.toPlaneGraph_σ_at_corner k0).2.2.2
  have hφ_0t : G.φ (r0, true) = (r1, true) := by simpa [G, hci1, hp1] using (γ.toPlaneGraph_σ_at_corner k1).2.2.1
  have hφ_1f : G.φ (r1, false) = (r0, false) := by simpa [G, hci1, hp1] using (γ.toPlaneGraph_σ_at_corner k1).2.2.2
  have hφ_2t : G.φ (r2, true) = (r3, true) := by simpa [G, hci2, hp3] using (γ.toPlaneGraph_σ_at_corner k2).2.2.1
  have hφ_3f : G.φ (r3, false) = (r2, false) := by simpa [G, hci2, hp3] using (γ.toPlaneGraph_σ_at_corner k2).2.2.2
  have hφ_3t : G.φ (r3, true) = (r4, true) := by simpa [G, hci3, hp4] using (γ.toPlaneGraph_σ_at_corner k3).2.2.1
  have hφ_4f : G.φ (r4, false) = (r3, false) := by simpa [G, hci3, hp4] using (γ.toPlaneGraph_σ_at_corner k3).2.2.2
  let v0 : Fin γ.crossings.length := ⟨0, by rw [hcr]; simp⟩
  have hcv0 : γ.crossings[v0.1]'v0.2 = c₀ := by simp [v0, hcr]
  have hcr_σ := (γ.toPlaneGraph_σ_at_crossing v0).1 (by rwa [hcv0])
  have hki1 : γ.knotIdx ((γ.mem_allKnotsList_iff (γ.crossings[v0.1]'v0.2).1).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem v0.2, Or.inl rfl⟩))) = r2 :=
    γ.knot_injective ((γ.knot_knotIdx _).trans (by rw [hcv0, hk2]))
  have hki2 : γ.knotIdx ((γ.mem_allKnotsList_iff (γ.crossings[v0.1]'v0.2).2).mpr
      (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem v0.2, Or.inr rfl⟩))) = r5 :=
    γ.knot_injective ((γ.knot_knotIdx _).trans (by rw [hcv0, hk5]))
  rw [hki1, hki2, hp2, hp5] at hcr_σ
  have hφ_5f : G.φ (r5, false) = (r2, true) := hcr_σ.1
  have hφ_1t : G.φ (r1, true) = (r5, true) := hcr_σ.2.1
  have hφ_4t : G.φ (r4, true) = (r1, false) := hcr_σ.2.2.1
  have hφ_2f : G.φ (r2, false) = (r4, false) := hcr_σ.2.2.2
  let B₁ : List (γ.GraphEdge × Bool) := [(r5, true), (r0, true), (r1, true)]
  let B₂ : List (γ.GraphEdge × Bool) := [(r4, false), (r3, false), (r2, false)]
  let Bout : List (γ.GraphEdge × Bool) := [(r2, true), (r3, true), (r4, true), (r1, false), (r0, false), (r5, false)]
  have hcyc1 := permOrbitList_of_cycle G.φ (L := B₁) (by simp [B₁])
    (by simp [B₁, r0, r1, r5]) (fun k hk => by
      simp only [B₁, List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp [B₁, hφ_5t, hφ_0t, hφ_1t])
  have hcyc2 := permOrbitList_of_cycle G.φ (L := B₂) (by simp [B₂])
    (by simp [B₂, r2, r3, r4]) (fun k hk => by
      simp only [B₂, List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp [B₂, hφ_4f, hφ_3f, hφ_2f])
  have hcyco := permOrbitList_of_cycle G.φ (L := Bout) (by simp [Bout])
    (by simp [Bout, r0, r1, r2, r3, r4, r5]) (fun k hk => by
      simp only [Bout, List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp [Bout, hφ_2t, hφ_3t, hφ_4t, hφ_1f, hφ_0f, hφ_5f])
  have hf1_eq_r0 : permOrbitMk G.φ (r0, true) = permOrbitMk G.φ (r5, true) :=
    (hcyc1.1 (r0, true)).mpr (by simp [B₁])
  have hf2_eq_r2 : permOrbitMk G.φ (r2, false) = permOrbitMk G.φ (r4, false) :=
    (hcyc2.1 (r2, false)).mpr (by simp [B₂])
  have horb1 : permOrbitList G.φ (r5, true) = B₁ := hcyc1.2.1
  have horb2 : permOrbitList G.φ (r4, false) = B₂ := hcyc2.2.1
  have hA1 : G.faceSignedArea (permOrbitMk G.φ (r5, true)) = A₁ := by
    rw [G.faceSignedArea_eq_signedArea_orbitList, horb1]
    simp only [G, B₁, EmbeddedPiecewiseC1Graph.signedArea, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, γ.dartGreenIntegral_true_eq,
      hk5, hae5, hk0, hae0, hk1, hae1]
    rw [← hc1_eq]; linarith only [hA₁_eq]
  have hfalse : ∀ r : Fin γ.numArcs, γ.toPlaneGraph.dartGreenIntegral (r, false) =
      -γ.toPlaneGraph.dartGreenIntegral (r, true) := fun r => arcGreenIntegral_reverse _
  have hA2 : G.faceSignedArea (permOrbitMk G.φ (r4, false)) = A₂ := by
    rw [G.faceSignedArea_eq_signedArea_orbitList, horb2]
    simp only [G, B₂, EmbeddedPiecewiseC1Graph.signedArea, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hfalse,
      γ.dartGreenIntegral_true_eq, hk4, hae4, hk3, hae3, hk2, hae2]
    rw [← hc2_eq]; linarith only [hA₂_eq]
  have hf1_ne : permOrbitMk G.φ (r5, true) ≠ P.outerFace := fun h => by
    have hn := γ.toPlanarMap_outerFace_neg; rw [← h, hA1] at hn; linarith only [hn, hA₁_pos]
  have hf2_ne : permOrbitMk G.φ (r4, false) ≠ P.outerFace := fun h => by
    have hn := γ.toPlanarMap_outerFace_neg; rw [← h, hA2] at hn; linarith only [hn, hA₂_pos]
  have hne_12 : permOrbitMk G.φ (r5, true) ≠ permOrbitMk G.φ (r4, false) := fun h => by
    have hm := (hcyc1.1 (r4, false)).mp h.symm; simp [B₁] at hm
  have hfout_eq : permOrbitMk G.φ (r2, true) = P.outerFace := by
    obtain ⟨⟨r, b⟩, hr⟩ := permOrbitMk_surjective G.φ P.outerFace
    have hr_cases : r = r0 ∨ r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4 ∨ r = r5 := by
      have hlt : r.1 < 6 := by have := r.2; omega
      interval_cases hrv : r.1
      · exact Or.inl (Fin.ext hrv)
      · exact Or.inr (Or.inl (Fin.ext hrv))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext hrv)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hrv))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hrv)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext hrv)))))
    have h12 : (r, b) ∈ B₁ ∨ (r, b) ∈ B₂ ∨ (r, b) ∈ Bout := by
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> simp [B₁, B₂, Bout]
    rcases h12 with hm1 | hm2 | hmo
    · exfalso; exact hf1_ne (((hcyc1.1 _).mpr hm1).symm.trans hr)
    · exfalso; exact hf2_ne (((hcyc2.1 _).mpr hm2).symm.trans hr)
    · exact (((hcyco.1 (r, b)).mpr hmo).symm.trans hr)
  have hcan_eq : γ.canonicalWalk =
      [(r0, true), (r1, true)] ++ [(r2, true), (r3, true), (r4, true)] ++ [(r5, true)] := by
    unfold GenericPiecewiseC1Loop.canonicalWalk
    have hfr : List.finRange γ.numArcs = [r0, r1, r2, r3, r4, r5] := by
      apply List.ext_getElem (by simp [hna])
      intro n hn1 hn2; simp only [List.getElem_finRange]
      have hlt : n < 6 := by simp at hn2; exact hn2
      interval_cases n <;> rfl
    rw [hfr]; rfl
  refine ⟨by rw [hf1_eq_r0]; exact hA1, by rw [hf2_eq_r2]; exact hA2, ?_⟩
  rw [hcan_eq]
  have hmf := masterField_figureEight_split P
    (U₁ := [(r0, true), (r1, true)]) (Mid := [(r2, true), (r3, true), (r4, true)]) (U₂ := [(r5, true)])
    (B₁ := B₁) (B₂ := B₂)
    (f₁ := permOrbitMk G.φ (r5, true)) (f₂ := permOrbitMk G.φ (r4, false))
    hf1_ne hf2_ne hne_12
    (fun d hd => (hcyc1.1 d).mp hd)
    (fun d hd => (hcyc2.1 d).mp hd)
    (fun d hd => ⟨(hcyc1.1 d).mpr hd, ((hcyco.1 (G.α d)).mpr (by
      simp only [B₁, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [Bout, EmbeddedPiecewiseC1Graph.α])).trans hfout_eq⟩)
    (fun d hd => ⟨(hcyc2.1 d).mpr hd, ((hcyco.1 (G.α d)).mpr (by
      simp only [B₂, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [Bout, EmbeddedPiecewiseC1Graph.α])).trans hfout_eq⟩)
    (fun U V d _ hUV => hcyc1.2.2 U V d hUV)
    (fun U V d _ hUV => hcyc2.2.2 U V d hUV)
    (Or.inl rfl) (Or.inr rfl)
  change P.masterField _ = _
  rw [hmf]; change Real.exp (-(G.faceSignedArea (permOrbitMk G.φ (r5, true)) +
    G.faceSignedArea (permOrbitMk G.φ (r4, false))) / 2) = _; rw [hA1, hA2]

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
