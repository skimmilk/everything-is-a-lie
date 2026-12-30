/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessTrefoilLoop

/-!
# Polygonal Master-Field Witness: 3-Crossing Trefoil Shadow Evaluation

Completes the automatic `GenericPolygonalLoop` master-field evaluation for the 3-crossing
trefoil-shadow polygon `trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃` (arbitrary central-triangle
area `t > 0`, winding number `+2`, and three arbitrary petal areas `p₁, p₂, p₃ > 0`, winding
number `+1`):

- `V = 9`, `E = 12`, `F = 5` (`9 - 12 + 5 = 2`),
- exact positive 2D Lebesgue `FaceEnclosure`s of areas `t, p₁, p₂, p₃` matching the four bounded
  connected components of `ℝ² \ im(γ)`,
- exact master-field value `Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)`,
- strict non-positivity witness at `t = 2`,
- `U(N)` and `SU(N)` large-`N` convergence.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

/-- Complete verification for the 3-crossing trefoil-shadow polygon with arbitrary central area
`t > 0` and petal areas `p₁, p₂, p₃ > 0`:
`V = 9, E = 12, F = 5`, bounded face Lebesgue measures `t, p₁, p₂, p₃`, exact master field
`Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)`, and `U(N)`/`SU(N)` convergence. -/
theorem trefoilShadowLoop_masterField (t p₁ p₂ p₃ : ℝ)
    (ht : 0 < t) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) :
    let γ := trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃
    let G := γ.toStraightLineGraph
    let hconn := γ.toStraightLineGraph_isConnected
    let hne := γ.toStraightLineGraph_nonempty
    Fintype.card γ.Vertex = 9 ∧
    Fintype.card γ.Edge = 12 ∧
    Nat.card G.Face = 5 ∧
    (∃ f_c f₁ f₂ f₃ : G.Face,
      f_c ≠ G.outerFace hconn hne ∧ f₁ ≠ G.outerFace hconn hne ∧
      f₂ ≠ G.outerFace hconn hne ∧ f₃ ≠ G.outerFace hconn hne ∧
      f_c ≠ f₁ ∧ f_c ≠ f₂ ∧ f_c ≠ f₃ ∧ f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧
      G.faceShoelaceArea f_c = t ∧ G.faceShoelaceArea f₁ = p₁ ∧
      G.faceShoelaceArea f₂ = p₂ ∧ G.faceShoelaceArea f₃ = p₃ ∧
      MeasureTheory.volume (G.faceRegion hconn hne f_c) = ENNReal.ofReal t ∧
      MeasureTheory.volume (G.faceRegion hconn hne f₁) = ENNReal.ofReal p₁ ∧
      MeasureTheory.volume (G.faceRegion hconn hne f₂) = ENNReal.ofReal p₂ ∧
      MeasureTheory.volume (G.faceRegion hconn hne f₃) = ENNReal.ofReal p₃) ∧
    γ.toPlanarMap.masterField γ.canonicalWalk =
      Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t) ∧
    Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds ((Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then γ.toPlanarMap.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds ((Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t) : ℝ) : ℂ)) := by
  intro γ G hconn hne
  let a := Real.sqrt (t / 2)
  let c₁ := trefoilPetalParam a p₁
  let c₂ := trefoilPetalParam a p₂
  let c₃ := trefoilPetalParam a p₃
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hc₁ : 0 < c₁ := trefoilPetalParam_pos ha hp₁
  have hc₂ : 0 < c₂ := trefoilPetalParam_pos ha hp₂
  have hc₃ : 0 < c₃ := trefoilPetalParam_pos ha hp₃
  have hasq : 2 * a ^ 2 = t := by have := Real.sq_sqrt (show 0 ≤ t / 2 by positivity); linarith
  have hp1_eq : 4 * a * c₁ + 2 * c₁ ^ 2 = p₁ := trefoilPetalParam_area hp₁
  have hp2_eq : 4 * a * c₂ + 2 * c₂ ^ 2 = p₂ := trefoilPetalParam_area hp₂
  have hp3_eq : 4 * a * c₃ + 2 * c₃ ^ 2 = p₃ := trefoilPetalParam_area hp₃
  obtain ⟨⟨ht13, ht31, ht15, ht51, ht35, ht53⟩,
    ⟨hcpt13, hcpt15, hcpt35, hcpt31, hcpt51, hcpt53⟩,
    ⟨_, hlist1, _, hlist3, _, hlist5⟩,
    ⟨hsub0, hsub1, hsub2, hsub3, hsub4, hsub5⟩,
    ⟨hcardV, hcardE, hcardF⟩⟩ := trefoilShadowLoop_subdivision t p₁ p₂ p₃ ht hp₁ hp₂ hp₃
  change γ.crossingParamsList (1 : Fin 6) = [c₁ / (a + c₁ + c₃), (a + c₁) / (a + c₁ + c₃)] at hlist1
  change γ.crossingParamsList (3 : Fin 6) = [c₃ / (a + c₂ + c₃), (a + c₃) / (a + c₂ + c₃)] at hlist3
  change γ.crossingParamsList (5 : Fin 6) = [c₂ / (a + c₁ + c₂), (a + c₂) / (a + c₁ + c₂)] at hlist5
  change γ.numSub (1 : Fin 6) = 3 at hsub1
  change γ.numSub (3 : Fin 6) = 3 at hsub3
  change γ.numSub (5 : Fin 6) = 3 at hsub5
  -- Explicit 12 edges and endpoint positions.
  let e00 : γ.Edge := ⟨(0 : Fin 6), ⟨0, by rw [hsub0]; omega⟩⟩
  let e10 : γ.Edge := ⟨(1 : Fin 6), ⟨0, by rw [hsub1]; omega⟩⟩
  let e11 : γ.Edge := ⟨(1 : Fin 6), ⟨1, by rw [hsub1]; omega⟩⟩
  let e12 : γ.Edge := ⟨(1 : Fin 6), ⟨2, by rw [hsub1]; omega⟩⟩
  let e20 : γ.Edge := ⟨(2 : Fin 6), ⟨0, by rw [hsub2]; omega⟩⟩
  let e30 : γ.Edge := ⟨(3 : Fin 6), ⟨0, by rw [hsub3]; omega⟩⟩
  let e31 : γ.Edge := ⟨(3 : Fin 6), ⟨1, by rw [hsub3]; omega⟩⟩
  let e32 : γ.Edge := ⟨(3 : Fin 6), ⟨2, by rw [hsub3]; omega⟩⟩
  let e40 : γ.Edge := ⟨(4 : Fin 6), ⟨0, by rw [hsub4]; omega⟩⟩
  let e50 : γ.Edge := ⟨(5 : Fin 6), ⟨0, by rw [hsub5]; omega⟩⟩
  let e51 : γ.Edge := ⟨(5 : Fin 6), ⟨1, by rw [hsub5]; omega⟩⟩
  let e52 : γ.Edge := ⟨(5 : Fin 6), ⟨2, by rw [hsub5]; omega⟩⟩
  have hkv : ∀ {j : Fin γ.numVertices} {k₁ k₂ : ℕ}
      (h₁ : k₁ < (γ.knotList j).length) (h₂ : k₂ < (γ.knotList j).length),
      k₁ = k₂ → γ.knotVertex j k₁ h₁ = γ.knotVertex j k₂ h₂ := fun _ _ h => by subst h; rfl
  have hpos_unit : ∀ (i : Fin 6) (hi : γ.numSub i = 1),
      G.pos (G.src ⟨i, ⟨0, by rw [hi]; omega⟩⟩) = trefoilVert a c₁ c₂ c₃ i ∧
      G.pos (G.tgt ⟨i, ⟨0, by rw [hi]; omega⟩⟩) = trefoilVert a c₁ c₂ c₃ (finNext (by omega : 0 < 6) i) := fun i hi => by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero i), ?_⟩
    have hlen : (γ.knotList i).length = γ.numSub i + 1 := γ.knotList_length i
    exact congrArg Subtype.val ((hkv (by omega) (by omega) hi.symm).trans (γ.knotVertex_last i))
  have hpos_e00 : G.pos (G.src e00) = (-a - c₁, -a - 2 * c₁) ∧ G.pos (G.tgt e00) = (a + c₁, -a - 2 * c₁) :=
    hpos_unit 0 hsub0
  have hpos_e20 : G.pos (G.src e20) = (-c₃, a + 2 * c₃) ∧ G.pos (G.tgt e20) = (-a - 2 * c₃, -a) :=
    hpos_unit 2 hsub2
  have hpos_e40 : G.pos (G.src e40) = (a + 2 * c₂, -a) ∧ G.pos (G.tgt e40) = (c₂, a + 2 * c₂) :=
    hpos_unit 4 hsub4
  have hpos_e10 : G.pos (G.src e10) = (a + c₁, -a - 2 * c₁) ∧ G.pos (G.tgt e10) = (a, -a) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (1 : Fin 6)), ?_⟩
    change segPos _ _ ((γ.knotList (1 : Fin 6))[1]'_) = (a, -a)
    have hk : (γ.knotList (1 : Fin 6))[1]'(by have := γ.knotList_length (1 : Fin 6); omega) =
        c₁ / (a + c₁ + c₃) := by simp [GenericPolygonalLoop.knotList, hlist1]
    rw [hk, ← ht13]; exact hcpt13
  have hpos_e11 : G.pos (G.src e11) = (a, -a) ∧ G.pos (G.tgt e11) = (0, a) := by
    refine ⟨hpos_e10.2, ?_⟩
    change segPos _ _ ((γ.knotList (1 : Fin 6))[2]'_) = (0, a)
    have hk : (γ.knotList (1 : Fin 6))[2]'(by have := γ.knotList_length (1 : Fin 6); omega) =
        (a + c₁) / (a + c₁ + c₃) := by simp [GenericPolygonalLoop.knotList, hlist1]
    rw [hk, ← ht15]; exact hcpt15
  have hpos_e12 : G.pos (G.src e12) = (0, a) ∧ G.pos (G.tgt e12) = (-c₃, a + 2 * c₃) := by
    refine ⟨hpos_e11.2, ?_⟩
    have hlen : (γ.knotList (1 : Fin 6)).length = γ.numSub (1 : Fin 6) + 1 := γ.knotList_length (1 : Fin 6)
    exact congrArg Subtype.val ((hkv (by omega) (by omega) hsub1.symm).trans (γ.knotVertex_last (1 : Fin 6)))
  have hpos_e30 : G.pos (G.src e30) = (-a - 2 * c₃, -a) ∧ G.pos (G.tgt e30) = (-a, -a) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (3 : Fin 6)), ?_⟩
    change segPos _ _ ((γ.knotList (3 : Fin 6))[1]'_) = (-a, -a)
    have hk : (γ.knotList (3 : Fin 6))[1]'(by have := γ.knotList_length (3 : Fin 6); omega) =
        c₃ / (a + c₂ + c₃) := by simp [GenericPolygonalLoop.knotList, hlist3]
    rw [hk, ← ht35]; exact hcpt35
  have hpos_e31 : G.pos (G.src e31) = (-a, -a) ∧ G.pos (G.tgt e31) = (a, -a) := by
    refine ⟨hpos_e30.2, ?_⟩
    change segPos _ _ ((γ.knotList (3 : Fin 6))[2]'_) = (a, -a)
    have hk : (γ.knotList (3 : Fin 6))[2]'(by have := γ.knotList_length (3 : Fin 6); omega) =
        (a + c₃) / (a + c₂ + c₃) := by simp [GenericPolygonalLoop.knotList, hlist3]
    rw [hk, ← ht31]; exact hcpt31
  have hpos_e32 : G.pos (G.src e32) = (a, -a) ∧ G.pos (G.tgt e32) = (a + 2 * c₂, -a) := by
    refine ⟨hpos_e31.2, ?_⟩
    have hlen : (γ.knotList (3 : Fin 6)).length = γ.numSub (3 : Fin 6) + 1 := γ.knotList_length (3 : Fin 6)
    exact congrArg Subtype.val ((hkv (by omega) (by omega) hsub3.symm).trans (γ.knotVertex_last (3 : Fin 6)))
  have hpos_e50 : G.pos (G.src e50) = (c₂, a + 2 * c₂) ∧ G.pos (G.tgt e50) = (0, a) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (5 : Fin 6)), ?_⟩
    change segPos _ _ ((γ.knotList (5 : Fin 6))[1]'_) = (0, a)
    have hk : (γ.knotList (5 : Fin 6))[1]'(by have := γ.knotList_length (5 : Fin 6); omega) =
        c₂ / (a + c₁ + c₂) := by simp [GenericPolygonalLoop.knotList, hlist5]
    rw [hk, ← ht51]; exact hcpt51
  have hpos_e51 : G.pos (G.src e51) = (0, a) ∧ G.pos (G.tgt e51) = (-a, -a) := by
    refine ⟨hpos_e50.2, ?_⟩
    change segPos _ _ ((γ.knotList (5 : Fin 6))[2]'_) = (-a, -a)
    have hk : (γ.knotList (5 : Fin 6))[2]'(by have := γ.knotList_length (5 : Fin 6); omega) =
        (a + c₂) / (a + c₁ + c₂) := by simp [GenericPolygonalLoop.knotList, hlist5]
    rw [hk, ← ht53]; exact hcpt53
  have hpos_e52 : G.pos (G.src e52) = (-a, -a) ∧ G.pos (G.tgt e52) = (-a - c₁, -a - 2 * c₁) := by
    refine ⟨hpos_e51.2, ?_⟩
    have hlen : (γ.knotList (5 : Fin 6)).length = γ.numSub (5 : Fin 6) + 1 := γ.knotList_length (5 : Fin 6)
    exact (congrArg Subtype.val ((hkv (by omega) (by omega) hsub5.symm).trans (γ.knotVertex_last (5 : Fin 6)))).trans
      (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.origVertex,
        GenericPolygonalLoop.nextIdx, finNext, trefoilVert])
  -- Exhaustive edge cases for crossing-fiber identifications.
  have hedge_cases : ∀ e : γ.Edge,
      e = e00 ∨ e = e10 ∨ e = e11 ∨ e = e12 ∨ e = e20 ∨ e = e30 ∨
      e = e31 ∨ e = e32 ∨ e = e40 ∨ e = e50 ∨ e = e51 ∨ e = e52 := by
    rintro ⟨i, k⟩
    fin_cases i
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (0 : Fin 6) := k.2; rw [hsub0] at hlt; omega
      exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))
    · have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by
        have hlt : k.1 < γ.numSub (1 : Fin 6) := k.2; rw [hsub1] at hlt; omega
      rcases hk with h0 | h1 | h2
      · exact Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0))))
      · exact Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h2))))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (2 : Fin 6) := k.2; rw [hsub2] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))))))
    · have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by
        have hlt : k.1 < γ.numSub (3 : Fin 6) := k.2; rw [hsub3] at hlt; omega
      rcases hk with h0 | h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h1)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h2))))))))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (4 : Fin 6) := k.2; rw [hsub4] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))))))))))
    · have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by
        have hlt : k.1 < γ.numSub (5 : Fin 6) := k.2; rw [hsub5] at hlt; omega
      rcases hk with h0 | h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h1)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext h2)))))))))))))
  -- `G.φ` at all 6 original vertices (`φ_original_vertex`).
  have hφ_orig : ∀ (u i : Fin 6) (k : ℕ) (hk : k < γ.numSub i),
      γ.prevIdx u = i → γ.numSub i - 1 = k →
      G.φ (⟨i, ⟨k, hk⟩⟩, true) = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) ∧
      G.φ (⟨u, ⟨0, Nat.succ_pos _⟩⟩, false) = (⟨i, ⟨k, hk⟩⟩, false) := fun u i k hk hprev hlast => by
    have hd : (⟨i, ⟨k, hk⟩⟩ : γ.Edge) =
        ⟨γ.prevIdx u, ⟨γ.numSub (γ.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩ :=
      Sigma.ext hprev.symm ((Fin.heq_ext_iff (by rw [hprev])).mpr (by
        rw [hprev]; change k = γ.numSub i - 1; exact hlast.symm))
    exact ⟨(congrArg (fun x => G.φ (x, true)) hd).trans (γ.φ_original_vertex u).1,
           ((γ.φ_original_vertex u).2).trans (congrArg (fun x => (x, false)) hd.symm)⟩
  obtain ⟨hφ_52_00, hφ_00_52b⟩ := hφ_orig 0 5 2 (by rw [hsub5]; omega) (Fin.ext (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub5])
  obtain ⟨hφ_00_10, hφ_10_00b⟩ := hφ_orig 1 0 0 (by rw [hsub0]; omega) (Fin.ext (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub0])
  obtain ⟨hφ_12_20, hφ_20_12b⟩ := hφ_orig 2 1 2 (by rw [hsub1]; omega) (Fin.ext (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub1])
  obtain ⟨hφ_20_30, hφ_30_20b⟩ := hφ_orig 3 2 0 (by rw [hsub2]; omega) (Fin.ext (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub2])
  obtain ⟨hφ_32_40, hφ_40_32b⟩ := hφ_orig 4 3 2 (by rw [hsub3]; omega) (Fin.ext (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub3])
  obtain ⟨hφ_40_50, hφ_50_40b⟩ := hφ_orig 5 4 0 (by rw [hsub4]; omega) (Fin.ext (by dsimp [γ, trefoilShadowLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub4])
  -- `G.σ` at the 3 crossings `C₃ = (a, -a)`, `C₁ = (0, a)`, `C₂ = (-a, -a)`.
  have hσ_C3 := G.σ_of_four_cross_pos (v := G.tgt e10)
    (d₁ := (e32, true)) (d₂ := (e11, true)) (d₃ := (e31, false)) (d₄ := (e10, false))
    (u := (1, 0)) (w := (-1, 2)) (by unfold cross2; norm_num)
    (fun d => by
      constructor
      · intro hv; rcases d with ⟨e, dir⟩
        have hp : G.pos (G.dartVertex (e, dir)) = (a, -a) := by rw [hv, hpos_e10.2]
        rcases hedge_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases dir <;>
          simp only [StraightLineGraph.dartVertex, Bool.false_eq_true, ↓reduceIte, hpos_e00,
            hpos_e10, hpos_e11, hpos_e12, hpos_e20, hpos_e30, hpos_e31, hpos_e32, hpos_e40,
            hpos_e50, hpos_e51, hpos_e52] at hp
        all_goals first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso; have hx := congrArg Prod.fst hp; have hy := congrArg Prod.snd hp; linarith)
      · rintro (rfl | rfl | rfl | rfl) <;> apply G.pos_inj <;>
          simp [StraightLineGraph.dartVertex, hpos_e10, hpos_e11, hpos_e31, hpos_e32])
    ⟨2 * c₂, by positivity, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e32, sub2, smul2]; try ring)⟩
    ⟨a, ha, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e11, sub2, smul2]; try ring)⟩
    ⟨2 * a, by positivity, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e31, sub2, smul2]; try ring)⟩
    ⟨c₁, hc₁, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e10, sub2, smul2]; try ring)⟩
  have hσ_C1 := G.σ_of_four_cross_pos (v := G.tgt e11)
    (d₁ := (e12, true)) (d₂ := (e51, true)) (d₃ := (e11, false)) (d₄ := (e50, false))
    (u := (-1, 2)) (w := (-1, -2)) (by unfold cross2; norm_num)
    (fun d => by
      constructor
      · intro hv; rcases d with ⟨e, dir⟩
        have hp : G.pos (G.dartVertex (e, dir)) = (0, a) := by rw [hv, hpos_e11.2]
        rcases hedge_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases dir <;>
          simp only [StraightLineGraph.dartVertex, Bool.false_eq_true, ↓reduceIte, hpos_e00,
            hpos_e10, hpos_e11, hpos_e12, hpos_e20, hpos_e30, hpos_e31, hpos_e32, hpos_e40,
            hpos_e50, hpos_e51, hpos_e52] at hp
        all_goals first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso; have hx := congrArg Prod.fst hp; have hy := congrArg Prod.snd hp; linarith)
      · rintro (rfl | rfl | rfl | rfl) <;> apply G.pos_inj <;>
          simp [StraightLineGraph.dartVertex, hpos_e11, hpos_e12, hpos_e50, hpos_e51])
    ⟨c₃, hc₃, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e12, sub2, smul2]; try ring)⟩
    ⟨a, ha, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e51, sub2, smul2]; try ring)⟩
    ⟨a, ha, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e11, sub2, smul2]; try ring)⟩
    ⟨c₂, hc₂, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e50, sub2, smul2]; try ring)⟩
  have hσ_C2 := G.σ_of_four_cross_pos (v := G.tgt e30)
    (d₁ := (e52, true)) (d₂ := (e31, true)) (d₃ := (e51, false)) (d₄ := (e30, false))
    (u := (-1, -2)) (w := (1, 0)) (by unfold cross2; norm_num)
    (fun d => by
      constructor
      · intro hv; rcases d with ⟨e, dir⟩
        have hp : G.pos (G.dartVertex (e, dir)) = (-a, -a) := by rw [hv, hpos_e30.2]
        rcases hedge_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases dir <;>
          simp only [StraightLineGraph.dartVertex, Bool.false_eq_true, ↓reduceIte, hpos_e00,
            hpos_e10, hpos_e11, hpos_e12, hpos_e20, hpos_e30, hpos_e31, hpos_e32, hpos_e40,
            hpos_e50, hpos_e51, hpos_e52] at hp
        all_goals first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso; have hx := congrArg Prod.fst hp; have hy := congrArg Prod.snd hp; linarith)
      · rintro (rfl | rfl | rfl | rfl) <;> apply G.pos_inj <;>
          simp [StraightLineGraph.dartVertex, hpos_e30, hpos_e31, hpos_e51, hpos_e52])
    ⟨c₁, hc₁, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e52, sub2, smul2]; try ring)⟩
    ⟨2 * a, by positivity, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e31, sub2, smul2]; try ring)⟩
    ⟨a, ha, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e51, sub2, smul2]; try ring)⟩
    ⟨2 * c₃, by positivity, by ext <;> (simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e30, sub2, smul2]; try ring)⟩
  -- Explicit 5 face cycles: central triangle `Bc`, petals `B1, B2, B3`, and outer face `Bout`.
  let t₁ : γ.Edge × Bool := (e31, true)
  let t₂ : γ.Edge × Bool := (e11, true)
  let t₃ : γ.Edge × Bool := (e51, true)
  let O₁ : List (γ.Edge × Bool) := [(e52, true), (e00, true), (e10, true)]
  let O₂ : List (γ.Edge × Bool) := [(e32, true), (e40, true), (e50, true)]
  let O₃ : List (γ.Edge × Bool) := [(e12, true), (e20, true), (e30, true)]
  let Bc : List (γ.Edge × Bool) := [t₁, t₂, t₃]
  let B₁ : List (γ.Edge × Bool) := O₁ ++ [G.α t₁]
  let B₂ : List (γ.Edge × Bool) := O₂ ++ [G.α t₂]
  let B₃ : List (γ.Edge × Bool) := O₃ ++ [G.α t₃]
  let Bout : List (γ.Edge × Bool) :=
    [(e00, false), (e52, false), (e30, false), (e20, false), (e12, false),
     (e50, false), (e40, false), (e32, false), (e10, false)]
  have horb_c := permOrbitList_of_cycle G.φ (L := Bc) (by simp [Bc])
    (List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(3, 1, true), (1, 1, true), (5, 1, true)] : List (ℕ × ℕ × Bool)).Nodup; decide))
    (fun k hk => by
      simp only [Bc, List.length_cons, List.length_nil] at hk ⊢
      interval_cases k; exact hσ_C3.2.1; exact hσ_C1.2.1; exact hσ_C2.2.1)
  have horb_1 := permOrbitList_of_cycle G.φ (L := B₁) (by simp [B₁, O₁])
    (List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(5, 2, true), (0, 0, true), (1, 0, true), (3, 1, false)] :
        List (ℕ × ℕ × Bool)).Nodup; decide))
    (fun k hk => by
      simp only [B₁, O₁, t₁, StraightLineGraph.α, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil] at hk ⊢
      interval_cases k
      · exact hφ_52_00
      · exact hφ_00_10
      · exact hσ_C3.2.2.1
      · exact hσ_C2.1)
  have horb_2 := permOrbitList_of_cycle G.φ (L := B₂) (by simp [B₂, O₂])
    (List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(3, 2, true), (4, 0, true), (5, 0, true), (1, 1, false)] :
        List (ℕ × ℕ × Bool)).Nodup; decide))
    (fun k hk => by
      simp only [B₂, O₂, t₂, StraightLineGraph.α, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil] at hk ⊢
      interval_cases k
      · exact hφ_32_40
      · exact hφ_40_50
      · exact hσ_C1.2.2.1
      · exact hσ_C3.1)
  have horb_3 := permOrbitList_of_cycle G.φ (L := B₃) (by simp [B₃, O₃])
    (List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(1, 2, true), (2, 0, true), (3, 0, true), (5, 1, false)] :
        List (ℕ × ℕ × Bool)).Nodup; decide))
    (fun k hk => by
      simp only [B₃, O₃, t₃, StraightLineGraph.α, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil] at hk ⊢
      interval_cases k
      · exact hφ_12_20
      · exact hφ_20_30
      · exact hσ_C2.2.2.1
      · exact hσ_C1.1)
  have horb_out := permOrbitList_of_cycle G.φ (L := Bout) (by simp [Bout])
    (List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(0, 0, false), (5, 2, false), (3, 0, false), (2, 0, false), (1, 2, false),
        (5, 0, false), (4, 0, false), (3, 2, false), (1, 0, false)] :
        List (ℕ × ℕ × Bool)).Nodup; decide))
    (fun k hk => by
      simp only [Bout, List.length_cons, List.length_nil] at hk ⊢
      interval_cases k
      · exact hφ_00_52b
      · exact hσ_C2.2.2.2
      · exact hφ_30_20b
      · exact hφ_20_12b
      · exact hσ_C1.2.2.2
      · exact hφ_50_40b
      · exact hφ_40_32b
      · exact hσ_C3.2.2.2
      · exact hφ_10_00b)
  -- Exact shoelace areas: `f_c ↦ t`, `f₁ ↦ p₁`, `f₂ ↦ p₂`, `f₃ ↦ p₃`, `f_out ↦ -(p₁ + p₂ + p₃ + t)`.
  let f_c : G.Face := permOrbitMk G.φ t₁
  let f₁ : G.Face := permOrbitMk G.φ (e52, true)
  let f₂ : G.Face := permOrbitMk G.φ (e32, true)
  let f₃ : G.Face := permOrbitMk G.φ (e12, true)
  let f_out : G.Face := permOrbitMk G.φ (e00, false)
  have hAc : G.faceShoelaceArea f_c = t := by
    have horb : permOrbitList G.φ t₁ = Bc := horb_c.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList t₁, horb]
    simp only [shoelaceArea, Bc, t₁, t₂, t₃, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, StraightLineGraph.dartSeg, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, ↓reduceIte, hpos_e31, hpos_e11, hpos_e51, cross2]
    calc _ = 2 * a ^ 2 := by ring
      _ = t := hasq
  have hA1 : G.faceShoelaceArea f₁ = p₁ := by
    have horb : permOrbitList G.φ (e52, true) = B₁ := horb_1.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e52, true), horb]
    simp only [shoelaceArea, B₁, O₁, t₁, StraightLineGraph.α, Equiv.coe_fn_mk, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos_e52, hpos_e00, hpos_e10, hpos_e31]
    dsimp only [finNext, trefoilVert, cross2]
    calc _ = 4 * a * c₁ + 2 * c₁ ^ 2 := by ring
      _ = p₁ := hp1_eq
  have hA2 : G.faceShoelaceArea f₂ = p₂ := by
    have horb : permOrbitList G.φ (e32, true) = B₂ := horb_2.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e32, true), horb]
    simp only [shoelaceArea, B₂, O₂, t₂, StraightLineGraph.α, Equiv.coe_fn_mk, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos_e32, hpos_e40, hpos_e50, hpos_e11]
    dsimp only [finNext, trefoilVert, cross2]
    calc _ = 4 * a * c₂ + 2 * c₂ ^ 2 := by ring
      _ = p₂ := hp2_eq
  have hA3 : G.faceShoelaceArea f₃ = p₃ := by
    have horb : permOrbitList G.φ (e12, true) = B₃ := horb_3.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e12, true), horb]
    simp only [shoelaceArea, B₃, O₃, t₃, StraightLineGraph.α, Equiv.coe_fn_mk, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos_e12, hpos_e20, hpos_e30, hpos_e51]
    dsimp only [finNext, trefoilVert, cross2]
    calc _ = 4 * a * c₃ + 2 * c₃ ^ 2 := by ring
      _ = p₃ := hp3_eq
  have hAout : G.faceShoelaceArea f_out = -(p₁ + p₂ + p₃ + t) := by
    have horb : permOrbitList G.φ (e00, false) = Bout := horb_out.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e00, false), horb]
    simp only [shoelaceArea, Bout, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.false_eq_true, ↓reduceIte, hpos_e00, hpos_e52, hpos_e30, hpos_e20, hpos_e12, hpos_e50,
      hpos_e40, hpos_e32, hpos_e10]
    dsimp only [finNext, trefoilVert, cross2]
    calc _ = -((4 * a * c₁ + 2 * c₁ ^ 2) + (4 * a * c₂ + 2 * c₂ ^ 2) +
          (4 * a * c₃ + 2 * c₃ ^ 2) + 2 * a ^ 2) := by ring
      _ = -(p₁ + p₂ + p₃ + t) := by rw [hp1_eq, hp2_eq, hp3_eq, hasq]
  have hfc_ne : f_c ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hAc.symm ▸ ht)
  have hf1_ne : f₁ ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hA1.symm ▸ hp₁)
  have hf2_ne : f₂ ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hA2.symm ▸ hp₂)
  have hf3_ne : f₃ ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hA3.symm ▸ hp₃)
  have hfout_eq : f_out = G.outerFace hconn hne :=
    G.face_eq_outerFace_of_area_le_zero hconn hne (hAout.symm ▸ (by linarith))
  have hc1 : f_c ≠ f₁ := fun h => by
    have := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2)) ((horb_1.1 t₁).mp h)
    simp [B₁, O₁, t₁, StraightLineGraph.α, e31, e52, e00, e10] at this
  have hc2 : f_c ≠ f₂ := fun h => by
    have := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2)) ((horb_2.1 t₁).mp h)
    simp [B₂, O₂, t₁, t₂, StraightLineGraph.α, e31, e32, e40, e50, e11] at this
  have hc3 : f_c ≠ f₃ := fun h => by
    have := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2)) ((horb_3.1 t₁).mp h)
    simp [B₃, O₃, t₁, t₃, StraightLineGraph.α, e31, e12, e20, e30, e51] at this
  have h12 : f₁ ≠ f₂ := fun h => by
    have := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2)) ((horb_2.1 (e52, true)).mp h)
    simp [B₂, O₂, t₂, StraightLineGraph.α, e52, e32, e40, e50, e11] at this
  have h13 : f₁ ≠ f₃ := fun h => by
    have := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2)) ((horb_3.1 (e52, true)).mp h)
    simp [B₃, O₃, t₃, StraightLineGraph.α, e52, e12, e20, e30, e51] at this
  have h23 : f₂ ≠ f₃ := fun h => by
    have := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2)) ((horb_3.1 (e32, true)).mp h)
    simp [B₃, O₃, t₃, StraightLineGraph.α, e32, e12, e20, e30, e51] at this
  -- Identify `γ.canonicalWalk` up to cyclic shift with `O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]`.
  have hwalk_eq : γ.canonicalWalk =
      [(e00, true), (e10, true), (e11, true), (e12, true), (e20, true), (e30, true),
       (e31, true), (e32, true), (e40, true), (e50, true), (e51, true), (e52, true)] := by
    have hfr1 : ∀ (i : Fin 6) (hi : γ.numSub i = 1),
        List.finRange (γ.numSub i) = [⟨0, by rw [hi]; omega⟩] := fun i hi => by
      apply List.ext_getElem
      · simp [hi]
      · intro k hk1 _; simp [hi] at hk1; subst hk1; apply Fin.ext; simp
    have hfr3 : ∀ (i : Fin 6) (hi : γ.numSub i = 3),
        List.finRange (γ.numSub i) = [⟨0, by rw [hi]; omega⟩, ⟨1, by rw [hi]; omega⟩,
          ⟨2, by rw [hi]; omega⟩] := fun i hi => by
      apply List.ext_getElem
      · simp [hi]
      · intro k hk1 _; simp [hi] at hk1; interval_cases k <;> (apply Fin.ext; simp)
    change ((List.finRange 6).map (fun i : Fin 6 => γ.segWalk i)).flatten = _
    rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
    simp only [List.map_cons, List.map_nil, GenericPolygonalLoop.segWalk,
      hfr1 0 hsub0, hfr3 1 hsub1, hfr1 2 hsub2, hfr3 3 hsub3, hfr1 4 hsub4, hfr3 5 hsub5,
      List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      e00, e10, e11, e12, e20, e30, e31, e32, e40, e50, e51, e52]
  have hφ_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.φ = G.φ := G.toEmbeddedGraph_φ hconn hne
  have hα_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.α = G.α := G.toEmbeddedGraph_α hconn hne
  have hMF : γ.toPlanarMap.masterField γ.canonicalWalk =
      Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t) := by
    have hshift : γ.toPlanarMap.masterField γ.canonicalWalk =
        γ.toPlanarMap.masterField (O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]) := by
      rw [hwalk_eq]
      have h1 := PlanarPiecewiseC1Map.masterField_append_comm γ.toPlanarMap
        [(e00, true), (e10, true), (e11, true), (e12, true), (e20, true), (e30, true),
         (e31, true), (e32, true), (e40, true), (e50, true), (e51, true)] [(e52, true)]
      simpa [O₁, O₂, O₃, t₁, t₂, t₃] using h1
    rw [hshift]
    have h2 := PlanarPiecewiseC1Map.masterField_trefoilShadow γ.toPlanarMap
      (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (O₁ := O₁) (O₂ := O₂) (O₃ := O₃)
      (f_c := G.faceToEmbedded hconn hne f_c) (f₁ := G.faceToEmbedded hconn hne f₁)
      (f₂ := G.faceToEmbedded hconn hne f₂) (f₃ := G.faceToEmbedded hconn hne f₃)
      (fun h => hfc_ne ((G.faceToEmbedded hconn hne).injective h))
      (fun h => hf1_ne ((G.faceToEmbedded hconn hne).injective h))
      (fun h => hf2_ne ((G.faceToEmbedded hconn hne).injective h))
      (fun h => hf3_ne ((G.faceToEmbedded hconn hne).injective h))
      (fun h => hc1 ((G.faceToEmbedded hconn hne).injective h))
      (fun h => hc2 ((G.faceToEmbedded hconn hne).injective h))
      (fun h => hc3 ((G.faceToEmbedded hconn hne).injective h))
      (fun h => h12 ((G.faceToEmbedded hconn hne).injective h))
      (fun h => h13 ((G.faceToEmbedded hconn hne).injective h))
      (fun h => h23 ((G.faceToEmbedded hconn hne).injective h))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f_c at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        simpa [Bc] using (horb_c.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      ⟨(G.faceToEmbedded_mk hconn hne t₁).symm,
       by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ t₂ = _; rw [← G.faceToEmbedded_mk hconn hne t₂]; exact congrArg _ ((horb_c.1 t₂).mpr (by simp [Bc])),
       by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ t₃ = _; rw [← G.faceToEmbedded_mk hconn hne t₃]; exact congrArg _ ((horb_c.1 t₃).mpr (by simp [Bc]))⟩
      ⟨by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α t₁) = _; rw [← G.faceToEmbedded_mk hconn hne _]; exact congrArg _ ((horb_1.1 _).mpr (by simp [B₁])),
       by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α t₂) = _; rw [← G.faceToEmbedded_mk hconn hne _]; exact congrArg _ ((horb_2.1 _).mpr (by simp [B₂])),
       by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α t₃) = _; rw [← G.faceToEmbedded_mk hconn hne _]; exact congrArg _ ((horb_3.1 _).mpr (by simp [B₃]))⟩
      ⟨fun h => by have := congrArg (fun d : γ.Edge × Bool => d.1.1.1) h; dsimp [t₁, t₂, e31, e11] at this; omega,
       fun h => by have := congrArg (fun d : γ.Edge × Bool => d.1.1.1) h; dsimp [t₁, t₃, e31, e51] at this; omega,
       fun h => by have := congrArg (fun d : γ.Edge × Bool => d.1.1.1) h; dsimp [t₂, t₃, e11, e51] at this; omega⟩
      ⟨by rw [hφ_emb]; exact horb_c.2.2 [] [t₂, t₃] t₁ rfl,
       by rw [hφ_emb]; exact horb_c.2.2 [t₁] [t₃] t₂ rfl,
       by rw [hφ_emb]; exact horb_c.2.2 [t₁, t₂] [] t₃ rfl⟩
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₁ at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        simpa [B₁, hα_emb] using (horb_1.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₂ at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        simpa [B₂, hα_emb] using (horb_2.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₃ at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        simpa [B₃, hα_emb] using (horb_3.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => ⟨by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = _; rw [← G.faceToEmbedded_mk hconn hne d]; exact congrArg _ ((horb_1.1 d).mpr (List.mem_append_left _ hd)),
        by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) = G.faceToEmbedded hconn hne (G.outerFace hconn hne)
           rw [← G.faceToEmbedded_mk hconn hne _, ← hfout_eq]; apply congrArg _
           refine (horb_out.1 (G.α d)).mpr ?_
           simp only [O₁, Bout, StraightLineGraph.α, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
           rcases hd with rfl | rfl | rfl <;> simp⟩)
      (fun d hd => ⟨by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = _; rw [← G.faceToEmbedded_mk hconn hne d]; exact congrArg _ ((horb_2.1 d).mpr (List.mem_append_left _ hd)),
        by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) = G.faceToEmbedded hconn hne (G.outerFace hconn hne)
           rw [← G.faceToEmbedded_mk hconn hne _, ← hfout_eq]; apply congrArg _
           refine (horb_out.1 (G.α d)).mpr ?_
           simp only [O₂, Bout, StraightLineGraph.α, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
           rcases hd with rfl | rfl | rfl <;> simp⟩)
      (fun d hd => ⟨by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = _; rw [← G.faceToEmbedded_mk hconn hne d]; exact congrArg _ ((horb_3.1 d).mpr (List.mem_append_left _ hd)),
        by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) = G.faceToEmbedded hconn hne (G.outerFace hconn hne)
           rw [← G.faceToEmbedded_mk hconn hne _, ← hfout_eq]; apply congrArg _
           refine (horb_out.1 (G.α d)).mpr ?_
           simp only [O₃, Bout, StraightLineGraph.α, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
           rcases hd with rfl | rfl | rfl <;> simp⟩)
      (fun U V d _ hUV => by
        rw [hφ_emb, hα_emb]
        simpa [List.append_assoc] using horb_1.2.2 U (V ++ [G.α t₁]) d (by simp [B₁, hUV, List.append_assoc]))
      (fun U V d _ hUV => by
        rw [hφ_emb, hα_emb]
        simpa [List.append_assoc] using horb_2.2.2 U (V ++ [G.α t₂]) d (by simp [B₂, hUV, List.append_assoc]))
      (fun U V d _ hUV => by
        rw [hφ_emb, hα_emb]
        simpa [List.append_assoc] using horb_3.2.2 U (V ++ [G.α t₃]) d (by simp [B₃, hUV, List.append_assoc]))
      ⟨by rw [hφ_emb, hα_emb]; simpa using horb_1.2.2 O₁ [] (G.α t₁) (by simp [B₁]),
       by rw [hφ_emb, hα_emb]; simpa using horb_2.2.2 O₂ [] (G.α t₂) (by simp [B₂]),
       by rw [hφ_emb, hα_emb]; simpa using horb_3.2.2 O₃ [] (G.α t₃) (by simp [B₃])⟩
    rw [h2]
    have hAc' : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f_c) = t := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ t₁)) = t
      rw [G.faceToEmbedded_mk hconn hne t₁, G.toEmbeddedGraph_faceSignedArea hconn hne _, hAc]
    have hA1' : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f₁) = p₁ := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e52, true))) = p₁
      rw [G.faceToEmbedded_mk hconn hne _, G.toEmbeddedGraph_faceSignedArea hconn hne _, hA1]
    have hA2' : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f₂) = p₂ := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e32, true))) = p₂
      rw [G.faceToEmbedded_mk hconn hne _, G.toEmbeddedGraph_faceSignedArea hconn hne _, hA2]
    have hA3' : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f₃) = p₃ := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e12, true))) = p₃
      rw [G.faceToEmbedded_mk hconn hne _, G.toEmbeddedGraph_faceSignedArea hconn hne _, hA3]
    rw [hAc', hA1', hA2', hA3']
  have hgen := γ.genericPolygonalLoop_masterField_theorem
  refine ⟨hcardV, hcardE, hcardF,
    ⟨f_c, f₁, f₂, f₃, hfc_ne, hf1_ne, hf2_ne, hf3_ne, hc1, hc2, hc3, h12, h13, h23,
      hAc, hA1, hA2, hA3,
      (hgen.2.1 f_c hfc_ne).2.trans (by rw [hAc]),
      (hgen.2.1 f₁ hf1_ne).2.trans (by rw [hA1]),
      (hgen.2.1 f₂ hf2_ne).2.trans (by rw [hA2]),
      (hgen.2.1 f₃ hf3_ne).2.trans (by rw [hA3])⟩,
    hMF, ?_, ?_⟩
  · simpa [hMF] using hgen.2.2.1.1
  · simpa [hMF] using hgen.2.2.1.2

/-- Strict non-positivity witness for the 3-crossing trefoil shadow: when the central triangle
has area `t = 2`, the master field is strictly negative for all petal areas `p₁, p₂, p₃ > 0`. -/
theorem trefoilShadowLoop_strictly_negative (p₁ p₂ p₃ : ℝ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) :
    let γ := trefoilShadowLoop 2 p₁ p₂ p₃ (by norm_num) hp₁ hp₂ hp₃
    γ.toPlanarMap.masterField γ.canonicalWalk < 0 := by
  intro γ
  have h := (trefoilShadowLoop_masterField 2 p₁ p₂ p₃ (by norm_num) hp₁ hp₂ hp₃).2.2.2.2.1
  rw [h]
  have hexp : 0 < Real.exp (-(p₁ + p₂ + p₃) / 2 - 2) := Real.exp_pos _
  linarith

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
