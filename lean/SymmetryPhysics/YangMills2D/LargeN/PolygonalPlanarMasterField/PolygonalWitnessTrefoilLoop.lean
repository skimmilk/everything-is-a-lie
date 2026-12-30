/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Trefoil-Shadow Polygonal Loop: Geometry, Crossings, and Subdivision Counts

Constructs the 3-crossing trefoil-shadow polygon `trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃`
as a `GenericPolygonalLoop` with arbitrary central-triangle area `t > 0` and petal areas
`p₁, p₂, p₃ > 0`, and computes its exact crossing set (`C₁ = (0, a)`, `C₂ = (-a, -a)`,
`C₃ = (a, -a)`), sorted crossing parameter lists, subdivision counts, and Euler counts
`V = 9, E = 12, F = 5`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

/-- Vertices of the 3-crossing trefoil-shadow polygon with central-triangle parameter `a > 0`
(central area `2 a²`) and petal parameters `c₁, c₂, c₃ > 0` (petal areas `4 a c_k + 2 c_k²`). -/
def trefoilVert (a c₁ c₂ c₃ : ℝ) : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (-a - c₁, -a - 2 * c₁)
  | ⟨1, _⟩ => (a + c₁, -a - 2 * c₁)
  | ⟨2, _⟩ => (-c₃, a + 2 * c₃)
  | ⟨3, _⟩ => (-a - 2 * c₃, -a)
  | ⟨4, _⟩ => (a + 2 * c₂, -a)
  | ⟨5, _⟩ => (c₂, a + 2 * c₂)

/-- Petal parameter `c = -a + √(a² + p / 2) > 0` solving `4 a c + 2 c² = p`. -/
def trefoilPetalParam (a p : ℝ) : ℝ :=
  -a + Real.sqrt (a ^ 2 + p / 2)

lemma trefoilPetalParam_pos {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    0 < trefoilPetalParam a p := by
  unfold trefoilPetalParam
  have hlt : a < Real.sqrt (a ^ 2 + p / 2) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ < Real.sqrt (a ^ 2 + p / 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

lemma trefoilPetalParam_area {a p : ℝ} (hp : 0 < p) :
    4 * a * trefoilPetalParam a p + 2 * (trefoilPetalParam a p) ^ 2 = p := by
  unfold trefoilPetalParam
  have hsq : (Real.sqrt (a ^ 2 + p / 2)) ^ 2 = a ^ 2 + p / 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Any two distinct open segments of `trefoilVert a c₁ c₂ c₃` (`a, c₁, c₂, c₃ > 0`) that meet
must both lie in `{1, 3, 5}`. -/
private lemma trefoil_openSeg_inter {a c₁ c₂ c₃ : ℝ}
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {i j : Fin 6} (hij : i ≠ j) {p : ℝ × ℝ}
    (hpi : p ∈ openSeg (trefoilVert a c₁ c₂ c₃ i) (trefoilVert a c₁ c₂ c₃ (finNext (by omega) i)))
    (hpj : p ∈ openSeg (trefoilVert a c₁ c₂ c₃ j) (trefoilVert a c₁ c₂ c₃ (finNext (by omega) j))) :
    (i = 1 ∨ i = 3 ∨ i = 5) ∧ (j = 1 ∨ j = 3 ∨ j = 5) := by
  rcases hpi with ⟨u, hu, hpu⟩
  rcases hpj with ⟨v, hv, hpv⟩
  have hx := congrArg Prod.fst (hpu.trans hpv.symm)
  have hy := congrArg Prod.snd (hpu.trans hpv.symm)
  fin_cases i <;> fin_cases j <;>
    (dsimp only [finNext] at hij hx hy;
     first
     | exact absurd (Fin.ext rfl) hij
     | exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
     | exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
     | exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
     | exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
     | exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
     | exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
     | (simp only [trefoilVert, segPos] at hx hy; nlinarith [hu.1, hu.2, hv.1, hv.2]))

/-- 3-crossing trefoil-shadow polygon with arbitrary central area `t > 0` and petal areas
`p₁, p₂, p₃ > 0` as a `GenericPolygonalLoop`. -/
def trefoilShadowLoop (t p₁ p₂ p₃ : ℝ)
    (ht : 0 < t) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) : GenericPolygonalLoop :=
  let a := Real.sqrt (t / 2)
  let c₁ := trefoilPetalParam a p₁
  let c₂ := trefoilPetalParam a p₂
  let c₃ := trefoilPetalParam a p₃
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hc₁ : 0 < c₁ := trefoilPetalParam_pos ha hp₁
  have hc₂ : 0 < c₂ := trefoilPetalParam_pos ha hp₂
  have hc₃ : 0 < c₃ := trefoilPetalParam_pos ha hp₃
  { numVertices := 6
    numVertices_ge := by omega
    vertex := trefoilVert a c₁ c₂ c₃
    seg_nondegenerate := fun k => by
      fin_cases k <;> intro h <;>
        (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
         dsimp only [finNext] at h1 h2; simp only [trefoilVert] at h1 h2; linarith)
    no_foldback := fun k => by
      fin_cases k <;>
        (intro u v h; dsimp only [u, v, finNext, finPrev] at h ⊢;
         simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, trefoilVert, sub2, cross2,
           dot2] at h ⊢; nlinarith)
    vertex_not_on_other_seg := fun v k h1 h2 => by
      rintro ⟨u, hu, hpu⟩
      have hx := congrArg Prod.fst hpu
      have hy := congrArg Prod.snd hpu
      fin_cases v <;> fin_cases k <;>
        (dsimp only [finNext] at h1 h2 hx hy;
         first | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2 |
           (simp only [trefoilVert, segPos] at hx hy; nlinarith [hu.1, hu.2]))
    transverse_intersections := fun i j h1 h2 h3 ⟨p, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩ => by
      have hx := congrArg Prod.fst (hpu.trans hpv.symm)
      have hy := congrArg Prod.snd (hpu.trans hpv.symm)
      fin_cases i <;> fin_cases j <;>
        (dsimp only [finNext] at h1 h2 h3 hx hy ⊢;
         first | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2 |
           exact absurd (Fin.ext rfl) h3 |
           (simp only [trefoilVert, segPos, sub2, cross2] at hx hy ⊢;
            nlinarith [hu.1, hu.2, hv.1, hv.2]))
    simple_crossings := fun i j k hij hjk hik p hpi hpj hpk => by
      have h1 := trefoil_openSeg_inter ha hc₁ hc₂ hc₃ hij hpi hpj
      have h2 := trefoil_openSeg_inter ha hc₁ hc₂ hc₃ hik hpi hpk
      have hline1 : p ∈ openSeg (trefoilVert a c₁ c₂ c₃ 1) (trefoilVert a c₁ c₂ c₃ 2) →
          p.2 + 2 * p.1 = a := by
        rintro ⟨u, _, hpu⟩
        have hx := congrArg Prod.fst hpu; have hy := congrArg Prod.snd hpu
        simp only [trefoilVert, segPos] at hx hy; linarith
      have hline3 : p ∈ openSeg (trefoilVert a c₁ c₂ c₃ 3) (trefoilVert a c₁ c₂ c₃ 4) →
          p.2 = -a := by
        rintro ⟨u, _, hpu⟩
        have hy := congrArg Prod.snd hpu
        simp only [trefoilVert, segPos] at hy; linarith
      have hline5 : p ∈ openSeg (trefoilVert a c₁ c₂ c₃ 5) (trefoilVert a c₁ c₂ c₃ 0) →
          p.2 - 2 * p.1 = a := by
        rintro ⟨u, _, hpu⟩
        have hx := congrArg Prod.fst hpu; have hy := congrArg Prod.snd hpu
        simp only [trefoilVert, segPos] at hx hy; linarith
      rcases h1.1 with rfl | rfl | rfl <;> rcases h1.2 with rfl | rfl | rfl <;>
        rcases h2.2 with rfl | rfl | rfl
      all_goals first
        | exact hij rfl | exact hjk rfl | exact hik rfl
        | (have e1 := hline1 hpi; have e3 := hline3 hpj; have e5 := hline5 hpk; linarith)
        | (have e1 := hline1 hpi; have e5 := hline5 hpj; have e3 := hline3 hpk; linarith)
        | (have e3 := hline3 hpi; have e1 := hline1 hpj; have e5 := hline5 hpk; linarith)
        | (have e3 := hline3 hpi; have e5 := hline5 hpj; have e1 := hline1 hpk; linarith)
        | (have e5 := hline5 hpi; have e1 := hline1 hpj; have e3 := hline3 hpk; linarith)
        | (have e5 := hline5 hpi; have e3 := hline3 hpj; have e1 := hline1 hpk; linarith) }

lemma trefoilShadowLoop_crosses_iff (t p₁ p₂ p₃ : ℝ)
    (ht : 0 < t) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (i j : Fin 6) :
    (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).Crosses i j ↔
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
      (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
      (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) := by
  let a := Real.sqrt (t / 2)
  let c₁ := trefoilPetalParam a p₁
  let c₂ := trefoilPetalParam a p₂
  let c₃ := trefoilPetalParam a p₃
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hc₁ : 0 < c₁ := trefoilPetalParam_pos ha hp₁
  have hc₂ : 0 < c₂ := trefoilPetalParam_pos ha hp₂
  have hc₃ : 0 < c₃ := trefoilPetalParam_pos ha hp₃
  have hD1 : 0 < a + c₁ + c₃ := by linarith
  have hD3 : 0 < a + c₂ + c₃ := by linarith
  have hD5 : 0 < a + c₁ + c₂ := by linarith
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, p, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩
    have hx := congrArg Prod.fst (hpu.trans hpv.symm)
    have hy := congrArg Prod.snd (hpu.trans hpv.symm)
    fin_cases i <;> fin_cases j <;>
      (dsimp only [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext] at h1 h2 h3 hx hy;
       first
       | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2
       | exact absurd (Fin.ext rfl) h3
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
       | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
       | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
       | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
       | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
       | (simp only [trefoilVert, segPos] at hx hy; nlinarith [hu.1, hu.2, hv.1, hv.2]))
  · have hne13 : (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).NonAdjacent (1 : Fin 6) (3 : Fin 6) :=
      ⟨fun h => absurd (congrArg Fin.val h) (by decide),
       fun h => absurd (congrArg Fin.val h) (by dsimp [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext]; decide),
       fun h => absurd (congrArg Fin.val h) (by dsimp [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext]; decide)⟩
    have hne15 : (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).NonAdjacent (1 : Fin 6) (5 : Fin 6) :=
      ⟨fun h => absurd (congrArg Fin.val h) (by decide),
       fun h => absurd (congrArg Fin.val h) (by dsimp [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext]; decide),
       fun h => absurd (congrArg Fin.val h) (by dsimp [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext]; decide)⟩
    have hne35 : (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).NonAdjacent (3 : Fin 6) (5 : Fin 6) :=
      ⟨fun h => absurd (congrArg Fin.val h) (by decide),
       fun h => absurd (congrArg Fin.val h) (by dsimp [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext]; decide),
       fun h => absurd (congrArg Fin.val h) (by dsimp [trefoilShadowLoop, GenericPolygonalLoop.nextIdx, finNext]; decide)⟩
    have hp13a : segPos (trefoilVert a c₁ c₂ c₃ 1) (trefoilVert a c₁ c₂ c₃ 2) (c₁ / (a + c₁ + c₃)) = (a, -a) := by
      ext <;> (simp only [trefoilVert, segPos]; field_simp [hD1.ne']; ring)
    have hp13b : segPos (trefoilVert a c₁ c₂ c₃ 3) (trefoilVert a c₁ c₂ c₃ 4) ((a + c₃) / (a + c₂ + c₃)) = (a, -a) := by
      ext <;> (simp only [trefoilVert, segPos]; field_simp [hD3.ne']; ring)
    have hp15a : segPos (trefoilVert a c₁ c₂ c₃ 1) (trefoilVert a c₁ c₂ c₃ 2) ((a + c₁) / (a + c₁ + c₃)) = (0, a) := by
      ext <;> (simp only [trefoilVert, segPos]; field_simp [hD1.ne']; ring)
    have hp15b : segPos (trefoilVert a c₁ c₂ c₃ 5) (trefoilVert a c₁ c₂ c₃ (finNext (by omega : 0 < 6) 5)) (c₂ / (a + c₁ + c₂)) = (0, a) := by
      ext <;> (simp only [finNext, trefoilVert, segPos]; field_simp [hD5.ne']; ring)
    have hp35a : segPos (trefoilVert a c₁ c₂ c₃ 3) (trefoilVert a c₁ c₂ c₃ 4) (c₃ / (a + c₂ + c₃)) = (-a, -a) := by
      ext <;> (simp only [trefoilVert, segPos]; field_simp [hD3.ne']; ring)
    have hp35b : segPos (trefoilVert a c₁ c₂ c₃ 5) (trefoilVert a c₁ c₂ c₃ (finNext (by omega : 0 < 6) 5)) ((a + c₂) / (a + c₁ + c₂)) = (-a, -a) := by
      ext <;> (simp only [finNext, trefoilVert, segPos]; field_simp [hD5.ne']; ring)
    have h13 : (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).Crosses (1 : Fin 6) (3 : Fin 6) :=
      ⟨hne13, (a, -a), ⟨c₁ / (a + c₁ + c₃), ⟨by positivity, (div_le_one hD1).mpr (by linarith)⟩, hp13a⟩,
        ⟨(a + c₃) / (a + c₂ + c₃), ⟨by positivity, (div_le_one hD3).mpr (by linarith)⟩, hp13b⟩⟩
    have h15 : (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).Crosses (1 : Fin 6) (5 : Fin 6) :=
      ⟨hne15, (0, a), ⟨(a + c₁) / (a + c₁ + c₃), ⟨by positivity, (div_le_one hD1).mpr (by linarith)⟩, hp15a⟩,
        ⟨c₂ / (a + c₁ + c₂), ⟨by positivity, (div_le_one hD5).mpr (by linarith)⟩, hp15b⟩⟩
    have h35 : (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).Crosses (3 : Fin 6) (5 : Fin 6) :=
      ⟨hne35, (-a, -a), ⟨c₃ / (a + c₂ + c₃), ⟨by positivity, (div_le_one hD3).mpr (by linarith)⟩, hp35a⟩,
        ⟨(a + c₂) / (a + c₁ + c₂), ⟨by positivity, (div_le_one hD5).mpr (by linarith)⟩, hp35b⟩⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h13
    · exact (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).crosses_symm h13
    · exact h15
    · exact (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).crosses_symm h15
    · exact h35
    · exact (trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃).crosses_symm h35

/-- Crossing parameters, crossing points, sorted parameter lists, subdivision counts, and Euler
counts (`V = 9, E = 12, F = 5`) for the 3-crossing trefoil-shadow polygon. -/
theorem trefoilShadowLoop_subdivision (t p₁ p₂ p₃ : ℝ)
    (ht : 0 < t) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) :
    let γ := trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃
    let a := Real.sqrt (t / 2)
    let c₁ := trefoilPetalParam a p₁
    let c₂ := trefoilPetalParam a p₂
    let c₃ := trefoilPetalParam a p₃
    (γ.crossingParam (1 : Fin 6) (3 : Fin 6) = c₁ / (a + c₁ + c₃) ∧
     γ.crossingParam (3 : Fin 6) (1 : Fin 6) = (a + c₃) / (a + c₂ + c₃) ∧
     γ.crossingParam (1 : Fin 6) (5 : Fin 6) = (a + c₁) / (a + c₁ + c₃) ∧
     γ.crossingParam (5 : Fin 6) (1 : Fin 6) = c₂ / (a + c₁ + c₂) ∧
     γ.crossingParam (3 : Fin 6) (5 : Fin 6) = c₃ / (a + c₂ + c₃) ∧
     γ.crossingParam (5 : Fin 6) (3 : Fin 6) = (a + c₂) / (a + c₁ + c₂)) ∧
    (γ.crossingPoint (1 : Fin 6) (3 : Fin 6) = (a, -a) ∧
     γ.crossingPoint (1 : Fin 6) (5 : Fin 6) = (0, a) ∧
     γ.crossingPoint (3 : Fin 6) (5 : Fin 6) = (-a, -a) ∧
     γ.crossingPoint (3 : Fin 6) (1 : Fin 6) = (a, -a) ∧
     γ.crossingPoint (5 : Fin 6) (1 : Fin 6) = (0, a) ∧
     γ.crossingPoint (5 : Fin 6) (3 : Fin 6) = (-a, -a)) ∧
    (γ.crossingParamsList (0 : Fin 6) = [] ∧
     γ.crossingParamsList (1 : Fin 6) = [c₁ / (a + c₁ + c₃), (a + c₁) / (a + c₁ + c₃)] ∧
     γ.crossingParamsList (2 : Fin 6) = [] ∧
     γ.crossingParamsList (3 : Fin 6) = [c₃ / (a + c₂ + c₃), (a + c₃) / (a + c₂ + c₃)] ∧
     γ.crossingParamsList (4 : Fin 6) = [] ∧
     γ.crossingParamsList (5 : Fin 6) = [c₂ / (a + c₁ + c₂), (a + c₂) / (a + c₁ + c₂)]) ∧
    (γ.numSub (0 : Fin 6) = 1 ∧ γ.numSub (1 : Fin 6) = 3 ∧ γ.numSub (2 : Fin 6) = 1 ∧
     γ.numSub (3 : Fin 6) = 3 ∧ γ.numSub (4 : Fin 6) = 1 ∧ γ.numSub (5 : Fin 6) = 3) ∧
    (Fintype.card γ.Vertex = 9 ∧ Fintype.card γ.Edge = 12 ∧
     Nat.card γ.toStraightLineGraph.Face = 5) := by
  intro γ a c₁ c₂ c₃
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hc₁ : 0 < c₁ := trefoilPetalParam_pos ha hp₁
  have hc₂ : 0 < c₂ := trefoilPetalParam_pos ha hp₂
  have hc₃ : 0 < c₃ := trefoilPetalParam_pos ha hp₃
  have hD1 : 0 < a + c₁ + c₃ := by linarith
  have hD3 : 0 < a + c₂ + c₃ := by linarith
  have hD5 : 0 < a + c₁ + c₂ := by linarith
  have hcr13 : γ.Crosses (1 : Fin 6) (3 : Fin 6) :=
    (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 1 3).mpr (Or.inl ⟨rfl, rfl⟩)
  have hcr31 : γ.Crosses (3 : Fin 6) (1 : Fin 6) := γ.crosses_symm hcr13
  have hcr15 : γ.Crosses (1 : Fin 6) (5 : Fin 6) :=
    (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 1 5).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hcr51 : γ.Crosses (5 : Fin 6) (1 : Fin 6) := γ.crosses_symm hcr15
  have hcr35 : γ.Crosses (3 : Fin 6) (5 : Fin 6) :=
    (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 3 5).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hcr53 : γ.Crosses (5 : Fin 6) (3 : Fin 6) := γ.crosses_symm hcr35
  have hp13a : segPos (trefoilVert a c₁ c₂ c₃ 1) (trefoilVert a c₁ c₂ c₃ 2) (c₁ / (a + c₁ + c₃)) = (a, -a) := by
    ext <;> (simp only [trefoilVert, segPos]; field_simp [hD1.ne']; ring)
  have hp13b : segPos (trefoilVert a c₁ c₂ c₃ 3) (trefoilVert a c₁ c₂ c₃ 4) ((a + c₃) / (a + c₂ + c₃)) = (a, -a) := by
    ext <;> (simp only [trefoilVert, segPos]; field_simp [hD3.ne']; ring)
  have hp15a : segPos (trefoilVert a c₁ c₂ c₃ 1) (trefoilVert a c₁ c₂ c₃ 2) ((a + c₁) / (a + c₁ + c₃)) = (0, a) := by
    ext <;> (simp only [trefoilVert, segPos]; field_simp [hD1.ne']; ring)
  have hp15b : segPos (trefoilVert a c₁ c₂ c₃ 5) (trefoilVert a c₁ c₂ c₃ (finNext (by omega : 0 < 6) 5)) (c₂ / (a + c₁ + c₂)) = (0, a) := by
    ext <;> (simp only [finNext, trefoilVert, segPos]; field_simp [hD5.ne']; ring)
  have hp35a : segPos (trefoilVert a c₁ c₂ c₃ 3) (trefoilVert a c₁ c₂ c₃ 4) (c₃ / (a + c₂ + c₃)) = (-a, -a) := by
    ext <;> (simp only [trefoilVert, segPos]; field_simp [hD3.ne']; ring)
  have hp35b : segPos (trefoilVert a c₁ c₂ c₃ 5) (trefoilVert a c₁ c₂ c₃ (finNext (by omega : 0 < 6) 5)) ((a + c₂) / (a + c₁ + c₂)) = (-a, -a) := by
    ext <;> (simp only [finNext, trefoilVert, segPos]; field_simp [hD5.ne']; ring)
  have ht13 : γ.crossingParam (1 : Fin 6) (3 : Fin 6) = c₁ / (a + c₁ + c₃) :=
    γ.crossingParam_eq_of_segPos (1 : Fin 6) (3 : Fin 6) hcr13
      (s := c₁ / (a + c₁ + c₃)) (t := (a + c₃) / (a + c₂ + c₃))
      ⟨by positivity, (div_le_one hD1).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hD3).mpr (by linarith)⟩ (hp13a.trans hp13b.symm)
  have ht31 : γ.crossingParam (3 : Fin 6) (1 : Fin 6) = (a + c₃) / (a + c₂ + c₃) :=
    γ.crossingParam_eq_of_segPos (3 : Fin 6) (1 : Fin 6) hcr31
      (s := (a + c₃) / (a + c₂ + c₃)) (t := c₁ / (a + c₁ + c₃))
      ⟨by positivity, (div_le_one hD3).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hD1).mpr (by linarith)⟩ (hp13b.trans hp13a.symm)
  have ht15 : γ.crossingParam (1 : Fin 6) (5 : Fin 6) = (a + c₁) / (a + c₁ + c₃) :=
    γ.crossingParam_eq_of_segPos (1 : Fin 6) (5 : Fin 6) hcr15
      (s := (a + c₁) / (a + c₁ + c₃)) (t := c₂ / (a + c₁ + c₂))
      ⟨by positivity, (div_le_one hD1).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hD5).mpr (by linarith)⟩ (hp15a.trans hp15b.symm)
  have ht51 : γ.crossingParam (5 : Fin 6) (1 : Fin 6) = c₂ / (a + c₁ + c₂) :=
    γ.crossingParam_eq_of_segPos (5 : Fin 6) (1 : Fin 6) hcr51
      (s := c₂ / (a + c₁ + c₂)) (t := (a + c₁) / (a + c₁ + c₃))
      ⟨by positivity, (div_le_one hD5).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hD1).mpr (by linarith)⟩ (hp15b.trans hp15a.symm)
  have ht35 : γ.crossingParam (3 : Fin 6) (5 : Fin 6) = c₃ / (a + c₂ + c₃) :=
    γ.crossingParam_eq_of_segPos (3 : Fin 6) (5 : Fin 6) hcr35
      (s := c₃ / (a + c₂ + c₃)) (t := (a + c₂) / (a + c₁ + c₂))
      ⟨by positivity, (div_le_one hD3).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hD5).mpr (by linarith)⟩ (hp35a.trans hp35b.symm)
  have ht53 : γ.crossingParam (5 : Fin 6) (3 : Fin 6) = (a + c₂) / (a + c₁ + c₂) :=
    γ.crossingParam_eq_of_segPos (5 : Fin 6) (3 : Fin 6) hcr53
      (s := (a + c₂) / (a + c₁ + c₂)) (t := c₃ / (a + c₂ + c₃))
      ⟨by positivity, (div_le_one hD5).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hD3).mpr (by linarith)⟩ (hp35b.trans hp35a.symm)
  have hcpt13 : γ.crossingPoint (1 : Fin 6) (3 : Fin 6) = (a, -a) := by
    unfold GenericPolygonalLoop.crossingPoint; rw [ht13]; exact hp13a
  have hcpt15 : γ.crossingPoint (1 : Fin 6) (5 : Fin 6) = (0, a) := by
    unfold GenericPolygonalLoop.crossingPoint; rw [ht15]; exact hp15a
  have hcpt35 : γ.crossingPoint (3 : Fin 6) (5 : Fin 6) = (-a, -a) := by
    unfold GenericPolygonalLoop.crossingPoint; rw [ht35]; exact hp35a
  have hcpt31 : γ.crossingPoint (3 : Fin 6) (1 : Fin 6) = (a, -a) := (γ.crossing_spec hcr13).2.2.1.symm.trans hcpt13
  have hcpt51 : γ.crossingPoint (5 : Fin 6) (1 : Fin 6) = (0, a) := (γ.crossing_spec hcr15).2.2.1.symm.trans hcpt15
  have hcpt53 : γ.crossingPoint (5 : Fin 6) (3 : Fin 6) = (-a, -a) := (γ.crossing_spec hcr35).2.2.1.symm.trans hcpt35
  have hlist0 : γ.crossingParamsList (0 : Fin 6) = [] :=
    γ.crossingParamsList_eq_nil (0 : Fin 6) (fun j h => by
      have := (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 0 j).mp h
      simp at this)
  have hlist2 : γ.crossingParamsList (2 : Fin 6) = [] :=
    γ.crossingParamsList_eq_nil (2 : Fin 6) (fun j h => by
      have := (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 2 j).mp h
      simp at this)
  have hlist4 : γ.crossingParamsList (4 : Fin 6) = [] :=
    γ.crossingParamsList_eq_nil (4 : Fin 6) (fun j h => by
      have := (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 4 j).mp h
      simp at this)
  have hlist1 : γ.crossingParamsList (1 : Fin 6) = [c₁ / (a + c₁ + c₃), (a + c₁) / (a + c₁ + c₃)] :=
    γ.crossingParamsList_eq_pair (1 : Fin 6) (3 : Fin 6) (5 : Fin 6) hcr13 ht13 hcr15 ht15
      (div_lt_div_of_pos_right (by linarith) hD1) (fun k hk => by
        have := (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 1 k).mp hk
        simp only [Fin.reduceEq, false_and, true_and, false_or, or_false] at this
        exact this)
  have hlist3 : γ.crossingParamsList (3 : Fin 6) = [c₃ / (a + c₂ + c₃), (a + c₃) / (a + c₂ + c₃)] :=
    γ.crossingParamsList_eq_pair (3 : Fin 6) (5 : Fin 6) (1 : Fin 6) hcr35 ht35 hcr31 ht31
      (div_lt_div_of_pos_right (by linarith) hD3) (fun k hk => by
        have := (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 3 k).mp hk
        simp only [Fin.reduceEq, false_and, true_and, false_or, or_false] at this
        exact this.symm)
  have hlist5 : γ.crossingParamsList (5 : Fin 6) = [c₂ / (a + c₁ + c₂), (a + c₂) / (a + c₁ + c₂)] :=
    γ.crossingParamsList_eq_pair (5 : Fin 6) (1 : Fin 6) (3 : Fin 6) hcr51 ht51 hcr53 ht53
      (div_lt_div_of_pos_right (by linarith) hD5) (fun k hk => by
        have := (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ 5 k).mp hk
        simp only [Fin.reduceEq, false_and, true_and, false_or] at this
        exact this)
  have hsub0 : γ.numSub (0 : Fin 6) = 1 := by unfold GenericPolygonalLoop.numSub; rw [hlist0]; rfl
  have hsub1 : γ.numSub (1 : Fin 6) = 3 := by unfold GenericPolygonalLoop.numSub; rw [hlist1]; rfl
  have hsub2 : γ.numSub (2 : Fin 6) = 1 := by unfold GenericPolygonalLoop.numSub; rw [hlist2]; rfl
  have hsub3 : γ.numSub (3 : Fin 6) = 3 := by unfold GenericPolygonalLoop.numSub; rw [hlist3]; rfl
  have hsub4 : γ.numSub (4 : Fin 6) = 1 := by unfold GenericPolygonalLoop.numSub; rw [hlist4]; rfl
  have hsub5 : γ.numSub (5 : Fin 6) = 3 := by unfold GenericPolygonalLoop.numSub; rw [hlist5]; rfl
  have hcardE : Fintype.card γ.Edge = 12 := by
    rw [show Fintype.card γ.Edge = ∑ i : Fin 6, Fintype.card (Fin (γ.numSub i)) from Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [show (∑ i : Fin 6, γ.numSub i) = γ.numSub (0 : Fin 6) + γ.numSub (1 : Fin 6) +
        γ.numSub (2 : Fin 6) + γ.numSub (3 : Fin 6) + γ.numSub (4 : Fin 6) +
        γ.numSub (5 : Fin 6) from Fin.sum_univ_six _,
      hsub0, hsub1, hsub2, hsub3, hsub4, hsub5]
  have hcr_fin : γ.crossingPointsFinset = {(a, -a), (0, a), (-a, -a)} := by
    ext p; simp only [GenericPolygonalLoop.crossingPointsFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, GenericPolygonalLoop.crossingSegs,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, j, hcr, rfl⟩
      rcases (trefoilShadowLoop_crosses_iff t p₁ p₂ p₃ ht hp₁ hp₂ hp₃ i j).mp hcr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hcpt13
      · exact Or.inl hcpt31
      · exact Or.inr (Or.inl hcpt15)
      · exact Or.inr (Or.inl hcpt51)
      · exact Or.inr (Or.inr hcpt35)
      · exact Or.inr (Or.inr hcpt53)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(1 : Fin 6), (3 : Fin 6), hcr13, hcpt13⟩
      · exact ⟨(1 : Fin 6), (5 : Fin 6), hcr15, hcpt15⟩
      · exact ⟨(3 : Fin 6), (5 : Fin 6), hcr35, hcpt35⟩
  have hcr_not_orig : ∀ q ∈ ({(a, -a), (0, a), (-a, -a)} : Finset (ℝ × ℝ)),
      q ∉ Finset.univ.image γ.vertex := by
    intro q hq; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk; have hx := congrArg Prod.fst hk; have hy := congrArg Prod.snd hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> fin_cases k <;>
      (dsimp only [γ, trefoilShadowLoop, trefoilVert] at hx hy; linarith)
  have hcardV : Fintype.card γ.Vertex = 9 := by
    change Fintype.card ↥γ.allVerticesFinset = 9
    have hdisj : Disjoint (Finset.univ.image γ.vertex) {(a, -a), (0, a), (-a, -a)} :=
      Finset.disjoint_right.mpr hcr_not_orig
    have hcard_cr : ({(a, -a), (0, a), (-a, -a)} : Finset (ℝ × ℝ)).card = 3 := by
      have hne1 : ((a, -a) : ℝ × ℝ) ≠ (0, a) := fun h => by linarith [congrArg Prod.fst h]
      have hne2 : ((a, -a) : ℝ × ℝ) ≠ (-a, -a) := fun h => by linarith [congrArg Prod.fst h]
      have hne3 : ((0, a) : ℝ × ℝ) ≠ (-a, -a) := fun h => by linarith [congrArg Prod.fst h]
      simp [Finset.card_insert_of_notMem, hne1, hne2, hne3]
    rw [Fintype.card_coe, GenericPolygonalLoop.allVerticesFinset, hcr_fin,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ γ.vertex_injective, Finset.card_univ, Fintype.card_fin,
      hcard_cr]
    rfl
  have hcardF : Nat.card γ.toStraightLineGraph.Face = 5 := by
    have heul := γ.toStraightLineGraph.euler_formula
      γ.toStraightLineGraph_isConnected γ.toStraightLineGraph_nonempty
    rw [hcardV, hcardE] at heul; omega
  exact ⟨⟨ht13, ht31, ht15, ht51, ht35, ht53⟩,
    ⟨hcpt13, hcpt15, hcpt35, hcpt31, hcpt51, hcpt53⟩,
    ⟨hlist0, hlist1, hlist2, hlist3, hlist4, hlist5⟩,
    ⟨hsub0, hsub1, hsub2, hsub3, hsub4, hsub5⟩,
    ⟨hcardV, hcardE, hcardF⟩⟩

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
