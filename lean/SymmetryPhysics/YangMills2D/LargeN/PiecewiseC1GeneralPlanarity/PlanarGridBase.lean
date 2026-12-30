/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.StarShapedLoop

/-!
# Family 3 (Base): Embedded `m × n` Piecewise-`C¹` Grid Graph and Tangent-Angle Rotation System

Constructs the `m × n` rectangular piecewise-`C¹` plane grid for **EVERY `m ≥ 1, n ≥ 1`** and
**EVERY** positive edge-length vectors `dx : Fin m → ℝ`, `dy : Fin n → ℝ` (`dx i > 0`, `dy j > 0`)
purely as a geometric `EmbeddedPiecewiseC1Graph` with zero hand-supplied rotation system:

1. Cumulative coordinates `gridCoord`, straight regular `C¹` segments `horizSegArc`/`vertSegArc`,
   and exact Green's-theorem line integrals (`arcGreenIntegral_horizSegArc`,
   `arcGreenIntegral_vertSegArc`);
2. Purely geometric `gridGraph hm hn dx dy hdx hdy` with automatic tangent angles
   `{-π/2, 0, π/2, π}` (`gridGraph_dartAngle`) and sorted vertex fibers (`gridGraph_fiberList`);
3. Closed-form face-boundary permutation `φ = σ * α` on every bounded cell 4-cycle
   (`gridGraph_φ_cell`) and on the outer `(2m + 2n)`-cycle (`gridGraph_φ_outer`).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Prefix-Sum Grid Coordinates and Straight `C¹` Segments -/

/-- Cumulative grid coordinate `X(i) = ∑_{r < i} d r` for `i : Fin (k + 1)`. -/
def gridCoord {k : ℕ} (d : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ r : Fin k, if r.1 < i.1 then d r else 0

lemma gridCoord_zero {k : ℕ} (d : Fin k → ℝ) : gridCoord d ⟨0, Nat.succ_pos k⟩ = 0 := by
  simp [gridCoord]

lemma gridCoord_succ {k : ℕ} (d : Fin k → ℝ) (i : Fin k) :
    gridCoord d ⟨i.1 + 1, by omega⟩ = gridCoord d ⟨i.1, by omega⟩ + d i := by
  unfold gridCoord
  have hsplit : ∀ r : Fin k, (if r.1 < i.1 + 1 then d r else 0) =
      (if r.1 < i.1 then d r else 0) + (if r = i then d r else 0) := fun r => by
    by_cases hlt : r.1 < i.1
    · have hne : r ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
      simp [hlt, hne, show r.1 < i.1 + 1 by omega]
    · by_cases heq : r = i
      · subst heq; simp
      · have hgt : ¬(r.1 < i.1 + 1) := by
          have : r.1 ≠ i.1 := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, hgt]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma gridCoord_strictMono {k : ℕ} {d : Fin k → ℝ} (hd : ∀ r, 0 < d r) :
    StrictMono (gridCoord d) := by
  intro a b hab
  have haux : ∀ (n : ℕ) (han : a.1 + n < k + 1), 0 < n →
      gridCoord d a < gridCoord d ⟨a.1 + n, han⟩ := by
    intro n
    induction n with
    | zero => intro _ h; exact (lt_irrefl 0 h).elim
    | succ n ih =>
      intro han _
      have heq : (⟨a.1 + (n + 1), han⟩ : Fin (k + 1)) = ⟨(a.1 + n) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, gridCoord_succ d ⟨a.1 + n, by omega⟩]
      by_cases hn : n = 0
      · subst hn
        have hfin : (⟨a.1 + 0, by omega⟩ : Fin (k + 1)) = a := Fin.ext (by simp)
        rw [hfin]
        have hdi : 0 < d ⟨a.1 + 0, by omega⟩ := hd ⟨a.1 + 0, by omega⟩
        linarith
      · linarith [ih (by omega) (by omega), hd ⟨a.1 + n, by omega⟩]
  have hlt : 0 < b.1 - a.1 := by omega
  have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (k + 1)) = b := Fin.ext (by dsimp only; omega)
  rw [← heq]
  exact haux (b.1 - a.1) (by omega) hlt

/-- Horizontal straight `C¹` segment `(x₀ + s L, y)` of positive length `L > 0`. -/
def horizSegArc (x₀ y L : ℝ) (hL : 0 < L) : PiecewiseC1Arc where
  pos s := (x₀ + s * L, y)
  vel _ := (L, 0)
  hasDeriv s _ := ⟨(((hasDerivAt_id s).mul_const L).const_add x₀).congr_deriv (one_mul L),
    hasDerivAt_const s y⟩
  cont_vel := continuousOn_const
  vel_ne_zero _ _ h := hL.ne' (congrArg Prod.fst h)
  injOn_Ioo _ _ _ _ h := mul_right_cancel₀ hL.ne' (add_left_cancel (congrArg Prod.fst h))

/-- Vertical straight `C¹` segment `(x, y₀ + s L)` of positive length `L > 0`. -/
def vertSegArc (x y₀ L : ℝ) (hL : 0 < L) : PiecewiseC1Arc where
  pos s := (x, y₀ + s * L)
  vel _ := (0, L)
  hasDeriv s _ := ⟨hasDerivAt_const s x,
    (((hasDerivAt_id s).mul_const L).const_add y₀).congr_deriv (one_mul L)⟩
  cont_vel := continuousOn_const
  vel_ne_zero _ _ h := hL.ne' (congrArg Prod.snd h)
  injOn_Ioo _ _ _ _ h := mul_right_cancel₀ hL.ne' (add_left_cancel (congrArg Prod.snd h))

lemma arcGreenIntegral_horizSegArc (x₀ y L : ℝ) (hL : 0 < L) :
    arcGreenIntegral (horizSegArc x₀ y L hL) = -(1 / 2 : ℝ) * y * L := by
  unfold arcGreenIntegral horizSegArc
  simp only [mul_zero, zero_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  ring

lemma arcGreenIntegral_vertSegArc (x y₀ L : ℝ) (hL : 0 < L) :
    arcGreenIntegral (vertSegArc x y₀ L hL) = (1 / 2 : ℝ) * x * L := by
  unfold arcGreenIntegral vertSegArc
  simp only [mul_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul, one_mul]
  ring

private lemma tangentAngle_east {L : ℝ} (hL : 0 < L) : tangentAngle (L, 0) = 0 := by
  have h : (L, (0 : ℝ)) = (L * Real.cos 0, L * Real.sin 0) := by simp
  rw [h, tangentAngle, vecToComplex_polar, Complex.arg_real_mul _ hL]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

private lemma tangentAngle_west {L : ℝ} (hL : 0 < L) : tangentAngle (-L, 0) = Real.pi := by
  have h : (-L, (0 : ℝ)) = (L * Real.cos Real.pi, L * Real.sin Real.pi) := by simp
  rw [h, tangentAngle, vecToComplex_polar, Complex.arg_real_mul _ hL]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], le_rfl⟩

private lemma tangentAngle_north {L : ℝ} (hL : 0 < L) : tangentAngle (0, L) = Real.pi / 2 := by
  have h : ((0 : ℝ), L) = (L * Real.cos (Real.pi / 2), L * Real.sin (Real.pi / 2)) := by simp
  rw [h, tangentAngle, vecToComplex_polar, Complex.arg_real_mul _ hL]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma tangentAngle_south {L : ℝ} (hL : 0 < L) : tangentAngle (0, -L) = -(Real.pi / 2) := by
  have h : ((0 : ℝ), -L) = (L * Real.cos (-(Real.pi / 2)), L * Real.sin (-(Real.pi / 2))) := by simp
  rw [h, tangentAngle, vecToComplex_polar, Complex.arg_real_mul _ hL]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### 2. `m × n` Embedded Piecewise-`C¹` Grid Graph -/

/-- Vertex type of the `m × n` grid: `(m + 1) * (n + 1)` lattice points. -/
abbrev GridVertex (m n : ℕ) : Type := Fin (m + 1) × Fin (n + 1)

/-- Edge type of the `m × n` grid: `m * (n + 1)` horizontal edges (`Sum.inl`) plus
`(m + 1) * n` vertical edges (`Sum.inr`). -/
abbrev GridEdge (m n : ℕ) : Type := (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)

/-- Purely geometric `m × n` rectangular grid graph with arbitrary positive cell dimensions
`dx : Fin m → ℝ`, `dy : Fin n → ℝ`, and zero hand-supplied rotation system. -/
def gridGraph {m n : ℕ} (hm : 1 ≤ m) (_hn : 1 ≤ n) (dx : Fin m → ℝ) (dy : Fin n → ℝ)
    (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) :
    EmbeddedPiecewiseC1Graph (GridVertex m n) (GridEdge m n) where
  nonempty_edges := ⟨Sum.inl (⟨0, hm⟩, ⟨0, Nat.succ_pos n⟩)⟩
  vertexPos v := (gridCoord dx v.1, gridCoord dy v.2)
  vertexPos_inj u v h := Prod.ext
    ((gridCoord_strictMono hdx).injective (congrArg Prod.fst h))
    ((gridCoord_strictMono hdy).injective (congrArg Prod.snd h))
  src
    | Sum.inl (i, j) => (⟨i.1, by omega⟩, j)
    | Sum.inr (i, j) => (i, ⟨j.1, by omega⟩)
  tgt
    | Sum.inl (i, j) => (⟨i.1 + 1, by omega⟩, j)
    | Sum.inr (i, j) => (i, ⟨j.1 + 1, by omega⟩)
  arc
    | Sum.inl (i, j) => horizSegArc (gridCoord dx ⟨i.1, by omega⟩) (gridCoord dy j) (dx i) (hdx i)
    | Sum.inr (i, j) => vertSegArc (gridCoord dx i) (gridCoord dy ⟨j.1, by omega⟩) (dy j) (hdy j)
  arc_src
    | Sum.inl (i, j) => by simp [horizSegArc]
    | Sum.inr (i, j) => by simp [vertSegArc]
  arc_tgt
    | Sum.inl (i, j) => by simp [horizSegArc, gridCoord_succ]
    | Sum.inr (i, j) => by simp [vertSegArc, gridCoord_succ]
  arc_interiors_disjoint := by
    intro e₁ e₂ hne s₁ hs₁ s₂ hs₂ h
    have hx_mono := gridCoord_strictMono hdx
    have hy_mono := gridCoord_strictMono hdy
    have hX_succ : ∀ i : Fin m, gridCoord dx ⟨i.1, by omega⟩ + dx i = gridCoord dx ⟨i.1 + 1, by omega⟩ :=
      fun i => (gridCoord_succ dx i).symm
    have hY_succ : ∀ j : Fin n, gridCoord dy ⟨j.1, by omega⟩ + dy j = gridCoord dy ⟨j.1 + 1, by omega⟩ :=
      fun j => (gridCoord_succ dy j).symm
    cases e₁ with
    | inl p₁ =>
      cases e₂ with
      | inl p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        have hj : j₁ = j₂ := hy_mono.injective (congrArg Prod.snd h)
        subst hj
        have hi_ne : i₁ ≠ i₂ := fun hi => hne (by simp [hi])
        have hx : gridCoord dx ⟨i₁.1, by omega⟩ + s₁ * dx i₁ =
            gridCoord dx ⟨i₂.1, by omega⟩ + s₂ * dx i₂ := congrArg Prod.fst h
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · have hle : gridCoord dx ⟨i₁.1 + 1, by omega⟩ ≤ gridCoord dx ⟨i₂.1, by omega⟩ :=
            hx_mono.monotone (show (⟨i₁.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨i₂.1, by omega⟩ from
              by change i₁.1 + 1 ≤ i₂.1; omega)
          nlinarith [hX_succ i₁, hdx i₁, hdx i₂, hs₁.2, hs₂.1]
        · have hle : gridCoord dx ⟨i₂.1 + 1, by omega⟩ ≤ gridCoord dx ⟨i₁.1, by omega⟩ :=
            hx_mono.monotone (show (⟨i₂.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨i₁.1, by omega⟩ from
              by change i₂.1 + 1 ≤ i₁.1; omega)
          nlinarith [hX_succ i₂, hdx i₁, hdx i₂, hs₁.1, hs₂.2]
      | inr p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        have hx : gridCoord dx ⟨i₁.1, by omega⟩ + s₁ * dx i₁ = gridCoord dx i₂ := congrArg Prod.fst h
        by_cases hle : i₂.1 ≤ i₁.1
        · have h1 : gridCoord dx i₂ ≤ gridCoord dx ⟨i₁.1, by omega⟩ := hx_mono.monotone hle
          nlinarith [hdx i₁, hs₁.1]
        · have h1 : gridCoord dx ⟨i₁.1 + 1, by omega⟩ ≤ gridCoord dx i₂ :=
            hx_mono.monotone (show i₁.1 + 1 ≤ i₂.1 by omega)
          nlinarith [hX_succ i₁, hdx i₁, hs₁.2]
    | inr p₁ =>
      cases e₂ with
      | inl p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        have hx : gridCoord dx i₁ = gridCoord dx ⟨i₂.1, by omega⟩ + s₂ * dx i₂ := congrArg Prod.fst h
        by_cases hle : i₁.1 ≤ i₂.1
        · have h1 : gridCoord dx i₁ ≤ gridCoord dx ⟨i₂.1, by omega⟩ := hx_mono.monotone hle
          nlinarith [hdx i₂, hs₂.1]
        · have h1 : gridCoord dx ⟨i₂.1 + 1, by omega⟩ ≤ gridCoord dx i₁ :=
            hx_mono.monotone (show i₂.1 + 1 ≤ i₁.1 by omega)
          nlinarith [hX_succ i₂, hdx i₂, hs₂.2]
      | inr p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        have hi : i₁ = i₂ := hx_mono.injective (congrArg Prod.fst h)
        subst hi
        have hj_ne : j₁ ≠ j₂ := fun hj => hne (by simp [hj])
        have hy : gridCoord dy ⟨j₁.1, by omega⟩ + s₁ * dy j₁ =
            gridCoord dy ⟨j₂.1, by omega⟩ + s₂ * dy j₂ := congrArg Prod.snd h
        rcases lt_or_gt_of_ne hj_ne with hlt | hgt
        · have hle : gridCoord dy ⟨j₁.1 + 1, by omega⟩ ≤ gridCoord dy ⟨j₂.1, by omega⟩ :=
            hy_mono.monotone (show j₁.1 + 1 ≤ j₂.1 by omega)
          nlinarith [hY_succ j₁, hdy j₁, hdy j₂, hs₁.2, hs₂.1]
        · have hle : gridCoord dy ⟨j₂.1 + 1, by omega⟩ ≤ gridCoord dy ⟨j₁.1, by omega⟩ :=
            hy_mono.monotone (show j₂.1 + 1 ≤ j₁.1 by omega)
          nlinarith [hY_succ j₂, hdy j₁, hdy j₂, hs₁.1, hs₂.2]
  arc_interior_disjoint_vertices := by
    intro e s hs ⟨vi, vj⟩ h
    have hx_mono := gridCoord_strictMono hdx
    have hy_mono := gridCoord_strictMono hdy
    cases e with
    | inl p =>
      rcases p with ⟨i, j⟩
      have hx : gridCoord dx ⟨i.1, by omega⟩ + s * dx i = gridCoord dx vi := congrArg Prod.fst h
      by_cases hle : vi.1 ≤ i.1
      · have h1 : gridCoord dx vi ≤ gridCoord dx ⟨i.1, by omega⟩ := hx_mono.monotone hle
        nlinarith [hdx i, hs.1]
      · have h1 : gridCoord dx ⟨i.1 + 1, by omega⟩ ≤ gridCoord dx vi :=
          hx_mono.monotone (show i.1 + 1 ≤ vi.1 by omega)
        nlinarith [gridCoord_succ dx i, hdx i, hs.2]
    | inr p =>
      rcases p with ⟨i, j⟩
      have hy : gridCoord dy ⟨j.1, by omega⟩ + s * dy j = gridCoord dy vj := congrArg Prod.snd h
      by_cases hle : vj.1 ≤ j.1
      · have h1 : gridCoord dy vj ≤ gridCoord dy ⟨j.1, by omega⟩ := hy_mono.monotone hle
        nlinarith [hdy j, hs.1]
      · have h1 : gridCoord dy ⟨j.1 + 1, by omega⟩ ≤ gridCoord dy vj :=
          hy_mono.monotone (show j.1 + 1 ≤ vj.1 by omega)
        nlinarith [gridCoord_succ dy j, hdy j, hs.2]
  connected := by
    let R : GridVertex m n → GridVertex m n → Prop := fun x y =>
      ∃ e : GridEdge m n,
        ((match e with | Sum.inl (i, j) => (⟨i.1, by omega⟩, j) | Sum.inr (i, j) => (i, ⟨j.1, by omega⟩)) = x ∧
         (match e with | Sum.inl (i, j) => (⟨i.1 + 1, by omega⟩, j) | Sum.inr (i, j) => (i, ⟨j.1 + 1, by omega⟩)) = y) ∨
        ((match e with | Sum.inl (i, j) => (⟨i.1 + 1, by omega⟩, j) | Sum.inr (i, j) => (i, ⟨j.1 + 1, by omega⟩)) = x ∧
         (match e with | Sum.inl (i, j) => (⟨i.1, by omega⟩, j) | Sum.inr (i, j) => (i, ⟨j.1, by omega⟩)) = y)
    have hhoriz : ∀ (a : ℕ) (ha : a < m + 1) (j : Fin (n + 1)),
        Relation.ReflTransGen R (⟨0, Nat.succ_pos m⟩, j) (⟨a, ha⟩, j) := fun a => by
      induction a with
      | zero => intro _ _; exact Relation.ReflTransGen.refl
      | succ a ih =>
        intro ha j
        exact (ih (by omega) j).tail ⟨Sum.inl (⟨a, by omega⟩, j), Or.inl ⟨rfl, rfl⟩⟩
    have hvert : ∀ (b : ℕ) (hb : b < n + 1),
        Relation.ReflTransGen R (⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩)
          (⟨0, Nat.succ_pos m⟩, ⟨b, hb⟩) := fun b => by
      induction b with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ b ih =>
        intro hb
        exact (ih (by omega)).tail ⟨Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨b, by omega⟩), Or.inl ⟨rfl, rfl⟩⟩
    have hsymm : ∀ u v, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
      intro u v h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b' c' _ hs ih =>
        have hr : R c' b' := by
          rcases hs with ⟨e, h1 | h2⟩
          · exact ⟨e, Or.inr ⟨h1.2, h1.1⟩⟩
          · exact ⟨e, Or.inl ⟨h2.2, h2.1⟩⟩
        exact (Relation.ReflTransGen.single hr).trans ih
    intro ⟨ui, uj⟩ ⟨vi, vj⟩
    have h0u : Relation.ReflTransGen R (⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩) (ui, uj) :=
      (hvert uj.1 uj.isLt).trans (hhoriz ui.1 ui.isLt uj)
    have h0v : Relation.ReflTransGen R (⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩) (vi, vj) :=
      (hvert vj.1 vj.isLt).trans (hhoriz vi.1 vi.isLt vj)
    exact (hsymm _ _ h0u).trans h0v
  transverse_crossings := by
    intro d₁ d₂ hv hne hu
    have hne0 : ∀ d : GridEdge m n × Bool,
        (if d.2 then (match d.1 with
          | Sum.inl (i, j) => horizSegArc (gridCoord dx ⟨i.1, by omega⟩) (gridCoord dy j) (dx i) (hdx i)
          | Sum.inr (i, j) => vertSegArc (gridCoord dx i) (gridCoord dy ⟨j.1, by omega⟩) (dy j) (hdy j)).vel 0
         else (-((match d.1 with
          | Sum.inl (i, j) => horizSegArc (gridCoord dx ⟨i.1, by omega⟩) (gridCoord dy j) (dx i) (hdx i)
          | Sum.inr (i, j) => vertSegArc (gridCoord dx i) (gridCoord dy ⟨j.1, by omega⟩) (dy j) (hdy j)).vel 1).1,
               -((match d.1 with
          | Sum.inl (i, j) => horizSegArc (gridCoord dx ⟨i.1, by omega⟩) (gridCoord dy j) (dx i) (hdx i)
          | Sum.inr (i, j) => vertSegArc (gridCoord dx i) (gridCoord dy ⟨j.1, by omega⟩) (dy j) (hdy j)).vel 1).2)) ≠ (0, 0) := by
      rintro ⟨e, b⟩
      cases e with
      | inl p => cases b <;> simp [horizSegArc, (hdx p.1).ne']
      | inr p => cases b <;> simp [vertSegArc, (hdy p.2).ne']
    have hang := (tangentAngle_eq_iff_unitTangent_eq (hne0 d₁) (hne0 d₂)).mpr hu
    rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
    cases e₁ with
    | inl p₁ =>
      cases e₂ with
      | inl p₂ =>
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have h1 : p₁.1 = p₂.1 := Fin.ext (by have := congrArg (fun v : GridVertex m n => v.1.1) hv; simp at this; omega)
          have h2 : p₁.2 = p₂.2 := by simpa using congrArg Prod.snd hv
          exact hne (by rw [Prod.ext h1 h2])
        · simp only [Bool.false_eq_true, ↓reduceIte, horizSegArc, neg_zero] at hang
          rw [tangentAngle_west (hdx p₁.1), tangentAngle_east (hdx p₂.1)] at hang; linarith [Real.pi_pos]
        · simp only [Bool.false_eq_true, ↓reduceIte, horizSegArc, neg_zero] at hang
          rw [tangentAngle_east (hdx p₁.1), tangentAngle_west (hdx p₂.1)] at hang; linarith [Real.pi_pos]
        · simp only [↓reduceIte] at hv
          have h1 : p₁.1 = p₂.1 := Fin.ext (by have := congrArg (fun v : GridVertex m n => v.1.1) hv; simp at this; omega)
          have h2 : p₁.2 = p₂.2 := by simpa using congrArg Prod.snd hv
          exact hne (by rw [Prod.ext h1 h2])
      | inr p₂ =>
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, horizSegArc, vertSegArc, neg_zero] at hang
        · rw [tangentAngle_west (hdx p₁.1), tangentAngle_south (hdy p₂.2)] at hang; linarith [Real.pi_pos]
        · rw [tangentAngle_west (hdx p₁.1), tangentAngle_north (hdy p₂.2)] at hang; linarith [Real.pi_pos]
        · rw [tangentAngle_east (hdx p₁.1), tangentAngle_south (hdy p₂.2)] at hang; linarith [Real.pi_pos]
        · rw [tangentAngle_east (hdx p₁.1), tangentAngle_north (hdy p₂.2)] at hang; linarith [Real.pi_pos]
    | inr p₁ =>
      cases e₂ with
      | inl p₂ =>
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, horizSegArc, vertSegArc, neg_zero] at hang
        · rw [tangentAngle_south (hdy p₁.2), tangentAngle_west (hdx p₂.1)] at hang; linarith [Real.pi_pos]
        · rw [tangentAngle_south (hdy p₁.2), tangentAngle_east (hdx p₂.1)] at hang; linarith [Real.pi_pos]
        · rw [tangentAngle_north (hdy p₁.2), tangentAngle_west (hdx p₂.1)] at hang; linarith [Real.pi_pos]
        · rw [tangentAngle_north (hdy p₁.2), tangentAngle_east (hdx p₂.1)] at hang; linarith [Real.pi_pos]
      | inr p₂ =>
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have h1 : p₁.1 = p₂.1 := by simpa using congrArg Prod.fst hv
          have h2 : p₁.2 = p₂.2 := Fin.ext (by have := congrArg (fun v : GridVertex m n => v.2.1) hv; simp at this; omega)
          exact hne (by rw [Prod.ext h1 h2])
        · simp only [Bool.false_eq_true, ↓reduceIte, vertSegArc, neg_zero] at hang
          rw [tangentAngle_south (hdy p₁.2), tangentAngle_north (hdy p₂.2)] at hang; linarith [Real.pi_pos]
        · simp only [Bool.false_eq_true, ↓reduceIte, vertSegArc, neg_zero] at hang
          rw [tangentAngle_north (hdy p₁.2), tangentAngle_south (hdy p₂.2)] at hang; linarith [Real.pi_pos]
        · simp only [↓reduceIte] at hv
          have h1 : p₁.1 = p₂.1 := by simpa using congrArg Prod.fst hv
          have h2 : p₁.2 = p₂.2 := Fin.ext (by have := congrArg (fun v : GridVertex m n => v.2.1) hv; simp at this; omega)
          exact hne (by rw [Prod.ext h1 h2])

/-! ### 3. Automatic Tangent-Angle Rotation System `(σ_ccw, σ, φ)` -/

/-- Exact angle-sorted dart list `[South, East, North, West]` incident to vertex `v` in the `m × n` grid. -/
def gridFiber (m n : ℕ) (v : GridVertex m n) : List (GridEdge m n × Bool) :=
  (if h : 0 < v.2.1 then [(Sum.inr (v.1, ⟨v.2.1 - 1, by omega⟩), false)] else []) ++
  (if h : v.1.1 < m then [(Sum.inl (⟨v.1.1, h⟩, v.2), true)] else []) ++
  (if h : v.2.1 < n then [(Sum.inr (v.1, ⟨v.2.1, h⟩), true)] else []) ++
  (if h : 0 < v.1.1 then [(Sum.inl (⟨v.1.1 - 1, by omega⟩, v.2), false)] else [])

lemma gridGraph_dartAngle {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (d : GridEdge m n × Bool) :
    (gridGraph hm hn dx dy hdx hdy).dartAngle d =
      match d with
      | (Sum.inr _, false) => -(Real.pi / 2)
      | (Sum.inl _, true) => 0
      | (Sum.inr _, true) => Real.pi / 2
      | (Sum.inl _, false) => Real.pi := by
  rcases d with ⟨e, b⟩
  cases e with
  | inl p =>
    cases b
    · change tangentAngle (-(dx p.1), -(0 : ℝ)) = Real.pi
      rw [neg_zero]; exact tangentAngle_west (hdx p.1)
    · exact tangentAngle_east (hdx p.1)
  | inr p =>
    cases b
    · change tangentAngle (-(0 : ℝ), -(dy p.2)) = -(Real.pi / 2)
      rw [neg_zero]; exact tangentAngle_south (hdy p.2)
    · exact tangentAngle_north (hdy p.2)

private lemma pairwise_append_opt {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h₁ : L₁.Pairwise R) (h₂ : L₂.Pairwise R) (h₁₂ : ∀ a ∈ L₁, ∀ b ∈ L₂, R a b) :
    (L₁ ++ L₂).Pairwise R :=
  List.pairwise_append.mpr ⟨h₁, h₂, h₁₂⟩

lemma gridGraph_fiberList {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (v : GridVertex m n) :
    (gridGraph hm hn dx dy hdx hdy).fiberList v = gridFiber m n v := by
  let G := gridGraph hm hn dx dy hdx hdy
  refine list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt v) ?_ ?_
  · unfold gridFiber
    have hL1 : (if h : 0 < v.2.1 then [(Sum.inr (v.1, ⟨v.2.1 - 1, by omega⟩), false)] else []).Pairwise
        (fun a b => G.dartAngle a < G.dartAngle b) := by split_ifs <;> simp
    have hL2 : (if h : v.1.1 < m then [(Sum.inl (⟨v.1.1, h⟩, v.2), true)] else []).Pairwise
        (fun a b => G.dartAngle a < G.dartAngle b) := by split_ifs <;> simp
    have hL3 : (if h : v.2.1 < n then [(Sum.inr (v.1, ⟨v.2.1, h⟩), true)] else []).Pairwise
        (fun a b => G.dartAngle a < G.dartAngle b) := by split_ifs <;> simp
    have hL4 : (if h : 0 < v.1.1 then [(Sum.inl (⟨v.1.1 - 1, by omega⟩, v.2), false)] else []).Pairwise
        (fun a b => G.dartAngle a < G.dartAngle b) := by split_ifs <;> simp
    have h12 : ∀ a ∈ (if h : 0 < v.2.1 then [(Sum.inr (v.1, ⟨v.2.1 - 1, by omega⟩), false)] else []),
        ∀ b ∈ (if h : v.1.1 < m then [(Sum.inl (⟨v.1.1, h⟩, v.2), true)] else []),
        G.dartAngle a < G.dartAngle b := by
      intro a ha b hb; split_ifs at ha hb <;> simp only [List.mem_singleton, List.not_mem_nil] at ha hb
      subst ha; subst hb; simp only [G, gridGraph_dartAngle]; linarith [Real.pi_pos]
    have h123 : ∀ a ∈ ((if h : 0 < v.2.1 then [(Sum.inr (v.1, ⟨v.2.1 - 1, by omega⟩), false)] else []) ++
          (if h : v.1.1 < m then [(Sum.inl (⟨v.1.1, h⟩, v.2), true)] else [])),
        ∀ b ∈ (if h : v.2.1 < n then [(Sum.inr (v.1, ⟨v.2.1, h⟩), true)] else []),
        G.dartAngle a < G.dartAngle b := by
      intro a ha b hb; rw [List.mem_append] at ha
      rcases ha with ha | ha <;> split_ifs at ha hb <;> simp only [List.mem_singleton, List.not_mem_nil] at ha hb <;>
        (subst ha; subst hb; simp only [G, gridGraph_dartAngle]; linarith [Real.pi_pos])
    have h1234 : ∀ a ∈ (((if h : 0 < v.2.1 then [(Sum.inr (v.1, ⟨v.2.1 - 1, by omega⟩), false)] else []) ++
          (if h : v.1.1 < m then [(Sum.inl (⟨v.1.1, h⟩, v.2), true)] else [])) ++
          (if h : v.2.1 < n then [(Sum.inr (v.1, ⟨v.2.1, h⟩), true)] else [])),
        ∀ b ∈ (if h : 0 < v.1.1 then [(Sum.inl (⟨v.1.1 - 1, by omega⟩, v.2), false)] else []),
        G.dartAngle a < G.dartAngle b := by
      intro a ha b hb; simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha <;> split_ifs at ha hb <;> simp only [List.mem_singleton, List.not_mem_nil] at ha hb <;>
        (subst ha; subst hb; simp only [G, gridGraph_dartAngle]; linarith [Real.pi_pos])
    exact pairwise_append_opt (pairwise_append_opt (pairwise_append_opt hL1 hL2 h12) hL3 h123) hL4 h1234
  · intro ⟨e, b⟩
    rw [G.mem_fiberList_iff]
    unfold gridFiber
    cases e with
    | inl p =>
      cases b <;> simp only [EmbeddedPiecewiseC1Graph.dartVertex, ↓reduceIte, Bool.false_eq_true, List.mem_append]
      · constructor
        · intro hv
          have hfst : p.1.1 + 1 = v.1.1 := by simpa [G, gridGraph] using congrArg (fun u : GridVertex m n => u.1.1) hv
          have hsnd : p.2 = v.2 := by simpa [G, gridGraph] using congrArg Prod.snd hv
          right; rw [dif_pos (by omega)]
          simp only [List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq, and_true]
          exact Prod.ext (Fin.ext (by dsimp only; omega)) hsnd
        · intro hmem
          rcases hmem with ((h1 | h2) | h3) | h4
          · split_ifs at h1 <;> simp at h1
          · split_ifs at h2 <;> simp at h2
          · split_ifs at h3 <;> simp at h3
          · split_ifs at h4 with hpos
            · simp only [List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq, and_true] at h4
              rw [h4]
              change (⟨v.1.1 - 1 + 1, by omega⟩, v.2) = v
              exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
            · simp at h4
      · constructor
        · intro hv
          have hfst : p.1.1 = v.1.1 := by simpa [G, gridGraph] using congrArg (fun u : GridVertex m n => u.1.1) hv
          have hsnd : p.2 = v.2 := by simpa [G, gridGraph] using congrArg Prod.snd hv
          left; left; right; rw [dif_pos (by omega)]
          simp only [List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq, and_true]
          exact Prod.ext (Fin.ext hfst) hsnd
        · intro hmem
          rcases hmem with ((h1 | h2) | h3) | h4
          · split_ifs at h1 <;> simp at h1
          · split_ifs at h2 with hlt
            · simp only [List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq, and_true] at h2
              rw [h2]; exact Prod.ext (Fin.ext rfl) rfl
            · simp at h2
          · split_ifs at h3 <;> simp at h3
          · split_ifs at h4 <;> simp at h4
    | inr p =>
      cases b <;> simp only [EmbeddedPiecewiseC1Graph.dartVertex, ↓reduceIte, Bool.false_eq_true, List.mem_append]
      · constructor
        · intro hv
          have hfst : p.1 = v.1 := by simpa [G, gridGraph] using congrArg Prod.fst hv
          have hsnd : p.2.1 + 1 = v.2.1 := by simpa [G, gridGraph] using congrArg (fun u : GridVertex m n => u.2.1) hv
          left; left; left; rw [dif_pos (by omega)]
          simp only [List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq, and_true]
          exact Prod.ext hfst (Fin.ext (by dsimp only; omega))
        · intro hmem
          rcases hmem with ((h1 | h2) | h3) | h4
          · split_ifs at h1 with hpos
            · simp only [List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq, and_true] at h1
              rw [h1]
              change (v.1, ⟨v.2.1 - 1 + 1, by omega⟩) = v
              exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
            · simp at h1
          · split_ifs at h2 <;> simp at h2
          · split_ifs at h3 <;> simp at h3
          · split_ifs at h4 <;> simp at h4
      · constructor
        · intro hv
          have hfst : p.1 = v.1 := by simpa [G, gridGraph] using congrArg Prod.fst hv
          have hsnd : p.2.1 = v.2.1 := by simpa [G, gridGraph] using congrArg (fun u : GridVertex m n => u.2.1) hv
          left; right; rw [dif_pos (by omega)]
          simp only [List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq, and_true]
          exact Prod.ext hfst (Fin.ext hsnd)
        · intro hmem
          rcases hmem with ((h1 | h2) | h3) | h4
          · split_ifs at h1 <;> simp at h1
          · split_ifs at h2 <;> simp at h2
          · split_ifs at h3 with hlt
            · simp only [List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq, and_true] at h3
              rw [h3]; exact Prod.ext rfl (Fin.ext rfl)
            · simp at h3
          · split_ifs at h4 <;> simp at h4

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
