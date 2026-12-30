/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1PlaneGraph

/-!
# Boundary Line-Integral Face Areas, Invariance, and Face-Sum Cancellation

Defines the exact boundary line integral `(1 / 2) ∮ (x dy - y dx)` on regular `C¹` arcs, oriented
piecewise-`C¹` cycles, and face boundaries of an `EmbeddedPiecewiseC1Graph`:

1. **Arc-Level Line Integrals (`arcGreenIntegral`):**
   - Orientation-preserving `C¹` reparametrization invariance (`arcGreenIntegral_reparam`);
   - Orientation reversal negates the integral (`arcGreenIntegral_reverse`);
   - Exact `SO(2)` rotation invariance (`arcGreenIntegral_rotate`) and translation endpoint
     formula (`arcGreenIntegral_translate`).
2. **Closed Piecewise-`C¹` Cycles (`IsClosedCycle`, `signedArea`):**
   proves reparametrization invariance, reversal negation, and full Euclidean `ISO⁺(2)`
   (rotation and translation) invariance of the boundary line integral `signedArea`.
3. **Face-Boundary Line Integrals (`faceSignedArea`) and Exact Cancellation:**
   proves `faceSignedArea (permOrbitMk G.φ d) = G.signedArea (permOrbitList G.φ d)`, exact
   face-sum cancellation `∑ f : G.Face, G.faceSignedArea f = 0`, bounded-face sum identity
   `∑_{f ≠ outerFace} G.faceSignedArea f = -G.faceSignedArea outerFace`, and invariance of every
   face line integral under `reparam`, `translate`, and `rotate`.
   Equality of `faceSignedArea f` with the 2D Lebesgue measure `MeasureTheory.volume Ω` of the
   enclosed open face region `Ω` is not assumed here; it is proved explicitly via `FaceEnclosure`
   on every bounded face of each concrete witness curve.
4. **Planar Piecewise-`C¹` Maps (`PlanarPiecewiseC1Map V E`):**
   packages an `EmbeddedPiecewiseC1Graph` together with three explicit structural hypotheses —
   Euler's sphere formula `|V| - |E| + |F| = 2`, a distinguished `outerFace`, and positivity of the
   boundary line-integral area on every bounded face (`f ≠ outerFace`) — which are proved
   individually for each concrete witness curve and are preserved under `reparam`, `translate`, and
   `rotate`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation

noncomputable section

/-! ### 1. Arc-Level Green's-Theorem Line Integrals and Symmetries -/

/-- Green's-theorem line integral `(1 / 2) ∫₀¹ (x(t) y'(t) - y(t) x'(t)) dt` of a `PiecewiseC1Arc`. -/
def arcGreenIntegral (a : PiecewiseC1Arc) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    ((a.pos t).1 * (a.vel t).2 - (a.pos t).2 * (a.vel t).1)

/-- **Orientation-preserving `C¹` reparametrization invariance** of `arcGreenIntegral`. -/
theorem arcGreenIntegral_reparam (a : PiecewiseC1Arc) (ψ : C1Reparam) :
    arcGreenIntegral (a.reparam ψ) = arcGreenIntegral a := by
  unfold arcGreenIntegral
  congr 1
  let f : ℝ → ℝ := fun u => (a.pos u).1 * (a.vel u).2 - (a.pos u).2 * (a.vel u).1
  have hrew : (fun t : ℝ => ((a.reparam ψ).pos t).1 * ((a.reparam ψ).vel t).2 -
      ((a.reparam ψ).pos t).2 * ((a.reparam ψ).vel t).1) = fun t => f (ψ.toFun t) * ψ.derivFun t :=
    funext fun t => by simp only [PiecewiseC1Arc.reparam, f]; ring
  rw [hrew]
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    (a.cont_x.mul a.cont_vel_y).sub (a.cont_y.mul a.cont_vel_x)
  have hsub : ψ.toFun '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ψ.mapsTo_Icc ht
  have hchg := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
    (f := ψ.toFun) (f' := ψ.derivFun) (g := f)
    (fun t ht => ψ.hasDeriv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (by rw [Set.uIcc_of_le zero_le_one]; exact ψ.cont_deriv)
    (hf_cont.mono hsub)
  simpa [ψ.map_zero, ψ.map_one] using hchg

/-- **Orientation reversal negates `arcGreenIntegral`.** -/
theorem arcGreenIntegral_reverse (a : PiecewiseC1Arc) :
    arcGreenIntegral a.reverse = -arcGreenIntegral a := by
  unfold arcGreenIntegral
  let f : ℝ → ℝ := fun u => (a.pos u).1 * (a.vel u).2 - (a.pos u).2 * (a.vel u).1
  have hrew : (fun t : ℝ => (a.reverse.pos t).1 * (a.reverse.vel t).2 -
      (a.reverse.pos t).2 * (a.reverse.vel t).1) = fun t => -f (1 - t) :=
    funext fun t => by simp only [PiecewiseC1Arc.reverse, f]; ring
  rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left f (1 : ℝ)]
  simp only [sub_self, sub_zero]
  ring

/-- **Exact `SO(2)` rotation invariance** of `arcGreenIntegral`. -/
theorem arcGreenIntegral_rotate (θ : ℝ) (a : PiecewiseC1Arc) :
    arcGreenIntegral (a.rotate θ) = arcGreenIntegral a := by
  unfold arcGreenIntegral
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ((a.pos t).1 * Real.cos θ - (a.pos t).2 * Real.sin θ) *
      ((a.vel t).1 * Real.sin θ + (a.vel t).2 * Real.cos θ) -
    ((a.pos t).1 * Real.sin θ + (a.pos t).2 * Real.cos θ) *
      ((a.vel t).1 * Real.cos θ - (a.vel t).2 * Real.sin θ) = _
  linear_combination ((a.pos t).1 * (a.vel t).2 - (a.pos t).2 * (a.vel t).1) *
    Real.sin_sq_add_cos_sq θ

/-- Exact translation formula for a single arc (boundary terms telescope on closed cycles). -/
lemma arcGreenIntegral_translate (v : ℝ × ℝ) (a : PiecewiseC1Arc) :
    arcGreenIntegral (a.translate v) = arcGreenIntegral a +
      (1 / 2 : ℝ) * (v.1 * ((a.pos 1).2 - (a.pos 0).2) - v.2 * ((a.pos 1).1 - (a.pos 0).1)) := by
  unfold arcGreenIntegral
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hint :
      ∫ t in (0 : ℝ)..1,
        (((a.pos t).1 + v.1) * (a.vel t).2 - ((a.pos t).2 + v.2) * (a.vel t).1) =
      (∫ t in (0 : ℝ)..1, ((a.pos t).1 * (a.vel t).2 - (a.pos t).2 * (a.vel t).1)) +
      (v.1 * ((a.pos 1).2 - (a.pos 0).2) - v.2 * ((a.pos 1).1 - (a.pos 0).1)) := by
    rw [← a.integral_vel_y h0 h1, ← a.integral_vel_x h0 h1,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((a.intervalIntegrable_vel_y h0 h1).const_mul _)
        ((a.intervalIntegrable_vel_x h0 h1).const_mul _),
      ← intervalIntegral.integral_add
        (a.intervalIntegrable_green h0 h1)
        (((a.intervalIntegrable_vel_y h0 h1).const_mul _).sub
          ((a.intervalIntegrable_vel_x h0 h1).const_mul _))]
    refine intervalIntegral.integral_congr fun t _ => by ring
  change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      (((a.pos t).1 + v.1) * (a.vel t).2 - ((a.pos t).2 + v.2) * (a.vel t).1) = _
  rw [hint]; ring

/-! ### 2. Oriented Piecewise-`C¹` Cycles and Signed Area Invariance -/

namespace EmbeddedPiecewiseC1Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : EmbeddedPiecewiseC1Graph V E)

/-- Oriented `C¹` arc traversed by dart `d = (e, dir)`. -/
def dartArc (d : E × Bool) : PiecewiseC1Arc :=
  if d.2 then G.arc d.1 else (G.arc d.1).reverse

/-- Green's-theorem line integral along dart `d`. -/
def dartGreenIntegral (d : E × Bool) : ℝ :=
  arcGreenIntegral (G.dartArc d)

lemma dartArc_pos_zero (d : E × Bool) : (G.dartArc d).pos 0 = G.vertexPos (G.dartVertex d) := by
  rcases d with ⟨e, b⟩
  cases b
  · simp [dartArc, PiecewiseC1Arc.reverse, dartVertex, G.arc_tgt]
  · simp [dartArc, dartVertex, G.arc_src]

lemma dartArc_pos_one (d : E × Bool) :
    (G.dartArc d).pos 1 = G.vertexPos (G.dartVertex (G.α d)) := by
  rcases d with ⟨e, b⟩
  cases b
  · simp [dartArc, PiecewiseC1Arc.reverse, dartVertex, G.arc_src]
  · simp [dartArc, dartVertex, G.arc_tgt]

lemma dartGreenIntegral_α (d : E × Bool) : G.dartGreenIntegral (G.α d) = -G.dartGreenIntegral d := by
  rcases d with ⟨e, b⟩
  cases b
  · simp [dartGreenIntegral, dartArc, arcGreenIntegral_reverse]
  · simp [dartGreenIntegral, dartArc, arcGreenIntegral_reverse]

lemma dartGreenIntegral_reparam (ψ : E → C1Reparam) (d : E × Bool) :
    (G.reparam ψ).dartGreenIntegral d = G.dartGreenIntegral d := by
  rcases d with ⟨e, b⟩
  cases b
  · simp [dartGreenIntegral, dartArc, reparam, arcGreenIntegral_reverse, arcGreenIntegral_reparam]
  · simp [dartGreenIntegral, dartArc, reparam, arcGreenIntegral_reparam]

lemma dartGreenIntegral_rotate (θ : ℝ) (d : E × Bool) :
    (G.rotate θ).dartGreenIntegral d = G.dartGreenIntegral d := by
  rcases d with ⟨e, b⟩
  cases b
  · simp [dartGreenIntegral, dartArc, rotate, arcGreenIntegral_reverse, arcGreenIntegral_rotate]
  · simp [dartGreenIntegral, dartArc, rotate, arcGreenIntegral_rotate]

lemma dartGreenIntegral_translate (v : ℝ × ℝ) (d : E × Bool) :
    (G.translate v).dartGreenIntegral d = G.dartGreenIntegral d +
      (1 / 2 : ℝ) *
        (v.1 * ((G.vertexPos (G.dartVertex (G.α d))).2 - (G.vertexPos (G.dartVertex d)).2) -
         v.2 * ((G.vertexPos (G.dartVertex (G.α d))).1 - (G.vertexPos (G.dartVertex d)).1)) := by
  rcases d with ⟨e, b⟩
  cases b
  · simp only [dartGreenIntegral, dartArc, translate, Bool.false_eq_true, ↓reduceIte,
      arcGreenIntegral_reverse, arcGreenIntegral_translate, G.arc_src, G.arc_tgt, dartVertex,
      α_apply, Bool.not_false]
    ring
  · simp only [dartGreenIntegral, dartArc, translate, ↓reduceIte, arcGreenIntegral_translate,
      G.arc_src, G.arc_tgt, dartVertex, α_apply, Bool.not_true, Bool.false_eq_true]

/-- Green's-theorem signed area of an oriented piecewise-`C¹` walk/cycle `C : List (E × Bool)`. -/
def signedArea (C : List (E × Bool)) : ℝ :=
  (C.map G.dartGreenIntegral).sum

/-- Reverse an oriented dart walk `C`. -/
def cycleInv (C : List (E × Bool)) : List (E × Bool) :=
  (C.map (fun d => (d.1, !d.2))).reverse

/-- Predicate that a dart list `C` is a valid oriented walk from `u` to `v` in `G`. -/
def IsDartWalk : V → V → List (E × Bool) → Prop
  | u, v, [] => u = v
  | u, v, d :: rest => G.dartVertex d = u ∧ IsDartWalk (G.dartVertex (G.α d)) v rest

/-- Predicate that a dart list `C` is a closed oriented cycle based at `v₀`. -/
abbrev IsClosedCycle (v₀ : V) (C : List (E × Bool)) : Prop :=
  G.IsDartWalk v₀ v₀ C

/-- **Orientation-preserving `C¹` reparametrization invariance** of `signedArea`. -/
theorem signedArea_reparam (ψ : E → C1Reparam) (C : List (E × Bool)) :
    (G.reparam ψ).signedArea C = G.signedArea C := by
  unfold signedArea
  congr 1
  exact List.map_congr_left fun d _ => G.dartGreenIntegral_reparam ψ d

/-- **Orientation reversal negates `signedArea`.** -/
theorem signedArea_cycleInv (C : List (E × Bool)) :
    G.signedArea (cycleInv C) = -G.signedArea C := by
  unfold signedArea cycleInv
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  have hfn : (G.dartGreenIntegral ∘ fun d : E × Bool => (d.1, !d.2)) =
      fun d => -G.dartGreenIntegral d := funext fun d => G.dartGreenIntegral_α d
  rw [hfn]
  induction C with
  | nil => simp
  | cons d rest ih => simp [ih]; ring

/-- **Exact `SO(2)` rotation invariance** of `signedArea`. -/
theorem signedArea_rotate (θ : ℝ) (C : List (E × Bool)) :
    (G.rotate θ).signedArea C = G.signedArea C := by
  unfold signedArea
  congr 1
  exact List.map_congr_left fun d _ => G.dartGreenIntegral_rotate θ d

private lemma signedArea_translate_walk (v : ℝ × ℝ) :
    ∀ {u w : V} {C : List (E × Bool)}, G.IsDartWalk u w C →
      (G.translate v).signedArea C = G.signedArea C +
        (1 / 2 : ℝ) * (v.1 * ((G.vertexPos w).2 - (G.vertexPos u).2) -
          v.2 * ((G.vertexPos w).1 - (G.vertexPos u).1))
  | _, _, [], h => by subst h; simp [signedArea]
  | _, _, d :: rest, ⟨hsrc, hrest⟩ => by
    have ih := signedArea_translate_walk v hrest
    simp only [signedArea, List.map_cons, List.sum_cons] at ih ⊢
    rw [G.dartGreenIntegral_translate v d, ih, hsrc]
    ring

/-- **Exact translation invariance** of `signedArea` on every closed piecewise-`C¹` cycle. -/
theorem signedArea_translate (v : ℝ × ℝ) {v₀ : V} {C : List (E × Bool)}
    (hC : G.IsClosedCycle v₀ C) :
    (G.translate v).signedArea C = G.signedArea C := by
  rw [G.signedArea_translate_walk v hC]; ring

/-! ### 3. Face-Boundary Line Integrals and Exact Cancellation -/

open Classical in
/-- Boundary line-integral signed area `(1 / 2) ∮_{∂f} (x dy - y dx)` of a face `f : G.Face`,
defined as the sum of `dartGreenIntegral d` over all darts `d` lying on the `φ`-orbit `f`.
Equality with the 2D Lebesgue measure `MeasureTheory.volume Ω` of the enclosed open face region is
certified separately via `FaceEnclosure` on concrete witness faces. -/
def faceSignedArea (f : G.Face) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d : E × Bool => permOrbitMk G.φ d = f), G.dartGreenIntegral d

lemma isDartWalk_append {u v w : V} {C₁ C₂ : List (E × Bool)}
    (h₁ : G.IsDartWalk u v C₁) (h₂ : G.IsDartWalk v w C₂) :
    G.IsDartWalk u w (C₁ ++ C₂) := by
  induction C₁ generalizing u with
  | nil => simpa [IsDartWalk] using h₁ ▸ h₂
  | cons d rest ih => exact ⟨h₁.1, ih h₁.2⟩

lemma permOrbitList_φ_isClosedCycle (d : E × Bool) :
    G.IsClosedCycle (G.dartVertex d) (permOrbitList G.φ d) := by
  have hpow : ∀ n : ℕ,
      G.IsDartWalk (G.dartVertex d) (G.dartVertex ((G.φ ^ n) d))
        ((List.range n).map fun k => (G.φ ^ k) d) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine G.isDartWalk_append ih ⟨rfl, ?_⟩
      change G.dartVertex (G.α ((G.φ ^ n) d)) = G.dartVertex ((G.φ ^ (n + 1)) d)
      rw [pow_succ', Equiv.Perm.mul_apply, φ, Equiv.Perm.mul_apply, G.dartVertex_σ]
  have h := hpow (permPeriod G.φ d)
  rw [pow_permPeriod] at h
  exact h

/-- The face signed area `G.faceSignedArea (permOrbitMk G.φ d)` coincides with the line-integral
signed area `G.signedArea (permOrbitList G.φ d)` around the cyclic face-boundary walk. -/
theorem faceSignedArea_eq_signedArea_orbitList (d : E × Bool) :
    G.faceSignedArea (permOrbitMk G.φ d) = G.signedArea (permOrbitList G.φ d) := by
  classical
  unfold faceSignedArea signedArea
  have hset : (permOrbitList G.φ d).toFinset =
      Finset.univ.filter (fun d' : E × Bool => permOrbitMk G.φ d' = permOrbitMk G.φ d) := by
    ext d'
    simp [mem_permOrbitList_iff]
  rw [← hset, List.sum_toFinset _ (permOrbitList_nodup G.φ d)]

/-- **Exact Green's-Theorem Face-Sum Cancellation:**
summing the oriented Green's-theorem signed boundary areas over ALL faces of an
`EmbeddedPiecewiseC1Graph` cancels identically to `0` because every edge appears once with each
orientation. -/
theorem sum_faceSignedArea_eq_zero :
    letI : Fintype G.Face := Fintype.ofFinite G.Face
    ∑ f : G.Face, G.faceSignedArea f = 0 := by
  classical
  let : Fintype G.Face := Fintype.ofFinite G.Face
  unfold faceSignedArea
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := permOrbitMk G.φ) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Fintype.sum_bool]
  have hα : G.dartGreenIntegral (e, false) = -G.dartGreenIntegral (e, true) :=
    G.dartGreenIntegral_α (e, true)
  linarith

/-- **Bounded-Face Area Sum Identity:**
for any distinguished `outerFace : G.Face`, the sum of signed areas over all other faces equals
the negated signed area of `outerFace`. -/
theorem sum_boundedFaceSignedArea_eq_neg_outer (outerFace : G.Face) :
    letI : Fintype { f : G.Face // f ≠ outerFace } := Fintype.ofFinite _
    ∑ f : { f : G.Face // f ≠ outerFace }, G.faceSignedArea f.1 = -G.faceSignedArea outerFace := by
  classical
  let : Fintype G.Face := Fintype.ofFinite G.Face
  let : Fintype { f : G.Face // f ≠ outerFace } := Fintype.ofFinite _
  have htot := G.sum_faceSignedArea_eq_zero
  have hsplit : ∑ f : G.Face, G.faceSignedArea f =
      G.faceSignedArea outerFace +
        ∑ f ∈ Finset.univ.erase outerFace, G.faceSignedArea f :=
    (Finset.add_sum_erase Finset.univ G.faceSignedArea (Finset.mem_univ outerFace)).symm
  have hsub : ∑ f : { f : G.Face // f ≠ outerFace }, G.faceSignedArea f.1 =
      ∑ f ∈ Finset.univ.erase outerFace, G.faceSignedArea f := by
    rw [Finset.sum_subtype (Finset.univ.erase outerFace) (p := fun f => f ≠ outerFace)
      (fun x => by simp)]
  linarith

lemma faceSignedArea_reparam (ψ : E → C1Reparam) (d : E × Bool) :
    (G.reparam ψ).faceSignedArea (permOrbitMk (G.reparam ψ).φ d) =
      G.faceSignedArea (permOrbitMk G.φ d) := by
  rw [(G.reparam ψ).faceSignedArea_eq_signedArea_orbitList d,
    G.faceSignedArea_eq_signedArea_orbitList d, G.φ_reparam ψ, G.signedArea_reparam ψ]

lemma faceSignedArea_rotate (θ : ℝ) (d : E × Bool) :
    (G.rotate θ).faceSignedArea (permOrbitMk (G.rotate θ).φ d) =
      G.faceSignedArea (permOrbitMk G.φ d) := by
  rw [(G.rotate θ).faceSignedArea_eq_signedArea_orbitList d,
    G.faceSignedArea_eq_signedArea_orbitList d, G.φ_rotate θ, G.signedArea_rotate θ]

lemma faceSignedArea_translate (v : ℝ × ℝ) (d : E × Bool) :
    (G.translate v).faceSignedArea (permOrbitMk (G.translate v).φ d) =
      G.faceSignedArea (permOrbitMk G.φ d) := by
  rw [(G.translate v).faceSignedArea_eq_signedArea_orbitList d,
    G.faceSignedArea_eq_signedArea_orbitList d, G.φ_translate v]
  exact G.signedArea_translate v (G.permOrbitList_φ_isClosedCycle d)

end EmbeddedPiecewiseC1Graph

/-! ### 4. Planar Piecewise-`C¹` Maps with Positive Bounded Face Areas -/

/-- An `EmbeddedPiecewiseC1Graph V E` equipped with three explicit structural hypotheses:
Euler's sphere formula `|V| - |E| + |F| = 2`, a distinguished `outerFace`, and strict positivity
of the boundary line-integral area `faceSignedArea f` on every bounded face (`f ≠ outerFace`).
For concrete immersed curves, these three conditions are proved directly from the curve
parametrization (together with `FaceEnclosure` Lebesgue-measure certificates for the bounded
faces). -/
structure PlanarPiecewiseC1Map (V E : Type) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] extends EmbeddedPiecewiseC1Graph V E where
  euler_planar : (Fintype.card V : ℤ) - (Fintype.card E : ℤ) +
    (Nat.card toEmbeddedPiecewiseC1Graph.Face : ℤ) = 2
  outerFace : toEmbeddedPiecewiseC1Graph.Face
  boundedFace_area_pos : ∀ f : toEmbeddedPiecewiseC1Graph.Face,
    f ≠ outerFace → 0 < toEmbeddedPiecewiseC1Graph.faceSignedArea f

namespace PlanarPiecewiseC1Map

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (P : PlanarPiecewiseC1Map V E)

/-- Canonical equivalence between orbit quotients of equal permutations. -/
def permOrbitCast {D : Type*} [Fintype D] {π₁ π₂ : Equiv.Perm D} (h : π₁ = π₂) :
    PermOrbit π₁ ≃ PermOrbit π₂ :=
  Equiv.cast (congrArg PermOrbit h)

lemma permOrbitCast_mk {D : Type*} [Fintype D] {π₁ π₂ : Equiv.Perm D} (h : π₁ = π₂) (d : D) :
    permOrbitCast h (permOrbitMk π₁ d) = permOrbitMk π₂ d := by
  subst h; rfl

/-- Transport `PlanarPiecewiseC1Map` along orientation-preserving `C¹` reparametrizations `ψ`. -/
def reparam (ψ : E → C1Reparam) : PlanarPiecewiseC1Map V E where
  toEmbeddedPiecewiseC1Graph := P.toEmbeddedPiecewiseC1Graph.reparam ψ
  euler_planar := by
    have hφ := P.toEmbeddedPiecewiseC1Graph.φ_reparam ψ
    simpa only [EmbeddedPiecewiseC1Graph.Face, hφ] using P.euler_planar
  outerFace := permOrbitCast (P.toEmbeddedPiecewiseC1Graph.φ_reparam ψ).symm P.outerFace
  boundedFace_area_pos := by
    intro f hf
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective _ f
    have hne : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d ≠ P.outerFace := by
      intro heq
      apply hf
      rw [← permOrbitCast_mk (P.toEmbeddedPiecewiseC1Graph.φ_reparam ψ).symm d, heq]
    rw [P.toEmbeddedPiecewiseC1Graph.faceSignedArea_reparam ψ d]
    exact P.boundedFace_area_pos _ hne

/-- Transport `PlanarPiecewiseC1Map` along a Euclidean translation `a ∈ ℝ²`. -/
def translate (a : ℝ × ℝ) : PlanarPiecewiseC1Map V E where
  toEmbeddedPiecewiseC1Graph := P.toEmbeddedPiecewiseC1Graph.translate a
  euler_planar := P.euler_planar
  outerFace := P.outerFace
  boundedFace_area_pos := fun f hf => by
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective _ f
    have h := P.toEmbeddedPiecewiseC1Graph.faceSignedArea_translate a d
    change 0 < (P.toEmbeddedPiecewiseC1Graph.translate a).faceSignedArea
      (permOrbitMk (P.toEmbeddedPiecewiseC1Graph.translate a).φ d)
    rw [h]
    exact P.boundedFace_area_pos _ hf

/-- Transport `PlanarPiecewiseC1Map` along an `SO(2)` rotation by angle `θ`. -/
def rotate (θ : ℝ) : PlanarPiecewiseC1Map V E where
  toEmbeddedPiecewiseC1Graph := P.toEmbeddedPiecewiseC1Graph.rotate θ
  euler_planar := by
    have hφ := P.toEmbeddedPiecewiseC1Graph.φ_rotate θ
    simpa only [EmbeddedPiecewiseC1Graph.Face, hφ] using P.euler_planar
  outerFace := permOrbitCast (P.toEmbeddedPiecewiseC1Graph.φ_rotate θ).symm P.outerFace
  boundedFace_area_pos := by
    intro f hf
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective _ f
    have hne : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d ≠ P.outerFace := by
      intro heq
      apply hf
      rw [← permOrbitCast_mk (P.toEmbeddedPiecewiseC1Graph.φ_rotate θ).symm d, heq]
    rw [P.toEmbeddedPiecewiseC1Graph.faceSignedArea_rotate θ d]
    exact P.boundedFace_area_pos _ hne

end PlanarPiecewiseC1Map

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
