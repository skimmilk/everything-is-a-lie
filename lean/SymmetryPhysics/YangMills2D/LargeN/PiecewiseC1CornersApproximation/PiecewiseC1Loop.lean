/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.C1ClosedCurve
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1Arcs

/-!
# Generic Piecewise-`C¹` Closed Loops with Corners

Defines `GenericPiecewiseC1Loop`, a closed piecewise-`C¹` loop in `ℝ²` formed by finitely many
regular `C¹` pieces `γ_0, …, γ_{m-1} : [0, 1] → ℝ²` (`m ≥ 1`) under explicit general-position
hypotheses:

1. **Continuous closure and nonvanishing one-sided velocities:** `γ_k(1) = γ_{k+1}(0)` at the `m`
   corner vertices `v_k := γ_k(0)`, and `γ_k'(t) ≠ 0` on all of `[0, 1]` (including both endpoints
   `0` and `1`).
2. **Cusps explicitly excluded:** at every corner `v_k`, the outgoing tangent `v_out := γ_k'(0)`
   and backward incoming tangent `v_in := -γ_{k-1}'(1)` are not positively collinear
   (`cross2 v_out v_in = 0 → dot2 v_out v_in < 0`, equivalently `unitTangent v_out ≠ unitTangent v_in`,
   i.e., corner angle `θ_k ∈ (0, 2π)`). Smooth `π`-angle joints satisfy `dot2 < 0` and are allowed.
3. **No corners on crossings & finitely many transverse double crossings:** every self-intersection
   lies strictly in the open interior `(0, 1)` of its `C¹` piece(s) (never at a corner vertex), is
   transverse (`cross2 (γ'_{k₁}(t₁)) (γ'_{k₂}(t₂)) ≠ 0`), and has multiplicity `2` (no triple points
   and no overlapping segments).

Proves structural consequences (distinct corners, no corner on interior, no triple points), uniform
positive speed bounds `0 < v_min ≤ ‖γ_k'(t)‖ ≤ v_max`, simultaneous uniform continuity of `γ_k'`,
Mean Value Theorem chord-linearization, Lipschitz bounds, and `curvedSignedArea`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

/-! ### 1. Generic Piecewise-`C¹` Closed Loops with Corners -/

/-- A generic closed piecewise-`C¹` loop in `ℝ²` with `m ≥ 1` regular `C¹` pieces closing
continuously at `m` non-cusp corners, with finitely many transverse double crossings lying strictly
in piece interiors (never at a corner, no triple points, no overlapping segments). -/
structure GenericPiecewiseC1Loop where
  numPieces : ℕ
  numPieces_pos : 0 < numPieces
  piecePos : Fin numPieces → ℝ → ℝ × ℝ
  pieceVel : Fin numPieces → ℝ → ℝ × ℝ
  piece_hasDeriv : ∀ (k : Fin numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    HasDerivAt (fun s => (piecePos k s).1) (pieceVel k t).1 t ∧
    HasDerivAt (fun s => (piecePos k s).2) (pieceVel k t).2 t
  piece_contVel : ∀ k : Fin numPieces, ContinuousOn (pieceVel k) (Set.Icc (0 : ℝ) 1)
  piece_vel_ne_zero : ∀ (k : Fin numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    pieceVel k t ≠ (0, 0)
  /-- Continuous closure at each corner vertex `v_k := piecePos k 0`. -/
  piece_join : ∀ k : Fin numPieces,
    piecePos k 1 = piecePos (finNext numPieces_pos k) 0
  /-- Explicit cusp exclusion at every corner `v_k`: outgoing velocity `γ_k'(0)` and backward
  incoming velocity `-γ_{k-1}'(1)` are not positively collinear (`θ_k ∈ (0, 2π)`). Smooth
  `π`-angle joints satisfy `dot2 < 0` and are allowed. -/
  no_cusp : ∀ k : Fin numPieces,
    let v_out := pieceVel k 0
    let v_in := (-((pieceVel (finPrev numPieces_pos k) 1).1),
                 -((pieceVel (finPrev numPieces_pos k) 1).2))
    cross2 v_out v_in = 0 → dot2 v_out v_in < 0
  /-- Finite list of transverse double crossings `((k₁, t₁), (k₂, t₂))` strictly in piece
  interiors (`t₁, t₂ ∈ (0, 1)`), ordered by `(k₁ : ℝ) + t₁ < (k₂ : ℝ) + t₂`. -/
  crossings : List ((Fin numPieces × ℝ) × (Fin numPieces × ℝ))
  crossings_spec : ∀ c ∈ crossings,
    0 < c.1.2 ∧ c.1.2 < 1 ∧ 0 < c.2.2 ∧ c.2.2 < 1 ∧
    (c.1.1.1 : ℝ) + c.1.2 < (c.2.1.1 : ℝ) + c.2.2 ∧
    piecePos c.1.1 c.1.2 = piecePos c.2.1 c.2.2 ∧
    cross2 (pieceVel c.1.1 c.1.2) (pieceVel c.2.1 c.2.2) ≠ 0
  /-- All `2 * crossings.length` crossing parameters are pairwise distinct (no triple points). -/
  crossingParams_nodup : (crossings.flatMap fun c => [c.1, c.2]).Nodup
  /-- Completeness: every self-intersection on `Fin numPieces × [0, 1)` is listed in `crossings`
  (implies no corner lies on a crossing, distinct corners have distinct positions, and no
  overlapping segments exist). -/
  selfIntersections_complete : ∀ {k₁ k₂ : Fin numPieces} {t₁ t₂ : ℝ},
    0 ≤ t₁ → t₁ < 1 → 0 ≤ t₂ → t₂ < 1 →
    (k₁.1 : ℝ) + t₁ < (k₂.1 : ℝ) + t₂ →
    piecePos k₁ t₁ = piecePos k₂ t₂ →
    ((k₁, t₁), (k₂, t₂)) ∈ crossings

/-! ### 2. Non-Cusp Equivalence and Structural Consequences -/

lemma no_cusp_iff_unitTangent_ne {u v : ℝ × ℝ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) :
    (cross2 u v = 0 → dot2 u v < 0) ↔ unitTangent u ≠ unitTangent v := by
  have hu_pos : 0 < normSq2 u := (normSq2_pos_iff u).mpr hu
  have hv_pos : 0 < normSq2 v := (normSq2_pos_iff v).mpr hv
  have hnu : 0 < ‖vecToComplex u‖ := norm_pos_iff.mpr fun h0 =>
    hu (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
      (by simpa [vecToComplex] using congrArg Complex.im h0))
  have hnv : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr fun h0 =>
    hv (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
      (by simpa [vecToComplex] using congrArg Complex.im h0))
  constructor
  · intro hnc heq
    have h1 : u.1 / ‖vecToComplex u‖ = v.1 / ‖vecToComplex v‖ := congrArg Prod.fst heq
    have h2 : u.2 / ‖vecToComplex u‖ = v.2 / ‖vecToComplex v‖ := congrArg Prod.snd heq
    have hcr : cross2 u v = 0 := by
      unfold cross2
      have h1' : u.1 * ‖vecToComplex v‖ = v.1 * ‖vecToComplex u‖ :=
        (div_eq_div_iff hnu.ne' hnv.ne').mp h1
      have h2' : u.2 * ‖vecToComplex v‖ = v.2 * ‖vecToComplex u‖ :=
        (div_eq_div_iff hnu.ne' hnv.ne').mp h2
      have hm : (u.1 * v.2 - u.2 * v.1) * ‖vecToComplex v‖ = 0 := by
        calc (u.1 * v.2 - u.2 * v.1) * ‖vecToComplex v‖
            = (u.1 * ‖vecToComplex v‖) * v.2 - (u.2 * ‖vecToComplex v‖) * v.1 := by ring
          _ = (v.1 * ‖vecToComplex u‖) * v.2 - (v.2 * ‖vecToComplex u‖) * v.1 := by rw [h1', h2']
          _ = 0 := by ring
      exact (mul_eq_zero.mp hm).resolve_right hnv.ne'
    have hdot_neg : dot2 u v < 0 := hnc hcr
    have hdot_pos : 0 < dot2 u v * ‖vecToComplex v‖ := by
      have h1' : u.1 * ‖vecToComplex v‖ = v.1 * ‖vecToComplex u‖ :=
        (div_eq_div_iff hnu.ne' hnv.ne').mp h1
      have h2' : u.2 * ‖vecToComplex v‖ = v.2 * ‖vecToComplex u‖ :=
        (div_eq_div_iff hnu.ne' hnv.ne').mp h2
      have heq' : dot2 u v * ‖vecToComplex v‖ = normSq2 v * ‖vecToComplex u‖ := by
        unfold dot2 normSq2
        calc (u.1 * v.1 + u.2 * v.2) * ‖vecToComplex v‖
            = (u.1 * ‖vecToComplex v‖) * v.1 + (u.2 * ‖vecToComplex v‖) * v.2 := by ring
          _ = (v.1 * ‖vecToComplex u‖) * v.1 + (v.2 * ‖vecToComplex u‖) * v.2 := by rw [h1', h2']
          _ = (v.1 ^ 2 + v.2 ^ 2) * ‖vecToComplex u‖ := by ring
      rw [heq']; exact mul_pos hv_pos hnu
    nlinarith only [hdot_neg, hdot_pos, hnv]
  · intro hne hcr
    have hlag : (dot2 u v) ^ 2 = normSq2 u * normSq2 v := by
      unfold dot2 normSq2; unfold cross2 at hcr; nlinarith only [hcr]
    have hdot_ne : dot2 u v ≠ 0 := fun h0 => by
      rw [h0] at hlag; nlinarith only [hlag, hu_pos, hv_pos]
    rcases lt_or_gt_of_ne hdot_ne with hlt | hgt
    · exact hlt
    · exfalso; apply hne
      have hsq_u : ‖vecToComplex u‖ ^ 2 = normSq2 u := by
        rw [Complex.sq_norm]; simp [Complex.normSq_apply, vecToComplex, normSq2, sq]
      have hsq_v : ‖vecToComplex v‖ ^ 2 = normSq2 v := by
        rw [Complex.sq_norm]; simp [Complex.normSq_apply, vecToComplex, normSq2, sq]
      have hdot_eq : dot2 u v = ‖vecToComplex u‖ * ‖vecToComplex v‖ := by
        have hsq : (dot2 u v) ^ 2 = (‖vecToComplex u‖ * ‖vecToComplex v‖) ^ 2 := by
          rw [hlag, mul_pow, hsq_u, hsq_v]
        nlinarith only [hsq, hgt, mul_pos hnu hnv]
      have hdiff : normSq2 (sub2 (unitTangent u) (unitTangent v)) = 0 := by
        unfold normSq2 sub2 unitTangent
        have h1 : (u.1 / ‖vecToComplex u‖ - v.1 / ‖vecToComplex v‖) ^ 2 +
            (u.2 / ‖vecToComplex u‖ - v.2 / ‖vecToComplex v‖) ^ 2 =
            normSq2 u / ‖vecToComplex u‖ ^ 2 + normSq2 v / ‖vecToComplex v‖ ^ 2 -
              2 * dot2 u v / (‖vecToComplex u‖ * ‖vecToComplex v‖) := by
          unfold normSq2 dot2; field_simp [hnu.ne', hnv.ne']; ring
        rw [h1, ← hsq_u, ← hsq_v, hdot_eq]
        field_simp [hnu.ne', hnv.ne']; ring
      have h0 : sub2 (unitTangent u) (unitTangent v) = (0, 0) := by
        by_contra hne0
        have := (normSq2_pos_iff _).mpr hne0; linarith only [this, hdiff]
      exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0)) (sub_eq_zero.mp (congrArg Prod.snd h0))

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-- Corner vertex `v_k = γ_k(0)`. -/
def corner (k : Fin γ.numPieces) : ℝ × ℝ := γ.piecePos k 0

/-- Outgoing velocity `γ_k'(0)` at corner `k`. -/
def cornerOutVel (k : Fin γ.numPieces) : ℝ × ℝ := γ.pieceVel k 0

/-- Backward incoming velocity `-γ_{k-1}'(1)` at corner `k`. -/
def cornerInVel (k : Fin γ.numPieces) : ℝ × ℝ :=
  let v := γ.pieceVel (finPrev γ.numPieces_pos k) 1
  (-v.1, -v.2)

lemma cornerOutVel_ne_zero (k : Fin γ.numPieces) : γ.cornerOutVel k ≠ (0, 0) :=
  γ.piece_vel_ne_zero k 0 ⟨le_rfl, zero_le_one⟩

lemma cornerInVel_ne_zero (k : Fin γ.numPieces) : γ.cornerInVel k ≠ (0, 0) := by
  intro h
  apply γ.piece_vel_ne_zero (finPrev γ.numPieces_pos k) 1 ⟨zero_le_one, le_rfl⟩
  exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h))

lemma corner_unitTangent_ne (k : Fin γ.numPieces) :
    unitTangent (γ.cornerOutVel k) ≠ unitTangent (γ.cornerInVel k) :=
  (no_cusp_iff_unitTangent_ne (γ.cornerOutVel_ne_zero k) (γ.cornerInVel_ne_zero k)).mp (γ.no_cusp k)

/-- Global parameter `(k : ℝ) + t ∈ [0, m)` for `(k, t) : Fin γ.numPieces × ℝ`. -/
def globalParam (p : Fin γ.numPieces × ℝ) : ℝ := (p.1.1 : ℝ) + p.2

/-- List of all `2 * crossings.length` crossing parameters `(k, t)`. -/
def crossingParams : List (Fin γ.numPieces × ℝ) :=
  γ.crossings.flatMap fun c => [c.1, c.2]

lemma mem_crossingParams_iff (p : Fin γ.numPieces × ℝ) :
    p ∈ γ.crossingParams ↔ ∃ c ∈ γ.crossings, p = c.1 ∨ p = c.2 := by
  simp [crossingParams]

lemma crossingParams_mem_Ioo {p : Fin γ.numPieces × ℝ} (hp : p ∈ γ.crossingParams) :
    0 < p.2 ∧ p.2 < 1 := by
  rcases (γ.mem_crossingParams_iff p).mp hp with ⟨c, hc, rfl | rfl⟩
  · have h := γ.crossings_spec c hc; exact ⟨h.1, h.2.1⟩
  · have h := γ.crossings_spec c hc; exact ⟨h.2.2.1, h.2.2.2.1⟩

lemma crossings_fst_nodup : (γ.crossings.map Prod.fst).Nodup := by
  have hsub : ∀ l : List ((Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)),
      List.Sublist (l.map Prod.fst) (l.flatMap fun d => [d.1, d.2]) := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons d.1 (List.Sublist.cons d.2 ih)
  exact γ.crossingParams_nodup.sublist (hsub γ.crossings)

lemma crossings_snd_nodup : (γ.crossings.map Prod.snd).Nodup := by
  have hsub : ∀ l : List ((Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)),
      List.Sublist (l.map Prod.snd) (l.flatMap fun d => [d.1, d.2]) := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      exact List.Sublist.cons d.1 (List.Sublist.cons_cons d.2 ih)
  exact γ.crossingParams_nodup.sublist (hsub γ.crossings)

lemma crossings_nodup : γ.crossings.Nodup := γ.crossings_fst_nodup.of_map Prod.fst

lemma crossings_fst_inj {a b} (ha : a ∈ γ.crossings) (hb : b ∈ γ.crossings) (h : a.1 = b.1) :
    a = b :=
  (List.nodup_map_iff_inj_on γ.crossings_nodup).mp γ.crossings_fst_nodup a ha b hb h

lemma crossings_snd_inj {a b} (ha : a ∈ γ.crossings) (hb : b ∈ γ.crossings) (h : a.2 = b.2) :
    a = b :=
  (List.nodup_map_iff_inj_on γ.crossings_nodup).mp γ.crossings_snd_nodup a ha b hb h

lemma crossings_fst_ne_snd {a b} (ha : a ∈ γ.crossings) (hb : b ∈ γ.crossings) : a.1 ≠ b.2 := by
  have hgen : ∀ l : List ((Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)),
      (l.flatMap fun d => [d.1, d.2]).Nodup → ∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.2 := by
    intro l; induction l with
    | nil => intro _ x hx; cases hx
    | cons d ds ih =>
      intro hnd x hx y hy heq
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact hnd.1.1 heq
      · exact (hnd.1.2 y hy').2.1 heq
      · exact (hnd.2.1 x hx').1 heq.symm
      · exact ih hnd.2.2 x hx' y hy' heq
  exact hgen γ.crossings γ.crossingParams_nodup a ha b hb

lemma crossingParams_length : γ.crossingParams.length = 2 * γ.crossings.length := by
  have hgen : ∀ l : List ((Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)),
      (l.flatMap fun c => [c.1, c.2]).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons c cs ih => simp [List.flatMap_cons, ih]; omega
  exact hgen γ.crossings

lemma globalParam_injOn_Ico {p q : Fin γ.numPieces × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) (hq : q.2 ∈ Set.Ico (0 : ℝ) 1)
    (heq : γ.globalParam p = γ.globalParam q) : p = q := by
  unfold globalParam at heq
  have hk : p.1.1 = q.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast hlt
      linarith only [hp.2, hq.1, heq, this]
    · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast hgt
      linarith only [hq.2, hp.1, heq, this]
  have hk' : p.1 = q.1 := Fin.ext hk
  have ht : p.2 = q.2 := by rw [hk] at heq; linarith only [heq]
  exact Prod.ext hk' ht

/-- **Proved consequence:** all `m` corner vertices `v_k = γ_k(0)` are pairwise distinct. -/
theorem corner_injective : Function.Injective γ.corner := by
  intro k₁ k₂ heq
  by_contra hne
  have hk_ne : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hc := γ.selfIntersections_complete (le_refl 0) zero_lt_one (le_refl 0) zero_lt_one
      (by have : (k₁.1 : ℝ) < (k₂.1 : ℝ) := Nat.cast_lt.mpr hlt; linarith) heq
    linarith only [(γ.crossings_spec _ hc).1]
  · have hc := γ.selfIntersections_complete (le_refl 0) zero_lt_one (le_refl 0) zero_lt_one
      (by have : (k₂.1 : ℝ) < (k₁.1 : ℝ) := Nat.cast_lt.mpr hgt; linarith) heq.symm
    linarith only [(γ.crossings_spec _ hc).1]

/-- **Proved consequence:** no corner vertex equals any interior point `γ_k(t)` (`t ∈ (0, 1)`). -/
theorem corner_ne_interior (k₁ k₂ : Fin γ.numPieces) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    γ.corner k₁ ≠ γ.piecePos k₂ t := by
  intro heq
  have hne : γ.globalParam (k₁, 0) ≠ γ.globalParam (k₂, t) := fun h => by
    have := γ.globalParam_injOn_Ico ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ h
    linarith only [congrArg Prod.snd this, ht.1]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := γ.selfIntersections_complete (le_refl 0) zero_lt_one ht.1.le ht.2 hlt heq
    linarith only [(γ.crossings_spec _ hc).1]
  · have hc := γ.selfIntersections_complete ht.1.le ht.2 (le_refl 0) zero_lt_one hgt heq.symm
    linarith only [(γ.crossings_spec _ hc).2.2.1]

/-- **Proved consequence:** no triple self-intersection point exists. -/
theorem no_triple_point {p₁ p₂ p₃ : Fin γ.numPieces × ℝ}
    (hp₁ : p₁.2 ∈ Set.Ico (0 : ℝ) 1) (hp₂ : p₂.2 ∈ Set.Ico (0 : ℝ) 1)
    (hp₃ : p₃.2 ∈ Set.Ico (0 : ℝ) 1)
    (h12 : γ.globalParam p₁ < γ.globalParam p₂) (h23 : γ.globalParam p₂ < γ.globalParam p₃)
    (heq12 : γ.piecePos p₁.1 p₁.2 = γ.piecePos p₂.1 p₂.2)
    (heq23 : γ.piecePos p₂.1 p₂.2 = γ.piecePos p₃.1 p₃.2) : False := by
  have hc12 : (p₁, p₂) ∈ γ.crossings :=
    γ.selfIntersections_complete hp₁.1 hp₁.2 hp₂.1 hp₂.2 h12 heq12
  have hc13 : (p₁, p₃) ∈ γ.crossings :=
    γ.selfIntersections_complete hp₁.1 hp₁.2 hp₃.1 hp₃.2 (h12.trans h23) (heq12.trans heq23)
  have heq_c : (p₁, p₂) = (p₁, p₃) := γ.crossings_fst_inj hc12 hc13 rfl
  have hp23 : p₂ = p₃ := congrArg Prod.snd heq_c
  rw [hp23] at h23; exact lt_irrefl _ h23

/-! ### 3. Analytic Bounds on `C¹` Pieces and Green's-Theorem Signed Area -/

lemma piece_contPos (k : Fin γ.numPieces) : ContinuousOn (γ.piecePos k) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun s => (γ.piecePos k s).1) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (γ.piece_hasDeriv k t ht).1.continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun s => (γ.piecePos k s).2) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (γ.piece_hasDeriv k t ht).2.continuousAt.continuousWithinAt
  exact h1.prodMk h2

/-- Uniform positive speed bounds `0 < v_min ≤ v_max` across ALL pieces `k` and all `t ∈ [0, 1]`. -/
lemma exists_vel_bounds :
    ∃ v_min v_max : ℝ, 0 < v_min ∧ v_min ≤ v_max ∧
      ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        v_min ^ 2 ≤ normSq2 (γ.pieceVel k t) ∧ normSq2 (γ.pieceVel k t) ≤ v_max ^ 2 := by
  have hpiece : ∀ k : Fin γ.numPieces, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ normSq2 (γ.pieceVel k t) ∧ normSq2 (γ.pieceVel k t) ≤ b := by
    intro k
    have hcont : ContinuousOn (fun t => normSq2 (γ.pieceVel k t)) (Set.Icc (0 : ℝ) 1) := by
      unfold normSq2
      exact ((continuous_fst.comp_continuousOn (γ.piece_contVel k)).pow 2).add
        ((continuous_snd.comp_continuousOn (γ.piece_contVel k)).pow 2)
    have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
    obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
    exact ⟨normSq2 (γ.pieceVel k t_min), normSq2 (γ.pieceVel k t_max),
      (normSq2_pos_iff _).mpr (γ.piece_vel_ne_zero k t_min ht_min),
      hmin ht_max, fun t ht => ⟨hmin ht, hmax ht⟩⟩
  choose a b ha_pos hab hbnd using hpiece
  let k₀ : Fin γ.numPieces := ⟨0, γ.numPieces_pos⟩
  let A_min : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ a
  let B_max : ℝ := Finset.univ.sup' ⟨k₀, Finset.mem_univ k₀⟩ b
  have hA_pos : 0 < A_min := (Finset.lt_inf'_iff _).mpr fun k _ => ha_pos k
  have hA_le_B : A_min ≤ B_max :=
    (Finset.inf'_le a (Finset.mem_univ k₀)).trans ((hab k₀).trans (Finset.le_sup' b (Finset.mem_univ k₀)))
  refine ⟨Real.sqrt A_min, Real.sqrt B_max, Real.sqrt_pos.mpr hA_pos, Real.sqrt_le_sqrt hA_le_B,
    fun k t ht => ?_⟩
  rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt (hA_pos.le.trans hA_le_B)]
  exact ⟨(Finset.inf'_le a (Finset.mem_univ k)).trans (hbnd k t ht).1,
    (hbnd k t ht).2.trans (Finset.le_sup' b (Finset.mem_univ k))⟩

/-- Uniform continuity of `pieceVel k` on `[0, 1]` simultaneously across all `k : Fin γ.numPieces`. -/
lemma uniformContinuous_pieceVel {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : Fin γ.numPieces) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → |s - t| ≤ δ →
        |(γ.pieceVel k s).1 - (γ.pieceVel k t).1| < ε ∧
        |(γ.pieceVel k s).2 - (γ.pieceVel k t).2| < ε := by
  have hpiece : ∀ k : Fin γ.numPieces, ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → |s - t| ≤ δ →
        |(γ.pieceVel k s).1 - (γ.pieceVel k t).1| < ε ∧
        |(γ.pieceVel k s).2 - (γ.pieceVel k t).2| < ε := by
    intro k
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (γ.piece_contVel k)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ', hδ', hmod⟩ := huc ε hε
    refine ⟨δ' / 2, by positivity, fun s t hs ht hst => ?_⟩
    have hlt : dist s t < δ' := by rw [Real.dist_eq]; linarith only [hst, hδ']
    have hdist := hmod s hs t ht hlt
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    exact hdist
  choose δ hδ_pos hδ_spec using hpiece
  let k₀ : Fin γ.numPieces := ⟨0, γ.numPieces_pos⟩
  let δ₀ : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ δ
  refine ⟨δ₀, (Finset.lt_inf'_iff _).mpr fun k _ => hδ_pos k, fun k s t hs ht hst =>
    hδ_spec k s t hs ht (hst.trans (Finset.inf'_le δ (Finset.mem_univ k)))⟩

/-- Mean Value Theorem chord-linearization bound along a single `C¹` piece `k` on `[a, b] ⊆ [0, 1]`. -/
lemma piece_chord_approx (k : Fin γ.numPieces) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) {v : ℝ × ℝ} {ε : ℝ}
    (hvar : ∀ s ∈ Set.Icc a b,
      |(γ.pieceVel k s).1 - v.1| ≤ ε ∧ |(γ.pieceVel k s).2 - v.2| ≤ ε) :
    |((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * v.1| ≤ (b - a) * ε ∧
    |((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * v.2| ≤ (b - a) * ε := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
  have hcomp : ∀ (f f' : ℝ → ℝ) (v₀ : ℝ),
      (∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) →
      (∀ s ∈ Set.Icc a b, |f' s - v₀| ≤ ε) →
      |(f b - f a) - (b - a) * v₀| ≤ (b - a) * ε := by
    intro f f' v₀ hd hv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let g : ℝ → ℝ := fun s => f s - s * v₀
      have hgd_all : ∀ s ∈ Set.Icc a b, HasDerivAt g (f' s - v₀) s := fun s hs => by
        have hlin : HasDerivAt (fun x : ℝ => x * v₀) (1 * v₀) s :=
          (hasDerivAt_id s).mul_const v₀
        exact ((hd s hs).sub hlin).congr_deriv (by ring)
      have hgc : ContinuousOn g (Set.Icc a b) := fun s hs =>
        (hgd_all s hs).continuousAt.continuousWithinAt
      have hgd : ∀ s ∈ Set.Ioo a b, HasDerivAt g (f' s - v₀) s := fun s hs =>
        hgd_all s ⟨hs.1.le, hs.2.le⟩
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g (fun s => f' s - v₀) hlt hgc hgd
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hrew : (f b - f a) - (b - a) * v₀ = (b - a) * (f' c - v₀) := by
        have hmul : g b - g a = (b - a) * (f' c - v₀) := by
          rw [hce, mul_div_cancel₀ _ hba.ne']
        dsimp only [g] at hmul; linarith only [hmul]
      rw [hrew, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_left (hv c ⟨hc.1.le, hc.2.le⟩) hba.le
  exact ⟨hcomp (fun s => (γ.piecePos k s).1) (fun s => (γ.pieceVel k s).1) v.1
      (fun t ht => (γ.piece_hasDeriv k t (hsub ht)).1) (fun s hs => (hvar s hs).1),
    hcomp (fun s => (γ.piecePos k s).2) (fun s => (γ.pieceVel k s).2) v.2
      (fun t ht => (γ.piece_hasDeriv k t (hsub ht)).2) (fun s hs => (hvar s hs).2)⟩

/-- Coordinatewise Lipschitz bound along piece `k`: `dist (piecePos k s) (piecePos k t) ≤ v_max * |s - t|`. -/
lemma piece_dist_le (k : Fin γ.numPieces) {v_max : ℝ} (hv_max : 0 ≤ v_max)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, normSq2 (γ.pieceVel k t) ≤ v_max ^ 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ.piecePos k s) (γ.piecePos k t) ≤ v_max * |s - t| := by
  have hordered : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      dist (γ.piecePos k a) (γ.piecePos k b) ≤ v_max * (b - a) := by
    intro a b ha hb hab
    have hch := γ.piece_chord_approx k ha hb hab (v := (0, 0)) (ε := v_max) fun τ hτ => by
      have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2 hτ
      simpa using ⟨abs_fst_le_of_normSq2_le hv_max (hbnd τ hτ01),
        abs_snd_le_of_normSq2_le hv_max (hbnd τ hτ01)⟩
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm (γ.piecePos k a).1,
      abs_sub_comm (γ.piecePos k a).2]
    simpa [mul_comm] using hch
  rcases le_total s t with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hordered s t hs ht hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hordered t s ht hs hle

/-- Total Green's-theorem signed area enclosed by `γ`. -/
def curvedSignedArea : ℝ :=
  ∑ k : Fin γ.numPieces,
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, cross2 (γ.piecePos k t) (γ.pieceVel k t)

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
