/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalSidePaths

/-!
# Vertex-Isolating Balls and Empty-Sector Arcs for Planar Straight-Line Graphs

Provides unit-circle chord angle bounds, isolating vertex balls (`exists_vertex_ball`,
`notMem_graphImage_of_vertex_ball`), 4-chord circular sector arcs (`polyPath_sector_arc`), and the
empty CCW angular sector lemma (`empty_sector_of_φ`) around every vertex of a `StraightLineGraph`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)


variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-! ### 1. Unit Circle Vectors, Vertex Balls, and Empty Angular Sectors -/

/-- Unit vector `(cos θ, sin θ) ∈ S¹`. -/
def unitVec (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

lemma unitVec_add_two_pi_mul_int (θ : ℝ) (k : ℤ) :
    unitVec (θ + 2 * Real.pi * k) = unitVec θ := by
  unfold unitVec
  have h1 : θ + 2 * Real.pi * k = θ + k * (2 * Real.pi) := by ring
  rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma unitTangent_eq_unitVec_tangentAngle {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    unitTangent v = unitVec (tangentAngle v) := by
  have hz : vecToComplex v ≠ 0 := vecToComplex_ne_zero hv
  have hn : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr hz
  have h := Complex.norm_mul_cos_add_sin_mul_I (vecToComplex v)
  have hre : ‖vecToComplex v‖ * Real.cos (Complex.arg (vecToComplex v)) = v.1 := by
    have := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      mul_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin, vecToComplex] at this
    exact this
  have him : ‖vecToComplex v‖ * Real.sin (Complex.arg (vecToComplex v)) = v.2 := by
    have := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
      add_zero, zero_add, mul_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin, vecToComplex] at this
    exact this
  unfold unitTangent unitVec tangentAngle
  refine Prod.ext ?_ ?_
  · rw [div_eq_iff hn.ne']; linarith
  · rw [div_eq_iff hn.ne']; linarith

lemma tangentAngle_unitVec_eq_mod (θ : ℝ) :
    ∃ k : ℤ, tangentAngle (unitVec θ) = θ + 2 * Real.pi * k := by
  let k : ℤ := -⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  let ψ := θ + 2 * Real.pi * k
  have hfl1 := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
  have hfl2 := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
  have hmul1 : (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ + Real.pi :=
    (le_div_iff₀ h2pi).mp hfl1
  have hmul2 : θ + Real.pi < ((⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp hfl2
  -- If `ψ = -π`, shift by `+1` so `ψ ∈ (-π, π]`
  by_cases hneg : ψ = -Real.pi
  · refine ⟨k + 1, ?_⟩
    have hψ' : θ + 2 * Real.pi * (↑(k + 1) : ℝ) = Real.pi := by
      push_cast; dsimp only [ψ] at hneg; linarith
    rw [hψ']
    have hu : unitVec θ = unitVec Real.pi := by
      rw [← hψ', unitVec_add_two_pi_mul_int]
    rw [hu]; unfold tangentAngle vecToComplex unitVec
    rw [Real.cos_pi, Real.sin_pi]
    have hneg1 : (⟨-1, 0⟩ : ℂ) = (-1 : ℂ) := Complex.ext (by simp) (by simp)
    rw [hneg1, Complex.arg_neg_one]
  · refine ⟨k, ?_⟩
    have hlo : -Real.pi < ψ := by
      have hle : -Real.pi ≤ ψ := by dsimp only [ψ, k]; push_cast; linarith
      exact lt_of_le_of_ne hle (Ne.symm hneg)
    have hhi : ψ ≤ Real.pi := by dsimp only [ψ, k]; push_cast; linarith
    have hu : unitVec θ = unitVec ψ := (unitVec_add_two_pi_mul_int θ k).symm
    rw [hu]
    unfold tangentAngle vecToComplex unitVec
    have hc : (⟨Real.cos ψ, Real.sin ψ⟩ : ℂ) =
        Complex.cos (ψ : ℂ) + Complex.sin (ψ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hc, Complex.arg_cos_add_sin_mul_I ⟨hlo, hhi⟩]

/-- Every point on a chord `[r · unitVec α, r · unitVec β]` (`0 < β - α < π`) is nonzero, has
norm `≤ r`, and has `tangentAngle` lying in `[α, β]` modulo `2π`. -/
lemma chord_distSq_and_angle {α β r t : ℝ} (h0 : 0 < β - α) (hpi : β - α < Real.pi)
    (hr : 0 < r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let w := segPos (smul2 r (unitVec α)) (smul2 r (unitVec β)) t
    0 < distSq w (0, 0) ∧ distSq w (0, 0) ≤ r ^ 2 ∧
      ∃ k : ℤ, tangentAngle w + 2 * Real.pi * k ∈ Set.Icc α β := by
  intro w
  have hw1 : w.1 = r * ((1 - t) * Real.cos α + t * Real.cos β) := by
    dsimp only [w]; unfold segPos smul2 unitVec; ring
  have hw2 : w.2 = r * ((1 - t) * Real.sin α + t * Real.sin β) := by
    dsimp only [w]; unfold segPos smul2 unitVec; ring
  have hcos_pos : 0 < Real.cos ((β - α) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hdot : dot2 w (unitVec ((α + β) / 2)) = r * Real.cos ((β - α) / 2) := by
    unfold dot2 unitVec; rw [hw1, hw2]
    have h1 : Real.cos α * Real.cos ((α + β) / 2) + Real.sin α * Real.sin ((α + β) / 2) =
        Real.cos ((β - α) / 2) := by
      rw [← Real.cos_sub, show α - (α + β) / 2 = -((β - α) / 2) by ring, Real.cos_neg]
    have h2 : Real.cos β * Real.cos ((α + β) / 2) + Real.sin β * Real.sin ((α + β) / 2) =
        Real.cos ((β - α) / 2) := by
      rw [← Real.cos_sub]; congr 1; ring
    linear_combination r * (1 - t) * h1 + r * t * h2
  have hw_ne : w ≠ (0, 0) := by
    intro h0w; rw [h0w] at hdot; unfold dot2 at hdot; simp at hdot
    rcases hdot with h | h <;> linarith
  have hds_pos : 0 < distSq w (0, 0) :=
    lt_of_le_of_ne (distSq_nonneg _ _) (Ne.symm fun h => hw_ne ((distSq_eq_zero_iff w (0, 0)).mp h))
  have hds_le : distSq w (0, 0) ≤ r ^ 2 := by
    unfold distSq; simp only [sub_zero]; rw [hw1, hw2]
    have htrig : ((1 - t) * Real.cos α + t * Real.cos β) ^ 2 +
        ((1 - t) * Real.sin α + t * Real.sin β) ^ 2 =
        (1 - t) ^ 2 + t ^ 2 + 2 * (1 - t) * t * Real.cos (β - α) := by
      rw [Real.cos_sub]
      linear_combination (1 - t) ^ 2 * Real.sin_sq_add_cos_sq α + t ^ 2 * Real.sin_sq_add_cos_sq β
    have hcos_le : Real.cos (β - α) ≤ 1 := Real.cos_le_one _
    have hprod : 0 ≤ 2 * (1 - t) * t := by nlinarith [ht.1, ht.2]
    have hsq_le : ((1 - t) * Real.cos α + t * Real.cos β) ^ 2 +
        ((1 - t) * Real.sin α + t * Real.sin β) ^ 2 ≤ 1 := by
      rw [htrig]; nlinarith
    nlinarith [sq_nonneg r]
  refine ⟨hds_pos, hds_le, ?_⟩
  -- Angle lies in `[α, β]` mod `2π` via `sin(γ - α) ≥ 0` and `sin(β - γ) ≥ 0`
  have hsin_pos : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  set γ := tangentAngle w
  have huw : unitTangent w = unitVec γ := unitTangent_eq_unitVec_tangentAngle hw_ne
  have hnorm : 0 < ‖vecToComplex w‖ := norm_pos_iff.mpr (vecToComplex_ne_zero hw_ne)
  have hw_cos : w.1 = ‖vecToComplex w‖ * Real.cos γ := by
    have := congrArg Prod.fst huw; unfold unitTangent unitVec at this
    rw [div_eq_iff hnorm.ne'] at this; linarith
  have hw_sin : w.2 = ‖vecToComplex w‖ * Real.sin γ := by
    have := congrArg Prod.snd huw; unfold unitTangent unitVec at this
    rw [div_eq_iff hnorm.ne'] at this; linarith
  have hc1 : 0 ≤ Real.sin (γ - α) := by
    have h : ‖vecToComplex w‖ * Real.sin (γ - α) = r * t * Real.sin (β - α) := by
      rw [Real.sin_sub, Real.sin_sub]
      have : ‖vecToComplex w‖ * (Real.sin γ * Real.cos α - Real.cos γ * Real.sin α) =
          w.2 * Real.cos α - w.1 * Real.sin α := by rw [hw_cos, hw_sin]; ring
      rw [this, hw1, hw2]; ring
    have hnn : 0 ≤ ‖vecToComplex w‖ * Real.sin (γ - α) := by
      rw [h]; exact mul_nonneg (mul_nonneg hr.le ht.1) hsin_pos.le
    exact nonneg_of_mul_nonneg_right hnn hnorm
  have hc2 : 0 ≤ Real.sin (β - γ) := by
    have h : ‖vecToComplex w‖ * Real.sin (β - γ) = r * (1 - t) * Real.sin (β - α) := by
      rw [Real.sin_sub, Real.sin_sub]
      have : ‖vecToComplex w‖ * (Real.sin β * Real.cos γ - Real.cos β * Real.sin γ) =
          Real.sin β * w.1 - Real.cos β * w.2 := by rw [hw_cos, hw_sin]; ring
      rw [this, hw1, hw2]; ring
    have hnn : 0 ≤ ‖vecToComplex w‖ * Real.sin (β - γ) := by
      rw [h]; exact mul_nonneg (mul_nonneg hr.le (by linarith [ht.2])) hsin_pos.le
    exact nonneg_of_mul_nonneg_right hnn hnorm
  -- Shift `γ` into `[α, α + 2π)`
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := -⌊(γ - α) / (2 * Real.pi)⌋
  let γ' := γ + 2 * Real.pi * k
  have hγ'_lo : α ≤ γ' := by
    have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((γ - α) / (2 * Real.pi)))
    dsimp only [γ', k]; push_cast; linarith
  have hγ'_hi : γ' < α + 2 * Real.pi := by
    have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((γ - α) / (2 * Real.pi)))
    dsimp only [γ', k]; push_cast; linarith
  have hsin1 : 0 ≤ Real.sin (γ' - α) := by
    have heq : γ' - α = (γ - α) + k * (2 * Real.pi) := by dsimp only [γ']; ring
    rwa [heq, Real.sin_add_int_mul_two_pi]
  have hsin2 : 0 ≤ Real.sin (β - γ') := by
    have heq : β - γ' = (β - γ) + (-k : ℤ) * (2 * Real.pi) := by dsimp only [γ']; push_cast; ring
    rwa [heq, Real.sin_add_int_mul_two_pi]
  have hγ'_le_pi : γ' ≤ α + Real.pi := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin (γ' - α) < 0 := by
      have h1 : Real.sin (γ' - α) = -Real.sin (γ' - α - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      rw [h1]
      have hp : 0 < Real.sin (γ' - α - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    linarith
  have hγ'_le_β : γ' ≤ β := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin (β - γ') < 0 := by
      have h1 : Real.sin (β - γ') = -Real.sin (γ' - β) := by rw [← Real.sin_neg]; congr 1; ring
      rw [h1]
      have hp : 0 < Real.sin (γ' - β) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    linarith
  exact ⟨k, hγ'_lo, hγ'_le_β⟩

/-- Existence of a small isolating ball around vertex `v` meeting only edges incident to `v`. -/
lemma exists_vertex_ball (v : V) :
    ∃ r : ℝ, 0 < r ∧
      (∀ e : E, G.src e ≠ v → G.tgt e ≠ v →
        ∀ q ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)), r ^ 2 < distSq (G.pos v) q) ∧
      (∀ d : E × Bool, G.dartVertex d = v → r < G.dartLen d / 4) := by
  let C : Set (ℝ × ℝ) := ⋃ e ∈ (Finset.univ.filter fun e : E => G.src e ≠ v ∧ G.tgt e ≠ v),
    closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))
  have hC_closed : IsClosed C :=
    (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
  have hnot : G.pos v ∉ C := by
    intro hm
    rcases Set.mem_iUnion₂.mp hm with ⟨e, he, ⟨t, ht, hteq⟩⟩
    have hne := (Finset.mem_filter.mp he).2
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [segPos_zero] at hteq; exact hne.1 (G.pos_inj hteq)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [segPos_one] at hteq; exact hne.2 (G.pos_inj hteq)
      · exact G.seg_disjoint_vert e v ⟨t, ⟨ht0, ht1⟩, hteq⟩
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_compact_closed isCompact_singleton hC_closed
    (Set.disjoint_singleton_left.mpr hnot)
  let S := Finset.univ.filter fun d : E × Bool => G.dartVertex d = v
  by_cases hS : S.Nonempty
  · let m := S.inf' hS (fun d => G.dartLen d / 4)
    have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun d _ => by linarith [G.dartLen_pos d]
    refine ⟨min (δ / 2) (m / 2), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · intro e hs ht q hq
      have h1 := hsep _ rfl q (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs, ht⟩) hq)
      have hr : min (δ / 2) (m / 2) ≤ δ / 2 := min_le_left _ _
      nlinarith [lt_min (half_pos hδ) (half_pos hm)]
    · intro d hd
      have h1 : m ≤ G.dartLen d / 4 := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩)
      have hr : min (δ / 2) (m / 2) ≤ m / 2 := min_le_right _ _
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨δ / 2, by positivity, ?_, fun d hd => ?_⟩
    · intro e hs ht q hq
      have h1 := hsep _ rfl q (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs, ht⟩) hq)
      nlinarith
    · exfalso
      have : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
      rw [hS] at this; exact Finset.notMem_empty d this

/-- Point inside a vertex ball whose ray angle differs from all darts at `v` misses `G.graphImage`. -/
lemma notMem_graphImage_of_vertex_ball {v : V} {r : ℝ}
    (hsep : ∀ e : E, G.src e ≠ v → G.tgt e ≠ v →
      ∀ q ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)), r ^ 2 < distSq (G.pos v) q)
    {q : ℝ × ℝ} (hq_pos : 0 < distSq (sub2 q (G.pos v)) (0, 0))
    (hq_le : distSq (sub2 q (G.pos v)) (0, 0) ≤ r ^ 2)
    (hang : ∀ d : E × Bool, G.dartVertex d = v → tangentAngle (sub2 q (G.pos v)) ≠ G.dartAngle d) :
    q ∉ G.graphImage := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨e, he⟩
  have hds_eq : distSq (G.pos v) q = distSq (sub2 q (G.pos v)) (0, 0) := by
    unfold distSq sub2; ring
  by_cases hs : G.src e = v
  · subst hs
    rcases he with ⟨t, ht, hteq⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [segPos_zero] at hteq; subst hteq
      simp [distSq, sub2] at hq_pos
    · have hsub : sub2 q (G.pos (G.src e)) = smul2 t (G.dartVel (e, true)) := by
        rw [← hteq]; simp only [segPos, sub2, smul2, dartVel, dartVertex, dartTarget, ↓reduceIte]
        ext <;> ring
      apply hang (e, true) rfl
      rw [hsub]; exact tangentAngle_scale_pos ht0 _
  · by_cases ht : G.tgt e = v
    · subst ht
      rw [← closedSeg_symm] at he
      rcases he with ⟨t, ht, hteq⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [segPos_zero] at hteq; subst hteq
        simp [distSq, sub2] at hq_pos
      · have hsub : sub2 q (G.pos (G.tgt e)) = smul2 t (G.dartVel (e, false)) := by
          rw [← hteq]
          simp only [segPos, sub2, smul2, dartVel, dartVertex, dartTarget, Bool.false_eq_true, ↓reduceIte]
          ext <;> ring
        apply hang (e, false) rfl
        rw [hsub]; exact tangentAngle_scale_pos ht0 _
    · have := hsep e hs ht q he
      linarith

/-- Circular broken-line arc (4 chords) connecting angle `α` to angle `β` (`0 < β - α < 2π`)
inside a vertex ball whenever `[α, β]` misses all dart angles at `v` modulo `2π`. -/
lemma polyPath_sector_arc {v : V} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ e : E, G.src e ≠ v → G.tgt e ≠ v →
      ∀ q ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)), r ^ 2 < distSq (G.pos v) q)
    {α β : ℝ} (h0 : 0 < β - α) (h2pi : β - α < 2 * Real.pi)
    (hempty : ∀ d : E × Bool, G.dartVertex d = v → ∀ k : ℤ, G.dartAngle d + 2 * Real.pi * k ∉ Set.Icc α β) :
    G.PolyPathDisjoint (add2 (G.pos v) (smul2 r (unitVec α)))
      (add2 (G.pos v) (smul2 r (unitVec β))) := by
  have hchord : ∀ a b : ℝ, α ≤ a → a < b → b ≤ β → b - a < Real.pi →
      G.PolyPathDisjoint (add2 (G.pos v) (smul2 r (unitVec a)))
        (add2 (G.pos v) (smul2 r (unitVec b))) := by
    intro a b ha hab hb hlt
    refine PolyPathDisjoint.seg ?_
    rw [Set.disjoint_left]
    rintro q hq ⟨t, ht, hqt⟩
    have hsub : sub2 q (G.pos v) = segPos (smul2 r (unitVec a)) (smul2 r (unitVec b)) t := by
      rw [← hqt]; unfold sub2 segPos add2 smul2; ext <;> ring
    obtain ⟨hpos, hle, k, hk⟩ := chord_distSq_and_angle (sub_pos.mpr hab) hlt hr ht
    refine G.notMem_graphImage_of_vertex_ball hsep (hsub ▸ hpos) (hsub ▸ hle) ?_ hq
    intro d hd heq
    rw [← hsub, heq] at hk
    exact hempty d hd k ⟨ha.trans hk.1, hk.2.trans hb⟩
  let δ := (β - α) / 4
  have hδ : 0 < δ := by positivity
  have hδpi : δ < Real.pi := by dsimp only [δ]; linarith
  have s1 := hchord α (α + δ) le_rfl (by linarith) (by dsimp only [δ]; linarith) (by linarith)
  have s2 := hchord (α + δ) (α + 2 * δ) (by linarith) (by linarith) (by dsimp only [δ]; linarith) (by linarith)
  have s3 := hchord (α + 2 * δ) (α + 3 * δ) (by linarith) (by linarith) (by dsimp only [δ]; linarith) (by linarith)
  have s4 := hchord (α + 3 * δ) β (by linarith) (by dsimp only [δ]; linarith) le_rfl (by dsimp only [δ]; linarith)
  exact ((s1.trans s2).trans s3).trans s4

/-- The open CCW angular interval from `φ d` to `α d` around `dartTarget d` contains no dart
angle at `dartTarget d` modulo `2π`. -/
lemma empty_sector_of_φ (d : E × Bool) :
    let v := G.dartTarget d
    let θ₁ := G.dartAngle (G.α d)
    let θ₂ := G.dartAngle (G.φ d)
    let Δθ := if θ₂ < θ₁ then θ₁ - θ₂ else θ₁ - θ₂ + 2 * Real.pi
    0 < Δθ ∧ Δθ ≤ 2 * Real.pi ∧ unitVec (θ₂ + Δθ) = unitVec θ₁ ∧
      ∀ d' : E × Bool, G.dartVertex d' = v → ∀ k : ℤ,
        G.dartAngle d' + 2 * Real.pi * k ∉ Set.Ioo θ₂ (θ₂ + Δθ) := by
  intro v θ₁ θ₂ Δθ
  have h1_mem : G.α d ∈ G.fiberList v := (G.mem_fiberList_iff v _).mpr (G.dartVertex_α d)
  have h2_mem : G.φ d ∈ G.fiberList v := (G.mem_fiberList_iff v _).mpr (G.dartVertex_φ d)
  have hσ : G.σ_ccw (G.φ d) = G.α d := by
    change G.σ_ccw (G.σ_ccw⁻¹ (G.α d)) = G.α d; simp
  have hnd := G.fiberList_nodup v
  have hpw := G.fiberList_pairwise_lt v
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h2_mem
  have hsucc : G.α d = (G.fiberList v)[(i + 1) % (G.fiberList v).length]'(Nat.mod_lt _ (by omega)) := by
    rw [← hσ]
    have hc : G.σ_ccw (G.φ d) = cycleOfList (G.fiberList v) (G.φ d) := by
      change cycleOfList (G.fiberList (G.dartVertex (G.φ d))) _ = _
      rw [G.dartVertex_φ]
    rw [hc, ← hi_eq, cycleOfList_getElem hnd i hi]
  have hθ1_mem : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel (G.α d))
  have hθ2_mem : θ₂ ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel (G.φ d))
  by_cases hlt : θ₂ < θ₁
  · have hΔ : Δθ = θ₁ - θ₂ := if_pos hlt
    have hhi : Δθ ≤ 2 * Real.pi := by rw [hΔ]; linarith [hθ1_mem.2, hθ2_mem.1]
    refine ⟨by rw [hΔ]; linarith, hhi, by rw [hΔ, add_sub_cancel], fun d' hd' k hk => ?_⟩
    rw [hΔ, add_sub_cancel] at hk
    have hd'_mem : d' ∈ G.fiberList v := (G.mem_fiberList_iff v d').mpr hd'
    have hd'_ang : G.dartAngle d' ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel d')
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hkn | hkp
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
        nlinarith [hk.1, hd'_ang.2, hθ2_mem.1, Real.pi_pos]
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        nlinarith [hk.2, hd'_ang.1, hθ1_mem.2, Real.pi_pos]
    subst hk0; simp only [Int.cast_zero, mul_zero, add_zero] at hk
    have hi1 : i + 1 < (G.fiberList v).length := by
      by_contra hge
      have heq : i + 1 = (G.fiberList v).length := by omega
      simp only [heq, Nat.mod_self] at hsucc
      by_cases hi0 : i = 0
      · have : G.α d = G.φ d := by rw [hsucc, ← hi_eq]; simp [hi0]
        have : θ₁ = θ₂ := congrArg G.dartAngle this
        linarith
      · have hlt' := List.pairwise_iff_getElem.mp hpw 0 i (by omega) hi (by omega)
        rw [← hsucc, hi_eq] at hlt'; linarith
    simp only [Nat.mod_eq_of_lt hi1] at hsucc
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hd'_mem
    by_cases hji : j ≤ i
    · rcases eq_or_lt_of_le hji with rfl | hlt'
      · rw [← hj_eq, hi_eq] at hk; linarith [hk.1]
      · have := List.pairwise_iff_getElem.mp hpw j i hj hi hlt'
        rw [hj_eq, hi_eq] at this; linarith [hk.1]
    · have hij : i + 1 ≤ j := by omega
      rcases eq_or_lt_of_le hij with rfl | hlt'
      · rw [← hj_eq, ← hsucc] at hk; linarith [hk.2]
      · have := List.pairwise_iff_getElem.mp hpw (i + 1) j hi1 hj hlt'
        rw [← hsucc, hj_eq] at this; linarith [hk.2]
  · have hΔ : Δθ = θ₁ - θ₂ + 2 * Real.pi := if_neg hlt
    push Not at hlt
    have hhi : Δθ ≤ 2 * Real.pi := by rw [hΔ]; linarith
    have hpos : 0 < Δθ := by rw [hΔ]; linarith [hθ1_mem.1, hθ2_mem.2]
    have hu : unitVec (θ₂ + Δθ) = unitVec θ₁ := by
      have : θ₂ + Δθ = θ₁ + 2 * Real.pi * (1 : ℤ) := by rw [hΔ]; push_cast; ring
      rw [this, unitVec_add_two_pi_mul_int]
    have hlast : i + 1 = (G.fiberList v).length := by
      by_contra hne
      have hi1 : i + 1 < (G.fiberList v).length := by omega
      simp only [Nat.mod_eq_of_lt hi1] at hsucc
      have := List.pairwise_iff_getElem.mp hpw i (i + 1) hi hi1 (Nat.lt_succ_self i)
      rw [hi_eq, ← hsucc] at this; linarith
    simp only [hlast, Nat.mod_self] at hsucc
    refine ⟨hpos, hhi, hu, fun d' hd' k hk => ?_⟩
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((G.mem_fiberList_iff v d').mpr hd')
    have hlo_d' : θ₁ ≤ G.dartAngle d' := by
      by_cases hj0 : j = 0
      · subst hj0; rw [← hj_eq, ← hsucc]
      · have := List.pairwise_iff_getElem.mp hpw 0 j (by omega) hj (by omega)
        rw [← hsucc, hj_eq] at this; exact this.le
    have hhi_d' : G.dartAngle d' ≤ θ₂ := by
      by_cases hji : j = i
      · subst hji; rw [← hj_eq, hi_eq]
      · have := List.pairwise_iff_getElem.mp hpw j i hj hi (by omega)
        rw [hj_eq, hi_eq] at this; exact this.le
    rw [hΔ] at hk
    rcases le_or_gt k 0 with hkle | hkgt
    · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hkle
      nlinarith [hk.1, hhi_d', Real.pi_pos]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
      nlinarith [hk.2, hlo_d', Real.pi_pos]


end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
