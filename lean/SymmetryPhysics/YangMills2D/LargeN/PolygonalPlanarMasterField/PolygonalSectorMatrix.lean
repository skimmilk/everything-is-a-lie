/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalVertexBalls

/-!
# Empty-Sector Path Lemma (`polyPath_dartLeftPt_φ`)

Proves `G.PolyPathDisjoint (G.dartLeftPt d) (G.dartLeftPt (G.φ d))` for every dart `d : E × Bool`
of a finite planar straight-line graph `G : StraightLineGraph V E`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)


/-- Helper: connect `G.dartLeftPt d` to the near-vertex sector point on the left side of `d` at
radius `r` and tiny angle offset `α₀` clockwise from `α d` (or counterclockwise from `d` at
`dartVertex d`). -/
lemma polyPath_dartLeftPt_to_end_sector (d : E × Bool) {r α₀ : ℝ} (hr : 0 < r)
    (hr_len : r < G.dartLen d / 4)
    (hsep : ∀ e : E, G.src e ≠ G.dartTarget d → G.tgt e ≠ G.dartTarget d →
      ∀ q ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)), r ^ 2 < distSq (G.pos (G.dartTarget d)) q)
    (hα0 : 0 < α₀) (hα0_lt : α₀ < Real.pi / 4)
    (hempty : ∀ d' : E × Bool, G.dartVertex d' = G.dartTarget d → ∀ k : ℤ,
      G.dartAngle d' + 2 * Real.pi * k ∉ Set.Icc (G.dartAngle (G.α d) - α₀) (G.dartAngle (G.α d) - 0) ∨
        G.dartAngle d' + 2 * Real.pi * k = G.dartAngle (G.α d)) :
    G.PolyPathDisjoint (G.dartLeftPt d)
      (add2 (G.pos (G.dartTarget d)) (smul2 r (unitVec (G.dartAngle (G.α d) - α₀)))) := by
  set v := G.dartTarget d
  set P := G.pos v
  set θ₁ := G.dartAngle (G.α d)
  -- Express `unitVec (θ₁ - α₀)` in terms of `dartUnit (α d)` and `leftNormal d`
  have hu1 : G.dartUnit (G.α d) = unitVec θ₁ :=
    unitTangent_eq_unitVec_tangentAngle (G.dartVel_ne_zero (G.α d))
  have hn_eq : G.leftNormal d = (Real.sin θ₁, -Real.cos θ₁) := by
    have hna := G.leftNormal_α d
    have h1 : (G.leftNormal (G.α d)).1 = -(unitVec θ₁).2 := by
      unfold leftNormal; rw [hu1]
    have h2 : (G.leftNormal (G.α d)).2 = (unitVec θ₁).1 := by
      unfold leftNormal; rw [hu1]
    unfold unitVec at h1 h2
    have ha1 := congrArg Prod.fst hna; have ha2 := congrArg Prod.snd hna
    exact Prod.ext (by linarith) (by linarith)
  have hQ_decomp : smul2 r (unitVec (θ₁ - α₀)) =
      add2 (smul2 (r * Real.cos α₀) (G.dartUnit (G.α d))) (smul2 (r * Real.sin α₀) (G.leftNormal d)) := by
    rw [hu1, hn_eq]; unfold smul2 add2 unitVec
    rw [Real.cos_sub, Real.sin_sub]; ext <;> ring
  have hcos_pos : 0 < Real.cos α₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcos_le : Real.cos α₀ ≤ 1 := Real.cos_le_one _
  -- Compact subsegment `K` along `openSeg d.1` from `P + (r cos α₀) u₁` to `dartMid d`
  let A₀ := add2 P (smul2 (r * Real.cos α₀) (G.dartUnit (G.α d)))
  let K := closedSeg A₀ (G.dartMid d)
  let C_other : Set (ℝ × ℝ) := ⋃ e ∈ (Finset.univ.erase d.1 : Finset E),
    closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))
  have hC_closed : IsClosed C_other :=
    (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
  have hK_open : K ⊆ openSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1)) := by
    rintro q ⟨t, ht, rfl⟩
    change _ ∈ openSeg (G.pos (G.src (G.α d).1)) (G.pos (G.tgt (G.α d).1))
    rw [← G.openSeg_dartSeg (G.α d)]
    have hlen_α : G.dartLen (G.α d) = G.dartLen d := by
      have hvel : G.dartVel (G.α d) = (-(G.dartVel d).1, -(G.dartVel d).2) := by
        unfold dartVel; rw [G.dartVertex_α, G.dartTarget_α]; unfold sub2; ext <;> ring
      have hvc : vecToComplex (G.dartVel (G.α d)) = -vecToComplex (G.dartVel d) := by
        rw [hvel]; apply Complex.ext <;> simp [vecToComplex]
      unfold dartLen; rw [hvc, norm_neg]
    let s := (1 - t) * (r * Real.cos α₀ / G.dartLen d) + t * (1 / 2)
    have hratio_pos : 0 < r * Real.cos α₀ / G.dartLen d := div_pos (mul_pos hr hcos_pos) (G.dartLen_pos d)
    have hratio_lt : r * Real.cos α₀ / G.dartLen d < 1 / 2 := by
      rw [div_lt_iff₀ (G.dartLen_pos d)]; nlinarith
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [s, hratio_pos]
      · dsimp only [s]; nlinarith [ht.2]
    have hs_lt : s < 1 := by dsimp only [s]; nlinarith [ht.1, ht.2]
    refine ⟨s, ⟨hs_pos, hs_lt⟩, ?_⟩
    have hA0 : A₀ = segPos (G.pos (G.dartVertex (G.α d))) (G.pos (G.dartTarget (G.α d)))
        (r * Real.cos α₀ / G.dartLen d) := by
      dsimp only [A₀, P, v]; rw [G.dartVertex_α, G.dartTarget_α]
      have hdu : G.dartUnit (G.α d) =
          ((G.dartVel (G.α d)).1 / G.dartLen d, (G.dartVel (G.α d)).2 / G.dartLen d) := by
        unfold dartUnit unitTangent; rw [← hlen_α]; rfl
      rw [hdu]; unfold add2 smul2 segPos dartVel sub2
      rw [G.dartVertex_α, G.dartTarget_α]
      ext <;> (field_simp [(G.dartLen_pos d).ne']; ring)
    have hM : G.dartMid d = segPos (G.pos (G.dartVertex (G.α d))) (G.pos (G.dartTarget (G.α d))) (1 / 2) :=
      (G.dartMid_α d).symm
    rw [hA0, hM]; unfold segPos; dsimp only [s]; ext <;> ring
  have hK_disj : Disjoint K C_other := by
    rw [Set.disjoint_left]; intro q hqK hqC
    have hqo := hK_open hqK
    rcases Set.mem_iUnion₂.mp hqC with ⟨e, he, ⟨t, ht, hteq⟩⟩
    have hne : e ≠ d.1 := Finset.ne_of_mem_erase he
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [segPos_zero] at hteq; exact G.seg_disjoint_vert d.1 (G.src e) (hteq ▸ hqo)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [segPos_one] at hteq; exact G.seg_disjoint_vert d.1 (G.tgt e) (hteq ▸ hqo)
      · exact Set.disjoint_left.mp (G.seg_disjoint_seg hne) ⟨t, ⟨ht0, ht1⟩, hteq⟩ hqo
  obtain ⟨δ, hδ, hK_sep⟩ := exists_pos_sep_compact_closed (isCompact_closedSeg _ _) hC_closed hK_disj
  let ε := min (min (G.dartEps d) (δ / 2)) (r * Real.sin α₀ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (G.dartEps_pos d) (by positivity)) (by positivity)
  have hε_le_dart : ε ≤ G.dartEps d := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_δ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_rsin : ε < r * Real.sin α₀ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (mul_pos hr hsin_pos))
  let R := add2 A₀ (smul2 ε (G.leftNormal d))
  let Q := add2 P (smul2 r (unitVec (θ₁ - α₀)))
  -- Step 1: `dartLeftPt d` → `leftOffset d ε`
  have p1 : G.PolyPathDisjoint (G.dartLeftPt d) (G.leftOffset d ε) :=
    G.polyPath_leftOffset_scale (G.dartEps_pos d) le_rfl hε_pos hε_le_dart
  -- Step 2: `leftOffset d ε` → `R` (parallel slide along `K` at distance `ε` to the left)
  have p2 : G.PolyPathDisjoint (G.leftOffset d ε) R := by
    refine PolyPathDisjoint.seg ?_
    rw [Set.disjoint_left]; rintro q hq ⟨t, ht, hqt⟩
    rcases Set.mem_iUnion.mp hq with ⟨e, he⟩
    let kpt := segPos (G.dartMid d) A₀ t
    have hq_eq : q = add2 kpt (smul2 ε (G.leftNormal d)) := by
      rw [← hqt]; dsimp only [kpt, R]; unfold leftOffset segPos add2 smul2; ext <;> ring
    by_cases hed : e = d.1
    · subst hed
      rw [← G.closedSeg_dartSeg d] at he
      rcases he with ⟨s, _, hs⟩
      have hc0 : cross2 (G.dartVel d) (sub2 q (G.pos (G.dartVertex d))) = 0 := by
        rw [← hs]; unfold cross2 dartVel sub2 segPos; ring
      have hk_on : cross2 (G.dartVel d) (sub2 kpt (G.pos (G.dartVertex d))) = 0 := by
        have hkK : kpt ∈ K := by
          dsimp only [K]; rw [closedSeg_symm]; exact ⟨t, ht, rfl⟩
        rcases (G.openSeg_dartSeg d ▸ hK_open hkK) with ⟨u, _, hu⟩
        rw [← hu]; unfold cross2 dartVel sub2 segPos; ring
      have hc1 : cross2 (G.dartVel d) (sub2 q (G.pos (G.dartVertex d))) =
          cross2 (G.dartVel d) (sub2 kpt (G.pos (G.dartVertex d))) + ε * G.dartLen d := by
        rw [hq_eq, ← G.cross2_dartVel_leftNormal d]; unfold cross2 add2 smul2 sub2; ring
      have : 0 < ε * G.dartLen d := mul_pos hε_pos (G.dartLen_pos d)
      linarith
    · have hkK : kpt ∈ K := by dsimp only [K]; rw [closedSeg_symm]; exact ⟨t, ht, rfl⟩
      have hfar := hK_sep kpt hkK q (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hed, Finset.mem_univ e⟩) he)
      have hds : distSq kpt q = ε ^ 2 := by
        rw [hq_eq]; unfold distSq add2 smul2
        have : (kpt.1 - (kpt.1 + ε * (G.leftNormal d).1)) ^ 2 +
            (kpt.2 - (kpt.2 + ε * (G.leftNormal d).2)) ^ 2 =
            ε ^ 2 * ((G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2) := by ring
        rw [this, G.leftNormal_norm_sq d, mul_one]
      nlinarith
  -- Step 3: `R` → `Q` (perpendicular segment inside the open sector `(θ₁ - α₀, θ₁)` within `B(P, r)`)
  have p3 : G.PolyPathDisjoint R Q := by
    refine PolyPathDisjoint.seg ?_
    rw [Set.disjoint_left]; rintro q hq ⟨t, ht, hqt⟩
    let s := (1 - t) * ε + t * (r * Real.sin α₀)
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [s, hε_pos]
      · dsimp only [s]; nlinarith [ht.2, hε_lt_rsin]
    have hs_le : s ≤ r * Real.sin α₀ := by dsimp only [s]; nlinarith [ht.1, ht.2, hε_lt_rsin]
    have hsub : sub2 q P = add2 (smul2 (r * Real.cos α₀) (G.dartUnit (G.α d))) (smul2 s (G.leftNormal d)) := by
      rw [← hqt]; dsimp only [R, Q, A₀, s]
      rw [hQ_decomp]; unfold segPos add2 smul2 sub2; ext <;> ring
    have hds : distSq (sub2 q P) (0, 0) = (r * Real.cos α₀) ^ 2 + s ^ 2 := by
      rw [hsub, hu1, hn_eq]; unfold distSq add2 smul2 unitVec; simp only [sub_zero]
      linear_combination ((r * Real.cos α₀) ^ 2 + s ^ 2) * Real.sin_sq_add_cos_sq θ₁
    have hds_pos : 0 < distSq (sub2 q P) (0, 0) := by rw [hds]; positivity
    have hds_le : distSq (sub2 q P) (0, 0) ≤ r ^ 2 := by
      rw [hds]
      have hsc := Real.sin_sq_add_cos_sq α₀
      nlinarith [sq_nonneg r]
    refine G.notMem_graphImage_of_vertex_ball hsep hds_pos hds_le ?_ hq
    intro d' hd' heq
    -- Show `sub2 q P` lies in the half-open sector `[θ₁ - α₀, θ₁)` via `cross2`
    set w := sub2 q P
    have hw_ne : w ≠ (0, 0) := fun h => by
      rw [h] at hds_pos; simp [distSq] at hds_pos
    have hnorm : 0 < ‖vecToComplex w‖ := norm_pos_iff.mpr (vecToComplex_ne_zero hw_ne)
    have huw : unitTangent w = unitVec (G.dartAngle d') := by
      rw [← heq]; exact unitTangent_eq_unitVec_tangentAngle hw_ne
    have hw_c1 : cross2 (unitVec (θ₁ - α₀)) w = Real.cos α₀ * (r * Real.sin α₀ - s) := by
      rw [hsub, hu1, hn_eq]; unfold cross2 add2 smul2 unitVec
      rw [Real.cos_sub, Real.sin_sub]
      linear_combination (r * Real.cos α₀ * Real.sin α₀ - s * Real.cos α₀) * Real.sin_sq_add_cos_sq θ₁
    have hsin_lo : 0 ≤ Real.sin (G.dartAngle d' - (θ₁ - α₀)) := by
      have h : ‖vecToComplex w‖ * Real.sin (G.dartAngle d' - (θ₁ - α₀)) =
          cross2 (unitVec (θ₁ - α₀)) w := by
        have h1 := congrArg Prod.fst huw; have h2 := congrArg Prod.snd huw
        simp only [unitTangent, unitVec] at h1 h2
        rw [div_eq_iff hnorm.ne'] at h1 h2
        simp only [cross2, unitVec]; rw [Real.sin_sub, h1, h2]; ring
      have hnn : 0 ≤ cross2 (unitVec (θ₁ - α₀)) w := by
        rw [hw_c1]; nlinarith
      exact nonneg_of_mul_nonneg_right (h.symm ▸ hnn) hnorm
    have hsin_hi : 0 < Real.sin (θ₁ - G.dartAngle d') := by
      have h : ‖vecToComplex w‖ * Real.sin (θ₁ - G.dartAngle d') = cross2 w (unitVec θ₁) := by
        have h1 := congrArg Prod.fst huw; have h2 := congrArg Prod.snd huw
        simp only [unitTangent, unitVec] at h1 h2
        rw [div_eq_iff hnorm.ne'] at h1 h2
        simp only [cross2, unitVec]; rw [Real.sin_sub, h1, h2]; ring
      have hpos : 0 < cross2 w (unitVec θ₁) := by
        rw [hsub, hu1, hn_eq]; unfold cross2 add2 smul2 unitVec
        have : (r * Real.cos α₀ * Real.cos θ₁ + s * Real.sin θ₁) * Real.sin θ₁ -
            (r * Real.cos α₀ * Real.sin θ₁ + s * -Real.cos θ₁) * Real.cos θ₁ =
            s * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) := by ring
        rw [this, Real.sin_sq_add_cos_sq, mul_one]; exact hs_pos
      exact pos_of_mul_pos_right (h.symm ▸ hpos) hnorm.le
    -- Shift `G.dartAngle d'` into `[θ₁ - α₀, θ₁ - α₀ + 2π)`
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := -⌊(G.dartAngle d' - (θ₁ - α₀)) / (2 * Real.pi)⌋
    let γ' := G.dartAngle d' + 2 * Real.pi * k
    have hγ'_lo : θ₁ - α₀ ≤ γ' := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((G.dartAngle d' - (θ₁ - α₀)) / (2 * Real.pi)))
      dsimp only [γ', k]; push_cast; linarith
    have hγ'_hi : γ' < θ₁ - α₀ + 2 * Real.pi := by
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((G.dartAngle d' - (θ₁ - α₀)) / (2 * Real.pi)))
      dsimp only [γ', k]; push_cast; linarith
    have hs1 : 0 ≤ Real.sin (γ' - (θ₁ - α₀)) := by
      have : γ' - (θ₁ - α₀) = (G.dartAngle d' - (θ₁ - α₀)) + k * (2 * Real.pi) := by
        dsimp only [γ']; ring
      rwa [this, Real.sin_add_int_mul_two_pi]
    have hs2 : 0 < Real.sin (θ₁ - γ') := by
      have : θ₁ - γ' = (θ₁ - G.dartAngle d') + (-k : ℤ) * (2 * Real.pi) := by
        dsimp only [γ']; push_cast; ring
      rwa [this, Real.sin_add_int_mul_two_pi]
    have hγ'_le_pi : γ' ≤ θ₁ - α₀ + Real.pi := by
      by_contra hgt; push Not at hgt
      have h1 : Real.sin (γ' - (θ₁ - α₀)) = -Real.sin (γ' - (θ₁ - α₀) - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      have hp : 0 < Real.sin (γ' - (θ₁ - α₀) - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    have hγ'_lt_θ1 : γ' < θ₁ := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [heq, sub_self, Real.sin_zero] at hs2; linarith
      · have h1 : Real.sin (θ₁ - γ') = -Real.sin (γ' - θ₁) := by rw [← Real.sin_neg]; congr 1; ring
        have hp : 0 < Real.sin (γ' - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
    rcases hempty d' hd' k with hnot | heq'
    · exact hnot ⟨hγ'_lo, by linarith⟩
    · dsimp only [γ'] at hγ'_lt_θ1; linarith
  exact (p1.trans p2).trans p3

/-- Symmetric helper: connect `G.dartLeftPt d` to the near-vertex sector point at `dartVertex d`
at radius `r` and angle `dartAngle d + α₀` (counterclockwise from `d`). -/
lemma polyPath_dartLeftPt_to_start_sector (d : E × Bool) {r α₀ : ℝ} (hr : 0 < r)
    (hr_len : r < G.dartLen d / 4)
    (hsep : ∀ e : E, G.src e ≠ G.dartVertex d → G.tgt e ≠ G.dartVertex d →
      ∀ q ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)), r ^ 2 < distSq (G.pos (G.dartVertex d)) q)
    (hα0 : 0 < α₀) (hα0_lt : α₀ < Real.pi / 4)
    (hempty : ∀ d' : E × Bool, G.dartVertex d' = G.dartVertex d → ∀ k : ℤ,
      G.dartAngle d' + 2 * Real.pi * k ∉ Set.Icc (G.dartAngle d) (G.dartAngle d + α₀) ∨
        G.dartAngle d' + 2 * Real.pi * k = G.dartAngle d) :
    G.PolyPathDisjoint (G.dartLeftPt d)
      (add2 (G.pos (G.dartVertex d)) (smul2 r (unitVec (G.dartAngle d + α₀)))) := by
  set v := G.dartVertex d
  set P := G.pos v
  set θ₂ := G.dartAngle d
  have hu2 : G.dartUnit d = unitVec θ₂ := unitTangent_eq_unitVec_tangentAngle (G.dartVel_ne_zero d)
  have hn_eq : G.leftNormal d = (-Real.sin θ₂, Real.cos θ₂) := by
    unfold leftNormal; rw [hu2]; rfl
  have hQ_decomp : smul2 r (unitVec (θ₂ + α₀)) =
      add2 (smul2 (r * Real.cos α₀) (G.dartUnit d)) (smul2 (r * Real.sin α₀) (G.leftNormal d)) := by
    rw [hu2, hn_eq]; unfold smul2 add2 unitVec
    rw [Real.cos_add, Real.sin_add]; ext <;> ring
  have hcos_pos : 0 < Real.cos α₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcos_le : Real.cos α₀ ≤ 1 := Real.cos_le_one _
  let A₀ := add2 P (smul2 (r * Real.cos α₀) (G.dartUnit d))
  let K := closedSeg A₀ (G.dartMid d)
  let C_other : Set (ℝ × ℝ) := ⋃ e ∈ (Finset.univ.erase d.1 : Finset E),
    closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))
  have hC_closed : IsClosed C_other :=
    (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
  have hK_open : K ⊆ openSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1)) := by
    rintro q ⟨t, ht, rfl⟩
    rw [← G.openSeg_dartSeg d]
    let s := (1 - t) * (r * Real.cos α₀ / G.dartLen d) + t * (1 / 2)
    have hratio_pos : 0 < r * Real.cos α₀ / G.dartLen d := div_pos (mul_pos hr hcos_pos) (G.dartLen_pos d)
    have hratio_lt : r * Real.cos α₀ / G.dartLen d < 1 / 2 := by
      rw [div_lt_iff₀ (G.dartLen_pos d)]; nlinarith
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [s, hratio_pos]
      · dsimp only [s]; nlinarith [ht.2]
    have hs_lt : s < 1 := by dsimp only [s]; nlinarith [ht.1, ht.2]
    refine ⟨s, ⟨hs_pos, hs_lt⟩, ?_⟩
    have hA0 : A₀ = segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d))
        (r * Real.cos α₀ / G.dartLen d) := by
      have hdu : G.dartUnit d =
          ((G.dartVel d).1 / G.dartLen d, (G.dartVel d).2 / G.dartLen d) := rfl
      dsimp only [A₀, P, v]; rw [hdu]; unfold add2 smul2 segPos dartVel sub2
      ext <;> (field_simp [(G.dartLen_pos d).ne']; ring)
    rw [hA0]; unfold dartMid segPos; dsimp only [s]; ext <;> ring
  have hK_disj : Disjoint K C_other := by
    rw [Set.disjoint_left]; intro q hqK hqC
    have hqo := hK_open hqK
    rcases Set.mem_iUnion₂.mp hqC with ⟨e, he, ⟨t, ht, hteq⟩⟩
    have hne : e ≠ d.1 := Finset.ne_of_mem_erase he
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [segPos_zero] at hteq; exact G.seg_disjoint_vert d.1 (G.src e) (hteq ▸ hqo)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [segPos_one] at hteq; exact G.seg_disjoint_vert d.1 (G.tgt e) (hteq ▸ hqo)
      · exact Set.disjoint_left.mp (G.seg_disjoint_seg hne) ⟨t, ⟨ht0, ht1⟩, hteq⟩ hqo
  obtain ⟨δ, hδ, hK_sep⟩ := exists_pos_sep_compact_closed (isCompact_closedSeg _ _) hC_closed hK_disj
  let ε := min (min (G.dartEps d) (δ / 2)) (r * Real.sin α₀ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (G.dartEps_pos d) (by positivity)) (by positivity)
  have hε_le_dart : ε ≤ G.dartEps d := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_δ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_rsin : ε < r * Real.sin α₀ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (mul_pos hr hsin_pos))
  let R := add2 A₀ (smul2 ε (G.leftNormal d))
  let Q := add2 P (smul2 r (unitVec (θ₂ + α₀)))
  have p1 : G.PolyPathDisjoint (G.dartLeftPt d) (G.leftOffset d ε) :=
    G.polyPath_leftOffset_scale (G.dartEps_pos d) le_rfl hε_pos hε_le_dart
  have p2 : G.PolyPathDisjoint (G.leftOffset d ε) R := by
    refine PolyPathDisjoint.seg ?_
    rw [Set.disjoint_left]; rintro q hq ⟨t, ht, hqt⟩
    rcases Set.mem_iUnion.mp hq with ⟨e, he⟩
    let kpt := segPos (G.dartMid d) A₀ t
    have hq_eq : q = add2 kpt (smul2 ε (G.leftNormal d)) := by
      rw [← hqt]; dsimp only [kpt, R]; unfold leftOffset segPos add2 smul2; ext <;> ring
    by_cases hed : e = d.1
    · subst hed
      rw [← G.closedSeg_dartSeg d] at he
      rcases he with ⟨s, _, hs⟩
      have hc0 : cross2 (G.dartVel d) (sub2 q (G.pos (G.dartVertex d))) = 0 := by
        rw [← hs]; unfold cross2 dartVel sub2 segPos; ring
      have hk_on : cross2 (G.dartVel d) (sub2 kpt (G.pos (G.dartVertex d))) = 0 := by
        have hkK : kpt ∈ K := by dsimp only [K]; rw [closedSeg_symm]; exact ⟨t, ht, rfl⟩
        rcases (G.openSeg_dartSeg d ▸ hK_open hkK) with ⟨u, _, hu⟩
        rw [← hu]; unfold cross2 dartVel sub2 segPos; ring
      have hc1 : cross2 (G.dartVel d) (sub2 q (G.pos (G.dartVertex d))) =
          cross2 (G.dartVel d) (sub2 kpt (G.pos (G.dartVertex d))) + ε * G.dartLen d := by
        rw [hq_eq, ← G.cross2_dartVel_leftNormal d]; unfold cross2 add2 smul2 sub2; ring
      have : 0 < ε * G.dartLen d := mul_pos hε_pos (G.dartLen_pos d)
      linarith
    · have hkK : kpt ∈ K := by dsimp only [K]; rw [closedSeg_symm]; exact ⟨t, ht, rfl⟩
      have hfar := hK_sep kpt hkK q (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hed, Finset.mem_univ e⟩) he)
      have hds : distSq kpt q = ε ^ 2 := by
        rw [hq_eq]; unfold distSq add2 smul2
        have : (kpt.1 - (kpt.1 + ε * (G.leftNormal d).1)) ^ 2 +
            (kpt.2 - (kpt.2 + ε * (G.leftNormal d).2)) ^ 2 =
            ε ^ 2 * ((G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2) := by ring
        rw [this, G.leftNormal_norm_sq d, mul_one]
      nlinarith
  have p3 : G.PolyPathDisjoint R Q := by
    refine PolyPathDisjoint.seg ?_
    rw [Set.disjoint_left]; rintro q hq ⟨t, ht, hqt⟩
    let s := (1 - t) * ε + t * (r * Real.sin α₀)
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [s, hε_pos]
      · dsimp only [s]; nlinarith [ht.2, hε_lt_rsin]
    have hs_le : s ≤ r * Real.sin α₀ := by dsimp only [s]; nlinarith [ht.1, ht.2, hε_lt_rsin]
    have hsub : sub2 q P = add2 (smul2 (r * Real.cos α₀) (G.dartUnit d)) (smul2 s (G.leftNormal d)) := by
      rw [← hqt]; dsimp only [R, Q, A₀, s]
      rw [hQ_decomp]; unfold segPos add2 smul2 sub2; ext <;> ring
    have hds : distSq (sub2 q P) (0, 0) = (r * Real.cos α₀) ^ 2 + s ^ 2 := by
      rw [hsub, hu2, hn_eq]; unfold distSq add2 smul2 unitVec; simp only [sub_zero]
      linear_combination ((r * Real.cos α₀) ^ 2 + s ^ 2) * Real.sin_sq_add_cos_sq θ₂
    have hds_pos : 0 < distSq (sub2 q P) (0, 0) := by rw [hds]; positivity
    have hds_le : distSq (sub2 q P) (0, 0) ≤ r ^ 2 := by
      rw [hds]; have hsc := Real.sin_sq_add_cos_sq α₀; nlinarith [sq_nonneg r]
    refine G.notMem_graphImage_of_vertex_ball hsep hds_pos hds_le ?_ hq
    intro d' hd' heq
    set w := sub2 q P
    have hw_ne : w ≠ (0, 0) := fun h => by rw [h] at hds_pos; simp [distSq] at hds_pos
    have hnorm : 0 < ‖vecToComplex w‖ := norm_pos_iff.mpr (vecToComplex_ne_zero hw_ne)
    have huw : unitTangent w = unitVec (G.dartAngle d') := by
      rw [← heq]; exact unitTangent_eq_unitVec_tangentAngle hw_ne
    have hsin_lo : 0 < Real.sin (G.dartAngle d' - θ₂) := by
      have h : ‖vecToComplex w‖ * Real.sin (G.dartAngle d' - θ₂) = cross2 (unitVec θ₂) w := by
        have h1 := congrArg Prod.fst huw; have h2 := congrArg Prod.snd huw
        simp only [unitTangent, unitVec] at h1 h2; rw [div_eq_iff hnorm.ne'] at h1 h2
        simp only [cross2, unitVec]; rw [Real.sin_sub, h1, h2]; ring
      have hpos : 0 < cross2 (unitVec θ₂) w := by
        rw [hsub, hu2, hn_eq]; unfold cross2 add2 smul2 unitVec
        have : Real.cos θ₂ * (r * Real.cos α₀ * Real.sin θ₂ + s * Real.cos θ₂) -
            Real.sin θ₂ * (r * Real.cos α₀ * Real.cos θ₂ + s * -Real.sin θ₂) =
            s * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) := by ring
        rw [this, Real.sin_sq_add_cos_sq, mul_one]; exact hs_pos
      exact pos_of_mul_pos_right (h.symm ▸ hpos) hnorm.le
    have hsin_hi : 0 ≤ Real.sin ((θ₂ + α₀) - G.dartAngle d') := by
      have h : ‖vecToComplex w‖ * Real.sin ((θ₂ + α₀) - G.dartAngle d') =
          cross2 w (unitVec (θ₂ + α₀)) := by
        have h1 := congrArg Prod.fst huw; have h2 := congrArg Prod.snd huw
        simp only [unitTangent, unitVec] at h1 h2; rw [div_eq_iff hnorm.ne'] at h1 h2
        simp only [cross2, unitVec]; rw [Real.sin_sub, h1, h2]; ring
      have hnn : 0 ≤ cross2 w (unitVec (θ₂ + α₀)) := by
        rw [hsub, hu2, hn_eq]; unfold cross2 add2 smul2 unitVec
        rw [Real.cos_add, Real.sin_add]
        have : (r * Real.cos α₀ * Real.cos θ₂ + s * -Real.sin θ₂) *
            (Real.sin θ₂ * Real.cos α₀ + Real.cos θ₂ * Real.sin α₀) -
            (r * Real.cos α₀ * Real.sin θ₂ + s * Real.cos θ₂) *
            (Real.cos θ₂ * Real.cos α₀ - Real.sin θ₂ * Real.sin α₀) =
            Real.cos α₀ * (r * Real.sin α₀ - s) * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) := by ring
        rw [this, Real.sin_sq_add_cos_sq, mul_one]; nlinarith
      exact nonneg_of_mul_nonneg_right (h.symm ▸ hnn) hnorm
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := -⌊(G.dartAngle d' - θ₂) / (2 * Real.pi)⌋
    let γ' := G.dartAngle d' + 2 * Real.pi * k
    have hγ'_lo : θ₂ ≤ γ' := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((G.dartAngle d' - θ₂) / (2 * Real.pi)))
      dsimp only [γ', k]; push_cast; linarith
    have hγ'_hi : γ' < θ₂ + 2 * Real.pi := by
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((G.dartAngle d' - θ₂) / (2 * Real.pi)))
      dsimp only [γ', k]; push_cast; linarith
    have hs1 : 0 < Real.sin (γ' - θ₂) := by
      have : γ' - θ₂ = (G.dartAngle d' - θ₂) + k * (2 * Real.pi) := by dsimp only [γ']; ring
      rwa [this, Real.sin_add_int_mul_two_pi]
    have hs2 : 0 ≤ Real.sin ((θ₂ + α₀) - γ') := by
      have : (θ₂ + α₀) - γ' = ((θ₂ + α₀) - G.dartAngle d') + (-k : ℤ) * (2 * Real.pi) := by
        dsimp only [γ']; push_cast; ring
      rwa [this, Real.sin_add_int_mul_two_pi]
    have hγ'_gt : θ₂ < γ' := by
      rcases eq_or_lt_of_le hγ'_lo with heq | hlt
      · rw [← heq, sub_self, Real.sin_zero] at hs1; linarith
      · exact hlt
    have hγ'_le_pi : γ' ≤ θ₂ + Real.pi := by
      by_contra hgt; push Not at hgt
      have h1 : Real.sin (γ' - θ₂) = -Real.sin (γ' - θ₂ - Real.pi) := by rw [Real.sin_sub_pi]; ring
      have hp : 0 < Real.sin (γ' - θ₂ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    have hγ'_le_hi : γ' ≤ θ₂ + α₀ := by
      by_contra hgt; push Not at hgt
      have h1 : Real.sin ((θ₂ + α₀) - γ') = -Real.sin (γ' - (θ₂ + α₀)) := by
        rw [← Real.sin_neg]; congr 1; ring
      have hp : 0 < Real.sin (γ' - (θ₂ + α₀)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    rcases hempty d' hd' k with hnot | heq'
    · exact hnot ⟨hγ'_gt.le, hγ'_le_hi⟩
    · dsimp only [γ'] at hγ'_gt; linarith
  exact (p1.trans p2).trans p3

/-- **Empty-Sector Path Lemma:**
for EVERY dart `d : E × Bool`, `G.dartLeftPt d` is connected to `G.dartLeftPt (G.φ d)` by a
finite polygonal path in `ℝ² \ G.graphImage`. -/
theorem polyPath_dartLeftPt_φ (d : E × Bool) :
    G.PolyPathDisjoint (G.dartLeftPt d) (G.dartLeftPt (G.φ d)) := by
  set v := G.dartTarget d
  obtain ⟨r, hr, hsep, hlen⟩ := G.exists_vertex_ball v
  obtain ⟨hΔ_pos, hΔ_le, hu_eq, hempty⟩ := G.empty_sector_of_φ d
  set θ₁ := G.dartAngle (G.α d)
  set θ₂ := G.dartAngle (G.φ d)
  set Δθ := if θ₂ < θ₁ then θ₁ - θ₂ else θ₁ - θ₂ + 2 * Real.pi
  let α₀ := min (Δθ / 8) (Real.pi / 8)
  have hα0_pos : 0 < α₀ := lt_min (by positivity) (by positivity)
  have hα0_lt : α₀ < Real.pi / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hα0_le : α₀ ≤ Δθ / 8 := min_le_left _ _
  have hlen_d : r < G.dartLen d / 4 := by
    have h := hlen (G.α d) (G.dartVertex_α d)
    have heq : G.dartLen (G.α d) = G.dartLen d := by
      have hvel : G.dartVel (G.α d) = (-(G.dartVel d).1, -(G.dartVel d).2) := by
        unfold dartVel; rw [G.dartVertex_α, G.dartTarget_α]; unfold sub2; ext <;> ring
      have hvc : vecToComplex (G.dartVel (G.α d)) = -vecToComplex (G.dartVel d) := by
        rw [hvel]; apply Complex.ext <;> simp [vecToComplex]
      unfold dartLen; rw [hvc, norm_neg]
    rwa [heq] at h
  have hlen_φ : r < G.dartLen (G.φ d) / 4 := hlen (G.φ d) (G.dartVertex_φ d)
  -- Path 1: `dartLeftPt d` → `P + r unitVec (θ₁ - α₀)`
  have p1 := G.polyPath_dartLeftPt_to_end_sector d hr hlen_d hsep hα0_pos hα0_lt fun d' hd' k => by
    by_cases heq : G.dartAngle d' + 2 * Real.pi * k = θ₁
    · exact Or.inr heq
    · left; intro hm
      -- Shift by the same integer relating `θ₂ + Δθ` and `θ₁`
      by_cases hlt : θ₂ < θ₁
      · have hΔ : Δθ = θ₁ - θ₂ := if_pos hlt
        exact hempty d' hd' k ⟨by linarith [hm.1, hα0_le, hΔ],
          lt_of_le_of_ne (by linarith [hm.2, hΔ]) (fun h => heq (by linarith [hΔ]))⟩
      · have hΔ : Δθ = θ₁ - θ₂ + 2 * Real.pi := if_neg hlt
        have hk' := hempty d' hd' (k + 1)
        apply hk'; push_cast
        exact ⟨by linarith [hm.1, hα0_le, hΔ],
          lt_of_le_of_ne (by linarith [hm.2, hΔ]) (fun h => heq (by linarith [hΔ]))⟩
  -- Path 2: `P + r unitVec (θ₂ + α₀)` → `P + r unitVec (θ₂ + Δθ - α₀)` (= `P + r unitVec (θ₁ - α₀)`)
  have p2 := G.polyPath_sector_arc hr hsep (α := θ₂ + α₀) (β := θ₂ + Δθ - α₀)
    (by linarith) (by linarith) fun d' hd' k hm =>
      hempty d' hd' k ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hQ_eq : unitVec (θ₂ + Δθ - α₀) = unitVec (θ₁ - α₀) := by
    by_cases hlt : θ₂ < θ₁
    · have hΔ : Δθ = θ₁ - θ₂ := if_pos hlt
      rw [hΔ]; congr 1; ring
    · have hΔ : Δθ = θ₁ - θ₂ + 2 * Real.pi := if_neg hlt
      have : θ₂ + Δθ - α₀ = (θ₁ - α₀) + 2 * Real.pi * (1 : ℤ) := by rw [hΔ]; push_cast; ring
      rw [this, unitVec_add_two_pi_mul_int]
  rw [hQ_eq] at p2
  -- Path 3: `dartLeftPt (φ d)` → `P + r unitVec (θ₂ + α₀)`
  have p3 := G.polyPath_dartLeftPt_to_start_sector (G.φ d) hr hlen_φ
    (by simpa [G.dartVertex_φ d] using hsep) hα0_pos hα0_lt fun d' hd' k => by
      rw [G.dartVertex_φ d] at hd'
      by_cases heq : G.dartAngle d' + 2 * Real.pi * k = θ₂
      · exact Or.inr heq
      · left; intro hm
        exact hempty d' hd' k ⟨lt_of_le_of_ne hm.1 (Ne.symm heq), by linarith [hm.2, hα0_le]⟩
  rw [G.dartVertex_φ d] at p3
  exact (p1.trans (G.polyPathDisjoint_symm p2)).trans (G.polyPathDisjoint_symm p3)

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
