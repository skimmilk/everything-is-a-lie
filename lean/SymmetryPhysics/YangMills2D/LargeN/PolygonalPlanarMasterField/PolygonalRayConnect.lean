/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalOuterMatrix

/-!
# Ray-Casting Connectivity in `ℝ² \ G.graphImage`

Proves `polyPath_parallel_to_dartLeftPt` and the finite-representative ray-casting theorem
`exists_polyPath_to_dartLeftPt_or_east`: every point `p ∉ G.graphImage` connects via a broken line
in `ℝ² \ G.graphImage` either to `G.eastPt hne` or to `G.dartLeftPt d` for some dart `d`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- Every dart unit tangent vector has unit Euclidean norm. -/
lemma dartUnit_norm_sq (d : E × Bool) : (G.dartUnit d).1 ^ 2 + (G.dartUnit d).2 ^ 2 = 1 := by
  have hu : G.dartUnit d = unitVec (G.dartAngle d) :=
    unitTangent_eq_unitVec_tangentAngle (G.dartVel_ne_zero d)
  rw [hu]; unfold unitVec; exact Real.cos_sq_add_sin_sq _

/-- Auxiliary parallel slide: for any dart `d`, interior parameter `t₀ ∈ (0, 1)`, and positive
offset `ε` within the separation of the closed subsegment between `t₀` and `1/2` from all other
edges, `add2 (segPos A B t₀) (smul2 ε (G.leftNormal d))` connects to `G.dartLeftPt d`. -/
lemma polyPath_parallel_to_dartLeftPt (d : E × Bool) {t₀ ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ G.dartEps d)
    (hsep : ∀ s ∈ Set.Icc (min t₀ (1 / 2)) (max t₀ (1 / 2)),
      ∀ e : E, e ≠ d.1 → ∀ z ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)),
        ε ^ 2 < distSq (segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) s) z) :
    G.PolyPathDisjoint
      (add2 (segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) t₀) (smul2 ε (G.leftNormal d)))
      (G.dartLeftPt d) := by
  let A := G.pos (G.dartVertex d)
  let B := G.pos (G.dartTarget d)
  let p0 := add2 (segPos A B t₀) (smul2 ε (G.leftNormal d))
  let p1 := G.leftOffset d ε
  have hp1_eq : p1 = add2 (segPos A B (1 / 2)) (smul2 ε (G.leftNormal d)) := by
    unfold p1 leftOffset dartMid; rfl
  have hseg : G.PolyPathDisjoint p0 p1 := by
    refine PolyPathDisjoint.seg (Set.disjoint_right.mpr ?_)
    rintro q ⟨u, hu, rfl⟩ hqG
    rcases Set.mem_iUnion.mp hqG with ⟨e, hqe⟩
    let s := (1 - u) * t₀ + u * (1 / 2)
    have hs_mem : s ∈ Set.Icc (min t₀ (1 / 2)) (max t₀ (1 / 2)) := by
      constructor
      · dsimp only [s]; nlinarith [min_le_left t₀ (1 / 2), min_le_right t₀ (1 / 2), hu.1, hu.2]
      · dsimp only [s]; nlinarith [le_max_left t₀ (1 / 2), le_max_right t₀ (1 / 2), hu.1, hu.2]
    have hq_eq : segPos p0 p1 u = add2 (segPos A B s) (smul2 ε (G.leftNormal d)) := by
      rw [hp1_eq]; unfold p0 segPos add2 smul2; dsimp only [s]; ext <;> ring
    by_cases he : e = d.1
    · subst he
      rw [← G.closedSeg_dartSeg d] at hqe
      rcases hqe with ⟨w, _, hw⟩
      have hcr : cross2 (sub2 B A) (sub2 (segPos p0 p1 u) A) = ε * G.dartLen d := by
        rw [hq_eq]
        have hunit : G.dartUnit d =
            ((G.dartVel d).1 / G.dartLen d, (G.dartVel d).2 / G.dartLen d) := rfl
        have hlen_sq : (G.dartVel d).1 ^ 2 + (G.dartVel d).2 ^ 2 = G.dartLen d ^ 2 := by
          have h1 : G.dartLen d = ‖vecToComplex (G.dartVel d)‖ := rfl
          rw [h1, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
          simp [Complex.normSq_apply, vecToComplex]; ring
        have hpos_len : 0 < G.dartLen d := G.dartLen_pos d
        unfold leftNormal; rw [hunit]; dsimp only
        have hsub : sub2 (add2 (segPos A B s)
            (smul2 ε (-((G.dartVel d).2 / G.dartLen d), (G.dartVel d).1 / G.dartLen d))) A =
            (s * (G.dartVel d).1 - ε * (G.dartVel d).2 / G.dartLen d,
             s * (G.dartVel d).2 + ε * (G.dartVel d).1 / G.dartLen d) := by
          ext <;> (dsimp only [sub2, add2, segPos, smul2, dartVel, A, B]; ring)
        change cross2 (G.dartVel d) (sub2 (add2 (segPos A B s)
          (smul2 ε (-((G.dartVel d).2 / G.dartLen d), (G.dartVel d).1 / G.dartLen d))) A) = _
        rw [hsub]; unfold cross2
        have hcalc : (G.dartVel d).1 * (s * (G.dartVel d).2 + ε * (G.dartVel d).1 / G.dartLen d) -
            (G.dartVel d).2 * (s * (G.dartVel d).1 - ε * (G.dartVel d).2 / G.dartLen d) =
            ε * ((G.dartVel d).1 ^ 2 + (G.dartVel d).2 ^ 2) / G.dartLen d := by ring
        rw [hcalc, hlen_sq]; field_simp [hpos_len.ne']
      have hcr0 : cross2 (sub2 B A) (sub2 (segPos A B w) A) = 0 := by
        unfold cross2 sub2 segPos; ring
      rw [← hw] at hcr; linarith [mul_pos hε_pos (G.dartLen_pos d)]
    · have hsep_q := hsep s hs_mem e he _ hqe
      have hdist : distSq (segPos A B s) (segPos p0 p1 u) = ε ^ 2 := by
        rw [hq_eq]
        have hn1 : (G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2 = 1 := by
          have hu1 := G.dartUnit_norm_sq d
          unfold leftNormal; dsimp only; linarith
        unfold distSq add2 smul2
        have h1 : (segPos A B s).1 - ((segPos A B s).1 + ε * (G.leftNormal d).1) =
            -(ε * (G.leftNormal d).1) := by ring
        have h2 : (segPos A B s).2 - ((segPos A B s).2 + ε * (G.leftNormal d).2) =
            -(ε * (G.leftNormal d).2) := by ring
        rw [h1, h2]; nlinarith [hn1]
      linarith
  exact hseg.trans (G.polyPath_leftOffset_scale hε_pos hε_le (G.dartEps_pos d) le_rfl)

/-- **Finite-Representative Ray-Casting Lemma:** every point `p ∉ G.graphImage` connects via a
broken line in `ℝ² \ G.graphImage` either to `G.eastPt hne` or to `G.dartLeftPt d` for some dart `d`. -/
theorem exists_polyPath_to_dartLeftPt_or_east (hne : Nonempty E) {p : ℝ × ℝ}
    (hp : p ∉ G.graphImage) :
    G.PolyPathDisjoint p (G.eastPt hne) ∨ ∃ d : E × Bool, G.PolyPathDisjoint p (G.dartLeftPt d) := by
  classical
  -- Step 1: perturb `p.2` slightly inside a ball avoiding `G.graphImage` so `y'` avoids all vertex `y`-coords.
  obtain ⟨δ, hδ, hsep_p⟩ := exists_pos_sep_compact_closed isCompact_singleton G.isClosed_graphImage
    (Set.disjoint_singleton_left.mpr hp)
  have hinf : (Set.Ioo p.2 (p.2 + δ / 2)).Infinite := Set.Ioo_infinite (by linarith)
  let vyFinset : Finset ℝ := Finset.univ.image (fun v : V => (G.pos v).2)
  obtain ⟨y', hy'_mem, hy'_notV⟩ := hinf.exists_notMem_finset vyFinset
  have hy'_neV : ∀ v : V, (G.pos v).2 ≠ y' := fun v h =>
    hy'_notV (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, h⟩)
  let p' : ℝ × ℝ := (p.1, y')
  have hp_to_p' : G.PolyPathDisjoint p p' := by
    refine PolyPathDisjoint.seg (Set.disjoint_right.mpr ?_)
    rintro q ⟨t, ht, rfl⟩ hqG
    have hd : δ ^ 2 < distSq p (segPos p p' t) := hsep_p p rfl _ hqG
    have hd_lt : distSq p (segPos p p' t) < δ ^ 2 := by
      have h1 : (p.1 - (segPos p p' t).1) = 0 := by unfold segPos p'; ring
      have h2 : (p.2 - (segPos p p' t).2) = -t * (y' - p.2) := by unfold segPos p'; ring
      have hdiff_pos : 0 < y' - p.2 := by linarith [hy'_mem.1]
      have hdiff_lt : y' - p.2 < δ / 2 := by linarith [hy'_mem.2]
      have ht_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hsq_le : (-t * (y' - p.2)) ^ 2 ≤ (y' - p.2) ^ 2 := by
        have : (-t * (y' - p.2)) ^ 2 = t ^ 2 * (y' - p.2) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg (y' - p.2)]
      unfold distSq; rw [h1, h2]; nlinarith [hsq_le]
    linarith
  have hp'_not : p' ∉ G.graphImage := G.polyPathDisjoint_left_notMem (G.polyPathDisjoint_symm hp_to_p')
  let hitParam : E → ℝ := fun e =>
    (y' - (G.pos (G.src e)).2) / ((G.pos (G.tgt e)).2 - (G.pos (G.src e)).2)
  let hitX : E → ℝ := fun e => (segPos (G.pos (G.src e)) (G.pos (G.tgt e)) (hitParam e)).1
  let hitsEast : E → Prop := fun e =>
    ∃ x ≥ p'.1, (x, y') ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))
  have hhit_char : ∀ e : E, hitsEast e →
      0 < hitParam e ∧ hitParam e < 1 ∧ p'.1 < hitX e ∧
      segPos (G.pos (G.src e)) (G.pos (G.tgt e)) (hitParam e) = (hitX e, y') ∧
      (∀ x, (x, y') ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)) → x = hitX e) := by
    intro e ⟨x, hxp, t, ht, hteq⟩
    have hy_eq : (1 - t) * (G.pos (G.src e)).2 + t * (G.pos (G.tgt e)).2 = y' :=
      congrArg Prod.snd hteq
    have hdy_ne : (G.pos (G.tgt e)).2 - (G.pos (G.src e)).2 ≠ 0 := by
      intro h0
      have hsrc : (G.pos (G.src e)).2 = y' := by
        have hEq : (G.pos (G.tgt e)).2 = (G.pos (G.src e)).2 := by linarith
        rw [hEq] at hy_eq; linarith
      exact hy'_neV (G.src e) hsrc
    have ht_eq : t = hitParam e := by
      dsimp only [hitParam]; rw [eq_div_iff hdy_ne]; linarith
    have ht_pos : 0 < hitParam e := by
      rw [← ht_eq]; rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exfalso; exact hy'_neV (G.src e) (by linarith)
      · exact h0
    have ht_lt : hitParam e < 1 := by
      rw [← ht_eq]; rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exfalso; exact hy'_neV (G.tgt e) (by linarith)
      · exact h1
    have hseg_eq : segPos (G.pos (G.src e)) (G.pos (G.tgt e)) (hitParam e) = (hitX e, y') := by
      rw [← ht_eq, hteq]; exact Prod.ext (by dsimp only [hitX]; rw [← ht_eq, hteq]) rfl
    have hx_eq : x = hitX e := by
      have := congrArg Prod.fst hteq; rw [ht_eq] at this; exact this.symm
    have hxp_strict : p'.1 < hitX e := by
      rcases eq_or_lt_of_le (hx_eq ▸ hxp) with heq | hlt
      · exfalso; apply hp'_not
        exact Set.mem_iUnion.mpr ⟨e, ⟨hitParam e, ⟨ht_pos.le, ht_lt.le⟩, by
          rw [hseg_eq, ← heq]⟩⟩
      · exact hlt
    refine ⟨ht_pos, ht_lt, hxp_strict, hseg_eq, fun x₁ ⟨t₁, _, ht1⟩ => ?_⟩
    have hy1 : (1 - t₁) * (G.pos (G.src e)).2 + t₁ * (G.pos (G.tgt e)).2 = y' :=
      congrArg Prod.snd ht1
    have ht1_eq : t₁ = hitParam e := by dsimp only [hitParam]; rw [eq_div_iff hdy_ne]; linarith
    have := congrArg Prod.fst ht1; rw [ht1_eq] at this; exact this.symm
  let S_hit : Finset E := Finset.univ.filter hitsEast
  by_cases hS : S_hit.Nonempty
  · -- **Case B:** ray hits `G.graphImage`! Pick the first hit edge `e₀`.
    right
    obtain ⟨e₀, he₀_mem, he₀_min⟩ := S_hit.exists_min_image hitX hS
    have he₀_hit : hitsEast e₀ := (Finset.mem_filter.mp he₀_mem).2
    obtain ⟨ht0_pos, ht0_lt, hx0_gt, hseg0, _⟩ := hhit_char e₀ he₀_hit
    have hray_free : ∀ x, p'.1 ≤ x → x < hitX e₀ → (x, y') ∉ G.graphImage := by
      intro x hlo hhi hmem
      rcases Set.mem_iUnion.mp hmem with ⟨e, hxe⟩
      have he_hit : hitsEast e := ⟨x, hlo, hxe⟩
      have he_mem : e ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_hit⟩
      have hx_eq := (hhit_char e he_hit).2.2.2.2 x hxe
      have hle := he₀_min e he_mem
      linarith
    have hdy_ne : (G.pos (G.tgt e₀)).2 ≠ (G.pos (G.src e₀)).2 := by
      intro h0
      have h2 := congrArg Prod.snd hseg0
      unfold segPos at h2; dsimp only at h2
      rw [h0] at h2; exact hy'_neV (G.src e₀) (by linarith)
    let dir : Bool := decide ((G.pos (G.src e₀)).2 < (G.pos (G.tgt e₀)).2)
    let d : E × Bool := (e₀, dir)
    let A := G.pos (G.dartVertex d)
    let B := G.pos (G.dartTarget d)
    let t₀ : ℝ := if dir then hitParam e₀ else 1 - hitParam e₀
    have hAB_y : A.2 < B.2 := by
      dsimp only [A, B, d, dartVertex, dartTarget, dir]
      by_cases hlt : (G.pos (G.src e₀)).2 < (G.pos (G.tgt e₀)).2
      · simp [hlt]
      · have hgt : (G.pos (G.tgt e₀)).2 < (G.pos (G.src e₀)).2 :=
          lt_of_le_of_ne (le_of_not_gt hlt) hdy_ne
        simp [hlt, hgt]
    have ht0_Ioo : 0 < t₀ ∧ t₀ < 1 := by
      dsimp only [t₀]; split_ifs <;> constructor <;> linarith
    have hseg_d : segPos A B t₀ = (hitX e₀, y') := by
      dsimp only [A, B, d, dartVertex, dartTarget, t₀]
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hseg0]; unfold segPos; ext <;> ring
      · simp only [↓reduceIte]; exact hseg0
    let a_min : ℝ := min t₀ (1 / 2) / 2
    let a_max : ℝ := (1 + max t₀ (1 / 2)) / 2
    have hamin_pos : 0 < a_min := by
      dsimp only [a_min]; have : 0 < min t₀ (1 / 2) := lt_min ht0_Ioo.1 (by norm_num); linarith
    have hamax_lt : a_max < 1 := by
      dsimp only [a_max]; have : max t₀ (1 / 2) < 1 := max_lt ht0_Ioo.2 (by norm_num); linarith
    have hamin_lt_t0 : a_min < t₀ := by dsimp only [a_min]; linarith [min_le_left t₀ (1 / 2)]
    have ht0_lt_amax : t₀ < a_max := by dsimp only [a_max]; linarith [le_max_left t₀ (1 / 2)]
    have hamin_lt_half : a_min < 1 / 2 := by dsimp only [a_min]; linarith [min_le_right t₀ (1 / 2)]
    have hhalf_lt_amax : 1 / 2 < a_max := by dsimp only [a_max]; linarith [le_max_right t₀ (1 / 2)]
    let K := closedSeg (segPos A B a_min) (segPos A B a_max)
    let C_other : Set (ℝ × ℝ) := ⋃ e ∈ (Finset.univ.erase e₀ : Finset E),
      closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))
    have hC_closed : IsClosed C_other :=
      (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
    have hK_disj : Disjoint K C_other := by
      rw [Set.disjoint_left]; rintro q ⟨u, hu, rfl⟩ hqC
      have hqo : segPos (segPos A B a_min) (segPos A B a_max) u ∈
          openSeg (G.pos (G.src e₀)) (G.pos (G.tgt e₀)) := by
        change _ ∈ openSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1))
        rw [← G.openSeg_dartSeg d]
        refine ⟨(1 - u) * a_min + u * a_max, ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩, ?_⟩
        unfold segPos; ext <;> ring
      rcases Set.mem_iUnion₂.mp hqC with ⟨e, he, ⟨w, hw, hweq⟩⟩
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      rcases eq_or_lt_of_le hw.1 with rfl | hw0
      · rw [segPos_zero] at hweq; exact G.seg_disjoint_vert e₀ (G.src e) (hweq ▸ hqo)
      · rcases eq_or_lt_of_le hw.2 with rfl | hw1
        · rw [segPos_one] at hweq; exact G.seg_disjoint_vert e₀ (G.tgt e) (hweq ▸ hqo)
        · exact Set.disjoint_left.mp (G.seg_disjoint_seg hne) ⟨w, ⟨hw0, hw1⟩, hweq⟩ hqo
    obtain ⟨δ₁, hδ₁, hK_sep⟩ := exists_pos_sep_compact_closed (isCompact_closedSeg _ _) hC_closed hK_disj
    let u := G.dartUnit d
    have hu2_pos : 0 < u.2 := by
      change 0 < (B.2 - A.2) / G.dartLen d
      exact div_pos (by linarith) (G.dartLen_pos d)
    have hu_sq : u.1 ^ 2 + u.2 ^ 2 = 1 := G.dartUnit_norm_sq d
    let margin := min (t₀ - a_min) (a_max - t₀)
    have hmargin_pos : 0 < margin := lt_min (by linarith) (by linarith)
    let ε := min (min (G.dartEps d) (δ₁ / 2))
      (min (u.2 * (hitX e₀ - p'.1) / 2) (u.2 * G.dartLen d * margin / (2 * (|u.1| + 1))))
    have hε_pos : 0 < ε := lt_min
      (lt_min (G.dartEps_pos d) (by positivity))
      (lt_min (div_pos (mul_pos hu2_pos (by linarith)) two_pos)
        (div_pos (mul_pos (mul_pos hu2_pos (G.dartLen_pos d)) hmargin_pos) (by positivity)))
    have hε_le_dart : ε ≤ G.dartEps d := (min_le_left _ _).trans (min_le_left _ _)
    have hε_lt_δ1 : ε < δ₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ₁)
    have hε_ray : ε / u.2 < hitX e₀ - p'.1 := by
      have hle : ε ≤ u.2 * (hitX e₀ - p'.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_lt_iff₀ hu2_pos]; linarith [mul_pos hu2_pos (show 0 < hitX e₀ - p'.1 by linarith)]
    let t' : ℝ := t₀ - ε * u.1 / (u.2 * G.dartLen d)
    have ht'_bounds : a_min ≤ t' ∧ t' ≤ a_max := by
      have hle : ε ≤ u.2 * G.dartLen d * margin / (2 * (|u.1| + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos : 0 < u.2 * G.dartLen d := mul_pos hu2_pos (G.dartLen_pos d)
      have habs : |ε * u.1 / (u.2 * G.dartLen d)| < margin := by
        rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
        have h1 : ε * (2 * (|u.1| + 1)) ≤ u.2 * G.dartLen d * margin := by
          rwa [le_div_iff₀ (by positivity)] at hle
        nlinarith [abs_nonneg u.1, hε_pos]
      rcases abs_lt.mp habs with ⟨h1, h2⟩
      exact ⟨by dsimp only [t']; linarith [min_le_left (t₀ - a_min) (a_max - t₀)],
        by dsimp only [t']; linarith [min_le_right (t₀ - a_min) (a_max - t₀)]⟩
    let w : ℝ × ℝ := (hitX e₀ - ε / u.2, y')
    have hw_eq : w = add2 (segPos A B t') (smul2 ε (G.leftNormal d)) := by
      have hBA : (B.1 - A.1, B.2 - A.2) = (G.dartLen d * u.1, G.dartLen d * u.2) := by
        have h1 : u.1 = (B.1 - A.1) / G.dartLen d := rfl
        have h2 : u.2 = (B.2 - A.2) / G.dartLen d := rfl
        rw [h1, h2]; ext <;> field_simp [(G.dartLen_pos d).ne']
      have hBA1 : B.1 - A.1 = G.dartLen d * u.1 := congrArg Prod.fst hBA
      have hBA2 : B.2 - A.2 = G.dartLen d * u.2 := congrArg Prod.snd hBA
      have hseg_t' : segPos A B t' =
          ((hitX e₀) - (ε * u.1 / u.2) * u.1, y' - (ε * u.1 / u.2) * u.2) := by
        have h1 : (1 - t₀) * A.1 + t₀ * B.1 = hitX e₀ := congrArg Prod.fst hseg_d
        have h2 : (1 - t₀) * A.2 + t₀ * B.2 = y' := congrArg Prod.snd hseg_d
        unfold segPos; dsimp only [t']
        ext <;> dsimp only
        · have : (1 - (t₀ - ε * u.1 / (u.2 * G.dartLen d))) * A.1 +
              (t₀ - ε * u.1 / (u.2 * G.dartLen d)) * B.1 =
              ((1 - t₀) * A.1 + t₀ * B.1) - (ε * u.1 / (u.2 * G.dartLen d)) * (B.1 - A.1) := by ring
          rw [this, h1, hBA1]; field_simp [(G.dartLen_pos d).ne', hu2_pos.ne']
        · have : (1 - (t₀ - ε * u.1 / (u.2 * G.dartLen d))) * A.2 +
              (t₀ - ε * u.1 / (u.2 * G.dartLen d)) * B.2 =
              ((1 - t₀) * A.2 + t₀ * B.2) - (ε * u.1 / (u.2 * G.dartLen d)) * (B.2 - A.2) := by ring
          rw [this, h2, hBA2]; field_simp [(G.dartLen_pos d).ne', hu2_pos.ne']
      rw [hseg_t']; unfold w add2 smul2 leftNormal
      ext
      · change hitX e₀ - ε / u.2 = hitX e₀ - ε * u.1 / u.2 * u.1 + ε * (-u.2)
        have hcalc : (hitX e₀ - ε * u.1 / u.2 * u.1 + ε * (-u.2)) - (hitX e₀ - ε / u.2) =
            ε * (1 - (u.1 ^ 2 + u.2 ^ 2)) / u.2 := by field_simp [hu2_pos.ne']; ring
        rw [hu_sq] at hcalc; simp only [sub_self, mul_zero, zero_div] at hcalc; linarith
      · change y' = y' - ε * u.1 / u.2 * u.2 + ε * u.1
        field_simp [hu2_pos.ne']; ring
    have hp'_to_w : G.PolyPathDisjoint p' w := by
      refine PolyPathDisjoint.seg (Set.disjoint_right.mpr ?_)
      rintro q ⟨s, hs, rfl⟩ hqG
      have hq_eq : segPos p' w s = ((1 - s) * p'.1 + s * (hitX e₀ - ε / u.2), y') := by
        unfold segPos p' w; ext <;> ring
      rw [hq_eq] at hqG
      have hlo : p'.1 ≤ (1 - s) * p'.1 + s * (hitX e₀ - ε / u.2) := by nlinarith [hs.1, hε_ray]
      have hhi : (1 - s) * p'.1 + s * (hitX e₀ - ε / u.2) < hitX e₀ := by
        have hpos_step : 0 < ε / u.2 := div_pos hε_pos hu2_pos
        nlinarith [hs.1, hs.2, hε_ray, hpos_step]
      exact hray_free _ hlo hhi hqG
    have hw_to_d : G.PolyPathDisjoint w (G.dartLeftPt d) := by
      rw [hw_eq]
      refine G.polyPath_parallel_to_dartLeftPt d hε_pos hε_le_dart ?_
      intro s hs e he z hz
      have hsK : segPos A B s ∈ K := by
        have hlo : a_min ≤ s := le_trans (le_min ht'_bounds.1 hamin_lt_half.le) hs.1
        have hhi : s ≤ a_max := le_trans hs.2 (max_le ht'_bounds.2 hhalf_lt_amax.le)
        refine ⟨(s - a_min) / (a_max - a_min),
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        unfold segPos; ext <;> (field_simp [show a_max - a_min ≠ 0 by linarith]; ring)
      have hzC : z ∈ C_other := Set.mem_iUnion₂.mpr ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, hz⟩
      have hsep_z := hK_sep _ hsK _ hzC
      nlinarith
    exact ⟨d, (hp_to_p'.trans hp'_to_w).trans hw_to_d⟩
  · -- **Case A:** East ray misses all edges! Connect `p'` to `G.eastPt hne`.
    left
    have hray_free : ∀ x, p'.1 ≤ x → (x, y') ∉ G.graphImage := by
      intro x hx hmem
      rcases Set.mem_iUnion.mp hmem with ⟨e, hxe⟩
      exact hS ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ⟨x, hx, hxe⟩⟩⟩
    have heast_free : ∀ q : ℝ × ℝ, (G.eastPt hne).1 ≤ q.1 → q ∉ G.graphImage := by
      intro q hqx hmem
      rcases Set.mem_iUnion.mp hmem with ⟨e, t, ht, hteq⟩
      have hxs : (G.pos (G.src e)).1 ≤ (G.pos (G.rightmostVertex hne)).1 := by
        rcases G.rightmostVertex_spec hne (G.src e) with h | ⟨h, _⟩ <;> linarith
      have hxt : (G.pos (G.tgt e)).1 ≤ (G.pos (G.rightmostVertex hne)).1 := by
        rcases G.rightmostVertex_spec hne (G.tgt e) with h | ⟨h, _⟩ <;> linarith
      have hq1 : q.1 = (1 - t) * (G.pos (G.src e)).1 + t * (G.pos (G.tgt e)).1 :=
        (congrArg Prod.fst hteq).symm
      have hq_le : q.1 ≤ (G.pos (G.rightmostVertex hne)).1 := by nlinarith [ht.1, ht.2]
      have heast_gt : (G.pos (G.rightmostVertex hne)).1 < (G.eastPt hne).1 := by
        unfold eastPt add2; dsimp only; linarith
      linarith
    let X := max p'.1 (G.eastPt hne).1
    let q₁ : ℝ × ℝ := (X, y')
    let q₂ : ℝ × ℝ := (X, (G.eastPt hne).2)
    have h1 : G.PolyPathDisjoint p' q₁ := PolyPathDisjoint.seg (Set.disjoint_right.mpr fun q ⟨t, ht, hq⟩ hG => by
      have hq' : q = ((1 - t) * p'.1 + t * X, y') := by rw [← hq]; unfold segPos p' q₁; ext <;> ring
      rw [hq'] at hG
      exact hray_free _ (by nlinarith [ht.1, le_max_left p'.1 (G.eastPt hne).1]) hG)
    have h2 : G.PolyPathDisjoint q₁ q₂ := PolyPathDisjoint.seg (Set.disjoint_right.mpr fun q ⟨t, _, hq⟩ hG => by
      have hq1 : q.1 = X := by rw [← hq]; unfold segPos q₁ q₂; ring
      exact heast_free q (by rw [hq1]; exact le_max_right _ _) hG)
    have h3 : G.PolyPathDisjoint q₂ (G.eastPt hne) := PolyPathDisjoint.seg (Set.disjoint_right.mpr fun q ⟨t, ht, hq⟩ hG => by
      have hq1 : q.1 = (1 - t) * X + t * (G.eastPt hne).1 := by rw [← hq]; unfold segPos q₂; ring
      exact heast_free q (by rw [hq1]; nlinarith [ht.1, ht.2, le_max_right p'.1 (G.eastPt hne).1]) hG)
    exact ((hp_to_p'.trans h1).trans h2).trans h3

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
