/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.StraightLineGraph

/-!
# Polygonal Complement Paths, Empty-Sector Transitions, and Exact Face-Winding Matrix

For any finite planar straight-line graph `G : StraightLineGraph V E`:

1. **Complement Polygonal Paths (`PolyPathDisjoint`):**
   finite broken-line paths avoiding `G.graphImage`, proving both:
   - exact invariance `walkWind W p = walkWind W q` for every closed polygonal walk `W` in `G`, and
   - topological path-connectedness `JoinedIn G.graphImageᶜ p q`.
2. **Canonical Left-Offset Points (`dartLeftPt`) and Empty-Sector Path Lemma (`polyPath_dartLeftPt_φ`):**
   connects `G.dartLeftPt d` to `G.dartLeftPt (G.φ d)` via an explicit broken-line path in
   `ℝ² \ G.graphImage` passing through the empty clockwise angular sector at `dartTarget d`.
3. **Exact Face-Winding Matrix (`faceWind_dartLeftPt_eq`) and Non-Bridge Separation:**
   constructs the canonical outer face `outerFace` at the lexicographically rightmost vertex,
   proves `G.faceWind g (G.dartLeftPt d) = δ_{g, faceOf d} - δ_{g, outerFace}` for all faces `g`
   and darts `d`, and deduces that any non-bridge edge separates two distinct faces.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-! ### 1. Polygonal Paths in `ℝ² \ G.graphImage` -/

/-- Inductive relation of reachability by a finite polygonal path disjoint from `G.graphImage`. -/
inductive PolyPathDisjoint : ℝ × ℝ → ℝ × ℝ → Prop
  | refl (p : ℝ × ℝ) (hp : p ∉ G.graphImage) : PolyPathDisjoint p p
  | seg {p q : ℝ × ℝ} (h : Disjoint G.graphImage (closedSeg p q)) : PolyPathDisjoint p q
  | trans {p q r : ℝ × ℝ} : PolyPathDisjoint p q → PolyPathDisjoint q r → PolyPathDisjoint p r

lemma polyPathDisjoint_symm {p q : ℝ × ℝ} (h : G.PolyPathDisjoint p q) :
    G.PolyPathDisjoint q p := by
  induction h with
  | refl p hp => exact PolyPathDisjoint.refl p hp
  | seg h => exact PolyPathDisjoint.seg (by rwa [closedSeg_symm])
  | trans _ _ ih1 ih2 => exact PolyPathDisjoint.trans ih2 ih1

lemma polyPathDisjoint_left_notMem {p q : ℝ × ℝ} (h : G.PolyPathDisjoint p q) :
    p ∉ G.graphImage := by
  induction h with
  | refl _ hp => exact hp
  | seg h => exact fun hp => Set.disjoint_left.mp h hp (left_mem_closedSeg _ _)
  | trans _ _ ih1 _ => exact ih1

lemma polyPathDisjoint_right_notMem {p q : ℝ × ℝ} (h : G.PolyPathDisjoint p q) :
    q ∉ G.graphImage :=
  G.polyPathDisjoint_left_notMem (G.polyPathDisjoint_symm h)

/-- Every `PolyPathDisjoint G p q` yields a continuous path in `G.graphImageᶜ`. -/
theorem joinedIn_of_polyPathDisjoint {p q : ℝ × ℝ} (h : G.PolyPathDisjoint p q) :
    JoinedIn G.graphImageᶜ p q := by
  induction h with
  | refl p hp => exact JoinedIn.refl hp
  | @seg p q h =>
    refine ⟨{ toFun := fun t => segPos p q t.1
              continuous_toFun := by unfold segPos; fun_prop
              source' := segPos_zero p q
              target' := segPos_one p q }, fun t => ?_⟩
    exact fun hmem => Set.disjoint_left.mp h hmem ⟨t.1, t.2, rfl⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `walkWind W` is constant along any `PolyPathDisjoint` path whenever all segments of `W` lie
inside `G.graphImage`. -/
theorem walkWind_eq_of_polyPathDisjoint {W : List ((ℝ × ℝ) × (ℝ × ℝ))} (hW : IsClosedSegWalk W)
    (hsub : ∀ s ∈ W, closedSeg s.1 s.2 ⊆ G.graphImage)
    {p q : ℝ × ℝ} (hpath : G.PolyPathDisjoint p q) :
    walkWind W p = walkWind W q := by
  induction hpath with
  | refl _ _ => rfl
  | seg h =>
    exact (walkWind_eq_of_disjoint_seg hW fun s hs => h.mono_left (hsub s hs)).symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every `G.faceWind f` is constant along any `PolyPathDisjoint` path. -/
theorem faceWind_eq_of_polyPathDisjoint (f : G.Face) {p q : ℝ × ℝ}
    (hpath : G.PolyPathDisjoint p q) : G.faceWind f p = G.faceWind f q := by
  obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
  rw [G.faceWind_eq_walkWind_orbitList, G.faceWind_eq_walkWind_orbitList]
  refine G.walkWind_eq_of_polyPathDisjoint (G.isClosedSegWalk_orbitList d) ?_ hpath
  intro s hs
  rcases List.mem_map.mp hs with ⟨d', _, rfl⟩
  change closedSeg (G.pos (G.dartVertex d')) (G.pos (G.dartTarget d')) ⊆ G.graphImage
  rw [G.closedSeg_dartSeg d']
  exact Set.subset_iUnion (fun e => closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))) d'.1

/-! ### 2. Euclidean Distance Helpers and Canonical Left-Offset Points -/

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

lemma distSq_nonneg (a b : ℝ × ℝ) : 0 ≤ distSq a b := by unfold distSq; positivity

lemma distSq_eq_zero_iff (a b : ℝ × ℝ) : distSq a b = 0 ↔ a = b := by
  unfold distSq
  constructor
  · intro h
    have h1 : (a.1 - b.1) ^ 2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    have h2 : (a.2 - b.2) ^ 2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
  · rintro rfl; simp

/-- Positive distance separation from a compact set `K` to a disjoint closed set `C`. -/
lemma exists_pos_sep_compact_closed {K C : Set (ℝ × ℝ)} (hK : IsCompact K) (hC : IsClosed C)
    (hdisj : Disjoint K C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ q ∈ C, δ ^ 2 < distSq p q := by
  classical
  by_cases hne : K.Nonempty
  · have hopen : IsOpen Cᶜ := hC.isOpen_compl
    have hsub : K ⊆ Cᶜ := fun p hp hq => Set.disjoint_left.mp hdisj hp hq
    have hball : ∀ p ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ q ∈ C, r ^ 2 < distSq p q := by
      intro p hp
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p (hsub hp)
      refine ⟨r / 2, by positivity, fun q hq => ?_⟩
      by_contra hle; push Not at hle
      have hdist : dist q p < r := by
        rw [Prod.dist_eq, max_lt_iff]
        have h1 : |q.1 - p.1| ≤ r / 2 := by
          have : (q.1 - p.1) ^ 2 ≤ (r / 2) ^ 2 := by
            unfold distSq at hle; nlinarith [sq_nonneg (p.2 - q.2)]
          have hab := sq_le_sq.mp this
          rwa [abs_of_pos (show 0 < r / 2 by positivity)] at hab
        have h2 : |q.2 - p.2| ≤ r / 2 := by
          have : (q.2 - p.2) ^ 2 ≤ (r / 2) ^ 2 := by
            unfold distSq at hle; nlinarith [sq_nonneg (p.1 - q.1)]
          have hab := sq_le_sq.mp this
          rwa [abs_of_pos (show 0 < r / 2 by positivity)] at hab
        exact ⟨lt_of_le_of_lt (by simpa [Real.dist_eq] using h1) (by linarith),
          lt_of_le_of_lt (by simpa [Real.dist_eq] using h2) (by linarith)⟩
      exact hball hdist hq
    let U : (p : ℝ × ℝ) → Set (ℝ × ℝ) := fun p =>
      if hp : p ∈ K then
        let r := Classical.choose (hball p hp)
        { x : ℝ × ℝ | distSq x p < (r / 2) ^ 2 }
      else ∅
    have hU_open : ∀ p : ℝ × ℝ, IsOpen (U p) := by
      intro p; dsimp only [U]
      split_ifs with hp
      · exact isOpen_lt (by unfold distSq; fun_prop) continuous_const
      · exact isOpen_empty
    have hU_cov : K ⊆ ⋃ p ∈ K, U p := by
      intro p hp
      refine Set.mem_biUnion hp ?_
      dsimp only [U]; rw [dif_pos hp]
      have hr := (Classical.choose_spec (hball p hp)).1
      simp only [Set.mem_ofPred_eq, distSq, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      positivity
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image (fun p _ => hU_open p) hU_cov
    let s : Finset (ℝ × ℝ) := ht_fin.toFinset
    have hs_sub : ∀ p ∈ s, p ∈ K := fun p hp => ht_sub (ht_fin.mem_toFinset.mp hp)
    have hs_ne : s.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht_cov hp₀)
      exact ⟨p, ht_fin.mem_toFinset.mpr hp⟩
    let rad : (p : ℝ × ℝ) → ℝ := fun p =>
      if hp : p ∈ K then Classical.choose (hball p hp) / 2 else 1
    have hrad_pos : ∀ p ∈ s, 0 < rad p := fun p hp => by
      dsimp only [rad]; rw [dif_pos (hs_sub p hp)]
      exact half_pos (Classical.choose_spec (hball p (hs_sub p hp))).1
    let δ := s.inf' hs_ne rad / 2
    have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff hs_ne).mpr hrad_pos)
    refine ⟨δ, hδ_pos, fun x hx q hq => ?_⟩
    obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    have hpK : p ∈ K := ht_sub hpt
    dsimp only [U] at hxp; rw [dif_pos hpK] at hxp
    set r := Classical.choose (hball p hpK)
    have hr_pos : 0 < r := (Classical.choose_spec (hball p hpK)).1
    have hq_far : r ^ 2 < distSq p q := (Classical.choose_spec (hball p hpK)).2 q hq
    have hδ_le : δ ≤ r / 4 := by
      have h1 : s.inf' hs_ne rad ≤ rad p := Finset.inf'_le rad (ht_fin.mem_toFinset.mpr hpt)
      dsimp only [rad] at h1; rw [dif_pos hpK] at h1
      dsimp only [δ]; linarith
    -- Triangle inequality: `r < ‖p - q‖ ≤ ‖p - x‖ + ‖x - q‖ < r/2 + ‖x - q‖`, so `‖x - q‖ > r/2 > δ`
    have htri : (Real.sqrt (distSq p q)) ≤ Real.sqrt (distSq x p) + Real.sqrt (distSq x q) := by
      have hsq : distSq p q ≤ (Real.sqrt (distSq x p) + Real.sqrt (distSq x q)) ^ 2 := by
        have hcs : ((x.1 - p.1) * (q.1 - x.1) + (x.2 - p.2) * (q.2 - x.2)) ^ 2 ≤
            distSq x p * distSq x q := by
          unfold distSq
          have : 0 ≤ ((x.1 - p.1) * (q.2 - x.2) - (x.2 - p.2) * (q.1 - x.1)) ^ 2 := sq_nonneg _
          nlinarith
        have hab : (x.1 - p.1) * (q.1 - x.1) + (x.2 - p.2) * (q.2 - x.2) ≤
            Real.sqrt (distSq x p) * Real.sqrt (distSq x q) := by
          rw [← Real.sqrt_mul (distSq_nonneg x p)]
          exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
        have hident : distSq p q = distSq x p + distSq x q +
            2 * ((x.1 - p.1) * (q.1 - x.1) + (x.2 - p.2) * (q.2 - x.2)) := by
          unfold distSq; ring
        rw [add_sq, Real.sq_sqrt (distSq_nonneg x p), Real.sq_sqrt (distSq_nonneg x q), hident]
        linarith
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    have hs1 : r < Real.sqrt (distSq p q) := (Real.lt_sqrt hr_pos.le).mpr hq_far
    have hs2 : Real.sqrt (distSq x p) < r / 2 :=
      (Real.sqrt_lt' (by positivity)).mpr (by simpa [Set.mem_ofPred_eq] using hxp)
    have hs3 : δ < Real.sqrt (distSq x q) := by linarith
    have hsq3 : δ ^ 2 < (Real.sqrt (distSq x q)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (distSq_nonneg x q)] at hsq3
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun p hp => by rw [hne] at hp; exact False.elim hp⟩

/-- Midpoint of dart `d`. -/
def dartMid (d : E × Bool) : ℝ × ℝ :=
  segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) (1 / 2)

/-- Outgoing Euclidean norm `‖dartVel d‖ > 0`. -/
def dartLen (d : E × Bool) : ℝ := ‖vecToComplex (G.dartVel d)‖

lemma dartLen_pos (d : E × Bool) : 0 < G.dartLen d :=
  norm_pos_iff.mpr (vecToComplex_ne_zero (G.dartVel_ne_zero d))

lemma dartLen_sq (d : E × Bool) : (G.dartLen d) ^ 2 = (G.dartVel d).1 ^ 2 + (G.dartVel d).2 ^ 2 := by
  unfold dartLen vecToComplex
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

/-- Outgoing unit direction vector of dart `d`. -/
def dartUnit (d : E × Bool) : ℝ × ℝ := unitTangent (G.dartVel d)

/-- Left unit normal (rotated `90°` counterclockwise from `dartUnit d`). -/
def leftNormal (d : E × Bool) : ℝ × ℝ := (-(G.dartUnit d).2, (G.dartUnit d).1)

/-- Point offset by `ε` to the left of the midpoint of dart `d`. -/
def leftOffset (d : E × Bool) (ε : ℝ) : ℝ × ℝ :=
  add2 (G.dartMid d) (smul2 ε (G.leftNormal d))

lemma dartMid_α (d : E × Bool) : G.dartMid (G.α d) = G.dartMid d := by
  unfold dartMid; rw [G.dartVertex_α, G.dartTarget_α, ← segPos_symm]
  congr 1; norm_num

lemma leftNormal_α (d : E × Bool) :
    G.leftNormal (G.α d) = (-(G.leftNormal d).1, -(G.leftNormal d).2) := by
  have hvel : G.dartVel (G.α d) = (-(G.dartVel d).1, -(G.dartVel d).2) := by
    unfold dartVel; rw [G.dartVertex_α, G.dartTarget_α]; unfold sub2; ext <;> ring
  have hvc : vecToComplex (G.dartVel (G.α d)) = -vecToComplex (G.dartVel d) := by
    rw [hvel]; apply Complex.ext <;> simp [vecToComplex]
  unfold leftNormal dartUnit unitTangent
  rw [hvc, norm_neg, hvel]
  ext <;> simp [neg_div]

lemma leftNormal_norm_sq (d : E × Bool) :
    (G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2 = 1 := by
  have hlen := G.dartLen_pos d
  have hsq := G.dartLen_sq d
  simp only [leftNormal, dartUnit, unitTangent]
  change (-((G.dartVel d).2 / G.dartLen d)) ^ 2 + ((G.dartVel d).1 / G.dartLen d) ^ 2 = 1
  field_simp [hlen.ne']; linarith

lemma cross2_dartVel_leftNormal (d : E × Bool) :
    cross2 (G.dartVel d) (G.leftNormal d) = G.dartLen d := by
  have hlen := G.dartLen_pos d
  have hsq := G.dartLen_sq d
  simp only [cross2, leftNormal, dartUnit, unitTangent]
  change (G.dartVel d).1 * ((G.dartVel d).1 / G.dartLen d) -
    (G.dartVel d).2 * (-((G.dartVel d).2 / G.dartLen d)) = G.dartLen d
  field_simp [hlen.ne']; linarith

lemma distSq_leftOffset_dartMid (d : E × Bool) (ε : ℝ) :
    distSq (G.leftOffset d ε) (G.dartMid d) = ε ^ 2 := by
  have hn := G.leftNormal_norm_sq d
  unfold distSq leftOffset add2 smul2
  have : ((G.dartMid d).1 + ε * (G.leftNormal d).1 - (G.dartMid d).1) ^ 2 +
      ((G.dartMid d).2 + ε * (G.leftNormal d).2 - (G.dartMid d).2) ^ 2 =
      ε ^ 2 * ((G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2) := by ring
  rw [this, hn, mul_one]

/-- Positive separation radius around the midpoint of edge `e` avoiding all other edges. -/
lemma exists_edgeMid_sep (e : E) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ e' : E, e' ≠ e → ∀ q ∈ closedSeg (G.pos (G.src e')) (G.pos (G.tgt e')),
        δ ^ 2 < distSq (G.dartMid (e, true)) q := by
  let C : Set (ℝ × ℝ) := ⋃ e' ∈ (Finset.univ.erase e : Finset E),
    closedSeg (G.pos (G.src e')) (G.pos (G.tgt e'))
  have hC_closed : IsClosed C :=
    (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
  have hnot : G.dartMid (e, true) ∉ C := by
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨e', he', hq⟩
    have hne : e' ≠ e := Finset.ne_of_mem_erase he'
    rcases hq with ⟨t, ht, hteq⟩
    have hmid_open : G.dartMid (e, true) ∈ openSeg (G.pos (G.src e)) (G.pos (G.tgt e)) :=
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [segPos_zero] at hteq; exact G.seg_disjoint_vert e (G.src e') (hteq ▸ hmid_open)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [segPos_one] at hteq; exact G.seg_disjoint_vert e (G.tgt e') (hteq ▸ hmid_open)
      · exact Set.disjoint_left.mp (G.seg_disjoint_seg hne) ⟨t, ⟨ht0, ht1⟩, hteq⟩ hmid_open
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_compact_closed isCompact_singleton hC_closed
    (Set.disjoint_singleton_left.mpr hnot)
  exact ⟨δ, hδ, fun e' he' q hq => hsep _ rfl q (Set.mem_biUnion (Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩) hq)⟩

/-- Canonical positive left-offset distance for dart `d` (depends only on the underlying edge `d.1`). -/
def dartEps (d : E × Bool) : ℝ :=
  Classical.choose (G.exists_edgeMid_sep d.1) / 2

lemma dartEps_pos (d : E × Bool) : 0 < G.dartEps d :=
  half_pos (Classical.choose_spec (G.exists_edgeMid_sep d.1)).1

lemma dartEps_α (d : E × Bool) : G.dartEps (G.α d) = G.dartEps d := rfl

lemma dartMid_eq_edgeMid (d : E × Bool) : G.dartMid d = G.dartMid (d.1, true) := by
  rcases d with ⟨e, b⟩; cases b
  · exact G.dartMid_α (e, true)
  · rfl

/-- Canonical point in `ℝ² \ G.graphImage` just to the left of dart `d`'s midpoint. -/
def dartLeftPt (d : E × Bool) : ℝ × ℝ := G.leftOffset d (G.dartEps d)

lemma leftOffset_notMem_closedSeg_self {d : E × Bool} {ε : ℝ} (hε : 0 < ε) :
    G.leftOffset d ε ∉ closedSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1)) := by
  rw [← G.closedSeg_dartSeg d]
  rintro ⟨t, _, ht⟩
  have hc : cross2 (G.dartVel d) (sub2 (G.leftOffset d ε) (G.pos (G.dartVertex d))) =
      ε * G.dartLen d := by
    have h1 : sub2 (G.leftOffset d ε) (G.pos (G.dartVertex d)) =
        add2 (smul2 (1 / 2) (G.dartVel d)) (smul2 ε (G.leftNormal d)) := by
      unfold leftOffset dartMid segPos add2 smul2 dartVel sub2; ext <;> ring
    rw [h1]
    have hlin : cross2 (G.dartVel d) (add2 (smul2 (1 / 2) (G.dartVel d)) (smul2 ε (G.leftNormal d))) =
        ε * cross2 (G.dartVel d) (G.leftNormal d) := by
      unfold cross2 add2 smul2; ring
    rw [hlin, G.cross2_dartVel_leftNormal d]
  have h0 : cross2 (G.dartVel d) (sub2 (G.leftOffset d ε) (G.pos (G.dartVertex d))) = 0 := by
    rw [← ht]; unfold cross2 dartVel sub2 segPos; ring
  have hpos : 0 < ε * G.dartLen d := mul_pos hε (G.dartLen_pos d)
  linarith

lemma closedSeg_leftOffset_disjoint_other {d : E × Bool} {ε₁ ε₂ : ℝ}
    (h1 : |ε₁| ≤ G.dartEps d) (h2 : |ε₂| ≤ G.dartEps d) {e : E} (he : e ≠ d.1) :
    Disjoint (closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)))
      (closedSeg (G.leftOffset d ε₁) (G.leftOffset d ε₂)) := by
  rw [Set.disjoint_left]
  rintro q hq ⟨t, ht, hqt⟩
  have hsep := (Classical.choose_spec (G.exists_edgeMid_sep d.1)).2 e he q hq
  have hδ : G.dartEps d = Classical.choose (G.exists_edgeMid_sep d.1) / 2 := rfl
  have hq_eq : q = G.leftOffset d ((1 - t) * ε₁ + t * ε₂) := by
    rw [← hqt]; unfold segPos leftOffset add2 smul2; ext <;> ring
  have habs : |(1 - t) * ε₁ + t * ε₂| ≤ G.dartEps d := by
    calc |(1 - t) * ε₁ + t * ε₂|
        ≤ |(1 - t) * ε₁| + |t * ε₂| := abs_add_le _ _
      _ = (1 - t) * |ε₁| + t * |ε₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * G.dartEps d + t * G.dartEps d := by nlinarith [ht.1, ht.2]
      _ = G.dartEps d := by ring
  have hds : distSq (G.dartMid (d.1, true)) q = ((1 - t) * ε₁ + t * ε₂) ^ 2 := by
    rw [← G.dartMid_eq_edgeMid d, hq_eq]
    have hsym : distSq (G.dartMid d) (G.leftOffset d ((1 - t) * ε₁ + t * ε₂)) =
        distSq (G.leftOffset d ((1 - t) * ε₁ + t * ε₂)) (G.dartMid d) := by unfold distSq; ring
    rw [hsym, G.distSq_leftOffset_dartMid]
  have hsq_le : ((1 - t) * ε₁ + t * ε₂) ^ 2 ≤ (G.dartEps d) ^ 2 := by
    rw [← sq_abs ((1 - t) * ε₁ + t * ε₂)]; nlinarith [abs_nonneg ((1 - t) * ε₁ + t * ε₂)]
  have hδ_pos := (Classical.choose_spec (G.exists_edgeMid_sep d.1)).1
  nlinarith [G.dartEps_pos d]

/-- Sliding along the left normal between any two small positive offsets stays disjoint from
`G.graphImage`. -/
lemma polyPath_leftOffset_scale {d : E × Bool} {ε₁ ε₂ : ℝ}
    (h1 : 0 < ε₁) (h1' : ε₁ ≤ G.dartEps d) (h2 : 0 < ε₂) (h2' : ε₂ ≤ G.dartEps d) :
    G.PolyPathDisjoint (G.leftOffset d ε₁) (G.leftOffset d ε₂) := by
  refine PolyPathDisjoint.seg ?_
  rw [Set.disjoint_left]
  rintro q hq ⟨t, ht, hqt⟩
  rcases Set.mem_iUnion.mp hq with ⟨e, he⟩
  by_cases hed : e = d.1
  · subst hed
    have hq_eq : q = G.leftOffset d ((1 - t) * ε₁ + t * ε₂) := by
      rw [← hqt]; unfold segPos leftOffset add2 smul2; ext <;> ring
    have hpos : 0 < (1 - t) * ε₁ + t * ε₂ := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [h1]
      · nlinarith [ht.2]
    exact G.leftOffset_notMem_closedSeg_self hpos (hq_eq ▸ he)
  · exact Set.disjoint_left.mp
      (G.closedSeg_leftOffset_disjoint_other (by rw [abs_of_pos h1]; exact h1')
        (by rw [abs_of_pos h2]; exact h2') hed) he ⟨t, ht, hqt⟩

open Classical in
/-- **Exact Edge-Crossing Jump Lemma:**
for EVERY face `g : G.Face` and EVERY dart `d : E × Bool`,
`G.faceWind g (G.dartLeftPt d) - G.faceWind g (G.dartLeftPt (G.α d))` equals
`δ_{g, permOrbitMk G.φ d} - δ_{g, permOrbitMk G.φ (G.α d)}`. -/
theorem faceWind_dartLeftPt_sub_α (g : G.Face) (d : E × Bool) :
    G.faceWind g (G.dartLeftPt d) - G.faceWind g (G.dartLeftPt (G.α d)) =
      (if g = permOrbitMk G.φ d then (1 : ℤ) else 0) -
      (if g = permOrbitMk G.φ (G.α d) then (1 : ℤ) else 0) := by
  set ε := G.dartEps d
  have hε : 0 < ε := G.dartEps_pos d
  have hp0_eq : G.dartLeftPt (G.α d) = G.leftOffset d (-ε) := by
    unfold dartLeftPt leftOffset; rw [G.dartEps_α, G.dartMid_α, G.leftNormal_α]
    unfold add2 smul2; ext <;> ring
  set p₀ := G.dartLeftPt (G.α d)
  set p := G.dartLeftPt d
  have hdisj_other : ∀ d' : E × Bool, d'.1 ≠ d.1 →
      Disjoint (closedSeg (G.pos (G.dartVertex d')) (G.pos (G.dartTarget d'))) (closedSeg p₀ p) := by
    intro d' hne
    rw [G.closedSeg_dartSeg d', hp0_eq]
    exact G.closedSeg_leftOffset_disjoint_other (by rw [abs_neg, abs_of_pos hε])
      (by rw [abs_of_pos hε]) hne
  have hcross_d :
      cross2 (sub2 (G.pos (G.dartTarget d)) (G.pos (G.dartVertex d))) (sub2 p₀ (G.pos (G.dartVertex d))) < 0 ∧
      0 < cross2 (sub2 (G.pos (G.dartTarget d)) (G.pos (G.dartVertex d))) (sub2 p (G.pos (G.dartVertex d))) ∧
      0 < cross2 (sub2 p p₀) (sub2 (G.pos (G.dartVertex d)) p₀) ∧
      cross2 (sub2 p p₀) (sub2 (G.pos (G.dartTarget d)) p₀) < 0 := by
    have hlen := G.dartLen_pos d
    have hcl := G.cross2_dartVel_leftNormal d
    unfold dartVel sub2 cross2 at hcl
    have h1 : cross2 (G.dartVel d) (sub2 p₀ (G.pos (G.dartVertex d))) = -ε * G.dartLen d := by
      rw [hp0_eq]; unfold leftOffset dartMid segPos add2 smul2 dartVel sub2 cross2; nlinarith
    have h2 : cross2 (G.dartVel d) (sub2 p (G.pos (G.dartVertex d))) = ε * G.dartLen d := by
      change cross2 (G.dartVel d) (sub2 (G.leftOffset d ε) (G.pos (G.dartVertex d))) = _
      unfold leftOffset dartMid segPos add2 smul2 dartVel sub2 cross2; nlinarith
    have h3 : cross2 (sub2 p p₀) (sub2 (G.pos (G.dartVertex d)) p₀) = ε * G.dartLen d := by
      rw [hp0_eq]; change cross2 (sub2 (G.leftOffset d ε) (G.leftOffset d (-ε))) _ = _
      unfold leftOffset dartMid segPos add2 smul2 sub2 cross2; nlinarith
    have h4 : cross2 (sub2 p p₀) (sub2 (G.pos (G.dartTarget d)) p₀) = -ε * G.dartLen d := by
      rw [hp0_eq]; change cross2 (sub2 (G.leftOffset d ε) (G.leftOffset d (-ε))) _ = _
      unfold leftOffset dartMid segPos add2 smul2 sub2 cross2; nlinarith
    exact ⟨by change cross2 (G.dartVel d) _ < 0; rw [h1]; nlinarith,
      by change 0 < cross2 (G.dartVel d) _; rw [h2]; nlinarith,
      by rw [h3]; nlinarith, by rw [h4]; nlinarith⟩
  obtain ⟨hcp0, hcp, hca, hcb⟩ := hcross_d
  have hjump_d : segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p -
      segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p₀ =
      stripPot p₀ p (G.pos (G.dartVertex d)) - stripPot p₀ p (G.pos (G.dartTarget d)) + 1 :=
    segWind_sub_of_cross_rtl hcp0 hcp hca hcb
  have hjump_αd : segWind (G.pos (G.dartVertex (G.α d))) (G.pos (G.dartTarget (G.α d))) p -
      segWind (G.pos (G.dartVertex (G.α d))) (G.pos (G.dartTarget (G.α d))) p₀ =
      stripPot p₀ p (G.pos (G.dartVertex (G.α d))) - stripPot p₀ p (G.pos (G.dartTarget (G.α d))) - 1 := by
    rw [G.dartVertex_α, G.dartTarget_α, segWind_rev _ _ p, segWind_rev _ _ p₀]; linarith
  obtain ⟨dg, rfl⟩ := permOrbitMk_surjective G.φ g
  rw [G.faceWind_eq_walkWind_orbitList dg p, G.faceWind_eq_walkWind_orbitList dg p₀]
  let L := permOrbitList G.φ dg
  have htel : (L.map fun x => stripPot p₀ p (G.pos (G.dartVertex x)) -
      stripPot p₀ p (G.pos (G.dartTarget x))).sum = 0 := by
    have h0 := sum_sub_eq_zero_of_isClosedSegWalk (G.isClosedSegWalk_orbitList dg)
      (fun v => -stripPot p₀ p v)
    rw [List.map_map] at h0
    have hrew : (L.map fun x => stripPot p₀ p (G.pos (G.dartVertex x)) -
        stripPot p₀ p (G.pos (G.dartTarget x))) =
        L.map (fun x => -stripPot p₀ p (G.dartSeg x).2 - -stripPot p₀ p (G.dartSeg x).1) :=
      List.map_congr_left fun x _ => by simp only [dartSeg]; ring
    rw [hrew]; exact h0
  have hstep : ∀ x : E × Bool,
      segWind (G.pos (G.dartVertex x)) (G.pos (G.dartTarget x)) p -
      segWind (G.pos (G.dartVertex x)) (G.pos (G.dartTarget x)) p₀ =
      (stripPot p₀ p (G.pos (G.dartVertex x)) - stripPot p₀ p (G.pos (G.dartTarget x))) +
      (if x = d then (1 : ℤ) else 0) - (if x = G.α d then (1 : ℤ) else 0) := by
    intro x
    by_cases hxd : x = d
    · have hne : x ≠ G.α d := by
        rw [hxd]; rcases d with ⟨e, b⟩; cases b <;> simp
      rw [if_pos hxd, if_neg hne, hxd]; linarith
    · by_cases hxα : x = G.α d
      · rw [if_neg hxd, if_pos hxα, hxα]; linarith
      · have hne_e : x.1 ≠ d.1 := by
          intro he
          rcases x with ⟨ex, bx⟩; rcases d with ⟨ed, bd⟩; dsimp only at he; subst he
          cases bx <;> cases bd <;> simp_all
        rw [if_neg hxd, if_neg hxα, add_zero, sub_zero]
        exact segWind_sub_of_disjoint (hdisj_other x hne_e)
  have hsum_list : ∀ M : List (E × Bool), M.Nodup →
      walkWind (M.map G.dartSeg) p - walkWind (M.map G.dartSeg) p₀ =
      (M.map fun x => stripPot p₀ p (G.pos (G.dartVertex x)) -
        stripPot p₀ p (G.pos (G.dartTarget x))).sum +
      (if d ∈ M then (1 : ℤ) else 0) - (if G.α d ∈ M then (1 : ℤ) else 0) := by
    intro M hnd
    induction M with
    | nil => simp [walkWind]
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      simp only [List.map_cons, walkWind, List.sum_cons, dartSeg] at ih' ⊢
      have hx := hstep x
      by_cases hxd : x = d <;> by_cases hxα : x = G.α d
      · exfalso; rw [hxd] at hxα; rcases d with ⟨e, b⟩; cases b <;> simp at hxα
      · have hnot : d ∉ xs := hxd ▸ hnd.1
        have hne_sym : G.α d ≠ x := Ne.symm hxα
        rw [if_neg hnot] at ih'
        rw [if_pos (List.mem_cons.mpr (Or.inl hxd.symm))]
        simp only [List.mem_cons, hne_sym, false_or]
        rw [if_pos hxd, if_neg hxα] at hx; linarith
      · have hnot : G.α d ∉ xs := hxα ▸ hnd.1
        have hne_sym : d ≠ x := Ne.symm hxd
        rw [if_neg hnot] at ih'
        simp only [List.mem_cons, hne_sym, hxα.symm, false_or, true_or, ↓reduceIte]
        rw [if_neg hxd, if_pos hxα] at hx; linarith
      · have hne1 : d ≠ x := Ne.symm hxd
        have hne2 : G.α d ≠ x := Ne.symm hxα
        simp only [List.mem_cons, hne1, hne2, false_or] at ih' ⊢
        rw [if_neg hxd, if_neg hxα] at hx; linarith
  have hL := hsum_list L (permOrbitList_nodup G.φ dg)
  rw [htel, zero_add] at hL
  have hm1 : (d ∈ L) ↔ permOrbitMk G.φ dg = permOrbitMk G.φ d := by
    dsimp only [L]; rw [mem_permOrbitList_iff]; exact eq_comm
  have hm2 : (G.α d ∈ L) ↔ permOrbitMk G.φ dg = permOrbitMk G.φ (G.α d) := by
    dsimp only [L]; rw [mem_permOrbitList_iff]; exact eq_comm
  rw [hL]; simp only [hm1, hm2]

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
