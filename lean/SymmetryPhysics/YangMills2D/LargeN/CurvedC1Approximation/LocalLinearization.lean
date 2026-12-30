/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SimplePolygonMasterField

/-!
# Local Linearization, Cone Bounds, and Segment-Separation Helpers for `RegularC1ClosedCurve`

Provides reusable local calculus and geometric estimates for `1`-periodic regular `C¹` curves
`γ : RegularC1ClosedCurve` and their uniform inscribed polygons:

1. **Convex-Combination Bounds (`abs_convex_le`, `abs_convex_lt`, `dist_closedSeg_lt`):**
   elementary `L∞` bounds along straight segments.
2. **Local Monotonicity & Obtuse-Angle No-Foldback (`dot2_chord_vel_ge`, `dot2_adj_chords_neg`):**
   along short intervals where `γ'` stays close to `γ'(t₀)`, chords advance strictly in the
   `γ'(t₀)` direction and adjacent chords meet at an obtuse angle (`dot2 < 0`).
3. **Normal-Cone and Local-Segment Helpers (`normalBox_cone_pt`, `normalBox_next_vertex`,
   `normalBox_local_seg`, `normalBox_miss_far`):**
   shared building blocks for the tubular normal-box theorem and general-position proofs.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Convex-Combination Bounds -/

lemma abs_convex_le {u x y B : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(1 - u) * x + u * y| ≤ B := by
  have h1 : 0 ≤ 1 - u := by linarith only [hu.2]
  calc |(1 - u) * x + u * y|
      ≤ |(1 - u) * x| + |u * y| := abs_add_le _ _
    _ = (1 - u) * |x| + u * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hu.1]
    _ ≤ (1 - u) * B + u * B := by nlinarith only [h1, hu.1, hx, hy]
    _ = B := by ring

lemma abs_convex_lt {u x y B : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : |x| < B) (hy : |y| < B) :
    |(1 - u) * x + u * y| < B := by
  have h1 : 0 ≤ 1 - u := by linarith only [hu.2]
  have hsum : (1 - u) * |x| + u * |y| < B := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using hx
    · nlinarith only [h1, hu0, hx, hy]
  calc |(1 - u) * x + u * y|
      ≤ |(1 - u) * x| + |u * y| := abs_add_le _ _
    _ = (1 - u) * |x| + u * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hu.1]
    _ < B := hsum

lemma dist_closedSeg_lt {a b p₀ : ℝ × ℝ} {B : ℝ}
    (ha : dist a p₀ < B) (hb : dist b p₀ < B) {x : ℝ × ℝ} (hx : x ∈ closedSeg a b) :
    dist x p₀ < B := by
  rcases hx with ⟨u, hu, rfl⟩
  rw [Prod.dist_eq, max_lt_iff] at ha hb ⊢
  rw [Real.dist_eq, Real.dist_eq] at ha hb ⊢
  constructor
  · rw [show (segPos a b u).1 - p₀.1 = (1 - u) * (a.1 - p₀.1) + u * (b.1 - p₀.1) by unfold segPos; ring]
    exact abs_convex_lt hu ha.1 hb.1
  · rw [show (segPos a b u).2 - p₀.2 = (1 - u) * (a.2 - p₀.2) + u * (b.2 - p₀.2) by unfold segPos; ring]
    exact abs_convex_lt hu ha.2 hb.2

/-! ### 2. Local Monotonicity and No-Foldback Lemmas -/

namespace RegularC1ClosedCurve

variable (γ : RegularC1ClosedCurve)

/-- Along any short interval where `vel` stays within `ε ≤ v_min² / (16 * v_max)` of `vel t₀`,
the linear functional `p ↦ dot2 p (vel t₀)` is strictly increasing with slope `≥ (3/4) v_min²`. -/
lemma dot2_chord_vel_ge {v_min v_max t₀ a b ε : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max) (hab : a ≤ b)
    (hmin : v_min ^ 2 ≤ normSq2 (γ.vel t₀)) (hmax : normSq2 (γ.vel t₀) ≤ v_max ^ 2)
    (hε : ε ≤ v_min ^ 2 / (16 * v_max))
    (hvar : ∀ s ∈ Set.Icc a b,
      |(γ.vel s).1 - (γ.vel t₀).1| ≤ ε ∧ |(γ.vel s).2 - (γ.vel t₀).2| ≤ ε) :
    (3 / 4 : ℝ) * v_min ^ 2 * (b - a) ≤ dot2 (sub2 (γ.pos b) (γ.pos a)) (γ.vel t₀) := by
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  have hca := γ.chord_approx hab hvar
  have hv1 : |(γ.vel t₀).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hmax
  have hv2 : |(γ.vel t₀).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hmax
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hvar a ⟨le_rfl, hab⟩).1
  have herr1 : |(((γ.pos b).1 - (γ.pos a).1) - (b - a) * (γ.vel t₀).1) * (γ.vel t₀).1| ≤
      (b - a) * ε * v_max := by
    rw [abs_mul]; exact mul_le_mul hca.1 hv1 (abs_nonneg _) (mul_nonneg hba hε_nn)
  have herr2 : |(((γ.pos b).2 - (γ.pos a).2) - (b - a) * (γ.vel t₀).2) * (γ.vel t₀).2| ≤
      (b - a) * ε * v_max := by
    rw [abs_mul]; exact mul_le_mul hca.2 hv2 (abs_nonneg _) (mul_nonneg hba hε_nn)
  have hε_bnd : ε * v_max ≤ v_min ^ 2 / 16 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp hε
    linarith only [h1]
  have hdecomp : dot2 (sub2 (γ.pos b) (γ.pos a)) (γ.vel t₀) =
      (b - a) * normSq2 (γ.vel t₀) +
      (((γ.pos b).1 - (γ.pos a).1) - (b - a) * (γ.vel t₀).1) * (γ.vel t₀).1 +
      (((γ.pos b).2 - (γ.pos a).2) - (b - a) * (γ.vel t₀).2) * (γ.vel t₀).2 := by
    unfold dot2 sub2 normSq2; ring
  have h1 := (abs_le.mp herr1).1
  have h2 := (abs_le.mp herr2).1
  have hmain : (b - a) * v_min ^ 2 ≤ (b - a) * normSq2 (γ.vel t₀) :=
    mul_le_mul_of_nonneg_left hmin hba
  have herr_sum : (b - a) * (ε * v_max) ≤ (b - a) * (v_min ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left hε_bnd hba
  have h14 : (3 / 4 : ℝ) * v_min ^ 2 * (b - a) ≤ (b - a) * v_min ^ 2 - 2 * ((b - a) * (v_min ^ 2 / 16)) := by
    have hnn : 0 ≤ (b - a) * v_min ^ 2 := mul_nonneg hba (sq_nonneg v_min)
    linarith only [hnn,
      show (b - a) * v_min ^ 2 - 2 * ((b - a) * (v_min ^ 2 / 16)) = (7 / 8 : ℝ) * ((b - a) * v_min ^ 2) by ring,
      show (3 / 4 : ℝ) * v_min ^ 2 * (b - a) = (6 / 8 : ℝ) * ((b - a) * v_min ^ 2) by ring]
  linarith only [hdecomp, h1, h2, hmain, herr_sum, h14,
    show (b - a) * ε * v_max = (b - a) * (ε * v_max) by ring]

/-- Any two adjacent short chords `(pos c - pos b)` and `(pos a - pos b)` with `a < b < c`
have strictly negative dot product (ruling out collinear fold-back automatically). -/
lemma dot2_adj_chords_neg {v_min v_max a b c ε : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max) (hab : a < b) (hbc : b < c)
    (hmin : v_min ^ 2 ≤ normSq2 (γ.vel b)) (hmax : normSq2 (γ.vel b) ≤ v_max ^ 2)
    (hε : 0 ≤ ε) (hε_le : ε ≤ v_min ^ 2 / (16 * v_max))
    (hvar : ∀ s ∈ Set.Icc a c,
      |(γ.vel s).1 - (γ.vel b).1| ≤ ε ∧ |(γ.vel s).2 - (γ.vel b).2| ≤ ε) :
    dot2 (sub2 (γ.pos c) (γ.pos b)) (sub2 (γ.pos a) (γ.pos b)) < 0 := by
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  have h1 := γ.chord_approx hbc.le fun s hs => hvar s ⟨hab.le.trans hs.1, hs.2⟩
  have h2 := γ.chord_approx hab.le fun s hs => hvar s ⟨hs.1, hs.2.trans hbc.le⟩
  set dx1 := ((γ.pos c).1 - (γ.pos b).1) - (c - b) * (γ.vel b).1
  set dy1 := ((γ.pos c).2 - (γ.pos b).2) - (c - b) * (γ.vel b).2
  set dx2 := ((γ.pos b).1 - (γ.pos a).1) - (b - a) * (γ.vel b).1
  set dy2 := ((γ.pos b).2 - (γ.pos a).2) - (b - a) * (γ.vel b).2
  have hv1 : |(γ.vel b).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hmax
  have hv2 : |(γ.vel b).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hmax
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hprod_pos : 0 < (c - b) * (b - a) := mul_pos hcb_pos hba_pos
  have hε_v : ε * v_max ≤ v_min ^ 2 / 16 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp hε_le; linarith only [this]
  have hε_sq : ε ^ 2 ≤ v_min ^ 2 / 16 := by
    have hvsq : v_min ^ 2 ≤ v_max ^ 2 := by nlinarith only [hv_min, hv_le]
    have hε_le_v : ε ≤ v_max := by nlinarith only [hε_v, hvsq, hv_max]
    nlinarith only [hε, hε_le_v, hε_v]
  have hdecomp : dot2 (sub2 (γ.pos c) (γ.pos b)) (sub2 (γ.pos a) (γ.pos b)) =
      -((c - b) * (b - a) * normSq2 (γ.vel b)) -
      (c - b) * ((γ.vel b).1 * dx2 + (γ.vel b).2 * dy2) -
      (b - a) * ((γ.vel b).1 * dx1 + (γ.vel b).2 * dy1) -
      (dx1 * dx2 + dy1 * dy2) := by
    unfold dot2 sub2 normSq2; dsimp only [dx1, dy1, dx2, dy2]; ring
  have hbd1 : |(γ.vel b).1 * dx2| ≤ (b - a) * (ε * v_max) := by
    rw [abs_mul]
    calc |(γ.vel b).1| * |dx2| ≤ v_max * ((b - a) * ε) :=
          mul_le_mul hv1 h2.1 (abs_nonneg _) hv_max.le
      _ = (b - a) * (ε * v_max) := by ring
  have hbd2 : |(γ.vel b).2 * dy2| ≤ (b - a) * (ε * v_max) := by
    rw [abs_mul]
    calc |(γ.vel b).2| * |dy2| ≤ v_max * ((b - a) * ε) :=
          mul_le_mul hv2 h2.2 (abs_nonneg _) hv_max.le
      _ = (b - a) * (ε * v_max) := by ring
  have hbd3 : |(γ.vel b).1 * dx1| ≤ (c - b) * (ε * v_max) := by
    rw [abs_mul]
    calc |(γ.vel b).1| * |dx1| ≤ v_max * ((c - b) * ε) :=
          mul_le_mul hv1 h1.1 (abs_nonneg _) hv_max.le
      _ = (c - b) * (ε * v_max) := by ring
  have hbd4 : |(γ.vel b).2 * dy1| ≤ (c - b) * (ε * v_max) := by
    rw [abs_mul]
    calc |(γ.vel b).2| * |dy1| ≤ v_max * ((c - b) * ε) :=
          mul_le_mul hv2 h1.2 (abs_nonneg _) hv_max.le
      _ = (c - b) * (ε * v_max) := by ring
  have hbd5 : |dx1 * dx2| ≤ (c - b) * (b - a) * ε ^ 2 := by
    rw [abs_mul]
    calc |dx1| * |dx2| ≤ ((c - b) * ε) * ((b - a) * ε) :=
          mul_le_mul h1.1 h2.1 (abs_nonneg _) (mul_nonneg hcb_pos.le hε)
      _ = (c - b) * (b - a) * ε ^ 2 := by ring
  have hbd6 : |dy1 * dy2| ≤ (c - b) * (b - a) * ε ^ 2 := by
    rw [abs_mul]
    calc |dy1| * |dy2| ≤ ((c - b) * ε) * ((b - a) * ε) :=
          mul_le_mul h1.2 h2.2 (abs_nonneg _) (mul_nonneg hcb_pos.le hε)
      _ = (c - b) * (b - a) * ε ^ 2 := by ring
  have ht0 : -((c - b) * (b - a) * normSq2 (γ.vel b)) ≤ -((c - b) * (b - a) * v_min ^ 2) := by
    have := mul_le_mul_of_nonneg_left hmin hprod_pos.le; linarith only [this]
  have ht1 : -(c - b) * ((γ.vel b).1 * dx2 + (γ.vel b).2 * dy2) ≤
      (c - b) * (b - a) * (2 * (ε * v_max)) := by
    have hs : -(2 * ((b - a) * (ε * v_max))) ≤ (γ.vel b).1 * dx2 + (γ.vel b).2 * dy2 :=
      by linarith only [(abs_le.mp hbd1).1, (abs_le.mp hbd2).1]
    have hm := mul_le_mul_of_nonneg_left hs hcb_pos.le
    linarith only [hm, show (c - b) * -(2 * ((b - a) * (ε * v_max))) = -((c - b) * (b - a) * (2 * (ε * v_max))) by ring]
  have ht2 : -(b - a) * ((γ.vel b).1 * dx1 + (γ.vel b).2 * dy1) ≤
      (c - b) * (b - a) * (2 * (ε * v_max)) := by
    have hs : -(2 * ((c - b) * (ε * v_max))) ≤ (γ.vel b).1 * dx1 + (γ.vel b).2 * dy1 :=
      by linarith only [(abs_le.mp hbd3).1, (abs_le.mp hbd4).1]
    have hm := mul_le_mul_of_nonneg_left hs hba_pos.le
    linarith only [hm, show (b - a) * -(2 * ((c - b) * (ε * v_max))) = -((c - b) * (b - a) * (2 * (ε * v_max))) by ring]
  have ht3 : -(dx1 * dx2 + dy1 * dy2) ≤ (c - b) * (b - a) * (2 * ε ^ 2) := by
    linarith only [(abs_le.mp hbd5).1, (abs_le.mp hbd6).1]
  have hcomb : dot2 (sub2 (γ.pos c) (γ.pos b)) (sub2 (γ.pos a) (γ.pos b)) ≤
      (c - b) * (b - a) * (-v_min ^ 2 + 4 * (ε * v_max) + 2 * ε ^ 2) := by
    linarith only [hdecomp, ht0, ht1, ht2, ht3,
      show -((c - b) * (b - a) * v_min ^ 2) + (c - b) * (b - a) * (2 * (ε * v_max)) +
        (c - b) * (b - a) * (2 * (ε * v_max)) + (c - b) * (b - a) * (2 * ε ^ 2) =
        (c - b) * (b - a) * (-v_min ^ 2 + 4 * (ε * v_max) + 2 * ε ^ 2) by ring]
  have hcoeff : -v_min ^ 2 + 4 * (ε * v_max) + 2 * ε ^ 2 < 0 := by
    have hvsq : 0 < v_min ^ 2 := sq_pos_of_pos hv_min
    linarith only [hvsq, hε_v, hε_sq]
  exact hcomb.trans_lt (mul_neg_of_pos_of_neg hprod_pos hcoeff)

/-! ### 3. Normal-Cone and Local-Segment Helpers -/

lemma normalBox_cone_pt {v_min v_max δ₁ t_star t : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (hnorm : v_min ^ 2 ≤ normSq2 (γ.vel t_star) ∧ normSq2 (γ.vel t_star) ≤ v_max ^ 2)
    (hvar : ∀ s : ℝ, |s - t_star| ≤ δ₁ →
      |(γ.vel s).1 - (γ.vel t_star).1| ≤ v_min ^ 2 / (32 * v_max) ∧
      |(γ.vel s).2 - (γ.vel t_star).2| ≤ v_min ^ 2 / (32 * v_max))
    (ht : |t - t_star| ≤ δ₁) :
    let p₀ := γ.pos t_star
    let v₀ := γ.vel t_star
    let n₀ := (-v₀.2, v₀.1)
    |dot2 (sub2 (γ.pos t) p₀) n₀| ≤ (1 / 16 : ℝ) * v_min ^ 2 * |t - t_star| ∧
    (t_star ≤ t → (3 / 4 : ℝ) * v_min ^ 2 * (t - t_star) ≤ dot2 (sub2 (γ.pos t) p₀) v₀) ∧
    (t ≤ t_star → dot2 (sub2 (γ.pos t) p₀) v₀ ≤ -(3 / 4 : ℝ) * v_min ^ 2 * (t_star - t)) := by
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  set p₀ := γ.pos t_star
  set v₀ := γ.vel t_star
  set n₀ := (-v₀.2, v₀.1)
  have hv0_c1 : |v₀.1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hnorm.2
  have hv0_c2 : |v₀.2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hnorm.2
  have hε_le : v_min ^ 2 / (32 * v_max) ≤ v_min ^ 2 / (16 * v_max) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hv_max])
  have hnorm_dot : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Set.Icc a b, |s - t_star| ≤ δ₁) →
      |dot2 (sub2 (γ.pos b) (γ.pos a)) n₀| ≤ (1 / 16 : ℝ) * v_min ^ 2 * (b - a) := by
    intro a b hab hs
    have hca := γ.chord_approx hab (fun s hss => hvar s (hs s hss))
    have hrew : dot2 (sub2 (γ.pos b) (γ.pos a)) n₀ =
        (((γ.pos b).1 - (γ.pos a).1) - (b - a) * v₀.1) * (-v₀.2) +
        (((γ.pos b).2 - (γ.pos a).2) - (b - a) * v₀.2) * v₀.1 := by
      unfold dot2 sub2; dsimp only [n₀, v₀]; ring
    rw [hrew]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have h1 : |(((γ.pos b).1 - (γ.pos a).1) - (b - a) * v₀.1) * (-v₀.2)| ≤
        (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hca.1 hv0_c2 (abs_nonneg _) (by positivity)
    have h2 : |(((γ.pos b).2 - (γ.pos a).2) - (b - a) * v₀.2) * v₀.1| ≤
        (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max := by
      rw [abs_mul]; exact mul_le_mul hca.2 hv0_c1 (abs_nonneg _) (by positivity)
    have hsimp : (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max = (1 / 32 : ℝ) * v_min ^ 2 * (b - a) := by
      field_simp [hv_max.ne']
    have htri := abs_add_le ((((γ.pos b).1 - (γ.pos a).1) - (b - a) * v₀.1) * (-v₀.2))
      ((((γ.pos b).2 - (γ.pos a).2) - (b - a) * v₀.2) * v₀.1)
    linarith only [htri, h1, h2, hsimp]
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total t_star t with hge | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact hnorm_dot t_star t hge fun s hs => by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact (sub_le_sub_right hs.2 t_star).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at ht)
    · have hflip : dot2 (sub2 (γ.pos t) p₀) n₀ = -dot2 (sub2 p₀ (γ.pos t)) n₀ := by
        unfold dot2 sub2; ring
      rw [hflip, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hnorm_dot t t_star hle fun s hs => by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (sub_le_sub_left hs.1 t_star).trans (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at ht)
  · intro hge
    exact γ.dot2_chord_vel_ge hv_min hv_le hge hnorm.1 hnorm.2 hε_le fun s hs =>
      hvar s (by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact (sub_le_sub_right hs.2 t_star).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at ht))
  · intro hle
    have hpos := γ.dot2_chord_vel_ge hv_min hv_le hle hnorm.1 hnorm.2 hε_le fun s hs =>
      hvar s (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (sub_le_sub_left hs.1 t_star).trans (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at ht))
    have hflip : dot2 (sub2 (γ.pos t) p₀) v₀ = -dot2 (sub2 p₀ (γ.pos t)) v₀ := by
      unfold dot2 sub2; ring
    linarith only [hpos, hflip]

/-! ### 4. Shared Uniform-Grid Inscribed-Polygon Chord Lemmas -/

lemma inscribedShift_next (α : ℝ) {n : ℕ} (hn : 0 < n) (k : Fin n) :
    γ.inscribedPolygonShift α n (finNext hn k) =
      γ.pos (α + (k.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ)) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [inscribedPolygonShift, finNext]
  by_cases hlt : k.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; ring
  · have heq : k.1 + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.cast_zero, zero_div, add_zero]
    have hk1 : ((k.1 : ℝ) + 1) / (n : ℝ) = 1 := by
      rw [show (k.1 : ℝ) + 1 = (n : ℝ) by exact_mod_cast heq, div_self hn_rpos.ne']
    have h1 : α + (k.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = α + 1 := by
      linarith only [hk1, show (k.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((k.1 : ℝ) + 1) / (n : ℝ) by ring]
    rw [h1, γ.periodic]

lemma inscribedShift_prev (α : ℝ) {n : ℕ} (hn : 0 < n) (k : Fin n) :
    γ.inscribedPolygonShift α n (finPrev hn k) =
      γ.pos (α + (k.1 : ℝ) / (n : ℝ) - 1 / (n : ℝ)) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [inscribedPolygonShift, finPrev]
  by_cases hk0 : k.1 = 0
  · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.cast_zero, zero_div, add_zero]
    have h1 : α + ((n - 1 : ℕ) : ℝ) / (n : ℝ) = (α - 1 / (n : ℝ)) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_rpos.ne']; ring
    rw [h1, γ.periodic]
  · rw [show k.1 + n - 1 = (k.1 - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.1 - 1 < n), Nat.cast_sub (by omega : 1 ≤ k.1), Nat.cast_one]
    congr 1; ring

lemma inscribedShift_seg_dist {v_max : ℝ} (hv_max : 0 < v_max)
    (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2)
    (α : ℝ) {n : ℕ} (hn : 0 < n) (k : Fin n) {q : ℝ × ℝ}
    (hq : q ∈ closedSeg (γ.inscribedPolygonShift α n k) (γ.inscribedPolygonShift α n (finNext hn k))) :
    dist (γ.inscribedPolygonShift α n k) q ≤ v_max / (n : ℝ) := by
  rcases hq with ⟨u, hu, hqu⟩
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hlip := γ.pos_lip hv_max.le hbnd
    (α + (k.1 : ℝ) / (n : ℝ)) (α + (k.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ))
  have hdiff : α + (k.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) - (α + (k.1 : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by ring
  have hdx : |(γ.inscribedPolygonShift α n (finNext hn k)).1 - (γ.inscribedPolygonShift α n k).1| ≤
      v_max / (n : ℝ) := by
    rw [γ.inscribedShift_next α hn k]; dsimp only [inscribedPolygonShift]
    have h := hlip.1; rw [hdiff, abs_of_pos h1n_pos] at h
    linarith only [h, show v_max * (1 / (n : ℝ)) = v_max / (n : ℝ) by ring]
  have hdy : |(γ.inscribedPolygonShift α n (finNext hn k)).2 - (γ.inscribedPolygonShift α n k).2| ≤
      v_max / (n : ℝ) := by
    rw [γ.inscribedShift_next α hn k]; dsimp only [inscribedPolygonShift]
    have h := hlip.2; rw [hdiff, abs_of_pos h1n_pos] at h
    linarith only [h, show v_max * (1 / (n : ℝ)) = v_max / (n : ℝ) by ring]
  rw [← hqu, Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq, show (γ.inscribedPolygonShift α n k).1 -
        (segPos (γ.inscribedPolygonShift α n k) (γ.inscribedPolygonShift α n (finNext hn k)) u).1 =
        -u * ((γ.inscribedPolygonShift α n (finNext hn k)).1 - (γ.inscribedPolygonShift α n k).1) by
          unfold segPos; ring, abs_mul, abs_neg, abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa using hdx)
  · rw [Real.dist_eq, show (γ.inscribedPolygonShift α n k).2 -
        (segPos (γ.inscribedPolygonShift α n k) (γ.inscribedPolygonShift α n (finNext hn k)) u).2 =
        -u * ((γ.inscribedPolygonShift α n (finNext hn k)).2 - (γ.inscribedPolygonShift α n k).2) by
          unfold segPos; ring, abs_mul, abs_neg, abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa using hdy)

lemma normalBox_next_vertex {P : GenericPolygonalLoop} {α : ℝ}
    (hP : P.vertex = γ.inscribedPolygonShift α P.numVertices) (k : Fin P.numVertices) :
    P.vertex (P.nextIdx k) = γ.pos (α + (k.1 : ℝ) / (P.numVertices : ℝ) + 1 / (P.numVertices : ℝ)) := by
  rw [hP]; exact γ.inscribedShift_next α P.numVertices_pos k

lemma normalBox_local_seg {P : GenericPolygonalLoop} {α t_star δ₁ : ℝ}
    (hP : P.vertex = γ.inscribedPolygonShift α P.numVertices)
    (k₀ k : Fin P.numVertices) (m₀ : ℤ)
    (hcd : circDist (α + (k.1 : ℝ) / (P.numVertices : ℝ)) t_star < δ₁ / 2) :
    let t₀ : ℝ := α + (k₀.1 : ℝ) / (P.numVertices : ℝ) - (m₀ : ℝ)
    ∃ s_k : ℝ, |s_k - t_star| < δ₁ / 2 ∧
      P.vertex k = γ.pos s_k ∧ P.vertex (P.nextIdx k) = γ.pos (s_k + 1 / (P.numVertices : ℝ)) ∧
      (k ≠ k₀ → s_k + 1 / (P.numVertices : ℝ) ≤ t₀ ∨ t₀ + 1 / (P.numVertices : ℝ) ≤ s_k) := by
  intro t₀
  have hn_pos : 0 < P.numVertices := P.numVertices_pos
  have hn_rpos : (0 : ℝ) < (P.numVertices : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist (α + (k.1 : ℝ) / (P.numVertices : ℝ)) t_star
  let s_k : ℝ := α + (k.1 : ℝ) / (P.numVertices : ℝ) - (m : ℝ)
  have hsk_near : |s_k - t_star| < δ₁ / 2 := by
    have : s_k - t_star = α + (k.1 : ℝ) / (P.numVertices : ℝ) - t_star - (m : ℝ) := by dsimp only [s_k]; ring
    rwa [this, hm]
  refine ⟨s_k, hsk_near, ?_, ?_, ?_⟩
  · rw [hP]; dsimp only [inscribedPolygonShift]
    rw [show α + (k.1 : ℝ) / (P.numVertices : ℝ) = s_k + (m : ℝ) by dsimp only [s_k]; ring, γ.pos_add_int]
  · rw [γ.normalBox_next_vertex hP k]
    rw [show α + (k.1 : ℝ) / (P.numVertices : ℝ) + 1 / (P.numVertices : ℝ) =
        (s_k + 1 / (P.numVertices : ℝ)) + (m : ℝ) by dsimp only [s_k]; ring, γ.pos_add_int]
  · intro hne_k
    set d_int : ℤ := (k.1 : ℤ) - (k₀.1 : ℤ) - (m - m₀) * (P.numVertices : ℤ)
    have hdiff_eq : s_k - t₀ = (d_int : ℝ) / (P.numVertices : ℝ) := by
      dsimp only [s_k, t₀, d_int]; push_cast; field_simp [hn_rpos.ne']; ring
    have hd_ne : d_int ≠ 0 := by
      intro h0
      have hlt_abs : |(k.1 : ℤ) - (k₀.1 : ℤ)| < (P.numVertices : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hmul : (m - m₀) * (P.numVertices : ℤ) = (k.1 : ℤ) - (k₀.1 : ℤ) := by omega
      have hm_eq : m - m₀ = 0 := by
        by_contra hm_ne
        have h1 : (1 : ℤ) ≤ |m - m₀| := Int.one_le_abs hm_ne
        have hn_zpos : (0 : ℤ) < (P.numVertices : ℤ) := Int.natCast_pos.mpr hn_pos
        have h2 : (P.numVertices : ℤ) ≤ |m - m₀| * (P.numVertices : ℤ) := by nlinarith only [h1, hn_zpos]
        have h3 : |m - m₀| * (P.numVertices : ℤ) = |(k.1 : ℤ) - (k₀.1 : ℤ)| := by
          rw [← hmul, abs_mul, abs_of_pos hn_zpos]
        linarith only [h2, h3, hlt_abs]
      have hk_eq : k.1 = k₀.1 := by
        have : (k.1 : ℤ) = (k₀.1 : ℤ) := by rw [hm_eq, zero_mul] at hmul; omega
        exact Int.ofNat.inj this
      exact hne_k (Fin.ext hk_eq)
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · left
      have hle_m1 : (d_int : ℝ) ≤ -1 := by exact_mod_cast (show d_int ≤ -1 by omega)
      have hdiv : s_k - t₀ ≤ -1 / (P.numVertices : ℝ) := by
        rw [hdiff_eq]; exact div_le_div_of_nonneg_right hle_m1 hn_rpos.le
      linarith only [hdiv, show (-1 : ℝ) / (P.numVertices : ℝ) = -(1 / (P.numVertices : ℝ)) by ring]
    · right
      have hge_p1 : (1 : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast (show 1 ≤ d_int by omega)
      have hdiv : 1 / (P.numVertices : ℝ) ≤ s_k - t₀ := by
        rw [hdiff_eq]; exact div_le_div_of_nonneg_right hge_p1 hn_rpos.le
      linarith only [hdiv]

lemma normalBox_miss_far {v_max δ₁ η₁ t_star α : ℝ} {P : GenericPolygonalLoop}
    (hv_max : 0 < v_max) (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2)
    (hP : P.vertex = γ.inscribedPolygonShift α P.numVertices)
    (hfar : ∀ t : ℝ, δ₁ / 2 ≤ circDist t t_star → η₁ ≤ dist (γ.pos t) (γ.pos t_star))
    (h1n_η : (1 : ℝ) / (P.numVertices : ℝ) < η₁ / (16 * v_max))
    (k : Fin P.numVertices) {x : ℝ × ℝ}
    (hcd : δ₁ / 2 ≤ circDist (α + (k.1 : ℝ) / (P.numVertices : ℝ)) t_star)
    (hx : dist x (γ.pos t_star) < η₁ / 2) : x ∉ P.segClosed k := by
  intro hxk
  have h1n_pos : (0 : ℝ) < 1 / (P.numVertices : ℝ) := by
    have : (0 : ℝ) < (P.numVertices : ℝ) := Nat.cast_pos.mpr P.numVertices_pos; positivity
  have hdist_pk : η₁ ≤ dist (P.vertex k) (γ.pos t_star) := by rw [hP]; exact hfar _ hcd
  have hstep_dist : dist (P.vertex k) x ≤ v_max / (P.numVertices : ℝ) := by
    rw [hP]; exact γ.inscribedShift_seg_dist hv_max hbnd α P.numVertices_pos k (by rwa [← hP])
  have htri := dist_triangle (P.vertex k) x (γ.pos t_star)
  have hv_small : v_max / (P.numVertices : ℝ) < η₁ / 16 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp h1n_η
    have hrew : 1 / (P.numVertices : ℝ) * (16 * v_max) = 16 * (v_max / (P.numVertices : ℝ)) := by ring
    linarith only [h, hrew]
  have hη_pos : 0 < η₁ :=
    (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 16 * v_max)).mp (h1n_pos.trans h1n_η)
  linarith only [hdist_pk, hstep_dist, htri, hx, hv_small, hη_pos]

lemma inscribedShift_lift_sep (α : ℝ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (i j : Fin n)
    (hcd : circDist (α + (j.1 : ℝ) / (n : ℝ)) (α + (i.1 : ℝ) / (n : ℝ)) < δ / 4) :
    ∃ d_int : ℤ,
      let s_i := α + (i.1 : ℝ) / (n : ℝ)
      let s_j := s_i + (d_int : ℝ) / (n : ℝ)
      |(d_int : ℝ) / (n : ℝ)| < δ / 4 ∧
      γ.inscribedPolygonShift α n j = γ.pos s_j ∧
      γ.inscribedPolygonShift α n (finNext hn j) = γ.pos (s_j + 1 / (n : ℝ)) ∧
      (d_int = 0 → j = i) ∧
      (d_int = 1 → j = finNext hn i) ∧
      (d_int = -1 → i = finNext hn j) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist (α + (j.1 : ℝ) / (n : ℝ)) (α + (i.1 : ℝ) / (n : ℝ))
  let d_int : ℤ := (j.1 : ℤ) - (i.1 : ℤ) - m * (n : ℤ)
  have hd_eq : (d_int : ℝ) / (n : ℝ) = (α + (j.1 : ℝ) / (n : ℝ)) - (α + (i.1 : ℝ) / (n : ℝ)) - (m : ℝ) := by
    dsimp only [d_int]; push_cast; field_simp [hn_rpos.ne']; ring
  have hd_lt : |(d_int : ℝ) / (n : ℝ)| < δ / 4 := by rwa [hd_eq, hm]
  refine ⟨d_int, hd_lt, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [inscribedPolygonShift]
    have hrew : α + (j.1 : ℝ) / (n : ℝ) = (α + (i.1 : ℝ) / (n : ℝ) + (d_int : ℝ) / (n : ℝ)) + (m : ℝ) := by
      linarith only [hd_eq]
    rw [hrew, γ.pos_add_int]
  · rw [γ.inscribedShift_next α hn j]
    have hrew : α + (j.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) =
        (α + (i.1 : ℝ) / (n : ℝ) + (d_int : ℝ) / (n : ℝ) + 1 / (n : ℝ)) + (m : ℝ) := by
      linarith only [hd_eq]
    rw [hrew, γ.pos_add_int]
  · intro h0
    have hmod : (j.1 : ℤ) ≡ (i.1 : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-m, by dsimp only [d_int] at h0; linarith⟩
    have hnat : j.1 % n = i.1 % n := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
    rw [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt i.2] at hnat
    exact Fin.ext hnat
  · intro h1
    have hmod : (j.1 : ℤ) ≡ (i.1 + 1 : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-m, by dsimp only [d_int] at h1; linarith⟩
    have hnat : j.1 % n = (i.1 + 1) % n := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
    rw [Nat.mod_eq_of_lt j.2] at hnat
    exact Fin.ext hnat
  · intro hm1
    have hmod : (i.1 : ℤ) ≡ (j.1 + 1 : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨m, by dsimp only [d_int] at hm1; linarith⟩
    have hnat : i.1 % n = (j.1 + 1) % n := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
    rw [Nat.mod_eq_of_lt i.2] at hnat
    exact Fin.ext hnat

/-- Shared local-window disjointness: any two non-adjacent inscribed chords at circular distance
`< δ / 4` (where `vel` varies by `< v_min² / (16 * v_max)` on `δ₁ ≥ δ` and `1/n < δ/16`) are
strictly separated by the hyperplane functional `p ↦ dot2 p (vel (α + i/n))`. -/
lemma inscribedShift_disjoint_local {v_min v_max δ₁ δ : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (hbnd : ∀ t : ℝ, v_min ^ 2 ≤ normSq2 (γ.vel t) ∧ normSq2 (γ.vel t) ≤ v_max ^ 2)
    (hδ₁_pos : 0 < δ₁) (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₁)
    (huc : ∀ s t : ℝ, |s - t| < δ₁ →
      |(γ.vel s).1 - (γ.vel t).1| < v_min ^ 2 / (16 * v_max) ∧
      |(γ.vel s).2 - (γ.vel t).2| < v_min ^ 2 / (16 * v_max))
    (α : ℝ) {n : ℕ} (hn : 0 < n) (h1n_δ : (1 : ℝ) / (n : ℝ) < δ / 16)
    {i j : Fin n} (hij : i ≠ j) (hji1 : j ≠ finNext hn i) (hij1 : i ≠ finNext hn j)
    (hcd : circDist (α + (j.1 : ℝ) / (n : ℝ)) (α + (i.1 : ℝ) / (n : ℝ)) < δ / 4) :
    Disjoint
      (closedSeg (γ.inscribedPolygonShift α n i) (γ.inscribedPolygonShift α n (finNext hn i)))
      (closedSeg (γ.inscribedPolygonShift α n j) (γ.inscribedPolygonShift α n (finNext hn j))) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  obtain ⟨d_int, hd_lt, hPj, hPj1, hd0, hd1, hdm1⟩ := γ.inscribedShift_lift_sep α hn i j hcd
  set s_i := α + (i.1 : ℝ) / (n : ℝ)
  set s_j := s_i + (d_int : ℝ) / (n : ℝ)
  set u := γ.vel s_i
  have hne0 : d_int ≠ 0 := fun h => hij (hd0 h).symm
  have hne1 : d_int ≠ 1 := fun h => hji1 (hd1 h)
  have hnem1 : d_int ≠ -1 := fun h => hij1 (hdm1 h)
  have hcase : d_int ≤ -2 ∨ 2 ≤ d_int := by omega
  have hmono : ∀ a b : ℝ, a < b → |a - s_i| < δ₁ → |b - s_i| < δ₁ →
      dot2 (γ.pos a) u < dot2 (γ.pos b) u := by
    intro a b hab ha hb
    have hvar : ∀ s ∈ Set.Icc a b,
        |(γ.vel s).1 - u.1| ≤ v_min ^ 2 / (16 * v_max) ∧
        |(γ.vel s).2 - u.2| ≤ v_min ^ 2 / (16 * v_max) := by
      intro s hs
      have hst : |s - s_i| < δ₁ := by
        rw [abs_lt] at ha hb ⊢; exact ⟨by linarith only [ha.1, hs.1], by linarith only [hb.2, hs.2]⟩
      exact ⟨(huc s s_i hst).1.le, (huc s s_i hst).2.le⟩
    have hge := γ.dot2_chord_vel_ge (t₀ := s_i) (a := a) (b := b) hv_min hv_le hab.le
      (hbnd s_i).1 (hbnd s_i).2 le_rfl hvar
    have hpos : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (b - a) := mul_pos (by positivity) (sub_pos.mpr hab)
    have hrew : dot2 (sub2 (γ.pos b) (γ.pos a)) u = dot2 (γ.pos b) u - dot2 (γ.pos a) u := by
      unfold dot2 sub2; ring
    linarith only [hge, hpos, hrew]
  have hdot_seg_bounds : ∀ {a b q : ℝ × ℝ}, q ∈ closedSeg a b →
      min (dot2 a u) (dot2 b u) ≤ dot2 q u ∧ dot2 q u ≤ max (dot2 a u) (dot2 b u) := by
    rintro a b q ⟨w, hw, rfl⟩
    rw [show dot2 (segPos a b w) u = (1 - w) * dot2 a u + w * dot2 b u by unfold dot2 segPos; ring]
    exact ⟨by nlinarith only [hw.1, hw.2, min_le_left (dot2 a u) (dot2 b u), min_le_right (dot2 a u) (dot2 b u)],
           by nlinarith only [hw.1, hw.2, le_max_left (dot2 a u) (dot2 b u), le_max_right (dot2 a u) (dot2 b u)]⟩
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hbi := hdot_seg_bounds hpi
  have hbj := hdot_seg_bounds hpj
  have hPi_eq : γ.inscribedPolygonShift α n i = γ.pos s_i := rfl
  have hPi1_eq : γ.inscribedPolygonShift α n (finNext hn i) = γ.pos (s_i + 1 / (n : ℝ)) :=
    γ.inscribedShift_next α hn i
  have hsi1_lt : |s_i + 1 / (n : ℝ) - s_i| < δ₁ := by
    rw [show s_i + 1 / (n : ℝ) - s_i = 1 / (n : ℝ) by ring, abs_of_pos h1n_pos]
    linarith only [h1n_δ, hδ_le, hδ_pos]
  have hlt_i : dot2 (γ.inscribedPolygonShift α n i) u <
      dot2 (γ.inscribedPolygonShift α n (finNext hn i)) u := by
    rw [hPi_eq, hPi1_eq]; exact hmono s_i (s_i + 1 / (n : ℝ)) (by linarith only [h1n_pos]) (by simp [hδ₁_pos]) hsi1_lt
  have hsj_lt : |s_j - s_i| < δ₁ := by
    rw [show s_j - s_i = (d_int : ℝ) / (n : ℝ) by dsimp only [s_j]; ring]; linarith only [hd_lt, hδ_le, hδ_pos]
  have hsj1_lt : |s_j + 1 / (n : ℝ) - s_i| < δ₁ := by
    have h1 := abs_lt.mp hd_lt
    rw [show s_j + 1 / (n : ℝ) - s_i = (d_int : ℝ) / (n : ℝ) + 1 / (n : ℝ) by dsimp only [s_j]; ring, abs_lt]
    exact ⟨by linarith only [h1.1, h1n_pos, hδ_le, hδ_pos], by linarith only [h1.2, h1n_δ, hδ_le, hδ_pos]⟩
  have hlt_j : dot2 (γ.inscribedPolygonShift α n j) u <
      dot2 (γ.inscribedPolygonShift α n (finNext hn j)) u := by
    rw [hPj, hPj1]; exact hmono s_j (s_j + 1 / (n : ℝ)) (by linarith only [h1n_pos]) hsj_lt hsj1_lt
  rcases hcase with hle2 | hge2
  · have hsep_t : s_j + 1 / (n : ℝ) < s_i := by
      have hd_r : (d_int : ℝ) ≤ -2 := by exact_mod_cast hle2
      have hdiv : (d_int : ℝ) / (n : ℝ) ≤ -2 / (n : ℝ) := div_le_div_of_nonneg_right hd_r hn_rpos.le
      dsimp only [s_j]
      linarith only [hdiv, h1n_pos, show (-2 : ℝ) / (n : ℝ) = -(2 * (1 / (n : ℝ))) by ring]
    have hlt_ji : dot2 (γ.inscribedPolygonShift α n (finNext hn j)) u <
        dot2 (γ.inscribedPolygonShift α n i) u := by
      rw [hPj1, hPi_eq]; exact hmono _ _ hsep_t hsj1_lt (by simp [hδ₁_pos])
    rw [min_eq_left hlt_i.le] at hbi; rw [max_eq_right hlt_j.le] at hbj
    linarith only [hbi.1, hbj.2, hlt_ji]
  · have hsep_t : s_i + 1 / (n : ℝ) < s_j := by
      have hd_r : (2 : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast hge2
      have hdiv : 2 / (n : ℝ) ≤ (d_int : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hd_r hn_rpos.le
      dsimp only [s_j]
      linarith only [hdiv, h1n_pos, show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
    have hlt_ij : dot2 (γ.inscribedPolygonShift α n (finNext hn i)) u <
        dot2 (γ.inscribedPolygonShift α n j) u := by
      rw [hPi1_eq, hPj]; exact hmono _ _ hsep_t hsi1_lt hsj_lt
    rw [max_eq_right hlt_i.le] at hbi; rw [min_eq_left hlt_j.le] at hbj
    linarith only [hbi.2, hbj.1, hlt_ij]

end RegularC1ClosedCurve

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
