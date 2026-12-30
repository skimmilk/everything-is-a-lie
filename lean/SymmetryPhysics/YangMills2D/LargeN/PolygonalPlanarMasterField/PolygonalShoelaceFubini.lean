/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWinding

/-!
# Transverse Segment-Crossing Jump and Exact Shoelace Fubini Integration

Completes the polygonal winding-number calculus built in `PolygonalWinding`:

1. **Transverse Crossing Jump (`segWind_sub_of_cross_rtl`):**
   proves that whenever `p₀ → p` crosses `a → b` transversely from right to left,
   `segWind a b p - segWind a b p₀ = stripPot p₀ p a - stripPot p₀ p b + 1`.
2. **2D Lebesgue Measure Zero of Segments (`volume_closedSeg_eq_zero`)** and exterior vanishing
   `walkWind_eq_zero_outside_box`.
3. **Exact Horizontal-Slice Fubini / Shoelace Formula (`integral_walkWind_eq_shoelaceArea`):**
   proves for EVERY closed polygonal walk `W` in `ℝ²` that `walkWind W` is integrable on `ℝ²` and
   `∫ p : ℝ × ℝ, (walkWind W p : ℝ) = shoelaceArea W`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators
open MeasureTheory

noncomputable section

/-! ### 1. Transverse Right-to-Left Crossing Jump -/

private lemma segWind_sub_of_cross_rtl_le {a b p₀ p : ℝ × ℝ}
    (hab : a.2 ≤ b.2) (hpp : p₀.2 ≤ p.2)
    (hp0 : cross2 (sub2 b a) (sub2 p₀ a) < 0) (hp : 0 < cross2 (sub2 b a) (sub2 p a))
    (ha : 0 < cross2 (sub2 p p₀) (sub2 a p₀)) (hb : cross2 (sub2 p p₀) (sub2 b p₀) < 0) :
    segWind a b p - segWind a b p₀ = inStrip p₀ p a - inStrip p₀ p b + 1 := by
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · have hba1 : a.1 < b.1 := by
      unfold cross2 sub2 at hp0 hp; rw [hab_eq, sub_self, zero_mul, sub_zero] at hp0 hp
      by_contra hle; push Not at hle; nlinarith
    have hp0_lt : p₀.2 < a.2 := by
      unfold cross2 sub2 at hp0; rw [hab_eq, sub_self, zero_mul, sub_zero] at hp0; nlinarith
    have ha_lt_p : a.2 < p.2 := by
      unfold cross2 sub2 at hp; rw [hab_eq, sub_self, zero_mul, sub_zero] at hp; nlinarith
    rw [segWind_eq_zero_of_eq hab_eq p, segWind_eq_zero_of_eq hab_eq p₀]
    unfold inStrip
    rw [if_neg (by intro h; linarith [h.2.2]), if_pos ⟨by linarith, by linarith, hb⟩]; ring
  · rcases eq_or_lt_of_le hpp with hpp_eq | hpp_lt
    · have hp1 : p.1 < p₀.1 := by
        unfold cross2 sub2 at ha hb; rw [← hpp_eq, sub_self, zero_mul, sub_zero] at ha hb
        by_contra hle; push Not at hle; nlinarith
      have ha_lt : a.2 < p₀.2 := by
        unfold cross2 sub2 at ha; rw [← hpp_eq, sub_self, zero_mul, sub_zero] at ha; nlinarith
      have hp_lt_b : p₀.2 < b.2 := by
        unfold cross2 sub2 at hb; rw [← hpp_eq, sub_self, zero_mul, sub_zero] at hb; nlinarith
      rw [inStrip_eq_zero_of_eq hpp_eq a, inStrip_eq_zero_of_eq hpp_eq b,
        segWind_eq_of_lt hab_lt p, segWind_eq_of_lt hab_lt p₀,
        if_pos ⟨by linarith, by linarith, (cross2_pos_iff_xLine hab_lt p).mp hp⟩,
        if_neg (fun h => by linarith [(cross2_pos_iff_xLine hab_lt p₀).mpr h.2.2])]; ring
    · let f : ℝ → ℝ := fun y => xLine a b y - xLine p₀ p y
      have hfa : f a.2 < 0 := by
        dsimp only [f]; rw [xLine_left]; have := cross2_eq_xLine hpp_lt a; nlinarith
      have hfb : 0 < f b.2 := by
        dsimp only [f]; rw [xLine_right hab_lt.ne]; have := cross2_eq_xLine hpp_lt b; nlinarith
      have hfp0 : f p₀.2 < 0 := by
        dsimp only [f]; rw [xLine_left]; have := cross2_eq_xLine hab_lt p₀; nlinarith
      have hfp : 0 < f p.2 := by
        dsimp only [f]; rw [xLine_right hpp_lt.ne]; have := cross2_eq_xLine hab_lt p; nlinarith
      have hf_inc : ∀ y₁ y₂ : ℝ, y₁ < y₂ → f y₁ < f y₂ := by
        intro y₁ y₂ hy
        have hd : f y₂ - f y₁ = (y₂ - y₁) / (b.2 - a.2) * (f b.2 - f a.2) := by
          dsimp only [f, xLine]
          field_simp [(sub_pos.mpr hab_lt).ne', (sub_pos.mpr hpp_lt).ne']; ring
        have : 0 < f y₂ - f y₁ := by
          rw [hd]; exact mul_pos (div_pos (sub_pos.mpr hy) (sub_pos.mpr hab_lt)) (by linarith)
        linarith
      have hp0_lt_b : p₀.2 < b.2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h | h
        · rw [h] at hfb; linarith
        · have := hf_inc b.2 p₀.2 h; linarith
      have ha_lt_p : a.2 < p.2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h | h
        · rw [h] at hfp; linarith
        · have := hf_inc p.2 a.2 h; linarith
      have hlo0 : segWind a b p₀ + inStrip p₀ p a = 0 := by
        rw [segWind_eq_of_lt hab_lt p₀, inStrip_eq_of_lt hpp_lt a,
          if_neg (by intro h; dsimp only [f] at hfp0; rw [xLine_left] at hfp0; linarith [h.2.2]),
          if_neg (by intro h; dsimp only [f] at hfa; rw [xLine_left] at hfa; linarith [h.2.2])]; rfl
      have hhi1 : segWind a b p + inStrip p₀ p b = 1 := by
        rw [segWind_eq_of_lt hab_lt p, inStrip_eq_of_lt hpp_lt b]
        by_cases hb_le : b.2 ≤ p.2
        · rw [if_neg (by intro h; linarith), zero_add,
            if_pos ⟨hp0_lt_b, hb_le, by dsimp only [f] at hfb; rw [xLine_right hab_lt.ne] at hfb; linarith⟩]
        · push Not at hb_le
          have h0 : ¬ (p₀.2 < b.2 ∧ b.2 ≤ p.2 ∧ xLine p₀ p b.2 < b.1) := fun h => by linarith [h.2.1]
          rw [if_pos ⟨ha_lt_p.le, hb_le, by dsimp only [f] at hfp; rw [xLine_right hpp_lt.ne] at hfp; linarith⟩,
            if_neg h0, add_zero]
      linarith

private lemma segWind_sub_of_cross_ltr_le {a b p₀ p : ℝ × ℝ}
    (hab : a.2 ≤ b.2) (hpp : p₀.2 ≤ p.2)
    (hp0 : 0 < cross2 (sub2 b a) (sub2 p₀ a)) (hp : cross2 (sub2 b a) (sub2 p a) < 0)
    (ha : cross2 (sub2 p p₀) (sub2 a p₀) < 0) (hb : 0 < cross2 (sub2 p p₀) (sub2 b p₀)) :
    segWind a b p - segWind a b p₀ = inStrip p₀ p a - inStrip p₀ p b - 1 := by
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · have hba1 : b.1 < a.1 := by
      unfold cross2 sub2 at hp0 hp; rw [hab_eq, sub_self, zero_mul, sub_zero] at hp0 hp
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h | h
      · rw [h, sub_self, zero_mul] at hp0; linarith
      · nlinarith
    have hp0_lt : p₀.2 < a.2 := by
      unfold cross2 sub2 at hp0; rw [hab_eq, sub_self, zero_mul, sub_zero] at hp0; nlinarith
    have ha_lt_p : a.2 < p.2 := by
      unfold cross2 sub2 at hp; rw [hab_eq, sub_self, zero_mul, sub_zero] at hp; nlinarith
    rw [segWind_eq_zero_of_eq hab_eq p, segWind_eq_zero_of_eq hab_eq p₀]
    unfold inStrip
    rw [if_pos ⟨hp0_lt, ha_lt_p.le, ha⟩, if_neg (by intro h; linarith [h.2.2])]; ring
  · rcases eq_or_lt_of_le hpp with hpp_eq | hpp_lt
    · have hp1 : p₀.1 < p.1 := by
        unfold cross2 sub2 at ha hb; rw [← hpp_eq, sub_self, zero_mul, sub_zero] at ha hb
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h | h
        · rw [h, sub_self, zero_mul] at ha; linarith
        · nlinarith
      have ha_lt : a.2 < p₀.2 := by
        unfold cross2 sub2 at ha; rw [← hpp_eq, sub_self, zero_mul, sub_zero] at ha; nlinarith
      have hp_lt_b : p₀.2 < b.2 := by
        unfold cross2 sub2 at hb; rw [← hpp_eq, sub_self, zero_mul, sub_zero] at hb; nlinarith
      rw [inStrip_eq_zero_of_eq hpp_eq a, inStrip_eq_zero_of_eq hpp_eq b,
        segWind_eq_of_lt hab_lt p, segWind_eq_of_lt hab_lt p₀,
        if_neg (fun h => by linarith [(cross2_pos_iff_xLine hab_lt p).mpr h.2.2]),
        if_pos ⟨by linarith, by linarith, (cross2_pos_iff_xLine hab_lt p₀).mp hp0⟩]; ring
    · let f : ℝ → ℝ := fun y => xLine a b y - xLine p₀ p y
      have hfa : 0 < f a.2 := by
        dsimp only [f]; rw [xLine_left]; have := cross2_eq_xLine hpp_lt a; nlinarith
      have hfb : f b.2 < 0 := by
        dsimp only [f]; rw [xLine_right hab_lt.ne]; have := cross2_eq_xLine hpp_lt b; nlinarith
      have hfp0 : 0 < f p₀.2 := by
        dsimp only [f]; rw [xLine_left]; have := cross2_eq_xLine hab_lt p₀; nlinarith
      have hfp : f p.2 < 0 := by
        dsimp only [f]; rw [xLine_right hpp_lt.ne]; have := cross2_eq_xLine hab_lt p; nlinarith
      have hf_dec : ∀ y₁ y₂ : ℝ, y₁ < y₂ → f y₂ < f y₁ := by
        intro y₁ y₂ hy
        have hd : f y₁ - f y₂ = (y₂ - y₁) / (b.2 - a.2) * (f a.2 - f b.2) := by
          dsimp only [f, xLine]
          field_simp [(sub_pos.mpr hab_lt).ne', (sub_pos.mpr hpp_lt).ne']; ring
        have : 0 < f y₁ - f y₂ := by
          rw [hd]; exact mul_pos (div_pos (sub_pos.mpr hy) (sub_pos.mpr hab_lt)) (by linarith)
        linarith
      have hp0_lt_b : p₀.2 < b.2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h | h
        · rw [h] at hfb; linarith
        · have := hf_dec b.2 p₀.2 h; linarith
      have ha_lt_p : a.2 < p.2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h | h
        · rw [h] at hfp; linarith
        · have := hf_dec p.2 a.2 h; linarith
      have hlo1 : segWind a b p₀ + inStrip p₀ p a = 1 := by
        rw [segWind_eq_of_lt hab_lt p₀, inStrip_eq_of_lt hpp_lt a]
        by_cases ha_gt : p₀.2 < a.2
        · rw [if_neg (by intro h; linarith), zero_add,
            if_pos ⟨ha_gt, ha_lt_p.le, by dsimp only [f] at hfa; rw [xLine_left] at hfa; linarith⟩]
        · push Not at ha_gt
          have h0 : ¬ (p₀.2 < a.2 ∧ a.2 ≤ p.2 ∧ xLine p₀ p a.2 < a.1) := fun h => by linarith [h.1]
          rw [if_pos ⟨ha_gt, hp0_lt_b, by dsimp only [f] at hfp0; rw [xLine_left] at hfp0; linarith⟩,
            if_neg h0, add_zero]
      have hhi0 : segWind a b p + inStrip p₀ p b = 0 := by
        rw [segWind_eq_of_lt hab_lt p, inStrip_eq_of_lt hpp_lt b,
          if_neg (by intro h; dsimp only [f] at hfp; rw [xLine_right hpp_lt.ne] at hfp; linarith [h.2.2]),
          if_neg (by intro h; dsimp only [f] at hfb; rw [xLine_right hab_lt.ne] at hfb; linarith [h.2.2])]; rfl
      linarith

/-- **Fundamental Segment-Crossing Lemma (Transverse Right-to-Left Crossing Case):**
when `p₀ → p` crosses `a → b` transversely from right to left,
`segWind a b p - segWind a b p₀ = stripPot p₀ p a - stripPot p₀ p b + 1`. -/
theorem segWind_sub_of_cross_rtl {a b p₀ p : ℝ × ℝ}
    (hp0 : cross2 (sub2 b a) (sub2 p₀ a) < 0) (hp : 0 < cross2 (sub2 b a) (sub2 p a))
    (ha : 0 < cross2 (sub2 p p₀) (sub2 a p₀)) (hb : cross2 (sub2 p p₀) (sub2 b p₀) < 0) :
    segWind a b p - segWind a b p₀ = stripPot p₀ p a - stripPot p₀ p b + 1 := by
  unfold stripPot
  by_cases hpp : p₀.2 ≤ p.2
  · rw [if_pos hpp, if_pos hpp]
    rcases le_total a.2 b.2 with hab | hba
    · exact segWind_sub_of_cross_rtl_le hab hpp hp0 hp ha hb
    · have h := segWind_sub_of_cross_ltr_le hba hpp
        (by rw [cross2_sub2_rev]; linarith) (by rw [cross2_sub2_rev]; linarith) hb ha
      rw [segWind_rev a b p, segWind_rev a b p₀] at h; linarith
  · rw [if_neg hpp, if_neg hpp]
    have hpp' : p.2 ≤ p₀.2 := le_of_not_ge hpp
    have ha' : cross2 (sub2 p₀ p) (sub2 a p) < 0 := by rw [cross2_sub2_rev]; linarith
    have hb' : 0 < cross2 (sub2 p₀ p) (sub2 b p) := by rw [cross2_sub2_rev]; linarith
    rcases le_total a.2 b.2 with hab | hba
    · have h := segWind_sub_of_cross_ltr_le hab hpp' hp hp0 ha' hb'; linarith
    · have h := segWind_sub_of_cross_rtl_le hba hpp'
        (by rw [cross2_sub2_rev]; linarith) (by rw [cross2_sub2_rev]; linarith) hb' ha'
      rw [segWind_rev a b p₀, segWind_rev a b p] at h; linarith

/-! ### 2. 2D Lebesgue Measure Zero of Segments and Exterior Vanishing -/

/-- Every straight line segment in `ℝ²` has 2D Lebesgue measure zero. -/
theorem volume_closedSeg_eq_zero (a b : ℝ × ℝ) : volume (closedSeg a b) = 0 := by
  have hmeas : MeasurableSet (closedSeg a b) := (isClosed_closedSeg a b).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  by_cases hx : a.1 = b.1
  · have hsub : ∀ x : ℝ, x ≠ a.1 → Prod.mk x ⁻¹' closedSeg a b = ∅ := by
      intro x hne; ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, _, h⟩
      have h1 : (1 - t) * a.1 + t * b.1 = x := congrArg Prod.fst h
      rw [hx] at h1; apply hne; linarith
    have hae : (fun x : ℝ => volume (Prod.mk x ⁻¹' closedSeg a b)) =ᵐ[volume] 0 := by
      have hcompl : ({a.1} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton a.1
      filter_upwards [hcompl] with x hx
      rw [hsub x (Set.mem_compl_singleton_iff.mp hx), measure_empty]; rfl
    rw [lintegral_congr_ae hae]; simp
  · have hzero : ∀ x : ℝ, volume (Prod.mk x ⁻¹' closedSeg a b) = 0 := by
      intro x
      let y₀ := a.2 + (x - a.1) / (b.1 - a.1) * (b.2 - a.2)
      have hsub : Prod.mk x ⁻¹' closedSeg a b ⊆ {y₀} := by
        rintro y ⟨t, _, h⟩
        have h1 : (1 - t) * a.1 + t * b.1 = x := congrArg Prod.fst h
        have h2 : (1 - t) * a.2 + t * b.2 = y := congrArg Prod.snd h
        have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        have ht : t = (x - a.1) / (b.1 - a.1) := by rw [eq_div_iff hne]; linarith
        rw [Set.mem_singleton_iff, ← h2, ht]; dsimp only [y₀]; ring
      exact measure_mono_null hsub (measure_singleton y₀)
    simp [hzero]

/-- Vanishing of `walkWind` outside a bounding box `[-M, M] × [-M, M]` strictly containing all
vertices of a closed polygonal walk `W`. -/
lemma walkWind_eq_zero_outside_box {W : List ((ℝ × ℝ) × (ℝ × ℝ))} (hW : IsClosedSegWalk W)
    {M : ℝ} (hM : ∀ s ∈ W, |s.1.1| < M ∧ |s.1.2| < M ∧ |s.2.1| < M ∧ |s.2.2| < M)
    {p : ℝ × ℝ} (hp : p ∉ Set.Icc (-M) M ×ˢ Set.Icc (-M) M) :
    walkWind W p = 0 := by
  have hseg_in : ∀ s ∈ W, ∀ q ∈ closedSeg s.1 s.2, |q.1| < M ∧ |q.2| < M := by
    intro s hs q ⟨t, ht, hq⟩
    obtain ⟨h1x, h1y, h2x, h2y⟩ := hM s hs
    rw [abs_lt] at h1x h1y h2x h2y
    have hq1 : q.1 = (1 - t) * s.1.1 + t * s.2.1 := (congrArg Prod.fst hq).symm
    have hq2 : q.2 = (1 - t) * s.1.2 + t * s.2.2 := (congrArg Prod.snd hq).symm
    rw [abs_lt, abs_lt, hq1, hq2]
    have hconv : ∀ u v : ℝ, -M < u → u < M → -M < v → v < M →
        -M < (1 - t) * u + t * v ∧ (1 - t) * u + t * v < M := by
      intro u v hu1 hu2 hv1 hv2
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [hu1, hu2]
      · exact ⟨by nlinarith [ht.2], by nlinarith [ht.2]⟩
    exact ⟨hconv _ _ h1x.1 h1x.2 h2x.1 h2x.2, hconv _ _ h1y.1 h1y.2 h2y.1 h2y.2⟩
  have hfar : walkWind W (M + 1, M + 1) = 0 :=
    walkWind_eq_zero_of_lt_x fun s hs =>
      ⟨by linarith [(abs_lt.mp (hM s hs).1).2], by linarith [(abs_lt.mp (hM s hs).2.2.1).2]⟩
  have htop_disj : ∀ x : ℝ, ∀ s ∈ W,
      Disjoint (closedSeg s.1 s.2) (closedSeg (x, M + 1) (M + 1, M + 1)) := by
    intro x s hs; rw [Set.disjoint_left]; intro q hq1 hq2
    obtain ⟨_, hqy⟩ := hseg_in s hs q hq1
    rcases hq2 with ⟨t, _, ht⟩
    have hy : q.2 = M + 1 := by have := congrArg Prod.snd ht; simp only [segPos] at this; linarith
    linarith [(abs_lt.mp hqy).2]
  have hright_disj : ∀ y₁ y₂ : ℝ, ∀ s ∈ W,
      Disjoint (closedSeg s.1 s.2) (closedSeg (M + 1, y₁) (M + 1, y₂)) := by
    intro y₁ y₂ s hs; rw [Set.disjoint_left]; intro q hq1 hq2
    obtain ⟨hqx, _⟩ := hseg_in s hs q hq1
    rcases hq2 with ⟨t, _, ht⟩
    have hx : q.1 = M + 1 := by have := congrArg Prod.fst ht; simp only [segPos] at this; linarith
    linarith [(abs_lt.mp hqx).2]
  simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hp
  rcases hp with (hxlo | hxhi) | (hylo | hyhi)
  · have h1 : walkWind W p = walkWind W (p.1, M + 1) :=
      (walkWind_eq_of_disjoint_seg hW fun s hs => by
        rw [Set.disjoint_left]; intro q hq1 hq2
        obtain ⟨hqx, _⟩ := hseg_in s hs q hq1
        rcases hq2 with ⟨t, _, ht⟩
        have hx : q.1 = p.1 := by have := congrArg Prod.fst ht; simp only [segPos] at this; linarith
        linarith [(abs_lt.mp hqx).1]).symm
    rw [h1, ← walkWind_eq_of_disjoint_seg hW (htop_disj p.1), hfar]
  · exact walkWind_eq_zero_of_lt_x fun s hs =>
      ⟨by linarith [(abs_lt.mp (hM s hs).1).2], by linarith [(abs_lt.mp (hM s hs).2.2.1).2]⟩
  · have h1 : walkWind W p = walkWind W (M + 1, p.2) :=
      (walkWind_eq_of_disjoint_seg hW fun s hs => by
        rw [Set.disjoint_left]; intro q hq1 hq2
        obtain ⟨_, hqy⟩ := hseg_in s hs q hq1
        rcases hq2 with ⟨t, _, ht⟩
        have hy : q.2 = p.2 := by have := congrArg Prod.snd ht; simp only [segPos] at this; linarith
        linarith [(abs_lt.mp hqy).1]).symm
    rw [h1, ← walkWind_eq_of_disjoint_seg hW (hright_disj p.2 (M + 1)), hfar]
  · have h1 : walkWind W p = walkWind W (M + 1, p.2) :=
      (walkWind_eq_of_disjoint_seg hW fun s hs => by
        rw [Set.disjoint_left]; intro q hq1 hq2
        obtain ⟨_, hqy⟩ := hseg_in s hs q hq1
        rcases hq2 with ⟨t, _, ht⟩
        have hy : q.2 = p.2 := by have := congrArg Prod.snd ht; simp only [segPos] at this; linarith
        linarith [(abs_lt.mp hqy).2]).symm
    rw [h1, ← walkWind_eq_of_disjoint_seg hW (hright_disj p.2 (M + 1)), hfar]

/-! ### 3. Exact Horizontal-Slice Fubini / Shoelace Integration Theorem -/

private lemma setIntegral_segWind_box {a b : ℝ × ℝ} {M : ℝ}
    (ha : |a.1| < M ∧ |a.2| < M) (hb : |b.1| < M ∧ |b.2| < M) :
    let B := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
    IntegrableOn (fun p : ℝ × ℝ => (segWind a b p : ℝ)) B volume ∧
    ∫ p in B, (segWind a b p : ℝ) = (b.2 - a.2) * ((a.1 + b.1) / 2 + M) := by
  intro B
  have hmeas_seg : ∀ u v : ℝ × ℝ, Measurable (fun p : ℝ × ℝ => (segWind u v p : ℝ)) := by
    intro u v
    have hcross_meas : Measurable (fun p : ℝ × ℝ => cross2 (sub2 v u) (sub2 p u)) := by
      unfold cross2 sub2; fun_prop
    have h1 : MeasurableSet { p : ℝ × ℝ | u.2 ≤ p.2 ∧ p.2 < v.2 ∧ 0 < cross2 (sub2 v u) (sub2 p u) } :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const hcross_meas))
    have h2 : MeasurableSet { p : ℝ × ℝ | v.2 ≤ p.2 ∧ p.2 < u.2 ∧ cross2 (sub2 v u) (sub2 p u) < 0 } :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_lt hcross_meas measurable_const))
    have hite : (fun p : ℝ × ℝ => (segWind u v p : ℝ)) =
        fun p => if p ∈ { p : ℝ × ℝ | u.2 ≤ p.2 ∧ p.2 < v.2 ∧ 0 < cross2 (sub2 v u) (sub2 p u) } then (1 : ℝ)
        else if p ∈ { p : ℝ × ℝ | v.2 ≤ p.2 ∧ p.2 < u.2 ∧ cross2 (sub2 v u) (sub2 p u) < 0 } then (-1 : ℝ) else 0 := by
      funext p; unfold segWind; simp only [Set.mem_ofPred_eq]; split_ifs <;> norm_num
    rw [hite]
    exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)
  have hint_fn : ∀ u v : ℝ × ℝ, IntegrableOn (fun p : ℝ × ℝ => (segWind u v p : ℝ)) B volume := by
    intro u v
    refine Integrable.mono' (g := fun _ => (1 : ℝ))
      (integrableOn_const (by
        have hlt : volume B < ⊤ := by
          dsimp only [B]; rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
        exact hlt.ne))
      (hmeas_seg u v).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    unfold segWind; split_ifs <;> norm_num
  have hint_le : ∀ u v : ℝ × ℝ, u.2 ≤ v.2 →
      (|u.1| < M ∧ |u.2| < M) → (|v.1| < M ∧ |v.2| < M) →
      ∫ p in B, (segWind u v p : ℝ) = (v.2 - u.2) * ((u.1 + v.1) / 2 + M) := by
    intro u v huv hu hv
    rcases eq_or_lt_of_le huv with heq | hlt
    · have hz : ∀ p : ℝ × ℝ, (segWind u v p : ℝ) = 0 := fun p => by
        rw [segWind_eq_zero_of_eq heq p]; simp
      simp [hz, heq]
    · have hvu : 0 < v.2 - u.2 := sub_pos.mpr hlt
      have hxL_mem : ∀ y ∈ Set.Icc u.2 v.2, xLine u v y ∈ Set.Ioo (-M) M := by
        intro y hy
        let t := (y - u.2) / (v.2 - u.2)
        have ht0 : 0 ≤ t := div_nonneg (by linarith [hy.1]) hvu.le
        have ht1 : t ≤ 1 := (div_le_one hvu).mpr (by linarith [hy.2])
        have hrew : xLine u v y = (1 - t) * u.1 + t * v.1 := by unfold xLine; dsimp only [t]; ring
        rw [hrew]; have hu1 := abs_lt.mp hu.1; have hv1 := abs_lt.mp hv.1
        rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
        · rw [← ht_zero]; simp [hu1.1, hu1.2]
        · exact ⟨by nlinarith, by nlinarith⟩
      have hFub : ∫ p in B, (segWind u v p : ℝ) =
          ∫ y in Set.Icc (-M) M, ∫ x in Set.Icc (-M) M, (segWind u v (x, y) : ℝ) := by
        dsimp only [B]; rw [Measure.volume_eq_prod]
        have hi : Integrable (fun p : ℝ × ℝ => (segWind u v p : ℝ))
            ((volume.restrict (Set.Icc (-M) M)).prod (volume.restrict (Set.Icc (-M) M))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_fn u v
        rw [← Measure.prod_restrict]; exact integral_prod_symm _ hi
      rw [hFub]
      have hinner : ∀ y ∈ Set.Icc (-M) M,
          ∫ x in Set.Icc (-M) M, (segWind u v (x, y) : ℝ) =
            if y ∈ Set.Ico u.2 v.2 then xLine u v y + M else 0 := by
        intro y _
        by_cases hy : y ∈ Set.Ico u.2 v.2
        · rw [if_pos hy]
          have hxm := hxL_mem y ⟨hy.1, hy.2.le⟩
          have hfun : (fun x : ℝ => (segWind u v (x, y) : ℝ)) =
              (Set.Iio (xLine u v y)).indicator (fun _ => (1 : ℝ)) := by
            funext x; rw [segWind_eq_of_lt hlt (x, y)]
            by_cases hx : x < xLine u v y
            · rw [if_pos ⟨hy.1, hy.2, hx⟩, Set.indicator_of_mem (Set.mem_Iio.mpr hx)]; norm_num
            · rw [if_neg (fun h => hx h.2.2),
                Set.indicator_of_notMem (show x ∉ Set.Iio (xLine u v y) from hx)]; norm_num
          rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
          have hinter : Set.Iio (xLine u v y) ∩ Set.Icc (-M) M = Set.Ico (-M) (xLine u v y) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hxm.2.le⟩⟩
          rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith [hxm.1])]; ring
        · rw [if_neg hy]
          have hfun : ∀ x : ℝ, (segWind u v (x, y) : ℝ) = 0 := fun x => by
            rw [segWind_eq_of_lt hlt (x, y), if_neg (fun h => hy ⟨h.1, h.2.1⟩)]; simp
          simp [hfun]
      rw [setIntegral_congr_fun measurableSet_Icc hinner]
      have hsub : Set.Ico u.2 v.2 ⊆ Set.Icc (-M) M := fun y hy =>
        ⟨by linarith [(abs_lt.mp hu.2).1, hy.1], by linarith [(abs_lt.mp hv.2).2, hy.2]⟩
      have hite : (fun y : ℝ => if y ∈ Set.Ico u.2 v.2 then xLine u v y + M else 0) =
          (Set.Ico u.2 v.2).indicator (fun y => xLine u v y + M) := by
        funext y; simp [Set.indicator]
      rw [hite, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_left.mpr hsub, Measure.restrict_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hlt.le]
      have hrew : (fun y : ℝ => xLine u v y + M) =
          fun y => ((v.1 - u.1) / (v.2 - u.2)) * y + (u.1 + M - u.2 * ((v.1 - u.1) / (v.2 - u.2))) := by
        funext y; unfold xLine; field_simp [hvu.ne']; ring
      have hid : ∫ y in u.2..v.2, y = (v.2 ^ 2 - u.2 ^ 2) / 2 := by
        have hsym := intervalIntegral.integral_comp_sub_left (a := u.2) (b := v.2) (fun y : ℝ => y) (u.2 + v.2)
        have h1 : u.2 + v.2 - v.2 = u.2 := by ring
        have h2 : u.2 + v.2 - u.2 = v.2 := by ring
        rw [h1, h2] at hsym
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul] at hsym
        linarith
      rw [hrew, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y : ℝ => ((v.1 - u.1) / (v.2 - u.2)) * y).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hid,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hvu.ne']; ring
  refine ⟨hint_fn a b, ?_⟩
  rcases le_total a.2 b.2 with hab | hba
  · exact hint_le a b hab ha hb
  · have h := hint_le b a hba hb ha
    have hneg : (fun p : ℝ × ℝ => (segWind a b p : ℝ)) =
        fun p => -(segWind b a p : ℝ) := funext fun p => by rw [segWind_rev]; push_cast; ring
    rw [hneg, integral_neg, h]; ring

/-- **Exact Horizontal-Slice Fubini / Shoelace Integration Theorem:**
for EVERY closed polygonal walk `W` in `ℝ²`, `walkWind W` is integrable on `ℝ²` and its 2D
Lebesgue integral equals the exact signed shoelace area `shoelaceArea W`. -/
theorem integral_walkWind_eq_shoelaceArea {W : List ((ℝ × ℝ) × (ℝ × ℝ))} (hW : IsClosedSegWalk W) :
    Integrable (fun p : ℝ × ℝ => (walkWind W p : ℝ)) volume ∧
    ∫ p : ℝ × ℝ, (walkWind W p : ℝ) = shoelaceArea W := by
  let M : ℝ := 1 + (W.map fun s => max (max |s.1.1| |s.1.2|) (max |s.2.1| |s.2.2|)).sum
  have hM_bound : ∀ s ∈ W, |s.1.1| < M ∧ |s.1.2| < M ∧ |s.2.1| < M ∧ |s.2.2| < M := by
    intro s hs
    have hle : max (max |s.1.1| |s.1.2|) (max |s.2.1| |s.2.2|) ≤
        (W.map fun t => max (max |t.1.1| |t.1.2|) (max |t.2.1| |t.2.2|)).sum :=
      List.single_le_sum (fun x hx => by
        rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
        exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    dsimp only [M]
    exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (by linarith),
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (by linarith),
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (by linarith),
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)⟩
  let B : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hind : (fun p : ℝ × ℝ => (walkWind W p : ℝ)) =
      B.indicator (fun p => (walkWind W p : ℝ)) := by
    funext p
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, walkWind_eq_zero_outside_box hW hM_bound hp]; simp
  have hsum_int : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))),
      (∀ s ∈ L, |s.1.1| < M ∧ |s.1.2| < M ∧ |s.2.1| < M ∧ |s.2.2| < M) →
      IntegrableOn (fun p : ℝ × ℝ => ((L.map fun s => segWind s.1 s.2 p).sum : ℝ)) B volume ∧
      ∫ p in B, ((L.map fun s => segWind s.1 s.2 p).sum : ℝ) =
        (L.map fun s => (s.2.2 - s.1.2) * ((s.1.1 + s.2.1) / 2 + M)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons s rest ih =>
      intro hL
      have hs := hL s List.mem_cons_self
      have ⟨hi1, heq1⟩ := setIntegral_segWind_box ⟨hs.1, hs.2.1⟩ ⟨hs.2.2.1, hs.2.2.2⟩
      have ⟨hi2, heq2⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem s ht))
      have hrew : (fun p : ℝ × ℝ => (((s :: rest).map fun t => segWind t.1 t.2 p).sum : ℝ)) =
          fun p => (segWind s.1 s.2 p : ℝ) + ((rest.map fun t => segWind t.1 t.2 p).sum : ℝ) := by
        funext p; simp
      rw [hrew]
      exact ⟨hi1.add hi2, by rw [integral_add hi1 hi2, heq1, heq2, List.map_cons, List.sum_cons]⟩
  obtain ⟨hiB, heqB⟩ := hsum_int W hM_bound
  refine ⟨by rw [hind]; exact (integrable_indicator_iff hB_meas).mpr hiB, ?_⟩
  rw [hind, integral_indicator hB_meas]
  change ∫ p in B, ((W.map fun s => segWind s.1 s.2 p).sum : ℝ) = shoelaceArea W
  rw [heqB]
  have hdecomp : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))) (c : ℝ),
      (L.map fun s => (s.2.2 - s.1.2) * ((s.1.1 + s.2.1) / 2 + c)).sum =
        shoelaceArea L + (1 / 2 : ℝ) * (L.map fun s => s.2.1 * s.2.2 - s.1.1 * s.1.2).sum +
        c * (L.map fun s => s.2.2 - s.1.2).sum := by
    intro L c
    unfold shoelaceArea cross2
    induction L with
    | nil => simp
    | cons s rest ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; linarith
  rw [hdecomp W M, sum_sub_eq_zero_of_isClosedSegWalk hW (fun v => v.2),
    sum_sub_eq_zero_of_isClosedSegWalk hW (fun v => v.1 * v.2)]
  ring

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
