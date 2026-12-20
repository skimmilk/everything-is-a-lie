/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DFourierIBP
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Circle

/-!
# `L²` Completeness and Parseval Identity for `fourierBasis2D` on `T²_L`

Proves via Stone–Weierstrass on `Circle × Circle` that for every `f, g : TestFnR2` supported in
`[-R, R)²` and `2 * R + 2 ≤ L`:
1. `tendsto_fourierPartialSum_L2`: `∫_{[0,1]²} (P_N(torusEmbed L f) - torusEmbed L f)² → 0`.
2. `tendsto_sum_fourierCoeff2D_mul`:
   `L² ∑_{j ∈ box2D N} c_j(torusEmbed L f) c_j(torusEmbed L g) → ⟨f, g⟩_{L²(ℝ²)}`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private def circleRe1 : C(Circle × Circle, ℝ) :=
  ⟨fun z => (z.1 : ℂ).re, Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)⟩

private def circleIm1 : C(Circle × Circle, ℝ) :=
  ⟨fun z => (z.1 : ℂ).im, Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)⟩

private def circleRe2 : C(Circle × Circle, ℝ) :=
  ⟨fun z => (z.2 : ℂ).re, Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)⟩

private def circleIm2 : C(Circle × Circle, ℝ) :=
  ⟨fun z => (z.2 : ℂ).im, Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)⟩

private def trigSubalg : Subalgebra ℝ C(Circle × Circle, ℝ) :=
  Algebra.adjoin ℝ {circleRe1, circleIm1, circleRe2, circleIm2}

private lemma trigSubalg_separatesPoints : trigSubalg.SeparatesPoints := by
  intro p q hpq
  by_contra h; push Not at h
  have hmem : ∀ f ∈ ({circleRe1, circleIm1, circleRe2, circleIm2} : Set C(Circle × Circle, ℝ)), f p = f q := fun f hf =>
    h f ⟨f, Algebra.subset_adjoin hf, rfl⟩
  have h1 : (p.1 : ℂ).re = (q.1 : ℂ).re := hmem circleRe1 (by simp)
  have h2 : (p.1 : ℂ).im = (q.1 : ℂ).im := hmem circleIm1 (by simp)
  have h3 : (p.2 : ℂ).re = (q.2 : ℂ).re := hmem circleRe2 (by simp)
  have h4 : (p.2 : ℂ).im = (q.2 : ℂ).im := hmem circleIm2 (by simp)
  exact hpq (Prod.ext (Subtype.ext (Complex.ext h1 h2)) (Subtype.ext (Complex.ext h3 h4)))

private def IsTrigSpan (h : C(Circle × Circle, ℝ)) : Prop :=
  ∃ (N : ℕ) (a : ℤ × ℤ → ℝ), ∀ y : ℝ × ℝ,
    h (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2)) =
      ∑ j ∈ box2D N, a j * fourierBasis2D j y

private lemma mem_box2D_max (m : ℤ × ℤ) : m ∈ box2D (max m.1.natAbs m.2.natAbs) := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc]
  have h1 : |m.1| ≤ (max m.1.natAbs m.2.natAbs : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left m.1.natAbs m.2.natAbs
  have h2 : |m.2| ≤ (max m.1.natAbs m.2.natAbs : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right m.1.natAbs m.2.natAbs
  rw [Nat.cast_max]; exact ⟨abs_le.mp h1, abs_le.mp h2⟩

private lemma isTrigSpan_of_mem (h : C(Circle × Circle, ℝ)) (hh : h ∈ trigSubalg) : IsTrigSpan h := by
  have hbasis_mul : ∀ k l : ℤ × ℤ, ∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y : ℝ × ℝ,
      fourierBasis2D k y * fourierBasis2D l y = ∑ j ∈ box2D N, c j * fourierBasis2D j y := fun k l => by
    have hcos_mem : ∀ m : ℤ × ℤ, ∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y : ℝ × ℝ,
        Real.cos (2 * Real.pi * ((m.1 : ℝ) * y.1 + (m.2 : ℝ) * y.2)) = ∑ j ∈ box2D N, c j * fourierBasis2D j y := fun m => by
      let N := max m.1.natAbs m.2.natAbs
      have hm_in : m ∈ box2D N := mem_box2D_max m
      have hmn_in : -m ∈ box2D N := neg_mem_box2D hm_in
      rcases isPosMode2D_trichotomy m with ⟨rfl, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
      · refine ⟨0, fun j => if j = (0, 0) then 1 else 0, fun y => ?_⟩; simp [box2D, fourierBasis2D, h1]
      · refine ⟨N, fun j => if j = m then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
        rw [Finset.sum_eq_single m (fun j _ hj => by simp [hj]) (fun h => absurd hm_in h)]
        simp [fourierBasis2D, h1]
      · refine ⟨N, fun j => if j = -m then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
        rw [Finset.sum_eq_single (-m) (fun j _ hj => by simp [hj]) (fun h => absurd hmn_in h)]
        simp only [↓reduceIte, fourierBasis2D, h2, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
        rw [← Real.cos_neg]; congr 1; simp [Prod.fst_neg, Prod.snd_neg]; ring
    have hsin_mem : ∀ m : ℤ × ℤ, ∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y : ℝ × ℝ,
        Real.sin (2 * Real.pi * ((m.1 : ℝ) * y.1 + (m.2 : ℝ) * y.2)) = ∑ j ∈ box2D N, c j * fourierBasis2D j y := fun m => by
      let N := max m.1.natAbs m.2.natAbs
      have hm_in : m ∈ box2D N := mem_box2D_max m
      have hmn_in : -m ∈ box2D N := neg_mem_box2D hm_in
      rcases isPosMode2D_trichotomy m with ⟨rfl, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, fun _ => 0, fun y => by simp⟩
      · refine ⟨N, fun j => if j = -m then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
        rw [Finset.sum_eq_single (-m) (fun j _ hj => by simp [hj]) (fun h => absurd hmn_in h)]
        simp [fourierBasis2D, h1, h2]
      · refine ⟨N, fun j => if j = m then -(Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
        rw [Finset.sum_eq_single m (fun j _ hj => by simp [hj]) (fun h => absurd hm_in h)]
        simp only [↓reduceIte, fourierBasis2D, h1, h2, neg_mul, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
        rw [← Real.sin_neg]; congr 1; simp [Prod.fst_neg, Prod.snd_neg]; ring
    have hadd_span : ∀ (f₁ f₂ : ℝ × ℝ → ℝ),
        (∃ (N₁ : ℕ) (c₁ : ℤ × ℤ → ℝ), ∀ y, f₁ y = ∑ j ∈ box2D N₁, c₁ j * fourierBasis2D j y) →
        (∃ (N₂ : ℕ) (c₂ : ℤ × ℤ → ℝ), ∀ y, f₂ y = ∑ j ∈ box2D N₂, c₂ j * fourierBasis2D j y) →
        ∀ α β : ℝ, ∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y, α * f₁ y + β * f₂ y = ∑ j ∈ box2D N, c j * fourierBasis2D j y :=
      fun f₁ f₂ ⟨N₁, c₁, h₁⟩ ⟨N₂, c₂, h₂⟩ α β => by
        refine ⟨max N₁ N₂, fun j => α * (if j ∈ box2D N₁ then c₁ j else 0) + β * (if j ∈ box2D N₂ then c₂ j else 0), fun y => ?_⟩
        rw [h₁ y, h₂ y, Finset.mul_sum, Finset.mul_sum]
        have hs1 : ∑ j ∈ box2D (max N₁ N₂), α * (if j ∈ box2D N₁ then c₁ j else 0) * fourierBasis2D j y =
            ∑ j ∈ box2D N₁, α * (c₁ j * fourierBasis2D j y) := by
          rw [← Finset.sum_subset (box2D_mono (le_max_left N₁ N₂)) (fun j _ hj => by simp [hj])]
          exact Finset.sum_congr rfl fun j hj => by simp [hj]; ring
        have hs2 : ∑ j ∈ box2D (max N₁ N₂), β * (if j ∈ box2D N₂ then c₂ j else 0) * fourierBasis2D j y =
            ∑ j ∈ box2D N₂, β * (c₂ j * fourierBasis2D j y) := by
          rw [← Finset.sum_subset (box2D_mono (le_max_right N₁ N₂)) (fun j _ hj => by simp [hj])]
          exact Finset.sum_congr rfl fun j hj => by simp [hj]; ring
        rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    have htrig_mul : ∀ (p q : ℤ × ℤ),
        (∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y, Real.cos (2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2)) *
          Real.cos (2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2)) = ∑ j ∈ box2D N, c j * fourierBasis2D j y) ∧
        (∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y, Real.sin (2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2)) *
          Real.sin (2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2)) = ∑ j ∈ box2D N, c j * fourierBasis2D j y) ∧
        (∃ (N : ℕ) (c : ℤ × ℤ → ℝ), ∀ y, Real.cos (2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2)) *
          Real.sin (2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2)) = ∑ j ∈ box2D N, c j * fourierBasis2D j y) := fun p q => by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨N, c, hc⟩ := hadd_span _ _ (hcos_mem (p + q)) (hcos_mem (p - q)) (1 / 2) (1 / 2)
        refine ⟨N, c, fun y => ?_⟩; rw [← hc y]
        have ha : 2 * Real.pi * (((p + q).1 : ℝ) * y.1 + ((p + q).2 : ℝ) * y.2) =
            2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2) + 2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2) := by
          simp [Prod.fst_add, Prod.snd_add]; ring
        have hb : 2 * Real.pi * (((p - q).1 : ℝ) * y.1 + ((p - q).2 : ℝ) * y.2) =
            2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2) - 2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2) := by
          simp [Prod.fst_sub, Prod.snd_sub]; ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
      · obtain ⟨N, c, hc⟩ := hadd_span _ _ (hcos_mem (p - q)) (hcos_mem (p + q)) (1 / 2) (-1 / 2)
        refine ⟨N, c, fun y => ?_⟩; rw [← hc y]
        have ha : 2 * Real.pi * (((p - q).1 : ℝ) * y.1 + ((p - q).2 : ℝ) * y.2) =
            2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2) - 2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2) := by
          simp [Prod.fst_sub, Prod.snd_sub]; ring
        have hb : 2 * Real.pi * (((p + q).1 : ℝ) * y.1 + ((p + q).2 : ℝ) * y.2) =
            2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2) + 2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2) := by
          simp [Prod.fst_add, Prod.snd_add]; ring
        rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
      · obtain ⟨N, c, hc⟩ := hadd_span _ _ (hsin_mem (p + q)) (hsin_mem (q - p)) (1 / 2) (1 / 2)
        refine ⟨N, c, fun y => ?_⟩; rw [← hc y]
        have ha : 2 * Real.pi * (((p + q).1 : ℝ) * y.1 + ((p + q).2 : ℝ) * y.2) =
            2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2) + 2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2) := by
          simp [Prod.fst_add, Prod.snd_add]; ring
        have hb : 2 * Real.pi * (((q - p).1 : ℝ) * y.1 + ((q - p).2 : ℝ) * y.2) =
            -(2 * Real.pi * ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2) - 2 * Real.pi * ((q.1 : ℝ) * y.1 + (q.2 : ℝ) * y.2)) := by
          simp [Prod.fst_sub, Prod.snd_sub]; ring
        rw [ha, hb, Real.sin_neg, Real.sin_add, Real.sin_sub]; ring
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rcases isPosMode2D_trichotomy k with ⟨rfl, hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
      rcases isPosMode2D_trichotomy l with ⟨rfl, hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · exact ⟨0, fun j => if j = (0, 0) then 1 else 0, fun y => by simp [box2D, fourierBasis2D, hk1]⟩
    · refine ⟨max l.1.natAbs l.2.natAbs, fun j => if j = l then 1 else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (fun h => absurd (mem_box2D_max l) h)]
      simp [fourierBasis2D, hk1]
    · refine ⟨max l.1.natAbs l.2.natAbs, fun j => if j = l then 1 else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (fun h => absurd (mem_box2D_max l) h)]
      simp [fourierBasis2D, hk1]
    · refine ⟨max k.1.natAbs k.2.natAbs, fun j => if j = k then 1 else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd (mem_box2D_max k) h)]
      simp [fourierBasis2D, hl1]
    · obtain ⟨N, c, hc⟩ := (htrig_mul k l).1
      refine ⟨N, fun j => 2 * c j, fun y => ?_⟩
      conv_lhs => simp only [fourierBasis2D, hk1, hl1, ↓reduceIte]
      rw [mul_mul_mul_comm, hsq2, hc y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · obtain ⟨N, c, hc⟩ := (htrig_mul k (-l)).2.2
      refine ⟨N, fun j => 2 * c j, fun y => ?_⟩
      conv_lhs => simp only [fourierBasis2D, hk1, hl1, hl2, ↓reduceIte]
      rw [mul_mul_mul_comm, hsq2, hc y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · refine ⟨max k.1.natAbs k.2.natAbs, fun j => if j = k then 1 else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd (mem_box2D_max k) h)]
      simp [fourierBasis2D, hl1]
    · obtain ⟨N, c, hc⟩ := (htrig_mul l (-k)).2.2
      refine ⟨N, fun j => 2 * c j, fun y => ?_⟩
      conv_lhs => simp only [fourierBasis2D, hk1, hk2, hl1, ↓reduceIte]
      rw [mul_mul_mul_comm, hsq2, mul_comm (Real.sin _), hc y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · obtain ⟨N, c, hc⟩ := (htrig_mul (-k) (-l)).2.1
      refine ⟨N, fun j => 2 * c j, fun y => ?_⟩
      conv_lhs => simp only [fourierBasis2D, hk1, hk2, hl1, hl2, ↓reduceIte]
      rw [mul_mul_mul_comm, hsq2, hc y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  refine Algebra.adjoin_induction (p := fun x _ => IsTrigSpan x) ?_ ?_ ?_ ?_ hh
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨1, fun j => if j = (1, 0) then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single (1, 0) (fun j _ hj => by simp [hj]) (fun h => absurd (by simp [box2D]) h)]
      have hp : isPosMode2D (1, 0) := Or.inl zero_lt_one
      simp only [circleRe1, ContinuousMap.coe_mk, ↓reduceIte, fourierBasis2D, hp, Circle.coe_exp,
        Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
      exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * y.1)
    · refine ⟨1, fun j => if j = (-1, 0) then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single (-1, 0) (fun j _ hj => by simp [hj]) (fun h => absurd (by simp [box2D]) h)]
      have hnp : ¬isPosMode2D (-1, 0) := by simp [isPosMode2D]
      have hp : isPosMode2D (-((-1, 0) : ℤ × ℤ)) := Or.inl (by norm_num)
      simp only [circleIm1, ContinuousMap.coe_mk, ↓reduceIte, fourierBasis2D, hnp, hp, Circle.coe_exp,
        Prod.fst_neg, Prod.snd_neg, neg_neg, neg_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul,
        add_zero, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
      exact Complex.exp_ofReal_mul_I_im (2 * Real.pi * y.1)
    · refine ⟨1, fun j => if j = (0, 1) then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single (0, 1) (fun j _ hj => by simp [hj]) (fun h => absurd (by simp [box2D]) h)]
      have hp : isPosMode2D (0, 1) := Or.inr ⟨rfl, zero_lt_one⟩
      simp only [circleRe2, ContinuousMap.coe_mk, ↓reduceIte, fourierBasis2D, hp, Circle.coe_exp,
        Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add, ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
      exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * y.2)
    · refine ⟨1, fun j => if j = (0, -1) then (Real.sqrt 2)⁻¹ else 0, fun y => ?_⟩
      rw [Finset.sum_eq_single (0, -1) (fun j _ hj => by simp [hj]) (fun h => absurd (by simp [box2D]) h)]
      have hnp : ¬isPosMode2D (0, -1) := by simp [isPosMode2D]
      have hp : isPosMode2D (-((0, -1) : ℤ × ℤ)) := Or.inr ⟨by norm_num, by norm_num⟩
      simp only [circleIm2, ContinuousMap.coe_mk, ↓reduceIte, fourierBasis2D, hnp, hp, Circle.coe_exp,
        Prod.fst_neg, Prod.snd_neg, neg_neg, neg_zero, Int.cast_zero, zero_mul, Int.cast_one, one_mul,
        zero_add, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]
      exact Complex.exp_ofReal_mul_I_im (2 * Real.pi * y.2)
  · intro r; refine ⟨0, fun _ => r, fun y => ?_⟩; simp [box2D, fourierBasis2D, isPosMode2D]
  · intro x y _ _ ⟨N₁, a₁, h₁⟩ ⟨N₂, a₂, h₂⟩
    refine ⟨max N₁ N₂, fun j => (if j ∈ box2D N₁ then a₁ j else 0) + (if j ∈ box2D N₂ then a₂ j else 0), fun p => ?_⟩
    change x _ + y _ = _; rw [h₁ p, h₂ p]
    have hs1 : ∑ j ∈ box2D (max N₁ N₂), (if j ∈ box2D N₁ then a₁ j else 0) * fourierBasis2D j p =
        ∑ j ∈ box2D N₁, a₁ j * fourierBasis2D j p := by
      rw [← Finset.sum_subset (box2D_mono (le_max_left N₁ N₂)) (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    have hs2 : ∑ j ∈ box2D (max N₁ N₂), (if j ∈ box2D N₂ then a₂ j else 0) * fourierBasis2D j p =
        ∑ j ∈ box2D N₂, a₂ j * fourierBasis2D j p := by
      rw [← Finset.sum_subset (box2D_mono (le_max_right N₁ N₂)) (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro x y _ _ ⟨N₁, a₁, h₁⟩ ⟨N₂, a₂, h₂⟩
    choose Nkl ckl hkl using hbasis_mul
    let N := (box2D N₁ ×ˢ box2D N₂).sup fun p => Nkl p.1 p.2
    refine ⟨N, fun j => ∑ k ∈ box2D N₁, ∑ l ∈ box2D N₂, a₁ k * a₂ l * (if j ∈ box2D (Nkl k l) then ckl k l j else 0), fun p => ?_⟩
    change x _ * y _ = _; rw [h₁ p, h₂ p, Finset.sum_mul]
    simp_rw [Finset.mul_sum, show ∀ k l, a₁ k * fourierBasis2D k p * (a₂ l * fourierBasis2D l p) =
      a₁ k * a₂ l * (fourierBasis2D k p * fourierBasis2D l p) by intro k l; ring, hkl, Finset.mul_sum]
    have hsub : ∀ k ∈ box2D N₁, ∀ l ∈ box2D N₂,
        ∑ j ∈ box2D (Nkl k l), a₁ k * a₂ l * (ckl k l j * fourierBasis2D j p) =
        ∑ j ∈ box2D N, a₁ k * a₂ l * (if j ∈ box2D (Nkl k l) then ckl k l j else 0) * fourierBasis2D j p := fun k hk l hl => by
      have hle : Nkl k l ≤ N := Finset.le_sup (b := (k, l)) (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => Nkl q.1 q.2) (Finset.mem_product.mpr ⟨hk, hl⟩)
      rw [← Finset.sum_subset (box2D_mono hle) (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]; ring
    calc ∑ k ∈ box2D N₁, ∑ l ∈ box2D N₂, ∑ j ∈ box2D (Nkl k l), a₁ k * a₂ l * (ckl k l j * fourierBasis2D j p)
        = ∑ k ∈ box2D N₁, ∑ l ∈ box2D N₂, ∑ j ∈ box2D N, a₁ k * a₂ l * (if j ∈ box2D (Nkl k l) then ckl k l j else 0) * fourierBasis2D j p :=
          Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hsub k hk l hl
      _ = ∑ j ∈ box2D N, (∑ k ∈ box2D N₁, ∑ l ∈ box2D N₂, a₁ k * a₂ l * (if j ∈ box2D (Nkl k l) then ckl k l j else 0)) * fourierBasis2D j p := by
          have h1 : ∑ k ∈ box2D N₁, ∑ l ∈ box2D N₂, ∑ j ∈ box2D N, a₁ k * a₂ l * (if j ∈ box2D (Nkl k l) then ckl k l j else 0) * fourierBasis2D j p =
              ∑ k ∈ box2D N₁, ∑ j ∈ box2D N, ∑ l ∈ box2D N₂, a₁ k * a₂ l * (if j ∈ box2D (Nkl k l) then ckl k l j else 0) * fourierBasis2D j p :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

/-- Exact `L²([0, 1]²)` convergence of Fourier partial sums `P_N(torusEmbed L f) → torusEmbed L f`. -/
theorem tendsto_fourierPartialSum_L2 (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (f : TestFnR2) (hf : f.SupportedIn R) :
    Tendsto (fun N => ∫ y in unitSquare, (fourierPartialSum N (torusEmbed L f.toFun) y - torusEmbed L f.toFun y) ^ 2)
      atTop (nhds 0) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (R : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (R : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  let G : Circle × Circle → ℝ := fun z =>
    f.toFun ((L : ℝ) * (Complex.arg (z.1 : ℂ) / (2 * Real.pi)),
             (L : ℝ) * (Complex.arg (z.2 : ℂ) / (2 * Real.pi)))
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]; intro ⟨z₁, z₂⟩
    have hnear_neg1 : ∀ z : Circle, (z : ℂ) = -1 →
        ∀ᶠ w : Circle in 𝓝 z, (R : ℝ) < (L : ℝ) * |Complex.arg (w : ℂ)| / (2 * Real.pi) := fun z hz => by
      have harg_gt : 2 * Real.pi * (R : ℝ) / (L : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (2 * Real.pi * (R : ℝ) / (L : ℝ)) > -1 := by
        have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by positivity, harg_gt.le⟩)
          (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) harg_gt
        rwa [Real.cos_pi] at hlt
      have hopen : IsOpen {w : Circle | (w : ℂ).re < Real.cos (2 * Real.pi * (R : ℝ) / (L : ℝ))} :=
        isOpen_Iio.preimage (Complex.continuous_re.comp continuous_subtype_val)
      filter_upwards [hopen.mem_nhds (by show (z : ℂ).re < _; rw [hz]; simpa using hcos_lt)] with w hw
      have hw_re : (w : ℂ).re = Real.cos (Complex.arg (w : ℂ)) := by
        have h1 := Complex.cos_arg (show (w : ℂ) ≠ 0 from Circle.coe_ne_zero w)
        rw [Circle.norm_coe, div_one] at h1; exact h1.symm
      rw [hw_re, ← Real.cos_abs] at hw
      have habs_le : |Complex.arg (w : ℂ)| ≤ Real.pi := Complex.abs_arg_le_pi _
      have habs_gt : 2 * Real.pi * (R : ℝ) / (L : ℝ) < |Complex.arg (w : ℂ)| := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨abs_nonneg _, habs_le⟩)
          (Set.mem_Icc.mpr ⟨by positivity, harg_gt.le⟩) hle) hw
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have := (div_lt_iff₀ hLpos).mp habs_gt; linarith
    by_cases h1 : (z₁ : ℂ) = -1
    · have hev : G =ᶠ[𝓝 (z₁, z₂)] fun _ => 0 := by
        rw [nhds_prod_eq]
        filter_upwards [(hnear_neg1 z₁ h1).prod_mk (Filter.univ_mem : ∀ᶠ _ : Circle in 𝓝 z₂, True)] with w hw
        dsimp only [G]
        have hgt : (R : ℝ) < |(L : ℝ) * (Complex.arg (w.1 : ℂ) / (2 * Real.pi))| := by
          rw [abs_mul, abs_of_pos hLpos, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← mul_div_assoc]; exact hw.1
        rcases lt_or_ge ((L : ℝ) * (Complex.arg (w.1 : ℂ) / (2 * Real.pi))) 0 with hlt | hge
        · rw [abs_of_neg hlt] at hgt; exact hf _ (Or.inl (by dsimp; linarith))
        · rw [abs_of_nonneg hge] at hgt; exact hf _ (Or.inr (Or.inl (by dsimp; linarith)))
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    · by_cases h2 : (z₂ : ℂ) = -1
      · have hev : G =ᶠ[𝓝 (z₁, z₂)] fun _ => 0 := by
          rw [nhds_prod_eq]
          filter_upwards [(Eventually.of_forall fun _ : Circle => True.intro).prod_mk (hnear_neg1 z₂ h2)] with w hw
          dsimp only [G]
          have hgt : (R : ℝ) < |(L : ℝ) * (Complex.arg (w.2 : ℂ) / (2 * Real.pi))| := by
            rw [abs_mul, abs_of_pos hLpos, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← mul_div_assoc]; exact hw.2
          rcases lt_or_ge ((L : ℝ) * (Complex.arg (w.2 : ℂ) / (2 * Real.pi))) 0 with hlt | hge
          · rw [abs_of_neg hlt] at hgt; exact hf _ (Or.inr (Or.inr (Or.inl (by dsimp; linarith))))
          · rw [abs_of_nonneg hge] at hgt; exact hf _ (Or.inr (Or.inr (Or.inr (by dsimp; linarith))))
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
      · have hslit : ∀ z : Circle, (z : ℂ) ≠ -1 → (z : ℂ) ∈ Complex.slitPlane := fun z hz => by
          rw [Complex.mem_slitPlane_iff]; by_cases him : (z : ℂ).im = 0
          · left
            have hre2 : (z : ℂ).re ^ 2 = 1 := by
              have hns := Complex.normSq_eq_norm_sq (z : ℂ)
              rw [Circle.norm_coe, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hns
              exact hns
            rcases sq_eq_one_iff.mp hre2 with hre1 | hrem1
            · linarith
            · exact absurd (Complex.ext hrem1 (by simpa using him)) hz
          · right; exact him
        have ha1 : ContinuousAt (fun z : Circle => (L : ℝ) * (Complex.arg (z : ℂ) / (2 * Real.pi))) z₁ :=
          continuousAt_const.mul (((Complex.continuousAt_arg (hslit z₁ h1)).comp continuous_subtype_val.continuousAt).div_const _)
        have ha2 : ContinuousAt (fun z : Circle => (L : ℝ) * (Complex.arg (z : ℂ) / (2 * Real.pi))) z₂ :=
          continuousAt_const.mul (((Complex.continuousAt_arg (hslit z₂ h2)).comp continuous_subtype_val.continuousAt).div_const _)
        have hpair : ContinuousAt (fun z : Circle × Circle =>
            ((L : ℝ) * (Complex.arg (z.1 : ℂ) / (2 * Real.pi)),
             (L : ℝ) * (Complex.arg (z.2 : ℂ) / (2 * Real.pi)))) (z₁, z₂) := by
          have hc1 : ContinuousAt (fun z : Circle × Circle => (L : ℝ) * (Complex.arg (z.1 : ℂ) / (2 * Real.pi))) (z₁, z₂) := by
            simpa only [Function.comp_def] using ContinuousAt.comp (f := Prod.fst) ha1 (continuousAt_fst (p := (z₁, z₂)))
          have hc2 : ContinuousAt (fun z : Circle × Circle => (L : ℝ) * (Complex.arg (z.2 : ℂ) / (2 * Real.pi))) (z₁, z₂) := by
            simpa only [Function.comp_def] using ContinuousAt.comp (f := Prod.snd) ha2 (continuousAt_snd (p := (z₁, z₂)))
          exact hc1.prodMk hc2
        exact f.continuous.continuousAt.comp hpair
  have hG_eq : ∀ y ∈ unitSquare, y.1 ≠ 1 / 2 → y.2 ≠ 1 / 2 →
      G (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2)) = torusEmbed L f.toFun y := fun y hy h1 h2 => by
    have harg1d : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ 1 / 2 →
        Complex.arg (Circle.exp (2 * Real.pi * t) : ℂ) / (2 * Real.pi) = if t ≤ 1 / 2 then t else t - 1 := fun t ht hne => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [if_pos hlt.le]
        have h1 : Complex.arg (Circle.exp (2 * Real.pi * t) : ℂ) = 2 * Real.pi * t := by
          rw [Circle.coe_exp, Complex.exp_mul_I]
          exact Complex.arg_cos_add_sin_mul_I ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        rw [h1]; field_simp [Real.pi_ne_zero]
      · rw [if_neg (not_le.mpr hgt)]
        have hper : (Circle.exp (2 * Real.pi * t) : ℂ) = Complex.cos (2 * Real.pi * (t - 1) : ℝ) + Complex.sin (2 * Real.pi * (t - 1) : ℝ) * Complex.I := by
          rw [Circle.coe_exp, ← Complex.exp_mul_I]
          have harg : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * (t - 1) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have h1 : Complex.arg (Circle.exp (2 * Real.pi * t) : ℂ) = 2 * Real.pi * (t - 1) := by
          rw [hper]; exact Complex.arg_cos_add_sin_mul_I ⟨by nlinarith [Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
        rw [h1]; field_simp [Real.pi_ne_zero]
    unfold G torusEmbed; rw [harg1d y.1 hy.1 h1, harg1d y.2 hy.2 h2]
    congr 1; exact Prod.ext (by split_ifs <;> rfl) (by split_ifs <;> rfl)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨⟨p, hp_mem⟩, hp_dist⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    trigSubalg trigSubalg_separatesPoints G hG_cont (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
  obtain ⟨N₀, a, ha⟩ := isTrigSpan_of_mem p hp_mem
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  let u : ℝ × ℝ → ℝ := torusEmbed L f.toFun
  let b : ℤ × ℤ → ℝ := fun j => if j ∈ box2D N₀ then a j else 0
  let Q : ℝ × ℝ → ℝ := fun y => ∑ j ∈ box2D N, b j * fourierBasis2D j y
  have hQ_eq : ∀ y : ℝ × ℝ, Q y = p (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2)) := fun y => by
    rw [ha y]; dsimp only [Q, b]
    rw [← Finset.sum_subset (box2D_mono hN) (fun j _ hj => by simp [hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have hu2_int : IntegrableOn (fun y => u y ^ 2) unitSquare volume :=
    (integrableOn_const (C := f.supNorm ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((measurable_torusEmbed L f.measurable).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_torusEmbed_le L f.abs_le_supNorm y) 2)
  have hlin_int : ∀ (c : ℤ × ℤ → ℝ), IntegrableOn (fun y => (∑ j ∈ box2D N, c j * fourierBasis2D j y) ^ 2) unitSquare volume := fun c =>
    ((continuous_finsetSum (box2D N) fun j _ => (continuous_const (y := c j)).mul (continuous_fourierBasis2D j)).pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hcross_int : ∀ (c : ℤ × ℤ → ℝ), IntegrableOn (fun y => (∑ j ∈ box2D N, c j * fourierBasis2D j y) * u y) unitSquare volume := fun c => by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn
      (continuous_finsetSum (box2D N) fun j _ => (continuous_const (y := c j)).mul (continuous_fourierBasis2D j)).continuousOn
    exact (integrableOn_const (C := max C 0 * f.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((Finset.measurable_sum (box2D N) fun j _ => (continuous_fourierBasis2D j).measurable.const_mul (c j)).mul
        (measurable_torusEmbed L f.measurable)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
          (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_nonneg _) (le_max_right _ _))
  have hparseval_lin : ∀ c : ℤ × ℤ → ℝ,
      ∫ y in unitSquare, ((∑ j ∈ box2D N, c j * fourierBasis2D j y) - u y) ^ 2 =
      (∫ y in unitSquare, u y ^ 2) - ∑ j ∈ box2D N, fourierCoeff2D u j ^ 2 +
        ∑ j ∈ box2D N, (c j - fourierCoeff2D u j) ^ 2 := fun c => by
    have hsq_sum : ∫ y in unitSquare, (∑ j ∈ box2D N, c j * fourierBasis2D j y) ^ 2 = ∑ j ∈ box2D N, c j ^ 2 := by
      have hexp : ∀ y, (∑ j ∈ box2D N, c j * fourierBasis2D j y) ^ 2 =
          ∑ j ∈ box2D N, ∑ k ∈ box2D N, (c j * c k) * (fourierBasis2D j y * fourierBasis2D k y) := fun y => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp]
      have hjk_int : ∀ j k : ℤ × ℤ, IntegrableOn (fun y => (c j * c k) * (fourierBasis2D j y * fourierBasis2D k y)) unitSquare volume := fun j k =>
        ((continuous_const (y := c j * c k)).mul ((continuous_fourierBasis2D j).mul (continuous_fourierBasis2D k))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
        (f := fun j y => ∑ k ∈ box2D N, (c j * c k) * (fourierBasis2D j y * fourierBasis2D k y))
        fun j _ => integrable_finsetSum (box2D N) fun k _ => hjk_int j k]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
        (f := fun k y => (c j * c k) * (fourierBasis2D j y * fourierBasis2D k y))
        fun k _ => hjk_int j k]
      simp_rw [integral_const_mul, integral_unitSquare_fourierBasis2D_mul]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd hj h)]
      simp [sq]
    have hcr_sum : ∫ y in unitSquare, (∑ j ∈ box2D N, c j * fourierBasis2D j y) * u y = ∑ j ∈ box2D N, c j * fourierCoeff2D u j := by
      have hexp : ∀ y, (∑ j ∈ box2D N, c j * fourierBasis2D j y) * u y =
          ∑ j ∈ box2D N, c j * (u y * fourierBasis2D j y) := fun y => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N) (f := fun j y => c j * (u y * fourierBasis2D j y)) fun j _ =>
        ((integrableOn_const (C := |c j| * (f.supNorm * Real.sqrt 2)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (((measurable_torusEmbed L f.measurable).mul (continuous_fourierBasis2D j).measurable).const_mul (c j)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y)
              (abs_fourierBasis2D_le j y) (abs_nonneg _) f.supNorm_nonneg) (abs_nonneg _)))]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl
    have hexp2 : (fun y => ((∑ j ∈ box2D N, c j * fourierBasis2D j y) - u y) ^ 2) =
        fun y => ((∑ j ∈ box2D N, c j * fourierBasis2D j y) ^ 2 - 2 * ((∑ j ∈ box2D N, c j * fourierBasis2D j y) * u y)) + u y ^ 2 :=
      funext fun y => by ring
    have hsub_int : IntegrableOn (fun y => (∑ j ∈ box2D N, c j * fourierBasis2D j y) ^ 2 -
        2 * ((∑ j ∈ box2D N, c j * fourierBasis2D j y) * u y)) unitSquare volume :=
      (hlin_int c).sub ((hcross_int c).const_mul 2)
    rw [hexp2, integral_add hsub_int hu2_int,
      integral_sub (hlin_int c) ((hcross_int c).const_mul 2), integral_const_mul, hsq_sum, hcr_sum]
    have halg : ∑ j ∈ box2D N, (c j - fourierCoeff2D u j) ^ 2 =
        ∑ j ∈ box2D N, c j ^ 2 - 2 * ∑ j ∈ box2D N, c j * fourierCoeff2D u j + ∑ j ∈ box2D N, fourierCoeff2D u j ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linarith
  have hproj_le : ∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2 ≤ ∫ y in unitSquare, (Q y - u y) ^ 2 := by
    have h1 := hparseval_lin (fourierCoeff2D u)
    have h2 := hparseval_lin b
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero] at h1
    change ∫ y in unitSquare, (∑ j ∈ box2D N, fourierCoeff2D u j * fourierBasis2D j y - u y) ^ 2 ≤ _
    rw [h1, h2]; linarith [Finset.sum_nonneg (s := box2D N) fun j _ => sq_nonneg (b j - fourierCoeff2D u j)]
  have hQ_lt : ∫ y in unitSquare, (Q y - u y) ^ 2 < ε := by
    have hz1 : volume {y : ℝ × ℝ | y.1 = 1 / 2} = 0 := by
      rw [show {y : ℝ × ℝ | y.1 = 1 / 2} = {(1 / 2 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hz2 : volume {y : ℝ × ℝ | y.2 = 1 / 2} = 0 := by
      rw [show {y : ℝ × ℝ | y.2 = 1 / 2} = (Set.univ : Set ℝ) ×ˢ {(1 / 2 : ℝ)} by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hpt : ∀ᵐ y ∂(volume.restrict unitSquare), (Q y - u y) ^ 2 ≤ ε / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_unitSquare,
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1 / 2),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1 / 2)] with y hy h1 h2
      dsimp only [u]; rw [hQ_eq y, ← hG_eq y hy h1 h2, ← sq_abs]
      have hd : |p (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2)) -
          G (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2))| < Real.sqrt (ε / 2) := by
        simpa [Real.norm_eq_abs] using hp_dist (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2))
      exact (pow_le_pow_left₀ (abs_nonneg _) hd.le 2).trans_eq (Real.sq_sqrt (half_pos hε).le)
    have hQ_int : IntegrableOn (fun y => (Q y - u y) ^ 2) unitSquare volume := by
      have hexp : (fun y => (Q y - u y) ^ 2) = fun y => (Q y ^ 2 - 2 * (Q y * u y)) + u y ^ 2 := funext fun y => by ring
      rw [hexp]; exact ((hlin_int b).sub ((hcross_int b).const_mul 2)).add hu2_int
    have hle := integral_mono_ae hQ_int (integrableOn_const (C := ε / 2)
      (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_mul] at hle
    exact hle.trans_lt (half_lt_self hε)
  exact hproj_le.trans_lt hQ_lt

/-- Parseval's identity for `torusEmbed L f` and `torusEmbed L g`:
`L² ∑_{j ∈ box2D N} c_j(f) c_j(g) → ⟨f, g⟩_{L²(ℝ²)}` as `N → ∞`. -/
theorem tendsto_sum_fourierCoeff2D_mul (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    Tendsto (fun N => (L : ℝ) ^ 2 * ∑ j ∈ box2D N,
        fourierCoeff2D (torusEmbed L f.toFun) j * fourierCoeff2D (torusEmbed L g.toFun) j)
      atTop (nhds (TestFnR2.l2Inner f g)) := by
  rw [← integral_torusEmbed_mul_eq_l2Inner L R hL f g hf hg]
  refine Tendsto.const_mul ((L : ℝ) ^ 2) ?_
  let u := torusEmbed L f.toFun
  let v := torusEmbed L g.toFun
  have hdiff : ∀ N, |∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D v j - ∫ y in unitSquare, u y * v y| ≤
      g.supNorm * Real.sqrt (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2) := fun N => by
    have hP_cont : Continuous (fourierPartialSum N u) :=
      continuous_finsetSum (box2D N) fun j _ => continuous_const.mul (continuous_fourierBasis2D j)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hP_cont.continuousOn
    have hsum_eq : ∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D v j =
        ∫ y in unitSquare, fourierPartialSum N u y * v y := by
      unfold fourierPartialSum; simp_rw [Finset.sum_mul]
      rw [integral_finsetSum (box2D N) (f := fun j y => fourierCoeff2D u j * fourierBasis2D j y * v y) fun j _ =>
        (integrableOn_const (C := |fourierCoeff2D u j| * (Real.sqrt 2 * g.supNorm)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (((continuous_fourierBasis2D j).measurable.const_mul (fourierCoeff2D u j)).mul (measurable_torusEmbed L g.measurable)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_fourierBasis2D_le j y) (abs_torusEmbed_le L g.abs_le_supNorm y)
              (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun y => fourierCoeff2D u j * fourierBasis2D j y * v y) = fun y => fourierCoeff2D u j * (v y * fourierBasis2D j y) :=
        funext fun y => by ring
      rw [this, integral_const_mul]; rfl
    have hint_uv : IntegrableOn (fun y => u y * v y) unitSquare volume :=
      (integrableOn_const (C := f.supNorm * g.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((measurable_torusEmbed L f.measurable).mul (measurable_torusEmbed L g.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_torusEmbed_le L g.abs_le_supNorm y)
            (abs_nonneg _) f.supNorm_nonneg)
    have hint_Pv : IntegrableOn (fun y => fourierPartialSum N u y * v y) unitSquare volume :=
      (integrableOn_const (C := max C 0 * g.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hP_cont.measurable.mul (measurable_torusEmbed L g.measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
            (abs_torusEmbed_le L g.abs_le_supNorm y) (abs_nonneg _) (le_max_right _ _))
    have hint_Pu2 : IntegrableOn (fun y => (fourierPartialSum N u y - u y) ^ 2) unitSquare volume :=
      (integrableOn_const (C := (max C 0 + f.supNorm) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((hP_cont.measurable.sub (measurable_torusEmbed L f.measurable)).pow_const 2).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
            ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
            (abs_torusEmbed_le L f.abs_le_supNorm y))) 2)
    have hint_v2 : IntegrableOn (fun y => v y ^ 2) unitSquare volume :=
      (integrableOn_const (C := g.supNorm ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((measurable_torusEmbed L g.measurable).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_torusEmbed_le L g.abs_le_supNorm y) 2)
    rw [hsum_eq, ← integral_sub hint_Pv hint_uv]
    have hcs := integral_mul_cauchy_schwarz (μ := volume.restrict unitSquare)
      (hP_cont.measurable.sub (measurable_torusEmbed L f.measurable)) (measurable_torusEmbed L g.measurable) hint_Pu2 hint_v2
    have hv2 : ∫ y in unitSquare, v y ^ 2 ≤ g.supNorm ^ 2 := by
      calc ∫ y in unitSquare, v y ^ 2 ≤ ∫ _y in unitSquare, g.supNorm ^ 2 :=
            integral_mono hint_v2 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
              fun y => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_torusEmbed_le L g.abs_le_supNorm y) 2
        _ = g.supNorm ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_mul]
    have hrew : (fun y => fourierPartialSum N u y * v y - u y * v y) = fun y => (fourierPartialSum N u y - u y) * v y :=
      funext fun y => by ring
    rw [hrew]
    have hsq : |∫ y in unitSquare, (fourierPartialSum N u y - u y) * v y| ^ 2 ≤
        (g.supNorm * Real.sqrt (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact hcs.trans ((mul_le_mul_of_nonneg_left hv2 (integral_nonneg fun _ => sq_nonneg _)).trans_eq (mul_comm _ _))
    nlinarith [abs_nonneg (∫ y in unitSquare, (fourierPartialSum N u y - u y) * v y),
      mul_nonneg g.supNorm_nonneg (Real.sqrt_nonneg (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2))]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => by simpa [Real.norm_eq_abs] using hdiff N) ?_
  simpa [Real.sqrt_zero, mul_zero] using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_fourierPartialSum_L2 L R hL f hf)).const_mul g.supNorm

end

end EverythingIsALie.Bridge.Phi42D
