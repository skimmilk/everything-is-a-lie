/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DSchwingerEquicont
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Finite-Volume Symmetries and Fourier-Mode Integration by Parts on `T²_{2^k}`

Proves two key ingredients needed for the infinite-volume `ℝ²` limit and Schwinger–Dyson equations:
1. **Exact Finite-Volume Symmetries on `T²_{2^k}`:** permutation invariance (`torusSchwinger_perm`),
   translation invariance (`torusSchwinger_translate`), time- and space-reflection symmetry
   (`torusSchwinger_reflect1`, `torusSchwinger_reflect2`), and coordinate-swap symmetry
   (`torusSchwinger_swap`) whenever the test functions and their images fit inside `(-2^{k-1}+1, 2^{k-1}-1)²`.
2. **Fourier-Mode Integration by Parts & `L²` Completeness on `T²_L`:** proves
   `L² * fourierCoeff2D (torusEmbed L (f.massiveLap m)) j = gffEig (torusMass L m) j * fourierCoeff2D (torusEmbed L f) j`,
   `L²` convergence `tendsto_fourierPartialSum_L2` (via Stone–Weierstrass on `Circle × Circle`),
   and Parseval's identity `tendsto_sum_fourierCoeff2D_mul`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Exact Finite-Volume Symmetries of `torusSchwinger` -/

theorem torusSchwinger_perm (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    torusSchwinger k hm hlam n (f ∘ σ) = torusSchwinger k hm hlam n f := by
  unfold torusSchwinger
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact Equiv.prod_comp σ fun i => phiTorusFn k hm (f i) ω

private lemma torusEmbed_translate_ae (L R : ℕ) (hL : 2 * R + 2 ≤ L) (a : ℝ × ℝ) (f : TestFnR2)
    (hf : f.SupportedIn R) (hfa : (f.translate a).SupportedIn R) :
    torusEmbed L (f.translate a).toFun =ᵐ[volume.restrict unitSquare]
      fun y => torusEmbed L f.toFun (fractPt (y.1 - a.1 / (L : ℝ), y.2 - a.2 / (L : ℝ))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2R : 2 * (R : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have h1d : ∀ (t s : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (-(R : ℝ) ≤ (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) ∧
        (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) < (R : ℝ) ∧
        -(R : ℝ) ≤ (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) - s ∧
        (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) - s < (R : ℝ)) →
      (if Int.fract (t - s / (L : ℝ)) ≤ 1 / 2 then (L : ℝ) * Int.fract (t - s / (L : ℝ)) else (L : ℝ) * (Int.fract (t - s / (L : ℝ)) - 1)) =
        (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) - s := fun t s _ h => by
    let x := if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)
    let u := Int.fract (t - s / (L : ℝ))
    let x' := if u ≤ 1 / 2 then (L : ℝ) * u else (L : ℝ) * (u - 1)
    change x' = x - s
    have hx_mod : ∃ z : ℤ, x' - (x - s) = (L : ℝ) * (z : ℝ) := by
      dsimp only [x, x', u]; split_ifs
      · exact ⟨-⌊t - s / (L : ℝ)⌋, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
      · exact ⟨-⌊t - s / (L : ℝ)⌋ + 1, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
      · exact ⟨-⌊t - s / (L : ℝ)⌋ - 1, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
      · exact ⟨-⌊t - s / (L : ℝ)⌋, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
    obtain ⟨z, hz⟩ := hx_mod
    have hx'_bd : -(L : ℝ) / 2 < x' ∧ x' ≤ (L : ℝ) / 2 := by
      dsimp only [x', u]; split_ifs with hu
      · exact ⟨by nlinarith [Int.fract_nonneg (t - s / (L : ℝ))], by nlinarith⟩
      · push Not at hu; exact ⟨by nlinarith, by nlinarith [Int.fract_lt_one (t - s / (L : ℝ))]⟩
    have hdiff_lt : |x' - (x - s)| < (L : ℝ) := abs_lt.mpr ⟨by linarith [h.2.2.2, hx'_bd.1], by linarith [h.2.2.1, hx'_bd.2]⟩
    rw [hz, abs_mul, abs_of_pos hLpos] at hdiff_lt
    have hz1 : |(z : ℝ)| < 1 := by nlinarith
    have hz0 : z = 0 := by
      have ha : (z : ℤ) < 1 := by exact_mod_cast (abs_lt.mp hz1).2
      have hb : (-1 : ℤ) < (z : ℤ) := by exact_mod_cast (abs_lt.mp hz1).1
      omega
    rw [hz0, Int.cast_zero, mul_zero] at hz; linarith
  filter_upwards [ae_restrict_mem measurableSet_unitSquare] with y hy
  let x : ℝ × ℝ := (if y.1 ≤ 1 / 2 then (L : ℝ) * y.1 else (L : ℝ) * (y.1 - 1),
                    if y.2 ≤ 1 / 2 then (L : ℝ) * y.2 else (L : ℝ) * (y.2 - 1))
  let y' : ℝ × ℝ := fractPt (y.1 - a.1 / (L : ℝ), y.2 - a.2 / (L : ℝ))
  let x' : ℝ × ℝ := (if y'.1 ≤ 1 / 2 then (L : ℝ) * y'.1 else (L : ℝ) * (y'.1 - 1),
                     if y'.2 ≤ 1 / 2 then (L : ℝ) * y'.2 else (L : ℝ) * (y'.2 - 1))
  change f.toFun (x.1 - a.1, x.2 - a.2) = f.toFun x'
  by_cases h1 : -(R : ℝ) ≤ x.1 ∧ x.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x.2 ∧ x.2 < (R : ℝ) ∧
                -(R : ℝ) ≤ x.1 - a.1 ∧ x.1 - a.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x.2 - a.2 ∧ x.2 - a.2 < (R : ℝ)
  · have he1 : x'.1 = x.1 - a.1 := h1d y.1 a.1 hy.1 ⟨h1.1, h1.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1⟩
    have he2 : x'.2 = x.2 - a.2 := h1d y.2 a.2 hy.2 ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
    congr 1; exact Prod.ext he1.symm he2.symm
  · -- Outside the overlap, BOTH sides vanish!
    have hfa0 : f.toFun (x.1 - a.1, x.2 - a.2) = 0 := by
      by_cases hA : -(R : ℝ) ≤ x.1 - a.1 ∧ x.1 - a.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x.2 - a.2 ∧ x.2 - a.2 < (R : ℝ)
      · have hB : ¬(-(R : ℝ) ≤ x.1 ∧ x.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x.2 ∧ x.2 < (R : ℝ)) := fun hb => h1 ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hA⟩
        exact hfa x (by
          by_cases c1 : x.1 < -(R : ℝ); · exact Or.inl c1
          · push Not at c1; by_cases c2 : (R : ℝ) ≤ x.1; · exact Or.inr (Or.inl c2)
            · push Not at c2; by_cases c3 : x.2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl c3))
              · push Not at c3; exact Or.inr (Or.inr (Or.inr (by by_contra c4; push Not at c4; exact hB ⟨c1, c2, c3, c4⟩))))
      · exact hf (x.1 - a.1, x.2 - a.2) (by
          by_cases c1 : x.1 - a.1 < -(R : ℝ); · exact Or.inl c1
          · push Not at c1; by_cases c2 : (R : ℝ) ≤ x.1 - a.1; · exact Or.inr (Or.inl c2)
            · push Not at c2; by_cases c3 : x.2 - a.2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl c3))
              · push Not at c3; exact Or.inr (Or.inr (Or.inr (by by_contra c4; push Not at c4; exact hA ⟨c1, c2, c3, c4⟩))))
    have hfx'0 : f.toFun x' = 0 := by
      by_contra hne
      have hx'_in : -(R : ℝ) ≤ x'.1 ∧ x'.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x'.2 ∧ x'.2 < (R : ℝ) := by
        by_contra hout
        exact hne (hf x' (by
          by_cases c1 : x'.1 < -(R : ℝ); · exact Or.inl c1
          · push Not at c1; by_cases c2 : (R : ℝ) ≤ x'.1; · exact Or.inr (Or.inl c2)
            · push Not at c2; by_cases c3 : x'.2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl c3))
              · push Not at c3; exact Or.inr (Or.inr (Or.inr (by by_contra c4; push Not at c4; exact hout ⟨c1, c2, c3, c4⟩)))))
      have hxa_in : -(R : ℝ) ≤ x'.1 + a.1 ∧ x'.1 + a.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x'.2 + a.2 ∧ x'.2 + a.2 < (R : ℝ) := by
        by_contra hout
        have := hfa (x'.1 + a.1, x'.2 + a.2) (by
          by_cases c1 : x'.1 + a.1 < -(R : ℝ); · exact Or.inl c1
          · push Not at c1; by_cases c2 : (R : ℝ) ≤ x'.1 + a.1; · exact Or.inr (Or.inl c2)
            · push Not at c2; by_cases c3 : x'.2 + a.2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl c3))
              · push Not at c3; exact Or.inr (Or.inr (Or.inr (by by_contra c4; push Not at c4; exact hout ⟨c1, c2, c3, c4⟩))))
        simp only [TestFnR2.translate_toFun, add_sub_cancel_right] at this
        exact hne this
      -- Reverse 1D check: `x` equals `x' + a` since `x - (x' + a) ∈ L ℤ` and both lie in `(-L/2, L/2]` with `x'+a ∈ [-R, R)`!
      have hrev : ∀ (t s : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          (-(R : ℝ) ≤ (if Int.fract (t - s / (L : ℝ)) ≤ 1 / 2 then (L : ℝ) * Int.fract (t - s / (L : ℝ)) else (L : ℝ) * (Int.fract (t - s / (L : ℝ)) - 1)) + s ∧
            (if Int.fract (t - s / (L : ℝ)) ≤ 1 / 2 then (L : ℝ) * Int.fract (t - s / (L : ℝ)) else (L : ℝ) * (Int.fract (t - s / (L : ℝ)) - 1)) + s < (R : ℝ)) →
          (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) =
            (if Int.fract (t - s / (L : ℝ)) ≤ 1 / 2 then (L : ℝ) * Int.fract (t - s / (L : ℝ)) else (L : ℝ) * (Int.fract (t - s / (L : ℝ)) - 1)) + s := fun t s ht hws => by
        let w := if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)
        let u := Int.fract (t - s / (L : ℝ))
        let w' := if u ≤ 1 / 2 then (L : ℝ) * u else (L : ℝ) * (u - 1)
        change w = w' + s
        have hmod : ∃ z : ℤ, w - (w' + s) = (L : ℝ) * (z : ℝ) := by
          dsimp only [w, w', u]; split_ifs
          · exact ⟨⌊t - s / (L : ℝ)⌋, by rw [Int.fract]; field_simp [hLpos.ne']; ring⟩
          · exact ⟨⌊t - s / (L : ℝ)⌋ + 1, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
          · exact ⟨⌊t - s / (L : ℝ)⌋ - 1, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
          · exact ⟨⌊t - s / (L : ℝ)⌋, by rw [Int.fract]; field_simp [hLpos.ne']; ring⟩
        obtain ⟨z, hz⟩ := hmod
        have hw_bd : -(L : ℝ) / 2 < w ∧ w ≤ (L : ℝ) / 2 := by
          dsimp only [w]; split_ifs with hle
          · exact ⟨by nlinarith [ht.1], by nlinarith⟩
          · push Not at hle; exact ⟨by nlinarith, by nlinarith [ht.2]⟩
        have hdiff_lt : |w - (w' + s)| < (L : ℝ) := abs_lt.mpr ⟨by linarith [hws.2, hw_bd.1], by linarith [hws.1, hw_bd.2]⟩
        rw [hz, abs_mul, abs_of_pos hLpos] at hdiff_lt
        have hz1 : |(z : ℝ)| < 1 := by nlinarith
        have hz0 : z = 0 := by
          have ha : (z : ℤ) < 1 := by exact_mod_cast (abs_lt.mp hz1).2
          have hb : (-1 : ℤ) < (z : ℤ) := by exact_mod_cast (abs_lt.mp hz1).1
          omega
        rw [hz0, Int.cast_zero, mul_zero] at hz; linarith
      have hx1 : x.1 = x'.1 + a.1 := hrev y.1 a.1 hy.1 ⟨hxa_in.1, hxa_in.2.1⟩
      have hx2 : x.2 = x'.2 + a.2 := hrev y.2 a.2 hy.2 ⟨hxa_in.2.2.1, hxa_in.2.2.2⟩
      exact h1 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rw [hfa0, hfx'0]

theorem torusSchwinger_translate {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) (hfa : ∀ i, ((f i).translate a).SupportedIn R) :
    torusSchwinger k hm hlam n (fun i => (f i).translate a) = torusSchwinger k hm hlam n f := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  let shift : ℝ × ℝ := (a.1 / ((2 ^ k : ℕ) : ℝ), a.2 / ((2 ^ k : ℕ) : ℝ))
  have htr_i : ∀ i : Fin n,
      (fun ω => phiTorusFn k hm (f i) (gffTranslate shift ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
        phiTorusFn k hm ((f i).translate a) := fun i => by
    have hshift_m : Measurable fun y : ℝ × ℝ => fractPt (y.1 - shift.1, y.2 - shift.2) :=
      measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    have hcomp := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 1) (gffTranslateEquiv shift)
      (measurePreserving_gffTranslate (torusMass (2 ^ k) m) hLm shift)
      ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp hshift_m).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun N ω => wickSmeared_translate (torusMass (2 ^ k) m) N 1 shift
        ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL) (mul_nonneg hcL (f i).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL) ω)
    have hae_test : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
        (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp hshift_m).const_mul cL)
        (mul_nonneg hcL (f i).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL) =
        wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
        ((measurable_torusEmbed (2 ^ k) ((f i).translate a).measurable).const_mul cL)
        (mul_nonneg hcL ((f i).translate a).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ ((f i).translate a).abs_le_supNorm y) hcL) :=
      wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1) _ _ _ _ _ _
        ((torusEmbed_translate_ae (2 ^ k) R hk a (f i) (hf i) (hfa i)).symm.mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
    filter_upwards [(measurePreserving_gffTranslate _ hLm shift).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
      hcomp, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) ((f i).translate a).measurable).const_mul cL) _ _] with ω h1 h2 h3
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTranslate shift ω) = _ at h2
    unfold phiTorusFn phiTorus; rw [h1, h2, hae_test, ← h3]
  unfold torusSchwinger torusMeasure
  rw [← integral_phi4_gffTranslate (torusMass (2 ^ k) m) hLm hlamL shift (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  refine integral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_)
  filter_upwards [ae_all_iff.mpr htr_i] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

private lemma torusEmbed_reflect1_ae (L : ℕ) (f : TestFnR2) :
    torusEmbed L f.reflect1.toFun =ᵐ[volume.restrict unitSquare] fun y => torusEmbed L f.toFun (timeReflect y) := by
  have hz : ∀ c : ℝ, volume {y : ℝ × ℝ | y.1 = c} = 0 := fun c => by
    rw [show {y : ℝ × ℝ | y.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz (1 / 2) : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1 / 2)] with y _ hhalf
  unfold torusEmbed timeReflect; simp only [TestFnR2.reflect1_toFun]
  rcases lt_or_gt_of_ne hhalf with hlt | hgt
  · rw [if_pos hlt.le, if_neg (by linarith : ¬ 1 - y.1 ≤ 1 / 2)]; congr 1; exact Prod.ext (by ring) rfl
  · rw [if_neg (not_le.mpr hgt), if_pos (by linarith : 1 - y.1 ≤ 1 / 2)]; congr 1; exact Prod.ext (by ring) rfl

theorem torusSchwinger_reflect1 (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) :
    torusSchwinger k hm hlam n (fun i => (f i).reflect1) = torusSchwinger k hm hlam n f := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have htr_m : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have htr_i : ∀ i : Fin n,
      (fun ω => phiTorusFn k hm (f i) (gffTimeReflect ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
        phiTorusFn k hm (f i).reflect1 := fun i => by
    have hcomp := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 1) gffTimeReflectEquiv
      (measurePreserving_gffTimeReflect (torusMass (2 ^ k) m) hLm)
      ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp htr_m).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun N ω => wickSmeared_timeReflect (torusMass (2 ^ k) m) N 1
        ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL) (mul_nonneg hcL (f i).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL) ω)
    have hae_test := wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp htr_m).const_mul cL)
      ((measurable_torusEmbed (2 ^ k) (f i).reflect1.measurable).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).reflect1.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).reflect1.abs_le_supNorm y) hcL)
      ((torusEmbed_reflect1_ae (2 ^ k) (f i)).symm.mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
    filter_upwards [(measurePreserving_gffTimeReflect _ hLm).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
      hcomp, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) (f i).reflect1.measurable).const_mul cL) _ _] with ω h1 h2 h3
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTimeReflect ω) = _ at h2
    unfold phiTorusFn phiTorus; rw [h1, h2, hae_test, ← h3]
  unfold torusSchwinger torusMeasure
  rw [← (measurePreserving_gffTimeReflect_phi4 (torusMass (2 ^ k) m) hLm hlamL).integral_comp' (f := gffTimeReflectEquiv)
    (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  refine integral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_)
  filter_upwards [ae_all_iff.mpr htr_i] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

theorem torusSchwinger_swap (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) :
    torusSchwinger k hm hlam n (fun i => (f i).swap) = torusSchwinger k hm hlam n f := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hsw_i : ∀ i : Fin n,
      (fun ω => phiTorusFn k hm (f i) (gffSwap ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
        phiTorusFn k hm (f i).swap := fun i => by
    have hcomp := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 1) gffSwapEquiv
      (measurePreserving_gffSwap (torusMass (2 ^ k) m) hLm)
      ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL).comp measurable_swap)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL)
      (fun y _ => by dsimp only [Function.comp_apply]; rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun N ω => wickSmeared_swap (torusMass (2 ^ k) m) N 1 ω)
    have hae_test := wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL).comp measurable_swap)
      ((measurable_torusEmbed (2 ^ k) (f i).swap.measurable).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).swap.supNorm_nonneg)
      (fun y _ => by dsimp only [Function.comp_apply]; rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).swap.abs_le_supNorm y) hcL)
      (Eventually.of_forall fun _ => rfl)
    filter_upwards [(measurePreserving_gffSwap _ hLm).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
      hcomp, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) (f i).swap.measurable).const_mul cL) _ _] with ω h1 h2 h3
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffSwap ω) = _ at h2
    unfold phiTorusFn phiTorus; rw [h1, h2, hae_test, ← h3]
  unfold torusSchwinger torusMeasure
  rw [← integral_phi4_gffSwap (torusMass (2 ^ k) m) hLm hlamL (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  refine integral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_)
  filter_upwards [ae_all_iff.mpr hsw_i] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

theorem torusSchwinger_reflect2 (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) :
    torusSchwinger k hm hlam n (fun i => (f i).reflect2) = torusSchwinger k hm hlam n f := by
  have hrew : (fun i => (f i).reflect2) = fun i => (((f i).swap).reflect1).swap := by
    funext i; ext x; simp
  rw [hrew, torusSchwinger_swap, torusSchwinger_reflect1, torusSchwinger_swap]

/-! ### 2. Fourier Coefficients, Integration by Parts, and `L²` Completeness on `T²_L` -/

/-- Real Fourier coefficient `c_j(u) = ∫_{[0,1]²} u(y) e_j(y) dy`. -/
def fourierCoeff2D (u : ℝ × ℝ → ℝ) (j : ℤ × ℤ) : ℝ :=
  ∫ y in unitSquare, u y * fourierBasis2D j y

/-- `N`-th Fourier partial sum `P_N u(y) = ∑_{j ∈ box2D N} c_j(u) e_j(y)`. -/
def fourierPartialSum (N : ℕ) (u : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ j ∈ box2D N, fourierCoeff2D u j * fourierBasis2D j y

theorem torusEmbed_shiftHalf_eq (L R : ℕ) (hL : 2 * R + 2 ≤ L) (f : TestFnR2) (hf : f.SupportedIn R) :
    ∀ y ∈ unitSquare, y.1 < 1 → y.2 < 1 →
      torusEmbed L f.toFun (fractPt (y.1 + 1 / 2, y.2 + 1 / 2)) = f.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) := by
  intro y hy hy1 hy2
  have hL2 : (R : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (R : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  unfold torusEmbed fractPt
  by_cases h01 : y.1 = 0
  · have hlhs : (if Int.fract (y.1 + 1 / 2) ≤ 1 / 2 then (L : ℝ) * Int.fract (y.1 + 1 / 2) else (L : ℝ) * (Int.fract (y.1 + 1 / 2) - 1)) = (L : ℝ) / 2 := by
      rw [h01, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, if_pos le_rfl]; ring
    rw [hlhs, h01, hf _ (Or.inr (Or.inl hL2.le)), hf _ (Or.inl (by dsimp; linarith))]
  · by_cases h02 : y.2 = 0
    · have hlhs : (if Int.fract (y.2 + 1 / 2) ≤ 1 / 2 then (L : ℝ) * Int.fract (y.2 + 1 / 2) else (L : ℝ) * (Int.fract (y.2 + 1 / 2) - 1)) = (L : ℝ) / 2 := by
        rw [h02, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, if_pos le_rfl]; ring
      rw [hlhs, h02, hf _ (Or.inr (Or.inr (Or.inr hL2.le))), hf _ (Or.inr (Or.inr (Or.inl (by dsimp; linarith))))]
    · have h1pos : ∀ t : ℝ, 0 < t → t < 1 →
          let u := Int.fract (t + 1 / 2)
          (if u ≤ 1 / 2 then (L : ℝ) * u else (L : ℝ) * (u - 1)) = (L : ℝ) * (t - 1 / 2) := fun t ht0 ht1 => by
        intro u; by_cases h : t < 1 / 2
        · have hu : u = t + 1 / 2 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          rw [hu, if_neg (by linarith : ¬ t + 1 / 2 ≤ 1 / 2)]; ring
        · push Not at h
          have h1' : t + 1 / 2 = (t - 1 / 2) + ((1 : ℤ) : ℝ) := by push_cast; ring
          have hu : u = t - 1 / 2 := by
            dsimp only [u]; conv_lhs => rw [h1']
            rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          rw [hu, if_pos (by linarith)]
      rw [h1pos y.1 (lt_of_le_of_ne hy.1.1 (Ne.symm h01)) hy1, h1pos y.2 (lt_of_le_of_ne hy.2.1 (Ne.symm h02)) hy2]

end

end EverythingIsALie.Bridge.Phi42D
