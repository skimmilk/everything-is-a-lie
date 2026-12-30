/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellMoments
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PurePhaseMeasures

/-!
# Finite-Volume Schwinger Functions and Exact Symmetries for Double-Well `φ⁴₂` on `T²_{2^k}`

Defines the finite-volume `n`-point Schwinger functions on `T²_{2^k}` for the symmetric double-well
measure `doubleWellMeasure` and its two zero-mode sign-conditioned components `doubleWellMeasurePlus`
and `doubleWellMeasureMinus` (conditioned on `{0 < ω (0, 0)}` and `{ω (0, 0) < 0}`; extremality
as infinite-volume Gibbs states is not claimed):
- `dwTorusSchwingerSym`, `dwTorusSchwingerPlus`, `dwTorusSchwingerMinus`

and proves their exact finite-volume properties:
1. Normalization (`S^{(0)} = 1`) and permutation invariance.
2. Exact translation invariance (`2 * R + 2 ≤ 2^k`), `reflect1`, `swap`, and `reflect2` invariance.
3. Exact `ℤ₂` flip duality: `dwTorusSchwingerMinus k hm hlam σ n f = (-1)^n * dwTorusSchwingerPlus k hm hlam σ n f`.
4. Exact convex mixture decomposition:
   `dwTorusSchwingerSym k hm hlam σ n f = (1/2) * dwTorusSchwingerPlus k hm hlam σ n f + (1/2) * dwTorusSchwingerMinus k hm hlam σ n f`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Finite-Volume Double-Well Schwinger Functions on `T²_{2^k}` -/

/-- Symmetric periodic double-well `n`-point Schwinger function on `T²_{2^k}`. -/
def dwTorusSchwingerSym (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  ∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ

/-- Positive-zero-mode sign-conditioned double-well `n`-point Schwinger function on `T²_{2^k}`. -/
def dwTorusSchwingerPlus (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  ∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ

/-- Negative-zero-mode sign-conditioned double-well `n`-point Schwinger function on `T²_{2^k}`. -/
def dwTorusSchwingerMinus (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  ∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂doubleWellMeasureMinus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ

theorem dwTorusSchwingerSym_zero (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (f : Fin 0 → TestFnR2) : dwTorusSchwingerSym k hm hlam σ 0 f = 1 := by
  unfold dwTorusSchwingerSym; simp [probReal_univ]

theorem dwTorusSchwingerPlus_zero (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (f : Fin 0 → TestFnR2) : dwTorusSchwingerPlus k hm hlam σ 0 f = 1 := by
  unfold dwTorusSchwingerPlus; simp [probReal_univ]

theorem dwTorusSchwingerMinus_zero (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (f : Fin 0 → TestFnR2) : dwTorusSchwingerMinus k hm hlam σ 0 f = 1 := by
  unfold dwTorusSchwingerMinus; simp [probReal_univ]

theorem dwTorusSchwingerPlus_perm (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    dwTorusSchwingerPlus k hm hlam σ n (f ∘ p) = dwTorusSchwingerPlus k hm hlam σ n f := by
  unfold dwTorusSchwingerPlus
  exact integral_congr_ae (Eventually.of_forall fun ω => Equiv.prod_comp p fun i => phiTorusFn k hm (f i) ω)

/-! ### 2. `a.e.` Equivariance of `phiTorusFn` Under Torus Symmetries and `ℤ₂` Flip -/

private lemma ae_dwPlus_of_ae_gff {k : ℕ} {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    {P : GFFSample → Prop}
    (hP : ∀ᵐ ω ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm, P ω) :
    ∀ᵐ ω ∂doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ, P ω := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 < torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  have hdw := ae_dw_of_ae_gff hLm hlamL (b := 2 * σ ^ 2 * torusCoupling (2 ^ k) lam)
    (c := σ ^ 4 * torusCoupling (2 ^ k) lam) hP
  have h0 : (doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ) {ω | ¬P ω} = 0 := ae_iff.mp hdw
  rw [ae_iff]
  have hle := doubleWellMeasurePlus_le_two_smul (2 ^ k) (pow2_ge_one k) m hm lam hlam σ {ω | ¬P ω}
  rw [Measure.smul_apply, smul_eq_mul, h0, mul_zero] at hle
  exact le_antisymm hle zero_le

private lemma dw_torusEmbed_translate_ae (L R : ℕ) (hL : 2 * R + 2 ≤ L) (a : ℝ × ℝ) (f : TestFnR2)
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
  · have hfa0 : f.toFun (x.1 - a.1, x.2 - a.2) = 0 := by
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

theorem dwTorusSchwingerPlus_translate {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) (hfa : ∀ i, ((f i).translate a).SupportedIn R) :
    dwTorusSchwingerPlus k hm hlam σ n (fun i => (f i).translate a) = dwTorusSchwingerPlus k hm hlam σ n f := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 < torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  let shift : ℝ × ℝ := (a.1 / ((2 ^ k : ℕ) : ℝ), a.2 / ((2 ^ k : ℕ) : ℝ))
  have htr_i : ∀ i : Fin n,
      (fun ω => phiTorusFn k hm (f i) (gffTranslate shift ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
        phiTorusFn k hm ((f i).translate a) := fun i => by
    have hshift_m : Measurable fun y : ℝ × ℝ => fractPt (y.1 - shift.1, y.2 - shift.2) :=
      measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    have hcomp := wickSmearedLimit_comp_mp hLm le_rfl (gffTranslateEquiv shift)
      (measurePreserving_gffTranslate (torusMass (2 ^ k) m) hLm shift)
      ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp hshift_m).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun N ω => wickSmeared_translate (torusMass (2 ^ k) m) N 1 shift
        ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL) (mul_nonneg hcL (f i).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL) ω)
    have hae_test := wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp hshift_m).const_mul cL)
      ((measurable_torusEmbed (2 ^ k) ((f i).translate a).measurable).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL ((f i).translate a).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ ((f i).translate a).abs_le_supNorm y) hcL)
      ((dw_torusEmbed_translate_ae (2 ^ k) R hk a (f i) (hf i) (hfa i)).symm.mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
    filter_upwards [(measurePreserving_gffTranslate _ hLm shift).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
      hcomp, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) ((f i).translate a).measurable).const_mul cL) _ _] with ω h1 h2 h3
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTranslate shift ω) = _ at h2
    unfold phiTorusFn phiTorus; rw [h1, h2, hae_test, ← h3]
  unfold dwTorusSchwingerPlus doubleWellMeasurePlus
  rw [← (measurePreserving_gffTranslate_dwPlus hLm hlamL (2 * σ ^ 2 * torusCoupling (2 ^ k) lam)
    (σ ^ 4 * torusCoupling (2 ^ k) lam) shift).integral_comp (gffTranslateEquiv shift).measurableEmbedding
    (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  refine integral_congr_ae (ae_dwPlus_of_ae_gff hm hlam σ ?_)
  filter_upwards [ae_all_iff.mpr htr_i] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

private lemma dw_torusEmbed_reflect1_ae (L : ℕ) (f : TestFnR2) :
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

theorem dwTorusSchwingerPlus_reflect1 (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    {n : ℕ} (f : Fin n → TestFnR2) :
    dwTorusSchwingerPlus k hm hlam σ n (fun i => (f i).reflect1) = dwTorusSchwingerPlus k hm hlam σ n f := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 < torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have htr_m : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have htr_i : ∀ i : Fin n,
      (fun ω => phiTorusFn k hm (f i) (gffTimeReflect ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
        phiTorusFn k hm (f i).reflect1 := fun i => by
    have hcomp := wickSmearedLimit_comp_mp hLm le_rfl gffTimeReflectEquiv
      (measurePreserving_gffTimeReflect (torusMass (2 ^ k) m) hLm)
      ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp htr_m).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun N ω => wickSmeared_timeReflect (torusMass (2 ^ k) m) N 1
        ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL) (mul_nonneg hcL (f i).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL) ω)
    have hae_test := wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).comp htr_m).const_mul cL)
      ((measurable_torusEmbed (2 ^ k) (f i).reflect1.measurable).const_mul cL)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).reflect1.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).reflect1.abs_le_supNorm y) hcL)
      ((dw_torusEmbed_reflect1_ae (2 ^ k) (f i)).symm.mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
    filter_upwards [(measurePreserving_gffTimeReflect _ hLm).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
      hcomp, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) (f i).reflect1.measurable).const_mul cL) _ _] with ω h1 h2 h3
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTimeReflect ω) = _ at h2
    unfold phiTorusFn phiTorus; rw [h1, h2, hae_test, ← h3]
  unfold dwTorusSchwingerPlus doubleWellMeasurePlus
  rw [← (measurePreserving_gffTimeReflect_dwPlus hLm hlamL (2 * σ ^ 2 * torusCoupling (2 ^ k) lam)
    (σ ^ 4 * torusCoupling (2 ^ k) lam)).integral_comp gffTimeReflectEquiv.measurableEmbedding
    (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  refine integral_congr_ae (ae_dwPlus_of_ae_gff hm hlam σ ?_)
  filter_upwards [ae_all_iff.mpr htr_i] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

theorem dwTorusSchwingerPlus_swap (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    {n : ℕ} (f : Fin n → TestFnR2) :
    dwTorusSchwingerPlus k hm hlam σ n (fun i => (f i).swap) = dwTorusSchwingerPlus k hm hlam σ n f := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 < torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hsw_i : ∀ i : Fin n,
      (fun ω => phiTorusFn k hm (f i) (gffSwap ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
        phiTorusFn k hm (f i).swap := fun i => by
    have hcomp := wickSmearedLimit_comp_mp hLm le_rfl gffSwapEquiv
      (measurePreserving_gffSwap (torusMass (2 ^ k) m) hLm)
      ((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (f i).measurable).const_mul cL).comp measurable_swap)
      (mul_nonneg hcL (f i).supNorm_nonneg) (mul_nonneg hcL (f i).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm y) hcL)
      (fun y _ => by dsimp only [Function.comp_apply]; rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f i).abs_le_supNorm _) hcL)
      (fun N ω => wickSmeared_swap (torusMass (2 ^ k) m) N 1 ω)
    have hae_test := wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl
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
  unfold dwTorusSchwingerPlus doubleWellMeasurePlus
  rw [← (measurePreserving_gffSwap_dwPlus hLm hlamL (2 * σ ^ 2 * torusCoupling (2 ^ k) lam)
    (σ ^ 4 * torusCoupling (2 ^ k) lam)).integral_comp gffSwapEquiv.measurableEmbedding
    (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  refine integral_congr_ae (ae_dwPlus_of_ae_gff hm hlam σ ?_)
  filter_upwards [ae_all_iff.mpr hsw_i] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

theorem dwTorusSchwingerPlus_reflect2 (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    {n : ℕ} (f : Fin n → TestFnR2) :
    dwTorusSchwingerPlus k hm hlam σ n (fun i => (f i).reflect2) = dwTorusSchwingerPlus k hm hlam σ n f := by
  have hrew : (fun i => (f i).reflect2) = fun i => (((f i).swap).reflect1).swap := by
    funext i; ext x; simp
  rw [hrew, dwTorusSchwingerPlus_swap, dwTorusSchwingerPlus_reflect1, dwTorusSchwingerPlus_swap]

/-! ### 3. Exact `ℤ₂` Flip Duality and Convex Mixture Decomposition -/

/-- **Exact Finite-Volume `ℤ₂` Flip Duality:** `S_-^{(n)} = (-1)^n S_+^{(n)}` on `T²_{2^k}`. -/
theorem dwTorusSchwingerMinus_eq_neg_pow_plus (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (n : ℕ) (f : Fin n → TestFnR2) :
    dwTorusSchwingerMinus k hm hlam σ n f = (-1 : ℝ) ^ n * dwTorusSchwingerPlus k hm hlam σ n f := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 < torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  unfold dwTorusSchwingerMinus dwTorusSchwingerPlus doubleWellMeasureMinus doubleWellMeasurePlus
  rw [← (measurePreserving_gffNeg_dwPlus_dwMinus hLm hlamL (2 * σ ^ 2 * torusCoupling (2 ^ k) lam)
    (σ ^ 4 * torusCoupling (2 ^ k) lam)).integral_comp gffNegEquiv.measurableEmbedding
    (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)]
  have hae : (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) (gffNeg ω)) =ᵐ[
      doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ]
      fun ω => (-1 : ℝ) ^ n * ∏ i : Fin n, phiTorusFn k hm (f i) ω := by
    refine ae_dwPlus_of_ae_gff hm hlam σ ?_
    filter_upwards [ae_all_iff.mpr fun i => phiTorusFn_comp_gffNeg_ae k hm (f i)] with ω hω
    calc ∏ i : Fin n, phiTorusFn k hm (f i) (gffNeg ω)
        = ∏ i : Fin n, (-1 : ℝ) * phiTorusFn k hm (f i) ω :=
          Finset.prod_congr rfl fun i _ => by rw [hω i]; ring
      _ = (-1 : ℝ) ^ n * ∏ i : Fin n, phiTorusFn k hm (f i) ω := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) (gffNeg ω)) ∂doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ =
      (-1 : ℝ) ^ n * ∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ
  rw [integral_congr_ae hae, integral_const_mul]

/-- **Exact Finite-Volume Convex Mixture Decomposition:** `S_{sym}^{(n)} = ½ S_+^{(n)} + ½ S_-^{(n)}`
whenever `σ ≥ dwRescaleThreshold hm hlam` and `2 * R + 2 ≤ 2^k`. -/
theorem dwTorusSchwingerSym_eq_half_plus_minus {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    (n : ℕ) (f : Fin n → TestFnR2) (hf : ∀ i, (f i).SupportedIn R) :
    dwTorusSchwingerSym k hm hlam σ n f =
      (1 / 2 : ℝ) * dwTorusSchwingerPlus k hm hlam σ n f +
      (1 / 2 : ℝ) * dwTorusSchwingerMinus k hm hlam σ n f := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 < torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  have hle2 : doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ ≤
      (2 : ℝ≥0∞) • doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ :=
    Measure.le_intro fun s _ _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hint := (doubleWell_prod_integrable_and_abs_le_of_le hR hk hm hlam hσ hle2 f hf).1
  exact integral_dwMeasure_eq_half_plus_minus hLm hlamL
    (2 * σ ^ 2 * torusCoupling (2 ^ k) lam) (σ ^ 4 * torusCoupling (2 ^ k) lam) hint

end
