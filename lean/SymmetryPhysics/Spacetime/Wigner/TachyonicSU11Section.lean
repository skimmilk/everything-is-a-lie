/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.OtherOrbitsStrongContinuity
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Bergman
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11ComplementaryRep

/-!
# Measurable & a.e.-Continuous Tachyonic Boost Section and `SU(1, 1)` Wigner Cocycle

Constructs the explicit boost section `tachyonSection μ hμ : TachyonChart → SL2C` on the
one-sheeted hyperboloid `p² = -μ² < 0` (`μ > 0`) and its associated `SU(1, 1)` Wigner cocycle
`tachyonCocycle μ hμ : SL2C → TachyonChart → SU11`:
1. Exact section property `sl2Act (tachyonSection μ hμ x) (tachyonicRep μ) = tachyonVec μ x`
   for every `x` in the exterior hyperboloid chart `tachyonExt μ`.
2. Global measurability (`measurable_tachyonSection`, `measurable_tachyonCocycle`) and
   continuity at every point with `x.2 ∈ tachyonExt μ` and `x.2 2 ≠ 0` (`continuousAt_tachyonSection`).
3. Cocycle normalization `tachyonCocycle_one` and a.e. cocycle composition law.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-- Canonical Borel measurable space on `M₂(ℂ)`, `SL(2, ℂ)`, and `SU(1, 1)`. -/
instance instMeasurableSpaceMat2C : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℂ) := borel (Matrix (Fin 2) (Fin 2) ℂ)
instance instBorelSpaceMat2C : BorelSpace (Matrix (Fin 2) (Fin 2) ℂ) := ⟨rfl⟩
instance instMeasurableSpaceSL2C : MeasurableSpace SL2C := Subtype.instMeasurableSpace
instance instBorelSpaceSL2C : BorelSpace SL2C := Subtype.borelSpace _

private lemma measurable_mat2c {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ i j : Fin 2, Measurable fun x => f x i j) : Measurable f := by
  have hc : Continuous (fun g : Fin 2 → Fin 2 → ℂ => (Matrix.of g : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  exact hc.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hf i j)

private lemma measurable_mat2c_entry (a b : Fin 2) :
    Measurable (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) :=
  (show Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) from
    (continuous_apply b).comp (continuous_apply a)).measurable

private lemma measurable_mat2c_mul {X : Type*} [MeasurableSpace X]
    {f g : X → Matrix (Fin 2) (Fin 2) ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x := by
  refine measurable_mat2c fun i j => ?_
  have h1 (a b : Fin 2) : Measurable fun x => f x a b := (measurable_mat2c_entry a b).comp hf
  have h2 (a b : Fin 2) : Measurable fun x => g x a b := (measurable_mat2c_entry a b).comp hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((h1 i 0).mul (h2 0 j)).add ((h1 i 1).mul (h2 1 j))

private lemma measurable_sl2c_mul {X : Type*} [MeasurableSpace X]
    {f g : X → SL2C} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x :=
  Measurable.subtype_mk (measurable_mat2c_mul (measurable_subtype_coe.comp hf) (measurable_subtype_coe.comp hg))

private lemma measurable_sl2c_inv {X : Type*} [MeasurableSpace X]
    {f : X → SL2C} (hf : Measurable f) : Measurable fun x => (f x)⁻¹ := by
  refine Measurable.subtype_mk (measurable_mat2c fun i j => ?_)
  have he (a b : Fin 2) : Measurable fun x => (f x).1 a b :=
    (measurable_mat2c_entry a b).comp (measurable_subtype_coe.comp hf)
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact he 1 1
  · exact (he 0 1).neg
  · exact (he 1 0).neg
  · exact he 0 0

def tachyonRad (q : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i : Fin 3, q i ^ 2)

lemma continuous_tachyonRad : Continuous tachyonRad :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

lemma tachyonRad_gt_mu {μ : ℝ} (hμ : 0 < μ) {q : Fin 3 → ℝ} (hq : q ∈ tachyonExt μ) :
    μ < tachyonRad q := by
  have h1 : μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ.le).symm
  rw [h1]; exact Real.sqrt_lt_sqrt (sq_nonneg μ) hq

lemma tachyonRad_sq {q : Fin 3 → ℝ} : tachyonRad q ^ 2 = ∑ i : Fin 3, q i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma tachyon_r_add_p0_pos {μ : ℝ} (hμ : 0 < μ) {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) :
    0 < tachyonRad x.2 + tachyonVec μ x 0 ∧ 0 < tachyonRad x.2 - tachyonVec μ x 0 := by
  have hr : μ < tachyonRad x.2 := tachyonRad_gt_mu hμ hx
  have hsq : (tachyonVec μ x 0) ^ 2 = tachyonRad x.2 ^ 2 - μ ^ 2 := by
    rw [tachyonRad_sq]; change (tachyonSign x.1 * tachyonEnergy μ x.2) ^ 2 = _
    rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le]
  have hprod : (tachyonRad x.2 + tachyonVec μ x 0) * (tachyonRad x.2 - tachyonVec μ x 0) = μ ^ 2 := by
    linear_combination -hsq
  have hsum : 0 < (tachyonRad x.2 + tachyonVec μ x 0) + (tachyonRad x.2 - tachyonVec μ x 0) := by linarith
  have hp_pos : 0 < (tachyonRad x.2 + tachyonVec μ x 0) * (tachyonRad x.2 - tachyonVec μ x 0) := by
    rw [hprod]; positivity
  rcases lt_or_ge 0 (tachyonRad x.2 + tachyonVec μ x 0) with h1 | h1
  · exact ⟨h1, pos_of_mul_pos_right hp_pos h1.le⟩
  · have h2 : tachyonRad x.2 - tachyonVec μ x 0 ≤ 0 := by by_contra hlt; push Not at hlt; nlinarith
    linarith

private def tachyonRotMat (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 ≤ u 2 then
    let s := Real.sqrt (2 * (1 + u 2))
    !![(((1 + u 2) / s : ℝ) : ℂ), -(((u 0 / s : ℝ) : ℂ) - ((u 1 / s : ℝ) : ℂ) * I);
       (((u 0 / s : ℝ) : ℂ) + ((u 1 / s : ℝ) : ℂ) * I), (((1 + u 2) / s : ℝ) : ℂ)]
  else
    let s := Real.sqrt (2 * (1 - u 2))
    !![(((u 0 / s : ℝ) : ℂ) - ((u 1 / s : ℝ) : ℂ) * I), -(((1 - u 2) / s : ℝ) : ℂ);
       (((1 - u 2) / s : ℝ) : ℂ), (((u 0 / s : ℝ) : ℂ) + ((u 1 / s : ℝ) : ℂ) * I)]

private lemma tachyonRotMat_det_and_conj {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    (tachyonRotMat u).det = 1 ∧
    tachyonRotMat u * (tachyonRotMat u)ᴴ = 1 ∧
    tachyonRotMat u * !![(1 : ℂ), 0; 0, -1] * (tachyonRotMat u)ᴴ =
      !![(u 2 : ℂ), (u 0 : ℂ) - (u 1 : ℂ) * I; (u 0 : ℂ) + (u 1 : ℂ) * I, -(u 2 : ℂ)] := by
  by_cases h2 : 0 ≤ u 2
  · have hs_pos : 0 < 2 * (1 + u 2) := by linarith
    set s := Real.sqrt (2 * (1 + u 2))
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hs2 : s ^ 2 = 2 * (1 + u 2) := Real.sq_sqrt hs_pos.le
    have hmat : tachyonRotMat u =
        !![(((1 + u 2) / s : ℝ) : ℂ), -(((u 0 / s : ℝ) : ℂ) - ((u 1 / s : ℝ) : ℂ) * I);
           (((u 0 / s : ℝ) : ℂ) + ((u 1 / s : ℝ) : ℂ) * I), (((1 + u 2) / s : ℝ) : ℂ)] := by
      simp [tachyonRotMat, h2, s]
    rw [hmat]
    refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [Matrix.det_fin_two] <;> field_simp [hs_ne] <;> (rw [hs2]; nlinarith [hu])
    · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
        (field_simp [hs_ne]; try rw [hs2]; nlinarith [hu])
    · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
        (field_simp [hs_ne]; try rw [hs2]; nlinarith [hu])
  · push Not at h2
    have hnot : ¬ (0 ≤ u 2) := not_le.mpr h2
    have hs_pos : 0 < 2 * (1 - u 2) := by linarith
    set s := Real.sqrt (2 * (1 - u 2))
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hs2 : s ^ 2 = 2 * (1 - u 2) := Real.sq_sqrt hs_pos.le
    have hmat : tachyonRotMat u =
        !![(((u 0 / s : ℝ) : ℂ) - ((u 1 / s : ℝ) : ℂ) * I), -(((1 - u 2) / s : ℝ) : ℂ);
           (((1 - u 2) / s : ℝ) : ℂ), (((u 0 / s : ℝ) : ℂ) + ((u 1 / s : ℝ) : ℂ) * I)] := by
      simp [tachyonRotMat, hnot, s]
    rw [hmat]
    refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [Matrix.det_fin_two] <;> field_simp [hs_ne] <;> (rw [hs2]; nlinarith [hu])
    · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
        (field_simp [hs_ne]; try rw [hs2]; nlinarith [hu])
    · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
        (field_simp [hs_ne]; try rw [hs2]; nlinarith [hu])

private def tachyonSectionMat (μ : ℝ) (x : TachyonChart) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x.2 ∈ tachyonExt μ then
    let r := tachyonRad x.2
    let p0 := tachyonVec μ x 0
    let u : Fin 3 → ℝ := fun i => x.2 i / r
    let lam := Real.sqrt ((r + p0) / μ)
    let invLam := Real.sqrt ((r - p0) / μ)
    tachyonRotMat u * !![(lam : ℂ), 0; 0, (invLam : ℂ)]
  else 1

/-- Explicit measurable and a.e.-continuous `SL(2, ℂ)` boost section on the tachyonic hyperboloid `p² = -μ²`. -/
def tachyonSection (μ : ℝ) (hμ : 0 < μ) (x : TachyonChart) : SL2C :=
  ⟨tachyonSectionMat μ x, by
    by_cases hx : x.2 ∈ tachyonExt μ
    · simp only [tachyonSectionMat, hx, ↓reduceIte, Matrix.det_mul]
      have hr : 0 < tachyonRad x.2 := hμ.trans (tachyonRad_gt_mu hμ hx)
      have hu : (x.2 0 / tachyonRad x.2) ^ 2 + (x.2 1 / tachyonRad x.2) ^ 2 + (x.2 2 / tachyonRad x.2) ^ 2 = 1 := by
        have hsq : x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 = tachyonRad x.2 ^ 2 := by
          rw [tachyonRad_sq, Fin.sum_univ_three]
        field_simp [hr.ne']; exact hsq
      rw [(tachyonRotMat_det_and_conj hu).1, one_mul, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, sub_zero, ← Complex.ofReal_mul]
      have hpos := tachyon_r_add_p0_pos hμ hx
      rw [← Real.sqrt_mul (div_nonneg hpos.1.le hμ.le)]
      have hprod : (tachyonRad x.2 + tachyonVec μ x 0) / μ * ((tachyonRad x.2 - tachyonVec μ x 0) / μ) = 1 := by
        have hsq : (tachyonVec μ x 0) ^ 2 = tachyonRad x.2 ^ 2 - μ ^ 2 := by
          rw [tachyonRad_sq]; change (tachyonSign x.1 * tachyonEnergy μ x.2) ^ 2 = _
          rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le]
        field_simp [hμ.ne']; linear_combination -hsq
      rw [hprod, Real.sqrt_one, Complex.ofReal_one]
    · simp [tachyonSectionMat, hx]⟩

/-- The boost section satisfies `sl2Act (tachyonSection μ hμ x) (tachyonicRep μ) = tachyonVec μ x`
for every point `x` in the exterior hyperboloid chart. -/
theorem tachyonSection_spec {μ : ℝ} (hμ : 0 < μ) {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) :
    sl2Act (tachyonSection μ hμ x) (tachyonicRep μ) = tachyonVec μ x := by
  have hr : 0 < tachyonRad x.2 := hμ.trans (tachyonRad_gt_mu hμ hx)
  set r := tachyonRad x.2; set p0 := tachyonVec μ x 0
  set u : Fin 3 → ℝ := fun i => x.2 i / r
  have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have hsq : x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 = r ^ 2 := by rw [tachyonRad_sq, Fin.sum_univ_three]
    dsimp only [u]; field_simp [hr.ne']; exact hsq
  have hpos := tachyon_r_add_p0_pos hμ hx
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((Real.sqrt ((r + p0) / μ) : ℝ) : ℂ), 0; 0, ((Real.sqrt ((r - p0) / μ) : ℝ) : ℂ)]
  have hB_conj : B * pauliMat (tachyonicRep μ) * Bᴴ = (p0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (r : ℂ) • !![(1 : ℂ), 0; 0, -1] := by
    have h1 : Real.sqrt ((r + p0) / μ) ^ 2 * μ = r + p0 := by
      rw [Real.sq_sqrt (div_nonneg hpos.1.le hμ.le), div_mul_cancel₀ _ hμ.ne']
    have h2 : Real.sqrt ((r - p0) / μ) ^ 2 * μ = r - p0 := by
      rw [Real.sq_sqrt (div_nonneg hpos.2.le hμ.le), div_mul_cancel₀ _ hμ.ne']
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [B, pauliMat, tachyonicRep, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
      nlinarith [h1, h2]
  have hM : (tachyonSection μ hμ x).1 * pauliMat (tachyonicRep μ) * (tachyonSection μ hμ x).1ᴴ =
      pauliMat (tachyonVec μ x) := by
    have hsec : (tachyonSection μ hμ x).1 = tachyonRotMat u * B := by
      simp [tachyonSection, tachyonSectionMat, hx, u, B, r, p0]
    rw [hsec, Matrix.conjTranspose_mul]
    calc tachyonRotMat u * B * pauliMat (tachyonicRep μ) * (Bᴴ * (tachyonRotMat u)ᴴ)
        = tachyonRotMat u * (B * pauliMat (tachyonicRep μ) * Bᴴ) * (tachyonRotMat u)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (p0 : ℂ) • (tachyonRotMat u * (tachyonRotMat u)ᴴ) +
            (r : ℂ) • (tachyonRotMat u * !![(1 : ℂ), 0; 0, -1] * (tachyonRotMat u)ᴴ) := by
          rw [hB_conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = pauliMat (tachyonVec μ x) := by
          rw [(tachyonRotMat_det_and_conj hu).2.1, (tachyonRotMat_det_and_conj hu).2.2]
          ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
            simp [pauliMat, tachyonVec, u, p0] <;> (field_simp [hr.ne']; try ring)
  unfold sl2Act; rw [hM, fromPauliMat_pauliMat]

private lemma continuous_tachyonSection_branch_pos {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (fun x : TachyonChart => tachyonSectionMat μ x)
      {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ 0 < x.2 2} := by
  let S : Set TachyonChart := {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ 0 < x.2 2}
  have hcont_r : ContinuousOn (fun x : TachyonChart => tachyonRad x.2) S :=
    (continuous_tachyonRad.comp continuous_snd).continuousOn
  have hcont_p0 : ContinuousOn (fun x : TachyonChart => tachyonVec μ x 0) S :=
    (((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
      ((continuous_tachyonEnergy μ).comp continuous_snd)).continuousOn
  have hcont_u (i : Fin 3) : ContinuousOn (fun x : TachyonChart => x.2 i / tachyonRad x.2) S :=
    ((continuous_apply i).comp continuous_snd).continuousOn.div hcont_r fun x hx =>
      (hμ.trans (tachyonRad_gt_mu hμ hx.1)).ne'
  have hcont_s : ContinuousOn (fun x : TachyonChart => Real.sqrt (2 * (1 + x.2 2 / tachyonRad x.2))) S :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add (hcont_u 2)))
  have hs_ne : ∀ x ∈ S, Real.sqrt (2 * (1 + x.2 2 / tachyonRad x.2)) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (by have hr := hμ.trans (tachyonRad_gt_mu hμ hx.1); have := div_pos hx.2 hr; linarith)).ne'
  have hrot : ContinuousOn (fun x : TachyonChart =>
      let u := fun k => x.2 k / tachyonRad x.2; let s := Real.sqrt (2 * (1 + u 2))
      !![(((1 + u 2) / s : ℝ) : ℂ), -(((u 0 / s : ℝ) : ℂ) - ((u 1 / s : ℝ) : ℂ) * I);
         (((u 0 / s : ℝ) : ℂ) + ((u 1 / s : ℝ) : ℂ) * I), (((1 + u 2) / s : ℝ) : ℂ)]) S := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hc00 : ContinuousOn (fun x : TachyonChart => (((1 + x.2 2 / tachyonRad x.2) / Real.sqrt (2 * (1 + x.2 2 / tachyonRad x.2)) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.add (hcont_u 2)).div hcont_s hs_ne)
    have hc0 : ContinuousOn (fun x : TachyonChart => (((x.2 0 / tachyonRad x.2) / Real.sqrt (2 * (1 + x.2 2 / tachyonRad x.2)) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn ((hcont_u 0).div hcont_s hs_ne)
    have hc1 : ContinuousOn (fun x : TachyonChart => (((x.2 1 / tachyonRad x.2) / Real.sqrt (2 * (1 + x.2 2 / tachyonRad x.2)) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn ((hcont_u 1).div hcont_s hs_ne)
    fin_cases i <;> fin_cases j
    · exact hc00
    · exact (hc0.sub (hc1.mul continuousOn_const)).neg
    · exact hc0.add (hc1.mul continuousOn_const)
    · exact hc00
  have hdiag : ContinuousOn (fun x : TachyonChart =>
      !![((Real.sqrt ((tachyonRad x.2 + tachyonVec μ x 0) / μ) : ℝ) : ℂ), 0;
         0, ((Real.sqrt ((tachyonRad x.2 - tachyonVec μ x 0) / μ) : ℝ) : ℂ)]) S := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hlam : ContinuousOn (fun x : TachyonChart => ((Real.sqrt ((tachyonRad x.2 + tachyonVec μ x 0) / μ) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn ((hcont_r.add hcont_p0).div_const μ))
    have hilam : ContinuousOn (fun x : TachyonChart => ((Real.sqrt ((tachyonRad x.2 - tachyonVec μ x 0) / μ) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn ((hcont_r.sub hcont_p0).div_const μ))
    fin_cases i <;> fin_cases j
    · exact hlam
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hilam
  refine (hrot.mul hdiag).congr fun x hx => ?_
  have hu2 : 0 ≤ x.2 2 / tachyonRad x.2 := (div_pos hx.2 (hμ.trans (tachyonRad_gt_mu hμ hx.1))).le
  simp only [tachyonSectionMat, tachyonRotMat, hx.1, hu2, ↓reduceIte]; rfl

private lemma continuous_tachyonSection_branch_neg {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (fun x : TachyonChart => tachyonSectionMat μ x)
      {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ x.2 2 < 0} := by
  let S : Set TachyonChart := {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ x.2 2 < 0}
  have hcont_r : ContinuousOn (fun x : TachyonChart => tachyonRad x.2) S :=
    (continuous_tachyonRad.comp continuous_snd).continuousOn
  have hcont_p0 : ContinuousOn (fun x : TachyonChart => tachyonVec μ x 0) S :=
    (((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
      ((continuous_tachyonEnergy μ).comp continuous_snd)).continuousOn
  have hcont_u (i : Fin 3) : ContinuousOn (fun x : TachyonChart => x.2 i / tachyonRad x.2) S :=
    ((continuous_apply i).comp continuous_snd).continuousOn.div hcont_r fun x hx =>
      (hμ.trans (tachyonRad_gt_mu hμ hx.1)).ne'
  have hcont_s : ContinuousOn (fun x : TachyonChart => Real.sqrt (2 * (1 - x.2 2 / tachyonRad x.2))) S :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuousOn_const.sub (hcont_u 2)))
  have hs_ne : ∀ x ∈ S, Real.sqrt (2 * (1 - x.2 2 / tachyonRad x.2)) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (by have hr := hμ.trans (tachyonRad_gt_mu hμ hx.1); have := div_neg_of_neg_of_pos hx.2 hr; linarith)).ne'
  have hrot : ContinuousOn (fun x : TachyonChart =>
      let u := fun k => x.2 k / tachyonRad x.2; let s := Real.sqrt (2 * (1 - u 2))
      !![(((u 0 / s : ℝ) : ℂ) - ((u 1 / s : ℝ) : ℂ) * I), -(((1 - u 2) / s : ℝ) : ℂ);
         (((1 - u 2) / s : ℝ) : ℂ), (((u 0 / s : ℝ) : ℂ) + ((u 1 / s : ℝ) : ℂ) * I)]) S := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hc10 : ContinuousOn (fun x : TachyonChart => (((1 - x.2 2 / tachyonRad x.2) / Real.sqrt (2 * (1 - x.2 2 / tachyonRad x.2)) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub (hcont_u 2)).div hcont_s hs_ne)
    have hc0 : ContinuousOn (fun x : TachyonChart => (((x.2 0 / tachyonRad x.2) / Real.sqrt (2 * (1 - x.2 2 / tachyonRad x.2)) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn ((hcont_u 0).div hcont_s hs_ne)
    have hc1 : ContinuousOn (fun x : TachyonChart => (((x.2 1 / tachyonRad x.2) / Real.sqrt (2 * (1 - x.2 2 / tachyonRad x.2)) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn ((hcont_u 1).div hcont_s hs_ne)
    fin_cases i <;> fin_cases j
    · exact hc0.sub (hc1.mul continuousOn_const)
    · exact hc10.neg
    · exact hc10
    · exact hc0.add (hc1.mul continuousOn_const)
  have hdiag : ContinuousOn (fun x : TachyonChart =>
      !![((Real.sqrt ((tachyonRad x.2 + tachyonVec μ x 0) / μ) : ℝ) : ℂ), 0;
         0, ((Real.sqrt ((tachyonRad x.2 - tachyonVec μ x 0) / μ) : ℝ) : ℂ)]) S := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hlam : ContinuousOn (fun x : TachyonChart => ((Real.sqrt ((tachyonRad x.2 + tachyonVec μ x 0) / μ) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn ((hcont_r.add hcont_p0).div_const μ))
    have hilam : ContinuousOn (fun x : TachyonChart => ((Real.sqrt ((tachyonRad x.2 - tachyonVec μ x 0) / μ) : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn ((hcont_r.sub hcont_p0).div_const μ))
    fin_cases i <;> fin_cases j
    · exact hlam
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hilam
  refine (hrot.mul hdiag).congr fun x hx => ?_
  have hu2 : ¬ (0 ≤ x.2 2 / tachyonRad x.2) :=
    not_le.mpr (div_neg_of_neg_of_pos hx.2 (hμ.trans (tachyonRad_gt_mu hμ hx.1)))
  simp only [tachyonSectionMat, tachyonRotMat, hx.1, hu2, ↓reduceIte]; rfl

lemma continuousAt_tachyonSection {μ : ℝ} (hμ : 0 < μ) {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (hq2 : x.2 2 ≠ 0) :
    ContinuousAt (tachyonSection μ hμ) x := by
  have hval : ContinuousAt (fun y : TachyonChart => (tachyonSection μ hμ y).1) x := by
    rcases lt_or_gt_of_ne hq2 with hneg | hpos
    · exact (continuous_tachyonSection_branch_neg hμ).continuousAt
        ((((isOpen_tachyonExt μ).preimage continuous_snd).inter
          (isOpen_lt ((continuous_apply 2).comp continuous_snd) continuous_const)).mem_nhds ⟨hx, hneg⟩)
    · exact (continuous_tachyonSection_branch_pos hμ).continuousAt
        ((((isOpen_tachyonExt μ).preimage continuous_snd).inter
          (isOpen_lt continuous_const ((continuous_apply 2).comp continuous_snd))).mem_nhds ⟨hx, hpos⟩)
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hval

lemma measurable_tachyonSection (μ : ℝ) (hμ : 0 < μ) : Measurable (tachyonSection μ hμ) := by
  refine Measurable.subtype_mk ?_
  have hmeas_r : Measurable fun x : TachyonChart => tachyonRad x.2 := (continuous_tachyonRad.comp continuous_snd).measurable
  have hmeas_p0 : Measurable fun x : TachyonChart => tachyonVec μ x 0 :=
    (((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
      ((continuous_tachyonEnergy μ).comp continuous_snd)).measurable
  have hmeas_u (i : Fin 3) : Measurable fun x : TachyonChart => x.2 i / tachyonRad x.2 :=
    ((continuous_apply i).comp continuous_snd).measurable.div hmeas_r
  have hmeas_rot : Measurable fun x : TachyonChart => tachyonRotMat (fun i => x.2 i / tachyonRad x.2) := by
    refine Measurable.ite (measurableSet_le measurable_const (hmeas_u 2)) ?_ ?_
    · have hs : Measurable fun x : TachyonChart => Real.sqrt (2 * (1 + x.2 2 / tachyonRad x.2)) :=
        Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.add (hmeas_u 2)))
      refine measurable_mat2c fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Matrix.of_apply]
      · exact Complex.continuous_ofReal.measurable.comp ((measurable_const.add (hmeas_u 2)).div hs)
      · exact ((Complex.continuous_ofReal.measurable.comp ((hmeas_u 0).div hs)).sub
          ((Complex.continuous_ofReal.measurable.comp ((hmeas_u 1).div hs)).mul measurable_const)).neg
      · exact (Complex.continuous_ofReal.measurable.comp ((hmeas_u 0).div hs)).add
          ((Complex.continuous_ofReal.measurable.comp ((hmeas_u 1).div hs)).mul measurable_const)
      · exact Complex.continuous_ofReal.measurable.comp ((measurable_const.add (hmeas_u 2)).div hs)
    · have hs : Measurable fun x : TachyonChart => Real.sqrt (2 * (1 - x.2 2 / tachyonRad x.2)) :=
        Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.sub (hmeas_u 2)))
      refine measurable_mat2c fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Matrix.of_apply]
      · exact (Complex.continuous_ofReal.measurable.comp ((hmeas_u 0).div hs)).sub
          ((Complex.continuous_ofReal.measurable.comp ((hmeas_u 1).div hs)).mul measurable_const)
      · exact (Complex.continuous_ofReal.measurable.comp ((measurable_const.sub (hmeas_u 2)).div hs)).neg
      · exact Complex.continuous_ofReal.measurable.comp ((measurable_const.sub (hmeas_u 2)).div hs)
      · exact (Complex.continuous_ofReal.measurable.comp ((hmeas_u 0).div hs)).add
          ((Complex.continuous_ofReal.measurable.comp ((hmeas_u 1).div hs)).mul measurable_const)
  have hmeas_diag : Measurable fun x : TachyonChart =>
      !![((Real.sqrt ((tachyonRad x.2 + tachyonVec μ x 0) / μ) : ℝ) : ℂ), 0;
         0, ((Real.sqrt ((tachyonRad x.2 - tachyonVec μ x 0) / μ) : ℝ) : ℂ)] := by
    refine measurable_mat2c fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Matrix.of_apply]
    · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((hmeas_r.add hmeas_p0).div_const μ))
    · exact measurable_const
    · exact measurable_const
    · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((hmeas_r.sub hmeas_p0).div_const μ))
  exact Measurable.ite ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet
    (measurable_mat2c_mul hmeas_rot hmeas_diag) measurable_const

/-- The `SU(1, 1)` Wigner cocycle `h(A, x) = L(x)⁻¹ A L(A⁻¹ · x)` on the tachyonic hyperboloid. -/
def tachyonCocycle (μ : ℝ) (hμ : 0 < μ) (A : SL2C) (x : TachyonChart) : SU11 :=
  if h : x.2 ∈ tachyonExt μ ∧ (sl2Act A⁻¹ (tachyonVec μ x)) 0 ≠ 0 then
    ⟨(tachyonSection μ hμ x)⁻¹ * A * tachyonSection μ hμ (boostTachyon μ A⁻¹ x), by
      rw [← stabilizer_tachyonic_eq_SU11 hμ.ne']
      have hnorm : minkNormSq (sl2Act A⁻¹ (tachyonVec μ x)) = -(μ ^ 2) := by
        rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]
        simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr h.1).le, Fin.sum_univ_three]; ring
      have hsum : ∑ i : Fin 3, (sl2Act A⁻¹ (tachyonVec μ x)) i.succ ^ 2 = μ ^ 2 + (sl2Act A⁻¹ (tachyonVec μ x) 0) ^ 2 := by
        rw [minkNormSq_eq] at hnorm; rw [Fin.sum_univ_three]
        change (sl2Act A⁻¹ (tachyonVec μ x)) 1 ^ 2 + (sl2Act A⁻¹ (tachyonVec μ x)) 2 ^ 2 +
          (sl2Act A⁻¹ (tachyonVec μ x)) 3 ^ 2 = _; linarith
      have hext' : (boostTachyon μ A⁻¹ x).2 ∈ tachyonExt μ := by
        unfold boostTachyon; rw [if_pos h.1, if_pos h.2]
        simp only [tachyonExt, Set.mem_ofPred_eq, hsum]; nlinarith [sq_pos_of_ne_zero h.2]
      have hvec' : tachyonVec μ (boostTachyon μ A⁻¹ x) = sl2Act A⁻¹ (tachyonVec μ x) := by
        unfold boostTachyon; rw [if_pos h.1, if_pos h.2]
        ext i; fin_cases i <;> try rfl
        change tachyonSign (decide (0 < sl2Act A⁻¹ (tachyonVec μ x) 0)) *
          Real.sqrt ((∑ j : Fin 3, sl2Act A⁻¹ (tachyonVec μ x) j.succ ^ 2) - μ ^ 2) = _
        rw [hsum, add_sub_cancel_left]
        rcases lt_or_gt_of_ne h.2 with hneg | hpos
        · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
        · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]
      rw [sl2Act_mul, sl2Act_mul, tachyonSection_spec hμ hext', hvec', ← sl2Act_mul A A⁻¹,
        mul_inv_cancel, sl2Act_one, ← tachyonSection_spec hμ h.1, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]⟩
  else 1

lemma tachyonCocycle_one {μ : ℝ} (hμ : 0 < μ) {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) :
    tachyonCocycle μ hμ 1 x = 1 := by
  have h0 : (sl2Act (1 : SL2C)⁻¹ (tachyonVec μ x)) 0 ≠ 0 := by
    rw [inv_one, sl2Act_one]; exact mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
  have hbt : boostTachyon μ (1 : SL2C)⁻¹ x = x := by
    unfold boostTachyon; rw [if_pos hx, if_pos h0, inv_one, sl2Act_one]
    apply Prod.ext
    · cases hb : x.1 <;> simp [tachyonVec, tachyonSign, hb, tachyonEnergy_pos hx, not_lt.mpr (tachyonEnergy_pos hx).le]
    · ext i; fin_cases i <;> rfl
  have hcond : x.2 ∈ tachyonExt μ ∧ (sl2Act (1 : SL2C)⁻¹ (tachyonVec μ x)) 0 ≠ 0 := ⟨hx, h0⟩
  apply Subtype.ext
  unfold tachyonCocycle
  rw [dif_pos hcond]
  change (tachyonSection μ hμ x)⁻¹ * 1 * tachyonSection μ hμ (boostTachyon μ 1⁻¹ x) = 1
  rw [hbt, mul_one, inv_mul_cancel]

lemma measurable_tachyonCocycle (μ : ℝ) (hμ : 0 < μ) (A : SL2C) :
    Measurable (tachyonCocycle μ hμ A) := by
  have hact : Continuous fun x : TachyonChart => sl2Act A⁻¹ (tachyonVec μ x) := by
    refine continuous_pi fun i => ?_
    have heq : (fun x => sl2Act A⁻¹ (tachyonVec μ x) i) = fun x => ∑ j : Fin 4, lorentzMat A⁻¹ i j * tachyonVec μ x j :=
      funext fun x => by rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
    rw [heq]
    have htvec : Continuous (tachyonVec μ) := continuous_pi fun j => by
      fin_cases j
      · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
          ((continuous_tachyonEnergy μ).comp continuous_snd)
      · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
      · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
      · exact (continuous_apply (2 : Fin 3)).comp continuous_snd
    exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp htvec)
  have hset : MeasurableSet {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ (sl2Act A⁻¹ (tachyonVec μ x)) 0 ≠ 0} :=
    ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet.inter
      (isOpen_ne.preimage ((continuous_apply 0).comp hact)).measurableSet
  have hbt_meas : Measurable (boostTachyon μ A⁻¹) := (measurePreserving_boostTachyon μ A⁻¹).measurable
  have hval : (fun x => ((tachyonCocycle μ hμ A x : SU11) : SL2C)) =
      Set.piecewise {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ (sl2Act A⁻¹ (tachyonVec μ x)) 0 ≠ 0}
        (fun x => (tachyonSection μ hμ x)⁻¹ * A * tachyonSection μ hμ (boostTachyon μ A⁻¹ x))
        (fun _ => 1) := funext fun x => by
    by_cases h : x.2 ∈ tachyonExt μ ∧ (sl2Act A⁻¹ (tachyonVec μ x)) 0 ≠ 0 <;>
      simp [Set.piecewise, tachyonCocycle, h]
  have hsec := measurable_tachyonSection μ hμ
  have hmeas_val : Measurable fun x => ((tachyonCocycle μ hμ A x : SU11) : SL2C) := by
    rw [hval]
    exact Measurable.piecewise hset
      (measurable_sl2c_mul (measurable_sl2c_mul (measurable_sl2c_inv hsec) measurable_const) (hsec.comp hbt_meas))
      measurable_const
  exact hmeas_val.subtype_mk

end
end SymmetryPhysics.Spacetime.Wigner
