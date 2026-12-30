/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.NonStationaryCone4D

/-!
# Auxiliary Estimates for the Ruelle Dispersive Bound

Provides the geometric, measure-theoretic, and low-order calculus estimates used in the
stationary-phase Ruelle dispersive bound (`RuelleDispersive4D.lean`):

1. **Strict Convexity & Inverse of the Relativistic Velocity Map (`massVelocity_coercive`,
   `massVelocity_inv_eq`).**
2. **Exterior `‖u‖⁻⁴` Integrability (`integral_exterior_inv_norm_pow_four`):**
   Explicit Fubini bound `∫_{‖u‖ ≥ ρ} ‖u‖⁻⁴ du ≤ 24 ρ⁻¹` on `Fin 3 → ℝ`.
3. **First-Order Coordinate Partial Derivative Rules (`coordDeriv3R` and product/quotient/chain
   identities).**
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Algebraic Coercivity & Inverse of the Relativistic Velocity Map -/

/-- Euclidean inner product on `Fin 3 → ℝ`. -/
def euc3Dot (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma euc3Dot_sq_le (a b : Fin 3 → ℝ) : (euc3Dot a b) ^ 2 ≤ euc3Sq a * euc3Sq b := by
  unfold euc3Dot euc3Sq
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

lemma omegaMass_sq_eq (m : ℝ) (p : Fin 3 → ℝ) : omegaMass m p ^ 2 = m ^ 2 + euc3Sq p := by
  have hnn : 0 ≤ m ^ 2 + ∑ j : Fin 3, p j ^ 2 := by positivity
  have h1 : omegaMass m p ^ 2 = m ^ 2 + ∑ j : Fin 3, p j ^ 2 := Real.sq_sqrt hnn
  rw [h1, Fin.sum_univ_three]; rfl

/-- Algebraic strict convexity of `p ↦ ω_m(p)`: on `‖p‖, ‖p₀‖ ≤ R`, the relativistic velocity map
`massVelocity hm` satisfies a uniform lower coercivity bound. -/
lemma massVelocity_coercive {m : ℝ} (hm : 0 < m) {R : ℝ} (_hR : 0 ≤ R)
    {p p₀ : Fin 3 → ℝ} (hp : ‖p‖ ≤ R) (hp₀ : ‖p₀‖ ≤ R) :
    (m ^ 2 / (Real.sqrt (m ^ 2 + 3 * R ^ 2)) ^ 3) ^ 2 * euc3Sq (p - p₀) ≤
      euc3Sq (massVelocity hm p - massVelocity hm p₀) := by
  set ω := omegaMass m p
  set ω₀ := omegaMass m p₀
  set W := Real.sqrt (m ^ 2 + 3 * R ^ 2)
  have hω_pos : 0 < ω := massShellEnergy_pos hm p
  have hω₀_pos : 0 < ω₀ := massShellEnergy_pos hm p₀
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = m ^ 2 + euc3Sq p := omegaMass_sq_eq m p
  have hω₀_sq : ω₀ ^ 2 = m ^ 2 + euc3Sq p₀ := omegaMass_sq_eq m p₀
  have hω_le : ω ≤ W := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three]
    have h := (euc3Sq_le_three_norm_sq p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p) hp 2) (by norm_num))
    unfold euc3Sq at h; linarith
  have hω₀_le : ω₀ ≤ W := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three]
    have h := (euc3Sq_le_three_norm_sq p₀).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p₀) hp₀ 2) (by norm_num))
    unfold euc3Sq at h; linarith
  have hprod_ge : m ^ 2 + euc3Dot p p₀ ≤ ω * ω₀ := by
    have hcs := euc3Dot_sq_le p p₀
    have hsq : (m ^ 2 + euc3Dot p p₀) ^ 2 ≤ (ω * ω₀) ^ 2 := by
      have h1 : (ω * ω₀) ^ 2 = (m ^ 2 + euc3Sq p) * (m ^ 2 + euc3Sq p₀) := by
        rw [mul_pow, hω_sq, hω₀_sq]
      have h2 : 2 * euc3Dot p p₀ ≤ euc3Sq p + euc3Sq p₀ := by
        unfold euc3Dot euc3Sq
        nlinarith [sq_nonneg (p 0 - p₀ 0), sq_nonneg (p 1 - p₀ 1), sq_nonneg (p 2 - p₀ 2)]
      nlinarith [sq_nonneg m]
    have hnn : 0 ≤ ω * ω₀ := by positivity
    nlinarith [sq_nonneg (ω * ω₀ - (m ^ 2 + euc3Dot p p₀))]
  have hgap : 4 * m ^ 2 ≤ (ω + ω₀) ^ 2 - euc3Sq (p + p₀) := by
    have hsum_sq : euc3Sq (p + p₀) = euc3Sq p + 2 * euc3Dot p p₀ + euc3Sq p₀ := by
      unfold euc3Sq euc3Dot; simp [Pi.add_apply]; ring
    nlinarith [hω_sq, hω₀_sq, hprod_ge]
  have hdiff_cs : ((ω - ω₀) * (ω + ω₀)) ^ 2 ≤ euc3Sq (p - p₀) * euc3Sq (p + p₀) := by
    have h1 : (ω - ω₀) * (ω + ω₀) = euc3Dot (p - p₀) (p + p₀) := by
      have h2 : euc3Dot (p - p₀) (p + p₀) = euc3Sq p - euc3Sq p₀ := by
        unfold euc3Dot euc3Sq; simp [Pi.sub_apply, Pi.add_apply]; ring
      nlinarith [hω_sq, hω₀_sq]
    rw [h1]; exact euc3Dot_sq_le (p - p₀) (p + p₀)
  have hdiff_lb : 4 * m ^ 2 * euc3Sq (p - p₀) ≤ (ω + ω₀) ^ 2 * (euc3Sq (p - p₀) - (ω - ω₀) ^ 2) := by
    have hmul : (ω + ω₀) ^ 2 * (euc3Sq (p - p₀) - (ω - ω₀) ^ 2) =
        euc3Sq (p - p₀) * (ω + ω₀) ^ 2 - ((ω - ω₀) * (ω + ω₀)) ^ 2 := by ring
    rw [hmul]
    nlinarith [euc3Sq_nonneg (p - p₀), hgap, hdiff_cs]
  have hdot_id : ω * ω₀ * euc3Dot (p - p₀) (massVelocity hm p - massVelocity hm p₀) =
      ((ω + ω₀) / 2) * (euc3Sq (p - p₀) - (ω - ω₀) ^ 2) := by
    have h1 : ω * ω₀ * euc3Dot (p - p₀) (massVelocity hm p - massVelocity hm p₀) =
        euc3Dot (p - p₀) (ω₀ • p - ω • p₀) := by
      unfold euc3Dot massVelocity
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change ω * ω₀ * ((p 0 - p₀ 0) * (ω⁻¹ * p 0 - ω₀⁻¹ * p₀ 0) +
        (p 1 - p₀ 1) * (ω⁻¹ * p 1 - ω₀⁻¹ * p₀ 1) +
        (p 2 - p₀ 2) * (ω⁻¹ * p 2 - ω₀⁻¹ * p₀ 2)) = _
      field_simp [hω_pos.ne', hω₀_pos.ne']
    rw [h1]
    have h2 : euc3Dot (p - p₀) (ω₀ • p - ω • p₀) =
        ((ω + ω₀) / 2) * euc3Sq (p - p₀) + ((ω₀ - ω) / 2) * (euc3Sq p - euc3Sq p₀) := by
      unfold euc3Dot euc3Sq; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2]; nlinarith [hω_sq, hω₀_sq]
  have hdot_ge : (m ^ 2 / W ^ 3) * euc3Sq (p - p₀) ≤
      euc3Dot (p - p₀) (massVelocity hm p - massVelocity hm p₀) := by
    set D := euc3Dot (p - p₀) (massVelocity hm p - massVelocity hm p₀)
    have hstep1 : 2 * m ^ 2 * euc3Sq (p - p₀) ≤ (ω + ω₀) * (ω * ω₀ * D) := by
      have hmul := congr_arg (fun z => (ω + ω₀) * z) hdot_id
      have halg : (ω + ω₀) * (((ω + ω₀) / 2) * (euc3Sq (p - p₀) - (ω - ω₀) ^ 2)) =
          ((ω + ω₀) ^ 2 * (euc3Sq (p - p₀) - (ω - ω₀) ^ 2)) / 2 := by ring
      rw [halg] at hmul
      linarith [hdiff_lb]
    have hden : (ω + ω₀) * (ω * ω₀) ≤ 2 * W ^ 3 := by
      have h1 : ω + ω₀ ≤ 2 * W := by linarith
      have h2 : ω * ω₀ ≤ W ^ 2 := by
        calc ω * ω₀ ≤ W * W := mul_le_mul hω_le hω₀_le hω₀_pos.le hW_pos.le
          _ = W ^ 2 := (sq W).symm
      calc (ω + ω₀) * (ω * ω₀) ≤ (2 * W) * W ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * W ^ 3 := by ring
    have hD_nn : 0 ≤ D := by
      have hprod_pos : 0 < (ω + ω₀) * (ω * ω₀) := by positivity
      have h0 : 0 ≤ ((ω + ω₀) * (ω * ω₀)) * D := by
        have hnn : 0 ≤ 2 * m ^ 2 * euc3Sq (p - p₀) := mul_nonneg (by positivity) (euc3Sq_nonneg _)
        linarith [hstep1]
      exact nonneg_of_mul_nonneg_right h0 hprod_pos
    have hstep2 : 2 * m ^ 2 * euc3Sq (p - p₀) ≤ 2 * W ^ 3 * D :=
      hstep1.trans (by
        calc (ω + ω₀) * (ω * ω₀ * D) = ((ω + ω₀) * (ω * ω₀)) * D := by ring
          _ ≤ (2 * W ^ 3) * D := mul_le_mul_of_nonneg_right hden hD_nn)
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hW_pos 3)]
    linarith
  by_cases h0 : euc3Sq (p - p₀) = 0
  · rw [h0, mul_zero]; exact euc3Sq_nonneg _
  · have hpos : 0 < euc3Sq (p - p₀) := lt_of_le_of_ne (euc3Sq_nonneg _) (Ne.symm h0)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (euc3Sq_nonneg _)) hdot_ge 2
    have hcs := euc3Dot_sq_le (p - p₀) (massVelocity hm p - massVelocity hm p₀)
    have hcomb : (m ^ 2 / W ^ 3) ^ 2 * euc3Sq (p - p₀) * euc3Sq (p - p₀) ≤
        euc3Sq (massVelocity hm p - massVelocity hm p₀) * euc3Sq (p - p₀) := by
      calc (m ^ 2 / W ^ 3) ^ 2 * euc3Sq (p - p₀) * euc3Sq (p - p₀)
          = ((m ^ 2 / W ^ 3) * euc3Sq (p - p₀)) ^ 2 := by ring
        _ ≤ (euc3Dot (p - p₀) (massVelocity hm p - massVelocity hm p₀)) ^ 2 := hsq
        _ ≤ euc3Sq (p - p₀) * euc3Sq (massVelocity hm p - massVelocity hm p₀) := hcs
        _ = euc3Sq (massVelocity hm p - massVelocity hm p₀) * euc3Sq (p - p₀) := mul_comm _ _
    exact le_of_mul_le_mul_right hcomb hpos

/-- Explicit inverse of `massVelocity hm` on the open Euclidean unit ball `euc3Sq v₀ < 1`. -/
lemma massVelocity_inv_eq {m : ℝ} (hm : 0 < m) {v₀ : Fin 3 → ℝ} (hv₀ : euc3Sq v₀ < 1) :
    let p₀ : Fin 3 → ℝ := (m / Real.sqrt (1 - euc3Sq v₀)) • v₀
    massVelocity hm p₀ = v₀ ∧ euc3Sq p₀ = m ^ 2 * euc3Sq v₀ / (1 - euc3Sq v₀) := by
  intro p₀
  have h1m : 0 < 1 - euc3Sq v₀ := sub_pos.mpr hv₀
  have hsq_pos : 0 < Real.sqrt (1 - euc3Sq v₀) := Real.sqrt_pos.mpr h1m
  set c : ℝ := m / Real.sqrt (1 - euc3Sq v₀)
  have hp0_eq : p₀ = c • v₀ := rfl
  have hfac : c ^ 2 = m ^ 2 / (1 - euc3Sq v₀) := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt h1m.le]
  have hp0_sq : euc3Sq p₀ = m ^ 2 * euc3Sq v₀ / (1 - euc3Sq v₀) := by
    have hexp : euc3Sq (c • v₀) = c ^ 2 * euc3Sq v₀ := by
      unfold euc3Sq; simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hp0_eq, hexp, hfac]; ring
  have hω_eq : omegaMass m p₀ = c := by
    have hsum : m ^ 2 + ∑ j : Fin 3, p₀ j ^ 2 = c ^ 2 := by
      rw [Fin.sum_univ_three]
      change m ^ 2 + euc3Sq p₀ = c ^ 2
      rw [hp0_sq, hfac]
      field_simp [h1m.ne']; ring
    unfold omegaMass massShellEnergy
    rw [hsum, Real.sqrt_sq (by positivity)]
  refine ⟨?_, hp0_sq⟩
  ext j; unfold massVelocity
  rw [hω_eq]; simp only [Pi.smul_apply, smul_eq_mul, hp0_eq]
  have hc_ne : c ≠ 0 := div_ne_zero hm.ne' hsq_pos.ne'
  field_simp [hc_ne]

/-! ### Section 2: Exterior `‖u‖⁻⁴` Integrability on `Fin 3 → ℝ` -/

private lemma integrableOn_inv_sq_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ioi ρ) volume ∧
      ∫ s in Set.Ioi ρ, (s ^ 2)⁻¹ = ρ⁻¹ := by
  have hint : IntegrableOn (fun s : ℝ => s ^ ((-2 : ℝ))) (Set.Ioi ρ) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ
  have heq : Set.EqOn (fun s : ℝ => s ^ ((-2 : ℝ))) (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ioi ρ) := fun s hs => by
    have hs_pos : 0 < s := lt_trans hρ hs
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ]
  have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]; ring

/-- Explicit `O(ρ⁻¹)` bound for `∫_{‖u‖ ≥ ρ} ‖u‖⁻⁴ du` on `Fin 3 → ℝ`. -/
lemma integral_exterior_inv_norm_pow_four {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun u : Fin 3 → ℝ => ({y : Fin 3 → ℝ | ρ ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) u) volume ∧
      ∫ u : Fin 3 → ℝ, ({y : Fin 3 → ℝ | ρ ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) u ≤ 24 * ρ⁻¹ := by
  let S : Fin 3 → Set (Fin 3 → ℝ) := fun i => {y | ρ ≤ |y i| ∧ ∀ j : Fin 3, |y j| ≤ |y i|}
  let g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i => (S i).indicator (fun y => (y i ^ 4)⁻¹)
  have hS_meas (i : Fin 3) : MeasurableSet (S i) := by
    have hset : S i = {y : Fin 3 → ℝ | ρ ≤ |y i|} ∩ ⋂ j : Fin 3, {y : Fin 3 → ℝ | |y j| ≤ |y i|} := by
      ext y; simp [S]
    rw [hset]
    exact (measurableSet_le measurable_const (continuous_apply i).abs.measurable).inter
      (MeasurableSet.iInter fun j => measurableSet_le (continuous_apply j).abs.measurable (continuous_apply i).abs.measurable)
  have hg_int_val (i : Fin 3) : Integrable (g i) volume ∧ ∫ y : Fin 3 → ℝ, g i y = 8 * ρ⁻¹ := by
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    let F : ℝ × (Fin 2 → ℝ) → ℝ := fun q => g i (e.symm q)
    have hF_eq (q : ℝ × (Fin 2 → ℝ)) :
        F q = ({s : ℝ | ρ ≤ |s|}).indicator (fun s => (s ^ 4)⁻¹) q.1 *
          ({u : Fin 2 → ℝ | ∀ k : Fin 2, |u k| ≤ |q.1|}).indicator (fun _ => (1 : ℝ)) q.2 := by
      rcases q with ⟨s, u⟩
      have he_i : e.symm (s, u) i = s := by
        change i.insertNth (α := fun _ : Fin 3 => ℝ) s u i = s
        exact Fin.insertNth_apply_same _ _ _
      have he_succ (k : Fin 2) : e.symm (s, u) (i.succAbove k) = u k := by
        change i.insertNth (α := fun _ : Fin 3 => ℝ) s u (i.succAbove k) = u k
        exact Fin.insertNth_apply_succAbove _ _ _ _
      have hmem : e.symm (s, u) ∈ S i ↔ ρ ≤ |s| ∧ ∀ k : Fin 2, |u k| ≤ |s| := by
        change (ρ ≤ |e.symm (s, u) i| ∧ ∀ j : Fin 3, |e.symm (s, u) j| ≤ |e.symm (s, u) i|) ↔ _
        rw [he_i]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun k => by rw [← he_succ k]; exact h2 (i.succAbove k)⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun j => ?_⟩
          by_cases hj : j = i
          · subst hj; rw [he_i]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; rw [he_succ k]; exact h2 k
      by_cases h1 : s ∈ ({r : ℝ | ρ ≤ |r|} : Set ℝ)
      · by_cases h2 : u ∈ ({v : Fin 2 → ℝ | ∀ k : Fin 2, |v k| ≤ |s|} : Set (Fin 2 → ℝ))
        · have hm : e.symm (s, u) ∈ S i := hmem.mpr ⟨h1, h2⟩
          dsimp only [F, g]
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h1, Set.indicator_of_mem h2, he_i, mul_one]
        · have hm : e.symm (s, u) ∉ S i := fun h => h2 (hmem.mp h).2
          dsimp only [F, g]
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h2, mul_zero]
      · have hm : e.symm (s, u) ∉ S i := fun h => h1 (hmem.mp h).1
        dsimp only [F, g]
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h1, zero_mul]
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
      (((((continuous_apply i).pow 4).measurable.inv).indicator (hS_meas i)).comp e.symm.measurable).aestronglyMeasurable
    have hF_nn : ∀ q, 0 ≤ F q := fun q => by
      rw [hF_eq]; exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hslice_val (s : ℝ) :
        ∫ u : Fin 2 → ℝ, F (s, u) = ({r : ℝ | ρ ≤ |r|}).indicator (fun r => 4 * (r ^ 2)⁻¹) s := by
      simp_rw [hF_eq, integral_const_mul]
      by_cases hs : s ∈ ({r : ℝ | ρ ≤ |r|} : Set ℝ)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
        have hbox : {u : Fin 2 → ℝ | ∀ k : Fin 2, |u k| ≤ |s|} =
            Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-|s|) |s| := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
        rw [hbox, integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, MeasureTheory.volume_pi,
          Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
        have hs_le : ρ ≤ |s| := hs
        have hs_pos : 0 < |s| := lt_of_lt_of_le hρ hs_le
        have hvol : (ENNReal.ofReal (|s| - -|s|)).toReal = 2 * |s| := by
          rw [sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity)]
        rw [ENNReal.toReal_pow, hvol]
        have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
        have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs_le; linarith
        field_simp [hs_ne]; nlinarith [hsq]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
    have h1d_int : Integrable (fun s : ℝ => ({r : ℝ | ρ ≤ |r|}).indicator (fun r => 4 * (r ^ 2)⁻¹) s) volume ∧
        ∫ s : ℝ, ({r : ℝ | ρ ≤ |r|}).indicator (fun r => 4 * (r ^ 2)⁻¹) s = 8 * ρ⁻¹ := by
      obtain ⟨hIoi_int, hIoi_val⟩ := integrableOn_inv_sq_Ioi hρ
      have hset : {r : ℝ | ρ ≤ |r|} = Set.Ici ρ ∪ Set.Iic (-ρ) := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
      have hdisj : Disjoint (Set.Ici ρ) (Set.Iic (-ρ)) := Set.disjoint_left.mpr fun r h1 h2 => by
        simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2; linarith
      have hIci_int : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ici ρ) volume :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi_int
      have hIci_val : ∫ s in Set.Ici ρ, (s ^ 2)⁻¹ = ρ⁻¹ := by
        rw [integral_Ici_eq_integral_Ioi, hIoi_val]
      have hIic_int : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.Iic (-ρ)) volume := by
        have h1 : IntegrableOn (fun s : ℝ => ((-s) ^ 2)⁻¹) (Set.Ici ρ) volume := by
          simpa [neg_sq] using hIci_int
        have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : Neg.neg ⁻¹' Set.Iic (-ρ) = Set.Ici ρ := by
          ext s; simp
        rw [← hpre] at h1
        exact (hmp_neg.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h1
      have hIic_val : ∫ s in Set.Iic (-ρ), (s ^ 2)⁻¹ = ρ⁻¹ := by
        have hpre : Neg.neg ⁻¹' Set.Iic (-ρ) = Set.Ici ρ := by ext s; simp
        have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ => (s ^ 2)⁻¹) (Set.Iic (-ρ))
        rw [hpre] at h1
        simpa [neg_sq, hIci_val] using h1.symm
      have hunion_int : IntegrableOn (fun s : ℝ => 4 * (s ^ 2)⁻¹) ({r : ℝ | ρ ≤ |r|}) volume := by
        rw [hset]; exact (hIci_int.union hIic_int).const_mul 4
      refine ⟨hunion_int.integrable_indicator (measurableSet_le measurable_const continuous_abs.measurable), ?_⟩
      rw [integral_indicator (measurableSet_le measurable_const continuous_abs.measurable), hset,
        setIntegral_union hdisj measurableSet_Iic (hIci_int.const_mul 4) (hIic_int.const_mul 4),
        integral_const_mul, integral_const_mul, hIci_val, hIic_val]; ring
    have hF_int : Integrable F (volume.prod volume) := by
      refine (integrable_prod_iff hF_meas).mpr ⟨ae_of_all _ fun s => ?_, ?_⟩
      · simp_rw [hF_eq]
        have hbox : {u : Fin 2 → ℝ | ∀ k : Fin 2, |u k| ≤ |s|} =
            Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-|s|) |s| := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
        rw [hbox]
        have hfin : volume (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-|s|) |s|) ≠ ⊤ := by
          rw [MeasureTheory.volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
          exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        exact ((integrableOn_const (hs := hfin)).integrable_indicator
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).const_mul _
      · have heq : (fun s => ∫ u : Fin 2 → ℝ, ‖F (s, u)‖) =
            fun s => ({r : ℝ | ρ ≤ |r|}).indicator (fun r => 4 * (r ^ 2)⁻¹) s :=
          funext fun s => by
            simp_rw [Real.norm_of_nonneg (hF_nn (s, _))]
            exact hslice_val s
        rw [heq]; exact h1d_int.1
    have hg_int : Integrable (g i) volume := by
      have hF_int' : Integrable F volume := by rwa [Measure.volume_eq_prod]
      have h := hmp.integrable_comp_of_integrable hF_int'
      exact h.congr (ae_of_all _ fun y => congr_arg (g i) (e.symm_apply_apply y))
    refine ⟨hg_int, ?_⟩
    rw [← hmp.symm.integral_comp' (g := g i), Measure.volume_eq_prod, integral_prod _ hF_int]
    simp_rw [hslice_val]; exact h1d_int.2
  have hdom : ∀ u : Fin 3 → ℝ,
      ({y : Fin 3 → ℝ | ρ ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) u ≤ ∑ i : Fin 3, g i u := fun u => by
    by_cases hu : u ∈ ({y : Fin 3 → ℝ | ρ ≤ ‖y‖} : Set (Fin 3 → ℝ))
    · rw [Set.indicator_of_mem hu]
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => |u j|) ⟨0, Finset.mem_univ 0⟩
      have hnorm_eq : ‖u‖ = |u i| := le_antisymm
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by simpa [Real.norm_eq_abs] using hi j (Finset.mem_univ j))
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)
      have hu_mem : u ∈ S i := ⟨hnorm_eq ▸ hu, fun j => hi j (Finset.mem_univ j)⟩
      have hval : (‖u‖ ^ 4)⁻¹ = g i u := by
        dsimp only [g]; rw [Set.indicator_of_mem hu_mem, hnorm_eq]
        have h4 : |u i| ^ 4 = u i ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [h4]
      rw [hval]
      exact Finset.single_le_sum (f := fun j => g j u)
        (fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) u) (Finset.mem_univ i)
    · rw [Set.indicator_of_notMem hu]
      exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) u
  have hsum_int : Integrable (fun u : Fin 3 → ℝ => ∑ i : Fin 3, g i u) volume :=
    integrable_finsetSum _ fun i _ => (hg_int_val i).1
  have hmeas_lhs : AEStronglyMeasurable
      (fun u : Fin 3 → ℝ => ({y : Fin 3 → ℝ | ρ ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) u) volume :=
    (((continuous_norm.pow 4).measurable.inv).indicator
      (measurableSet_le measurable_const continuous_norm.measurable)).aestronglyMeasurable
  have hlhs_int : Integrable (fun u : Fin 3 → ℝ => ({y : Fin 3 → ℝ | ρ ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) u) volume :=
    hsum_int.mono' hmeas_lhs (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
      exact hdom u)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ u : Fin 3 → ℝ, ({y : Fin 3 → ℝ | ρ ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) u
      ≤ ∫ u : Fin 3 → ℝ, ∑ i : Fin 3, g i u := integral_mono hlhs_int hsum_int hdom
    _ = ∑ i : Fin 3, ∫ u : Fin 3 → ℝ, g i u := integral_finsetSum _ fun i _ => (hg_int_val i).1
    _ = 24 * ρ⁻¹ := by simp [(hg_int_val _).2]; ring

/-! ### Section 3: First-Order Coordinate Partial Derivative Rules -/

/-- Real-valued single-coordinate partial derivative on `Fin 3 → ℝ`. -/
def coordDeriv3R (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f p (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ))

lemma coordDeriv3_ofReal (i : Fin 3) {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) :
    coordDeriv3 i (fun q => (f q : ℂ)) p = (coordDeriv3R i f p : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ f) p _ = _
  rw [h.fderiv]; rfl

lemma coordDeriv3_mul (i : Fin 3) {f g : (Fin 3 → ℝ) → ℂ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    coordDeriv3 i (fun q => f q * g q) p =
      coordDeriv3 i f p * g p + f p * coordDeriv3 i g p := by
  have h := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  change fderiv ℝ (fun q => f q * g q) p _ = _
  rw [h.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
  change f p * coordDeriv3 i g p + g p * coordDeriv3 i f p = _; ring

lemma coordDeriv3R_add (i : Fin 3) {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    coordDeriv3R i (fun q => f q + g q) p = coordDeriv3R i f p + coordDeriv3R i g p := by
  change fderiv ℝ (fun q => f q + g q) p _ = _
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; simp [coordDeriv3R]

lemma coordDeriv3R_sub (i : Fin 3) {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    coordDeriv3R i (fun q => f q - g q) p = coordDeriv3R i f p - coordDeriv3R i g p := by
  change fderiv ℝ (fun q => f q - g q) p _ = _
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]; simp [coordDeriv3R]

lemma coordDeriv3R_mul (i : Fin 3) {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    coordDeriv3R i (fun q => f q * g q) p =
      coordDeriv3R i f p * g p + f p * coordDeriv3R i g p := by
  change fderiv ℝ (fun q => f q * g q) p _ = _
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change f p * coordDeriv3R i g p + g p * coordDeriv3R i f p = _; ring

lemma coordDeriv3R_inv (i : Fin 3) {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    coordDeriv3R i (fun q => (f q)⁻¹) p = -(coordDeriv3R i f p * (f p ^ 2)⁻¹) := by
  have h := (hasDerivAt_inv h0).hasFDerivAt.comp p hf.hasFDerivAt
  change fderiv ℝ ((fun y => y⁻¹) ∘ f) p _ = _
  rw [h.fderiv]; simp [coordDeriv3R]

lemma coordDeriv3R_comp_real (i : Fin 3) {φ : ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ (g p)) (hg : DifferentiableAt ℝ g p) :
    coordDeriv3R i (fun q => φ (g q)) p = deriv φ (g p) * coordDeriv3R i g p := by
  have h := hφ.hasDerivAt.hasFDerivAt.comp p hg.hasFDerivAt
  change fderiv ℝ (φ ∘ g) p _ = _
  rw [h.fderiv]; simp [coordDeriv3R]; ring

lemma coordDeriv3R_euc3Sq_sub (i : Fin 3) (p₀ p : Fin 3 → ℝ) :
    coordDeriv3R i (fun q => euc3Sq (q - p₀)) p = 2 * (p i - p₀ i) := by
  have hc (k : Fin 3) : HasFDerivAt (fun q : Fin 3 → ℝ => q k - p₀ k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) p := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.fun_sub
      (hasFDerivAt_const (p₀ k) p)
  have hsq (k : Fin 3) : HasFDerivAt (fun q : Fin 3 → ℝ => (q k - p₀ k) ^ 2)
      ((2 * (p k - p₀ k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) p := by
    have h := (hc k).fun_mul (hc k)
    have heq : (fun q : Fin 3 → ℝ => (q k - p₀ k) * (q k - p₀ k)) = fun q => (q k - p₀ k) ^ 2 :=
      funext fun q => (sq _).symm
    have hlin : (p k - p₀ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k +
        (p k - p₀ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k =
        (2 * (p k - p₀ k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k := by
      ext v; simp [smul_eq_mul]; ring
    rw [heq, hlin] at h; exact h
  have htot := ((hsq 0).fun_add (hsq 1)).fun_add (hsq 2)
  have hfun : (fun q : Fin 3 → ℝ => (q 0 - p₀ 0) ^ 2 + (q 1 - p₀ 1) ^ 2 + (q 2 - p₀ 2) ^ 2) =
      fun q => euc3Sq (q - p₀) := funext fun q => by simp [euc3Sq]
  rw [hfun] at htot
  change fderiv ℝ (fun q => euc3Sq (q - p₀)) p (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)) = _
  rw [htot.fderiv]; fin_cases i <;> simp

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
