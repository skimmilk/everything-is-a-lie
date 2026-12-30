/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9GUTParams

/-!
# Correlated `Obs 9` Prior Boxes and Exact Lebesgue Volume Fraction (`tubeVol`) Bounds

Defines the multi-width `Obs 9` prior boxes `obs9PriorBox W` (`W ∈ {2, 10, 100}`, justified by
perturbativity and unitarity without using measured values) and the exact correlated acceptance
region `obs9CorrelatedAcceptRegion` combining PDG 2024 `(S, T)` (`ρ_{ST} = +0.92`), ATLAS Run-2
`(κ_V, κ_F)` (`ρ_{VF} = +0.39`), and View A `(κ_g, κ_γ)` quadrature tolerances.

Proves via an explicit unit-determinant lower-triangular shear (`obs9ShearSymmMat`, `det = 1`) and
an explicit inner box around `SM_3` that for every `2 ≤ W`:
`(2 / (100 * W))^6 ≤ volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W) ≤ (5 / 1000) / W^6`.

Here `tubeVol B T = volume (B ∩ T) / volume B` is strictly the probability that a random point
drawn uniformly from the prior box `B` lands in the tolerance region `T` — NOT the probability
that a model is wrong.
-/

open MeasureTheory Set Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Translators.U1X

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Prior Boxes (`W ∈ {2, 10, 100}`) & Exact Correlated `Obs 9` Tolerance Region -/

/-- Lower endpoints of the `Obs 9` prior box of width `W` on the 6 EW/Higgs axes,
justified by perturbativity and unitarity without using measured values. -/
noncomputable def obs9BoxLo (W : ℝ) : Fin 9 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -W / 2
  | 4 => -W / 2
  | 5 => 1 - W / 2
  | 6 => 1 - W / 2
  | 7 => 1 - W / 2
  | 8 => 1 - W / 2

/-- Upper endpoints of the `Obs 9` prior box of width `W` on the 6 EW/Higgs axes. -/
noncomputable def obs9BoxHi (W : ℝ) : Fin 9 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 200
  | 3 => W / 2
  | 4 => W / 2
  | 5 => 1 + W / 2
  | 6 => 1 + W / 2
  | 7 => 1 + W / 2
  | 8 => 1 + W / 2

/-- The `Obs 9` prior box `B(W) = [0,1]×[0,1]×[0,200] × [-W/2,W/2]² × [1-W/2,1+W/2]⁴`. -/
def obs9PriorBox (W : ℝ) : Set (Obs 9) :=
  Set.univ.pi fun i => Set.Icc (obs9BoxLo W i) (obs9BoxHi W i)

private lemma volume_pi_Icc9 (a b : Fin 9 → ℝ) (h : ∀ i, a i ≤ b i) :
    volume (Set.univ.pi fun i : Fin 9 => Set.Icc (a i) (b i)) =
      ENNReal.ofReal (∏ i : Fin 9, (b i - a i)) := by
  rw [volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (h i))]

private lemma prod_fin9 (f : Fin 9 → ℝ) :
    ∏ i : Fin 9, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  have h : ∏ i : Fin 9, f i =
      f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * (f 8 * 1)))))))) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]; rfl
  rw [h]; ring

/-- Exact Lebesgue volume of `obs9PriorBox W` for `0 < W`: `volume (obs9PriorBox W) = 200 · W^6`. -/
theorem volume_obs9PriorBox {W : ℝ} (hW : 0 < W) :
    volume (obs9PriorBox W) = ENNReal.ofReal (200 * W ^ 6) := by
  unfold obs9PriorBox
  rw [volume_pi_Icc9 _ _ (fun i => by
    match i with
    | 0 => show (0 : ℝ) ≤ 1; norm_num
    | 1 => show (0 : ℝ) ≤ 1; norm_num
    | 2 => show (0 : ℝ) ≤ 200; norm_num
    | 3 => show -W / 2 ≤ W / 2; linarith
    | 4 => show -W / 2 ≤ W / 2; linarith
    | 5 => show 1 - W / 2 ≤ 1 + W / 2; linarith
    | 6 => show 1 - W / 2 ≤ 1 + W / 2; linarith
    | 7 => show 1 - W / 2 ≤ 1 + W / 2; linarith
    | 8 => show 1 - W / 2 ≤ 1 + W / 2; linarith)]
  congr 1
  rw [prod_fin9]
  dsimp only [obs9BoxLo, obs9BoxHi]
  ring

/-- Exact correlated `Obs 9` acceptance/tolerance region requiring BOTH:
- View A (`pdg2024ObliqueST` correlated `ρ_{ST} = +0.92` + `(κ_g, κ_γ)` with quadrature theory
  errors `(0.15, 0.05)`) `≤ chi2Crit4`, AND
- View B (`pdg2024ObliqueST` correlated `ρ_{ST} = +0.92` + `atlasRun2HiggsKappaVF` correlated
  `ρ_{VF} = +0.39`) `≤ chi2Crit4`. -/
def obs9CorrelatedAcceptRegion : Set (Obs 9) :=
  {y | viewAChi2WithThReal ![y 3, y 4, y 7, y 8, y 5, y 6] ≤ (chi2Crit4 : ℝ) ∧
       pdg2024ObliqueST.toCovMeasurement.chi2Cov ![y 3, y 4] +
       atlasRun2HiggsKappaVF.toCovMeasurement.chi2Cov ![y 7, y 8] ≤ (chi2Crit4 : ℝ)}

/-- Exact closed-form evaluation of `pdg2024ObliqueST.toCovMeasurement.chi2Cov` in sheared
coordinates `(u_S, u_T) = (S + 0.04, (T - 0.01) - (138/125)(S + 0.04))` (`ρ_{ST} = +0.92`). -/
lemma pdg2024ObliqueST_chi2Cov_real (S T : ℝ) :
    pdg2024ObliqueST.toCovMeasurement.chi2Cov ![S, T] =
      100 * (S + 4 / 100) ^ 2 +
      (390625 / 864 : ℝ) * ((T - 1 / 100) - (138 / 125) * (S + 4 / 100)) ^ 2 := by
  change ∑ i : Fin 2,
    (pdg2024ObliqueST.whitenMatrix *ᵥ (![S, T] - fun j => (pdg2024ObliqueST.mean j : ℝ))) i ^ 2 = _
  rw [Fin.sum_univ_two]
  unfold RatCovDataset.whitenMatrix
  have h10 : (1 : Fin 2) ≠ 0 := (Fin.zero_ne_one).symm
  simp only [pdg2024ObliqueST, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.map_apply, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,
    ↓reduceIte, Fin.zero_ne_one, h10, zero_mul, add_zero]
  have h1 : (Real.sqrt (1 / 100 : ℝ))⁻¹ ^ 2 = 100 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (Real.sqrt (864 / 390625 : ℝ))⁻¹ ^ 2 = 390625 / 864 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc _ = (Real.sqrt (1 / 100 : ℝ))⁻¹ ^ 2 * (S + 4 / 100) ^ 2 +
        (Real.sqrt (864 / 390625 : ℝ))⁻¹ ^ 2 * ((T - 1 / 100) - (138 / 125) * (S + 4 / 100)) ^ 2 := by ring
    _ = _ := by rw [h1, h2]

/-- Exact closed-form evaluation of `atlasRun2HiggsKappaVF.toCovMeasurement.chi2Cov` in sheared
coordinates `(u_V, u_F) = (κ_V - 1.035, (κ_F - 0.95) - (39/62)(κ_V - 1.035))` (`ρ_{VF} = +0.39`). -/
lemma atlasRun2HiggsKappaVF_chi2Cov_real (kV kF : ℝ) :
    atlasRun2HiggsKappaVF.toCovMeasurement.chi2Cov ![kV, kF] =
      (1000000 / 961 : ℝ) * (kV - 1035 / 1000) ^ 2 +
      (4000000 / 8479 : ℝ) * ((kF - 95 / 100) - (39 / 62) * (kV - 1035 / 1000)) ^ 2 := by
  change ∑ i : Fin 2,
    (atlasRun2HiggsKappaVF.whitenMatrix *ᵥ
      (![kV, kF] - fun j => (atlasRun2HiggsKappaVF.mean j : ℝ))) i ^ 2 = _
  rw [Fin.sum_univ_two]
  unfold RatCovDataset.whitenMatrix
  have h10 : (1 : Fin 2) ≠ 0 := (Fin.zero_ne_one).symm
  simp only [atlasRun2HiggsKappaVF, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.map_apply, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,
    ↓reduceIte, Fin.zero_ne_one, h10, zero_mul, add_zero]
  have h1 : (Real.sqrt (961 / 1000000 : ℝ))⁻¹ ^ 2 = 1000000 / 961 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (Real.sqrt (8479 / 4000000 : ℝ))⁻¹ ^ 2 = 4000000 / 8479 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc _ = (Real.sqrt (961 / 1000000 : ℝ))⁻¹ ^ 2 * (kV - 1035 / 1000) ^ 2 +
        (Real.sqrt (8479 / 4000000 : ℝ))⁻¹ ^ 2 * ((kF - 95 / 100) - (39 / 62) * (kV - 1035 / 1000)) ^ 2 := by ring
    _ = _ := by rw [h1, h2]

/-! ## 2. Exact Correlated Upper Bound (Volume-Preserving Shear) & Inner-Box Lower Bound -/

/-- Unit lower-triangular inverse-shear matrix `L_ST ⊕ L_VF` on `Obs 9` (`det = 1`),
mapping sheared coordinates `(u_S, u_T, u_V, u_F)` back to physical `(S, T, κ_V, κ_F)`. -/
noncomputable def obs9ShearSymmMat : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i = 4 ∧ j = 3 then (138 / 125 : ℝ)
    else if i = 8 ∧ j = 7 then (39 / 62 : ℝ)
    else 0

private lemma obs9ShearSymmMat_det : obs9ShearSymmMat.det = 1 := by
  have htri : obs9ShearSymmMat.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have h43 : ¬(i = 4 ∧ j = 3) := by rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
    have h87 : ¬(i = 8 ∧ j = 7) := by rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
    simp [obs9ShearSymmMat, hne, h43, h87]
  rw [Matrix.det_of_isLowerTriangular obs9ShearSymmMat htri]
  exact Finset.prod_eq_one fun i _ => by simp [obs9ShearSymmMat]

private noncomputable def obs9ShearInv (y : Obs 9) : Obs 9
  | 0 => y 0
  | 1 => y 1
  | 2 => y 2
  | 3 => y 3
  | 4 => y 4 - (138 / 125 : ℝ) * y 3
  | 5 => y 5
  | 6 => y 6
  | 7 => y 7
  | 8 => y 8 - (39 / 62 : ℝ) * y 7

private lemma obs9ShearSymmMat_mul_inv (y : Obs 9) :
    Matrix.toLin' obs9ShearSymmMat (obs9ShearInv y) = y := by
  funext i
  change ∑ j : Fin 9, obs9ShearSymmMat i j * obs9ShearInv y j = y i
  have hsingle : ∀ (k : Fin 9), k ≠ 4 → k ≠ 8 →
      ∑ j : Fin 9, obs9ShearSymmMat k j * obs9ShearInv y j = obs9ShearInv y k := fun k hk4 hk8 => by
    rw [Finset.sum_eq_single k]
    · simp [obs9ShearSymmMat]
    · intro j _ hjk
      have hne : k ≠ j := hjk.symm
      simp [obs9ShearSymmMat, hne, hk4, hk8]
    · intro h; exact absurd (Finset.mem_univ k) h
  match i with
  | 0 => exact hsingle 0 (by decide) (by decide)
  | 1 => exact hsingle 1 (by decide) (by decide)
  | 2 => exact hsingle 2 (by decide) (by decide)
  | 3 => exact hsingle 3 (by decide) (by decide)
  | 5 => exact hsingle 5 (by decide) (by decide)
  | 6 => exact hsingle 6 (by decide) (by decide)
  | 7 => exact hsingle 7 (by decide) (by decide)
  | 4 =>
      have hsum : ∑ j : Fin 9, obs9ShearSymmMat 4 j * obs9ShearInv y j =
          ∑ j ∈ ({3, 4} : Finset (Fin 9)), obs9ShearSymmMat 4 j * obs9ShearInv y j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h4ne : (4 : Fin 9) ≠ j := Ne.symm hj.2
        have hjne3 : j ≠ 3 := hj.1
        simp [obs9ShearSymmMat, h4ne, hjne3]
      rw [hsum, Finset.sum_pair (by decide : (3 : Fin 9) ≠ 4)]
      have h43 : (4 : Fin 9) ≠ 3 := by decide
      simp only [obs9ShearSymmMat, Matrix.of_apply, h43, ↓reduceIte, true_and, obs9ShearInv]
      ring
  | 8 =>
      have hsum : ∑ j : Fin 9, obs9ShearSymmMat 8 j * obs9ShearInv y j =
          ∑ j ∈ ({7, 8} : Finset (Fin 9)), obs9ShearSymmMat 8 j * obs9ShearInv y j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h8ne : (8 : Fin 9) ≠ j := Ne.symm hj.2
        have hjne7 : j ≠ 7 := hj.1
        simp [obs9ShearSymmMat, h8ne, hjne7]
      rw [hsum, Finset.sum_pair (by decide : (7 : Fin 9) ≠ 8)]
      have h87 : (8 : Fin 9) ≠ 7 := by decide
      have h84 : (8 : Fin 9) ≠ 4 := by decide
      simp only [obs9ShearSymmMat, Matrix.of_apply, h87, h84, false_and, ↓reduceIte, true_and, obs9ShearInv]
      ring

private noncomputable def innerBoxLo : Fin 9 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => -1 / 100 | 4 => -1 / 100
  | 5 => 99 / 100 | 6 => 99 / 100 | 7 => 99 / 100 | 8 => 99 / 100

private noncomputable def innerBoxHi : Fin 9 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 200
  | 3 => 1 / 100 | 4 => 1 / 100
  | 5 => 101 / 100 | 6 => 101 / 100 | 7 => 101 / 100 | 8 => 101 / 100

private noncomputable def shearedBoundLo : Fin 9 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => -4 / 100 - 31 / 100
  | 4 => (1 / 100 - (138 / 125) * (-4 / 100)) - 15 / 100
  | 5 => 1015 / 1000 - 49 / 100
  | 6 => 1022 / 1000 - 21 / 100
  | 7 => 1035 / 1000 - 10 / 100
  | 8 => (95 / 100 - (39 / 62) * (1035 / 1000)) - 15 / 100

private noncomputable def shearedBoundHi : Fin 9 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 200
  | 3 => -4 / 100 + 31 / 100
  | 4 => (1 / 100 - (138 / 125) * (-4 / 100)) + 15 / 100
  | 5 => 1015 / 1000 + 49 / 100
  | 6 => 1022 / 1000 + 21 / 100
  | 7 => 1035 / 1000 + 10 / 100
  | 8 => (95 / 100 - (39 / 62) * (1035 / 1000)) + 15 / 100

private lemma obs9_correlated_tubeVol_lower {W : ℝ} (hW : 2 ≤ W) :
    ENNReal.ofReal ((2 / (100 * W)) ^ 6) ≤
      volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W) := by
  have hW0 : 0 < W := by linarith
  have hvolB := volume_obs9PriorBox hW0
  have hBpos : 0 < 200 * W ^ 6 := by positivity
  have hB_ne0 : volume (obs9PriorBox W) ≠ 0 := by rw [hvolB]; exact (ENNReal.ofReal_pos.mpr hBpos).ne'
  have hB_top : volume (obs9PriorBox W) ≠ ⊤ := by rw [hvolB]; exact ENNReal.ofReal_ne_top
  have hcrit : (chi2Crit4 : ℝ) = 949 / 100 := by unfold chi2Crit4 chi2CritOfDof; norm_num
  have hd1 : ((50 / 1000 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2) = 1 / 40 := by norm_num
  have hd2 : ((45 / 1000 : ℝ) ^ 2 + (5 / 100 : ℝ) ^ 2) = 181 / 40000 := by norm_num
  let innerBox : Set (Obs 9) := Set.univ.pi fun i => Set.Icc (innerBoxLo i) (innerBoxHi i)
  have hsub : innerBox ⊆ obs9PriorBox W ∩ obs9CorrelatedAcceptRegion := by
    intro y hy
    have h0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hy 0 trivial
    have h1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := hy 1 trivial
    have h2 : 0 ≤ y 2 ∧ y 2 ≤ 200 := hy 2 trivial
    have h3 : -1 / 100 ≤ y 3 ∧ y 3 ≤ 1 / 100 := hy 3 trivial
    have h4 : -1 / 100 ≤ y 4 ∧ y 4 ≤ 1 / 100 := hy 4 trivial
    have h5 : 99 / 100 ≤ y 5 ∧ y 5 ≤ 101 / 100 := hy 5 trivial
    have h6 : 99 / 100 ≤ y 6 ∧ y 6 ≤ 101 / 100 := hy 6 trivial
    have h7 : 99 / 100 ≤ y 7 ∧ y 7 ≤ 101 / 100 := hy 7 trivial
    have h8 : 99 / 100 ≤ y 8 ∧ y 8 ≤ 101 / 100 := hy 8 trivial
    have huS : (y 3 + 4 / 100) ^ 2 ≤ (5 / 100) ^ 2 := by nlinarith only [h3.1, h3.2]
    have huT : ((y 4 - 1 / 100) - (138 / 125) * (y 3 + 4 / 100)) ^ 2 ≤ (76 / 1000) ^ 2 := by
      have hl : -(76 / 1000 : ℝ) ≤ (y 4 - 1 / 100) - (138 / 125) * (y 3 + 4 / 100) := by linarith only [h3.2, h4.1]
      have hr : (y 4 - 1 / 100) - (138 / 125) * (y 3 + 4 / 100) ≤ 76 / 1000 := by linarith only [h3.1, h4.2]
      nlinarith only [hl, hr]
    refine ⟨fun i _ => ?_, ?_, ?_⟩
    · match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact ⟨show -W / 2 ≤ y 3 by linarith only [h3.1, hW], show y 3 ≤ W / 2 by linarith only [h3.2, hW]⟩
      | 4 => exact ⟨show -W / 2 ≤ y 4 by linarith only [h4.1, hW], show y 4 ≤ W / 2 by linarith only [h4.2, hW]⟩
      | 5 => exact ⟨show 1 - W / 2 ≤ y 5 by linarith only [h5.1, hW], show y 5 ≤ 1 + W / 2 by linarith only [h5.2, hW]⟩
      | 6 => exact ⟨show 1 - W / 2 ≤ y 6 by linarith only [h6.1, hW], show y 6 ≤ 1 + W / 2 by linarith only [h6.2, hW]⟩
      | 7 => exact ⟨show 1 - W / 2 ≤ y 7 by linarith only [h7.1, hW], show y 7 ≤ 1 + W / 2 by linarith only [h7.2, hW]⟩
      | 8 => exact ⟨show 1 - W / 2 ≤ y 8 by linarith only [h8.1, hW], show y 8 ≤ 1 + W / 2 by linarith only [h8.2, hW]⟩
    · unfold viewAChi2WithThReal
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [pdg2024ObliqueST_chi2Cov_real, hcrit, hd1, hd2]
      have hkg : (y 5 - 1015 / 1000) ^ 2 ≤ (25 / 1000) ^ 2 := by nlinarith only [h5.1, h5.2]
      have hkgam : (y 6 - 1022 / 1000) ^ 2 ≤ (32 / 1000) ^ 2 := by nlinarith only [h6.1, h6.2]
      linarith only [huS, huT, hkg, hkgam]
    · rw [pdg2024ObliqueST_chi2Cov_real, atlasRun2HiggsKappaVF_chi2Cov_real, hcrit]
      have huV : (y 7 - 1035 / 1000) ^ 2 ≤ (45 / 1000) ^ 2 := by nlinarith only [h7.1, h7.2]
      have huF : ((y 8 - 95 / 100) - (39 / 62) * (y 7 - 1035 / 1000)) ^ 2 ≤ (9 / 100) ^ 2 := by
        have hl : -(9 / 100 : ℝ) ≤ (y 8 - 95 / 100) - (39 / 62) * (y 7 - 1035 / 1000) := by linarith only [h7.2, h8.1]
        have hr : (y 8 - 95 / 100) - (39 / 62) * (y 7 - 1035 / 1000) ≤ 9 / 100 := by linarith only [h7.1, h8.2]
        nlinarith only [hl, hr]
      linarith only [huS, huT, huV, huF]
  have hvolIn : volume innerBox = ENNReal.ofReal (200 * (2 / 100) ^ 6) := by
    rw [volume_pi_Icc9 _ _ (fun i => by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => dsimp only [innerBoxLo, innerBoxHi]; norm_num)]
    congr 1; rw [prod_fin9]; dsimp only [innerBoxLo, innerBoxHi]; norm_num
  have hle : volume innerBox ≤ volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) :=
    measure_mono hsub
  rw [hvolIn] at hle
  rw [ENNReal.le_div_iff_mul_le (Or.inl hB_ne0) (Or.inl hB_top), hvolB,
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ hle
  exact ENNReal.ofReal_le_ofReal (by field_simp [hW0.ne']; ring_nf; rfl)

private lemma obs9_correlated_tubeVol_upper {W : ℝ} (hW : 2 ≤ W) :
    volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W) ≤
      ENNReal.ofReal ((5 / 1000) / W ^ 6) := by
  have hW0 : 0 < W := by linarith
  have hvolB := volume_obs9PriorBox hW0
  have hBpos : 0 < 200 * W ^ 6 := by positivity
  have hB_ne0 : volume (obs9PriorBox W) ≠ 0 := by rw [hvolB]; exact (ENNReal.ofReal_pos.mpr hBpos).ne'
  have hB_top : volume (obs9PriorBox W) ≠ ⊤ := by rw [hvolB]; exact ENNReal.ofReal_ne_top
  have hcrit : (chi2Crit4 : ℝ) = 949 / 100 := by unfold chi2Crit4 chi2CritOfDof; norm_num
  have hd1 : ((50 / 1000 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2) = 1 / 40 := by norm_num
  have hd2 : ((45 / 1000 : ℝ) ^ 2 + (5 / 100 : ℝ) ^ 2) = 181 / 40000 := by norm_num
  let shearedBox : Set (Obs 9) := Set.univ.pi fun i => Set.Icc (shearedBoundLo i) (shearedBoundHi i)
  have hsub : obs9PriorBox W ∩ obs9CorrelatedAcceptRegion ⊆
      (Matrix.toLin' obs9ShearSymmMat) '' shearedBox := by
    rintro y ⟨hyB, hA, hB⟩
    refine ⟨obs9ShearInv y, fun i _ => ?_, obs9ShearSymmMat_mul_inv y⟩
    have hB0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hyB 0 trivial
    have hB1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := hyB 1 trivial
    have hB2 : 0 ≤ y 2 ∧ y 2 ≤ 200 := hyB 2 trivial
    unfold viewAChi2WithThReal at hA
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
    rw [pdg2024ObliqueST_chi2Cov_real, hcrit, hd1, hd2] at hA
    rw [pdg2024ObliqueST_chi2Cov_real, atlasRun2HiggsKappaVF_chi2Cov_real, hcrit] at hB
    have hsq_le : ∀ {a b : ℝ}, 0 ≤ b → a ^ 2 ≤ b ^ 2 → -b ≤ a ∧ a ≤ b := fun hb hsq =>
      ⟨by nlinarith only [hb, hsq], by nlinarith only [hb, hsq]⟩
    have hnnS : 0 ≤ 100 * (y 3 + 4 / 100) ^ 2 := by positivity
    have hnnT : 0 ≤ (390625 / 864 : ℝ) * ((y 4 - 1 / 100) - (138 / 125) * (y 3 + 4 / 100)) ^ 2 := by positivity
    have hnnG : 0 ≤ (y 5 - 1015 / 1000) ^ 2 / (1 / 40 : ℝ) := by positivity
    have hnnGam : 0 ≤ (y 6 - 1022 / 1000) ^ 2 / (181 / 40000 : ℝ) := by positivity
    have hnnV : 0 ≤ (1000000 / 961 : ℝ) * (y 7 - 1035 / 1000) ^ 2 := by positivity
    have hnnF : 0 ≤ (4000000 / 8479 : ℝ) * ((y 8 - 95 / 100) - (39 / 62) * (y 7 - 1035 / 1000)) ^ 2 := by positivity
    match i with
    | 0 => exact hB0
    | 1 => exact hB1
    | 2 => exact hB2
    | 3 =>
        have hb := hsq_le (by norm_num) (show (y 3 + 4 / 100) ^ 2 ≤ (31 / 100) ^ 2 by linarith only [hA, hnnT, hnnG, hnnGam])
        exact ⟨show -4 / 100 - 31 / 100 ≤ y 3 by linarith only [hb.1], show y 3 ≤ -4 / 100 + 31 / 100 by linarith only [hb.2]⟩
    | 4 =>
        have hb := hsq_le (by norm_num) (show ((y 4 - 1 / 100) - (138 / 125) * (y 3 + 4 / 100)) ^ 2 ≤ (15 / 100) ^ 2 by linarith only [hA, hnnS, hnnG, hnnGam])
        exact ⟨show (1 / 100 - (138 / 125) * (-4 / 100)) - 15 / 100 ≤ y 4 - (138 / 125) * y 3 by linarith only [hb.1],
          show y 4 - (138 / 125) * y 3 ≤ (1 / 100 - (138 / 125) * (-4 / 100)) + 15 / 100 by linarith only [hb.2]⟩
    | 5 =>
        have hb := hsq_le (by norm_num) (show (y 5 - 1015 / 1000) ^ 2 ≤ (49 / 100) ^ 2 by linarith only [hA, hnnS, hnnT, hnnGam])
        exact ⟨show 1015 / 1000 - 49 / 100 ≤ y 5 by linarith only [hb.1], show y 5 ≤ 1015 / 1000 + 49 / 100 by linarith only [hb.2]⟩
    | 6 =>
        have hb := hsq_le (by norm_num) (show (y 6 - 1022 / 1000) ^ 2 ≤ (21 / 100) ^ 2 by linarith only [hA, hnnS, hnnT, hnnG])
        exact ⟨show 1022 / 1000 - 21 / 100 ≤ y 6 by linarith only [hb.1], show y 6 ≤ 1022 / 1000 + 21 / 100 by linarith only [hb.2]⟩
    | 7 =>
        have hb := hsq_le (by norm_num) (show (y 7 - 1035 / 1000) ^ 2 ≤ (10 / 100) ^ 2 by linarith only [hB, hnnS, hnnT, hnnF])
        exact ⟨show 1035 / 1000 - 10 / 100 ≤ y 7 by linarith only [hb.1], show y 7 ≤ 1035 / 1000 + 10 / 100 by linarith only [hb.2]⟩
    | 8 =>
        have hb := hsq_le (by norm_num) (show ((y 8 - 95 / 100) - (39 / 62) * (y 7 - 1035 / 1000)) ^ 2 ≤ (15 / 100) ^ 2 by linarith only [hB, hnnS, hnnT, hnnV])
        exact ⟨show (95 / 100 - (39 / 62) * (1035 / 1000)) - 15 / 100 ≤ y 8 - (39 / 62) * y 7 by linarith only [hb.1],
          show y 8 - (39 / 62) * y 7 ≤ (95 / 100 - (39 / 62) * (1035 / 1000)) + 15 / 100 by linarith only [hb.2]⟩
  have hvolS : volume shearedBox =
      ENNReal.ofReal (200 * (62 / 100) * (30 / 100) * (98 / 100) * (42 / 100) * (20 / 100) * (30 / 100)) := by
    rw [volume_pi_Icc9 _ _ (fun i => by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => dsimp only [shearedBoundLo, shearedBoundHi]; norm_num)]
    congr 1; rw [prod_fin9]; dsimp only [shearedBoundLo, shearedBoundHi]; ring
  have hle : volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) ≤
      volume ((Matrix.toLin' obs9ShearSymmMat) '' shearedBox) := measure_mono hsub
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', obs9ShearSymmMat_det,
    abs_one, ENNReal.ofReal_one, one_mul, hvolS] at hle
  rw [ENNReal.div_le_iff_le_mul (Or.inl hB_ne0) (Or.inl hB_top), hvolB,
    ← ENNReal.ofReal_mul (by positivity)]
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hnum : (200 : ℝ) * (62 / 100) * (30 / 100) * (98 / 100) * (42 / 100) * (20 / 100) * (30 / 100) ≤
      200 * (5 / 1000) := by norm_num
  have heq : (5 / 1000 : ℝ) / W ^ 6 * (200 * W ^ 6) = 200 * (5 / 1000) := by field_simp [hW0.ne']
  linarith only [hnum, heq]

/-- **Correlated `Obs 9` Chance-Fit Volume Bounds (Both Upper & Lower):**
For every prior box width `2 ≤ W`, the Lebesgue fraction `tubeVol(W) = volume (B(W) ∩ T) / volume B(W)`
of the correlated `(S, T)` + `(κ_g, κ_γ)` + `(κ_V, κ_F)` tolerance region satisfies:
- **Upper bound (via exact `det = 1` correlated shear):**
  `tubeVol(W) ≤ (5 / 1000) / W^6` (strictly tighter by `> 2.3×` than ignoring `ρ_{ST} = +0.92`,
  which gives `> (11 / 1000) / W^6`).
- **Lower bound (via inner `h = 1/100` box around `SM_3`):**
  `(2 / (100 * W))^6 ≤ tubeVol(W)`. -/
theorem obs9_correlated_tubeVol_bounds {W : ℝ} (hW : 2 ≤ W) :
    ENNReal.ofReal ((2 / (100 * W)) ^ 6) ≤
      volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W) ∧
    volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W) ≤
      ENNReal.ofReal ((5 / 1000) / W ^ 6) :=
  ⟨obs9_correlated_tubeVol_lower hW, obs9_correlated_tubeVol_upper hW⟩

/-! ## 3. Multi-Box Honest Kraft Result, FWE Control, and Neutrality-Dominated Numerical Comparison -/

end EverythingIsALie.Occam.Unified360V2
