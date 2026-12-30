/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.NeutrinoObs5LocalInverse
import EverythingIsALie.Predictivity.TwoZeroDESIClassification
import EverythingIsALie.Likelihood.CosmologyAndLabNeutrinoBounds
import EverythingIsALie.Likelihood.DataProvenanceAndLimits

/-!
# Output-Side Parameter Split and DESI DR2 Provenance Audit for Two-Zero Majorana Textures

Completes the neutrino two-zero Majorana Occam audit (`A₁`: `M_{ee} = M_{eμ} = 0`;
`A₂`: `M_{ee} = M_{eτ} = 0`) versus unconstrained 3-Majorana / Type-I seesaw:

1. **Unconstrained 3-Majorana Contrast (`unconstrained_majorana_obs8_and_obs5`):**
   On `Obs (5 + 3)` = `(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃ | δ_CP, Σm_ν, m_{ββ}²)`, unconstrained
   `A1PhysRegion` has `paramsOn = 8`, `predictionsOn = 0`, and nonzero Lebesgue volume.
2. **Exact Tested-vs-Future Parameter Split (`a1_a2_tested_vs_future_predictions`):**
   - On `Obs 5` alone: `A₁` and `A₂` have `paramsOn = 5`, `predictionsOn = 0`, nonzero volume.
   - On `Obs (5 + 3)`: `A₁` and `A₂` have `paramsOn = 5`, `testedPredictionsOn = 0`,
     `futurePredictionsOn = 3` (`δ_CP`, `Σm_ν`, `m_{ββ}² = 0`), `volume = 0`.
   - On `Obs (6 + 2)` (including weakly constrained `δ_CP`): `testedPredictionsOn = 1` and
     `futurePredictionsOn = 2`.
3. **DESI DR2 / DR1 / Planck 2018 Provenance (`.modelInferred`) & `A₂` Witness Contrast:**
   Tags ALL THREE cosmological mass-sum bounds — Planck 2018 (`< 0.120 eV`), DESI DR1
   (`< 0.072 eV`), and DESI DR2 (`< 0.0642 eV`, `arXiv:2503.14744`) — strictly as
   `.modelInferred` (`flat ΛCDM`). Explicitly scopes the `13` excluded / `2` viable (`{A₁, A₂}`)
   classification to **Normal Ordering under a model-inferred ΛCDM cosmological mass-sum limit**,
   separating the `3` classes excluded by oscillation data alone (`E₁, E₂, E₃` via generation
   decoupling) from the `10` classes (`B₁..B₄, C, D₁, D₂, F₁..F₃`) whose exclusion here uses
   Normal Ordering plus a `.modelInferred` ΛCDM mass-sum ceiling (oscillation-only exclusion of
   those `10` classes without cosmology is not proved here). Contrasts the older `0.0671 eV`
   `A₂` witness (`massA2` / `a2PhysWitnessDR1Only`, passing DESI DR1 `< 0.072 eV` yet failing
   DESI DR2 `< 0.0642 eV`) against the DR2-surviving `0.0640 eV` witnesses inside
   `A₁` `(0.0631, 0.0642) eV` and `A₂` `(0.0625, 0.0642) eV`.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Parameters EverythingIsALie.Predictivity
open EverythingIsALie.Likelihood

namespace EverythingIsALie.Occam.FlavorNeutrinoOccam
noncomputable section

/-! ## 1. Unconstrained 3-Majorana Seesaw Has `paramsOn = 8` on `Obs 8` -/

private def seesawEmbed8 (x : Fin 8 → ℝ) : Obs 9 :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, 0]

private def seesawWitness8 : Fin 8 → ℝ :=
  ![1, 2, 3, Real.pi / 4, Real.pi / 4, Real.pi / 4, 0, Real.pi / 2]

private lemma seesawEmbed8_contDiff : ContDiff ℝ 1 seesawEmbed8 := contDiff_pi.mpr fun i => by
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 0).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 1).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 2).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 3).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 4).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 5).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 6).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 7).contDiff
  · exact contDiff_const

private lemma seesawWitness8_mem : seesawEmbed8 seesawWitness8 ∈ A1PhysRegion := by
  have hpi := Real.pi_pos
  simp only [A1PhysRegion, seesawEmbed8, seesawWitness8, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; intro h
  have hsq := congrArg (· ^ 2) h; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [show ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) ^ 2 =
      (Real.sqrt 2 ^ 2) ^ 3 / 64 by ring,
    show ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) ^ 2 = (Real.sqrt 2 ^ 2) ^ 2 / 16 by ring]

/-- **Unconstrained 3-Majorana / Type-I Seesaw on `Obs (5 + 3)` and `Obs 5`:**
`paramsOn = 8`, `predictionsOn = 0`, nonzero volume in `ℝ⁸`, and `paramsOn = 5` on `Obs 5`. -/
theorem unconstrained_majorana_obs8_and_obs5 :
    (paramsOn obs9ToPhys8 A1PhysRegion = 8 ∧ predictionsOn obs9ToPhys8 A1PhysRegion = 0 ∧
      volume (obs9ToPhys8 '' A1PhysRegion) ≠ 0) ∧
    (paramsOn obs9ToMeasured5 A1PhysRegion = 5 ∧ predictionsOn obs9ToMeasured5 A1PhysRegion = 0 ∧
      volume (obs9ToMeasured5 '' A1PhysRegion) ≠ 0) := by
  set g : (Fin 8 → ℝ) → Obs 8 := obs9ToPhys8 ∘ seesawEmbed8
  have hg_cd : ContDiff ℝ 1 g := obs9ToPhys8_contDiff.comp seesawEmbed8_contDiff
  have hStrict : HasStrictFDerivAt g (fderiv ℝ g seesawWitness8) seesawWitness8 :=
    hg_cd.contDiffAt.hasStrictFDerivAt one_ne_zero
  set L := fderiv ℝ g seesawWitness8
  have hFDeriv : HasFDerivAt g L seesawWitness8 := hStrict.hasFDerivAt
  have hCoord : ∀ i : Fin 8, HasFDerivAt (fun x => g x i) ((ContinuousLinearMap.proj i).comp L)
      seesawWitness8 := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) i).hasFDerivAt.comp seesawWitness8 hFDeriv
  let p : Fin 8 → (Fin 8 → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  have h0 : (ContinuousLinearMap.proj (0 : Fin 8)).comp L = (4 : ℝ) • p 1 - (2 : ℝ) • p 0 :=
    (hCoord 0).unique ((((p 1).hasFDerivAt (x := seesawWitness8)).pow 2).sub
      (((p 0).hasFDerivAt (x := seesawWitness8)).pow 2) |>.congr_fderiv
        (by ext v; simp only [p, seesawWitness8, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
  have h1 : (ContinuousLinearMap.proj (1 : Fin 8)).comp L = (6 : ℝ) • p 2 - (2 : ℝ) • p 0 :=
    (hCoord 1).unique ((((p 2).hasFDerivAt (x := seesawWitness8)).pow 2).sub
      (((p 0).hasFDerivAt (x := seesawWitness8)).pow 2) |>.congr_fderiv
        (by ext v; simp only [p, seesawWitness8, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val]; ring))
  have h2 : (ContinuousLinearMap.proj (2 : Fin 8)).comp L = p 3 := (hCoord 2).unique (p 3).hasFDerivAt
  have h3 : (ContinuousLinearMap.proj (3 : Fin 8)).comp L = p 4 := (hCoord 3).unique (p 4).hasFDerivAt
  have h4 : (ContinuousLinearMap.proj (4 : Fin 8)).comp L = p 5 := (hCoord 4).unique (p 5).hasFDerivAt
  have h5 : (ContinuousLinearMap.proj (5 : Fin 8)).comp L = p 6 := (hCoord 5).unique (p 6).hasFDerivAt
  have h6 : (ContinuousLinearMap.proj (6 : Fin 8)).comp L = p 0 + p 1 + p 2 :=
    (hCoord 6).unique (((p 0).hasFDerivAt.add (p 1).hasFDerivAt).add (p 2).hasFDerivAt)
  have hdir7 : L (Pi.single 7 1) 7 = -(7 / 4 : ℝ) := by
    have hγ : HasDerivAt (fun t : ℝ => seesawWitness8 + t • Pi.single (7 : Fin 8) (1 : ℝ))
        (Pi.single 7 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single (7 : Fin 8) (1 : ℝ))).const_add
        seesawWitness8
    have hC7 : HasFDerivAt (fun x => g x 7) ((ContinuousLinearMap.proj 7).comp L)
        (seesawWitness8 + (0 : ℝ) • Pi.single (7 : Fin 8) (1 : ℝ)) := by simpa using hCoord 7
    have hd1 : HasDerivAt ((fun x => g x 7) ∘ fun t : ℝ => seesawWitness8 + t • Pi.single 7 1)
        (L (Pi.single 7 1) 7) 0 := hC7.comp_hasDerivAt (0 : ℝ) hγ
    have hfun : ((fun x => g x 7) ∘ fun t : ℝ => seesawWitness8 + t • Pi.single 7 1) =
        fun t => 53 / 16 + (7 / 4 : ℝ) * Real.cos (Real.pi / 2 + t) := by
      funext t
      change g (seesawWitness8 + t • Pi.single 7 1) 7 = _
      have hadd : seesawWitness8 + t • Pi.single (7 : Fin 8) (1 : ℝ) =
          ![1, 2, 3, Real.pi / 4, Real.pi / 4, Real.pi / 4, 0, Real.pi / 2 + t] := by
        funext i; fin_cases i <;> simp [seesawWitness8]
      have hsc := Real.cos_sq_add_sin_sq (Real.pi / 2 + t)
      have h2m : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hu1 : pmnsU1 (Real.pi / 4) (Real.pi / 4) ^ 2 = (1 / 4 : ℂ) := by
        simp only [pmnsU1, Real.cos_pi_div_four, sq]; apply Complex.ext <;> (simp; try nlinarith [h2m])
      have hu2 : pmnsU2 (Real.pi / 4) (Real.pi / 4) ^ 2 = (1 / 4 : ℂ) := by
        simp only [pmnsU2, Real.sin_pi_div_four, Real.cos_pi_div_four, sq]
        apply Complex.ext <;> (simp; try nlinarith [h2m])
      have hu3 : pmnsU3 (Real.pi / 4) 0 ^ 2 = (1 / 2 : ℂ) := by
        simp only [pmnsU3, Real.sin_pi_div_four, cis, neg_zero, Real.cos_zero, Real.sin_zero, sq]
        apply Complex.ext <;> (simp; try nlinarith [h2m])
      rw [hadd]
      change Complex.normSq (pmnsU1 (Real.pi / 4) (Real.pi / 4) ^ 2 * (1 : ℂ) +
        pmnsU2 (Real.pi / 4) (Real.pi / 4) ^ 2 * ((2 : ℂ) * cis (Real.pi / 2 + t)) +
        pmnsU3 (Real.pi / 4) 0 ^ 2 * ((3 : ℂ) * cis 0)) = _
      rw [hu1, hu2, hu3]
      have hz : (1 / 4 : ℂ) * 1 + (1 / 4 : ℂ) * ((2 : ℂ) * cis (Real.pi / 2 + t)) +
          (1 / 2 : ℂ) * ((3 : ℂ) * cis 0) =
          (((7 / 4 + (1 / 2) * Real.cos (Real.pi / 2 + t) : ℝ) : ℂ) +
            (((1 / 2) * Real.sin (Real.pi / 2 + t) : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [cis] <;> ring
      rw [hz, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      linear_combination (1 / 4) * hsc
    have hd2 : HasDerivAt (fun t : ℝ => 53 / 16 + (7 / 4 : ℝ) * Real.cos (Real.pi / 2 + t))
        (-(7 / 4 : ℝ)) 0 := by
      have hc1 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi / 2 + t)) (-1) 0 := by
        have h := (Real.hasDerivAt_cos (Real.pi / 2 + 0)).comp (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).const_add (Real.pi / 2))
        simpa [Function.comp_def, Real.sin_pi_div_two] using h
      simpa using (hc1.const_mul (7 / 4 : ℝ)).const_add (53 / 16 : ℝ)
    rw [hfun] at hd1; exact hd1.unique hd2
  have hInj : Function.Injective L := by
    intro u v huv; set w := u - v
    have hw : L w = 0 := by rw [map_sub, huv, sub_self]
    have hci : ∀ i : Fin 8, ((ContinuousLinearMap.proj i).comp L) w = 0 := fun i => by simp [hw]
    have hw0 := hci 0; rw [h0] at hw0; simp [p] at hw0
    have hw1 := hci 1; rw [h1] at hw1; simp [p] at hw1
    have hw2 := hci 2; rw [h2] at hw2; simp [p] at hw2
    have hw3 := hci 3; rw [h3] at hw3; simp [p] at hw3
    have hw4 := hci 4; rw [h4] at hw4; simp [p] at hw4
    have hw5 := hci 5; rw [h5] at hw5; simp [p] at hw5
    have hw6 := hci 6; rw [h6] at hw6; simp [p] at hw6
    have hv0 : w 0 = 0 := by linarith
    have hv1 : w 1 = 0 := by linarith
    have hv2 : w 2 = 0 := by linarith
    have hweq : w = w 7 • Pi.single 7 (1 : ℝ) := by
      funext i; fin_cases i <;> simp [hv0, hv1, hv2, hw2, hw3, hw4, hw5]
    have hw7 : w 7 = 0 := by
      have h7 := congrFun hw 7
      rw [hweq, map_smul, Pi.smul_apply, smul_eq_mul, hdir7, Pi.zero_apply] at h7; linarith
    funext i; apply sub_eq_zero.mp; change w i = 0; fin_cases i <;> assumption
  have hPre : seesawEmbed8 ⁻¹' A1PhysRegion ∈ 𝓝 seesawWitness8 :=
    (isOpen_a1PhysRegion.preimage (seesawEmbed8_contDiff.continuous)).mem_nhds seesawWitness8_mem
  have hRank := finrank_range_le_paramDim hStrict hPre
  rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_fin_fun] at hRank
  have hSub : g '' (seesawEmbed8 ⁻¹' A1PhysRegion) ⊆ obs9ToPhys8 '' A1PhysRegion := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨seesawEmbed8 x, hx, rfl⟩
  have hPar8 : paramsOn obs9ToPhys8 A1PhysRegion = 8 :=
    le_antisymm (paramDim_le _) (hRank.trans (paramDim_mono hSub))
  have hVol8 : volume (obs9ToPhys8 '' A1PhysRegion) ≠ 0 := by
    have hNhds := (hStrict.map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hInj))) ▸ image_mem_map hPre
    exact (Measure.measure_pos_of_mem_nhds volume (Filter.mem_of_superset hNhds hSub)).ne'
  have hNhds5 : obs9ToMeasured5 '' A1PhysRegion ∈ 𝓝 (obs9ToMeasured5 a1DR2PhysWitness) :=
    Filter.mem_of_superset a1_obs5_mem_nhds (Set.image_mono fun _ hy => hy.1)
  have hPar5 : paramsOn obs9ToMeasured5 A1PhysRegion = 5 := paramDim_eq_of_mem_nhds hNhds5
  exact ⟨⟨hPar8, by unfold predictionsOn; omega, hVol8⟩,
    ⟨hPar5, by unfold predictionsOn; omega, (Measure.measure_pos_of_mem_nhds volume hNhds5).ne'⟩⟩

/-! ## 2. Main Tested-vs-Future Parameter Split Theorem for `A₁` and `A₂` -/

private lemma twoZero_split_of_obs5 {S : Set (Obs 9)} (hDim5 : paramDim S = 5)
    {z₀ : Obs 5} (hNhds5 : obs9ToMeasured5 '' S ∈ 𝓝 z₀) :
    (paramsOn obs9ToMeasured5 S = 5 ∧ predictionsOn obs9ToMeasured5 S = 0 ∧
      volume (obs9ToMeasured5 '' S) ≠ 0) ∧
    (paramsOn obs9ToPhys8 S = 5 ∧ testedParamsOn 5 3 obs9ToPhys8 S = 5 ∧
      testedPredictionsOn 5 3 obs9ToPhys8 S = 0 ∧ futurePredictionsOn 5 3 obs9ToPhys8 S = 3 ∧
      predictionsOn obs9ToPhys8 S = 3 ∧ volume (obs9ToPhys8 '' S) = 0) ∧
    (paramsOn obs9ToPhys8SixTwo S = 5 ∧ testedParamsOn 6 2 obs9ToPhys8SixTwo S = 5 ∧
      testedPredictionsOn 6 2 obs9ToPhys8SixTwo S = 1 ∧
      futurePredictionsOn 6 2 obs9ToPhys8SixTwo S = 2 ∧
      predictionsOn obs9ToPhys8SixTwo S = 3) := by
  have hPar5 : paramsOn obs9ToMeasured5 S = 5 := paramDim_eq_of_mem_nhds hNhds5
  have hVol5 : volume (obs9ToMeasured5 '' S) ≠ 0 := (Measure.measure_pos_of_mem_nhds volume hNhds5).ne'
  have hUp8 : paramsOn obs9ToPhys8 S ≤ 5 := (paramDim_image_le S obs9ToPhys8_differentiable).trans_eq hDim5
  have hLow53 : 5 ≤ testedParamsOn 5 3 obs9ToPhys8 S := by
    unfold testedParamsOn; rw [testedProj_obs9ToPhys8]; exact hPar5.ge
  have hLe53 := testedParamsOn_le_paramsOn 5 3 obs9ToPhys8 S
  have hPar8 : paramsOn obs9ToPhys8 S = 5 := by omega
  have hTP53 : testedParamsOn 5 3 obs9ToPhys8 S = 5 := by omega
  have ⟨hTPred53, hFPred53⟩ := futurePredictionsOn_eq_of_exact hPar8 hTP53
  have hUp62 : paramsOn obs9ToPhys8SixTwo S ≤ 5 :=
    (paramDim_image_le S obs9ToPhys8SixTwo_differentiable).trans_eq hDim5
  have hLow62 : 5 ≤ testedParamsOn 6 2 obs9ToPhys8SixTwo S := by
    let π65 : Obs 6 → Obs 5 := fun u => ![u 0, u 1, u 2, u 3, u 4]
    have hπ65 : Differentiable ℝ π65 := differentiable_pi.mpr fun i => by
      fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) _).differentiable
    have hcomp : π65 '' ((testedProj 6 2 ∘ obs9ToPhys8SixTwo) '' S) = obs9ToMeasured5 '' S := by
      ext z; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by funext i; fin_cases i <;> rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨(testedProj 6 2 ∘ obs9ToPhys8SixTwo) y, ⟨y, hy, rfl⟩, by funext i; fin_cases i <;> rfl⟩
    unfold testedParamsOn paramsOn
    calc 5 = paramDim (obs9ToMeasured5 '' S) := hPar5.symm
      _ = paramDim (π65 '' ((testedProj 6 2 ∘ obs9ToPhys8SixTwo) '' S)) := by rw [hcomp]
      _ ≤ paramDim ((testedProj 6 2 ∘ obs9ToPhys8SixTwo) '' S) := paramDim_image_le _ hπ65
  have hLe62 := testedParamsOn_le_paramsOn 6 2 obs9ToPhys8SixTwo S
  have hPar62 : paramsOn obs9ToPhys8SixTwo S = 5 := by omega
  have hTP62 : testedParamsOn 6 2 obs9ToPhys8SixTwo S = 5 := by omega
  have ⟨hTPred62, hFPred62⟩ := futurePredictionsOn_eq_of_exact hPar62 hTP62
  exact ⟨⟨hPar5, by unfold predictionsOn; omega, hVol5⟩,
    ⟨hPar8, hTP53, hTPred53, by omega, by unfold predictionsOn; omega,
      volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩,
    ⟨hPar62, hTP62, hTPred62, by omega, by unfold predictionsOn; omega⟩⟩

/-- **Headline Output-Side Tested-vs-Future Theorem for Two-Zero Textures `A₁` and `A₂`:**
On `Obs 5` alone: `paramsOn = 5`, `predictionsOn = 0`. On `Obs (5 + 3)`: `paramsOn = 5`,
`testedPredictionsOn = 0`, `futurePredictionsOn = 3` (`δ_CP`, `Σm_ν`, `m_{ββ}² = 0`), contrasting
with unconstrained 3-Majorana / Type-I seesaw (`paramsOn = 8`, `predictionsOn = 0` on `Obs 8`,
`paramsOn = 9` on `Obs 9`). -/
theorem a1_a2_tested_vs_future_predictions :
    ((paramsOn obs9ToMeasured5 A1PhysicalLocus = 5 ∧ predictionsOn obs9ToMeasured5 A1PhysicalLocus = 0 ∧
        volume (obs9ToMeasured5 '' A1PhysicalLocus) ≠ 0) ∧
      (paramsOn obs9ToPhys8 A1PhysicalLocus = 5 ∧ testedParamsOn 5 3 obs9ToPhys8 A1PhysicalLocus = 5 ∧
        testedPredictionsOn 5 3 obs9ToPhys8 A1PhysicalLocus = 0 ∧
        futurePredictionsOn 5 3 obs9ToPhys8 A1PhysicalLocus = 3 ∧
        predictionsOn obs9ToPhys8 A1PhysicalLocus = 3 ∧ volume (obs9ToPhys8 '' A1PhysicalLocus) = 0) ∧
      (paramsOn obs9ToPhys8SixTwo A1PhysicalLocus = 5 ∧
        testedPredictionsOn 6 2 obs9ToPhys8SixTwo A1PhysicalLocus = 1 ∧
        futurePredictionsOn 6 2 obs9ToPhys8SixTwo A1PhysicalLocus = 2)) ∧
    ((paramsOn obs9ToMeasured5 A2PhysicalLocus = 5 ∧ predictionsOn obs9ToMeasured5 A2PhysicalLocus = 0 ∧
        volume (obs9ToMeasured5 '' A2PhysicalLocus) ≠ 0) ∧
      (paramsOn obs9ToPhys8 A2PhysicalLocus = 5 ∧ testedParamsOn 5 3 obs9ToPhys8 A2PhysicalLocus = 5 ∧
        testedPredictionsOn 5 3 obs9ToPhys8 A2PhysicalLocus = 0 ∧
        futurePredictionsOn 5 3 obs9ToPhys8 A2PhysicalLocus = 3 ∧
        predictionsOn obs9ToPhys8 A2PhysicalLocus = 3 ∧ volume (obs9ToPhys8 '' A2PhysicalLocus) = 0) ∧
      (paramsOn obs9ToPhys8SixTwo A2PhysicalLocus = 5 ∧
        testedPredictionsOn 6 2 obs9ToPhys8SixTwo A2PhysicalLocus = 1 ∧
        futurePredictionsOn 6 2 obs9ToPhys8SixTwo A2PhysicalLocus = 2)) ∧
    (paramsOn obs9ToPhys8 A1PhysRegion = 8 ∧ predictionsOn obs9ToPhys8 A1PhysRegion = 0 ∧
      volume (obs9ToPhys8 '' A1PhysRegion) ≠ 0 ∧
      paramsOn id A1PhysRegion = 9 ∧ predictionsOn id A1PhysRegion = 0) := by
  have hA1 := twoZero_split_of_obs5 a1_physical_locus_exact_params_and_volume.1 a1_obs5_mem_nhds
  have hA2 := twoZero_split_of_obs5 a2_physical_locus_exact_params_and_volume.2.2.1 a2_obs5_mem_nhds
  have hU := unconstrained_majorana_obs8_and_obs5
  have hU9 : paramsOn id A1PhysRegion = 9 := by
    unfold paramsOn; rw [Set.image_id]; exact unconstrained_majorana_and_sm_gauge_contrast.1.1
  exact ⟨⟨hA1.1, hA1.2.1, ⟨hA1.2.2.1, hA1.2.2.2.2.1, hA1.2.2.2.2.2.1⟩⟩,
    ⟨hA2.1, hA2.2.1, ⟨hA2.2.2.1, hA2.2.2.2.2.1, hA2.2.2.2.2.2.1⟩⟩,
    ⟨hU.1.1, hU.1.2.1, hU.1.2.2, hU9, by unfold predictionsOn; omega⟩⟩

/-! ## 3. Cosmological `.modelInferred` Provenance (Planck / DR1 / DR2) & `A₁`/`A₂` Contrast -/

/-- Planck 2018 + BAO neutrino mass-sum limit (`< 0.120 eV`), tagged `.modelInferred` (`flat ΛCDM`). -/
def planck2018LambdaCDMLimit : OneSidedLimit where
  label := "Planck 2018 + BAO neutrino mass-sum upper bound"
  tag := .sumNuMassEv
  dir := .upper
  bound := 120 / 1000
  confidenceLevel := "95% CL"
  provenance := .modelInferred "flat LCDM cosmological model"
    "Planck Collaboration VI, arXiv:1807.06209 (2018)"

/-- DESI DR1 + CMB neutrino mass-sum limit (`< 0.072 eV`), tagged `.modelInferred` (`flat ΛCDM`). -/
def desiDR1LambdaCDMLimit : OneSidedLimit where
  label := "DESI DR1 + CMB neutrino mass-sum upper bound"
  tag := .sumNuMassEv
  dir := .upper
  bound := 72 / 1000
  confidenceLevel := "95% CL"
  provenance := .modelInferred "flat LCDM cosmological model"
    "DESI Collaboration, arXiv:2404.03002 (2024)"

/-- Explicit DESI DR2 + CMB one-sided limit (`< 0.0642 eV`) tagged `.modelInferred` (`flat ΛCDM`). -/
def desiDR2LambdaCDMLimit : OneSidedLimit where
  label := "DESI DR2 + CMB neutrino mass-sum upper bound"
  tag := .sumNuMassEv
  dir := .upper
  bound := 642 / 10000
  confidenceLevel := "95% CL"
  provenance := .modelInferred "flat LCDM cosmological model"
    "DESI Collaboration, arXiv:2503.14744 (2025)"

/-- Older `A₂` witness (`Σm_ν ≈ 0.0671 eV`), transported from `a1PhysWitness` via `muTauSwapInv`:
passes DESI DR1 `< 0.072 eV` yet fails DESI DR2 `< 0.0642 eV`. -/
def a2PhysWitnessDR1Only : Obs 9 := muTauSwapInv a1PhysWitness

private lemma muTauSwapInv_mass_sum (y : Obs 9) :
    muTauSwapInv y 0 + muTauSwapInv y 1 + muTauSwapInv y 2 = y 0 + y 1 + y 2 := rfl

/-- **Cosmological Provenance, Normal-Ordering + ΛCDM 15-Texture Split, & `A₂` Witness Contrast:**
1. Tags ALL THREE cosmological mass-sum bounds (Planck 2018 `0.120 eV`, DESI DR1 `0.072 eV`,
   DESI DR2 `0.0642 eV`) strictly as `.modelInferred` (`flat ΛCDM`).
2. Explicitly scopes the `13` excluded / `2` viable (`{A₁, A₂}`) classification to **Normal
   Ordering under a `.modelInferred` ΛCDM cosmological mass-sum limit**, separating:
   - `3` classes (`E₁, E₂, E₃`) excluded by **oscillation data alone** (generation decoupling,
     no cosmology assumed),
   - `10` classes (`B₁..B₄, C, D₁, D₂, F₁..F₃`) excluded under **Normal Ordering + `.modelInferred`
     ΛCDM mass-sum bound** (oscillation-only exclusion of these `10` without cosmology is not
     proved here).
3. Contrasts the older `0.0671 eV` `A₂` witness (`massA2` / `a2PhysWitnessDR1Only`: passes DESI DR1,
   fails DESI DR2) against the DR2-surviving `0.0640 eV` witnesses inside `A₁` `(0.0631, 0.0642) eV`
   and `A₂` `(0.0625, 0.0642) eV` with `m_{ββ} = 0`. -/
theorem neutrino_twoZero_desi_dr2_provenance_and_witness_contrast :
    (planck2018LambdaCDMLimit.provenance.isModelInferred = true ∧
      desiDR1LambdaCDMLimit.provenance.isModelInferred = true ∧
      desiDR2LambdaCDMLimit.provenance.isModelInferred = true ∧
      desiDR2LambdaCDMLimit.provenance.isDirectReading = false ∧
      (desiDR2LambdaCDMLimit.bound : ℝ) = desiDR2MassSumBoundEv ∧
      desiDR2MassSumRecord.provenance = .modelInferred) ∧
    (Fintype.card TwoZeroClass = 15 ∧
      Fintype.card { c : TwoZeroClass // c = .E1 ∨ c = .E2 ∨ c = .E3 } = 3 ∧
      Fintype.card { c : TwoZeroClass // c ≠ .A1 ∧ c ≠ .A2 ∧ c ≠ .E1 ∧ c ≠ .E2 ∧ c ≠ .E3 } = 10 ∧
      Fintype.card { c : TwoZeroClass // c = .A1 ∨ c = .A2 } = 2 ∧
      Fintype.card { c : TwoZeroClass // c ≠ .A1 ∧ c ≠ .A2 } = 13 ∧
      (∀ c : TwoZeroClass, (c = .E1 ∨ c = .E2 ∨ c = .E3) →
        ∀ M U m1 m2 m3, SatisfiesTwoZero c M → ¬ MatchesNormalOrderingOscEnvelope M U m1 m2 m3) ∧
      (∀ c : TwoZeroClass,
        (∃ M U m1 m2 m3, SatisfiesTwoZero c M ∧ MatchesNuFIT60IC24DESI M U m1 m2 m3) ↔
          (c = .A1 ∨ c = .A2))) ∧
    (SatisfiesTwoZero .A2 massA2 ∧
      MatchesNuFIT60IC24DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 ∧
      desiDR2MassSumBoundEv <
        Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) ∧
      ¬ MatchesNuFIT60IC24DESIDR2 massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 ∧
      desiDR2MassSumBoundEv <
        a2PhysWitnessDR1Only 0 + a2PhysWitnessDR1Only 1 + a2PhysWitnessDR1Only 2 ∧
      ¬ ClearsNuFIT60IC24DESIDR2Phys a2PhysWitnessDR1Only) ∧
    (a1DR2PhysWitness ∈ A1PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness ∧
      (631 / 10000 : ℝ) < a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 ∧
      a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 < desiDR2MassSumBoundEv ∧
      ‖a1MEE a1DR2PhysWitness‖ = 0) ∧
    (a2DR2PhysWitness ∈ A2PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness ∧
      (625 / 10000 : ℝ) < a2DR2PhysWitness 0 + a2DR2PhysWitness 1 + a2DR2PhysWitness 2 ∧
      a2DR2PhysWitness 0 + a2DR2PhysWitness 1 + a2DR2PhysWitness 2 < desiDR2MassSumBoundEv ∧
      ‖a2MEE a2DR2PhysWitness‖ = 0) := by
  have hDR1 := a1_desi_dr2_surviving_witness_and_window_cut
  have hA1P := a1_desi_dr2_sliver_fraction
  have hA2P := a2_desi_dr2_sliver_fraction
  have hBoth := both_surviving_twoZero_sharp_windows_and_desi_dr2
  have hCounts := twoZeroClass_nufit60_desi_viability_counts
  have hM2 := massA2_clears_nufit60_ic24_and_desi
  have hSqueeze := a1_a2_desi_dr2_squeeze
  have hEOsc : ∀ c : TwoZeroClass, (c = .E1 ∨ c = .E2 ∨ c = .E3) →
      ∀ M U m1 m2 m3, SatisfiesTwoZero c M → ¬ MatchesNormalOrderingOscEnvelope M U m1 m2 m3 := by
    intro c hc M U m1 m2 m3 hSat hOsc
    have hE : c.isEClass = true := by rcases hc with rfl | rfl | rfl <;> rfl
    exact decouplesGeneration_not_matchesOscEnvelope (eClass_textures_decouple_generation c hE M hSat).1 hOsc
  have hOldGt : desiDR2MassSumBoundEv <
      a2PhysWitnessDR1Only 0 + a2PhysWitnessDR1Only 1 + a2PhysWitnessDR1Only 2 := by
    rw [show a2PhysWitnessDR1Only 0 + a2PhysWitnessDR1Only 1 + a2PhysWitnessDR1Only 2 =
      a1PhysWitness 0 + a1PhysWitness 1 + a1PhysWitness 2 from muTauSwapInv_mass_sum a1PhysWitness]
    exact hDR1.2.2.2.1.1
  have hOldFail : ¬ ClearsNuFIT60IC24DESIDR2Phys a2PhysWitnessDR1Only := fun h =>
    not_lt_of_ge (le_of_lt h.2.2.2.2.2.2) hOldGt
  have hM2Fail : ¬ MatchesNuFIT60IC24DESIDR2 massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 := fun h =>
    not_lt_of_ge (le_of_lt h.2.2.2.2.2.2.2.2.2) hSqueeze.2.2.1
  refine ⟨⟨rfl, rfl, rfl, rfl, by unfold desiDR2LambdaCDMLimit desiDR2MassSumBoundEv; norm_num, rfl⟩,
    ⟨hCounts.1, by decide, by decide, hCounts.2.1, hCounts.2.2, hEOsc, twoZeroClass_viable_nufit60_desi_iff⟩,
    ⟨hM2.1, hM2.2.2.2.2.2.2.2.1, hSqueeze.2.2.1, hM2Fail, hOldGt, hOldFail⟩,
    ⟨hA1P.2.2.1, hA1P.2.2.2.1, hA1P.2.2.2.2.1, hA1P.2.2.2.2.2,
      (hBoth.2.2.2.2.2.2 a1DR2PhysWitness (Or.inl hA1P.2.2.1) hA1P.2.2.2.1).2.2⟩,
    ⟨hA2P.2.2.1, hA2P.2.2.2.1, hA2P.2.2.2.2.1, hA2P.2.2.2.2.2,
      (a2_predicts_zero_mbb hA2P.2.2.1).2.1⟩⟩

end
end EverythingIsALie.Occam.FlavorNeutrinoOccam
