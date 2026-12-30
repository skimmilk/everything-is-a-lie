/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Likelihood.DataProvenanceAndLimits
import EverythingIsALie.Predictivity.CKMAndQuarkJacobianRank
import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.QuarkHermitianTextures

/-!
# Weinberg–GST Relation, 6-Zero Hermitian Fritzsch Texture, and PDG 2024 `|V_cb|` Exclusion

Completes the quark-texture parameter and falsification audit on
`Obs 10 = (m_u, m_c, m_t, m_d, m_s, m_b, |V_us|², |V_cb|², |V_ub|², J_CP)`:
1. **Weinberg–Gatto–Sartori–Tonin (GST) relation (`|V_us|² = m_d / m_s`) on `Obs 10`:**
   `paramsOn = 9`, `predictionsOn = 1`, `volume = 0`, with a PDG 2024 `M_Z`-scale witness
   giving `|V_us|² = m_d / m_s ∈ [0.0500, 0.0505]` (matching PDG `|V_us| = 0.2243 ± 0.0008`).
2. **6-Zero Hermitian Fritzsch texture (`D_u = D_d = 0`):**
   Imposing Hermiticity on top of the basis-removable NNI zeros reduces `paramsOn` from `10`
   to `8` (`predictionsOn = 2`, `volume = 0`), proved via the sign-definite `2 × 2` phase
   Jacobian `det = 4 a₀ b₀ (a₁ b₂ - a₂ b₁) < 0`.
3. **PDG 2024 `|V_cb|` Exclusion (`fritzsch6Zero_pdg2024_vcb_exclusion`):**
   Directly reuses `Predictivity.fritzsch_sixZero_falsified_by_pdg2024_vcb` to prove that for
   EVERY valid 6-zero Fritzsch quark mass point in `InPDG2024QuarkMassRatioBox` and ALL phases
   `(σ₁, σ₂)`, the heavy top quark forces `|V_cb| ≥ 0.055`, exceeding PDG 2024
   `|V_cb| = 0.0418 ± 0.0008` by `≥ 16.5σ` (`χ² ≥ 272.25 > chi2CritOfDof 2 .alpha3sigma = 11.83`).
-/

open Set MeasureTheory
open scoped Topology Matrix

namespace EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
noncomputable section

open EverythingIsALie.Parameters EverythingIsALie.Data EverythingIsALie.Likelihood
  EverythingIsALie.Predictivity

/-! ### 1. Weinberg–Gatto–Sartori–Tonin (GST) Relation on `Obs 10` (`paramsOn = 9`, `predictionsOn = 1`) -/

/-- Open domain for the Weinberg–GST quark relation `|V_us|² = m_d / m_s` on `Obs 10`:
`p = (m_u, m_c, m_t, m_d, m_s, m_b, |V_cb|², |V_ub|², J_CP)`. -/
def D_GST10 : Set (Fin 9 → ℝ) :=
  {p | 0 < p 0 ∧ p 0 < p 1 ∧ p 1 < p 2 ∧ 0 < p 3 ∧ p 3 < p 4 ∧ p 4 < p 5}

/-- Observable map `gstObs10Map : (Fin 9 → ℝ) → Obs 10` imposing `|V_us|² = m_d / m_s`. -/
def gstObs10Map (p : Fin 9 → ℝ) : Obs 10 :=
  ![p 0, p 1, p 2, p 3, p 4, p 5, p 3 / p 4, p 6, p 7, p 8]

/-- **Weinberg–GST Relation on `Obs 10` (`|V_us|² = m_d / m_s`):**
Reduces `10` quark parameters to `9` (`1` prediction, `volume = 0`), with a PDG 2024 `M_Z`-scale
witness giving `|V_us|² = m_d / m_s ∈ [0.0500, 0.0505]` (matching PDG `|V_us| = 0.2243 ± 0.0008`). -/
theorem gst_quark_obs10_params_one_prediction_and_pdg2024_witness :
    paramsOn gstObs10Map D_GST10 = 9 ∧
    predictionsOn gstObs10Map D_GST10 = 1 ∧
    volume (gstObs10Map '' D_GST10) = 0 ∧
    ∃ p ∈ D_GST10,
      InPDG2024QuarkMassRatioBox (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) ∧
      (500 / 10000 : ℝ) ≤ gstObs10Map p 6 ∧ gstObs10Map p 6 ≤ 505 / 10000 := by
  have hOpen : IsOpen D_GST10 :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter <|
    (isOpen_lt (continuous_apply 1) (continuous_apply 2)).inter <|
    (isOpen_lt continuous_const (continuous_apply 3)).inter <|
    (isOpen_lt (continuous_apply 3) (continuous_apply 4)).inter
      (isOpen_lt (continuous_apply 4) (continuous_apply 5))
  have hDiff : DifferentiableOn ℝ gstObs10Map D_GST10 := by
    intro p hp; apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_pi]; intro i
    have h4 : p 4 ≠ 0 := ne_of_gt (by linarith [hp.2.2.2.1, hp.2.2.2.2.1])
    fin_cases i
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
    · exact ((contDiffAt_proj 3 p).div (contDiffAt_proj 4 p) h4).differentiableAt one_ne_zero
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
  have hLe : paramDim (gstObs10Map '' D_GST10) ≤ 9 :=
    paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => D_GST10, fun _ => gstObs10Map,
      fun _ => hDiff, fun _ hy => Set.mem_iUnion.mpr ⟨(), hy⟩⟩
  let drop6 : Obs 10 →L[ℝ] Obs 9 :=
    ContinuousLinearMap.pi fun i : Fin 9 =>
      if hi : i.1 < 6 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨i.1, by omega⟩
      else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨i.1 + 1, by omega⟩
  have hInv : ∀ p, drop6 (gstObs10Map p) = p := fun p => by
    ext i; fin_cases i <;> rfl
  let pW : Fin 9 → ℝ :=
    ![127 / 100000, 619 / 1000, 1717 / 10, 267 / 100000, 5316 / 100000, 2855 / 1000,
      1747 / 1000000, 146 / 10000000, 312 / 10000000]
  have hpW : pW ∈ D_GST10 := by simp [D_GST10, pW]; norm_num
  have hImg : drop6 '' (gstObs10Map '' D_GST10) = D_GST10 := by
    ext y; simp [Set.image_image, hInv]
  have hGe : 9 ≤ paramDim (gstObs10Map '' D_GST10) := by
    have h1 := paramDim_image_le (gstObs10Map '' D_GST10) drop6.differentiable
    rw [hImg, paramDim_eq_of_mem_nhds (hOpen.mem_nhds hpW)] at h1; exact h1
  have hDim : paramDim (gstObs10Map '' D_GST10) = 9 := le_antisymm hLe hGe
  refine ⟨hDim, by simp [predictionsOn, paramsOn, hDim], volume_eq_zero_of_paramDim_lt (by omega),
    pW, hpW, ?_, ?_, ?_⟩
  · simpa [pW] using pdg2024_mz_quark_masses_in_box
  · simp [gstObs10Map, pW]; norm_num
  · simp [gstObs10Map, pW]; norm_num

/-! ### 2. 6-Zero Hermitian Fritzsch (`paramsOn = 8`, `predictionsOn = 2`) & PDG 2024 Exclusion -/

/-- Valid open domain for the 6-zero Hermitian Fritzsch texture (`D_u = D_d = 0`):
`p = (m_u, m_c, m_t, m_d, m_s, m_b, σ₁, σ₂)`. -/
def D_Fritzsch6Zero : Set (Fin 8 → ℝ) :=
  {p | IsValidHerm2ZeroSpec (p 0) (p 1) (p 2) (p 2 - p 1 + p 0) ∧
       IsValidHerm2ZeroSpec (p 3) (p 4) (p 5) (p 5 - p 4 + p 3)}

/-- Observable map `fritzsch6ZeroObs10Map : (Fin 8 → ℝ) → Obs 10` for the 6-zero Fritzsch texture. -/
def fritzsch6ZeroObs10Map (p : Fin 8 → ℝ) : Obs 10 :=
  let Ou := herm2ZeroOrth (p 0) (p 1) (p 2) (p 2 - p 1 + p 0)
  let Od := herm2ZeroOrth (p 3) (p 4) (p 5) (p 5 - p 4 + p 3)
  ![p 0, p 1, p 2, p 3, p 4, p 5,
    ckmModSq Ou Od (p 6) (p 7) 0 1, ckmModSq Ou Od (p 6) (p 7) 1 2,
    ckmModSq Ou Od (p 6) (p 7) 0 2, ckmJCP Ou Od (p 6) (p 7)]

private lemma hasFDerivAt_comp_proj2 {f : ℝ → ℝ} {d : ℝ} {x₀ : Fin 2 → ℝ} (k : Fin 2)
    (hf : HasDerivAt f d (x₀ k)) :
    HasFDerivAt (fun x : Fin 2 → ℝ => f (x k))
      (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k) x₀ := by
  refine (hf.hasFDerivAt.comp x₀ (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 => ℝ) k).hasFDerivAt).congr_fderiv ?_
  ext v; simp [mul_comm]

/-- **6-Zero Hermitian Fritzsch Quark Texture (`Obs 10`):**
Imposing Hermiticity on top of NNI drops parameters from `10` to `8` (`2` genuine predictions,
Lebesgue-null outcome set `volume = 0`). -/
theorem fritzsch6Zero_quark_obs10_params_and_two_predictions :
    paramsOn fritzsch6ZeroObs10Map D_Fritzsch6Zero = 8 ∧
    predictionsOn fritzsch6ZeroObs10Map D_Fritzsch6Zero = 2 ∧
    volume (fritzsch6ZeroObs10Map '' D_Fritzsch6Zero) = 0 := by
  have hOpen : IsOpen D_Fritzsch6Zero :=
    (isOpen_validFritzschSpec 0 1 2).inter (isOpen_validFritzschSpec 3 4 5)
  let p₀ : Fin 8 → ℝ := ![1, 2, 4, 1, 3, 5, Real.pi / 2, 0]
  have hp₀ : p₀ ∈ D_Fritzsch6Zero := by
    simp [D_Fritzsch6Zero, IsValidHerm2ZeroSpec, p₀]; norm_num
  have hSmooth : ContDiffOn ℝ 1 fritzsch6ZeroObs10Map D_Fritzsch6Zero := by
    intro p hp; apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_pi]; intro idx
    have hOu : ∀ i j, ContDiffAt ℝ 1
        (fun q : Fin 8 → ℝ => herm2ZeroOrth (q 0) (q 1) (q 2) (q 2 - q 1 + q 0) i j) p := fun i j =>
      contDiffAt_herm2ZeroOrth_comp hp.1 (contDiffAt_proj 0 p) (contDiffAt_proj 1 p)
        (contDiffAt_proj 2 p) (((contDiffAt_proj 2 p).sub (contDiffAt_proj 1 p)).add (contDiffAt_proj 0 p)) i j
    have hOd : ∀ i j, ContDiffAt ℝ 1
        (fun q : Fin 8 → ℝ => herm2ZeroOrth (q 3) (q 4) (q 5) (q 5 - q 4 + q 3) i j) p := fun i j =>
      contDiffAt_herm2ZeroOrth_comp hp.2 (contDiffAt_proj 3 p) (contDiffAt_proj 4 p)
        (contDiffAt_proj 5 p) (((contDiffAt_proj 5 p).sub (contDiffAt_proj 4 p)).add (contDiffAt_proj 3 p)) i j
    have hCKM := contDiffAt_ckmModSq_and_J hOu hOd (contDiffAt_proj 6 p) (contDiffAt_proj 7 p)
    fin_cases idx <;> first | exact contDiffAt_proj _ p | exact hCKM.1 _ _ | exact hCKM.2
  have hMass : ∀ p ∈ D_Fritzsch6Zero, ∀ i : Fin 6, fritzsch6ZeroObs10Map p ⟨i.1, by omega⟩ = p ⟨i.1, by omega⟩ := by
    intro p _ i; fin_cases i <;> rfl
  let Ou0 := herm2ZeroOrth 1 2 4 3
  let Od0 := herm2ZeroOrth 1 3 5 3
  let a0 := Ou0 0 0 * Od0 0 1; let a1 := Ou0 1 0 * Od0 1 1; let a2 := Ou0 2 0 * Od0 2 1
  let b0 := Ou0 0 1 * Od0 0 2; let b1 := Ou0 1 1 * Od0 1 2; let b2 := Ou0 2 1 * Od0 2 2
  let J6 : Matrix (Fin 2) (Fin 2) ℝ := !![-2 * a0 * (a1 + a2), 2 * a0 * a1; -2 * b0 * (b1 + b2), 2 * b0 * b1]
  have hDetNeg : J6.det < 0 := by
    have hdet : J6.det = 4 * a0 * b0 * (a1 * b2 - a2 * b1) := by
      rw [Matrix.det_fin_two]; simp [J6]; ring
    rw [hdet]
    have ha0 : a0 < 0 := by
      dsimp only [a0, Ou0, Od0, herm2ZeroOrth]
      exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have ha1 : 0 < a1 := by
      dsimp only [a1, Ou0, Od0, herm2ZeroOrth]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    have ha2 : 0 < a2 := by
      dsimp only [a2, Ou0, Od0, herm2ZeroOrth]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)))
        (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have hb0 : b0 < 0 := by
      dsimp only [b0, Ou0, Od0, herm2ZeroOrth]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) (Real.sqrt_pos.mpr (by norm_num))
    have hb1 : 0 < b1 := by
      dsimp only [b1, Ou0, Od0, herm2ZeroOrth]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    have hb2 : b2 < 0 := by
      dsimp only [b2, Ou0, Od0, herm2ZeroOrth]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) (Real.sqrt_pos.mpr (by norm_num))
    have hab : 0 < 4 * a0 * b0 := by nlinarith
    have hdiff : a1 * b2 - a2 * b1 < 0 := by nlinarith
    nlinarith
  have hSlice : HasFDerivAt
      (fun x : Fin 2 → ℝ => fun j : Fin 2 => fritzsch6ZeroObs10Map (updateTail p₀ x) ⟨6 + j.1, by omega⟩)
      (Matrix.mulVecLin J6).toContinuousLinearMap
      (fun j : Fin 2 => p₀ ⟨6 + j.1, by omega⟩) := by
    have hx0 : (fun j : Fin 2 => p₀ ⟨6 + j.1, by omega⟩) = ![Real.pi / 2, 0] := by
      ext j; fin_cases j <;> rfl
    rw [hx0]; refine hasFDerivAt_matrix fun j => ?_
    let x₀ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
    have hPhase : ∀ r c : Fin 3,
        HasFDerivAt (fun x : Fin 2 → ℝ => ckmModSq Ou0 Od0 (x 0) (x 1) r c)
          ((-2 * (Ou0 0 r * Od0 0 c) * (Ou0 1 r * Od0 1 c + Ou0 2 r * Od0 2 c)) • pr 0 +
           (2 * (Ou0 0 r * Od0 0 c) * (Ou0 1 r * Od0 1 c)) • pr 1) x₀ := by
      intro r c
      have hcos0 : HasFDerivAt (fun x : Fin 2 → ℝ => Real.cos (x 0)) ((-1 : ℝ) • pr 0) x₀ := by
        simpa [Real.sin_pi_div_two] using hasFDerivAt_comp_proj2 (x₀ := x₀) 0 (Real.hasDerivAt_cos (Real.pi / 2))
      have hsin0 : HasFDerivAt (fun x : Fin 2 → ℝ => Real.sin (x 0)) ((0 : ℝ) • pr 0) x₀ := by
        simpa [Real.cos_pi_div_two] using hasFDerivAt_comp_proj2 (x₀ := x₀) 0 (Real.hasDerivAt_sin (Real.pi / 2))
      have hcos1 : HasFDerivAt (fun x : Fin 2 → ℝ => Real.cos (x 1)) ((0 : ℝ) • pr 1) x₀ := by
        simpa [Real.sin_zero] using hasFDerivAt_comp_proj2 (x₀ := x₀) 1 (Real.hasDerivAt_cos (0 : ℝ))
      have hsin1 : HasFDerivAt (fun x : Fin 2 → ℝ => Real.sin (x 1)) ((1 : ℝ) • pr 1) x₀ := by
        simpa [Real.cos_zero] using hasFDerivAt_comp_proj2 (x₀ := x₀) 1 (Real.hasDerivAt_sin (0 : ℝ))
      have hRe := ((hcos0.const_mul (Ou0 0 r * Od0 0 c)).add
        (hcos1.const_mul (Ou0 1 r * Od0 1 c))).add (hasFDerivAt_const (Ou0 2 r * Od0 2 c) x₀)
      have hIm := (hsin0.const_mul (Ou0 0 r * Od0 0 c)).add (hsin1.const_mul (Ou0 1 r * Od0 1 c))
      refine ((hRe.pow 2).add (hIm.pow 2)).congr_fderiv ?_
      ext v; simp [pr, x₀, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]; ring
    have h421 : (4 : ℝ) - 2 + 1 = 3 := by norm_num
    have h531 : (5 : ℝ) - 3 + 1 = 3 := by norm_num
    fin_cases j
    · have hEqF : (fun x : Fin 2 → ℝ => fritzsch6ZeroObs10Map (updateTail p₀ x) ⟨6 + 0, by omega⟩) =
          (fun x => ckmModSq Ou0 Od0 (x 0) (x 1) 0 1) := by
        funext x; simp [fritzsch6ZeroObs10Map, updateTail, p₀, Ou0, Od0, h421, h531]
      rw [hEqF]; refine (hPhase 0 1).congr_fderiv ?_; ext v
      simp [pr, J6, dotProduct, Fin.sum_univ_two, a0, a1, a2]
    · have hEqF : (fun x : Fin 2 → ℝ => fritzsch6ZeroObs10Map (updateTail p₀ x) ⟨6 + 1, by omega⟩) =
          (fun x => ckmModSq Ou0 Od0 (x 0) (x 1) 1 2) := by
        funext x; simp [fritzsch6ZeroObs10Map, updateTail, p₀, Ou0, Od0, h421, h531]
      rw [hEqF]; refine (hPhase 1 2).congr_fderiv ?_; ext v
      simp [pr, J6, dotProduct, Fin.sum_univ_two, b0, b1, b2]
  have hRes := obs10_params_of_triangular_slice (r := 2) (by omega) fritzsch6ZeroObs10Map D_Fritzsch6Zero
    hOpen p₀ hp₀ hSmooth hMass J6 hDetNeg.ne hSlice
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1 (by omega)⟩

private lemma fritzsch6ZeroObs10Map_7 (p : Fin 8 → ℝ) :
    fritzsch6ZeroObs10Map p 7 =
      ckmModSq (herm2ZeroOrth (p 0) (p 1) (p 2) (p 2 - p 1 + p 0))
        (herm2ZeroOrth (p 3) (p 4) (p 5) (p 5 - p 4 + p 3)) (p 6) (p 7) 1 2 := rfl

/-- **PDG 2024 `|V_cb|` Exclusion of the 6-Zero Hermitian Fritzsch Texture (`> 16σ`, `χ² > 272`):**
Directly connects `fritzsch6ZeroObs10Map` and `hermCKMMatrix` to
`Predictivity.fritzsch_sixZero_falsified_by_pdg2024_vcb`: for EVERY parameter vector in
`InPDG2024QuarkMassRatioBox` and ALL phases `(σ₁, σ₂)`, the heavy top quark forces
`|V_cb| ≥ 0.055`, exceeding PDG 2024 `|V_cb| = 0.0418 ± 0.0008` by `≥ 16.5σ` (`χ² ≥ 272.25`),
far above `chi2CritOfDof 2 .alpha3sigma = 11.83`. Includes a non-vacuity witness inside
`D_Fritzsch6Zero` and `InPDG2024QuarkMassRatioBox`. -/
theorem fritzsch6Zero_pdg2024_vcb_exclusion :
    (∀ p : Fin 8 → ℝ,
      InPDG2024QuarkMassRatioBox (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) →
      let Ou := herm2ZeroOrth (p 0) (p 1) (p 2) (p 2 - p 1 + p 0)
      let Od := herm2ZeroOrth (p 3) (p 4) (p 5) (p 5 - p 4 + p 3)
      let Vcb := hermCKMMatrix Ou Od (p 6) (p 7) 1 2
      (55 / 1000 : ℝ) ≤ ‖Vcb‖ ∧
      (55 / 1000 : ℝ) ^ 2 ≤ fritzsch6ZeroObs10Map p 7 ∧
      (33 / 2 : ℝ) ≤ (‖Vcb‖ - 418 / 10000) / (8 / 10000) ∧
      (chi2CritOfDof 2 .alpha3sigma : ℝ) < ((‖Vcb‖ - 418 / 10000) / (8 / 10000)) ^ 2) ∧
    (∃ p ∈ D_Fritzsch6Zero, InPDG2024QuarkMassRatioBox (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)) := by
  constructor
  · intro p hBox
    rcases hBox with ⟨hmu, hmuc, hmct, hmd, hmds, hmsb, h1, h2, h3, h4, h5, h6, h7⟩
    have hBox' : InPDG2024QuarkMassRatioBox (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) :=
      ⟨hmu, hmuc, hmct, hmd, hmds, hmsb, h1, h2, h3, h4, h5, h6, h7⟩
    have hmc : 0 < p 1 := by linarith
    have hmt : 0 < p 2 := by linarith
    have hms : 0 < p 4 := by linarith
    have hmb : 0 < p 5 := by linarith
    have hSpecU : IsValidHerm2ZeroSpec (p 0) (p 1) (p 2) (p 2 - p 1 + p 0) :=
      ⟨hmu, hmuc, hmct, by linarith, by linarith⟩
    have hSpecD : IsValidHerm2ZeroSpec (p 3) (p 4) (p 5) (p 5 - p 4 + p 3) :=
      ⟨hmd, hmds, hmsb, by linarith, by linarith⟩
    set Cu := p 2 - p 1 + p 0; set Cd := p 5 - p 4 + p 3
    set Au := herm2ZeroA (p 0) (p 1) (p 2) Cu; set Bu := herm2ZeroB (p 0) (p 1) (p 2) Cu
    set Ad := herm2ZeroA (p 3) (p 4) (p 5) Cd; set Bd := herm2ZeroB (p 3) (p 4) (p 5) Cd
    set Ou := herm2ZeroOrth (p 0) (p 1) (p 2) Cu; set Od := herm2ZeroOrth (p 3) (p 4) (p 5) Cd
    have hCu : 0 < Cu := by linarith
    have hCd : 0 < Cd := by linarith
    have hBu1 : 0 < p 2 - Cu := by linarith
    have hBu2 : 0 < Cu + p 1 := by linarith
    have hBu3 : 0 < Cu - p 0 := by linarith
    have hBd1 : 0 < p 5 - Cd := by linarith
    have hBd2 : 0 < Cd + p 4 := by linarith
    have hBd3 : 0 < Cd - p 3 := by linarith
    have hAu : 0 < Au := Real.sqrt_pos.mpr (by positivity)
    have hBu : 0 < Bu := Real.sqrt_pos.mpr (by positivity)
    have hAd : 0 < Ad := Real.sqrt_pos.mpr (by positivity)
    have hBd : 0 < Bd := Real.sqrt_pos.mpr (by positivity)
    have hDu0 : herm2ZeroD (p 0) (p 1) (p 2) Cu = 0 := by simp [herm2ZeroD, Cu]
    have hDd0 : herm2ZeroD (p 3) (p 4) (p 5) Cd = 0 := by simp [herm2ZeroD, Cd]
    have hAuSq : Au ^ 2 = p 0 * p 1 * p 2 / Cu := Real.sq_sqrt (by positivity)
    have hBuSq : Bu ^ 2 = (p 2 - Cu) * (Cu + p 1) * (Cu - p 0) / Cu := Real.sq_sqrt (by positivity)
    have hAdSq : Ad ^ 2 = p 3 * p 4 * p 5 / Cd := Real.sq_sqrt (by positivity)
    have hBdSq : Bd ^ 2 = (p 5 - Cd) * (Cd + p 4) * (Cd - p 3) / Cd := Real.sq_sqrt (by positivity)
    have hCharU : ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Au Bu Cu).det =
        (x - p 0) * (x + p 1) * (x - p 2) := fun x => by
      rw [fritzsch_matrix_eigen_identities.1, hAuSq, hBuSq]; field_simp [hCu.ne']; simp only [Cu]; ring
    have hCharD : ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Ad Bd Cd).det =
        (x - p 3) * (x + p 4) * (x - p 5) := fun x => by
      rw [fritzsch_matrix_eigen_identities.1, hAdSq, hBdSq]; field_simp [hCd.ne']; simp only [Cd]; ring
    have hDiagU := herm2ZeroOrth_diag hSpecU; rw [hDu0] at hDiagU
    have hDiagD := herm2ZeroOrth_diag hSpecD; rw [hDd0] at hDiagD
    have huEig : fritzschMatrix Au Bu Cu *ᵥ (fun k => Ou k 1) = (-p 1) • (fun k => Ou k 1) := by
      ext i
      have hE := congrArg (fun M => M i 1) hDiagU
      simpa [fritzschMatrix, herm2ZeroMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, mul_comm] using hE
    have hdEig : fritzschMatrix Ad Bd Cd *ᵥ (fun k => Od k 2) = (p 5) • (fun k => Od k 2) := by
      ext i
      have hE := congrArg (fun M => M i 2) hDiagD
      simpa [fritzschMatrix, herm2ZeroMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, mul_comm] using hE
    have huNorm : Ou 0 1 ^ 2 + Ou 1 1 ^ 2 + Ou 2 1 ^ 2 = 1 := by
      have hO := congrArg (fun M => M 1 1) (herm2ZeroOrth_orth hSpecU)
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hO
    have hdNorm : Od 0 2 ^ 2 + Od 1 2 ^ 2 + Od 2 2 ^ 2 = 1 := by
      have hO := congrArg (fun M => M 2 2) (herm2ZeroOrth_orth hSpecD)
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hO
    have hz0 : ‖Complex.exp (Complex.I * (p 6 : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hz1 : ‖Complex.exp (Complex.I * (p 7 : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hVcbFals := fritzsch_sixZero_falsified_by_pdg2024_vcb Au Bu Cu Ad Bd Cd
      (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) hAu hBu hCu hAd hBd hCd hBox' hCharU hCharD
      (fun k => Ou k 1) (fun k => Od k 2) huEig huNorm hdEig hdNorm
      (Complex.exp (Complex.I * p 6)) (Complex.exp (Complex.I * p 7)) 1 hz0 hz1 (by simp)
    have hVcbEq : hermCKMMatrix Ou Od (p 6) (p 7) 1 2 =
        (Ou 0 1 : ℂ) * Complex.exp (Complex.I * p 6) * (Od 0 2 : ℂ) +
        (Ou 1 1 : ℂ) * Complex.exp (Complex.I * p 7) * (Od 1 2 : ℂ) +
        (Ou 2 1 : ℂ) * 1 * (Od 2 2 : ℂ) := by
      simp [hermCKMMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    have hNormLo : (55 / 1000 : ℝ) ≤ ‖hermCKMMatrix Ou Od (p 6) (p 7) 1 2‖ := by
      rw [hVcbEq]; exact hVcbFals.1
    have hSqLo : (55 / 1000 : ℝ) ^ 2 ≤ fritzsch6ZeroObs10Map p 7 := by
      rw [fritzsch6ZeroObs10Map_7]
      have hModEq : ckmModSq Ou Od (p 6) (p 7) 1 2 = ‖hermCKMMatrix Ou Od (p 6) (p 7) 1 2‖ ^ 2 := by
        rw [← ((ckmEntry_eq_re_im Ou Od (p 6) (p 7)).1 1 2).2.2, Complex.normSq_eq_norm_sq]
      rw [show herm2ZeroOrth (p 0) (p 1) (p 2) (p 2 - p 1 + p 0) = Ou from rfl,
          show herm2ZeroOrth (p 3) (p 4) (p 5) (p 5 - p 4 + p 3) = Od from rfl, hModEq]
      nlinarith only [hNormLo]
    have hPull : (33 / 2 : ℝ) ≤ (‖hermCKMMatrix Ou Od (p 6) (p 7) 1 2‖ - 418 / 10000) / (8 / 10000) := by
      linarith only [hNormLo]
    refine ⟨hNormLo, hSqLo, hPull, ?_⟩
    have hCrit : (chi2CritOfDof 2 .alpha3sigma : ℝ) = 1183 / 100 := by norm_num [chi2CritOfDof]
    rw [hCrit]; nlinarith only [hPull]
  · refine ⟨![127 / 100000, 619 / 1000, 1717 / 10, 267 / 100000, 5316 / 100000, 2855 / 1000,
      Real.pi / 2, 0], ?_, ?_⟩
    · simp [D_Fritzsch6Zero, IsValidHerm2ZeroSpec]; norm_num
    · simpa using pdg2024_mz_quark_masses_in_box

end
end EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
