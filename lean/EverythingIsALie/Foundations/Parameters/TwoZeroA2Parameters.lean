/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.A1SharpMassBound

/-!
# Output-Side Parameter Dimension for the Two-Zero `A₂` Neutrino Texture

Proves the exact output-side parameter count, prediction count, and zero Lebesgue volume for the
second surviving Frampton–Glashow–Marfatia two-zero Majorana texture `A₂` (`M_{ee} = M_{eτ} = 0`)
on `Obs 9` = `(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁)`:

1. **Exact `μ ↔ τ` Diffeomorphism on `Obs 9` (`muTauSwap`, `muTauSwapInv`):**
   The global affine diffeomorphism `θ₂₃ ↦ π / 2 - θ₂₃`, `δ ↦ δ + π` (fixing all masses, `θ₁₂`,
   `θ₁₃`, `α₂₁`, and `α₃₁`) leaves `M_{ee}` invariant (`a1MEE (muTauSwap y) = a2MEE y`) and maps
   `M_{eμ}` onto `-M_{eτ}` (`a1MEMu (muTauSwap y) = -a2METau y`), giving an exact bijection
   `A2PhysicalLocus = muTauSwapInv '' A1PhysicalLocus` on the open regularity domain `A2PhysRegion`
   (which excludes `m_i = 0`, `θ_{ij} ∈ {0, π/2}`, and the `A₂` regularity boundary
   `cos θ₁₂ sin θ₂₃ sin θ₁₃ = sin θ₁₂ cos θ₂₃`, where `|U_{μ1}| = 0` at `δ = π`).
2. **Genuine Output-Side Parameter Count (`a2_physical_locus_exact_params_and_volume`):**
   By observable-coordinate invariance (`paramDim_image_eq_of_inverse`) from `A₁`,
   `paramsOn id A2PhysicalLocus = 5`, `predictionsOn id A2PhysicalLocus = 4`, and
   `volume A2PhysicalLocus = 0`.
3. **Data-Compatible `A₂` Witness & Contrast:**
   `a2DR2PhysWitness := muTauSwapInv a1DR2PhysWitness` lies on `A2PhysicalLocus` and clears both
   the NuFIT 6.0 IC24 + DESI DR1 box (`Σm_ν < 0.072 eV`) and the tighter DESI DR2 + CMB ΛCDM box
   (`Σm_ν < 0.0642 eV`, with `sin²θ₂₃ = (360 / 481)² ≈ 0.5602 ∈ [0.435, 0.585]`). By contrast,
   the unconstrained open region `A2PhysRegion` has `paramsOn id = 9`, `predictionsOn id = 0`, and
   nonzero volume.
4. **Sharp Physical Predictions of `A₂` (`a2_predicts_zero_mbb`, `a2_exact_m1_sq_identity`):**
   Every `y ∈ A2PhysicalLocus` satisfies `m_{ββ} = |M_{ee}| = 0` and the exact phase-free `m₁²`
   identity obtained from `a1_exact_m1_sq_identity` by swapping `sin θ₂₃ ↔ cos θ₂₃`.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
namespace EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 1. PMNS `τ`-Row Entries and the `A₂` Physical Locus on `Obs 9` -/

/-- Standard PDG PMNS `τ`-row entries `(U_{τ1}, U_{τ2}, U_{τ3})`. -/
def pmnsW1 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) : ℂ :=
  ((Real.sin θ₁₂ * Real.sin θ₂₃ : ℝ) : ℂ) -
  ((Real.cos θ₁₂ * Real.cos θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis δ

def pmnsW2 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) : ℂ :=
  -((Real.cos θ₁₂ * Real.sin θ₂₃ : ℝ) : ℂ) -
  ((Real.sin θ₁₂ * Real.cos θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis δ

def pmnsW3 (θ₂₃ θ₁₃ : ℝ) : ℂ := ((Real.cos θ₂₃ * Real.cos θ₁₃ : ℝ) : ℂ)

/-- Consistency check: `(pmnsW1, pmnsW2, pmnsW3)` agrees entrywise with row 2 (`τ` row) of
`Gauge.Predictivity.stdPMNS`. -/
theorem pmnsW_eq_stdPMNS_row2 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) :
    let U := Gauge.Predictivity.stdPMNS (Real.cos θ₁₂) (Real.sin θ₁₂) (Real.cos θ₂₃) (Real.sin θ₂₃)
      (Real.cos θ₁₃) (Real.sin θ₁₃) (Real.cos δ) (Real.sin δ)
    pmnsW1 θ₁₂ θ₂₃ θ₁₃ δ = U 2 0 ∧
    pmnsW2 θ₁₂ θ₂₃ θ₁₃ δ = U 2 1 ∧
    pmnsW3 θ₂₃ θ₁₃ = U 2 2 := by
  dsimp only
  rw [Gauge.Predictivity.stdPMNS_explicit]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pmnsW1, pmnsW2, pmnsW3, cis, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> push_cast <;> ring

/-- Open physical interior for two-zero texture `A₂` on `Obs 9`, excluding all regularity
boundaries (`m_i = 0`, `θ_{ij} ∈ {0, π/2}`, and `cos θ₁₂ sin θ₂₃ sin θ₁₃ = sin θ₁₂ cos θ₂₃`,
where `|U_{μ1}| = 0` at `δ = π`). -/
def A2PhysRegion : Set (Obs 9) :=
  {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ 0 < y 3 ∧ y 3 < Real.pi / 2 ∧
    0 < y 4 ∧ y 4 < Real.pi / 2 ∧ 0 < y 5 ∧ y 5 < Real.pi / 2 ∧
    Real.cos (y 3) * Real.sin (y 4) * Real.sin (y 5) ≠ Real.sin (y 3) * Real.cos (y 4)}

/-- Majorana `(e, e)` mass-matrix entry `M_{ee}` on `Obs 9`. -/
def a2MEE (y : Obs 9) : ℂ := a1MEE y

/-- Majorana `(e, τ)` mass-matrix entry `M_{eτ}` on `Obs 9`. -/
def a2METau (y : Obs 9) : ℂ :=
  pmnsU1 (y 3) (y 5) * pmnsW1 (y 3) (y 4) (y 5) (y 6) * (y 0 : ℂ) +
  pmnsU2 (y 3) (y 5) * pmnsW2 (y 3) (y 4) (y 5) (y 6) * ((y 1 : ℂ) * cis (y 7)) +
  pmnsU3 (y 5) (y 6) * pmnsW3 (y 4) (y 5) * ((y 2 : ℂ) * cis (y 8))

/-- Real-and-imaginary constraint map `(Re M_{ee}, Im M_{ee}, Re M_{eτ}, Im M_{eτ})` for `A₂`. -/
def a2ConstraintMap (y : Obs 9) : Fin 4 → ℝ :=
  ![(a2MEE y).re, (a2MEE y).im, (a2METau y).re, (a2METau y).im]

/-- Physical outcome locus of two-zero texture `A₂` (`M_{ee} = M_{eτ} = 0`) inside `Obs 9`. -/
def A2PhysicalLocus : Set (Obs 9) := {y ∈ A2PhysRegion | a2ConstraintMap y = 0}

/-! ## 2. Exact `μ ↔ τ` Affine Diffeomorphism on `Obs 9` -/

/-- Global affine `μ ↔ τ` coordinate transformation on `Obs 9`: `θ₂₃ ↦ π / 2 - θ₂₃`, `δ ↦ δ + π`,
leaving masses, `θ₁₂`, `θ₁₃`, `α₂₁`, and `α₃₁` fixed. -/
def muTauSwap (y : Obs 9) : Obs 9 :=
  ![y 0, y 1, y 2, y 3, Real.pi / 2 - y 4, y 5, y 6 + Real.pi, y 7, y 8]

/-- Global affine inverse of `muTauSwap`: `θ₂₃ ↦ π / 2 - θ₂₃`, `δ ↦ δ - π`. -/
def muTauSwapInv (y : Obs 9) : Obs 9 :=
  ![y 0, y 1, y 2, y 3, Real.pi / 2 - y 4, y 5, y 6 - Real.pi, y 7, y 8]

theorem muTauSwapInv_muTauSwap (y : Obs 9) : muTauSwapInv (muTauSwap y) = y := by
  funext i; fin_cases i <;> simp [muTauSwap, muTauSwapInv]

theorem muTauSwap_muTauSwapInv (y : Obs 9) : muTauSwap (muTauSwapInv y) = y := by
  funext i; fin_cases i <;> simp [muTauSwap, muTauSwapInv]

theorem muTauSwap_differentiable : Differentiable ℝ muTauSwap := by
  rw [differentiable_pi]; intro i
  fin_cases i
  · exact differentiable_apply 0
  · exact differentiable_apply 1
  · exact differentiable_apply 2
  · exact differentiable_apply 3
  · exact (differentiable_const (Real.pi / 2)).sub (differentiable_apply 4)
  · exact differentiable_apply 5
  · exact (differentiable_apply 6).add (differentiable_const Real.pi)
  · exact differentiable_apply 7
  · exact differentiable_apply 8

theorem muTauSwapInv_differentiable : Differentiable ℝ muTauSwapInv := by
  rw [differentiable_pi]; intro i
  fin_cases i
  · exact differentiable_apply 0
  · exact differentiable_apply 1
  · exact differentiable_apply 2
  · exact differentiable_apply 3
  · exact (differentiable_const (Real.pi / 2)).sub (differentiable_apply 4)
  · exact differentiable_apply 5
  · exact (differentiable_apply 6).sub (differentiable_const Real.pi)
  · exact differentiable_apply 7
  · exact differentiable_apply 8

private lemma cis_add_pi (φ : ℝ) : cis (φ + Real.pi) = -cis φ := by
  apply Complex.ext <;> simp [cis, Real.cos_add_pi, Real.sin_add_pi]

private lemma cis_neg_add_pi (φ : ℝ) : cis (-(φ + Real.pi)) = -cis (-φ) := by
  rw [show -(φ + Real.pi) = (-φ) - Real.pi by ring]
  apply Complex.ext <;> simp [cis, Real.cos_sub_pi, Real.sin_sub_pi]

/-- Under `muTauSwap`, `U_{e3} ↦ -U_{e3}`, so `U_{e3}²` and `M_{ee}` are strictly invariant. -/
theorem a1MEE_muTauSwap (y : Obs 9) : a1MEE (muTauSwap y) = a2MEE y := by
  have hu3 : pmnsU3 (y 5) (y 6 + Real.pi) = -pmnsU3 (y 5) (y 6) := by
    unfold pmnsU3; rw [cis_neg_add_pi]; ring
  simp only [a2MEE, a1MEE, muTauSwap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hu3]
  ring

/-- Under `muTauSwap`, `(U_{μ1}, U_{μ2}, U_{μ3}) ↦ (-U_{τ1}, -U_{τ2}, +U_{τ3})` while
`(U_{e1}, U_{e2}, U_{e3}) ↦ (+U_{e1}, +U_{e2}, -U_{e3})`, so `M_{eμ} ↦ -M_{eτ}` identically. -/
theorem a1MEMu_muTauSwap (y : Obs 9) : a1MEMu (muTauSwap y) = -a2METau y := by
  have hu3 : pmnsU3 (y 5) (y 6 + Real.pi) = -pmnsU3 (y 5) (y 6) := by
    unfold pmnsU3; rw [cis_neg_add_pi]; ring
  have hv1 : pmnsV1 (y 3) (Real.pi / 2 - y 4) (y 5) (y 6 + Real.pi) =
      -pmnsW1 (y 3) (y 4) (y 5) (y 6) := by
    simp only [pmnsV1, pmnsW1, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, cis_add_pi]
    ring
  have hv2 : pmnsV2 (y 3) (Real.pi / 2 - y 4) (y 5) (y 6 + Real.pi) =
      -pmnsW2 (y 3) (y 4) (y 5) (y 6) := by
    simp only [pmnsV2, pmnsW2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, cis_add_pi]
    ring
  have hv3 : pmnsV3 (Real.pi / 2 - y 4) (y 5) = pmnsW3 (y 4) (y 5) := by
    simp only [pmnsV3, pmnsW3, Real.sin_pi_div_two_sub]
  simp only [a1MEMu, a2METau, muTauSwap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hu3, hv1, hv2, hv3]
  ring

theorem a1ConstraintMap_muTauSwap_eq_zero_iff (y : Obs 9) :
    a1ConstraintMap (muTauSwap y) = 0 ↔ a2ConstraintMap y = 0 := by
  have h1 : a1ConstraintMap (muTauSwap y) =
      ![(a2MEE y).re, (a2MEE y).im, -(a2METau y).re, -(a2METau y).im] := by
    funext i; fin_cases i <;> simp [a1ConstraintMap, a1MEE_muTauSwap, a1MEMu_muTauSwap]
  rw [h1]
  constructor <;> intro h <;> funext i <;>
    (have hi := congrFun h i; fin_cases i <;> simp [a2ConstraintMap] at hi ⊢ <;> linarith)

theorem mem_a1PhysRegion_muTauSwap_iff (y : Obs 9) :
    muTauSwap y ∈ A1PhysRegion ↔ y ∈ A2PhysRegion := by
  simp only [A1PhysRegion, A2PhysRegion, Set.mem_ofPred_eq, muTauSwap, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  constructor
  · rintro ⟨h0, h1, h2, h3l, h3u, h4l, h4u, h5l, h5u, hne⟩
    exact ⟨h0, h1, h2, h3l, h3u, by linarith, by linarith, h5l, h5u, hne⟩
  · rintro ⟨h0, h1, h2, h3l, h3u, h4l, h4u, h5l, h5u, hne⟩
    exact ⟨h0, h1, h2, h3l, h3u, by linarith, by linarith, h5l, h5u, hne⟩

theorem mem_a1PhysicalLocus_muTauSwap_iff (y : Obs 9) :
    muTauSwap y ∈ A1PhysicalLocus ↔ y ∈ A2PhysicalLocus := by
  simp only [A1PhysicalLocus, A2PhysicalLocus, Set.mem_ofPred_eq,
    mem_a1PhysRegion_muTauSwap_iff, a1ConstraintMap_muTauSwap_eq_zero_iff]

theorem a2PhysicalLocus_eq_image_a1 :
    A2PhysicalLocus = muTauSwapInv '' A1PhysicalLocus := by
  ext y; constructor
  · intro hy
    exact ⟨muTauSwap y, (mem_a1PhysicalLocus_muTauSwap_iff y).mpr hy, muTauSwapInv_muTauSwap y⟩
  · rintro ⟨z, hz, rfl⟩
    exact (mem_a1PhysicalLocus_muTauSwap_iff _).mp (by rwa [muTauSwap_muTauSwapInv])

theorem a2PhysRegion_eq_image_a1 :
    A2PhysRegion = muTauSwapInv '' A1PhysRegion := by
  ext y; constructor
  · intro hy
    exact ⟨muTauSwap y, (mem_a1PhysRegion_muTauSwap_iff y).mpr hy, muTauSwapInv_muTauSwap y⟩
  · rintro ⟨z, hz, rfl⟩
    exact (mem_a1PhysRegion_muTauSwap_iff _).mp (by rwa [muTauSwap_muTauSwapInv])

/-! ## 3. Data-Compatible `A₂` Witness (NuFIT 6.0 IC24 + DESI DR1 & DR2) -/

/-- Explicit DESI DR2-surviving `A₂` witness on `A2PhysicalLocus ⊆ Obs 9`, obtained from
`a1DR2PhysWitness` via `muTauSwapInv` (`sin θ₂₃ = 360 / 481`, `sin²θ₂₃ ≈ 0.5602`,
`Σm_ν ≈ 0.06399 eV < 0.0642 eV`). -/
def a2DR2PhysWitness : Obs 9 := muTauSwapInv a1DR2PhysWitness

private lemma muTauSwapInv_coords (y : Obs 9) :
    muTauSwapInv y 0 = y 0 ∧ muTauSwapInv y 1 = y 1 ∧ muTauSwapInv y 2 = y 2 ∧
    muTauSwapInv y 3 = y 3 ∧ muTauSwapInv y 4 = Real.pi / 2 - y 4 ∧
    muTauSwapInv y 5 = y 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma a1Solve_coord4 (w : Obs 5) : a1Solve w 4 = w 2 := rfl

private lemma clearsDESIDR2_muTauSwapInv {y : Obs 9}
    (hy : ClearsNuFIT60IC24DESIDR2Phys y)
    (hc23 : (435 / 1000 : ℝ) ≤ Real.cos (y 4) ^ 2 ∧ Real.cos (y 4) ^ 2 ≤ 585 / 1000) :
    ClearsNuFIT60IC24DESIDR2Phys (muTauSwapInv y) := by
  have ⟨h0, h1, h2, h3, h4, h5⟩ := muTauSwapInv_coords y
  rcases hy with ⟨hOrd, h21, h31, h12, _, h13, hSum⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, h1, h2]; exact hOrd
  · rw [h0, h1]; exact h21
  · rw [h0, h2]; exact h31
  · rw [h3]; exact h12
  · rw [h4, Real.sin_pi_div_two_sub]; exact hc23
  · rw [h5]; exact h13
  · rw [h0, h1, h2]; exact hSum

theorem a2DR2PhysWitness_clears_desi_dr2_and_dr1 :
    a2DR2PhysWitness ∈ A2PhysicalLocus ∧
    ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness ∧
    ClearsNuFIT60IC24DESIPhys a2DR2PhysWitness := by
  have h1 := a1_desi_dr2_surviving_witness_and_window_cut
  have hMem : a2DR2PhysWitness ∈ A2PhysicalLocus := by
    rw [a2PhysicalLocus_eq_image_a1]
    exact ⟨a1DR2PhysWitness, h1.1, rfl⟩
  have hcos : Real.cos (a1DR2PhysWitness 4) = 360 / 481 := by
    rw [a1DR2PhysWitness, a1Solve_coord4,
      show a1DR2FreeWitness 2 = Real.arcsin (319 / 481) from rfl, Real.cos_arcsin,
      show (1 : ℝ) - (319 / 481) ^ 2 = (360 / 481) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDR2 : ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness :=
    clearsDESIDR2_muTauSwapInv h1.2.1 (by rw [hcos]; norm_num)
  have hDR1 : ClearsNuFIT60IC24DESIPhys a2DR2PhysWitness :=
    ⟨hDR2.1, hDR2.2.1, hDR2.2.2.1, hDR2.2.2.2.1, hDR2.2.2.2.2.1, hDR2.2.2.2.2.2.1,
      lt_trans hDR2.2.2.2.2.2.2 (by unfold desiDR2MassSumBoundEv; norm_num)⟩
  exact ⟨hMem, hDR2, hDR1⟩

/-! ## 4. Main Output-Side Parameter Theorem & Contrast for `A₂` -/

/-- **Output-Side Parameter Dimension for Two-Zero Texture `A₂` (`M_{ee} = M_{eτ} = 0`):**
On `A2PhysicalLocus ⊆ Obs 9`: `paramsOn id = 5`, `predictionsOn id = 4`, `paramDim = 5`,
`volume = 0`, and explicit witnesses clear both NuFIT 6.0 IC24 + DESI DR1 and DESI DR2. -/
theorem a2_physical_locus_exact_params_and_volume :
    paramsOn id A2PhysicalLocus = 5 ∧
    predictionsOn id A2PhysicalLocus = 4 ∧
    paramDim A2PhysicalLocus = 5 ∧
    volume A2PhysicalLocus = 0 ∧
    (∃ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24DESIPhys y) ∧
    (∃ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y) := by
  have hdim : paramDim A2PhysicalLocus = 5 := by
    rw [a2PhysicalLocus_eq_image_a1,
      paramDim_image_eq_of_inverse A1PhysicalLocus muTauSwapInv_differentiable
        muTauSwap_differentiable (fun y _ => muTauSwap_muTauSwapInv y)]
    exact a1_physical_locus_exact_params_and_volume.1
  have hpar : paramsOn id A2PhysicalLocus = 5 := by
    unfold paramsOn; rw [Set.image_id]; exact hdim
  have hpred : predictionsOn id A2PhysicalLocus = 4 := by
    unfold predictionsOn; omega
  have hvol : volume A2PhysicalLocus = 0 :=
    volume_eq_zero_of_paramDim_lt (by omega)
  have hWit := a2DR2PhysWitness_clears_desi_dr2_and_dr1
  exact ⟨hpar, hpred, hdim, hvol,
    ⟨a2DR2PhysWitness, hWit.1, hWit.2.2⟩, ⟨a2DR2PhysWitness, hWit.1, hWit.2.1⟩⟩

/-- **Positive-Volume Contrast on `A2PhysRegion`:** removing the two-zero equations leaves all
`9` parameters free (`predictionsOn = 0`, nonzero Lebesgue volume). -/
theorem a2_physRegion_unconstrained_contrast :
    paramsOn id A2PhysRegion = 9 ∧
    predictionsOn id A2PhysRegion = 0 ∧
    volume A2PhysRegion ≠ 0 := by
  have hdim : paramDim A2PhysRegion = 9 := by
    rw [a2PhysRegion_eq_image_a1,
      paramDim_image_eq_of_inverse A1PhysRegion muTauSwapInv_differentiable
        muTauSwap_differentiable (fun y _ => muTauSwap_muTauSwapInv y)]
    exact unconstrained_majorana_and_sm_gauge_contrast.1.1
  have hpar : paramsOn id A2PhysRegion = 9 := by
    unfold paramsOn; rw [Set.image_id]; exact hdim
  have hpred : predictionsOn id A2PhysRegion = 0 := by
    unfold predictionsOn; omega
  have hOpen : IsOpen A2PhysRegion := by
    have hpre : A2PhysRegion = muTauSwap ⁻¹' A1PhysRegion := by
      ext y; exact (mem_a1PhysRegion_muTauSwap_iff y).symm
    rw [hpre]
    exact isOpen_a1PhysRegion.preimage muTauSwap_differentiable.continuous
  have hVol : volume A2PhysRegion ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds volume
      (hOpen.mem_nhds a2DR2PhysWitness_clears_desi_dr2_and_dr1.1.1)).ne'
  exact ⟨hpar, hpred, hVol⟩

/-- **Both Surviving Two-Zero Majorana Textures (`A₁` and `A₂`) Have Output-Side `paramsOn = 5`:**
Together with `Gauge.Predictivity.twoZeroClass_viable_nufit60_desi_iff`, both viable FGM textures have
genuine output-side `5` parameters, `4` predictions, and zero Lebesgue volume in `Obs 9`. -/
theorem both_surviving_twoZero_exact_params :
    (paramsOn id A1PhysicalLocus = 5 ∧ predictionsOn id A1PhysicalLocus = 4 ∧
      volume A1PhysicalLocus = 0) ∧
    (paramsOn id A2PhysicalLocus = 5 ∧ predictionsOn id A2PhysicalLocus = 4 ∧
      volume A2PhysicalLocus = 0) := by
  have hA1 := a1_physical_locus_exact_params_and_volume
  have hA2 := a2_physical_locus_exact_params_and_volume
  have hA1p : paramsOn id A1PhysicalLocus = 5 := by
    unfold paramsOn; rw [Set.image_id]; exact hA1.1
  exact ⟨⟨hA1p, by unfold predictionsOn; omega, hA1.2.2.1⟩, ⟨hA2.1, hA2.2.1, hA2.2.2.2.1⟩⟩

/-! ## 5. Sharp Physical Predictions of `A₂` (`m_{ββ} = 0` and Phase-Free `m₁²` Identity) -/

/-- Every point on `A2PhysicalLocus` predicts vanishing neutrinoless double-beta decay amplitude
`M_{ee} = 0` (`m_{ββ} = ‖M_{ee}‖ = 0`) together with `M_{eτ} = 0`. -/
theorem a2_predicts_zero_mbb {y : Obs 9} (hy : y ∈ A2PhysicalLocus) :
    a2MEE y = 0 ∧ ‖a2MEE y‖ = 0 ∧ a2METau y = 0 := by
  have h0 := congrFun hy.2 0; have h1 := congrFun hy.2 1
  have h2 := congrFun hy.2 2; have h3 := congrFun hy.2 3
  simp only [a2ConstraintMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at h0 h1 h2 h3
  have hEE : a2MEE y = 0 := Complex.ext (by simpa using h0) (by simpa using h1)
  have hETau : a2METau y = 0 := Complex.ext (by simpa using h2) (by simpa using h3)
  exact ⟨hEE, by simp [hEE], hETau⟩

/-- **Exact Phase-Free `A₂` Mass-Squared Identity (`a2_exact_m1_sq_identity`):**
Obtained directly from `a1_exact_m1_sq_identity` via `muTauSwap`, swapping `cos θ₂₃ ↔ sin θ₂₃`
and cancelling `δ`, `α₂₁`, and `α₃₁` identically. -/
theorem a2_exact_m1_sq_identity {y : Obs 9} (hEE : a2MEE y = 0) (hETau : a2METau y = 0) :
    y 0 ^ 2 * (Real.cos (y 5) ^ 4 * Real.sin (y 4) ^ 2 -
        Real.sin (y 5) ^ 2 * (Real.cos (y 4) ^ 2 + Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2)) =
      (y 2 ^ 2 - y 0 ^ 2) *
        (Real.sin (y 5) ^ 2 * (Real.cos (y 4) ^ 2 + Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2)) -
      (y 1 ^ 2 - y 0 ^ 2) * (Real.sin (y 3) ^ 2 * Real.cos (y 5) ^ 4 * Real.sin (y 4) ^ 2) := by
  have h1 : a1MEE (muTauSwap y) = 0 := by rw [a1MEE_muTauSwap, hEE]
  have h2 : a1MEMu (muTauSwap y) = 0 := by rw [a1MEMu_muTauSwap, hETau, neg_zero]
  have hid := a1_exact_m1_sq_identity h1 h2
  simpa only [muTauSwap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] using hid

end
end EverythingIsALie.Foundations.Parameters