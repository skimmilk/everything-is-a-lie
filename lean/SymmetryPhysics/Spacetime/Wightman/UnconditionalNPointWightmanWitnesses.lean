/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanCPT
import SymmetryPhysics.Spacetime.Wightman.PureWightmanFreeScalar4D
import SymmetryPhysics.Spacetime.Wightman.PureWightmanFreeDirac4D
import SymmetryPhysics.Spacetime.Wightman.UnconditionalDynamicalCPT4D

/-!
# Non-Vacuous 4D Witnesses for Tempered `n`-Point Wightman QFT

Instantiates the tempered `n`-point SNAG Fourier–Laplace, Reeh–Schlieder, Bargmann–Hall–Wightman,
and Dynamical Jost CPT theorems on concrete 2-point and single-field 4D quantum field examples and
a non-positive-measure sign-changing tempered distribution:

1. **4D Free Massive Klein–Gordon Pure Wightman Field (`freeScalarPureWightmanField hm`):**
   Constructs the exact 2-point tempered distribution `freeScalarTwoPointDist hm : SchwartzConfig 1 →L[ℂ] ℂ`,
   proves its vacuum-expectation pairing on `diffConvSchwartz`, and instantiates
   `unconditional_pureWightman_npt_bhw_and_cpt` (deriving `HasForwardConeFourierSupport`, global
   `ExtendedTube 1` BHW holomorphy, exponential-free polynomial growth, Schwartz boundary values,
   and 3-way Dynamical Jost CPT equivalence directly from SNAG), together with unconditional SNAG
   Reeh–Schlieder vanishing (`freeScalar_snag_reeh_schlieder_vanishing`) and non-constancy.
2. **4D Free Massive Dirac Pure Wightman Field (`freeDiracPureWightmanField hm`):**
   Instantiates unconditional SNAG forward-cone Fourier support and open-set vanishing directly on
   `freeDiracPureWightmanField hm` (`freeDirac_snag_reeh_schlieder_vanishing`, zero `hfl` hypothesis!)
   with strict non-triviality `0 < ‖ψ₀(f₀) Ω‖`.
3. **Sign-Changing (Non-Positive-Measure) Lorentz-Invariant Tempered Distribution Witness
   (`signedConeTemperedDist`):**
   A real-`SL(2, ℂ)`-invariant tempered distribution on `V̄₊` with density `minkNormSq p - 1`
   (taking both strictly negative and strictly positive values on `V̄₊`), proving strict
   generalization beyond positive spectral measures in `unconditional_tempered_bhw_scalar` and
   `unconditional_tempered_dynamical_cpt_scalar`.
4. **Non-Vacuous Witness Bundle (`tempered_npoint_wightman_4d_witness_bundle`):** packages the
   concrete 2-point and single-field witnesses above (the general-`n` theorems themselves live in
   `UnconditionalNPointWightmanPaleyWiener.lean`, `UnconditionalNPointWightmanSNAG.lean`, and
   `UnconditionalNPointWightmanCPT.lean`).
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Tempered Distribution Constructor from `IsPolyTemperedSpectral` + `IsPolyBoundedDensity` -/

/-- Build a continuous tempered distribution `SchwartzConfig m →L[ℂ] ℂ` from any
polynomially-tempered spectral measure `μ` and polynomially-bounded density `f`, via
`φ ↦ nPointDistWightman m μ f φ = ∫ nPointMinkFourierPos m φ p * f p ∂μ`. -/
def spectralTemperedDist {m : ℕ} (μ : Measure (Fin m → Momentum)) (f : (Fin m → Momentum) → ℂ)
    (hμ : IsPolyTemperedSpectral m μ) (hf : IsPolyBoundedDensity μ f) :
    SchwartzConfig m →L[ℂ] ℂ :=
  let M : ℕ := hμ.2.choose
  let hM : Integrable (fun p : Fin m → Momentum => ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹) μ := hμ.2.choose_spec
  let C : ℝ := hf.2.choose
  let hC : 0 ≤ C := hf.2.choose_spec.1
  let N : ℕ := hf.2.choose_spec.2.choose
  let hbd : ∀ᵐ p ∂μ, ‖f p‖ ≤ C * (1 + ∑ k : Fin m, ‖p k‖) ^ N := hf.2.choose_spec.2.choose_spec
  let B : ℝ := C * ((m : ℝ) + 1) ^ (M + N) * (2 : ℝ) ^ (M + N)
  have hB_nn : 0 ≤ B := by positivity
  have hpt (ψ : SchwartzConfig m) : ∀ᵐ p ∂μ,
      ‖ψ p * f p‖ ≤ (B * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ (M + N) 0 ψ)) *
        ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := by
    filter_upwards [hbd] with p hfp
    rw [norm_mul]
    have hS_nn : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsum_le : 1 + ∑ k : Fin m, ‖p k‖ ≤ ((m : ℝ) + 1) * (1 + ‖p‖) := by
      have h1 : ∑ k : Fin m, ‖p k‖ ≤ (m : ℝ) * ‖p‖ :=
        (Finset.sum_le_sum fun k _ => norm_le_pi_norm p k).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [norm_nonneg p]
    have hpow_le : (1 + ∑ k : Fin m, ‖p k‖) ^ (M + N) ≤
        ((m : ℝ) + 1) ^ (M + N) * ((2 : ℝ) ^ (M + N) * (1 + ‖p‖ ^ (M + N))) := by
      have h1p : (1 + ‖p‖) ^ (M + N) ≤ (2 : ℝ) ^ (M + N) * (1 + ‖p‖ ^ (M + N)) := by
        rcases le_total 1 ‖p‖ with h | h
        · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2 * ‖p‖) (M + N)).trans_eq (mul_pow 2 _ _)
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M + N)]
        · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2) (M + N)
          nlinarith [pow_nonneg (norm_nonneg p) (M + N), pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M + N)]
      calc (1 + ∑ k : Fin m, ‖p k‖) ^ (M + N)
          ≤ (((m : ℝ) + 1) * (1 + ‖p‖)) ^ (M + N) := pow_le_pow_left₀ (by linarith) hsum_le _
        _ = ((m : ℝ) + 1) ^ (M + N) * (1 + ‖p‖) ^ (M + N) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h1p (by positivity)
    have hposM : 0 < (1 + ∑ k : Fin m, ‖p k‖) ^ M := pow_pos (by linarith) M
    have hrewrite : (1 + ∑ k : Fin m, ‖p k‖) ^ N =
        (1 + ∑ k : Fin m, ‖p k‖) ^ (M + N) * ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := by
      rw [pow_add]; field_simp [hposM.ne']
    calc ‖ψ p‖ * ‖f p‖ ≤ ‖ψ p‖ * (C * (1 + ∑ k : Fin m, ‖p k‖) ^ N) := mul_le_mul_of_nonneg_left hfp (norm_nonneg _)
      _ = C * ((1 + ∑ k : Fin m, ‖p k‖) ^ (M + N) * ‖ψ p‖) * ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := by
          rw [hrewrite]; ring
      _ ≤ C * (((m : ℝ) + 1) ^ (M + N) * ((2 : ℝ) ^ (M + N) * (1 + ‖p‖ ^ (M + N))) * ‖ψ p‖) *
            ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) hC) (inv_nonneg.mpr hposM.le)
      _ = B * (‖p‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ p‖ + ‖p‖ ^ (M + N) * ‖iteratedFDeriv ℝ 0 ψ p‖) *
            ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := by
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]; dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (SchwartzMap.le_seminorm ℂ 0 0 ψ p) (SchwartzMap.le_seminorm ℂ (M + N) 0 ψ p)) hB_nn)
            (inv_nonneg.mpr hposM.le)
  have hint_ψ (ψ : SchwartzConfig m) : Integrable (fun p => ψ p * f p) μ :=
    (hM.const_mul _).mono' (ψ.continuous.aestronglyMeasurable.mul hf.1) (hpt ψ)
  let L : SchwartzConfig m →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => ∫ p, ψ p * f p ∂μ
      map_add' := fun ψ₁ ψ₂ => by
        simp only [_root_.add_apply, add_mul]; exact integral_add (hint_ψ ψ₁) (hint_ψ ψ₂)
      map_smul' := fun c ψ => by
        simp only [_root_.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]; exact integral_const_mul c _ }
  let K_μ : ℝ := ∫ p : Fin m → Momentum, ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ ∂μ
  have hK_nn : 0 ≤ K_μ := integral_nonneg fun p => by
    have : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _; positivity
  have hcont_eval : Continuous L := continuous_of_schwartz_bound L (M + N) (B * K_μ) (mul_nonneg hB_nn hK_nn) fun ψ => by
    change ‖∫ p, ψ p * f p ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hM.const_mul _) (hpt ψ)
    rw [integral_const_mul] at hle
    exact hle.trans_eq (by dsimp only [K_μ]; ring)
  let L_hat : SchwartzConfig m →L[ℂ] ℂ := ⟨L, hcont_eval⟩
  L_hat.comp (nPointMinkFourierPosCLE m).toContinuousLinearMap

lemma spectralTemperedDist_apply {m : ℕ} (μ : Measure (Fin m → Momentum)) (f : (Fin m → Momentum) → ℂ)
    (hμ : IsPolyTemperedSpectral m μ) (hf : IsPolyBoundedDensity μ f) (φ : SchwartzConfig m) :
    spectralTemperedDist μ f hμ hf φ = nPointDistWightman m μ f φ := by
  change ∫ p, nPointMinkFourierPosCLE m φ p * f p ∂μ = _
  simp_rw [nPointMinkFourierPosCLE_apply]; rfl

lemma spectralTemperedDist_fourierSupport {m : ℕ} (μ : Measure (Fin m → Momentum))
    (f : (Fin m → Momentum) → ℂ) (hμ : IsPolyTemperedSpectral m μ) (hf : IsPolyBoundedDensity μ f) :
    HasForwardConeFourierSupport m (spectralTemperedDist μ f hμ hf) := by
  intro ψ hdisj
  rw [spectralTemperedDist_apply]
  unfold nPointDistWightman
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_iff.mpr hμ.1] with p hp
  rw [← nPointMinkFourierPosCLE_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h0 : ψ p = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp hdisj (subset_closure hne) hp
  rw [h0, zero_mul]; rfl

lemma temperedLaplace_spectralTemperedDist {m : ℕ} (μ : Measure (Fin m → Momentum))
    (f : (Fin m → Momentum) → ℂ) (hμ : IsPolyTemperedSpectral m μ) (hf : IsPolyBoundedDensity μ f)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    temperedLaplace m (spectralTemperedDist μ f hμ hf) z = nPointLaplaceWightman m μ f z := by
  rw [temperedLaplace, dif_pos hz, spectralTemperedDist_apply]
  unfold nPointDistWightman nPointLaplaceWightman
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ.1] with p hp
  rw [← nPointMinkFourierPosCLE_apply, ContinuousLinearEquiv.apply_symm_apply, laplaceSchwartz_apply]
  unfold coneCutoff
  rw [coneCutoffScale_eq_one_of_mem_nbhd (fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hp k)),
    one_mul, phaseCLM_apply]; ring

/-! ### Section 2: Witness 1 — 4D Free Massive Klein–Gordon Pure Wightman Instance -/

private lemma freeScalarSpectralMeasure_polyTempered' {m : ℝ} (hm : 0 < m) :
    IsPolyTemperedSpectral 1 (freeScalarSpectralMeasure hm) := by
  have hem : Continuous (fun p : Momentum => fun _ : Fin 1 => p) := continuous_pi fun _ => continuous_id
  refine ⟨?_, 6, ?_⟩
  · rw [freeScalarSpectralMeasure, Measure.map_apply hem.measurable (closedForwardConeConfig_measurable 1).compl,
      show (fun p : Momentum => fun _ : Fin 1 => p) ⁻¹' (ClosedForwardConeConfig 1)ᶜ =
        Spacetime.Wightman.ClosedForwardConeᶜ by ext p; simp [ClosedForwardConeConfig, closedForwardCone_eq]]
    exact onShellMomentumMeasure_support hm
  · have hcont : Continuous fun p : Fin 1 → Momentum => ((1 + ∑ k : Fin 1, ‖p k‖) ^ 6)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => (pow_pos (by
        have h0 : 0 ≤ ∑ k : Fin 1, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _; linarith) 6).ne'
    rw [freeScalarSpectralMeasure, integrable_map_measure hcont.aestronglyMeasurable hem.measurable.aemeasurable]
    exact (integrable_inv_poly6_onShellMomentumMeasure hm).congr (ae_of_all _ fun p => by simp)

private lemma freeScalarSpectralMeasure_sl2_inv' {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Measure.map (sl2ActConfig A) (freeScalarSpectralMeasure hm) = freeScalarSpectralMeasure hm := by
  have hem : Measurable (fun p : Momentum => fun _ : Fin 1 => p) := measurable_pi_lambda _ fun _ => measurable_id
  have hsl2 : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
  rw [freeScalarSpectralMeasure, Measure.map_map (continuous_sl2ActConfig A).measurable hem,
    show sl2ActConfig A ∘ (fun p : Momentum => fun _ : Fin 1 => p) = (fun p : Momentum => fun _ : Fin 1 => p) ∘ sl2Act A from rfl,
    ← Measure.map_map hem hsl2, onShellMomentumMeasure_lorentz_inv hm A]

private lemma freeScalarOne_polyBounded {m : ℝ} (hm : 0 < m) :
    IsPolyBoundedDensity (freeScalarSpectralMeasure hm) (fun _ => 1) :=
  ⟨aestronglyMeasurable_const, 1, zero_le_one, 0, ae_of_all _ fun _ => by simp⟩

/-- Exact 2-point tempered vacuum distribution `SchwartzConfig 1 →L[ℂ] ℂ` for the 4D free massive
Klein–Gordon field (`m > 0`). -/
def freeScalarTwoPointDist {m : ℝ} (hm : 0 < m) : SchwartzConfig 1 →L[ℂ] ℂ :=
  spectralTemperedDist (freeScalarSpectralMeasure hm) (fun _ => 1)
    (freeScalarSpectralMeasure_polyTempered' hm) (freeScalarOne_polyBounded hm)

lemma freeScalarTwoPointDist_sl2_inv {m : ℝ} (hm : 0 < m) (A : SL2C) (φ : SchwartzConfig 1) :
    freeScalarTwoPointDist hm (sl2ActSchwartz 1 A φ) = freeScalarTwoPointDist hm φ := by
  rw [freeScalarTwoPointDist, spectralTemperedDist_apply, spectralTemperedDist_apply]
  unfold nPointDistWightman
  have hemb : MeasurableEmbedding (sl2ActConfig A (m := 1)) :=
    (sl2ActConfigCLE 1 A).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmp : MeasurePreserving (sl2ActConfig A (m := 1))
      (freeScalarSpectralMeasure hm) (freeScalarSpectralMeasure hm) :=
    ⟨(continuous_sl2ActConfig A).measurable, freeScalarSpectralMeasure_sl2_inv' hm A⟩
  rw [← hmp.integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [← nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_sl2ActSchwartz,
    sl2ActSchwartz_apply, nPointMinkFourierPosCLE_apply]
  congr 1; congr 1
  funext k; simp [sl2ActConfig, ← sl2Act_mul, sl2Act_one]

/-- Exact vacuum-expectation pairing of `freeScalarPureWightmanField hm` with `freeScalarTwoPointDist hm`
on `diffConvSchwartz`. -/
lemma freeScalarPureWightmanField_twoPoint_rep {m : ℝ} (hm : 0 < m) (f : Fin 2 → TestFn4D) :
    ⟪(freeScalarPureWightmanField hm).Ω,
      (evalPureStarWord (freeScalarPureWightmanField hm)
        (List.ofFn fun k : Fin 2 => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m)⟫_ℂ =
      freeScalarTwoPointDist hm (diffConvSchwartz f) := by
  have hword : evalPureStarWord (freeScalarPureWightmanField hm)
      (List.ofFn fun k : Fin 2 => (false, (0 : Fin 1), f k)) =
      freeScalarDomainOp hm (f 0) (freeScalarDomainOp hm (f 1) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) := rfl
  rw [hword]
  change ⟪(⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m).1,
    (freeScalarDomainOp hm (f 0) (freeScalarDomainOp hm (f 1) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) :
      BosonicFockHilbert m)⟫_ℂ = _
  rw [← inner_conj_symm, freeScalarDomainOp_adj, inner_conj_symm]
  have hinner_prod (g₁ g₂ : TestFn4D) :
      ⟪(freeScalarDomainOp hm g₁ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m),
       (freeScalarDomainOp hm g₂ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)⟫_ℂ =
        ∫ p : Momentum, star (minkFourierPos g₁ p) * minkFourierPos g₂ p ∂(onShellMomentumMeasure hm) := by
    have hsymm_vac : (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
      fockDomEmbed_injective m (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _))
    have h1 : ⟪(freeScalarDomainOp hm g₁ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m),
        (freeScalarDomainOp hm g₂ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)⟫_ℂ =
        freeScalarW2 hm g₁ g₂ := by
      change ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm g₁) ((fockDomEquiv m).symm _)),
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm g₂) ((fockDomEquiv m).symm _))⟫_ℂ = _
      rw [hsymm_vac, fockDomEmbed_inner]
      exact freeScalarField_w2_sesq hm (schwartzToFreeTestFn hm g₁) (schwartzToFreeTestFn hm g₂)
    rw [h1, freeScalarW2, onShellMomentumMeasure]
    have hc : Continuous fun p : Momentum => star (minkFourierPos g₁ p) * minkFourierPos g₂ p :=
      (continuous_minkFourierPos g₁).star.mul (continuous_minkFourierPos g₂)
    rw [integral_map (continuous_onShellFourMom hm).measurable.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun q => by simp [minkFourierPos_eq_fourier4D, fourierOnShell])
  rw [hinner_prod, freeScalarTwoPointDist, spectralTemperedDist_apply]
  unfold nPointDistWightman freeScalarSpectralMeasure
  have hem : Measurable (fun p : Momentum => fun _ : Fin 1 => p) := measurable_pi_lambda _ fun _ => measurable_id
  have hcont : Continuous fun p : Fin 1 → Momentum => nPointMinkFourierPos 1 (diffConvSchwartz f) p * 1 := by
    simp_rw [← nPointMinkFourierPosCLE_apply]
    exact (nPointMinkFourierPosCLE 1 (diffConvSchwartz f)).continuous.mul continuous_const
  rw [integral_map hem.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [mul_one, ← nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_diffConvSchwartz, Fin.prod_univ_two]
  have hd0 : diffMom 1 (fun _ : Fin 1 => p) 0 = -p := by simp [diffMom]
  have hd1 : diffMom 1 (fun _ : Fin 1 => p) 1 = p := by simp [diffMom]
  rw [hd0, hd1]
  congr 1
  unfold minkFourierPos
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [conjTestFn_apply, map_mul, Complex.star_def, starRingEnd_self_apply, ← Complex.exp_conj]
  congr 2; simp [minkDot]; ring

/-- **Witness 1A (4D Free Massive Klein–Gordon Pure-Wightman Unconditional BHW + CPT):**
Instantiates `unconditional_pureWightman_npt_bhw_and_cpt` directly on `freeScalarPureWightmanField hm`
and `freeScalarTwoPointDist hm` (ZERO separate Fourier-support or extended-tube holomorphy axioms!),
proving SNAG forward-cone support, global `ExtendedTube 1` BHW holomorphy, `PT = -I₄` invariance,
exponential-free polynomial growth, Schwartz boundary values, 3-way Dynamical Jost CPT equivalence
with Bose sign `η = 1`, and strict non-constancy. -/
theorem freeScalarPureWightmanField_unconditional_bhw_cpt {m : ℝ} (hm : 0 < m) :
    let T := freeScalarTwoPointDist hm
    let W_ext := bhwExtendSpinor scalarSpinorRep (fun _ : Fin 2 → Fin 1 => temperedLaplace 1 T)
    HasForwardConeFourierSupport 1 T ∧
    temperedLaplace 1 T (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
    temperedLaplace 1 T (fun _ => ![I, 0, 0, 0]) ≠ temperedLaplace 1 T (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube 1)) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, ∀ α,
      W_ext α (-z) = spinorProdAction scalarSpinorRep (-1, 1) W_ext α z) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ P Q : ℕ, ∀ z ∈ Spacetime.WightmanTube.ForwardTube 1,
      ‖W_ext (fun _ => 0) z‖ ≤ C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q) ∧
    (SatisfiesSpinorWLC W_ext 1 ↔
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1,
        W_ext α z = 1 * spinorProdAction scalarSpinorRep (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) := by
  have hrep : ∀ (α : Fin 2 → Fin 1) (f : Fin 2 → TestFn4D),
      ⟪(freeScalarPureWightmanField hm).Ω,
        (evalPureStarWord (freeScalarPureWightmanField hm) (List.ofFn fun k => (false, α k, f k)) :
          BosonicFockHilbert m)⟫_ℂ = freeScalarTwoPointDist hm (diffConvSchwartz f) := fun α f => by
    have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα
    exact freeScalarPureWightmanField_twoPoint_rep hm f
  have hcov : ∀ (A : SL2C) (α : Fin 2 → Fin 1) (φ : SchwartzConfig 1),
      freeScalarTwoPointDist hm (sl2ActSchwartz 1 A φ) =
        ∑ β : Fin 2 → Fin 1,
          (∏ k : Fin 2, scalarSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) *
            freeScalarTwoPointDist hm φ := fun A α φ => by
    have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα
    simpa [scalarSpinorRep] using freeScalarTwoPointDist_sl2_inv hm A φ
  obtain ⟨hsupp, hdh, hpt, hpoly, _, heqv1, _⟩ :=
    unconditional_pureWightman_npt_bhw_and_cpt isHolomorphicSpinorRep_scalar
      (freeScalarPureWightmanField hm) (fun _ => freeScalarTwoPointDist hm) (η := 1) hrep hcov
  have hz1 : (fun _ : Fin 1 => ![I, 0, 0, 0]) ∈ Spacetime.WightmanTube.ForwardTube 1 :=
    fun _ => ⟨by simp [imVec], by simp [imVec, minkowskiQuad]⟩
  have hz2 : (fun _ : Fin 1 => ![(2 : ℂ) * I, 0, 0, 0]) ∈ Spacetime.WightmanTube.ForwardTube 1 :=
    fun _ => ⟨by simp [imVec], by simp [imVec, minkowskiQuad]⟩
  have hlap1 : temperedLaplace 1 (freeScalarTwoPointDist hm) (fun _ => ![I, 0, 0, 0]) =
      freeScalarTwoPointW hm (fun _ => ![I, 0, 0, 0]) :=
    temperedLaplace_spectralTemperedDist _ _ _ _ hz1
  have hlap2 : temperedLaplace 1 (freeScalarTwoPointDist hm) (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) =
      freeScalarTwoPointW hm (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) :=
    temperedLaplace_spectralTemperedDist _ _ _ _ hz2
  have hw := freeScalarTwoPointW_unconditional_cpt_witness hm
  exact ⟨hsupp (fun _ => 0), hlap1 ▸ hw.1, hlap1 ▸ hlap2 ▸ hw.2.1, hdh, hpt, hpoly (fun _ => 0), heqv1⟩

/-! ### Section 3: Witnesses 1B & 2 — Unconditional SNAG Reeh–Schlieder on Free Klein–Gordon & Free Dirac -/

private lemma snag_onePoint_reeh_schlieder {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d) (f : TestFn4D) (Ψ : H)
    {U : Set (Fin 1 → Momentum)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hzero : ∀ ξ ∈ U, ⟪Ψ, (shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H)⟫_ℂ = 0) :
    ∀ ξ : Fin 1 → Momentum, ⟪Ψ, (shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H)⟫_ℂ = 0 := by
  let v₀ : H := (pureFieldOrAdj F b α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)
  have hvec (ξ : Fin 1 → Momentum) :
      (shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H) = F.U (poincareTrans (ξ 0)) v₀ := rfl
  have hcont : Continuous fun ξ : Fin 1 → Momentum =>
      (shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H) := by
    simp_rw [hvec]; exact (F.U_trans_cont v₀).comp (continuous_apply 0)
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∃ deg : ℕ, ∀ ξ : Fin 1 → Momentum,
      ‖(shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H)‖ ≤ C * (1 + ‖ξ‖) ^ deg :=
    ⟨‖v₀‖, norm_nonneg v₀, 0, fun ξ => by rw [hvec, (F.U _).norm_map, pow_zero, mul_one]⟩
  have hG_cont : Continuous fun ξ : Fin 1 → Momentum =>
      ⟪Ψ, (shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H)⟫_ℂ := continuous_const.inner hcont
  have hG_bd : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ deg : ℕ, ∀ ξ : Fin 1 → Momentum,
      ‖⟪Ψ, (shiftedGapWordVec F (fun _ => b) (fun _ => α) (fun _ => f) ξ : H)⟫_ℂ‖ ≤ C' * (1 + ‖ξ‖) ^ deg :=
    ⟨‖Ψ‖ * ‖v₀‖, by positivity, 0, fun ξ => by
      rw [hvec, pow_zero, mul_one]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map])⟩
  have hsupp := snag_shiftedWord_fourierSupport F (fun _ => b) (fun _ => α) (fun _ => f) hcont hbd Ψ
  exact temperedDist_eq_zero_of_open_vanishing hG_cont hG_bd hsupp hU_open hU_ne hzero

/-- **Witness 1B (4D Free Massive Klein–Gordon Unconditional SNAG Reeh–Schlieder Vanishing):**
Directly from `freeScalarPureWightmanField hm` (zero `hfl` hypothesis!), any vector `Ψ` orthogonal
to `U(a) φ(f) Ω` on a nonempty open set is orthogonal to `U(a) φ(f) Ω` for all `a ∈ ℝ⁴`, with
non-triviality `0 < ‖φ(f₀) Ω‖`. -/
theorem freeScalar_snag_reeh_schlieder_vanishing {m : ℝ} (hm : 0 < m) :
    (∃ f₀ : TestFn4D, 0 < ‖((freeScalarPureWightmanField hm).field 0 f₀
      ⟨(freeScalarPureWightmanField hm).Ω, (freeScalarPureWightmanField hm).Ω_mem_domain⟩ :
      BosonicFockHilbert m)‖) ∧
    (∀ (b : Bool) (f : TestFn4D) (Ψ : BosonicFockHilbert m) {U : Set (Fin 1 → Momentum)},
      IsOpen U → U.Nonempty →
      (∀ ξ ∈ U, ⟪Ψ, (shiftedGapWordVec (freeScalarPureWightmanField hm) (fun _ => b) (fun _ => 0) (fun _ => f) ξ :
        BosonicFockHilbert m)⟫_ℂ = 0) →
      ∀ ξ : Fin 1 → Momentum,
        ⟪Ψ, (shiftedGapWordVec (freeScalarPureWightmanField hm) (fun _ => b) (fun _ => 0) (fun _ => f) ξ :
          BosonicFockHilbert m)⟫_ℂ = 0) :=
  ⟨freeScalarPureWightmanField_nontrivial hm,
   fun b f Ψ _ hUo hUne h0 => snag_onePoint_reeh_schlieder (freeScalarPureWightmanField hm) b 0 f Ψ hUo hUne h0⟩

/-- **Witness 2 (4D Free Massive Dirac Unconditional SNAG Reeh–Schlieder Vanishing):**
Directly from `freeDiracPureWightmanField hm` (zero `hfl` hypothesis!), any vector `Ψ` orthogonal
to `U(a) ψ_α*(f) Ω` on a nonempty open set is orthogonal to `U(a) ψ_α*(f) Ω` for all `a ∈ ℝ⁴`,
with non-triviality `0 < ‖ψ₀(f₀) Ω‖`. -/
theorem freeDirac_snag_reeh_schlieder_vanishing {m : ℝ} (hm : 0 < m) :
    (∃ f₀ : TestFn4D, 0 < ‖((freeDiracPureWightmanField hm).field 0 f₀
      ⟨(freeDiracPureWightmanField hm).Ω, (freeDiracPureWightmanField hm).Ω_mem_domain⟩ :
      FermionicFockHilbert m)‖) ∧
    (∀ (b : Bool) (α : Fin 4) (f : TestFn4D) (Ψ : FermionicFockHilbert m) {U : Set (Fin 1 → Momentum)},
      IsOpen U → U.Nonempty →
      (∀ ξ ∈ U, ⟪Ψ, (shiftedGapWordVec (freeDiracPureWightmanField hm) (fun _ => b) (fun _ => α) (fun _ => f) ξ :
        FermionicFockHilbert m)⟫_ℂ = 0) →
      ∀ ξ : Fin 1 → Momentum,
        ⟪Ψ, (shiftedGapWordVec (freeDiracPureWightmanField hm) (fun _ => b) (fun _ => α) (fun _ => f) ξ :
          FermionicFockHilbert m)⟫_ℂ = 0) :=
  ⟨freeDiracPureWightmanField_nontrivial hm,
   fun b α f Ψ _ hUo hUne h0 => snag_onePoint_reeh_schlieder (freeDiracPureWightmanField hm) b α f Ψ hUo hUne h0⟩

/-! ### Section 4: Witness 3 — Sign-Changing (Non-Positive-Measure) Tempered Distribution & Master Capstone -/

/-- Sign-changing Lorentz-invariant density `p ↦ (minkNormSq (p 0) - 1 : ℂ)` on `V̄₊`, taking both
strictly negative (`p = ![1/2, 0, 0, 0]`) and strictly positive (`p = ![2, 0, 0, 0]`) values. -/
def signedConeDensity (p : Fin 1 → Momentum) : ℂ := ((minkNormSq (p 0) - 1 : ℝ) : ℂ)

private lemma isPolyBoundedDensity_signedCone :
    IsPolyBoundedDensity ((volume : Measure (Fin 1 → Momentum)).restrict (ClosedForwardConeConfig 1))
      signedConeDensity := by
  refine ⟨(Complex.continuous_ofReal.comp ((by unfold minkNormSq minkDot; fun_prop : Continuous fun p : Fin 1 → Momentum =>
    minkNormSq (p 0) - 1))).aestronglyMeasurable, 4, by norm_num, 2, ae_of_all _ fun p => ?_⟩
  rw [signedConeDensity, Complex.norm_real, Real.norm_eq_abs]
  have hc (μ : Fin 4) : (p 0 μ) ^ 2 ≤ ‖p 0‖ ^ 2 := by
    have hle : |p 0 μ| ≤ ‖p 0‖ := norm_le_pi_norm (p 0) μ
    nlinarith [abs_nonneg (p 0 μ), sq_abs (p 0 μ)]
  have hq : |minkNormSq (p 0)| ≤ 4 * ‖p 0‖ ^ 2 := by
    rw [minkNormSq_eq, abs_le]
    constructor <;> linarith [hc 0, hc 1, hc 2, hc 3, sq_nonneg (p 0 0), sq_nonneg (p 0 1), sq_nonneg (p 0 2), sq_nonneg (p 0 3)]
  have hsum : ∑ k : Fin 1, ‖p k‖ = ‖p 0‖ := by simp
  rw [hsum]
  have habs : |minkNormSq (p 0) - 1| ≤ |minkNormSq (p 0)| + 1 := by
    have := abs_sub (minkNormSq (p 0)) 1; simpa using this
  nlinarith [norm_nonneg (p 0)]

/-- Sign-changing Lorentz-invariant tempered distribution on `V̄₊` (strictly outside positive measures). -/
def signedConeTemperedDist : SchwartzConfig 1 →L[ℂ] ℂ :=
  spectralTemperedDist ((volume : Measure (Fin 1 → Momentum)).restrict (ClosedForwardConeConfig 1))
    signedConeDensity (isPolyTemperedSpectral_volume_restrict 1) isPolyBoundedDensity_signedCone

/-- **Witness 3 (Sign-Changing, Non-Positive-Measure Lorentz-Invariant Tempered Distribution):**
`signedConeDensity` takes both strictly negative and strictly positive values inside `V̄₊`, yet
`signedConeTemperedDist` satisfies `HasForwardConeFourierSupport`, real `SL(2, ℂ)` invariance,
global `ExtendedTube 1` BHW holomorphy, exponential-free polynomial growth, Schwartz boundary
values, and all three sides of `unconditional_tempered_dynamical_cpt_scalar` (`η = 1`). -/
theorem signedConeTemperedDist_unconditional_cpt_witness :
    let W_ext := bhwExtendScalar (temperedLaplace 1 signedConeTemperedDist)
    ((signedConeDensity (fun _ => ![1 / 2, 0, 0, 0])).re < 0 ∧
      0 < (signedConeDensity (fun _ => ![2, 0, 0, 0])).re) ∧
    HasForwardConeFourierSupport 1 signedConeTemperedDist ∧
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube 1) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, W_ext (-z) = W_ext z) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ P Q : ℕ, ∀ z ∈ Spacetime.WightmanTube.ForwardTube 1,
      ‖W_ext z‖ ≤ C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q) ∧
    SatisfiesWLC 1 W_ext 1 ∧
    (∀ φ : SchwartzConfig 1, signedConeTemperedDist φ = 1 * signedConeTemperedDist (revSchwartz 1 φ)) := by
  have hsupp := spectralTemperedDist_fourierSupport
    ((volume : Measure (Fin 1 → Momentum)).restrict (ClosedForwardConeConfig 1))
    signedConeDensity (isPolyTemperedSpectral_volume_restrict 1) isPolyBoundedDensity_signedCone
  have hinv : ∀ (A : SL2C) (φ : SchwartzConfig 1),
      signedConeTemperedDist (sl2ActSchwartz 1 A φ) = signedConeTemperedDist φ := by
    intro A φ
    rw [signedConeTemperedDist, spectralTemperedDist_apply, spectralTemperedDist_apply]
    unfold nPointDistWightman
    have hemb : MeasurableEmbedding (sl2ActConfig A (m := 1)) :=
      (sl2ActConfigCLE 1 A).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hmp : MeasurePreserving (sl2ActConfig A (m := 1))
        ((volume : Measure (Fin 1 → Momentum)).restrict (ClosedForwardConeConfig 1))
        ((volume : Measure (Fin 1 → Momentum)).restrict (ClosedForwardConeConfig 1)) :=
      ⟨(continuous_sl2ActConfig A).measurable, measure_map_sl2ActConfig_volume_restrict A⟩
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_sl2ActSchwartz,
      sl2ActSchwartz_apply, nPointMinkFourierPosCLE_apply]
    have hcancel : sl2ActConfig A⁻¹ (sl2ActConfig A p) = p := by
      funext k; simp [sl2ActConfig, ← sl2Act_mul, sl2Act_one]
    rw [hcancel]
    congr 1; unfold signedConeDensity; congr 2
    exact minkowskiBilin_sl2Act A (p 0) (p 0)
  obtain ⟨hdh, _, _, hpt, _, _, hpoly, _⟩ := unconditional_tempered_bhw_scalar signedConeTemperedDist hsupp hinv
  obtain ⟨heqv1, heqv2⟩ := unconditional_tempered_dynamical_cpt_scalar signedConeTemperedDist (η := 1) hsupp hinv
  have hdist : ∀ φ : SchwartzConfig 1, signedConeTemperedDist φ = 1 * signedConeTemperedDist (revSchwartz 1 φ) := by
    intro φ; rw [one_mul]; congr 1; ext x; rw [revSchwartz_apply]; congr 1; funext k; fin_cases k; rfl
  have hext := heqv2.mpr hdist
  have hsign : (signedConeDensity (fun _ => ![1 / 2, 0, 0, 0])).re < 0 ∧
      0 < (signedConeDensity (fun _ => ![2, 0, 0, 0])).re := by
    constructor <;> simp [signedConeDensity, minkNormSq_eq] <;> norm_num
  exact ⟨hsign, hsupp, hdh, hpt, hpoly, heqv1.mpr hext, hdist⟩

/-- **Non-Vacuous Witness Bundle (4D Tempered Wightman Examples):** Bundles concrete 2-point and
single-field non-vacuity checks (`m > 0` free Klein–Gordon 2-point forward-cone support and
non-constancy, non-zero single-field vectors for free Klein–Gordon and free Dirac, and a 2-point
sign-changing non-positive-measure Lorentz-invariant tempered distribution satisfying `ExtendedTube 1`
BHW holomorphy and `SatisfiesWLC`). The general-`n` theorems themselves live in
`UnconditionalNPointWightmanPaleyWiener.lean`, `UnconditionalNPointWightmanSNAG.lean`, and
`UnconditionalNPointWightmanCPT.lean`. -/
theorem tempered_npoint_wightman_4d_witness_bundle {m : ℝ} (hm : 0 < m) :
    (HasForwardConeFourierSupport 1 (freeScalarTwoPointDist hm) ∧
      temperedLaplace 1 (freeScalarTwoPointDist hm) (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
      temperedLaplace 1 (freeScalarTwoPointDist hm) (fun _ => ![I, 0, 0, 0]) ≠
        temperedLaplace 1 (freeScalarTwoPointDist hm) (fun _ => ![(2 : ℂ) * I, 0, 0, 0])) ∧
    (∃ f₀ : TestFn4D, 0 < ‖((freeScalarPureWightmanField hm).field 0 f₀
      ⟨(freeScalarPureWightmanField hm).Ω, (freeScalarPureWightmanField hm).Ω_mem_domain⟩ :
      BosonicFockHilbert m)‖) ∧
    (∃ f₀ : TestFn4D, 0 < ‖((freeDiracPureWightmanField hm).field 0 f₀
      ⟨(freeDiracPureWightmanField hm).Ω, (freeDiracPureWightmanField hm).Ω_mem_domain⟩ :
      FermionicFockHilbert m)‖) ∧
    ((signedConeDensity (fun _ => ![1 / 2, 0, 0, 0])).re < 0 ∧
      0 < (signedConeDensity (fun _ => ![2, 0, 0, 0])).re ∧
      HasForwardConeFourierSupport 1 signedConeTemperedDist ∧
      DifferentiableOn ℂ (bhwExtendScalar (temperedLaplace 1 signedConeTemperedDist))
        (Spacetime.WightmanTube.ExtendedTube 1) ∧
      SatisfiesWLC 1 (bhwExtendScalar (temperedLaplace 1 signedConeTemperedDist)) 1) := by
  have h1 := freeScalarPureWightmanField_unconditional_bhw_cpt hm
  have h2 := freeScalar_snag_reeh_schlieder_vanishing hm
  have h3 := freeDirac_snag_reeh_schlieder_vanishing hm
  have h4 := signedConeTemperedDist_unconditional_cpt_witness
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1⟩, h2.1, h3.1, ⟨h4.1.1, h4.1.2, h4.2.1, h4.2.2.1, h4.2.2.2.2.2.1⟩⟩

end
end SymmetryPhysics.Spacetime.Wightman
