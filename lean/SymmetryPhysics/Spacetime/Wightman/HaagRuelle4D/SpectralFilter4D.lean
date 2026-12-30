/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.SchwartzConv4D

/-!
# SNAG Spectral Smearing & Isolated Mass-Shell Filtering

Establishes the spectral-filtering operator infrastructure for the 4D Haag–Ruelle scattering
construction:

1. **SNAG Spectral Smearing (`specSmear`, `norm_sq_specSmear`, `filtered_op_vac_eq_specSmear`).**
2. **Isolated Mass-Shell Hypotheses (`MassHyperboloid`, `HasMassGap`, `HasIsolatedMassShell`,
   `IsMassShellFilter`, `exists_massShellFilter_eq_one_on_ball`).**
3. **Core Haag–Ruelle Vacuum Identities (`pureFieldOrAdj_vac_eq_zero_of_fourier_vanish`,
   `filtered_op_adj_vac_eq_zero`, `inner_vac_filtered_op_vac_eq_zero`,
   `filtered_op_vac_eq_of_onShell_eq`, `filtered_packet_vac_const`,
   `filtered_packet_deriv_vac_eq_zero`).**
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 3: SNAG Spectral Smearing & Isolated Mass-Shell Hypotheses -/

/-- Spectral smearing of a vector `ψ ∈ H` against `G : TestFn4D` via spacetime translations:
`specSmear U hcont G ψ = ∫ a : Momentum, G a • U (poincareTrans a) ψ`. -/
def specSmear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (G : TestFn4D) (ψ : H) : H :=
  ∫ a : Momentum, G a • U (poincareTrans a) ψ

lemma integrable_specSmear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (G : TestFn4D) (ψ : H) :
    Integrable (fun a : Momentum => G a • U (poincareTrans a) ψ) volume :=
  (G.integrable.norm.mul_const ‖ψ‖).mono' (G.continuous.smul (hcont ψ)).aestronglyMeasurable
    (ae_of_all _ fun a => by rw [norm_smul, (U _).norm_map])

/-- Exact SNAG spectral Parseval identity for `specSmear`:
`‖specSmear U G ψ‖² = ∫ p : Momentum, ‖minkFourierPos G p‖² ∂(snagDiagMeasure U hcont ψ)`. -/
theorem norm_sq_specSmear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (G : TestFn4D) (ψ : H) :
    ‖specSmear U G ψ‖ ^ 2 =
      ∫ p : Momentum, ‖minkFourierPos G p‖ ^ 2 ∂(snagDiagMeasure U hcont ψ) := by
  let μ := snagDiagMeasure U hcont ψ
  have h1 : (‖specSmear U G ψ‖ ^ 2 : ℂ) = ⟪specSmear U G ψ, specSmear U G ψ⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (specSmear U G ψ)).symm
  have hinner : ⟪specSmear U G ψ, specSmear U G ψ⟫_ℂ =
      ∫ p : Momentum, ((‖minkFourierPos G p‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    have hL : ⟪specSmear U G ψ, specSmear U G ψ⟫_ℂ =
        ∫ a : Momentum, (star (G a)) * ⟪U (poincareTrans a) ψ, specSmear U G ψ⟫_ℂ := by
      have hpull := (innerSL ℂ (specSmear U G ψ)).integral_comp_comm (integrable_specSmear U hcont G ψ)
      have hconj := congr_arg (starRingEnd ℂ) hpull
      simp only [innerSL_apply_apply, inner_conj_symm] at hconj
      change ⟪∫ a, G a • U (poincareTrans a) ψ, specSmear U G ψ⟫_ℂ = _
      rw [← hconj, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [inner_smul_right, map_mul, inner_conj_symm, Complex.star_def]
    have hR (a : Momentum) : ⟪U (poincareTrans a) ψ, specSmear U G ψ⟫_ℂ =
        ∫ b : Momentum, G b * ⟪ψ, U (poincareTrans (b - a)) ψ⟫_ℂ := by
      have hpull := (innerSL ℂ (U (poincareTrans a) ψ)).integral_comp_comm (integrable_specSmear U hcont G ψ)
      simp only [innerSL_apply_apply] at hpull
      change ⟪U (poincareTrans a) ψ, ∫ b, G b • U (poincareTrans b) ψ⟫_ℂ = _
      rw [← hpull]
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      simp only [inner_smul_right]
      congr 1
      calc ⟪U (poincareTrans a) ψ, U (poincareTrans b) ψ⟫_ℂ
          = ⟪U (poincareTrans (-a)) (U (poincareTrans a) ψ),
              U (poincareTrans (-a)) (U (poincareTrans b) ψ)⟫_ℂ :=
            ((U (poincareTrans (-a))).inner_map_map _ _).symm
        _ = ⟪ψ, U (poincareTrans (b - a)) ψ⟫_ℂ := by
            change ⟪(U (poincareTrans (-a)) * U (poincareTrans a)) ψ,
              (U (poincareTrans (-a)) * U (poincareTrans b)) ψ⟫_ℂ = _
            have h1' : poincareTrans (-a) * poincareTrans a = 1 :=
              PoincareCover.ext (one_mul 1) (by change -a + sl2Act 1 a = 0; rw [sl2Act_one, neg_add_cancel])
            have h2' : poincareTrans (-a) * poincareTrans b = poincareTrans (b - a) :=
              PoincareCover.ext (one_mul 1) (by change -a + sl2Act 1 b = b - a; rw [sl2Act_one, neg_add_eq_sub])
            rw [← map_mul, ← map_mul, h1', h2', map_one]; rfl
    rw [hL]; simp_rw [hR]
    have hG_prod : Integrable (fun ab : Momentum × Momentum =>
        star (G ab.1) * G ab.2 * ⟪ψ, U (poincareTrans (ab.2 - ab.1)) ψ⟫_ℂ) (volume.prod volume) := by
      have hcont_f : Continuous fun ab : Momentum × Momentum =>
          star (G ab.1) * G ab.2 * ⟪ψ, U (poincareTrans (ab.2 - ab.1)) ψ⟫_ℂ :=
        ((continuous_star.comp (G.continuous.comp continuous_fst)).mul (G.continuous.comp continuous_snd)).mul
          (continuous_const.inner ((hcont ψ).comp (continuous_snd.sub continuous_fst)))
      exact ((G.integrable.norm.mul_prod G.integrable.norm).mul_const (‖ψ‖ * ‖ψ‖)).mono' hcont_f.aestronglyMeasurable
        (ae_of_all _ fun ab => by
          rw [norm_mul, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [(U _).norm_map])) (by positivity))
    have h3 : (∫ a : Momentum, star (G a) * ∫ b : Momentum, G b * ⟪ψ, U (poincareTrans (b - a)) ψ⟫_ℂ) =
        ∫ ab : Momentum × Momentum, star (G ab.1) * G ab.2 * ⟪ψ, U (poincareTrans (ab.2 - ab.1)) ψ⟫_ℂ
          ∂(volume.prod volume) := by
      rw [integral_prod _ hG_prod]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      dsimp only; rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun b => by ring)
    rw [h3]
    have htriple : Integrable (fun z : (Momentum × Momentum) × Momentum =>
        star (G z.1.1) * G z.1.2 * Complex.exp (I * (minkDot z.2 (z.1.2 - z.1.1) : ℂ)))
        ((volume.prod volume).prod μ) := by
      have hcont_e : Continuous fun z : (Momentum × Momentum) × Momentum =>
          Complex.exp (I * (minkDot z.2 (z.1.2 - z.1.1) : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))
      have hcont_g : Continuous fun z : (Momentum × Momentum) × Momentum => star (G z.1.1) * G z.1.2 :=
        (continuous_star.comp (G.continuous.comp (continuous_fst.comp continuous_fst))).mul
          (G.continuous.comp (continuous_snd.comp continuous_fst))
      exact ((G.integrable.norm.mul_prod G.integrable.norm).mul_prod (integrable_const (1 : ℝ))).mono'
        (hcont_g.mul hcont_e).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [norm_mul, norm_mul, norm_star, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    calc ∫ ab : Momentum × Momentum, star (G ab.1) * G ab.2 * ⟪ψ, U (poincareTrans (ab.2 - ab.1)) ψ⟫_ℂ
            ∂(volume.prod volume)
        = ∫ ab : Momentum × Momentum, ∫ p : Momentum,
            star (G ab.1) * G ab.2 * Complex.exp (I * (minkDot p (ab.2 - ab.1) : ℂ)) ∂μ ∂(volume.prod volume) := by
            refine integral_congr_ae (ae_of_all _ fun ab => ?_)
            dsimp only; rw [snagDiagMeasure_fourier U hcont ψ (ab.2 - ab.1), ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            dsimp only
            have hsym : minkDot (ab.2 - ab.1) p = minkDot p (ab.2 - ab.1) := by unfold minkDot; ring
            rw [hsym]
      _ = ∫ p : Momentum, ∫ ab : Momentum × Momentum,
            star (G ab.1) * G ab.2 * Complex.exp (I * (minkDot p (ab.2 - ab.1) : ℂ))
              ∂(volume.prod volume) ∂μ := MeasureTheory.integral_integral_swap htriple
      _ = ∫ p : Momentum, ((‖minkFourierPos G p‖ ^ 2 : ℝ) : ℂ) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            have hfac (ab : Momentum × Momentum) :
                star (G ab.1) * G ab.2 * Complex.exp (I * (minkDot p (ab.2 - ab.1) : ℂ)) =
                  (star (G ab.1) * Complex.exp (-(I * (minkDot p ab.1 : ℂ)))) *
                  (G ab.2 * Complex.exp (I * (minkDot p ab.2 : ℂ))) := by
              have hsub : minkDot p (ab.2 - ab.1) = minkDot p ab.2 - minkDot p ab.1 := by unfold minkDot; simp; ring
              rw [hsub, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
            dsimp only
            have hprod_eq : (∫ ab : Momentum × Momentum,
                star (G ab.1) * G ab.2 * Complex.exp (I * (minkDot p (ab.2 - ab.1) : ℂ))
                  ∂(volume.prod volume)) =
                (∫ a : Momentum, star (G a) * Complex.exp (-(I * (minkDot p a : ℂ)))) *
                (∫ b : Momentum, G b * Complex.exp (I * (minkDot p b : ℂ))) := by
              have hint_ab : Integrable (fun ab : Momentum × Momentum =>
                  (star (G ab.1) * Complex.exp (-(I * (minkDot p ab.1 : ℂ)))) *
                  (G ab.2 * Complex.exp (I * (minkDot p ab.2 : ℂ)))) (volume.prod volume) := by
                have h1a : Integrable (fun a : Momentum => star (G a) * Complex.exp (-(I * (minkDot p a : ℂ)))) volume :=
                  G.integrable.norm.mono'
                    ((continuous_star.comp G.continuous).mul (Complex.continuous_exp.comp
                      (continuous_neg.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                        (by unfold minkDot; fun_prop)))))).aestronglyMeasurable
                    (ae_of_all _ fun a => by
                      rw [norm_mul, norm_star, show -(I * (minkDot p a : ℂ)) = ((-minkDot p a : ℝ) : ℂ) * I by push_cast; ring,
                        Complex.norm_exp_ofReal_mul_I, mul_one])
                have h1b : Integrable (fun b : Momentum => G b * Complex.exp (I * (minkDot p b : ℂ))) volume :=
                  G.integrable.norm.mono'
                    (G.continuous.mul (Complex.continuous_exp.comp
                      (continuous_const.mul (Complex.continuous_ofReal.comp
                        (by unfold minkDot; fun_prop))))).aestronglyMeasurable
                    (ae_of_all _ fun b => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
                exact h1a.mul_prod h1b
              simp_rw [hfac]; rw [integral_prod _ hint_ab]
              simp_rw [integral_const_mul]; rw [integral_mul_const]
            rw [hprod_eq]
            have hstar : (∫ a : Momentum, star (G a) * Complex.exp (-(I * (minkDot p a : ℂ)))) =
                star (minkFourierPos G p) := by
              unfold minkFourierPos; rw [Complex.star_def, ← integral_conj]
              refine integral_congr_ae (ae_of_all _ fun a => ?_)
              dsimp only; rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
                neg_mul]
            rw [hstar, show (∫ b : Momentum, G b * Complex.exp (I * (minkDot p b : ℂ))) = minkFourierPos G p from rfl]
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hint_sq : Integrable (fun p : Momentum => ((‖minkFourierPos G p‖ ^ 2 : ℝ) : ℂ)) μ := by
    have hbd : ∀ p : Momentum, ‖((‖minkFourierPos G p‖ ^ 2 : ℝ) : ℂ)‖ ≤ (∫ x, ‖G x‖) ^ 2 := fun p => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h1' : ‖minkFourierPos G p‖ ≤ ∫ x, ‖G x‖ := by
        unfold minkFourierPos
        exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          G.integrable.norm (ae_of_all _ fun x => by dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]))
      exact pow_le_pow_left₀ (norm_nonneg _) h1' 2
    exact (integrable_const ((∫ x, ‖G x‖) ^ 2)).mono'
      (Complex.continuous_ofReal.comp ((continuous_minkFourierPos G).norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ hbd)
  have hre := congr_arg Complex.re (h1.trans hinner)
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  have hre_int := Complex.reCLM.integral_comp_comm hint_sq
  change ∫ p : Momentum, ‖minkFourierPos G p‖ ^ 2 ∂μ = (∫ p : Momentum, ((‖minkFourierPos G p‖ ^ 2 : ℝ) : ℂ) ∂μ).re at hre_int
  rw [hre, ← hre_int]

/-- Convolution smearing of a field or adjoint acting on `Ω` equals `specSmear`. -/
theorem filtered_op_vac_eq_specSmear {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (b : Bool) (α : Fin d) (h G : TestFn4D) :
    (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
      specSmear F.U G (pureFieldOrAdj F.toPureWightmanField4D b α h ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
  refine ext_inner_left ℂ fun φ => ?_
  let T : TestFn4D →L[ℂ] ℂ :=
    { toFun := fun f => ⟪φ, (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ
      map_add' := fun f₁ f₂ => by
        have : (pureFieldOrAdj F.toPureWightmanField4D b α (f₁ + f₂) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
            (pureFieldOrAdj F.toPureWightmanField4D b α f₁ ⟨F.Ω, F.Ω_mem_domain⟩ : H) +
            (pureFieldOrAdj F.toPureWightmanField4D b α f₂ ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
          cases b <;> simp [pureFieldOrAdj]
        rw [this, inner_add_right]
      map_smul' := fun c f => by
        have : (pureFieldOrAdj F.toPureWightmanField4D b α (c • f) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
            c • (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
          cases b <;> simp [pureFieldOrAdj]
        rw [this, inner_smul_right]; rfl
      cont := continuous_const.inner (F.pureFieldOrAdj_domain_continuous b α ⟨F.Ω, F.Ω_mem_domain⟩) }
  have h1 := clm_schwartzConv4D_eq_integral T h G
  have h2 : ⟪φ, specSmear F.U G (pureFieldOrAdj F.toPureWightmanField4D b α h ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ =
      ∫ y : Momentum, G y * ⟪φ, F.U (poincareTrans y) (pureFieldOrAdj F.toPureWightmanField4D b α h ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
    have hpull := (innerSL ℂ φ).integral_comp_comm
      (integrable_specSmear F.U F.U_trans_cont G (pureFieldOrAdj F.toPureWightmanField4D b α h ⟨F.Ω, F.Ω_mem_domain⟩ : H))
    simp only [innerSL_apply_apply] at hpull
    change ⟪φ, ∫ y, G y • F.U (poincareTrans y) _⟫_ℂ = _
    rw [← hpull]; refine integral_congr_ae (ae_of_all _ fun y => ?_); simp [inner_smul_right]
  rw [h2]; change T (schwartzConv4D h G) = _; rw [h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [T, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  congr 2
  have hrot : (poincareTrans y).rot⁻¹ = 1 := by simp [poincareTrans]
  have hvac : (⟨F.U (poincareTrans y) F.Ω, F.domain_poincare_inv (poincareTrans y) F.Ω_mem_domain⟩ : F.domain) =
      ⟨F.Ω, F.Ω_mem_domain⟩ := Subtype.ext (F.Ω_inv (poincareTrans y))
  cases b
  · change (F.field α (poincareTestAct (poincareTrans y) h) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
      F.U (poincareTrans y) (F.field α h ⟨F.Ω, F.Ω_mem_domain⟩ : H)
    rw [F.poincare_covariant (poincareTrans y) α h ⟨F.Ω, F.Ω_mem_domain⟩, hrot, hvac]
    simp [Matrix.one_apply]
  · change (F.fieldAdj α (poincareTestAct (poincareTrans y) h) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
      F.U (poincareTrans y) (F.fieldAdj α h ⟨F.Ω, F.Ω_mem_domain⟩ : H)
    rw [F.fieldAdj_poincare_covariant (poincareTrans y) α h ⟨F.Ω, F.Ω_mem_domain⟩, hrot, hvac]
    simp [Matrix.one_apply]

/-! ### Section 4: Isolated Mass Shell & Core Haag–Ruelle Vacuum Identities -/

/-- Upper mass hyperboloid `H_m⁺ = {p ∈ ℝ⁴ | p₀ > 0, p² = m²}`. -/
def MassHyperboloid (m : ℝ) : Set Momentum := {p : Momentum | 0 < p 0 ∧ minkNormSq p = m ^ 2}

/-- Continuum threshold set `{p ∈ V̄₊ | p² ≥ M²}`. -/
def UpperMassCone (M : ℝ) : Set Momentum :=
  {p : Momentum | p ∈ Spacetime.WightmanTube.ClosedForwardCone ∧ M ^ 2 ≤ minkNormSq p}

/-- **Spectral Mass Gap `m > 0`:** the SNAG joint energy-momentum PVM is supported on
`{0} ∪ {p ∈ V̄₊ | p² ≥ m²}`. -/
def HasMassGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) (m : ℝ) : Prop :=
  (snagCovariantMomentumPVM U hcont).E ({0} ∪ UpperMassCone m) = 1

/-- **Isolated Upper Mass Hyperboloid `0 < m < M`:** the SNAG joint energy-momentum PVM is
supported on `{0} ∪ H_m⁺ ∪ {p ∈ V̄₊ | p² ≥ M²}`. -/
def HasIsolatedMassShell {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) (m M : ℝ) : Prop :=
  (snagCovariantMomentumPVM U hcont).E ({0} ∪ MassHyperboloid m ∪ UpperMassCone M) = 1

lemma continuous_minkNormSq : Continuous minkNormSq := by
  have heq : minkNormSq = fun p : Momentum => p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 :=
    funext minkNormSq_eq
  rw [heq]; fun_prop

/-- Measurability of `MassHyperboloid m` and `UpperMassCone M`. -/
lemma measurableSet_massHyperboloid (m : ℝ) : MeasurableSet (MassHyperboloid m) :=
  (measurableSet_lt measurable_const (continuous_apply 0).measurable).inter
    (isClosed_eq continuous_minkNormSq continuous_const).measurableSet

lemma measurableSet_upperMassCone (M : ℝ) : MeasurableSet (UpperMassCone M) :=
  (closedForwardCone_eq ▸ closedForwardCone_measurable).inter
    (isClosed_le continuous_const continuous_minkNormSq).measurableSet

/-- An isolated mass shell `0 < m < M` implies a spectral mass gap `m`. -/
theorem hasMassGap_of_isolatedMassShell {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M) (hiso : HasIsolatedMassShell U hcont m M) :
    HasMassGap U hcont m := by
  have hsub : {0} ∪ MassHyperboloid m ∪ UpperMassCone M ⊆ {0} ∪ UpperMassCone m := by
    rintro p ((rfl | ⟨hp0, hp2⟩) | ⟨hfc, hp2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hp0.le, by unfold minkowskiQuad; rw [minkNormSq_eq] at hp2; nlinarith⟩, hp2.ge⟩
    · exact Or.inr ⟨hfc, le_trans (by nlinarith) hp2⟩
  have hS1 : MeasurableSet ({0} ∪ MassHyperboloid m ∪ UpperMassCone M) :=
    ((measurableSet_singleton 0).union (measurableSet_massHyperboloid m)).union (measurableSet_upperMassCone M)
  have hS2 : MeasurableSet ({0} ∪ UpperMassCone m) :=
    (measurableSet_singleton 0).union (measurableSet_upperMassCone m)
  let P := snagCovariantMomentumPVM U hcont
  have hmul : P.E ({0} ∪ MassHyperboloid m ∪ UpperMassCone M) ∘L P.E ({0} ∪ UpperMassCone m) =
      P.E ({0} ∪ MassHyperboloid m ∪ UpperMassCone M) := by
    have h := (P.inter hS1 hS2).symm
    rwa [Set.inter_eq_left.mpr hsub] at h
  rw [hiso] at hmul
  ext v; exact congr_arg (fun L : H →L[ℂ] H => L v) hmul

/-- **Haag–Ruelle Mass-Shell Filter (`IsMassShellFilter m M h`):**
A Schwartz filter `h : TestFn4D` whose 4D Minkowski Fourier transform vanishes at `0`, vanishes on
the multi-particle continuum `UpperMassCone M`, and vanishes on `-ClosedForwardCone` (so `h*`
annihilates the entire physical spectrum `V̄₊`). -/
def IsMassShellFilter (_m M : ℝ) (h : TestFn4D) : Prop :=
  minkFourierPos h 0 = 0 ∧
  (∀ p ∈ UpperMassCone M, minkFourierPos h p = 0) ∧
  (∀ p ∈ Spacetime.WightmanTube.ClosedForwardCone, minkFourierPos h (-p) = 0)

/-- Spectral support helper: under `P.E S = 1` for a measurable set `S`, `snagDiagMeasure` gives
zero measure to `Sᶜ`. -/
lemma snagDiagMeasure_compl_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    {S : Set Momentum} (hS : MeasurableSet S) (hP : (snagCovariantMomentumPVM U hcont).E S = 1) (ψ : H) :
    snagDiagMeasure U hcont ψ Sᶜ = 0 := by
  have hcompl : (snagCovariantMomentumPVM U hcont).E Sᶜ ψ = 0 := by
    have h := congr_arg (fun T : H →L[ℂ] H => T ψ) (pvm_compl (snagCovariantMomentumPVM U hcont) hS)
    rw [hP] at h; simpa using h
  have hreal : (snagDiagMeasure U hcont ψ).real Sᶜ = 0 := by
    have h1 := inner_snagProj_self U hcont Sᶜ ψ
    change ⟪ψ, (snagCovariantMomentumPVM U hcont).E Sᶜ ψ⟫_ℂ = _ at h1
    rw [hcompl, inner_zero_right] at h1; exact_mod_cast h1.symm
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal; exact hreal.resolve_right (measure_ne_top _ _)

/-- **SNAG Spectral Annihilation of Vacuum Field Vectors (`pureFieldOrAdj_vac_eq_zero_of_fourier_vanish`):**
If the SNAG momentum PVM is supported on a measurable set `S` (`P.E S = 1`) and `f : TestFn4D`
satisfies `minkFourierPos f p = 0` for all `p ∈ S`, then `(pureFieldOrAdj F b α f Ω : H) = 0`. -/
theorem pureFieldOrAdj_vac_eq_zero_of_fourier_vanish {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {S : Set Momentum} (hS : MeasurableSet S)
    (hP : (snagCovariantMomentumPVM F.U F.U_trans_cont).E S = 1)
    (b : Bool) (α : Fin d) {f : TestFn4D} (hf : ∀ p ∈ S, minkFourierPos f p = 0) :
    (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨F.Ω, F.Ω_mem_domain⟩ : H) = 0 := by
  set u : H := (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)
  have hsm0 : specSmear F.U gaussChi0 u = 0 := by
    have hcomm : specSmear F.U gaussChi0 u =
        specSmear F.U f (pureFieldOrAdj F.toPureWightmanField4D b α gaussChi0 ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
      rw [← filtered_op_vac_eq_specSmear F b α f gaussChi0, schwartzConv4D_comm,
        filtered_op_vac_eq_specSmear F b α gaussChi0 f]
    rw [hcomm]
    have hsq : ‖specSmear F.U f (pureFieldOrAdj F.toPureWightmanField4D b α gaussChi0 ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 = 0 := by
      rw [norm_sq_specSmear F.U F.U_trans_cont]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr (snagDiagMeasure_compl_eq_zero F.U F.U_trans_cont hS hP _)] with p hp
      simp [hf p hp]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let μ := snagDiagMeasure F.U F.U_trans_cont u
  have hint0 : ∫ p : Momentum, ‖minkFourierPos gaussChi0 p‖ ^ 2 ∂μ = 0 := by
    rw [← norm_sq_specSmear F.U F.U_trans_cont gaussChi0 u, hsm0, norm_zero, zero_pow two_ne_zero]
  have hint_int : Integrable (fun p : Momentum => ‖minkFourierPos gaussChi0 p‖ ^ 2) μ := by
    have hbd : ∀ p : Momentum, ‖‖minkFourierPos gaussChi0 p‖ ^ 2‖ ≤ (∫ x, ‖gaussChi0 x‖) ^ 2 := fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖minkFourierPos gaussChi0 p‖ ≤ ∫ x, ‖gaussChi0 x‖ := by
        unfold minkFourierPos
        exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          gaussChi0.integrable.norm (ae_of_all _ fun x => by dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact (integrable_const _).mono' ((continuous_minkFourierPos gaussChi0).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ hbd)
  have hae0 : (fun p : Momentum => ‖minkFourierPos gaussChi0 p‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_int).mp hint0
  have hμ0 : μ Set.univ = 0 := by
    have hsub : (Set.univ : Set Momentum) ⊆ {p | ‖minkFourierPos gaussChi0 p‖ ^ 2 ≠ 0} := fun p _ =>
      (pow_pos (norm_minkFourierPos_gaussChi0_pos p) 2).ne'
    exact measure_mono_null hsub (ae_iff.mp hae0)
  have hnorm0 : ⟪u, u⟫_ℂ = 0 := by
    have h0 := snagDiagMeasure_fourier F.U F.U_trans_cont u 0
    have hdot0 : ∀ p : Momentum, minkDot 0 p = 0 := fun p => by unfold minkDot; simp
    simp only [poincareTrans_zero, map_one, hdot0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    change ⟪u, u⟫_ℂ = ∫ _ : Momentum, (1 : ℂ) ∂μ at h0
    rw [h0, integral_const, Measure.real, hμ0]; simp
  exact inner_self_eq_zero.mp hnorm0

/-- **Adjoint Annihilation of the Vacuum (`B(G)† Ω = 0`):**
For any `IsMassShellFilter m M h` and any `G : TestFn4D`, the adjoint of the convolved operator
annihilates `Ω`. -/
theorem filtered_op_adj_vac_eq_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m M : ℝ} (b : Bool) (α : Fin d) {h : TestFn4D}
    (hh : IsMassShellFilter m M h) (G : TestFn4D) :
    (pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn (schwartzConv4D h G))
      ⟨F.Ω, F.Ω_mem_domain⟩ : H) = 0 := by
  refine pureFieldOrAdj_vac_eq_zero_of_fourier_vanish F closedForwardCone_measurable F.spectral_condition (!b) α ?_
  intro p hp
  rw [minkFourierPos_conjTestFn, minkFourierPos_schwartzConv4D, hh.2.2 p (closedForwardCone_eq ▸ hp), mul_zero, star_zero]

/-- **Vanishing Vacuum Expectation Value (`⟪Ω, B(G) Ω⟫ = 0`):** -/
theorem inner_vac_filtered_op_vac_eq_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m M : ℝ} (b : Bool) (α : Fin d) {h : TestFn4D}
    (hh : IsMassShellFilter m M h) (G : TestFn4D) :
    ⟪F.Ω, (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G)
      ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ = 0 := by
  have hadj : ⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn (schwartzConv4D h G))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H), F.Ω⟫_ℂ =
      ⟪F.Ω, (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G)
        ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
    rw [← inner_conj_symm]
    cases b
    · change starRingEnd ℂ ⟪(⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1,
        (F.fieldAdj α (conjTestFn (schwartzConv4D h G)) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ = _
      rw [← F.field_adj_inner α (schwartzConv4D h G) ⟨F.Ω, F.Ω_mem_domain⟩ ⟨F.Ω, F.Ω_mem_domain⟩, inner_conj_symm]; rfl
    · change starRingEnd ℂ ⟪(⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1,
        (F.field α (conjTestFn (schwartzConv4D h G)) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ = _
      have h1 := F.field_adj_inner α (conjTestFn (schwartzConv4D h G)) ⟨F.Ω, F.Ω_mem_domain⟩ ⟨F.Ω, F.Ω_mem_domain⟩
      have hcc : conjTestFn (conjTestFn (schwartzConv4D h G)) = schwartzConv4D h G := by
        ext x; simp [conjTestFn_apply]
      rw [hcc] at h1
      rw [inner_conj_symm, h1]; rfl
  rw [← hadj, filtered_op_adj_vac_eq_zero F b α hh G, inner_zero_left]

/-- **Universal Mass-Shell Equivalence on `Ω`:**
Under `HasIsolatedMassShell F.U F.U_trans_cont m M` and `IsMassShellFilter m M h`, if `G₁, G₂`
have the same 4D Minkowski Fourier transform on `MassHyperboloid m`, then `B(G₁) Ω = B(G₂) Ω`. -/
theorem filtered_op_vac_eq_of_onShell_eq {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m M : ℝ}
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M)
    (b : Bool) (α : Fin d) {h : TestFn4D} (hh : IsMassShellFilter m M h) {G₁ G₂ : TestFn4D}
    (heq : ∀ p ∈ MassHyperboloid m, minkFourierPos G₁ p = minkFourierPos G₂ p) :
    (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G₁) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
      (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G₂) ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
  have hS : MeasurableSet ({0} ∪ MassHyperboloid m ∪ UpperMassCone M) :=
    ((measurableSet_singleton 0).union (measurableSet_massHyperboloid m)).union (measurableSet_upperMassCone M)
  have hsub0 : (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h (G₁ - G₂)) ⟨F.Ω, F.Ω_mem_domain⟩ : H) = 0 := by
    refine pureFieldOrAdj_vac_eq_zero_of_fourier_vanish F hS hiso b α ?_
    rintro p ((rfl | hp_shell) | hp_hi)
    · rw [minkFourierPos_schwartzConv4D, hh.1, mul_zero]
    · rw [minkFourierPos_schwartzConv4D]
      have hlin : minkFourierPos (G₁ - G₂) p = minkFourierPos G₁ p - minkFourierPos G₂ p := by
        rw [← minkFourierPosCLE_apply, ← minkFourierPosCLE_apply, ← minkFourierPosCLE_apply, map_sub]; rfl
      rw [hlin, heq p hp_shell, sub_self, zero_mul]
    · rw [minkFourierPos_schwartzConv4D, hh.2.1 p hp_hi, mul_zero]
  have hlin_op : (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h (G₁ - G₂)) ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
      (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G₁) ⟨F.Ω, F.Ω_mem_domain⟩ : H) -
      (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h G₂) ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
    have h1 : schwartzConv4D h (G₁ - G₂) = schwartzConv4D h G₁ - schwartzConv4D h G₂ := by
      rw [← schwartzConv4DCLM_apply, ← schwartzConv4DCLM_apply, ← schwartzConv4DCLM_apply, map_sub]
    rw [h1]; cases b <;> simp [pureFieldOrAdj]
  exact sub_eq_zero.mp (hlin_op.symm.trans hsub0)

/-- **Time-Independence of 1-Particle Haag–Ruelle States (`B(F_t^{cov}(g)) Ω = B(F_0^{cov}(g)) Ω`):** -/
theorem filtered_packet_vac_const {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m M : ℝ} (hm : 0 < m)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M)
    (b : Bool) (α : Fin d) {h : TestFn4D} (hh : IsMassShellFilter m M h)
    (χ : TimeWindow1D) (g : MomProfile3D) (t : ℝ) :
    (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h (covTimeSmearedPacket hm χ t g))
      ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
      (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h (covTimeSmearedPacket hm χ 0 g))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
  refine filtered_op_vac_eq_of_onShell_eq F hiso b α hh ?_
  rintro p ⟨hp0, hp2⟩
  have hpeq : p = onShellFourMom hm (spatialVec p) := by
    ext μ; fin_cases μ
    · change p 0 = onShellFourMom hm (spatialVec p) 0
      rw [onShellFourMom_zero]; unfold omegaMass massShellEnergy spatialVec
      have hsq : p 0 ^ 2 = m ^ 2 + ∑ j : Fin 3, (p j.succ) ^ 2 := by
        rw [Fin.sum_univ_three]; rw [minkNormSq_eq] at hp2
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl]; linarith
      rw [← hsq, Real.sqrt_sq hp0.le]
    · simp [onShellFourMom_one, spatialVec]
    · simp [onShellFourMom_two, spatialVec]
    · simp [onShellFourMom_three, spatialVec]
  rw [hpeq, minkFourierPos_covTimeSmearedPacket_onShell, minkFourierPos_covTimeSmearedPacket_onShell]

/-- **Vanishing of Time-Derivative Operator on `Ω` (`B(Ḟ_t^{cov}(g)) Ω = 0`):** -/
theorem filtered_packet_deriv_vac_eq_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m M : ℝ} (hm : 0 < m)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M)
    (b : Bool) (α : Fin d) {h : TestFn4D} (hh : IsMassShellFilter m M h)
    (χ : TimeWindow1D) (g : MomProfile3D) (t : ℝ) :
    (pureFieldOrAdj F.toPureWightmanField4D b α (schwartzConv4D h (covTimeSmearedPacket hm χ.negDeriv t g))
      ⟨F.Ω, F.Ω_mem_domain⟩ : H) = 0 := by
  have h0 := filtered_op_vac_eq_of_onShell_eq F hiso b α hh
    (G₁ := covTimeSmearedPacket hm χ.negDeriv t g) (G₂ := 0) (by
      rintro p ⟨hp0, hp2⟩
      have hpeq : p = onShellFourMom hm (spatialVec p) := by
        ext μ; fin_cases μ
        · change p 0 = onShellFourMom hm (spatialVec p) 0
          rw [onShellFourMom_zero]; unfold omegaMass massShellEnergy spatialVec
          have hsq : p 0 ^ 2 = m ^ 2 + ∑ j : Fin 3, (p j.succ) ^ 2 := by
            rw [Fin.sum_univ_three]; rw [minkNormSq_eq] at hp2
            simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl]; linarith
          rw [← hsq, Real.sqrt_sq hp0.le]
        · simp [onShellFourMom_one, spatialVec]
        · simp [onShellFourMom_two, spatialVec]
        · simp [onShellFourMom_three, spatialVec]
      rw [hpeq, minkFourierPos_covTimeSmearedPacket_negDeriv_onShell]
      unfold minkFourierPos; simp)
  have hconv0 : schwartzConv4D h 0 = 0 := by rw [← schwartzConv4DCLM_apply, map_zero]
  rw [h0, hconv0]; cases b <;> simp [pureFieldOrAdj]

/-- **Existence of Smooth Mass-Shell Filters:**
For every `0 < m < M` and every radius `R ≥ 0`, there exists a Schwartz filter `h : TestFn4D`
satisfying `IsMassShellFilter m M h` such that `minkFourierPos h p = 1` for every
`p ∈ MassHyperboloid m` with `‖spatialVec p‖ ≤ R`. -/
theorem exists_massShellFilter_eq_one_on_ball {m M R : ℝ} (hm : 0 < m) (hmM : m < M) (_hR : 0 ≤ R) :
    ∃ h : TestFn4D, IsMassShellFilter m M h ∧
      ∀ p ∈ MassHyperboloid m, ‖spatialVec p‖ ≤ R → minkFourierPos h p = 1 := by
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  let E_max : ℝ := Real.sqrt (m ^ 2 + 3 * R ^ 2) + 1
  have hE_pos : 0 < E_max := by dsimp only [E_max]; positivity
  let a₁ : Momentum → ℝ := fun p => Real.smoothTransition ((p 0 - m / 4) / (m / 4))
  let a₂ : Momentum → ℝ := fun p => Real.smoothTransition ((M ^ 2 - minkNormSq p) / ((M ^ 2 - m ^ 2) / 2))
  let a₃ : Momentum → ℝ := fun p => Real.smoothTransition (2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / (4 * E_max ^ 2))
  let hhat_fn : Momentum → ℂ := fun p => ((a₁ p * a₂ p * a₃ p : ℝ) : ℂ)
  have hproj (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => p μ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have hsm_a1 : ContDiff ℝ (⊤ : ℕ∞) a₁ := hT_sm.comp (((hproj 0).sub contDiff_const).div_const _)
  have hsm_mink : ContDiff ℝ (⊤ : ℕ∞) minkNormSq := by
    have heq : minkNormSq = fun p : Momentum => p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 :=
      funext minkNormSq_eq
    rw [heq]; exact ((((hproj 0).pow 2).sub ((hproj 1).pow 2)).sub ((hproj 2).pow 2)).sub ((hproj 3).pow 2)
  have hsm_a2 : ContDiff ℝ (⊤ : ℕ∞) a₂ := hT_sm.comp ((contDiff_const.sub hsm_mink).div_const _)
  have hsm_e4 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) :=
    ((((hproj 0).pow 2).add ((hproj 1).pow 2)).add ((hproj 2).pow 2)).add ((hproj 3).pow 2)
  have hsm_a3 : ContDiff ℝ (⊤ : ℕ∞) a₃ := hT_sm.comp (contDiff_const.sub (hsm_e4.div_const _))
  have hsm_hhat : ContDiff ℝ (⊤ : ℕ∞) hhat_fn :=
    Complex.ofRealCLM.contDiff.comp ((hsm_a1.mul hsm_a2).mul hsm_a3)
  have hcomp_hhat : HasCompactSupport hhat_fn :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (4 * E_max)) fun p hp => by
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hge : 8 * E_max ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
        obtain ⟨μ, _, hμ⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun ν => |p ν|) ⟨0, Finset.mem_univ 0⟩
        have hnorm : ‖p‖ = |p μ| := le_antisymm
          ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun ν => by simpa [Real.norm_eq_abs] using hμ ν (Finset.mem_univ ν))
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p μ)
        have hsq : (4 * E_max) ^ 2 ≤ p μ ^ 2 := by
          rw [← sq_abs (p μ)]; exact pow_le_pow_left₀ (by positivity) (by rw [← hnorm]; exact hnot.le) 2
        fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hsq <;>
          nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3), sq_pos_of_pos hE_pos]
      have ha3_0 : a₃ p = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith)
      exact hp (by simp [hhat_fn, ha3_0])
  let hhat : TestFn4D := hcomp_hhat.toSchwartzMap hsm_hhat
  refine ⟨minkFourierPosCLE.symm hhat, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← minkFourierPosCLE_apply, minkFourierPosCLE.apply_symm_apply]
    change hhat_fn 0 = 0
    have ha1 : a₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by
      simp only [Pi.zero_apply, zero_sub]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp [hhat_fn, ha1]
  · intro p ⟨_, hpM⟩
    rw [← minkFourierPosCLE_apply, minkFourierPosCLE.apply_symm_apply]
    change hhat_fn p = 0
    have ha2 : a₂ p = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))
    simp [hhat_fn, ha2]
  · intro p ⟨hp0, _⟩
    rw [← minkFourierPosCLE_apply, minkFourierPosCLE.apply_symm_apply]
    change hhat_fn (-p) = 0
    have ha1 : a₁ (-p) = 0 := Real.smoothTransition.zero_of_nonpos (by
      simp only [Pi.neg_apply]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp [hhat_fn, ha1]
  · intro p ⟨hp0, hp2⟩ hsp
    rw [← minkFourierPosCLE_apply, minkFourierPosCLE.apply_symm_apply]
    change hhat_fn p = 1
    have hp0_ge : m ≤ p 0 := by
      have hsq : m ^ 2 ≤ p 0 ^ 2 := by rw [minkNormSq_eq] at hp2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      nlinarith
    have ha1 : a₁ p = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by positivity)]; linarith)
    have ha2 : a₂ p = 1 := Real.smoothTransition.one_of_one_le (by
      rw [hp2, one_le_div (by nlinarith)]; nlinarith)
    have hsp_sq : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 3 * R ^ 2 := by
      have h := (euc3Sq_le_three_norm_sq (spatialVec p)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsp 2) (by norm_num))
      simpa [euc3Sq, spatialVec] using h
    have hp0_sq : p 0 ^ 2 ≤ m ^ 2 + 3 * R ^ 2 := by rw [minkNormSq_eq] at hp2; linarith
    have he4_le : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 4 * E_max ^ 2 := by
      have hE2 : m ^ 2 + 3 * R ^ 2 ≤ E_max ^ 2 := by
        have h1 : Real.sqrt (m ^ 2 + 3 * R ^ 2) ≤ E_max := by dsimp only [E_max]; linarith
        calc m ^ 2 + 3 * R ^ 2 = (Real.sqrt (m ^ 2 + 3 * R ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ E_max ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      nlinarith [sq_nonneg m]
    have ha3 : a₃ p = 1 := Real.smoothTransition.one_of_one_le (by
      have hdiv : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / (4 * E_max ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr he4_le
      linarith)
    simp [hhat_fn, ha1, ha2, ha3]

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
