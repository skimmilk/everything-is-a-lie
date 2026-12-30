/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.LandauQ1ZeroMode

/-!
# Multi-Flavor `Q = 0` Flat-Connection Partition Function & Exact `Q = 1` Holonomy Cancellation

Builds the `N_f`-flavor `Q = 0` flat-connection torus partition function `Z_{0, N_f}(L₁, L₂)`
and proves exact cancellation against the `Q = +1` Landau zero-mode holonomy integral at every
finite volume `T²(L₁, L₂)`:

1. **Multi-Flavor Flat-Connection Partition Function (`multiFlavorFlatPartitionRect`,
   `multiFlavorFlatPartitionRect_eq_setIntegral`, `multiFlavorFlatPartitionRect_pos`,
   `multiFlavorFlatPartitionRect_modular_S`):**
   integrates `(detFlat L₁ L₂ ν α)^{N_f}` over `α ∈ [0, 1]²`, proves strict positivity,
   spin-structure independence, `N_f = 1` agreement with `flatPartitionRect`, and modular
   `S`-invariance (`L₁ ↔ L₂`).
2. **Exact `Q = +1` Holonomy-Integral Cancellation & `L²` Normalization
   (`integral_landauQ1HolModeRect_pow_eq`, `integral_norm_sq_landauQ1HolModeRect`):**
   proves `∫_{[0,1]²} |ψ(x; α)|^{2 N_f} d²α = (L₁ L₂ Z_flat)^{-N_f} · Z_{0, N_f}(L₁, L₂)` for
   every `N_f : ℕ` and `x ∈ ℝ²`, and deduces `∫_{T²} |ψ(x; α)|² d²x = 1` for every `α ∈ ℝ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-- Exact `N_f`-flavor `Q = 0` flat-connection torus partition function:
`Z_{0, N_f}(L₁, L₂) = ∫_{α ∈ [0, 1]²} (detFlat L₁ L₂ (0, 0) α)^{N_f} d²α`. -/
def multiFlavorFlatPartitionRect (L₁ L₂ : ℝ) (Nf : ℕ) : ℝ :=
  ∫ α in unitSquare, (detFlat L₁ L₂ (0, 0) α) ^ Nf

lemma intervalIntegral_periodic_shift {g : ℝ → ℝ} (hper : Function.Periodic g 1) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, g (t + c) = ∫ t in (0 : ℝ)..1, g t := by
  have h1 := intervalIntegral.integral_comp_add_right g c (a := (0 : ℝ)) (b := 1)
  rw [zero_add] at h1
  rw [h1]
  have h2 := hper.intervalIntegral_add_eq c 0
  simpa [add_comm] using h2

lemma intervalIntegral_periodic_neg_shift {g : ℝ → ℝ} (hper : Function.Periodic g 1) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, g (c - t) = ∫ t in (0 : ℝ)..1, g t := by
  have h1 := intervalIntegral.integral_comp_sub_left g c (a := (0 : ℝ)) (b := 1)
  rw [sub_zero] at h1
  rw [h1]
  have h2 := hper.intervalIntegral_add_eq (c - 1) 0
  have heq : c - 1 + 1 = c := by ring
  simpa [heq] using h2

/-- **Exact Spin-Structure Independence of `Z_{0, N_f}(L₁, L₂)`:**
for EVERY `L₁, L₂ > 0`, `Nf : ℕ`, and spin structure `ν ∈ ℝ²`,
`∫ α in [0, 1]², (detFlat L₁ L₂ ν α)^{N_f} = multiFlavorFlatPartitionRect L₁ L₂ Nf`. -/
theorem multiFlavorFlatPartitionRect_eq_setIntegral {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (Nf : ℕ) (ν : ℝ × ℝ) :
    ∫ α in unitSquare, (detFlat L₁ L₂ ν α) ^ Nf = multiFlavorFlatPartitionRect L₁ L₂ Nf := by
  have hcont : ∀ μ : ℝ × ℝ, Continuous (fun α : ℝ × ℝ => (detFlat L₁ L₂ μ α) ^ Nf) := fun μ =>
    (continuous_detFlat hL₁ hL₂ μ).pow Nf
  have hrew : ∀ μ : ℝ × ℝ, ∫ α in unitSquare, (detFlat L₁ L₂ μ α) ^ Nf =
      ∫ α₁ in (0 : ℝ)..1, ∫ α₂ in (0 : ℝ)..1, (detFlat L₁ L₂ μ (α₁, α₂)) ^ Nf := fun μ => by
    have hint : IntegrableOn (fun α => (detFlat L₁ L₂ μ α) ^ Nf)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      (hcont μ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hint]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold multiFlavorFlatPartitionRect
  rw [hrew ν, hrew (0, 0)]
  have hshift_eq : ∀ α₁ α₂ : ℝ, detFlat L₁ L₂ ν (α₁, α₂) = detFlat L₁ L₂ (0, 0) (α₁ + ν.1, α₂ + ν.2) :=
    fun α₁ α₂ => by unfold detFlat; simp [add_comm]
  simp_rw [hshift_eq]
  have hinner : ∀ α₁ : ℝ, ∫ α₂ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (α₁ + ν.1, α₂ + ν.2)) ^ Nf =
      ∫ α₂ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (α₁ + ν.1, α₂)) ^ Nf := fun α₁ =>
    intervalIntegral_periodic_shift (g := fun t => (detFlat L₁ L₂ (0, 0) (α₁ + ν.1, t)) ^ Nf)
      (fun t => by dsimp only; rw [(detFlat_periodic hL₁ hL₂ (0, 0) (α₁ + ν.1, t)).2]) ν.2
  simp_rw [hinner]
  exact intervalIntegral_periodic_shift
    (g := fun t => ∫ α₂ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (t, α₂)) ^ Nf)
    (fun t => intervalIntegral.integral_congr fun α₂ _ => by
      rw [(detFlat_periodic hL₁ hL₂ (0, 0) (t, α₂)).1]) ν.1

theorem multiFlavorFlatPartitionRect_one {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    multiFlavorFlatPartitionRect L₁ L₂ 1 = flatPartitionRect L₁ L₂ := by
  unfold multiFlavorFlatPartitionRect
  simp_rw [pow_one]
  exact flatPartitionRect_eq_setIntegral hL₁ hL₂ (0, 0)

/-- Strict positivity of `multiFlavorFlatPartitionRect L₁ L₂ Nf` for EVERY `L₁, L₂ > 0` and `Nf : ℕ`. -/
theorem multiFlavorFlatPartitionRect_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (Nf : ℕ) :
    0 < multiFlavorFlatPartitionRect L₁ L₂ Nf := by
  have hcont : Continuous (fun α : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) α) ^ Nf) :=
    (continuous_detFlat hL₁ hL₂ (0, 0)).pow Nf
  have hhalf_pos : 0 < detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2) := by
    refine lt_of_le_of_ne (detFlat_nonneg _ _ _ _) (Ne.symm ?_)
    intro h0
    obtain ⟨⟨m, hm⟩, _⟩ := (detFlat_eq_zero_iff hL₁ hL₂ (0, 0) (1 / 2, 1 / 2)).mp h0
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * (m : ℝ) by linarith)
    omega
  have hpow_pos : 0 < (detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf := pow_pos hhalf_pos Nf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    ((detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf / 2) (by positivity)
  set r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  set B : Set (ℝ × ℝ) := Set.Icc (1 / 2 - r) (1 / 2 + r) ×ˢ Set.Icc (1 / 2 - r) (1 / 2 + r)
  have hB_sub : B ⊆ unitSquare := by
    intro α hα
    have hr4 : r ≤ 1 / 4 := min_le_right _ _
    exact ⟨⟨by linarith [hα.1.1], by linarith [hα.1.2]⟩, ⟨by linarith [hα.2.1], by linarith [hα.2.2]⟩⟩
  have hB_lb : ∀ α ∈ B, (detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf / 2 ≤ (detFlat L₁ L₂ (0, 0) α) ^ Nf := by
    intro α hα
    have hdist : dist α (1 / 2, 1 / 2) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hr2 : r ≤ δ / 2 := min_le_left _ _
      constructor <;> rw [Real.dist_eq, abs_lt]
      · exact ⟨by linarith [hα.1.1], by linarith [hα.1.2]⟩
      · exact ⟨by linarith [hα.2.1], by linarith [hα.2.2]⟩
    have hval := hδ hdist; rw [Real.dist_eq] at hval; linarith [(abs_lt.mp hval).1]
  have hint_sq : IntegrableOn (fun α : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) α) ^ Nf) unitSquare volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_B : IntegrableOn (fun α : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) α) ^ Nf) B volume :=
    hint_sq.mono_set hB_sub
  have hmeas_B : volume.real B = (2 * r) ^ 2 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have h1 : ((detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf / 2) * (2 * r) ^ 2 ≤
      ∫ α in B, (detFlat L₁ L₂ (0, 0) α) ^ Nf := by
    have hconst : ∫ _ in B, ((detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf / 2) =
        ((detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf / 2) * (2 * r) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hmeas_B, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) hint_B
      (measurableSet_Icc.prod measurableSet_Icc) hB_lb
  have h2 : ∫ α in B, (detFlat L₁ L₂ (0, 0) α) ^ Nf ≤ multiFlavorFlatPartitionRect L₁ L₂ Nf :=
    setIntegral_mono_set hint_sq (ae_of_all _ fun α => pow_nonneg (detFlat_nonneg _ _ _ _) Nf)
      (Eventually.of_forall hB_sub)
  have hpos_lb : 0 < ((detFlat L₁ L₂ (0, 0) (1 / 2, 1 / 2)) ^ Nf / 2) * (2 * r) ^ 2 := by positivity
  linarith

/-- Exact modular `S`-invariance (`L₁ ↔ L₂`) of `multiFlavorFlatPartitionRect`. -/
theorem multiFlavorFlatPartitionRect_modular_S {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (Nf : ℕ) :
    multiFlavorFlatPartitionRect L₁ L₂ Nf = multiFlavorFlatPartitionRect L₂ L₁ Nf := by
  have hrew : ∀ (A B : ℝ) (_hA : 0 < A) (_hB : 0 < B),
      multiFlavorFlatPartitionRect A B Nf =
        ∫ α₁ in (0 : ℝ)..1, ∫ α₂ in (0 : ℝ)..1, (detFlat A B (0, 0) (α₁, α₂)) ^ Nf := fun A B hA hB => by
    unfold multiFlavorFlatPartitionRect
    have hint : IntegrableOn (fun α => (detFlat A B (0, 0) α) ^ Nf)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      ((continuous_detFlat hA hB (0, 0)).pow Nf).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hint]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hrew L₁ L₂ hL₁ hL₂, hrew L₂ L₁ hL₂ hL₁]
  have hswap : ∫ α₁ in (0 : ℝ)..1, ∫ α₂ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (α₁, α₂)) ^ Nf =
      ∫ α₂ in (0 : ℝ)..1, ∫ α₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (α₁, α₂)) ^ Nf := by
    have hint : Integrable (Function.uncurry fun α₁ α₂ => (detFlat L₁ L₂ (0, 0) (α₁, α₂)) ^ Nf)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have h1 : IntegrableOn (fun α => (detFlat L₁ L₂ (0, 0) α) ^ Nf)
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
        (((continuous_detFlat hL₁ hL₂ (0, 0)).pow Nf).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at h1; exact h1
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hint
  rw [hswap]
  refine intervalIntegral.integral_congr fun α₂ _ => intervalIntegral.integral_congr fun α₁ _ => ?_
  rw [detFlat_modular_S_invariance hL₁ hL₂ (0, 0) (α₁, α₂)]

/-- **Exact `Q = +1` Holonomy-Integral Cancellation for EVERY `N_f : ℕ`:**
integrating `(|ψ_{L₁, L₂}^{(Q=1)}(x; α)|²)^{N_f}` over `α ∈ [0, 1]²` factors out the exact
`N_f`-flavor `Q = 0` partition function `multiFlavorFlatPartitionRect L₁ L₂ Nf` at EVERY finite
volume `T²(L₁, L₂)` and EVERY point `x ∈ ℝ²`. -/
theorem integral_landauQ1HolModeRect_pow_eq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (Nf : ℕ) (x : ℝ × ℝ) :
    ∫ α in unitSquare, (‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2) ^ Nf =
      ((L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹) ^ Nf * multiFlavorFlatPartitionRect L₁ L₂ Nf := by
  set ν : ℝ × ℝ := (1 / 2 - x.2 / L₂, 1 / 2 + x.1 / L₁)
  have hpt : ∀ α : ℝ × ℝ, (‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2) ^ Nf =
      ((L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹) ^ Nf * (detFlat L₁ L₂ ν (-α.2, α.1)) ^ Nf := fun α => by
    rw [norm_sq_landauQ1HolModeRect_eq_detFlat hL₁ hL₂ α x, mul_pow]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have hcont : Continuous (fun α : ℝ × ℝ => (detFlat L₁ L₂ ν (-α.2, α.1)) ^ Nf) :=
    ((continuous_detFlat hL₁ hL₂ ν).comp (continuous_snd.neg.prodMk continuous_fst)).pow Nf
  have hint : IntegrableOn (fun α : ℝ × ℝ => (detFlat L₁ L₂ ν (-α.2, α.1)) ^ Nf)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hinner : ∀ α₁ : ℝ, ∫ α₂ in (0 : ℝ)..1, (detFlat L₁ L₂ ν (-α₂, α₁)) ^ Nf =
      ∫ β₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (β₁, α₁ + ν.2)) ^ Nf := fun α₁ => by
    have hrew : ∀ α₂ : ℝ, detFlat L₁ L₂ ν (-α₂, α₁) = detFlat L₁ L₂ (0, 0) (ν.1 - α₂, α₁ + ν.2) :=
      fun α₂ => by unfold detFlat; simp [sub_eq_add_neg, add_comm]
    simp_rw [hrew]
    exact intervalIntegral_periodic_neg_shift (g := fun t => (detFlat L₁ L₂ (0, 0) (t, α₁ + ν.2)) ^ Nf)
      (fun t => by dsimp only; rw [(detFlat_periodic hL₁ hL₂ (0, 0) (t, α₁ + ν.2)).1]) ν.1
  simp_rw [hinner]
  have houter : ∫ α₁ in (0 : ℝ)..1, ∫ β₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (β₁, α₁ + ν.2)) ^ Nf =
      ∫ α₁ in (0 : ℝ)..1, ∫ β₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (β₁, α₁)) ^ Nf :=
    intervalIntegral_periodic_shift
      (g := fun t => ∫ β₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (β₁, t)) ^ Nf)
      (fun t => intervalIntegral.integral_congr fun β₁ _ => by
        rw [(detFlat_periodic hL₁ hL₂ (0, 0) (β₁, t)).2]) ν.2
  rw [houter]
  have hswap : ∫ α₁ in (0 : ℝ)..1, ∫ β₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (β₁, α₁)) ^ Nf =
      ∫ β₁ in (0 : ℝ)..1, ∫ α₁ in (0 : ℝ)..1, (detFlat L₁ L₂ (0, 0) (β₁, α₁)) ^ Nf := by
    have hint2 : Integrable (Function.uncurry fun α₁ β₁ => (detFlat L₁ L₂ (0, 0) (β₁, α₁)) ^ Nf)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have h1 : IntegrableOn (fun p : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) (p.2, p.1)) ^ Nf)
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
        ((((continuous_detFlat hL₁ hL₂ (0, 0)).comp (continuous_snd.prodMk continuous_fst)).pow Nf).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at h1; exact h1
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hint2
  rw [hswap]
  unfold multiFlavorFlatPartitionRect
  have hint0 : IntegrableOn (fun α : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) α) ^ Nf)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    ((continuous_detFlat hL₁ hL₂ (0, 0)).pow Nf).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hint0]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- **Exact `L²([0, L₁] × [0, L₂])` Unit Normalization of the `Q = +1` Landau Zero Mode:**
for EVERY `L₁, L₂ > 0` and EVERY flat holonomy `α ∈ ℝ²`,
`∫ x in torusRect L₁ L₂, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 = 1`. -/
theorem integral_norm_sq_landauQ1HolModeRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (α : ℝ × ℝ) :
    ∫ x in torusRect L₁ L₂, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 = 1 := by
  have hpt : ∀ x : ℝ × ℝ, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 =
      (L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹ *
        detFlat L₁ L₂ (1 / 2 - α.2, 1 / 2 + α.1) (-x.2 / L₂, x.1 / L₁) := fun x => by
    rw [norm_sq_landauQ1HolModeRect_eq_detFlat hL₁ hL₂ α x]
    congr 1; unfold detFlat
    have h1 : 1 / 2 - x.2 / L₂ + -α.2 = 1 / 2 - α.2 + -x.2 / L₂ := by ring
    have h2 : 1 / 2 + x.1 / L₁ + α.1 = 1 / 2 + α.1 + x.1 / L₁ := by ring
    simp only [h1, h2]
  simp_rw [hpt]
  rw [integral_const_mul]
  set ν : ℝ × ℝ := (1 / 2 - α.2, 1 / 2 + α.1)
  have hcont : Continuous (fun x : ℝ × ℝ => detFlat L₁ L₂ ν (-x.2 / L₂, x.1 / L₁)) :=
    (continuous_detFlat hL₁ hL₂ ν).comp ((continuous_snd.neg.div_const L₂).prodMk (continuous_fst.div_const L₁))
  have hint : IntegrableOn (fun x : ℝ × ℝ => detFlat L₁ L₂ ν (-x.2 / L₂, x.1 / L₁))
      (Set.Icc (0 : ℝ) L₁ ×ˢ Set.Icc (0 : ℝ) L₂) (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [torusRect, Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL₁.le,
    ← intervalIntegral.integral_of_le hL₂.le]
  have hinner : ∀ x₁ : ℝ, ∫ x₂ in (0 : ℝ)..L₂, detFlat L₁ L₂ ν (-x₂ / L₂, x₁ / L₁) =
      L₂ * ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, x₁ / L₁ + ν.2) := fun x₁ => by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun u : ℝ => detFlat L₁ L₂ ν (-u, x₁ / L₁)) (a := (0 : ℝ)) (b := L₂) (c := L₂) hL₂.ne'
    rw [zero_div, div_self hL₂.ne', smul_eq_mul] at hcomp
    have hrew : (fun x₂ : ℝ => detFlat L₁ L₂ ν (-x₂ / L₂, x₁ / L₁)) =
        fun x₂ => detFlat L₁ L₂ ν (-(x₂ / L₂), x₁ / L₁) := funext fun x₂ => by rw [neg_div]
    rw [hrew, hcomp]
    congr 1
    have hshift : ∀ u : ℝ, detFlat L₁ L₂ ν (-u, x₁ / L₁) = detFlat L₁ L₂ (0, 0) (ν.1 - u, x₁ / L₁ + ν.2) :=
      fun u => by unfold detFlat; simp [sub_eq_add_neg, add_comm]
    simp_rw [hshift]
    exact intervalIntegral_periodic_neg_shift (g := fun t => detFlat L₁ L₂ (0, 0) (t, x₁ / L₁ + ν.2))
      (fun t => by dsimp only; rw [(detFlat_periodic hL₁ hL₂ (0, 0) (t, x₁ / L₁ + ν.2)).1]) ν.1
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have houter : ∫ x₁ in (0 : ℝ)..L₁, ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, x₁ / L₁ + ν.2) =
      L₁ * flatPartitionRect L₁ L₂ := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun u₁ : ℝ => ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, u₁ + ν.2))
      (a := (0 : ℝ)) (b := L₁) (c := L₁) hL₁.ne'
    rw [zero_div, div_self hL₁.ne', smul_eq_mul] at hcomp
    rw [hcomp]; congr 1
    have hper : ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, u₁ + ν.2) =
        ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, u₁) :=
      intervalIntegral_periodic_shift
        (g := fun t => ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, t))
        (fun t => intervalIntegral.integral_congr fun u₂ _ => by
          rw [(detFlat_periodic hL₁ hL₂ (0, 0) (u₂, t)).2]) ν.2
    rw [hper]
    have hswap : ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, u₁) =
        ∫ u₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (u₂, u₁) := by
      have hint2 : Integrable (Function.uncurry fun u₁ u₂ => detFlat L₁ L₂ (0, 0) (u₂, u₁))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have h1 : IntegrableOn (fun p : ℝ × ℝ => detFlat L₁ L₂ (0, 0) (p.2, p.1))
            (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
          (((continuous_detFlat hL₁ hL₂ (0, 0)).comp (continuous_snd.prodMk continuous_fst)).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        rw [IntegrableOn, ← Measure.prod_restrict] at h1; exact h1
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact integral_integral_swap hint2
    rw [hswap, integral_detFlat_unitSquare hL₁ hL₂ (0, 0)]; rfl
  rw [houter]
  have hZ : flatPartitionRect L₁ L₂ ≠ 0 := (flatPartitionRect_pos hL₁ hL₂).ne'
  field_simp [hL₁.ne', hL₂.ne', hZ]

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
