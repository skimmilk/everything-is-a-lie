/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.RadialIntegrals4D

/-!
# Compactly-Supported Non-Abelian Transgression Invariance and `C²` Bump Functions

This module proves exact non-abelian Chern–Simons transgression invariance on dense charts
`ℝ⁴ = Fin 4 → ℝ` of closed 4-manifolds (`S² × S²`, `ℂℙ²`):

1. **4D Compactly-Supported Non-Abelian Transgression Invariance:**
   Adding any smooth (`C²`) `ad(P)`-valued 1-form perturbation `a` supported in `[-R, R]⁴`
   (which extends smoothly by zero across the complement of the dense chart `U₀ ≅ ℝ⁴` to a
   globally smooth `ad(P)`-valued 1-form on `S² × S²` or `ℂℙ²`) leaves the exact 4D Chern–Weil
   curvature integral `∫_{ℝ⁴} ∑ ε_{μνρσ} Tr(F_{μν} F_{ρσ}) d⁴x` strictly unchanged, uniformly over
   `𝕜 ∈ {ℝ, ℂ}` (`psunInstantonIntegralEuclid`, `so3InstantonIntegralEuclid`,
   `soInstantonIntegralEuclid`).
2. **Explicit `C²` Compactly-Supported Bump Function `bump4D`:**
   Constructs `bump1D t = if |t| < 1 then (1 - t²)³ else 0` and its 4D product `bump4D`, proving
   `ContDiff ℝ 2`, support in `[-1, 1]⁴`, `bump4D 0 = 1`, `∂_μ bump4D 0 = 0`, and
   `∂_0 bump4D ![1/2, 0, 0, 0] = -27/16`.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real MeasureTheory Filter Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. 4D Compactly-Supported Non-Abelian Transgression Invariance -/

/-- Symmetric 4-cube `[-R, R]⁴ ⊂ ℝ⁴`. -/
def boxCube4 (R : ℝ) : Set (Fin 4 → ℝ) :=
  Set.univ.pi (fun _ : Fin 4 => Set.Icc (-R) R)

/-- Symmetric 3-cube `[-R, R]³ ⊂ ℝ³`. -/
def boxCube3 (R : ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R) R)

lemma isCompact_boxCube4 (R : ℝ) : IsCompact (boxCube4 R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma isCompact_boxCube3 (R : ℝ) : IsCompact (boxCube3 R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_boxCube4 (R : ℝ) : MeasurableSet (boxCube4 R) :=
  (isCompact_boxCube4 R).isClosed.measurableSet

/-- 4D Fubini + 1D FTC on `[-R, R]⁴`: if `f` is `C¹` and vanishes on the boundary `|x μ| = R`,
then `∫_{[-R, R]⁴} ∂_μ f = 0`. -/
theorem integral_boxCube4_partialDeriv4_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    {R : ℝ} (hR : 0 < R) {f : (Fin 4 → ℝ) → 𝕜} (hf : ContDiff ℝ 1 f) (μ : Fin 4)
    (hbd : ∀ y : Fin 3 → ℝ, f (μ.insertNth R y) = 0 ∧ f (μ.insertNth (-R) y) = 0) :
    ∫ x in boxCube4 R, partialDeriv4 f μ x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) μ).symm
  have hpre : e.symm ⁻¹' boxCube4 R = Set.Icc (-R) R ×ˢ boxCube3 R := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, boxCube4, boxCube3, Set.mem_univ_pi]
    change (∀ i : Fin 4, μ.insertNth (α := fun _ : Fin 4 => ℝ) t y i ∈ Set.Icc (-R) R) ↔
      t ∈ Set.Icc (-R) R ∧ ∀ j : Fin 3, y j ∈ Set.Icc (-R) R
    constructor
    · intro h; exact ⟨by simpa using h μ, fun j => by simpa using h (μ.succAbove j)⟩
    · rintro ⟨ht, hy⟩ i
      refine Fin.succAboveCases μ ?_ (fun j => ?_) i
      · simpa using ht
      · simpa using hy j
  have hcont_pd : Continuous (partialDeriv4 f μ) :=
    ((ContinuousLinearMap.apply ℝ 𝕜 (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).continuous).comp
      (hf.continuous_fderiv (by norm_num))
  have hcont_ins : Continuous (fun p : ℝ × (Fin 3 → ℝ) =>
      μ.insertNth (α := fun _ : Fin 4 => ℝ) p.1 p.2) := by
    rw [continuous_pi_iff]; intro i
    refine Fin.succAboveCases μ ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j).comp continuous_snd
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) =>
      partialDeriv4 f μ (μ.insertNth p.1 p.2)) (Set.Icc (-R) R ×ˢ boxCube3 R)
      (volume.prod volume) :=
    (hcont_pd.comp hcont_ins).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_boxCube3 R))
  have h1 : ∫ x in boxCube4 R, partialDeriv4 f μ x =
      ∫ p in Set.Icc (-R) R ×ˢ boxCube3 R, partialDeriv4 f μ (μ.insertNth p.1 p.2) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding]; rfl
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ (by rwa [Measure.prod_restrict])]
  have hinner : ∀ y : Fin 3 → ℝ,
      ∫ t in Set.Icc (-R) R, partialDeriv4 f μ (μ.insertNth t y) = 0 := fun y => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => f (μ.insertNth s y))
      (f' := fun s : ℝ => partialDeriv4 f μ (μ.insertNth s y))
      (a := -R) (b := R)
      (fun t _ => hasDerivAt_insertNth_line hf μ y t)
      ((hcont_pd.comp (hcont_ins.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    rw [hftc, (hbd y).1, (hbd y).2, sub_self]
  simp_rw [hinner, integral_zero]

/-- **Exact Non-Abelian Compactly-Supported Transgression Invariance on `ℝ⁴` (`𝕜 ∈ {ℝ, ℂ}`):**
Adding any smooth (`C²`) matrix 1-form `a` supported inside `[-R, R]⁴` (`R > 0`) to a `C²`
connection `A₀` preserves integrability and leaves the full-`ℝ⁴` Chern–Weil curvature integral
`∫_{ℝ⁴} ∑ ε_{μνρσ} Tr(F_{μν} F_{ρσ}) d⁴x` strictly unchanged. -/
theorem chernWeil_integral_euclid_add_compact_eq {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {R : ℝ} (hR : 0 < R)
    {A₀ a : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hA₀ : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hsupp : ∀ ν x, (∃ μ : Fin 4, R ≤ |x μ|) → a ν x = 0)
    (hint₀ : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) volume) :
    let A₁ := fun ν x => A₀ ν x + a ν x
    Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) volume ∧
    (∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) =
    (∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) := by
  intro A₁
  have hA₁ : ∀ ν, ContDiff ℝ 2 (A₁ ν) := fun ν => (hA₀ ν).add (ha ν)
  let R' : ℝ := R + 1
  have hR' : 0 < R' := by linarith
  have hdiff_zero_outside : ∀ x : Fin 4 → ℝ, x ∉ boxCube4 R' →
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          (Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x) -
           Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x))) = 0 := by
    intro x hx
    simp only [boxCube4, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hx
    obtain ⟨τ, hτ⟩ := hx
    have hgt : R < |x τ| := by
      have h1 : x τ < -R' ∨ R' < x τ := by
        by_contra h; push Not at h; exact hτ h
      rcases h1 with h1 | h1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have ha_zero_nbhd : ∀ ν, a ν =ᶠ[𝓝 x] 0 := fun ν => by
      have hopen : IsOpen {y : Fin 4 → ℝ | R < |y τ|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_apply τ))
      refine Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y hy => ?_
      exact hsupp ν y ⟨τ, le_of_lt hy⟩
    have hpd_zero : ∀ ν μ, partialDeriv4 (a ν) μ x = 0 := fun ν μ => by
      unfold partialDeriv4
      have hfd : fderiv ℝ (a ν) x = fderiv ℝ (0 : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜) x :=
        (ha_zero_nbhd ν).fderiv_eq
      change (fderiv ℝ (a ν) x) (Pi.single μ 1) = 0
      rw [hfd]
      change (fderiv ℝ (fun _ : Fin 4 → ℝ => (0 : Matrix (Fin N) (Fin N) 𝕜)) x) (Pi.single μ 1) = 0
      rw [fderiv_const_apply]; simp
    have hax : ∀ ν, a ν x = 0 := fun ν => hsupp ν x ⟨τ, le_of_lt hgt⟩
    have hF_eq : ∀ μ ν, ymCurvature A₁ μ ν x = ymCurvature A₀ μ ν x := fun μ ν => by
      unfold ymCurvature
      change partialDeriv4 (fun y => A₀ ν y + a ν y) μ x -
          partialDeriv4 (fun y => A₀ μ y + a μ y) ν x +
          ((A₀ μ x + a μ x) * (A₀ ν x + a ν x) - (A₀ ν x + a ν x) * (A₀ μ x + a μ x)) = _
      rw [partialDeriv4_add ((hA₀ ν).differentiable (by norm_num) x) ((ha ν).differentiable (by norm_num) x),
        partialDeriv4_add ((hA₀ μ).differentiable (by norm_num) x) ((ha μ).differentiable (by norm_num) x),
        hpd_zero, hpd_zero, hax μ, hax ν]
      simp
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
      Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => ?_
    rw [hF_eq μ ν, hF_eq ρ σ, sub_self, mul_zero]
  let D : (Fin 4 → ℝ) → 𝕜 := fun x =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) *
        (Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x) -
         Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x))
  have hD_cont : Continuous D := by
    refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      continuous_finsetSum _ fun ρ _ => continuous_finsetSum _ fun σ _ => ?_
    exact continuous_const.mul
      (((contDiff_mat_trace4 (contDiff_mat_mul4
          (contDiff_one_ymCurvature hA₁ μ ν) (contDiff_one_ymCurvature hA₁ ρ σ))).continuous).sub
       ((contDiff_mat_trace4 (contDiff_mat_mul4
          (contDiff_one_ymCurvature hA₀ μ ν) (contDiff_one_ymCurvature hA₀ ρ σ))).continuous))
  have hD_int_box : IntegrableOn D (boxCube4 R') volume :=
    hD_cont.continuousOn.integrableOn_compact (isCompact_boxCube4 R')
  have hD_ind : D = (boxCube4 R').indicator D := by
    funext x
    by_cases hx : x ∈ boxCube4 R'
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hdiff_zero_outside x hx
  have hD_int : Integrable D volume := by
    rw [hD_ind]
    exact (integrable_indicator_iff (measurableSet_boxCube4 R')).mpr hD_int_box
  have hD_int_eq_zero : ∫ x : Fin 4 → ℝ, D x = 0 := by
    rw [hD_ind, integral_indicator (measurableSet_boxCube4 R')]
    have hdiv_zero : ∫ x in boxCube4 R',
        ∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x = 0 := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_eq_zero fun μ _ => ?_
        refine integral_boxCube4_partialDeriv4_eq_zero hR'
          (contDiff_one_relChernSimonsCurrent hA₀ hA₁ μ) μ fun y => ?_
        have hzero_at : ∀ s : ℝ, R ≤ |s| → relChernSimonsCurrent A₀ A₁ μ (μ.insertNth s y) = 0 := by
          intro s hs
          unfold relChernSimonsCurrent
          refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun ρ _ =>
            Finset.sum_eq_zero fun σ _ => ?_
          have hav : A₁ ν (μ.insertNth s y) - A₀ ν (μ.insertNth s y) = 0 := by
            dsimp [A₁]; rw [add_sub_cancel_left]
            exact hsupp ν _ ⟨μ, by simpa using hs⟩
          rw [hav, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
        exact ⟨hzero_at R' (by rw [abs_of_pos hR']; linarith),
          hzero_at (-R') (by rw [abs_neg, abs_of_pos hR']; linarith)⟩
      · intro μ _
        have hcont_pd : Continuous (partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ) :=
          ((ContinuousLinearMap.apply ℝ 𝕜 (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).continuous).comp
            ((contDiff_one_relChernSimonsCurrent hA₀ hA₁ μ).continuous_fderiv (by norm_num))
        exact hcont_pd.continuousOn.integrableOn_compact (isCompact_boxCube4 R')
    have hpt : ∀ x, (∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x) =
        (1 / 4 : 𝕜) * D x := fun x =>
      relChernSimonsCurrent_div_eq (fun ν => (hA₀ ν).contDiffAt) (fun ν => (hA₁ ν).contDiffAt)
    simp_rw [hpt] at hdiv_zero
    rw [MeasureTheory.integral_const_mul] at hdiv_zero
    exact (mul_eq_zero.mp hdiv_zero).resolve_left (by norm_num)
  have hsum_eq : (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) =
      fun x => (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) + D x := by
    funext x
    dsimp only [D]
    simp only [mul_sub, Finset.sum_sub_distrib, add_sub_cancel]
  refine ⟨hsum_eq ▸ hint₀.add hD_int, ?_⟩
  rw [hsum_eq, integral_add hint₀ hD_int, hD_int_eq_zero, add_zero]

/-- Compactly-supported perturbation invariance for `psunInstantonIntegralEuclid`. -/
theorem psunInstantonIntegralEuclid_add_compact {N : ℕ} {R : ℝ} (hR : 0 < R)
    {A₀ a : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hA₀ : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hsupp : ∀ ν x, (∃ μ : Fin 4, R ≤ |x μ|) → a ν x = 0)
    (hint₀ : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) volume) :
    psunInstantonIntegralEuclid (fun ν x => A₀ ν x + a ν x) =
      psunInstantonIntegralEuclid A₀ := by
  obtain ⟨hint₁, heqC⟩ := chernWeil_integral_euclid_add_compact_eq hR hA₀ ha hsupp hint₀
  have hre : ∀ {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ},
      Integrable (fun x : Fin 4 → ℝ =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℂ) *
            Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)) volume →
      (∫ x : Fin 4 → ℝ,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℝ) *
            (Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)).re) =
      (∫ x : Fin 4 → ℝ,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℂ) *
            Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)).re := by
    intro A hAint
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hAint]
    congr 1; funext x
    simp only [Complex.reCLM_apply, map_sum, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero]
  unfold psunInstantonIntegralEuclid
  rw [hre hint₁, hre hint₀, heqC]

/-- Compactly-supported perturbation invariance for `so3InstantonIntegralEuclid`. -/
theorem so3InstantonIntegralEuclid_add_compact {R : ℝ} (hR : 0 < R)
    {A₀ a : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA₀ : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hsupp : ∀ ν x, (∃ μ : Fin 4, R ≤ |x μ|) → a ν x = 0)
    (hint₀ : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) volume) :
    so3InstantonIntegralEuclid (fun ν x => A₀ ν x + a ν x) =
      so3InstantonIntegralEuclid A₀ := by
  unfold so3InstantonIntegralEuclid
  rw [(chernWeil_integral_euclid_add_compact_eq hR hA₀ ha hsupp hint₀).2]

/-- Compactly-supported perturbation invariance for `soInstantonIntegralEuclid`. -/
theorem soInstantonIntegralEuclid_add_compact {M : ℕ} {R : ℝ} (hR : 0 < R)
    {A₀ a : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin M) (Fin M) ℝ}
    (hA₀ : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hsupp : ∀ ν x, (∃ μ : Fin 4, R ≤ |x μ|) → a ν x = 0)
    (hint₀ : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) volume) :
    soInstantonIntegralEuclid (fun ν x => A₀ ν x + a ν x) =
      soInstantonIntegralEuclid A₀ := by
  unfold soInstantonIntegralEuclid
  rw [(chernWeil_integral_euclid_add_compact_eq hR hA₀ ha hsupp hint₀).2]

/-! ### 2. Explicit `C²` Compactly-Supported Bump Function -/

/-- Explicit `C²` 1D compactly-supported spline bump function on `[-1, 1]`. -/
def bump1D (t : ℝ) : ℝ :=
  if |t| < 1 then (1 - t ^ 2) ^ 3 else 0

/-- First derivative of `bump1D`. -/
def bump1D' (t : ℝ) : ℝ :=
  if |t| < 1 then -6 * t * (1 - t ^ 2) ^ 2 else 0

/-- Second derivative of `bump1D`. -/
def bump1D'' (t : ℝ) : ℝ :=
  if |t| < 1 then -6 * (1 - t ^ 2) * (1 - 5 * t ^ 2) else 0

lemma bump1D_eq_zero_of_abs_ge {t : ℝ} (ht : 1 ≤ |t|) : bump1D t = 0 := by
  unfold bump1D; rw [if_neg (not_lt.mpr ht)]

lemma hasDerivAt_bump1D (t : ℝ) : HasDerivAt bump1D (bump1D' t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hpoly : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 3) (-6 * t * (1 - t ^ 2) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      exact (h1.pow 3).congr_deriv (by ring)
    rw [show bump1D' t = -6 * t * (1 - t ^ 2) ^ 2 by unfold bump1D'; rw [if_pos hlt]]
    refine hpoly.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun s hs => ?_)
    have hs' : |s| < 1 := hs
    simp [bump1D, hs']
  · rw [show bump1D' t = 0 by unfold bump1D'; rw [if_neg (not_lt.mpr (le_of_eq heq.symm))]]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbt : bump1D t = 0 := bump1D_eq_zero_of_abs_ge (le_of_eq heq.symm)
    have ht2 : t ^ 2 = 1 := by nlinarith [sq_abs t]
    have hbound : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (bump1D (t + s) - bump1D t)‖ ≤ (2 + |s|) ^ 3 * s ^ 2 := by
      intro s hs
      rw [hbt, sub_zero, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
      unfold bump1D
      split_ifs with hlt
      · have h1 : 1 - (t + s) ^ 2 = -(s * (2 * t + s)) := by nlinarith [ht2]
        rw [h1, abs_pow, abs_neg, abs_mul]
        have habs : |2 * t + s| ≤ 2 + |s| := by
          calc |2 * t + s| ≤ |2 * t| + |s| := abs_add_le _ _
            _ = 2 * |t| + |s| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ = 2 + |s| := by rw [heq, mul_one]
        have hmul : |s|⁻¹ * (|s| * |2 * t + s|) ^ 3 = |2 * t + s| ^ 3 * s ^ 2 := by
          have hne : |s| ≠ 0 := abs_ne_zero.mpr hs
          rw [mul_pow, show |s| ^ 3 = |s| * s ^ 2 by rw [pow_succ', sq_abs]]
          field_simp [hne]
        rw [hmul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 3) (sq_nonneg s)
      · rw [abs_zero, mul_zero]; positivity
    refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      hbound s (Set.mem_compl_singleton_iff.mp hs)) ?_
    have hlim : Tendsto (fun s : ℝ => (2 + |s|) ^ 3 * s ^ 2)
        (𝓝 0) (𝓝 ((2 + |(0 : ℝ)|) ^ 3 * 0 ^ 2)) :=
      (((continuous_const.add continuous_abs).pow 3).mul (continuous_id.pow 2)).continuousAt
    simpa using hlim.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    rw [show bump1D' t = 0 by unfold bump1D'; rw [if_neg (not_lt.mpr (le_of_lt hgt))]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun s hs =>
        bump1D_eq_zero_of_abs_ge (le_of_lt hs))

lemma hasDerivAt_bump1D' (t : ℝ) : HasDerivAt bump1D' (bump1D'' t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hpoly : HasDerivAt (fun s : ℝ => -6 * s * (1 - s ^ 2) ^ 2)
        (-6 * (1 - t ^ 2) * (1 - 5 * t ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -6 * s) (-6) t := by
        simpa using (hasDerivAt_id t).const_mul (-6 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      have h3 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-(2 * t))) t := by
        simpa using h2.fun_pow 2
      exact (h1.fun_mul h3).congr_deriv (by ring)
    rw [show bump1D'' t = -6 * (1 - t ^ 2) * (1 - 5 * t ^ 2) by unfold bump1D''; rw [if_pos hlt]]
    refine hpoly.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun s hs => ?_)
    have hs' : |s| < 1 := hs
    simp [bump1D', hs']
  · rw [show bump1D'' t = 0 by unfold bump1D''; rw [if_neg (not_lt.mpr (le_of_eq heq.symm))]]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbt : bump1D' t = 0 := by unfold bump1D'; rw [if_neg (not_lt.mpr (le_of_eq heq.symm))]
    have ht2 : t ^ 2 = 1 := by nlinarith [sq_abs t]
    have hbound : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (bump1D' (t + s) - bump1D' t)‖ ≤
        6 * (1 + |s|) * (2 + |s|) ^ 2 * |s| := by
      intro s hs
      rw [hbt, sub_zero, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
      unfold bump1D'
      split_ifs with hlt
      · have h1 : 1 - (t + s) ^ 2 = -(s * (2 * t + s)) := by nlinarith [ht2]
        rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_pow, abs_neg, abs_mul]
        have habs1 : |t + s| ≤ 1 + |s| := by
          calc |t + s| ≤ |t| + |s| := abs_add_le _ _
            _ = 1 + |s| := by rw [heq]
        have habs2 : |2 * t + s| ≤ 2 + |s| := by
          calc |2 * t + s| ≤ |2 * t| + |s| := abs_add_le _ _
            _ = 2 * |t| + |s| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ = 2 + |s| := by rw [heq, mul_one]
        have hmul : |s|⁻¹ * (6 * |t + s| * (|s| * |2 * t + s|) ^ 2) =
            6 * |t + s| * |2 * t + s| ^ 2 * |s| := by
          rw [mul_pow, pow_two |s|]
          have hne : |s| ≠ 0 := abs_ne_zero.mpr hs
          field_simp [hne]
        rw [hmul]
        have h2p : |2 * t + s| ^ 2 ≤ (2 + |s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs2 2
        have hprod1 : 6 * |t + s| * |2 * t + s| ^ 2 ≤ 6 * (1 + |s|) * (2 + |s|) ^ 2 :=
          mul_le_mul (by linarith) h2p (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod1 (abs_nonneg s)
      · rw [abs_zero, mul_zero]; positivity
    refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      hbound s (Set.mem_compl_singleton_iff.mp hs)) ?_
    have hlim : Tendsto (fun s : ℝ => 6 * (1 + |s|) * (2 + |s|) ^ 2 * |s|)
        (𝓝 0) (𝓝 (6 * (1 + |(0 : ℝ)|) * (2 + |(0 : ℝ)|) ^ 2 * |(0 : ℝ)|)) :=
      ((((continuous_const.mul (continuous_const.add continuous_abs)).mul
        ((continuous_const.add continuous_abs).pow 2)).mul continuous_abs)).continuousAt
    simpa using hlim.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    rw [show bump1D'' t = 0 by unfold bump1D''; rw [if_neg (not_lt.mpr (le_of_lt hgt))]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun s hs => by
        have hs' : 1 ≤ |s| := le_of_lt hs
        unfold bump1D'; rw [if_neg (not_lt.mpr hs')])

lemma continuous_bump1D'' : Continuous bump1D'' := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hc : ContinuousAt (fun s : ℝ => -6 * (1 - s ^ 2) * (1 - 5 * s ^ 2)) t :=
      ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).continuousAt
    refine hc.congr (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun s hs => ?_)
    have hs' : |s| < 1 := hs
    simp [bump1D'', hs']
  · rw [ContinuousAt, show bump1D'' t = 0 by unfold bump1D''; rw [if_neg (not_lt.mpr (le_of_eq heq.symm))]]
    have hbound : ∀ s : ℝ, ‖bump1D'' s‖ ≤ |(-6 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2)| := fun s => by
      unfold bump1D''; split_ifs
      · rw [Real.norm_eq_abs]
      · rw [norm_zero]; exact abs_nonneg _
    have ht2 : t ^ 2 = 1 := by nlinarith [sq_abs t]
    have hlim : Tendsto (fun s : ℝ => |(-6 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2)|)
        (𝓝 t) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ => |(-6 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2)|) t :=
        (((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).mul
          (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).abs).continuousAt
      simpa [ht2] using hc.tendsto
    exact squeeze_zero_norm hbound hlim
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun s hs => ?_)
    have hs' : 1 ≤ |s| := le_of_lt hs
    change (0 : ℝ) = bump1D'' s
    unfold bump1D''; rw [if_neg (not_lt.mpr hs')]

lemma contDiff_two_bump1D : ContDiff ℝ 2 bump1D := by
  have h1 : ContDiff ℝ ((1 : ℕ) + 1) bump1D := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_bump1D t).differentiableAt, by simp, ?_⟩
    have hd1 : deriv bump1D = bump1D' := funext fun t => (hasDerivAt_bump1D t).deriv
    rw [hd1, Nat.cast_one, contDiff_one_iff_deriv]
    refine ⟨fun t => (hasDerivAt_bump1D' t).differentiableAt, ?_⟩
    have hd2 : deriv bump1D' = bump1D'' := funext fun t => (hasDerivAt_bump1D' t).deriv
    rw [hd2]; exact continuous_bump1D''
  exact h1

/-- Explicit `C²` compactly-supported 4D bump function on `[-1, 1]⁴`. -/
def bump4D (x : Fin 4 → ℝ) : ℝ :=
  bump1D (x 0) * bump1D (x 1) * bump1D (x 2) * bump1D (x 3)

lemma contDiff_two_bump4D : ContDiff ℝ 2 bump4D :=
  (((contDiff_two_bump1D.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).mul
    (contDiff_two_bump1D.comp (contDiff_apply ℝ ℝ (1 : Fin 4)))).mul
    (contDiff_two_bump1D.comp (contDiff_apply ℝ ℝ (2 : Fin 4)))).mul
    (contDiff_two_bump1D.comp (contDiff_apply ℝ ℝ (3 : Fin 4)))

lemma bump4D_eq_zero_of_abs_ge {x : Fin 4 → ℝ} (hx : ∃ μ : Fin 4, 1 ≤ |x μ|) :
    bump4D x = 0 := by
  obtain ⟨μ, hμ⟩ := hx
  unfold bump4D
  have hz : bump1D (x μ) = 0 := bump1D_eq_zero_of_abs_ge hμ
  fin_cases μ
  · change bump1D (x 0) = 0 at hz; rw [hz]; ring
  · change bump1D (x 1) = 0 at hz; rw [hz]; ring
  · change bump1D (x 2) = 0 at hz; rw [hz]; ring
  · change bump1D (x 3) = 0 at hz; rw [hz]; ring

lemma bump4D_zero : bump4D 0 = 1 := by
  unfold bump4D bump1D; norm_num

lemma bump4D_half : bump4D ![1 / 2, 0, 0, 0] = 27 / 64 := by
  unfold bump4D bump1D
  have h0 : (![1 / 2, 0, 0, 0] : Fin 4 → ℝ) 0 = 1 / 2 := rfl
  have h1 : (![1 / 2, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := rfl
  have h2 : (![1 / 2, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have h3 : (![1 / 2, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  rw [h0, h1, h2, h3]; norm_num

lemma partialDeriv4_bump4D_zero (μ : Fin 4) : partialDeriv4 bump4D μ 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ => bump4D (0 + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)))
      (partialDeriv4 bump4D μ 0) 0 := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Fin 4 → ℝ) + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))
        (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).const_add 0
    have hf : HasFDerivAt bump4D (fderiv ℝ bump4D 0)
        ((0 : Fin 4 → ℝ) + (0 : ℝ) • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) := by
      simpa using (contDiff_two_bump4D.differentiable (by norm_num) 0).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  have hfn : (fun t : ℝ => bump4D (0 + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))) = bump1D := by
    funext t; unfold bump4D
    have hb0 : bump1D 0 = 1 := by unfold bump1D; norm_num
    fin_cases μ <;> simp [hb0]
  rw [hfn] at hd
  have h0 := hd.unique (hasDerivAt_bump1D 0)
  rw [h0]; unfold bump1D'; norm_num

lemma partialDeriv4_bump4D_half_zero :
    partialDeriv4 bump4D 0 ![1 / 2, 0, 0, 0] = -(27 / 16 : ℝ) := by
  let x₀ : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]
  have hd : HasDerivAt (fun t : ℝ => bump4D (x₀ + t • Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ)))
      (partialDeriv4 bump4D 0 x₀) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x₀ + t • Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ))
        (Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ))).const_add x₀
    have hf : HasFDerivAt bump4D (fderiv ℝ bump4D x₀)
        (x₀ + (0 : ℝ) • Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ)) := by
      simpa using (contDiff_two_bump4D.differentiable (by norm_num) x₀).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  have hfn : (fun t : ℝ => bump4D (x₀ + t • Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ))) =
      fun t => bump1D (1 / 2 + t) := by
    funext t; unfold bump4D
    have hb0 : bump1D 0 = 1 := by unfold bump1D; norm_num
    simp [x₀, hb0]
  rw [hfn] at hd
  have hcomp : HasDerivAt (fun t : ℝ => bump1D (1 / 2 + t)) (bump1D' (1 / 2)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
    have hb : HasDerivAt bump1D (bump1D' (1 / 2)) ((1 / 2 : ℝ) + 0) := by
      simpa using hasDerivAt_bump1D (1 / 2)
    simpa [Function.comp_def, mul_one] using hb.comp (0 : ℝ) hadd
  have h0 := hd.unique hcomp
  rw [h0]; unfold bump1D'; norm_num

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
