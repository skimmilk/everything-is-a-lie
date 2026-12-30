/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.RelativeChernSimons4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.NonAbelianTorusWitnesses

/-!
# 4D Torus Stokes Theorem & All-Smooth-Connection Fractional Instanton Charges on `T⁴`

This module proves exact connection-independence of the 4D Chern–Weil topological charge over all
smooth (`C²`) connections on twisted `'t Hooft` bundles over `T⁴ = ℝ⁴ / ℤ⁴`:

1. **4D Fubini + 1D Fundamental Theorem of Calculus on `[0, 1]⁴`:**
   - `integral_unitCube4_partialDeriv4_eq_face_sub`: for every `C¹` function `f : (Fin 4 → ℝ) → 𝕜`,
     `∫_{[0,1]⁴} ∂_μ f(x) d⁴x = ∫_{[0,1]³} (f(μ.insertNth 1 y) - f(μ.insertNth 0 y)) d³y`.
   - `integral_unitCube4_div_eq_zero_of_periodic`: `∫_{[0,1]⁴} (∑_μ ∂_μ J^μ(x)) d⁴x = 0` for every
     `C¹` `ℤ⁴`-periodic vector field `J^μ` on `T⁴`.
2. **Exact Connection-Independence on Twisted `T⁴` Bundles:**
   Any two `C²` connections `A₀, A₁` satisfying the SAME smooth invertible twisted boundary
   conditions `Ω_μ` have **identically equal** 4D Chern–Weil curvature integrals over `[0, 1]⁴`
   (not merely equal modulo `ℤ`).
3. **All-Smooth-Connection Fractional Instanton Theorems on `T⁴`:**
   - `PSU(N)` (`N ≥ 1`, skew-Hermitian `𝔰𝔲(N)` and Hermitian `i 𝔰𝔲(N)` forms): for EVERY smooth
     `C²` connection `A` on the `'t Hooft` bundle `(N, n)`, `chernWeilIntegral4D A.A` equals
     `(psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ)`.
   - `SO(3)`, `SO(2k + 1)` (`k ≥ 2`), `PSO(4k + 2)` (`k ≥ 0`), and `PSO(4k)` (`k ≥ 1`): for EVERY
     smooth `C²` connection `A`, the exact 4D Lebesgue Chern–Weil integral equals the exact formula
     from `SONAndPSONTorus4D.lean`. (Note: on `T⁴`, `𝒫(w₂)` is even, so `SO(2k + 1)` for `k ≥ 2`
     always yields an integer charge `-𝒫(w₂)/2 ∈ ℤ`; genuine fractional charges on `T⁴` arise for
     `PSU(N)`, `SO(3)`, and `PSO(N)`.)
4. **Genuinely Non-Abelian, Non-Constant-Curvature Fractional Witnesses:**
   Evaluates `chernWeilIntegral4D nonAbelianPSU3Connection.A = -2/3` and
   `soInstantonIntegral (ymCurvature nonAbelianPSO6Connection.A) = -3/4`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real MeasureTheory
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. 4D Stokes / Divergence Theorem on `T⁴` via Fubini + 1D FTC -/

/-- The unit 3-cube `[0, 1]³ ⊂ ℝ³`, fundamental domain of a 3-face of `T⁴`. -/
def unitCube3 : Set (Fin 3 → ℝ) :=
  Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)

lemma isCompact_unitCube3 : IsCompact unitCube3 :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma isCompact_unitCube4 : IsCompact unitCube4 :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma insertNth_one_eq_shiftCoord_zero (μ : Fin 4) (y : Fin 3 → ℝ) :
    μ.insertNth (1 : ℝ) y = shiftCoord (μ.insertNth (0 : ℝ) y) μ := by
  ext ρ
  refine Fin.succAboveCases μ ?_ (fun j => ?_) ρ
  · simp [shiftCoord]
  · simp [shiftCoord]

lemma hasDerivAt_insertNth_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} (hf : ContDiff ℝ 1 f) (μ : Fin 4) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (μ.insertNth s y)) (partialDeriv4 f μ (μ.insertNth t y)) t := by
  have hline : HasDerivAt (fun s : ℝ => μ.insertNth s y)
      (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t := by
    have heq : (fun s : ℝ => μ.insertNth s y) =
        fun s => μ.insertNth (0 : ℝ) y + s • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ) := by
      funext s; ext ρ
      refine Fin.succAboveCases μ ?_ (fun j => ?_) ρ
      · simp
      · simp
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).const_add
      (μ.insertNth (0 : ℝ) y)
  exact ((hf.differentiable (by norm_num) (μ.insertNth t y)).hasFDerivAt).comp_hasDerivAt t hline

/-- **4D Cube Partial-Derivative Reduction (Fubini + 1D FTC):**
For every `C¹` function `f : (Fin 4 → ℝ) → 𝕜` and every direction `μ : Fin 4`,
`∫_{[0,1]⁴} ∂_μ f(x) d⁴x = ∫_{[0,1]³} (f(μ.insertNth 1 y) - f(μ.insertNth 0 y)) d³y`. -/
theorem integral_unitCube4_partialDeriv4_eq_face_sub {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin 4 → ℝ) → 𝕜} (hf : ContDiff ℝ 1 f) (μ : Fin 4) :
    ∫ x in unitCube4, partialDeriv4 f μ x =
      ∫ y in unitCube3, (f (μ.insertNth (1 : ℝ) y) - f (μ.insertNth (0 : ℝ) y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) μ).symm
  have hpre : e.symm ⁻¹' unitCube4 = Set.Icc (0 : ℝ) 1 ×ˢ unitCube3 := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, unitCube4, unitCube3, Set.mem_univ_pi]
    change (∀ i : Fin 4, μ.insertNth (α := fun _ : Fin 4 => ℝ) t y i ∈ Set.Icc (0 : ℝ) 1) ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Fin 3, y j ∈ Set.Icc (0 : ℝ) 1
    constructor
    · intro h
      refine ⟨by simpa using h μ, fun j => by simpa using h (μ.succAbove j)⟩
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
      partialDeriv4 f μ (μ.insertNth p.1 p.2)) (Set.Icc (0 : ℝ) 1 ×ˢ unitCube3)
      (volume.prod volume) :=
    (hcont_pd.comp hcont_ins).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_unitCube3)
  have h1 : ∫ x in unitCube4, partialDeriv4 f μ x =
      ∫ p in (Set.Icc (0 : ℝ) 1 ×ˢ unitCube3), partialDeriv4 f μ (μ.insertNth p.1 p.2) := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb e.symm.measurableEmbedding (partialDeriv4 f μ) unitCube4).symm
  rw [h1, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ (by rwa [MeasureTheory.Measure.prod_restrict])]
  refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    fun y _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont_t : Continuous (fun t : ℝ => partialDeriv4 f μ (μ.insertNth t y)) :=
    hcont_pd.comp (hcont_ins.comp (continuous_id.prodMk continuous_const))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_insertNth_line hf μ y t) (hcont_t.intervalIntegrable 0 1)

/-- For any `C¹` function periodic in direction `μ`, `∫_{[0,1]⁴} ∂_μ f(x) d⁴x = 0`. -/
theorem integral_unitCube4_partialDeriv4_eq_zero_of_periodic {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin 4 → ℝ) → 𝕜} (hf : ContDiff ℝ 1 f) (μ : Fin 4)
    (hper : ∀ x : Fin 4 → ℝ, f (shiftCoord x μ) = f x) :
    ∫ x in unitCube4, partialDeriv4 f μ x = 0 := by
  rw [integral_unitCube4_partialDeriv4_eq_face_sub hf μ]
  have hzero : ∀ y : Fin 3 → ℝ, f (μ.insertNth (1 : ℝ) y) - f (μ.insertNth (0 : ℝ) y) = 0 := by
    intro y; rw [insertNth_one_eq_shiftCoord_zero, hper, sub_self]
  simp_rw [hzero, MeasureTheory.integral_zero]

/-- **4D Torus Divergence Theorem (Stokes on `T⁴`):**
For every `C¹` vector field `J : Fin 4 → (Fin 4 → ℝ) → 𝕜` periodic in each coordinate `μ`,
`∫_{[0,1]⁴} (∑_μ ∂_μ J^μ(x)) d⁴x = 0`. -/
theorem integral_unitCube4_div_eq_zero_of_periodic {𝕜 : Type*} [RCLike 𝕜]
    {J : Fin 4 → (Fin 4 → ℝ) → 𝕜} (hJ : ∀ μ, ContDiff ℝ 1 (J μ))
    (hper : ∀ μ x, J μ (shiftCoord x μ) = J μ x) :
    ∫ x in unitCube4, ∑ μ : Fin 4, partialDeriv4 (J μ) μ x = 0 := by
  have hint : ∀ μ : Fin 4, IntegrableOn (partialDeriv4 (J μ) μ) unitCube4 volume := fun μ =>
    (((ContinuousLinearMap.apply ℝ 𝕜 (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).continuous).comp
      ((hJ μ).continuous_fderiv (by norm_num))).continuousOn.integrableOn_compact isCompact_unitCube4
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun μ _ => hint μ)]
  exact Finset.sum_eq_zero fun μ _ =>
    integral_unitCube4_partialDeriv4_eq_zero_of_periodic (hJ μ) μ (hper μ)

/-! ### 2. Exact Connection-Independence on Twisted `T⁴` Bundles -/

/-- **General Connection-Independence Theorem on Twisted `T⁴` Bundles (`𝕜 ∈ {ℝ, ℂ}`):**
Any two `C²` connections `A₀, A₁` obeying the SAME smooth invertible twisted boundary conditions
`Ω_μ` have identically equal 4D Chern–Weil curvature integrals over `[0, 1]⁴`. -/
theorem chernWeil_integral_eq_of_same_twisted_bc {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Ω ΩInv : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hΩ_inv : ∀ μ y, Ω μ y * ΩInv μ y = 1)
    (hΩ_c2 : ∀ μ, ContDiff ℝ 2 (Ω μ)) (hΩInv_c2 : ∀ μ, ContDiff ℝ 2 (ΩInv μ))
    (hA₀_c2 : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (hA₁_c2 : ∀ ν, ContDiff ℝ 2 (A₁ ν))
    (hbc₀ : ∀ μ ν y, A₀ ν (shiftCoord y μ) = gaugeTransform4D (Ω μ) (ΩInv μ) A₀ ν y)
    (hbc₁ : ∀ μ ν y, A₁ ν (shiftCoord y μ) = gaugeTransform4D (Ω μ) (ΩInv μ) A₁ ν y) :
    (∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) =
    (∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) := by
  have hcont_curv : ∀ {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜},
      (∀ ν, ContDiff ℝ 2 (A ν)) →
      Continuous (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)) := fun hA => by
    refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      continuous_finsetSum _ fun ρ _ => continuous_finsetSum _ fun σ _ => ?_
    exact continuous_const.mul ((contDiff_mat_trace4 (contDiff_mat_mul4
      (contDiff_one_ymCurvature hA μ ν) (contDiff_one_ymCurvature hA ρ σ))).continuous)
  have hint₁ : IntegrableOn (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) *
        Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) unitCube4 volume :=
    (hcont_curv hA₁_c2).continuousOn.integrableOn_compact isCompact_unitCube4
  have hint₀ : IntegrableOn (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) *
        Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) unitCube4 volume :=
    (hcont_curv hA₀_c2).continuousOn.integrableOn_compact isCompact_unitCube4
  have hdiv_zero : ∫ x in unitCube4,
      ∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x = 0 :=
    integral_unitCube4_div_eq_zero_of_periodic
      (fun μ => contDiff_one_relChernSimonsCurrent hA₀_c2 hA₁_c2 μ)
      (fun μ x => relChernSimonsCurrent_periodic_of_same_bc (hΩ_inv μ) (hΩ_c2 μ) (hΩInv_c2 μ)
        hA₀_c2 hA₁_c2 (hbc₀ μ) (hbc₁ μ) μ x)
  have hpt : ∀ x : Fin 4 → ℝ,
      (∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x) =
      (1 / 4 : 𝕜) *
        ((∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) *
            Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) -
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) *
            Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x))) := fun x => by
    rw [relChernSimonsCurrent_div_eq (fun ν => (hA₀_c2 ν).contDiffAt)
      (fun ν => (hA₁_c2 ν).contDiffAt)]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [hpt] at hdiv_zero
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint₁ hint₀] at hdiv_zero
  have h14 : (1 / 4 : 𝕜) ≠ 0 := by norm_num
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiv_zero).resolve_left h14)

/-! ### 3. All-Smooth-Connection Fractional Instanton Theorems on `T⁴` -/

/-- Exact 4D Chern–Weil instanton number of an arbitrary skew-Hermitian `𝔰𝔲(N)` connection `A`
on `T⁴`, defined as a Mathlib Lebesgue integral over `[0, 1]⁴`:
`Q(A) = (1 / (32 π²)) ∫_{[0,1]⁴} ∑_{μνρσ} ε_{μνρσ} Re(Tr(F_{μν} F_{ρσ})) d⁴x`. -/
def chernWeilIntegral4D {N : ℕ}
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / (32 * π ^ 2)) *
    ∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          (Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)).re

/-- Exact complex 4D Chern–Weil instanton integral for an arbitrary skew-Hermitian `𝔰𝔲(N)`
connection `A` on `T⁴`. -/
def chernWeilIntegral4DComplex {N : ℕ}
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (1 / (32 * (π : ℂ) ^ 2)) *
    ∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)

/-- Exact equality between the complex integral's real part and `chernWeilIntegral4D` for `C²` `A`. -/
lemma chernWeilIntegral4D_eq_re_complex {N : ℕ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) :
    chernWeilIntegral4D A = (chernWeilIntegral4DComplex A).re := by
  have hint : IntegrableOn (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)) unitCube4 volume := by
    have hcont : Continuous (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)) := by
      refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
        continuous_finsetSum _ fun ρ _ => continuous_finsetSum _ fun σ _ => ?_
      exact continuous_const.mul ((contDiff_mat_trace4 (contDiff_mat_mul4
        (contDiff_one_ymCurvature hA μ ν) (contDiff_one_ymCurvature hA ρ σ))).continuous)
    exact hcont.continuousOn.integrableOn_compact isCompact_unitCube4
  unfold chernWeilIntegral4D chernWeilIntegral4DComplex
  have hcoef : (1 / (32 * (π : ℂ) ^ 2)) = (((1 / (32 * π ^ 2) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcoef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    fun x _ => ?_
  simp [Complex.reCLM_apply, Complex.mul_re]

/-- **All-Smooth-Connection `PSU(N)` Fractional-Instanton Theorem on `T⁴` (Complex Form):**
For EVERY `N ≥ 1`, EVERY `'t Hooft` flux tensor `n`, and EVERY smooth `C²` twisted `PSU(N)`
connection `A : SmoothTwistedSUNConnection N n`, the exact 4D Chern–Weil integral equals
`(psunFracInstanton N t4Form (fluxVecOfTensor n) : ℂ)`. -/
theorem smooth_psun_chernWeilIntegral4DComplex_eq {N : ℕ} (hN : 1 ≤ N)
    (n : THooftFluxTensor) (A : SmoothTwistedSUNConnection N n) :
    chernWeilIntegral4DComplex A.A = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℂ) := by
  let A₀ := constTHooftConnection hN n
  have heq := chernWeil_integral_eq_of_same_twisted_bc
    (Ω := thooftTransition N n) (ΩInv := thooftTransitionInv N n)
    (A₀ := A₀.A) (A₁ := A.A)
    (fun μ x => thooftTransition_mul_inv N n μ x)
    (fun μ => contDiff_thooftTransition N n μ)
    (fun μ => contDiff_thooftTransitionInv N n μ)
    A₀.smooth A.smooth A₀.twisted_bc A.twisted_bc
  unfold chernWeilIntegral4DComplex
  rw [heq]
  have hconst_eq : ∀ x : Fin 4 → ℝ,
      (1 / (32 * (π : ℂ) ^ 2)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℂ) *
            Matrix.trace (ymCurvature A₀.A μ ν x * ymCurvature A₀.A ρ σ x)) =
      psuNInstantonDensity N (fun μ ν => thooftCurvature N n μ ν x) := by
    intro x
    unfold psuNInstantonDensity
    have hproj : ∀ μ ν, tracelessProj N (thooftCurvature N n μ ν x) = thooftCurvature N n μ ν x := by
      intro μ ν; unfold tracelessProj
      rw [thooftCurvature_eq_const, Matrix.trace_smul, fundCocharacter_trace hN, smul_zero,
        zero_div, zero_smul, sub_zero]
    dsimp only [A₀]
    simp_rw [hproj, ymCurvature_constTHooftConnection, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.trace_neg, mul_neg,
      Finset.sum_neg_distrib]
    ring
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [hconst_eq]
  exact thooftChernWeilIntegralComplex_eq_psunFracInstanton hN n

/-- **All-Smooth-Connection `PSU(N)` Fractional-Instanton Theorem on `T⁴` (Real Form):**
For EVERY `N ≥ 1`, EVERY `'t Hooft` flux tensor `n`, and EVERY smooth `C²` twisted `PSU(N)`
connection `A : SmoothTwistedSUNConnection N n`,
`chernWeilIntegral4D A.A = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ)`. -/
theorem smooth_psun_chernWeilIntegral4D_eq {N : ℕ} (hN : 1 ≤ N)
    (n : THooftFluxTensor) (A : SmoothTwistedSUNConnection N n) :
    chernWeilIntegral4D A.A = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) := by
  rw [chernWeilIntegral4D_eq_re_complex A.smooth,
    smooth_psun_chernWeilIntegral4DComplex_eq hN n A,
    ← Complex.ofReal_ratCast, Complex.ofReal_re]

/-- **All-Smooth-Connection `SO(M)` / `PSO(M)` Connection-Independence Theorem on `T⁴`:**
For EVERY smooth `C²` twisted `𝔰𝔬(M)` connection `A : SmoothTwistedSOConnection hM Φ`, its 4D
Chern–Weil curvature integral equals that of the constant-curvature Cartan connection
`soCartanCurvature hM Φ`. -/
theorem smooth_so_curvature_integral_eq_const {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (A : SmoothTwistedSOConnection hM Φ) :
    (∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (ymCurvature A.A μ ν x * ymCurvature A.A ρ σ x)) =
    (∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (soCartanCurvature hM Φ μ ν x * soCartanCurvature hM Φ ρ σ x)) := by
  let A₀ := constSOCartanConnection hM Φ
  have heq := chernWeil_integral_eq_of_same_twisted_bc
    (Ω := soCartanTransition hM Φ) (ΩInv := soCartanTransitionInv hM Φ)
    (A₀ := A₀.A) (A₁ := A.A)
    (fun μ x => soCartanTransition_mul_inv hM Φ μ x)
    (fun μ => contDiff_soCartanTransition hM Φ μ)
    (fun μ => contDiff_soCartanTransitionInv hM Φ μ)
    A₀.smooth A.smooth A₀.twisted_bc A.twisted_bc
  rw [heq]; dsimp only [A₀]
  simp_rw [ymCurvature_constSOCartanConnection]

/-- **All-Smooth-Connection `SO(3)` Fractional-Instanton Theorem on `T⁴`:** -/
theorem smooth_so3_instantonIntegral_eq (n : THooftFluxTensor)
    (A : SmoothTwistedSO3Connection n) :
    so3InstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
      (so3FracInstanton t4Form (fluxVecOfTensor n) : ℝ) := by
  unfold so3InstantonIntegral
  rw [smooth_so_curvature_integral_eq_const]
  exact so3InstantonIntegral_eq_so3FracInstanton n

/-- **All-Smooth-Connection `SO(2k + 1)` (`k ≥ 2`) Charge Theorem on `T⁴`:**
(On `T⁴`, `𝒫(B)` is even, so `soOddFracInstanton t4Form B = -𝒫(B)/2` is always an integer.) -/
theorem smooth_soOdd_instantonIntegral_eq {k : ℕ} (hk : 2 ≤ k) (n : THooftFluxTensor)
    (A : SmoothTwistedSOOddConnection k n) :
    soInstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
      (soOddFracInstanton t4Form (fluxVecOfTensor n) : ℝ) := by
  unfold soInstantonIntegral
  rw [smooth_so_curvature_integral_eq_const]
  exact soOddInstantonIntegral_eq_soOddFracInstanton hk n

/-- **All-Smooth-Connection `PSO(4k + 2)` (`k ≥ 0`) Fractional-Instanton Theorem on `T⁴`:** -/
theorem smooth_pso4kPlus2_instantonIntegral_eq (k : ℕ) (n : THooftFluxTensor)
    (A : SmoothTwistedPSO4kPlus2Connection k n) :
    soInstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
      (pso4kPlus2FracInstanton k t4Form (fluxVecOfTensor n) : ℝ) := by
  unfold soInstantonIntegral
  rw [smooth_so_curvature_integral_eq_const]
  exact pso4kPlus2InstantonIntegral_eq_pso4kPlus2FracInstanton k n

/-- **All-Smooth-Connection `PSO(4k)` (`k ≥ 1`) Fractional-Instanton Theorem on `T⁴`:** -/
theorem smooth_pso4k_instantonIntegral_eq {k : ℕ} (hk : 1 ≤ k) (n_s n_c : THooftFluxTensor)
    (A : SmoothTwistedPSO4kConnection k n_s n_c) :
    soInstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
      (pso4kFracInstanton k t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ) := by
  unfold soInstantonIntegral
  rw [smooth_so_curvature_integral_eq_const]
  exact pso4kInstantonIntegral_eq_pso4kFracInstanton hk n_s n_c

/-! ### 4. Concrete Genuinely Non-Abelian, Non-Constant-Curvature Fractional-Charge Witnesses -/

/-- The genuinely non-abelian, non-constant-curvature `PSU(3)` connection has exact 4D Chern–Weil
fractional instanton charge `-2 / 3`. -/
theorem nonAbelianPSU3Connection_charge :
    chernWeilIntegral4D nonAbelianPSU3Connection.A = -(2 / 3 : ℝ) := by
  rw [smooth_psun_chernWeilIntegral4D_eq (by omega) t4UnitFluxTensor nonAbelianPSU3Connection,
    fluxVecOfTensor_t4UnitFluxTensor]
  unfold psunFracInstanton; rw [t4_pontryagin_unit]; norm_num

/-- The genuinely non-abelian, non-constant-curvature `PSO(6)` connection has exact 4D Chern–Weil
fractional instanton charge `-3 / 4`. -/
theorem nonAbelianPSO6Connection_charge :
    soInstantonIntegral (fun x μ ν => ymCurvature nonAbelianPSO6Connection.A μ ν x) =
      -(3 / 4 : ℝ) := by
  rw [smooth_pso4kPlus2_instantonIntegral_eq 1 t4UnitFluxTensor nonAbelianPSO6Connection,
    fluxVecOfTensor_t4UnitFluxTensor]
  unfold pso4kPlus2FracInstanton; rw [t4_pontryagin_unit]; norm_num

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
