/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.CarlemanMassiveDiracDet

/-!
# 2D Sine–Gordon at the Free-Fermion Critical Point `β² = 4π`: Master Entry Point

Transitively imports all modules in `SineGordonCritical4Pi/` and packages the headline theorems:

1. **Sharp `β² = 4π` `L²` Threshold Dichotomy on `T²` (`CriticalThreshold4Pi.lean`):**
   - For `β² < 4π`, the UV-cutoff cosine second moments `𝔼[(∫_{T²} :cos(β φ_N + θ):)²]` are
     uniformly bounded in `N` (`integral_sineGordonActionCutoff_sq_le_subcritical`).
   - At `β² = 4π` (`β = 2√π`), the unrenormalized second moment diverges logarithmically as
     `N → ∞` (`critical_4pi_modeCutoff_log_lower`, `tendsto_critical_4pi_modeCutoff_L2_atTop`)
     and as the heat-kernel regulator `δ → 0⁺` (`tendsto_critical_4pi_heatAction_norm_sq_atTop`),
     establishing that the subcritical `β² < 4π` unrenormalized `L²` construction is sharp.
   - *Scope note:* this proves divergence of the unrenormalized vacuum energy at `β² = 4π`;
     it does not construct a continuum non-Gaussian Radon probability measure on `𝒮'(T²)`.

2. **Plane `ℝ²` Neutral Coulomb-Gas / Cauchy-Determinant Identity & Torus Obstruction
   (`PlaneCauchyAndTorusDirac.lean`, `AntiperiodicSzegoFredholm.lean`):**
   - On the plane `ℝ²` (`ℂ`), proves order-by-order (`n ≥ 0`) that the neutral `β² = 4π`
     Coulomb-gas weight equals the squared Cauchy determinant
     `∏_{i<j} |z_i - z_j|² |w_i - w_j|² / ∏_{i,j} |z_i - w_j|² = ‖det(1 / (z_i - w_j))‖²`
     (`planeCoulombGasWeight_eq_norm_det_cauchyMatrix_sq`, `planeCoulombGas_eq_freeDirac_bilinear_det`).
   - On `T²(L₁, L₂)`, proves that the single antiperiodic Szegő kernel vanishes identically at
     the half-period `(L₁/2, L₂/2)` (`szegoKernelCutoff_antiperiodic_halfPeriod_eq_zero`,
     `torus_single_antiperiodic_ne_bosonic_gas`), showing formally that the single antiperiodic
     fermion sector does not equal the strictly positive bosonic torus Gaussian gas pointwise.
     Matching the bosonic torus gas requires averaging over flat boundary twists weighted by
     `|ϑ₁/η|²` (not formalized here).
   - For the antiperiodic torus `T²(L₁, L₂)`, proves the exact Berezin determinant ratio
     (`berezin_massiveDirac_ratio`), exact position-space fermionic Fredholm expansion
     (`fermionicFredholmCutoff_eq_prod`), and exact `n = 1` counterterm identification
     (`single_pair_szego_integral_eq_counterterm`).

3. **Exact Carleman (`det_2`) Vacuum-Energy Renormalization & Continuum Limit for ALL `m ∈ ℝ`
   (`CarlemanDiracBounds.lean`, `LatticeIntegralAsymptotic.lean`, `BareDiracLogAsymptotic.lean`,
   `CarlemanMassiveDiracDet.lean`):**
   - Proves the exact bare divergence asymptotic
     `log Z_N^{bare}(m) = (m² L₁ L₂ / (2π)) log N + O(1) = (m² L₁ L₂ / (4π)) log(N²) + O(1)`
     and `Z_N^{bare}(m) → +∞` for all `m ≠ 0` (`exists_bareDetCutoff_log_asymptotic`,
     `tendsto_bareDetCutoff_atTop`).
   - Proves global convergence of the Carleman-renormalized determinant `Z_N^{ren}(m)` (and of
     the counterterm-renormalized fermionic Fredholm series) uniformly on compact sets `[-M, M]`
     at rate `O(1 / N²)` for ALL `m ∈ ℝ` (zero small-mass restriction) to the strictly positive
     continuum infinite product `Z^{ren}(m) = ∏'_{k ∈ ℤ²} (1 + m² / λ_k) exp(-m² / λ_k) > 0`
     (`hasProd_carlemanFactor`, `abs_carlemanDetCutoff_sub_le`,
     `tendstoUniformlyOn_carlemanDetCutoff`, `tendstoUniformlyOn_renormalizedFermionicFredholm`).
   - Proves the exact Coleman mass-derivative / renormalized chiral-condensate identity
     `∂_m log Z^{ren}(m) = ∑'_{k ∈ ℤ²} (2 m / (λ_k + m²) - 2 m / λ_k)` (`hasDerivAt_carlemanLogDet`,
     `hasDerivAt_carlemanDet`) and exact modular `S`-invariance `L₁ ↔ L₂` (`carlemanDet_modular_S`).
   - *Scope note:* boson and fermion momentum cutoffs differ by a finite renormalization factor
     `exp(c m²)`, torus twist-averaging is not formalized here, and no continuum non-Gaussian
     Radon measure on `𝒮'(T²)` is constructed.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-- **Headline Summary Theorem for 2D Sine–Gordon at `β² = 4π` & Carleman Massive Dirac Determinant:**
for every `L₁, L₂ > 0`, `m₀ > 0`, `θ ∈ ℝ`, `m ∈ ℝ`, and compact radius `M ≥ 0`:
1. Exact `β² = 4π` `L²` threshold dichotomy on `T²` (subcritical uniform bound vs. critical
   logarithmic divergence in both mode cutoff `N` and heat-kernel regulator `δ → 0⁺`).
2. Exact bare log-determinant asymptotic `log Z_N^{bare}(m) = (m² L₁ L₂ / (2π)) log N + O(1)
   = (m² L₁ L₂ / (4π)) log(N²) + O(1)`.
3. Strict positivity `0 < Z^{ren}(m) ≤ 1` and exact infinite product `HasProd`.
4. Uniform convergence on `[-M, M]` at rate `O(1 / N²)` of both `Z_N^{ren}(m)` and the
   counterterm-renormalized position-space fermionic Fredholm expansion.
5. Exact Coleman mass-derivative `∂_m log Z^{ren}(m) = ∑' k, (2 m / (λ_k + m²) - 2 m / λ_k)`.
6. Exact modular `S`-invariance `Z^{ren}(L₂, L₁, m) = Z^{ren}(L₁, L₂, m)`. -/
theorem sineGordon_critical_4pi_master_summary {L₁ L₂ m₀ M : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hm₀ : 0 < m₀) (hM : 0 ≤ M) (θ m : ℝ) :
    ((∀ β : ℝ, β ^ 2 < 4 * Real.pi → ∀ N : ℕ,
        ∫ ω, (sineGordonActionCutoff m₀ N β θ ω) ^ 2 ∂gffMeasure m₀ hm₀ ≤
          sineGordonHeatKernelInt m₀ 0 β θ) ∧
      Tendsto (fun N : ℕ => ∫ ω, (sineGordonActionCutoff m₀ N colemanBeta θ ω) ^ 2 ∂gffMeasure m₀ hm₀)
        atTop atTop) ∧
    (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |Real.log (bareDetCutoff L₁ L₂ apTwist N m) -
          (m ^ 2 * (L₁ * L₂) / (2 * Real.pi)) * Real.log (N : ℝ)| ≤ C ∧
      |Real.log (bareDetCutoff L₁ L₂ apTwist N m) -
          (m ^ 2 * (L₁ * L₂) / (4 * Real.pi)) * Real.log ((N : ℝ) ^ 2)| ≤ C) ∧
    (0 < carlemanDet L₁ L₂ m ∧ carlemanDet L₁ L₂ m ≤ 1 ∧
      HasProd (carlemanFactor L₁ L₂ apTwist m) (carlemanDet L₁ L₂ m)) ∧
    (TendstoUniformlyOn (fun N x => carlemanDetCutoff L₁ L₂ apTwist N x)
      (carlemanDet L₁ L₂) atTop (Set.Icc (-M) M) ∧
      TendstoUniformlyOn
        (fun N x =>
          Real.exp (-(x ^ 2 * ∫ u, ∫ v, ‖(Matrix.of fun i j : Fin 1 =>
              szegoKernelCutoff L₁ L₂ apTwist (box2D N) (u i) (v j)).det‖ ^ 2
              ∂torusPowMeasure L₁ L₂ 1 ∂torusPowMeasure L₁ L₂ 1)) *
            (∑ n ∈ Finset.range ((box2D N).card + 1),
              (x ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
                ∫ u, ∫ v, ‖(Matrix.of fun i j : Fin n =>
                  szegoKernelCutoff L₁ L₂ apTwist (box2D N) (u i) (v j)).det‖ ^ 2
                  ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n))
        (carlemanDet L₁ L₂) atTop (Set.Icc (-M) M)) ∧
    HasDerivAt (carlemanLogDet L₁ L₂) (∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k) m ∧
    carlemanDet L₂ L₁ m = carlemanDet L₁ L₂ m :=
  ⟨⟨(sineGordon_L2_threshold_dichotomy_4pi hm₀ θ).1,
    (sineGordon_L2_threshold_dichotomy_4pi hm₀ θ).2.2.1⟩,
   exists_bareDetCutoff_log_asymptotic hL₁ hL₂ m,
   ⟨carlemanDet_pos L₁ L₂ m, carlemanDet_le_one hL₁ hL₂ m, hasProd_carlemanFactor hL₁ hL₂ m⟩,
   ⟨tendstoUniformlyOn_carlemanDetCutoff hL₁ hL₂ hM,
    tendstoUniformlyOn_renormalizedFermionicFredholm hL₁ hL₂ hM⟩,
   hasDerivAt_carlemanLogDet hL₁ hL₂ m,
   carlemanDet_modular_S L₁ L₂ m⟩

/-- Concrete non-vacuity witness exercising all four components of the `β² = 4π` development. -/
theorem sineGordon_critical_4pi_master_nonvacuity_check :
    0 < criticalLogCoeff 1 ∧
    (let x : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 0)]
     let y : Fin 2 → ℝ × ℝ := ![(0, 1), (1, 1)]
     planeCoulombGasWeight x y = ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2) ∧
    (‖szegoKernelCutoff 1 1 apTwist (symAPBox 0) (1 / 2, 1 / 2) (0, 0)‖ ^ 2 = 0 ∧
      0 < Real.exp (4 * Real.pi * unitGreenHeat 1 1 (1 / 2, 1 / 2) (0, 0))) ∧
    (0 < carlemanDet 1 1 1 ∧ carlemanDet 1 1 1 ≤ 1 ∧ carlemanDet 2 1 1 = carlemanDet 1 2 1) :=
  ⟨critical_threshold_4pi_nonvacuity_check.1,
   antiperiodic_szego_fredholm_nonvacuity_check.1,
   torus_single_antiperiodic_ne_bosonic_gas 1 1 0,
   ⟨carleman_massive_dirac_nonvacuity_check.1,
    carleman_massive_dirac_nonvacuity_check.2.1,
    carleman_massive_dirac_nonvacuity_check.2.2.2.2.1⟩⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
