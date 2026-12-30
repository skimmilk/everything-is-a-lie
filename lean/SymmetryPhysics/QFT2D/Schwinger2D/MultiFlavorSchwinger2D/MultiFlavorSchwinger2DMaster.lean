/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.TwoFlavorSeparatedThooft
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorSpectrumAndSmallMass

/-!
# Master Module: Multi-Flavor `N_f ≥ 1` 2D Schwinger Model (`QED₂`) on `T²` and `ℝ²`

Aggregates the complete multi-flavor 2D Schwinger model (`QED₂`) formalization on rectangular
Euclidean 2-tori `T²(L₁, L₂)` and in the infinite-volume limit `ℝ²`, contrasting `N_f = 1` with
`N_f ≥ 2`:

1. **Multi-Flavor Photon / Singlet Mass & Determinant Tilt (`MultiFlavorOscillatingMeasure.lean`):**
   proves that raising the 1-loop Schwinger polarization factor to the `N_f`-th power
   (`(det D_A)^{N_f}`) shifts the oscillating-mode photon mass from `|e| / √π` to
   `m_γ(N_f) = |e| √(N_f / π)` and shifts every nonzero transverse Hodge mode variance from
   `λ_k⁻²` to `(λ_k (λ_k + N_f e² / π))⁻¹`.
2. **Continuum `Q = +1` Landau Zero Mode, Flat-Holonomy Cancellation, Massless `θ`-Independence,
   Single-Bilinear Vanishing & `'t Hooft` Condensate (`LandauQ1ZeroMode.lean`,
   `MultiFlavorFlatPartition.lean`, `MultiFlavorTorusGaugeIntegral.lean`):**
   - proves the exact `Q = +1` continuum Dirac zero-mode PDE, exact `L²(T²)` unit normalization,
     and exact pointwise `detFlat` identity cancelling `Z_{0, N_f}` identically at every finite volume;
   - given the zero-mode count `N_f |Q|` and Grassmann saturation rule (`k = N_f |Q|`) built into
     the sector definitions, proves exact massless `θ`-independence of `Z_{N_f}` for every `N_f ≥ 1`
     and exact vanishing of the single-flavor chiral condensate `⟨ψ̄_{L,a} ψ_{R,a}(x)⟩_{T²} = 0`
     at every finite volume (and in infinite volume) for every `N_f ≥ 2`, contrasting with `N_f = 1`;
   - evaluates the exact `2 N_f`-fermion `'t Hooft` condensate from all three Hodge sectors, proving
     `thooftCondDensity L₁ L₂ e Nf = (chiralCondDensity L₁ L₂ (e √N_f))^{N_f}` at every finite
     volume and `⟨𝒪_±(x)⟩_θ(s L₁, s L₂) → e^{±iθ} (m_γ(N_f) e^γ / (4π))^{N_f}` (`m_f = 0` first,
     then `s → ∞`).
3. **Separated-Point Correlators, `1 / r` Decay & Cluster Decomposition (`MultiFlavorTwoPtOpp.lean`,
   `TwoFlavorSeparatedThooft.lean`):**
   - derives `G_{N_f}^{+-}(e, d) = (1 / (4π² |d|²)) (m_γ(N_f) e^γ |d| / 2)^{2/N_f} exp((2/N_f) K₀(m_γ(N_f) |d|))`
     directly as the `s → ∞` limit of the derived three-sector torus correlator, decaying as
     `C_{N_f} r^{-2(1 - 1/N_f)} → 0` for every `N_f ≥ 2` (`1 / r` at `N_f = 2`), agreeing with
     `⟨ψ̄_{L,a} ψ_{R,a}⟩ = 0` and confirming cluster decomposition;
   - derives the `N_f = 2` separated-point `Q = +1` `'t Hooft` correlator
     `e^{iθ} (m_γ(2) e^γ / (8π² r)) exp(-K₀(m_γ(2) r))` from `T²(s L₁, s L₂)`, matching
     `e^{iθ} (m_γ(2) e^γ / (4π))²` as `r → 0⁺` and decaying like `1 / r → 0` as `r → ∞`.
4. **Input Bosonized Mass Matrix, Truncated Fixed-Volume Flux Sum & Assumed RG Small-Mass Scaling
   (`MultiFlavorBosonSpectrum.lean`, `MultiFlavorSpectrumAndSmallMass.lean`):**
   - takes the bosonized `N_f × N_f` mass-squared matrix `M_{ab} = e² / π` as an input and proves
     its exact diagonalization: ONE massive singlet eigenmode `m_γ(N_f)` and `(N_f - 1)` strictly
     massless neutral flavor modes (`m_γ(N_f)` is the photon / singlet mass ONLY, NOT a mass gap
     of the quadratic boson spectrum for `N_f ≥ 2`);
   - proves for the truncated flux-sector model sum `multiFlavorTruncatedFluxPartition` (which
     retains the massless `Q = 0` constant and leading `m_f^{N_f |Q|}` zero-mode powers in
     `Q ≠ 0`, NOT the full massive partition function `Z_{full}(m_f)`) that `∂_{m_f}|_0 = 0` for
     every `N_f ≥ 2` and `(Z_trunc(m_f) - Z_trunc(0)) / m_f^{N_f}` tends to the coincident-point
     model coefficient `multiFlavorCoincidentInstantonCoeff` (carrying `cos θ`), while proving
     that the coincident-point oscillating factor bounds the separated-point `N_f = 2` factor from
     above;
   - given the assumed `SU(N_f)_1` WZW mass-operator scaling dimension `Δ = 1 - 1 / N_f` and 2D
     RG scaling relations, proves the exact algebraic reduction to `M_gap ~ m_f^{N_f / (N_f + 1)}`
     and `⟨ψ̄ ψ⟩ ~ m_f^{(N_f - 1) / (N_f + 1)}` (`1 / 3` at `N_f = 2`, `1 / 2` at `N_f = 3`),
     proves non-differentiability at `m_f = 0⁺` for every `N_f ≥ 2`, and explicitly contrasts the
     two orders of limits.

## Scope
- All infinite-volume massless condensate and correlator limits are proved in the exact order
  **`m_f = 0` first, then `s → ∞` on `T²(s L₁, s L₂)`** (and then `|x - y| → ∞` for large-distance
  asymptotics).
- **Zero-mode selection input:** the per-flavor zero-mode count `|Q|` (giving `N_f |Q|` total
  chiral zero modes) and Grassmann saturation rule (`k = N_f |Q|`, setting unsaturated sectors to
  `0`) are built into the sector definitions in `MultiFlavorTorusGaugeIntegral.lean`; Lean proves
  the resulting arithmetic selection rules and `N_f = 1` vs `N_f ≥ 2` dichotomy.
- **Bosonized mass-matrix input:** `MultiFlavorBosonSpectrum.lean` takes the `N_f × N_f`
  bosonized quadratic mass-squared matrix `M_{ab} = e² / π` as an input and proves its exact
  diagonalization (`1` massive singlet + `N_f - 1` massless neutral modes).
- **Truncated flux-sector sum (`NOT` full `Z(m_f)`):** `multiFlavorTruncatedFluxPartition` keeps
  only the massless `Q = 0` constant and the leading `m_f^{N_f |Q|}` zero-mode powers in `Q ≠ 0`.
  It omits the `θ`-independent `O(m_f²)` term of `Q = 0` (which has the same order as `Q = ±1`
  at `N_f = 2` and dominates `m_f^{N_f}` for `N_f ≥ 3`, so `(Z_full(m_f) - Z_full(0)) / m_f^{N_f}`
  of the full partition function has no finite limit for `N_f ≥ 3`). Its `Q = ±1` coefficient
  `multiFlavorCoincidentInstantonCoeff` uses the coincident-point average rather than the
  `N_f`-separate-point spatial integral (strictly smaller at finite `e · L` for `N_f ≥ 2`), serving
  as a coincident-point model value / upper bound.
- **Assumed RG scaling inputs:** the exponents `N_f / (N_f + 1)` and `(N_f - 1) / (N_f + 1)` in
  `MultiFlavorSpectrumAndSmallMass.lean` are proved algebraically from the assumed `SU(N_f)_1` WZW
  scaling dimension `Δ = 1 - 1 / N_f` and 2D RG scaling relations, rather than from a
  non-perturbative massive multi-flavor measure construction.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-- **Master Theorem — Multi-Flavor `N_f ≥ 2` 2D Schwinger Model (`QED₂`) on `T²(L₁, L₂)` and `ℝ²`:**
for every rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`), coupling `e ≠ 0`, flavor count `Nf ≥ 2`,
spin structure `ν ∈ ℝ²`, vacuum angle `θ ∈ ℝ`, distinct points `x ≠ y`, nonzero direction
`v ≠ (0, 0)`, and nonzero mode `k ∈ ℤ²`:
1. Exact multi-flavor photon / singlet mass `m_γ(N_f) = |e| √(N_f / π)` and exact single-mode
   Gaussian variance shift `(λ_k (λ_k + N_f e² / π))⁻¹` under `(det D_A)^{N_f}`;
2. Exact massless `θ`-independence of `Z_{N_f}` and exact vanishing of the single-flavor chiral
   condensate `⟨ψ̄_{L,a} ψ_{R,a}⟩ = 0` at every finite volume and in infinite volume (contrasted
   with `N_f = 1`);
3. Exact finite-volume and infinite-volume `2 N_f`-fermion `'t Hooft` condensate
   `⟨𝒪_±(x)⟩_θ(s L₁, s L₂) → e^{±iθ} (m_γ(N_f) e^γ / (4π))^{N_f} ≠ 0` (`m_f = 0` first, then `s → ∞`);
4. Exact `s → ∞` limit of the derived `Q = 0` single-flavor two-point correlator
   `G_{N_f}^{+-}(e, x - y)`, decaying as `r^{-2(1 - 1 / N_f)} → 0` as `r → ∞` (`1 / r` at `N_f = 2`),
   plus the `N_f = 2` separated-point `Q = +1` `'t Hooft` correlator matching
   `e^{iθ} (m_γ(2) e^γ / (4π))²` as `r → 0⁺` and `1 / r → 0` as `r → ∞`;
5. Exact diagonalization of the input bosonized mass-squared matrix (`(N_f - 1)` massless neutral
   flavor modes, so `m_γ(N_f)` is NOT a mass gap of the quadratic boson spectrum for `N_f ≥ 2`),
   fixed-volume `∂_{m_f}|_0 = 0` and order-`m_f^{N_f}` coincident-point instanton limit for the
   truncated flux-sector model sum `multiFlavorTruncatedFluxPartition`, and non-analyticity of the
   assumed-RG small-mass scaling law `m^{(N_f - 1) / (N_f + 1)}` at `m = 0⁺`. -/
theorem multiFlavor_schwinger2D_master {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {Nf : ℕ} (hNf : 2 ≤ Nf) (ν : ℝ × ℝ) (θ : ℝ)
    {x y v : ℝ × ℝ} (hxy : x ≠ y) (hv : v ≠ (0, 0)) (k : ℤ × ℤ) :
    -- (1) Multi-flavor photon mass & exact Gaussian determinant tilt
    (multiFlavorSchwingerMass e Nf ^ 2 = (Nf : ℝ) * e ^ 2 / Real.pi ∧
      (∫ u, multiFlavorModeTiltRect L₁ L₂ e Nf k u ∂(gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))) = 1 ∧
      (∫ u, u ^ 2 * multiFlavorModeTiltRect L₁ L₂ e Nf k u ∂(gaussianReal 0 (maxwellHodgeVarRect L₁ L₂ k))) =
        (multiFlavorHodgeVarRect L₁ L₂ e Nf k : ℝ)) ∧
    -- (2) Massless `θ`-independence & exact single-flavor chiral condensate vanishing (`N_f ≥ 2` vs `N_f = 1`)
    (multiFlavorMasslessPartition L₁ L₂ θ Nf = multiFlavorMasslessPartition L₁ L₂ 0 Nf ∧
      multiFlavorMasslessPartition L₁ L₂ θ Nf = ((∫ α in unitSquare, (detFlat L₁ L₂ ν α) ^ Nf : ℝ) : ℂ) ∧
      multiFlavorSingleChiralCondPlus L₁ L₂ e θ 1 ≠ 0 ∧
      multiFlavorSingleChiralCondPlus L₁ L₂ e θ Nf = 0) ∧
    -- (3) Exact finite-volume & infinite-volume `2 N_f`-fermion `'t Hooft` condensate
    (thooftCondDensity L₁ L₂ e Nf = (chiralCondDensity L₁ L₂ (multiFlavorEffCoupling e Nf)) ^ Nf ∧
      0 < infVolThooftCondensate e Nf ∧
      Tendsto (fun s : ℝ => multiFlavorThooftCondPlus (s * L₁) (s * L₂) e θ Nf)
        atTop (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infVolThooftCondensate e Nf : ℂ))) ∧
      Tendsto (fun s : ℝ => multiFlavorThooftCondMinus (s * L₁) (s * L₂) e θ Nf)
        atTop (nhds (Complex.exp (-(Complex.I * (θ : ℂ))) * (infVolThooftCondensate e Nf : ℂ)))) ∧
    -- (4) Separated-point correlators, `r^{-2(1 - 1/N_f)}` (`1 / r` at `N_f = 2`) decay & `N_f = 2` `'t Hooft`
    (Tendsto (fun s : ℝ => multiFlavorChiralTwoPtOpp (s * L₁) (s * L₂) e Nf x y)
        atTop (nhds (infVolMultiFlavorTwoPtOpp e Nf (x - y))) ∧
      Tendsto (fun R : ℝ => infVolMultiFlavorTwoPtOpp e Nf (R * v.1, R * v.2)) atTop (nhds 0) ∧
      Tendsto (fun s : ℝ => twoFlavorSeparatedThooftPlus (s * L₁) (s * L₂) e θ x y)
        atTop (nhds (infVolTwoFlavorSeparatedThooftPlus e θ (x - y))) ∧
      Tendsto (fun r : ℝ => infVolTwoFlavorSeparatedThooftPlus e θ (r * v.1, r * v.2))
        (𝓝[>] (0 : ℝ)) (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infVolThooftCondensate e 2 : ℂ))) ∧
      Tendsto (fun R : ℝ => infVolTwoFlavorSeparatedThooftPlus e θ (R * v.1, R * v.2))
        atTop (nhds 0)) ∧
    -- (5) Input mass-matrix kernel, truncated flux-sum `∂_m|_0 = 0`, & assumed-RG small-mass scaling
    (Module.finrank ℝ (neutralFlavorSubspace Nf) = Nf - 1 ∧
      (∃ w : Fin Nf → ℝ, w ≠ 0 ∧ w ∈ neutralFlavorSubspace Nf ∧
        (multiFlavorBosonMassMatrix e Nf).mulVec w = 0) ∧
      HasDerivAt (fun m_f : ℝ => multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f) 0 0 ∧
      Tendsto (fun m_f : ℝ =>
          (multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
            multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf 0) / (m_f : ℂ) ^ Nf)
        (𝓝[≠] (0 : ℝ)) (nhds (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ)) ∧
      condensateScalingExp Nf = ((Nf : ℝ) - 1) / ((Nf : ℝ) + 1) ∧
      (0 < condensateScalingExp Nf ∧ condensateScalingExp Nf < 1) ∧
      ∀ L : ℝ, ¬ HasDerivWithinAt (fun m : ℝ => m ^ condensateScalingExp Nf) L (Set.Ici 0) 0) := by
  have h1 := multiFlavorModeTiltRect_exact_gaussian_shift (e := e) hL₁ hL₂ Nf k
  have hZ := multiFlavorMasslessPartition_theta_independent hL₁ hL₂ Nf ν θ
  have hdich := multiFlavorSingleChiralCondPlus_dichotomy hL₁ hL₂ e θ
  have hth := tendsto_multiFlavorThooftCond_atTop hL₁ hL₂ he (by omega : 1 ≤ Nf) θ
  have h2pt := tendsto_infVolMultiFlavorTwoPtOpp_largeDist he hNf hv
  have hsep := tendsto_infVolTwoFlavorSeparatedThooftPlus_asymptotics he θ hv
  have hspec := (multiFlavor_spectrum_dichotomy he).2 Nf hNf
  have hfv := multiFlavorTruncatedFluxPartition_fixedVol_derivs hL₁ hL₂ he hNf θ
  have hnd := (not_hasDerivWithinAt_condensate_scaling hNf zero_lt_one).2
  refine ⟨⟨multiFlavorSchwingerMass_sq e Nf, h1.1, h1.2⟩,
    ⟨hZ.2.2.2.1, hZ.2.2.1, hdich.1.2, (hdich.2 Nf hNf).1⟩,
    ⟨thooftCondDensity_eq_chiralCondDensity_pow hL₁ hL₂ e (by omega),
      infVolThooftCondensate_pos he (by omega), hth.1, hth.2.1⟩,
    ⟨tendsto_multiFlavorChiralTwoPtOpp_atTop hL₁ hL₂ he (by omega) hxy, h2pt.2.2,
      tendsto_twoFlavorSeparatedThooftPlus_atTop hL₁ hL₂ he θ hxy, hsep.1, hsep.2.2⟩,
    ⟨hspec.1, hspec.2.2, hfv.2.1, hfv.2.2.1, condensateScalingExp_eq (by omega),
      condensateScalingExp_mem_Ioo hNf, fun L hL => hnd L (by simpa [one_mul] using hL)⟩⟩

/-- **Concrete Non-Vacuous Benchmark Witnesses (`N_f = 1, 2, 3`, `L₁ = 1, L₂ = 2`, `e = 1`,
`θ = 0, π`):**
verifies strict monotonicity `m_γ(1) < m_γ(2) < m_γ(3)`, `Q = +1` Landau zero-mode `L²` unit
normalization on `T²(1, 2)`, nonzero `N_f = 1` vs zero `N_f = 2, 3` single-flavor chiral
condensate, strict positivity and `θ = 0` vs `θ = π` sign flip of the `N_f = 2` `'t Hooft`
condensate, exact `1 / R` decay amplitude `m_γ(2) e^γ / (8π²)` for BOTH `G_2^{+-}` and the
separated-point `'t Hooft` correlator along `v = (1, 0)`, exact neutral-flavor dimensions
`0, 1, 2` for `N_f = 1, 2, 3`, fixed-volume `∂_{m_f}|_0 = 0` for the `N_f = 2` truncated
flux-sector model sum, and exact assumed-RG small-mass scaling exponents `0, 1/3, 1/2`. -/
theorem multiFlavorSchwinger2D_nonvacuity_benchmarks :
    multiFlavorSchwingerMass 1 1 < multiFlavorSchwingerMass 1 2 ∧
    multiFlavorSchwingerMass 1 2 < multiFlavorSchwingerMass 1 3 ∧
    (∫ x in torusRect 1 2, ‖landauQ1HolModeRect 1 2 (0, 0) x‖ ^ 2 = 1) ∧
    multiFlavorSingleChiralCondPlus 1 2 1 0 1 ≠ 0 ∧
    multiFlavorSingleChiralCondPlus 1 2 1 0 2 = 0 ∧
    multiFlavorSingleChiralCondPlus 1 2 1 0 3 = 0 ∧
    0 < infVolThooftCondensate 1 2 ∧
    multiFlavorThooftCondPlus 1 2 1 Real.pi 2 = -multiFlavorThooftCondPlus 1 2 1 0 2 ∧
    Tendsto (fun R : ℝ => R * infVolMultiFlavorTwoPtOpp 1 2 (R * 1, R * 0))
      atTop (nhds (multiFlavorSchwingerMass 1 2 * Real.exp Real.eulerMascheroniConstant / (8 * Real.pi ^ 2))) ∧
    Tendsto (fun R : ℝ => R * ‖infVolTwoFlavorSeparatedThooftPlus 1 0 (R * 1, R * 0)‖)
      atTop (nhds (multiFlavorSchwingerMass 1 2 * Real.exp Real.eulerMascheroniConstant / (8 * Real.pi ^ 2))) ∧
    Module.finrank ℝ (neutralFlavorSubspace 1) = 0 ∧
    Module.finrank ℝ (neutralFlavorSubspace 2) = 1 ∧
    Module.finrank ℝ (neutralFlavorSubspace 3) = 2 ∧
    HasDerivAt (fun m_f : ℝ => multiFlavorTruncatedFluxPartition 1 2 1 0 2 m_f) 0 0 ∧
    condensateScalingExp 1 = 0 ∧
    condensateScalingExp 2 = 1 / 3 ∧
    condensateScalingExp 3 = 1 / 2 := by
  have hL1 : (0 : ℝ) < 1 := zero_lt_one
  have hL2 : (0 : ℝ) < 2 := two_pos
  have hv : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by norm_num
  have hdv : euclidDist2D ((1 : ℝ), (0 : ℝ)) = 1 := by unfold euclidDist2D; norm_num
  have hdich := multiFlavorSingleChiralCondPlus_dichotomy hL1 hL2 1 0
  have hth0 := (multiFlavorThooftCond_eq_phase_mul hL1 hL2 1 0 2).1
  have hthπ := (multiFlavorThooftCond_eq_phase_mul hL1 hL2 1 Real.pi 2).1
  have hth_flip : multiFlavorThooftCondPlus 1 2 1 Real.pi 2 = -multiFlavorThooftCondPlus 1 2 1 0 2 := by
    rw [hthπ, hth0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]; ring
  have h2opp := (tendsto_infVolMultiFlavorTwoPtOpp_largeDist one_ne_zero (Nf := 2) le_rfl hv).2.1
  have h2opp' : Tendsto (fun R : ℝ => R * infVolMultiFlavorTwoPtOpp 1 2 (R * 1, R * 0))
      atTop (nhds (multiFlavorSchwingerMass 1 2 * Real.exp Real.eulerMascheroniConstant / (8 * Real.pi ^ 2))) := by
    have hexp1 : (2 : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ)) = 1 := by norm_num
    have hpow2 : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp1, hdv, hpow2, Real.rpow_one] at h2opp
    have hamp : 1 / (4 * Real.pi ^ 2 * 1 ^ 2) *
        (multiFlavorSchwingerMass 1 2 * Real.exp Real.eulerMascheroniConstant * 1 / 2) =
        multiFlavorSchwingerMass 1 2 * Real.exp Real.eulerMascheroniConstant / (8 * Real.pi ^ 2) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hamp] at h2opp
    exact h2opp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R _ => by rw [Real.rpow_one])
  have h2sep := (tendsto_infVolTwoFlavorSeparatedThooftPlus_asymptotics one_ne_zero 0 hv).2.1
  rw [hdv, mul_one] at h2sep
  have hexps := scaling_exponents_values_and_homogeneity (Nf := 2) (by norm_num)
  exact ⟨multiFlavorSchwingerMass_strictMono one_ne_zero (by decide),
    multiFlavorSchwingerMass_strictMono one_ne_zero (by decide),
    integral_norm_sq_landauQ1HolModeRect hL1 hL2 (0, 0),
    hdich.1.2, (hdich.2 2 le_rfl).1, (hdich.2 3 (by norm_num)).1,
    infVolThooftCondensate_pos one_ne_zero (by norm_num),
    hth_flip, h2opp', h2sep,
    by simpa using finrank_neutralFlavorSubspace (Nf := 1) le_rfl,
    by simpa using finrank_neutralFlavorSubspace (Nf := 2) (by norm_num),
    by simpa using finrank_neutralFlavorSubspace (Nf := 3) (by norm_num),
    (multiFlavorTruncatedFluxPartition_fixedVol_derivs hL1 hL2 one_ne_zero le_rfl 0).2.1,
    hexps.1, hexps.2.1, hexps.2.2.1⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
