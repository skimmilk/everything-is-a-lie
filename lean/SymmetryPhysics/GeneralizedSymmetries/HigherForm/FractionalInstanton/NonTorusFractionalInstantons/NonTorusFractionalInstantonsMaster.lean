/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.CP2FractionalInstantons

/-!
# Master Theorem: Smooth Fractional-Instanton Connections on `S² × S²` and `ℂℙ²`

This master module packages the smooth (`C²`) fractional-instanton connections, explicit chart
atlases, transition-function non-lifting obstructions, exact 4D Lebesgue Chern–Weil curvature
integrals, genuinely non-abelian perturbation witnesses, and side-by-side three-manifold
(`T⁴`, `S² × S²`, `ℂℙ²`) benchmarks for `SO(3)`, `SO(M)` (`M ≥ 5`), and `PSU(N)` (`N ≥ 2`):

1. **`s2xs2_fractional_instantons_master`:**
   - Explicit 2-chart stereographic atlas on `S²` (`det J = 1 / r⁴ > 0`) and 4-chart cocycle atlas
     on `S² × S²`.
   - Exact chart-overlap gauge compatibility and genuine non-lifting obstructions (`SO(M)` lifts to
     `Spin(M)` iff `2 ∣ m₁ ∧ 2 ∣ m₂`; `PSU(N)` lifts to `SU(N)` iff `N ∣ m₁ ∧ N ∣ m₂`).
   - Exact 4D Lebesgue curvature integrals on `(S² \ {∞}) × (S² \ {∞}) ≅ ℝ⁴`:
     `SO(3)` gives `-(1/2) m₁ m₂` (`-1/2` at `(1, 1)`), `SO(M)` (`M ≥ 5`) gives `-m₁ m₂ ∈ ℤ`
     (always integer on Spin `S² × S²`), and `PSU(N)` (`N ≥ 2`) gives `-((N - 1) / N) m₁ m₂`.
2. **`cp2_fractional_instantons_master`:**
   - Explicit 3-chart homogeneous affine atlas on `ℂℙ²`, exact projective equivalence and
     triple-overlap cocycle, Fubini–Study pullback identity `φ_{βα}^* α_FS = α_FS - d(arg Z_β)`,
     and exact Kähler volume normalization `(1 / (16 π²)) ∫_{ℝ⁴} ∑ ε ω_FS ω_FS = 1`
     (`∫_{ℝ⁴} 2 / (1 + ‖x‖²)³ = π²`).
   - Genuine non-lifting obstructions (`SO(M)` lifts to `Spin(M)` iff `2 ∣ m`; `PSU(N)` lifts to
     `SU(N)` iff `N ∣ m`).
   - Exact 4D Lebesgue curvature integrals on `U₀ = ℂℙ² \ ℂℙ¹ ≅ ℝ⁴`:
     `SO(3)` gives `-(1/4) m²` (`-1/4` at `m = 1` — proved **NOT half-integer**), `SO(M)` (`M ≥ 5`)
     gives `-(1/2) m²` (`-1/2 ∉ ℤ` at `m = 1` — **genuinely half-integer** on non-Spin `ℂℙ²`),
     and `PSU(N)` (`N ≥ 2`) gives `-((N - 1) / (2 N)) m²`.
   - Non-Spin fermion structure note: `ℂℙ²` is non-Spin (`w₂(Tℂℙ²) = x ≠ 0`), so coupling fermions
     on `ℂℙ²` requires a `Spinᶜ` or twisted `(Spin × G) / ℤ₂` structure (connecting directly to
     `CechW2Converse/CP2TwistedWitness.lean` and `SpinCBordism/`).
3. **`nonabelian_nontorus_fractional_witnesses_master`:**
   - Exact compactly-supported non-abelian Chern–Simons transgression invariance on `ℝ⁴` for
     `SO(3)`, `SO(M)`, and `PSU(N)`, plus concrete genuinely non-abelian `C²` witnesses on both
     `S² × S²` and `ℂℙ²` with `[A₁(0), A₂(0)] ≠ 0` and unchanged exact fractional charges.
4. **`three_manifold_comparison_benchmarks`:**
   - Side-by-side non-vacuous comparison of `T⁴`, `S² × S²`, and `ℂℙ²` for `SO(3)`, `SO(5)`,
     `PSU(2)`, `PSU(3)`, `PSU(4)`, and `PSU(5)`, explicitly contrasting `SO(5)` (`-1 ∈ ℤ` on `T⁴`
     and `S² × S²` vs. `-1/2 ∉ ℤ` on `ℂℙ²`) and `SO(3)` (`-1/2` on `T⁴` and `S² × S²` vs. `-1/4`,
     not half-integer, on `ℂℙ²`).

## Scope

The baseline Hopf monopole (`S² × S²`) and Fubini–Study (`ℂℙ²`) connections constructed from line
bundles are abelian (taking values in a Cartan subalgebra of `𝔰𝔬(M)` or `𝔰𝔲(N)`). Exact invariance
under arbitrary smooth (`C²`) compactly-supported non-abelian `ad(P)`-valued 1-form perturbations
is proved via 4D relative Chern–Simons transgression, together with explicit genuinely non-abelian
witnesses on both `S² × S²` and `ℂℙ²`. Classification of all smooth principal `PSU(N)` / `SO(M)`
bundles over arbitrary closed 4-manifolds lies outside the scope of this module.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real MeasureTheory Filter Set SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open SymmetryPhysics.Topology.VanDerBlij
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-- **Master Theorem 1 (Smooth Fractional-Instanton Connections on `S² × S²`):**
Packages the smooth 4-chart stereographic atlas, chart-overlap gauge compatibility, exact
`SO(M) → Spin(M)` and `PSU(N) → SU(N)` non-lifting obstructions, and exact 4D Lebesgue curvature
integrals for `SO(3)`, `SO(M)` (`M ≥ 5`, always integer on `S² × S²`), and `PSU(N)` (`N ≥ 2`). -/
theorem s2xs2_fractional_instantons_master :
    (∀ (c b a : Fin 2 × Fin 2) (x : Fin 4 → ℝ),
      (x 0, x 1) ≠ (0, 0) → (x 2, x 3) ≠ (0, 0) →
      s2xs2ChartTransition c b (s2xs2ChartTransition b a x) = s2xs2ChartTransition c a x) ∧
    (∀ {M N : ℕ} (hM : 3 ≤ M) (hN : 2 ≤ N) (m₁ m₂ : ℤ),
      ((∃ s₁ s₂ : ℝ × ℝ → CompactSpin M,
        (∀ φ : Cl M →ₗ[ℝ] ℝ, ContinuousOn (fun z => φ (s₁ z).1.val) {z | z ≠ 0}) ∧
        (∀ φ : Cl M →ₗ[ℝ] ℝ, ContinuousOn (fun z => φ (s₂ z).1.val) {z | z ≠ 0}) ∧
        (∀ z, z ≠ 0 → (spinCoverHom M (s₁ z)).1.1 =
          soSphereTransition (by omega : 2 * 1 ≤ M) m₁ z.1 z.2) ∧
        (∀ z, z ≠ 0 → (spinCoverHom M (s₂ z)).1.1 =
          soSphereTransition (by omega : 2 * 1 ≤ M) m₂ z.1 z.2)) ↔
        (2 : ℤ) ∣ m₁ ∧ (2 : ℤ) ∣ m₂) ∧
      ((∃ g₁ g₂ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ,
        ContinuousOn g₁ {z | z ≠ 0} ∧ ContinuousOn g₂ {z | z ≠ 0} ∧
        (∀ z, z ≠ 0 → g₁ z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
        (∀ z, z ≠ 0 → g₂ z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
        (∀ z, z ≠ 0 → ∀ X, g₁ z * X * (g₁ z)ᴴ =
          puSphereTransition N m₁ z.1 z.2 * X * (puSphereTransition N m₁ z.1 z.2)ᴴ) ∧
        (∀ z, z ≠ 0 → ∀ X, g₂ z * X * (g₂ z)ᴴ =
          puSphereTransition N m₂ z.1 z.2 * X * (puSphereTransition N m₂ z.1 z.2)ᴴ)) ↔
        (N : ℤ) ∣ m₁ ∧ (N : ℤ) ∣ m₂)) ∧
    (∀ m₁ m₂ : ℤ,
      so3InstantonIntegralEuclid (so3S2xS2Conn m₁ m₂) = -(1 / 2 : ℝ) * (m₁ : ℝ) * (m₂ : ℝ) ∧
      so3InstantonIntegralEuclid (so3S2xS2Conn m₁ m₂) =
        (so3FracInstanton s2xs2Form ![m₁, m₂] : ℝ)) ∧
    (∀ {M : ℕ} (hM : 5 ≤ M) (m₁ m₂ : ℤ),
      soInstantonIntegralEuclid (soS2xS2Conn (by omega : 2 * 1 ≤ M) m₁ m₂) =
        -((m₁ : ℝ) * (m₂ : ℝ)) ∧
      soInstantonIntegralEuclid (soS2xS2Conn (by omega : 2 * 1 ≤ M) m₁ m₂) =
        (soOddFracInstanton s2xs2Form ![m₁, m₂] : ℝ)) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ m₁ m₂ : ℤ,
      psunInstantonIntegralEuclid (psunS2xS2Conn N m₁ m₂) =
        -(((N : ℝ) - 1) / (N : ℝ)) * (m₁ : ℝ) * (m₂ : ℝ) ∧
      psunInstantonIntegralEuclid (psunS2xS2Conn N m₁ m₂) =
        (psunFracInstanton N s2xs2Form ![m₁, m₂] : ℝ)) :=
  ⟨s2xs2ChartTransition_cocycle,
   fun hM hN m₁ m₂ => s2xs2_nonlifting_obstruction hM hN m₁ m₂,
   so3S2xS2_instanton_integral,
   fun hM m₁ m₂ => ⟨(soHighS2xS2_instanton_integral hM m₁ m₂).1,
     (soHighS2xS2_instanton_integral hM m₁ m₂).2.1⟩,
   fun hN m₁ m₂ => psunS2xS2_instanton_integral hN m₁ m₂⟩

/-- **Master Theorem 2 (Smooth Fractional-Instanton Connections on Non-Spin `ℂℙ²`):**
Packages the 3-chart homogeneous affine atlas and cocycles, Fubini–Study volume normalization
(`∫_{ℝ⁴} 2 / (1 + ‖x‖²)³ = π²`), exact non-lifting obstructions, exact 4D Lebesgue curvature
integrals for `SO(3)` (quarter-instanton `-1/4`, NOT half-integer), `SO(M)` (`M ≥ 5`, genuinely
half-integer `-1/2 ∉ ℤ`), and `PSU(N)` (`N ≥ 2`), and the non-Spin characteristic class of `ℂℙ²`. -/
theorem cp2_fractional_instantons_master :
    (∫ x : Fin 4 → ℝ, 2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 = Real.pi ^ 2) ∧
    ((1 / (16 * π ^ 2)) * ∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv 1 μ ν x * cp2ScalarCurv 1 ρ σ x = 1) ∧
    (∀ (γ β α : Fin 3) (z : ℂ × ℂ),
      cp2HomLift α z β ≠ 0 → cp2HomLift α z γ ≠ 0 →
      cp2ChartTransitionC γ β (cp2ChartTransitionC β α z) = cp2ChartTransitionC γ α z ∧
      cp2U1Transition γ β (cp2ChartTransitionC β α z) * cp2U1Transition β α z =
        cp2U1Transition γ α z) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ m : ℤ,
      (∃ g : Fin 3 → Fin 3 → ℂ × ℂ → Matrix (Fin N) (Fin N) ℂ,
        (∀ β α, ContinuousOn (g β α) {z | cp2HomLift α z β ≠ 0}) ∧
        (∀ β α z, cp2HomLift α z β ≠ 0 → g β α z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
        (∀ β α z, cp2HomLift α z β ≠ 0 → ∀ X : Matrix (Fin N) (Fin N) ℂ,
          g β α z * X * (g β α z)ᴴ =
            puCP2Transition N m β α z * X * (puCP2Transition N m β α z)ᴴ) ∧
        (∀ γ β α z, cp2HomLift α z β ≠ 0 → cp2HomLift α z γ ≠ 0 →
          g γ β (cp2ChartTransitionC β α z) * g β α z = g γ α z)) ↔ (N : ℤ) ∣ m) ∧
    (∀ {M : ℕ} (hM : 3 ≤ M) (m : ℤ),
      (∃ s : Fin 3 → Fin 3 → ℂ × ℂ → CompactSpin M,
        (∀ β α (φ : Cl M →ₗ[ℝ] ℝ),
          ContinuousOn (fun z => φ (s β α z).1.val) {z | cp2HomLift α z β ≠ 0}) ∧
        (∀ β α z, cp2HomLift α z β ≠ 0 →
          (spinCoverHom M (s β α z)).1.1 = soCP2Transition (by omega : 2 * 1 ≤ M) m β α z) ∧
        (∀ γ β α z, cp2HomLift α z β ≠ 0 → cp2HomLift α z γ ≠ 0 →
          s γ β (cp2ChartTransitionC β α z) * s β α z = s γ α z)) ↔ (2 : ℤ) ∣ m) ∧
    (∀ m : ℤ,
      so3InstantonIntegralEuclid (so3CP2Conn m) = -(1 / 4 : ℝ) * (m : ℝ) ^ 2 ∧
      so3InstantonIntegralEuclid (so3CP2Conn m) = (so3FracInstanton cp2Form ![m] : ℝ)) ∧
    (∀ k : ℤ, so3InstantonIntegralEuclid (so3CP2Conn 1) ≠ (k : ℝ) / 2) ∧
    (∀ {M : ℕ} (hM : 5 ≤ M) (m : ℤ),
      soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) m) =
        -(1 / 2 : ℝ) * (m : ℝ) ^ 2 ∧
      soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) m) =
        (soOddFracInstanton cp2Form ![m] : ℝ)) ∧
    (∀ {M : ℕ} (hM : 5 ≤ M) (k : ℤ),
      soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) 1) ≠ (k : ℝ)) ∧
    (∀ {N : ℕ} (hN : 2 ≤ N) (m : ℤ),
      psunInstantonIntegralEuclid (psunCP2Conn N m) =
        -(((N : ℝ) - 1) / (2 * (N : ℝ))) * (m : ℝ) ^ 2 ∧
      psunInstantonIntegralEuclid (psunCP2Conn N m) = (psunFracInstanton N cp2Form ![m] : ℝ)) ∧
    (¬ IsEvenIntersectionForm cp2Form ∧ IsCharacteristic cp2Form ![1]) :=
  ⟨integral_two_fubiniStudy_euclid4,
   cp2_fubiniStudy_volume_normalized,
   fun γ β α z hβ hγ =>
     ⟨cp2ChartTransitionC_cocycle γ β α z hβ hγ, cp2U1Transition_cocycle γ β α z hβ hγ⟩,
   fun hN m => cp2_full_three_chart_pu_lifts_to_SU_iff hN m,
   fun hM m => cp2_full_three_chart_so_lifts_to_Spin_iff hM m,
   so3CP2_instanton_integral,
   so3CP2_unit_not_half_integer.2,
   fun hM m => soHighCP2_instanton_integral hM m,
   fun hM => (soHighCP2_unit_half_integer hM).2,
   fun hN m => psunCP2_instanton_integral hN m,
   ⟨cp2Form_not_isEven, cp2Form_char⟩⟩

/-- **Master Theorem 3 (Genuinely Non-Abelian Perturbation Witnesses on `S² × S²` and `ℂℙ²`):**
Concrete smooth `C²` genuinely non-abelian connections (`[A₁(0), A₂(0)] ≠ 0`) obtained by
compactly-supported `ad(P)`-valued perturbations of the Hopf and Fubini–Study connections,
preserving the exact fractional charges `Q_{SO(3)}(S² × S²) = -1/2`, `Q_{PSU(3)}(S² × S²) = -2/3`,
`Q_{SO(3)}(ℂℙ²) = -1/4`, and `Q_{PSU(3)}(ℂℙ²) = -1/3`. -/
theorem nonabelian_nontorus_fractional_witnesses_master :
    so3InstantonIntegralEuclid nonAbelianSO3S2xS2Conn = -(1 / 2 : ℝ) ∧
    (nonAbelianSO3S2xS2Conn 1 0 * nonAbelianSO3S2xS2Conn 2 0 ≠
      nonAbelianSO3S2xS2Conn 2 0 * nonAbelianSO3S2xS2Conn 1 0) ∧
    psunInstantonIntegralEuclid nonAbelianPSU3S2xS2Conn = -(2 / 3 : ℝ) ∧
    (nonAbelianPSU3S2xS2Conn 1 0 * nonAbelianPSU3S2xS2Conn 2 0 ≠
      nonAbelianPSU3S2xS2Conn 2 0 * nonAbelianPSU3S2xS2Conn 1 0) ∧
    so3InstantonIntegralEuclid nonAbelianSO3CP2Conn = -(1 / 4 : ℝ) ∧
    (nonAbelianSO3CP2Conn 1 0 * nonAbelianSO3CP2Conn 2 0 ≠
      nonAbelianSO3CP2Conn 2 0 * nonAbelianSO3CP2Conn 1 0) ∧
    psunInstantonIntegralEuclid nonAbelianPSU3CP2Conn = -(1 / 3 : ℝ) ∧
    (nonAbelianPSU3CP2Conn 1 0 * nonAbelianPSU3CP2Conn 2 0 ≠
      nonAbelianPSU3CP2Conn 2 0 * nonAbelianPSU3CP2Conn 1 0) :=
  ⟨nonabelian_s2xs2_witnesses.1, nonabelian_s2xs2_witnesses.2.1,
   nonabelian_s2xs2_witnesses.2.2.1, nonabelian_s2xs2_witnesses.2.2.2,
   nonabelian_cp2_witnesses_and_nonspin.1, nonabelian_cp2_witnesses_and_nonspin.2.1,
   nonabelian_cp2_witnesses_and_nonspin.2.2.1, nonabelian_cp2_witnesses_and_nonspin.2.2.2.1⟩

/-- **Master Theorem 4 (Side-by-Side Three-Manifold Benchmarks: `T⁴` vs. `S² × S²` vs. `ℂℙ²`):**
Concrete non-vacuous evaluations comparing `T⁴`, `S² × S²`, and `ℂℙ²` across `SO(3)`, `SO(5)`,
`PSU(2)`, `PSU(3)`, `PSU(4)`, and `PSU(5)`:
- `SO(5)`: `-1 ∈ ℤ` (`0 mod ℤ`) on `T⁴` and `S² × S²` vs. `-1/2 ∉ ℤ` (`1/2 mod ℤ`) on `ℂℙ²`.
- `SO(3)`: `-1/2` (`1/2 mod ℤ`) on `T⁴` and `S² × S²` vs. `-1/4` (NOT half-integer) on `ℂℙ²`.
- `PSU(2)`: `-1/2` on `T⁴` and `S² × S²` vs. `-1/4` on `ℂℙ²`.
- `PSU(3)`: `-2/3` on `T⁴` and `S² × S²` vs. `-1/3` on `ℂℙ²`.
- `PSU(4)`: `-3/4` on `T⁴` and `S² × S²` vs. `-3/8` on `ℂℙ²`.
- `PSU(5)`: `-4/5` on `T⁴` and `S² × S²` vs. `-2/5` on `ℂℙ²`. -/
theorem three_manifold_comparison_benchmarks :
    -- SO(3) across T⁴, S² × S², ℂℙ²
    (so3InstantonIntegral (fun x μ ν => so3Curvature t4UnitFluxTensor μ ν x) = -(1 / 2 : ℝ) ∧
      so3InstantonIntegralEuclid (so3S2xS2Conn 1 1) = -(1 / 2 : ℝ) ∧
      so3InstantonIntegralEuclid (so3CP2Conn 1) = -(1 / 4 : ℝ)) ∧
    -- SO(5) across T⁴, S² × S², ℂℙ² (integer on T⁴ and S² × S², genuinely half-integer on ℂℙ²)
    (soInstantonIntegral (fun x μ ν => soOddCurvature 2 t4UnitFluxTensor μ ν x) = -1 ∧
      soInstantonIntegralEuclid (soS2xS2Conn (M := 5) (by omega) 1 1) = -1 ∧
      soInstantonIntegralEuclid (soCP2Conn (M := 5) (by omega) 1) = -(1 / 2 : ℝ)) ∧
    -- PSU(2) across T⁴, S² × S², ℂℙ²
    (thooftChernWeilIntegral 2 t4UnitFluxTensor = -(1 / 2 : ℝ) ∧
      psunInstantonIntegralEuclid (psunS2xS2Conn 2 1 1) = -(1 / 2 : ℝ) ∧
      psunInstantonIntegralEuclid (psunCP2Conn 2 1) = -(1 / 4 : ℝ)) ∧
    -- PSU(3) across T⁴, S² × S², ℂℙ²
    (thooftChernWeilIntegral 3 t4UnitFluxTensor = -(2 / 3 : ℝ) ∧
      psunInstantonIntegralEuclid (psunS2xS2Conn 3 1 1) = -(2 / 3 : ℝ) ∧
      psunInstantonIntegralEuclid (psunCP2Conn 3 1) = -(1 / 3 : ℝ)) ∧
    -- PSU(4) across T⁴, S² × S², ℂℙ²
    (thooftChernWeilIntegral 4 t4UnitFluxTensor = -(3 / 4 : ℝ) ∧
      psunInstantonIntegralEuclid (psunS2xS2Conn 4 1 1) = -(3 / 4 : ℝ) ∧
      psunInstantonIntegralEuclid (psunCP2Conn 4 1) = -(3 / 8 : ℝ)) ∧
    -- PSU(5) across T⁴, S² × S², ℂℙ²
    (thooftChernWeilIntegral 5 t4UnitFluxTensor = -(4 / 5 : ℝ) ∧
      psunInstantonIntegralEuclid (psunS2xS2Conn 5 1 1) = -(4 / 5 : ℝ) ∧
      psunInstantonIntegralEuclid (psunCP2Conn 5 1) = -(2 / 5 : ℝ)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact pson_torus_concrete_benchmarks.1
  · rw [(so3S2xS2_instanton_integral 1 1).1]; norm_num
  · rw [(so3CP2_instanton_integral 1).1]; norm_num
  · exact pson_torus_concrete_benchmarks.2.1
  · rw [(soHighS2xS2_instanton_integral (by omega : 5 ≤ 5) 1 1).1]; norm_num
  · rw [(soHighCP2_instanton_integral (by omega : 5 ≤ 5) 1).1]; norm_num
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(psunS2xS2_instanton_integral (by omega : 2 ≤ 2) 1 1).1]; norm_num
  · rw [(psunCP2_instanton_integral (by omega : 2 ≤ 2) 1).1]; norm_num
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(psunS2xS2_instanton_integral (by omega : 2 ≤ 3) 1 1).1]; norm_num
  · rw [(psunCP2_instanton_integral (by omega : 2 ≤ 3) 1).1]; norm_num
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(psunS2xS2_instanton_integral (by omega : 2 ≤ 4) 1 1).1]; norm_num
  · rw [(psunCP2_instanton_integral (by omega : 2 ≤ 4) 1).1]; norm_num
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(psunS2xS2_instanton_integral (by omega : 2 ≤ 5) 1 1).1]; norm_num
  · rw [(psunCP2_instanton_integral (by omega : 2 ≤ 5) 1).1]; norm_num

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
