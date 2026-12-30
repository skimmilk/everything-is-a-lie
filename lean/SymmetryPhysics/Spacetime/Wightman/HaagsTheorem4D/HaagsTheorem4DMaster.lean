/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.HaagNPointEquality
import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.JostSchroerFreeField

/-!
# 4D Haag's Theorem and Jost–Schroer Free-Field Characterization (Master Module)

Single entry point combining all stages of the 4D Haag's Theorem and Jost–Schroer free-field
characterization (`m > 0`) on top of `StandardWightmanField4D`, `SchwartzKernel`,
`BargmannHallWightmanN` / `GeneralDynamicalCPT`, `StandardReehSchlieder`, and `BosonicFockHilbert`:

1. **Part 1 — Vacuum Coincidence & Equal-Time `n`-Point Equality (`HaagVacuumCoincidence`):**
   Given a 4D scalar `StandardWightmanField4D` field `F₁` admitting a sharp-time (`t = 0`) field
   `E₁ : EqualTimeScalarField4D F₁` and an equal-time unitary equivalence
   `eqv : EqualTimeUnitaryEquiv E₁ (freeScalarEqualTimeField hm)` (`m > 0`), the vacuum of `F₁`
   must map to the free Fock vacuum up to a unit complex phase (`∃ c : ℂ, ‖c‖ = 1 ∧ V F₁.Ω =
   c • bosonicFockVac m`), and all `n`-point equal-time Wightman functionals coincide for every
   `n : ℕ`.
2. **Part 2 — Hall–Wightman Continuation to All of Minkowski Space for `n = 1, 2, 3, 4`
   (`HaagOrbitGeometry`, `HaagNPointEquality`):**
   Using Lorentz covariance of both theories and Bargmann–Hall–Wightman analytic continuation
   (with zero locality hypothesis), equal-time coincidence extends to full Minkowski
   `wightmanDiffDist` and `wightmanDist` equality on all of `SchwartzConfig n` for `n = 1, 2, 3, 4`
   (`k = n - 1 ≤ 3`). This pure Lorentz-orbit argument covers `n ≤ 4` because `n - 1` spacelike
   difference vectors in general position lie in a common spacelike hyperplane iff `n - 1 ≤ 3`
   (witnessed explicitly at `n = 5` by `exists_jost_four_not_coplanar`).
3. **Part 3 — 4D Jost–Schroer Free-Field Characterization (`JostSchroerKG`,
   `JostSchroerOneParticle`, `JostSchroerCommutator`, `JostSchroerFreeField`):**
   Adding Hermitian locality (`F₁.fieldAdj 0 = F₁.field 0`, `PureStarOpSpacelikeComm`) and
   translation-invariant vacuum uniqueness (`HasUniqueTranslationVacuum F₁`), equality of the
   2-point distribution with the 4D free massive Klein–Gordon 2-point distribution (`m > 0`)
   forces all three hallmarks of a free scalar field:
   - the Klein–Gordon PDE `(□ + m²) φ₁(f) = 0` on all of `F₁.domain`,
   - the exact free `c`-number commutator `[φ₁(f), φ₁(g)] = (W₂(f, g) - W₂(g, f)) • id` on all of
     `F₁.domain`, and
   - exact equality of ALL `n`-point Minkowski Wightman distributions
     `wightmanDist F₁ (fun _ : Fin n => false) (fun _ => 0) =`
     `  wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0)`
     for every `n : ℕ` (including all `n ≥ 5`, via the exact Wick contraction recursion).
4. **Non-Vacuous Concrete Witness (`haags_theorem_4d_freeScalar_witness`):**
   Instantiates every hypothesis of `haags_theorem_4d_master` on `freeScalarStandardWightmanField hm`
   (`m > 0`) together with a strict non-vanishing 2-point witness.

## Explicit Hypotheses and Scope Notes
- **Sharp-time (`t = 0`) existence assumption:** The existence of sharp-time spatial fields
  `EqualTimeScalarField4D` is an explicit assumption that can fail for interacting 4D fields; the
  free massive scalar witness `freeScalarEqualTimeField hm` demonstrates only satisfiability.
- **Spatial-translation intertwining:** `EqualTimeUnitaryEquiv` takes unitary intertwining of the
  3D Euclidean (`SO(3) ⋉ ℝ³`) unitaries—in particular spatial translations—as a direct hypothesis
  rather than deriving it from irreducibility of canonical `(φ, π)` pairs at `t = 0`. Once spatial
  translations are intertwined, vacuum coincidence `V F₁.Ω = c • F₂.Ω` requires only uniqueness of
  the `ℝ³`-translation-invariant vacuum of `F₂` up to scale.
- **Physical scope:** Haag's theorem excludes the interaction picture in infinite volume (no
  Poincaré-covariant local theory with a sharp-time field unitarily equivalent at `t = 0` to a
  free massive scalar field can have non-free Wightman functions). It does NOT show that no
  interacting 4D relativistic quantum field theory exists.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-- **4D Haag's Theorem (Parts 1 & 2 — Vacuum Coincidence and Full Minkowski `n ≤ 4` Equality
from Lorentz Covariance Alone):**
For any 4D scalar `StandardWightmanField4D` theory `F₁` admitting a sharp-time (`t = 0`) field
`E₁ : EqualTimeScalarField4D F₁` that is unitarily equivalent at `t = 0` (with explicit `E(3)`
intertwining) to the 4D free massive Klein–Gordon field `freeScalarEqualTimeField hm` (`m > 0`),
with zero locality hypothesis on `F₁`:
1. The vacuum of `F₁` maps to the free Fock vacuum up to a unit complex phase;
2. All `n`-point equal-time Wightman functionals coincide for every `n : ℕ`;
3. All full Minkowski `(k + 1)`-point Wightman distributions and `k`-variable difference
   distributions coincide for `k ≤ 3` (i.e., `n = 1, 2, 3, 4`);
4. At `n = 5` (`m = 4`), four real Jost difference vectors need not lie in any common spacelike
   hyperplane (`exists_jost_four_not_coplanar`). -/
theorem haags_theorem_4d_lorentz_n_le_4 {m : ℝ} (hm : 0 < m) {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {E₁ : EqualTimeScalarField4D F₁}
    (eqv : EqualTimeUnitaryEquiv E₁ (freeScalarEqualTimeField hm)) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ eqv.V F₁.Ω = c • bosonicFockVac m) ∧
    (∀ (n : ℕ) (f : Fin n → TestFn3D),
      equalTimeWightman E₁ n f = equalTimeWightman (freeScalarEqualTimeField hm) n f) ∧
    (∀ (k : ℕ), k ≤ 3 →
      wightmanDiffDist F₁ (fun _ : Fin (k + 1) => false) (fun _ => 0) =
        wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ : Fin (k + 1) => false) (fun _ => 0) ∧
      wightmanDist F₁ (fun _ : Fin (k + 1) => false) (fun _ => 0) =
        wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin (k + 1) => false) (fun _ => 0)) ∧
    (∃ ξ : Fin 4 → Momentum, IsJostPoint 4 ξ ∧ ¬ ∃ A : SL2C, ∀ k : Fin 4, sl2Act A (ξ k) 0 = 0) :=
  ⟨haag_vacuum_coincidence (freeScalar_unique_spatial_translation_vacuum hm) eqv,
   fun n f => haag_equalTime_wightman_eq (freeScalar_unique_spatial_translation_vacuum hm) eqv n f,
   fun k hk =>
     ⟨haag_wightmanDiffDist_eq_of_le_three hk
        (fun f => haag_equalTime_wightman_eq (freeScalar_unique_spatial_translation_vacuum hm) eqv (k + 1) f),
      haag_freeScalar_wightmanDist_eq_le_four hm eqv hk⟩,
   exists_jost_four_not_coplanar⟩

/-- **4D Haag's Theorem & Jost–Schroer Master Theorem (`m > 0`):**
Suppose `F₁ : StandardWightmanField4D scalarSpinorRep H₁` is a local Hermitian 4D scalar Wightman
field theory (`F₁.fieldAdj 0 = F₁.field 0`, `PureStarOpSpacelikeComm`) with unique
translation-invariant vacuum (`HasUniqueTranslationVacuum F₁`), admitting a sharp-time (`t = 0`)
spatial field `E₁ : EqualTimeScalarField4D F₁` that is unitarily equivalent at `t = 0` (with
explicit `E(3)` intertwining) to the 4D free massive Klein–Gordon field
`freeScalarEqualTimeField hm` (`m > 0`). Then:
1. **Vacuum Coincidence:** `∃ c : ℂ, ‖c‖ = 1 ∧ eqv.V F₁.Ω = c • bosonicFockVac m`;
2. **All-`n` Equal-Time Coincidence:**
   `∀ n f, equalTimeWightman E₁ n f = equalTimeWightman (freeScalarEqualTimeField hm) n f`;
3. **Klein–Gordon PDE on `F₁.domain`:**
   `∀ f : TestFn4D, F₁.field 0 (kgSchwartz m f) = 0`;
4. **Exact Free `c`-Number Commutator on `F₁.domain`:**
   `∀ f g u, F₁.field 0 f (F₁.field 0 g u) - F₁.field 0 g (F₁.field 0 f u) = freeScalarCommConst hm f g • u`;
5. **Exact All-`n` Minkowski Wightman Distribution Equality (Including All `n ≥ 5`):**
   `∀ n : ℕ, wightmanDist F₁ (fun _ : Fin n => false) (fun _ => 0) =`
   `  wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0)`.

Note that `HasUniqueTranslationVacuum F₁` is automatic from `HasUniqueSpatialTranslationVacuum F₁`
(`hasUniqueTranslationVacuum_of_spatial`), and that sharp-time existence `EqualTimeScalarField4D`
is an explicit assumption restricting this no-go theorem to the infinite-volume interaction picture
rather than ruling out interacting 4D QFTs in general. -/
theorem haags_theorem_4d_master {m : ℝ} (hm : 0 < m) {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {E₁ : EqualTimeScalarField4D F₁}
    (eqv : EqualTimeUnitaryEquiv E₁ (freeScalarEqualTimeField hm))
    (hHerm : ∀ f : TestFn4D, F₁.fieldAdj 0 f = F₁.field 0 f)
    (hloc : PureStarOpSpacelikeComm F₁.toPureWightmanField4D)
    (huniq : HasUniqueTranslationVacuum F₁) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ eqv.V F₁.Ω = c • bosonicFockVac m) ∧
    (∀ (n : ℕ) (f : Fin n → TestFn3D),
      equalTimeWightman E₁ n f = equalTimeWightman (freeScalarEqualTimeField hm) n f) ∧
    (∀ f : TestFn4D, F₁.field 0 (kgSchwartz m f) = 0) ∧
    (∀ (f g : TestFn4D) (u : F₁.domain),
      F₁.field 0 f (F₁.field 0 g u) - F₁.field 0 g (F₁.field 0 f u) = freeScalarCommConst hm f g • u) ∧
    (∀ n : ℕ,
      wightmanDist F₁ (fun _ : Fin n => false) (fun _ => 0) =
        wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0)) := by
  have hW2 : wightmanDist F₁ (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0) :=
    haag_freeScalar_wightmanDist_eq_le_four hm eqv (k := 1) (by decide)
  obtain ⟨hKG, hComm, hAllN⟩ := jost_schroer_master_4d hm hHerm hloc hW2 huniq
  exact ⟨haag_vacuum_coincidence (freeScalar_unique_spatial_translation_vacuum hm) eqv,
    fun n f => haag_equalTime_wightman_eq (freeScalar_unique_spatial_translation_vacuum hm) eqv n f,
    hKG, hComm, hAllN⟩

/-- **Non-Vacuous Concrete Sanity Witness (`m > 0`):**
Instantiates every hypothesis of `haags_theorem_4d_master` on the 4D free massive Klein–Gordon
field `freeScalarStandardWightmanField hm` (`m > 0`) and confirms strict non-triviality of its
2-point Wightman distribution and equal-time 2-point function. -/
theorem haags_theorem_4d_freeScalar_witness {m : ℝ} (hm : 0 < m) :
    let F := freeScalarStandardWightmanField hm
    let E := freeScalarEqualTimeField hm
    let eqv := EqualTimeUnitaryEquiv.refl E
    (∃ c : ℂ, ‖c‖ = 1 ∧ eqv.V F.Ω = c • bosonicFockVac m) ∧
    (∀ f : TestFn4D, F.field 0 (kgSchwartz m f) = 0) ∧
    (∀ (f g : TestFn4D) (u : F.domain),
      F.field 0 f (F.field 0 g u) - F.field 0 g (F.field 0 f u) = freeScalarCommConst hm f g • u) ∧
    (∀ n : ℕ,
      wightmanDist F (fun _ : Fin n => false) (fun _ => 0) =
        wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0)) ∧
    (∃ Φ : SchwartzConfig 2, wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) Φ ≠ 0) ∧
    (∃ f : TestFn3D, equalTimeWightman E 2 ![conjTestFn3D f, f] ≠ 0) := by
  let F := freeScalarStandardWightmanField hm
  let E := freeScalarEqualTimeField hm
  let eqv := EqualTimeUnitaryEquiv.refl E
  have hM := haags_theorem_4d_master hm eqv (fun _ => rfl)
    (freeScalarPureWightmanField_star_comm hm)
    (hasUniqueTranslationVacuum_of_spatial (freeScalar_unique_spatial_translation_vacuum hm))
  have hW2_ne : ∃ Φ : SchwartzConfig 2, wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) Φ ≠ 0 := by
    refine ⟨prodSchwartz ![conjTestFn gaussChi0, gaussChi0], ?_⟩
    rw [freeScalar_twoPoint_eq hm (conjTestFn gaussChi0) gaussChi0,
      show conjTestFn (conjTestFn gaussChi0) = gaussChi0 by ext x; simp [conjTestFn_apply]]
    intro h0
    have hint : Integrable (fun q : Fin 3 → ℝ =>
        star (fourierOnShell hm gaussChi0 q) * fourierOnShell hm gaussChi0 q) (onShellMeasure m) :=
      (memLp_fourierOnShell_schwartz hm gaussChi0).star.integrable_mul
        (memLp_fourierOnShell_schwartz hm gaussChi0)
    have hre0 : ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm gaussChi0 q‖ ^ 2 ∂(onShellMeasure m) = 0 := by
      have hre := congr_arg Complex.re h0
      rw [Complex.zero_re] at hre
      unfold freeScalarW2 at hre
      rw [← RCLike.re_eq_complex_re, ← integral_re hint] at hre
      refine (integral_congr_ae (ae_of_all _ fun q => ?_)).symm.trans hre
      simp [Complex.sq_norm, Complex.normSq_apply]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hint.re.congr (ae_of_all _ fun q => by simp [Complex.sq_norm, Complex.normSq_apply]))).mp hre0
    have hne : ∀ q : Fin 3 → ℝ, ‖fourierOnShell hm gaussChi0 q‖ ^ 2 ≠ 0 := fun q => by
      have hp : 0 < ‖fourierOnShell hm gaussChi0 q‖ := by
        unfold fourierOnShell; rw [← minkFourierPos_eq_fourier4D]
        exact norm_minkFourierPos_gaussChi0_pos (onShellFourMom hm q)
      exact pow_ne_zero 2 hp.ne'
    have huniv0 : onShellMeasure m Set.univ = 0 :=
      measure_mono_null (fun q _ => hne q) hae0
    have hball_pos : (0 : ENNReal) < onShellMeasure m (Metric.ball 0 1) := by
      rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
      rw [show Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ from
        Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne',
        Set.univ_inter]
      exact Metric.measure_ball_pos volume 0 one_pos
    exact hball_pos.ne' (le_antisymm (huniv0 ▸ measure_mono (Set.subset_univ _)) bot_le)
  exact ⟨hM.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2, hW2_ne, freeScalarEqualTimeField_nontrivial hm⟩

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
