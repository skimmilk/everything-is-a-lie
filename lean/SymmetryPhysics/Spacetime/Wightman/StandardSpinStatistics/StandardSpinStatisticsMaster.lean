/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics.VacuumOnlySharpnessWitness
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardReehSchliederMaster

/-!
# Unconditional Operator-Level 4D Spin–Statistics Master Module

Single entry module transitively importing the `StandardSpinStatistics` package:
- `StandardSpinStatisticsCore`: Unconditional operator-level 4D Spin–Statistics on `F.domain` for
  all `f : TestFn4D` (bosons, fermions, and general `(j₁, j₂)` spinors `generalSpinorRep n₁ n₂`)
  directly from standard textbook Streater–Wightman axioms (`StandardWightmanField4D`), together
  with the 1-dimensional Hilbert-space collapse corollary (`∀ v : H, v ∈ ℂ ∙ F.Ω`,
  `Module.rank ℂ H = 1`, `¬ (2 ≤ Module.rank ℂ H)`).
- `VacuumOnlySharpnessWitness`: Explicit 1-dimensional vacuum-only `StandardWightmanField4D`
  witness (`H = ℂ`, `Ω = 1`, `field = 0`, `fieldAdj = 0`) for any `ρ : SpinorRep d`, showing that
  the wrong-statistics hypotheses are consistent and the collapse conclusion is sharp.

This module instantiates the theorem on both 4D free massive Klein–Gordon and 4D free massive
Dirac (`m > 0`), proving that the wrong all-pair spacelike relation fails for each model, and
bundles everything into `standardWightman_spin_statistics_4d_master`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Concrete Instantiations on 4D Free Massive Klein–Gordon and Free Massive Dirac -/

/-- **Failure of Spacelike Anticommutativity for 4D Free Massive Klein–Gordon (`m > 0`):**
Proved directly from `standardWightman_spin_statistics_boson_collapse` and the infinite
dimensionality of `BosonicFockHilbert m`. -/
theorem freeScalarStandardWightmanField_not_star_anticomm {m : ℝ} (hm : 0 < m) :
    ¬ PureStarOpSpacelikeAnticomm (freeScalarStandardWightmanField hm).toPureWightmanField4D := by
  intro hanti
  have hcol := standardWightman_spin_statistics_boson_collapse isHolomorphicSpinorRep_scalar
    (freeScalarStandardWightmanField hm) ⟨0, rfl⟩ hanti
  exact bosonicFockHilbert_infiniteDimensional hm (Module.finite_of_rank_eq_one hcol.2.1)

/-- **Failure of Spacelike Commutativity for 4D Free Massive Dirac (`m > 0`):**
Proved directly from `standardWightman_spin_statistics_fermion_collapse` and the infinite
dimensionality of `FermionicFockHilbert m`. -/
theorem freeDiracStandardWightmanField_not_star_comm {m : ℝ} (hm : 0 < m) :
    ¬ PureStarOpSpacelikeComm (freeDiracStandardWightmanField hm).toPureWightmanField4D := by
  intro hcomm
  have hcol := standardWightman_spin_statistics_fermion_collapse isHolomorphicSpinorRep_dirac
    (freeDiracStandardWightmanField hm) ⟨0, rfl⟩ hcomm
  exact fermionicFockHilbert_infiniteDimensional hm (Module.finite_of_rank_eq_one hcol.2.1)

/-- **4D Free Massive Klein–Gordon Spin–Statistics Instantiation (`m > 0`):**
The free massive scalar `StandardWightmanField4D` acts on an infinite-dimensional Hilbert space,
has a strictly non-zero smeared field on the vacuum, satisfies all-pair spacelike commutativity,
and fails all-pair spacelike anticommutativity. -/
theorem freeScalar_standard_spin_statistics_instantiation {m : ℝ} (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (BosonicFockHilbert m) ∧
    PureStarOpSpacelikeComm (freeScalarStandardWightmanField hm).toPureWightmanField4D ∧
    (∃ f₀ : TestFn4D,
      0 < ‖((freeScalarStandardWightmanField hm).field 0 f₀
        ⟨(freeScalarStandardWightmanField hm).Ω, (freeScalarStandardWightmanField hm).Ω_mem_domain⟩ :
        BosonicFockHilbert m)‖) ∧
    ¬ PureStarOpSpacelikeAnticomm (freeScalarStandardWightmanField hm).toPureWightmanField4D :=
  ⟨bosonicFockHilbert_infiniteDimensional hm,
   freeScalarPureWightmanField_star_comm hm,
   Exists.elim
     (freeScalar_standard_reeh_schlieder_instantiation hm Metric.isOpen_ball
       ⟨0, Metric.mem_ball_self zero_lt_one⟩).2.2.2
     fun f₀ hf₀ => ⟨f₀, hf₀.2⟩,
   freeScalarStandardWightmanField_not_star_anticomm hm⟩

/-- **4D Free Massive Dirac Spin–Statistics Instantiation (`m > 0`):**
The free massive Dirac `StandardWightmanField4D` acts on an infinite-dimensional Hilbert space,
has a strictly non-zero smeared field on the vacuum, satisfies all-pair spacelike
anticommutativity, and fails all-pair spacelike commutativity. -/
theorem freeDirac_standard_spin_statistics_instantiation {m : ℝ} (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (FermionicFockHilbert m) ∧
    PureStarOpSpacelikeAnticomm (freeDiracStandardWightmanField hm).toPureWightmanField4D ∧
    (∃ f₀ : TestFn4D,
      0 < ‖((freeDiracStandardWightmanField hm).field 0 f₀
        ⟨(freeDiracStandardWightmanField hm).Ω, (freeDiracStandardWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖) ∧
    ¬ PureStarOpSpacelikeComm (freeDiracStandardWightmanField hm).toPureWightmanField4D :=
  ⟨fermionicFockHilbert_infiniteDimensional hm,
   freeDiracPureWightmanField_star_anticomm hm,
   Exists.elim
     (freeDirac_standard_reeh_schlieder_instantiation hm Metric.isOpen_ball
       ⟨0, Metric.mem_ball_self zero_lt_one⟩).2.2
     fun f₀ hf₀ => ⟨f₀, hf₀.2.1⟩,
   freeDiracStandardWightmanField_not_star_comm hm⟩

/-- Concrete bosonic (`scalarSpinorRep`) and fermionic (`diracSpinorRep4D`) 1D vacuum-only
sharpness witnesses demonstrating consistency of the wrong-statistics hypotheses and sharpness of
`field = 0 ∧ fieldAdj = 0 ∧ Module.rank ℂ H = 1`. -/
theorem standardWightman_spin_statistics_boson_fermion_sharpness :
    (∃ F : StandardWightmanField4D scalarSpinorRep ℂ,
      Even scalarSpinorRep.parity ∧
      PureStarOpSpacelikeAnticomm F.toPureWightmanField4D ∧
      (∀ (α : Fin 1) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      Module.rank ℂ ℂ = 1) ∧
    (∃ F : StandardWightmanField4D diracSpinorRep4D ℂ,
      Odd diracSpinorRep4D.parity ∧
      PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
      (∀ (α : Fin 4) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      Module.rank ℂ ℂ = 1) :=
  ⟨⟨vacuumOnlyStandardWightmanField scalarSpinorRep, ⟨0, rfl⟩,
    vacuumOnlyStandardWightmanField_anticomm scalarSpinorRep,
    fun _ _ => ⟨rfl, rfl⟩, Module.rank_self ℂ⟩,
   ⟨vacuumOnlyStandardWightmanField diracSpinorRep4D, ⟨0, rfl⟩,
    vacuumOnlyStandardWightmanField_comm diracSpinorRep4D,
    fun _ _ => ⟨rfl, rfl⟩, Module.rank_self ℂ⟩⟩

/-! ### Section 2: Master Theorem -/

universe u

/-- **Unconditional Operator-Level 4D Spin–Statistics Master Theorem (`StandardWightmanField4D`):**
Directly from the standard textbook Streater–Wightman axioms (`StandardWightmanField4D`, with zero
extra local-cyclicity, spectral-data, extended-tube, or 2-point locality axioms):
1. **Bosons (`Even ρ.parity`):** All-pair spacelike anticommutativity forces
   `F.field α f = 0 ∧ F.fieldAdj α f = 0` on `F.domain` for all `α` and all `f : TestFn4D`, and
   collapses `H` to `Submodule.span ℂ {F.Ω}` (`Module.rank ℂ H = 1`, `¬ (2 ≤ Module.rank ℂ H)`).
2. **Fermions (`Odd ρ.parity`):** All-pair spacelike commutativity forces
   `F.field α f = 0 ∧ F.fieldAdj α f = 0` on `F.domain` for all `α` and all `f : TestFn4D`, and
   collapses `H` to `Submodule.span ℂ {F.Ω}` (`Module.rank ℂ H = 1`, `¬ (2 ≤ Module.rank ℂ H)`).
3. **General `(j₁, j₂)` Spinors (`generalSpinorRep n₁ n₂`):** Unified operator-level vanishing and
   1D Hilbert-space collapse for all finite-dimensional spinor representations.
4. **4D Free Massive Klein–Gordon (`m > 0`):** Infinite-dimensional, non-zero, satisfies
   `PureStarOpSpacelikeComm`, and fails `PureStarOpSpacelikeAnticomm`.
5. **4D Free Massive Dirac (`m > 0`):** Infinite-dimensional, non-zero, satisfies
   `PureStarOpSpacelikeAnticomm`, and fails `PureStarOpSpacelikeComm`.
6. **1D Vacuum-Only Sharpness Witness:** Every holomorphic `ρ : SpinorRep d` admits a 1D
   `StandardWightmanField4D ρ ℂ` satisfying both `PureStarOpSpacelikeComm` and
   `PureStarOpSpacelikeAnticomm` with `field = 0`, `fieldAdj = 0`, and `Module.rank ℂ ℂ = 1`. -/
theorem standardWightman_spin_statistics_4d_master :
    (∀ {d : ℕ} {ρ : SpinorRep d}, IsHolomorphicSpinorRep ρ → ∀ {H : Type u}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : StandardWightmanField4D ρ H), Even ρ.parity →
      PureStarOpSpacelikeAnticomm F.toPureWightmanField4D →
      (∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
      Module.rank ℂ H = 1 ∧ ¬ (2 ≤ Module.rank ℂ H)) ∧
    (∀ {d : ℕ} {ρ : SpinorRep d}, IsHolomorphicSpinorRep ρ → ∀ {H : Type u}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : StandardWightmanField4D ρ H), Odd ρ.parity →
      PureStarOpSpacelikeComm F.toPureWightmanField4D →
      (∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
      Module.rank ℂ H = 1 ∧ ¬ (2 ≤ Module.rank ℂ H)) ∧
    (∀ {n₁ n₂ : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : StandardWightmanField4D (generalSpinorRep n₁ n₂) H),
      ((Even (n₁ + n₂) ∧ PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) ∨
       (Odd (n₁ + n₂) ∧ PureStarOpSpacelikeComm F.toPureWightmanField4D)) →
      (∀ (α : Fin (2 ^ n₁ * 2 ^ n₂)) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
      Module.rank ℂ H = 1 ∧ ¬ (2 ≤ Module.rank ℂ H)) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      ¬ FiniteDimensional ℂ (BosonicFockHilbert m) ∧
      PureStarOpSpacelikeComm (freeScalarStandardWightmanField hm).toPureWightmanField4D ∧
      (∃ f₀ : TestFn4D,
        0 < ‖((freeScalarStandardWightmanField hm).field 0 f₀
          ⟨(freeScalarStandardWightmanField hm).Ω, (freeScalarStandardWightmanField hm).Ω_mem_domain⟩ :
          BosonicFockHilbert m)‖) ∧
      ¬ PureStarOpSpacelikeAnticomm (freeScalarStandardWightmanField hm).toPureWightmanField4D) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      ¬ FiniteDimensional ℂ (FermionicFockHilbert m) ∧
      PureStarOpSpacelikeAnticomm (freeDiracStandardWightmanField hm).toPureWightmanField4D ∧
      (∃ f₀ : TestFn4D,
        0 < ‖((freeDiracStandardWightmanField hm).field 0 f₀
          ⟨(freeDiracStandardWightmanField hm).Ω, (freeDiracStandardWightmanField hm).Ω_mem_domain⟩ :
          FermionicFockHilbert m)‖) ∧
      ¬ PureStarOpSpacelikeComm (freeDiracStandardWightmanField hm).toPureWightmanField4D) ∧
    (∀ {d : ℕ} (ρ : SpinorRep d), IsHolomorphicSpinorRep ρ →
      ∃ F : StandardWightmanField4D ρ ℂ,
        PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
        PureStarOpSpacelikeAnticomm F.toPureWightmanField4D ∧
        (∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
        Module.rank ℂ ℂ = 1) :=
  ⟨fun hρ _ _ _ _ F he ha =>
    let hc := standardWightman_spin_statistics_boson_collapse hρ F he ha
    ⟨standardWightman_spin_statistics_boson hρ F he ha, hc.1, hc.2.1, hc.2.2.2⟩,
   fun hρ _ _ _ _ F ho hc =>
    let hcol := standardWightman_spin_statistics_fermion_collapse hρ F ho hc
    ⟨standardWightman_spin_statistics_fermion hρ F ho hc, hcol.1, hcol.2.1, hcol.2.2.2⟩,
   fun F hw =>
    let hcol := standardWightman_spin_statistics_general_collapse F hw
    ⟨standardWightman_spin_statistics_general F hw, hcol.1, hcol.2.1, hcol.2.2.2⟩,
   fun hm => freeScalar_standard_spin_statistics_instantiation hm,
   fun hm => freeDirac_standard_spin_statistics_instantiation hm,
   fun ρ hρ => standardWightman_spin_statistics_sharpness_witness ρ hρ⟩

end
end SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics
