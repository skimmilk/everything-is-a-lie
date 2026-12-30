/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicExhaustiveness
import SymmetryPhysics.Spacetime.Wigner.MasslessFullExhaustiveness
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11BargmannInduced

/-!
# Complete All-Four-Orbit Unconditional 4D Wigner Classification (`PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`)

Master entry module transitively importing the entire `TachyonicMackey` package together with
`MasslessFullExhaustiveness`, `HarishChandraBridgeMaster`, and `TachyonicSU11BargmannInduced`,
closing the final spacelike (`p² < 0`) orbit of 4D Wigner theory.

## Headline Results

1. **All-Four-Orbit Unconditional Hilbert-Space Classification
   (`WignerAllFourOrbitsConclusion`, `wigner_all_four_orbits_unconditional_hilbert_classification`):**
   For EVERY separable complex Hilbert space `H` and EVERY strongly continuous topologically
   irreducible unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`:
   - `U` admits a unique covariant momentum PVM `P = snagCovariantMomentumPVM U hU_trans`;
   - `P` concentrates on a unique canonical `SL(2, ℂ)` orbit `momentumOrbit p₀` (`orbitRep p₀ = p₀`);
   - `P` concentrates on a unique `WignerOrbitType` regime `t` carrying its complete classification:
     - `futureMassive` / `pastMassive`: unique `(m > 0, j : ℕ)` (`wignerMassiveL2Rep` / `Neg`);
     - `futureMassless` / `pastMassless`: disjoint union of unique helicity `k : ℤ`
       (`wignerMasslessL2Rep` / `Neg`) or unique continuous-spin `(ρ > 0, ε : Fin 2)`
       (`wignerContinuousSpinL2Rep` / `Neg`);
     - `zero`: trivial translations, irreducible strongly continuous `SL(2, ℂ)` factorization `ρ`,
       unique `F : SL2CUnitaryFamily`, and exact `↔` global unitary equivalence (`F₁ = F₂`);
     - `tachyonic`: unique `μ > 0` single-orbit concentration (`T_μ`), global `PoincareCover`
       unitary equivalence to `wignerTachyonicInducedRep μ hμ ρ hρ_cont` for a strongly continuous
       irreducible `SU(1, 1)` representation `ρ`, unique `F : BargmannFamily`, and exact `↔`
       global unitary equivalence (`μ₁ = μ₂ ∧ F₁ = F₂`).
2. **Complete Surjectivity / Realization Across All Four Orbits
   (`wigner_all_four_orbits_realization`):** Concrete irreducible Hilbert-space realizations for
   every parameter in every regime (`futureMassive`, `pastMassive`, `futureMassless`,
   `pastMassless`, `zero`, and `tachyonic`).
3. **Concrete Non-Vacuous Witnesses:** Instantiates `wigner_all_four_orbits_unconditional_hilbert_classification`,
   topological irreducibility, and pairwise global `PoincareCover` inequivalence on concrete
   tachyonic Bargmann-induced representations across all families.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: All-Four-Orbit Unconditional 4D Wigner Classification Master Theorem -/

/-- Complete regime-specific classification conclusion across ALL FOUR momentum orbits
(`p² > 0`, `p² = 0`, `p = 0`, `p² < 0`; all six `WignerOrbitType` regimes). -/
def WignerAllFourOrbitsConclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    WignerOrbitType → Prop
  | .futureMassive => WignerCausalConeConclusion U hU_trans .futureMassive
  | .pastMassive => WignerCausalConeConclusion U hU_trans .pastMassive
  | .futureMassless => WignerCausalConeConclusion U hU_trans .futureMassless
  | .pastMassless => WignerCausalConeConclusion U hU_trans .pastMassless
  | .zero =>
      (∀ a : Momentum, U (poincareTrans a) = 1) ∧
      ∃ (ρ : SL2C →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ ψ : H, Continuous fun A : SL2C => ρ A ψ)
        (hρ_irr : IsUnitaryIrreducible ρ),
        (∀ g : PoincareCover, U g = ρ g.rot) ∧
        (∀ j : ℕ, FiniteDimensional ℂ (sl2cHighestWeightSubspace ρ hρ_cont j) ∧
          Module.finrank ℂ (sl2cHighestWeightSubspace ρ hρ_cont j) ≤ 1) ∧
        (∀ j : ℕ, FiniteDimensional ℂ (sl2cIsotypicSubspace ρ hρ_cont j) ∧
          Module.finrank ℂ (sl2cIsotypicSubspace ρ hρ_cont j) ≤ j + 1) ∧
        (∃! F : SL2CUnitaryFamily,
          Nonempty (SL2CGKUnitaryEquiv (sl2cIrredToGKModule ρ hρ_cont hρ_irr) (sl2cGKModel F))) ∧
        (∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
          {U' : PoincareCover →* (H' →ₗᵢ[ℂ] H')}
          (ρ' : SL2C →* (H' →ₗᵢ[ℂ] H')) (hρ'_cont : ∀ ψ : H', Continuous fun A : SL2C => ρ' A ψ)
          (hρ'_irr : IsUnitaryIrreducible ρ') (_hfac' : ∀ g : PoincareCover, U' g = ρ' g.rot)
          {F₁ F₂ : SL2CUnitaryFamily},
          SL2CGKUnitaryEquiv (sl2cIrredToGKModule ρ hρ_cont hρ_irr) (sl2cGKModel F₁) →
          SL2CGKUnitaryEquiv (sl2cIrredToGKModule ρ' hρ'_cont hρ'_irr) (sl2cGKModel F₂) →
          ((∃ V : H ≃ₗᵢ[ℂ] H', ∀ (g : PoincareCover) (x : H), V (U g x) = U' g (V x)) ↔ F₁ = F₂))
  | .tachyonic =>
      ∃ (μ : ℝ) (hμ : 0 < μ),
        (∀ μ' > 0, (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (tachyonicRep μ')) = 1 → μ' = μ) ∧
        (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (tachyonicRep μ)) = 1 ∧
        ∃ (d : ℕ∞) (_ : d ≠ 0) (ρ : SU11 →* (FiberHilb d →ₗᵢ[ℂ] FiberHilb d))
          (hρ_cont : ∀ v : FiberHilb d, Continuous fun h : SU11 => ρ h v)
          (hρ_irr : IsUnitaryIrreducible ρ),
          Nonempty (PoincareUnitaryEquiv U (wignerTachyonicInducedRep μ hμ ρ hρ_cont)) ∧
          (∃! F : BargmannFamily,
            Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule ρ hρ_cont hρ_irr) (bargmannModel F))) ∧
          (∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
            {U' : PoincareCover →* (H' →ₗᵢ[ℂ] H')}
            {μ' : ℝ} (hμ' : 0 < μ')
            {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
            (ρ' : SU11 →* (E' →ₗᵢ[ℂ] E')) (hρ'_cont : ∀ v : E', Continuous fun h : SU11 => ρ' h v)
            (hρ'_irr : IsUnitaryIrreducible ρ')
            (_heq' : PoincareUnitaryEquiv U' (wignerTachyonicInducedRep μ' hμ' ρ' hρ'_cont))
            {F₁ F₂ : BargmannFamily},
            SU11GKUnitaryEquiv (su11IrredToGKModule ρ hρ_cont hρ_irr) (bargmannModel F₁) →
            SU11GKUnitaryEquiv (su11IrredToGKModule ρ' hρ'_cont hρ'_irr) (bargmannModel F₂) →
            (Nonempty (PoincareUnitaryEquiv U U') ↔ μ = μ' ∧ F₁ = F₂))

/-- **Complete All-Four-Orbit Unconditional 4D Wigner Classification Master Theorem:**
For ANY separable complex Hilbert space `H` and ANY topologically irreducible strongly continuous
unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`:
1. `U` admits a unique covariant momentum PVM `P = snagCovariantMomentumPVM U hU_trans`;
2. `P` concentrates on a unique canonical `SL(2, ℂ)` orbit `momentumOrbit p₀` (`orbitRep p₀ = p₀`);
3. `P` concentrates on a unique `WignerOrbitType` regime `t` carrying the complete unconditional
   Hilbert-space classification `WignerAllFourOrbitsConclusion U hU_trans t` across all four
   momentum orbits (`p² > 0`, `p² = 0`, `p = 0`, `p² < 0`). -/
theorem wigner_all_four_orbits_unconditional_hilbert_classification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ) :
    let P := snagCovariantMomentumPVM U hU_trans
    (∀ P' : CovariantMomentumPVM U, ∀ {s : Set Momentum}, MeasurableSet s → P'.E s = P.E s) ∧
    (∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
    (∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧
      (∀ t' : WignerOrbitType, t' ≠ t → P.E (wignerRegime t') = 0) ∧
      WignerAllFourOrbitsConclusion U hU_trans t) := by
  obtain ⟨huniqP, horb, t, ⟨ht1, ht0, hconcl⟩, ht_uniq⟩ :=
    wigner_causal_cone_full_exhaustiveness hirr hU_trans hU_rot
  refine ⟨huniqP, horb, t, ⟨ht1, ht0, ?_⟩, fun t' ⟨ht'1, ht'0, _⟩ => ht_uniq t' ⟨ht'1, ht'0, ?_⟩⟩
  · cases t with
    | futureMassive => exact hconcl
    | pastMassive => exact hconcl
    | futureMassless => exact hconcl
    | pastMassless => exact hconcl
    | zero => exact wigner_zero_orbit_unconditional_hilbert_classification hirr hU_trans hU_rot ht1
    | tachyonic => exact wigner_tachyonic_full_exhaustiveness hirr hU_trans hU_rot ht1
  · by_cases heq : t' = t
    · subst heq; exact hconcl
    · exfalso
      have h01 : (snagCovariantMomentumPVM U hU_trans).E (wignerRegime t') = 0 := ht0 t' heq
      rw [ht'1] at h01
      have : Nontrivial H := hirr.1
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      exact hv (by simpa using congr_arg (fun L : H →L[ℂ] H => L v) h01)

/-! ### Section 2: Complete Realization / Surjectivity Across All Four Orbits -/

/-- **All-Four-Orbit Realization Bundle:** Every classifying invariant across all six 4D Wigner
regimes is realized by a concrete topologically irreducible strongly continuous unitary
representation of `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`. -/
theorem wigner_all_four_orbits_realization :
    (∀ (m : ℝ) (hm : 0 < m) (j : ℕ),
      IsTopologicallyIrreducible (wignerMassiveL2Rep hm j) ∧
      IsTopologicallyIrreducible (wignerMassiveNegL2Rep hm j)) ∧
    (∀ k : ℤ,
      IsTopologicallyIrreducible (wignerMasslessL2Rep k) ∧
      IsTopologicallyIrreducible (wignerMasslessNegL2Rep k)) ∧
    (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2,
      IsTopologicallyIrreducible (wignerContinuousSpinL2Rep ρ ε) ∧
      IsTopologicallyIrreducible (wignerContinuousSpinNegL2Rep ρ ε)) ∧
    (∀ F : SL2CUnitaryFamily,
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (_ : IsTopologicallyIrreducible U)
        (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
        (ρ : SL2C →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ ψ : H, Continuous fun A : SL2C => ρ A ψ)
        (hρ_irr : IsUnitaryIrreducible ρ),
        (∀ g : PoincareCover, U g = ρ g.rot) ∧
        (snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1 ∧
        Nonempty (SL2CGKUnitaryEquiv (sl2cIrredToGKModule ρ hρ_cont hρ_irr) (sl2cGKModel F))) ∧
    (∀ (μ : ℝ) (hμ : 0 < μ) (F : BargmannFamily),
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E) (_ : SeparableSpace E)
        (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
        (hρ_irr : IsUnitaryIrreducible ρ),
        SeparableSpace (TachyonicInducedL2 μ E) ∧
        IsTopologicallyIrreducible (wignerTachyonicInducedRep μ hμ ρ hρ_cont) ∧
        (∀ ψ : TachyonicInducedL2 μ E, Continuous fun g : PoincareCover => wignerTachyonicInducedRep μ hμ ρ hρ_cont g ψ) ∧
        (snagCovariantMomentumPVM (wignerTachyonicInducedRep μ hμ ρ hρ_cont)
          (fun ψ => (wignerTachyonicInducedRep_strongly_continuous μ hμ ρ hρ_cont ψ).comp continuous_poincareTrans)).E
            (momentumOrbit (tachyonicRep μ)) = 1 ∧
        Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule ρ hρ_cont hρ_irr) (bargmannModel F))) :=
  ⟨fun _ hm j => ⟨wignerMassiveL2_isTopologicallyIrreducible hm j, wignerMassiveNegL2_isTopologicallyIrreducible hm j⟩,
   fun k => ⟨wignerMasslessL2_isTopologicallyIrreducible k, wignerMasslessNegL2_isTopologicallyIrreducible k⟩,
   fun _ hρ ε => ⟨wignerContinuousSpinL2_isTopologicallyIrreducible hρ ε, wignerContinuousSpinNegL2_isTopologicallyIrreducible hρ ε⟩,
   wigner_zero_orbit_realization,
   fun _ hμ F => wigner_tachyonic_orbit_realization hμ F⟩

/-! ### Section 3: Concrete Non-Vacuous Witnesses Across Tachyonic Bargmann Families -/

/-- **Concrete Irreducibility Witness:** All seven Mackey-induced Bargmann tachyonic
representations of `PoincareCover` (`trivial`, `principalEven`, `principalOdd`, limits of discrete
series `D_{1/2}^±`, Bergman discrete series `D_{n/2}^±`, and complementary series `C_σ`) are
topologically irreducible on `PoincareCover`. -/
theorem wigner_tachyonic_bargmann_all_irreducible {μ : ℝ} (hμ : 0 < μ) :
    IsTopologicallyIrreducible (H := TachyonicInducedL2 μ ℂ) (wignerTachyonicTrivialInduced μ hμ) ∧
    (∀ s : ℝ, IsTopologicallyIrreducible (H := TachyonicInducedL2 μ SU11CircleL2)
      (wignerTachyonicPrincipalInduced μ hμ s false)) ∧
    (∀ s : ℝ, s ≠ 0 → IsTopologicallyIrreducible (H := TachyonicInducedL2 μ SU11CircleL2)
      (wignerTachyonicPrincipalInduced μ hμ s true)) ∧
    IsTopologicallyIrreducible (H := TachyonicInducedL2 μ SU11HardyPos)
      (wignerTachyonicLimitDiscretePosInduced μ hμ) ∧
    IsTopologicallyIrreducible (H := TachyonicInducedL2 μ SU11HardyNeg)
      (wignerTachyonicLimitDiscreteNegInduced μ hμ) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      IsTopologicallyIrreducible (H := TachyonicInducedL2 μ (SU11BergmanSpace n))
        (wignerTachyonicDiscretePosInduced μ hμ n hn)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      IsTopologicallyIrreducible (H := TachyonicInducedL2 μ (SU11BergmanSpace n))
        (wignerTachyonicDiscreteNegInduced μ hμ n hn)) ∧
    (∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2),
      IsTopologicallyIrreducible (H := TachyonicInducedL2 μ SU11ComplementaryHilb)
        (wignerTachyonicComplementaryInduced μ hμ σ hσ0 hσ1)) :=
  ⟨wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ su11TrivialRep_isIrreducible,
   fun s => wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ (su11PrincipalRep_even_isIrreducible s),
   fun _ hs => wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ (su11PrincipalRep_odd_isIrreducible hs),
   wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ su11LimitDiscretePosRep_isIrreducible,
   wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ su11LimitDiscreteNegRep_isIrreducible,
   fun n hn => wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ (su11DiscretePosRep_isIrreducible n hn),
   fun n hn => wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ (su11DiscreteNegRep_isIrreducible n hn),
   fun _ hσ0 hσ1 => wignerTachyonicInducedRep_isTopologicallyIrreducible hμ _ _ (su11ComplementaryRep_isIrreducible hσ0 hσ1)⟩

/-- **Concrete Non-Vacuity & Pairwise Inequivalence Witness:** Instantiates
`wigner_all_four_orbits_unconditional_hilbert_classification` directly on concrete tachyonic
representations (`wignerTachyonicTrivialInduced` and `wignerTachyonicPrincipalInduced 0 false`)
and proves they are globally unitarily inequivalent on `PoincareCover`, and that distinct masses
`μ₁ ≠ μ₂` also yield inequivalent representations. -/
theorem wigner_all_four_orbits_nonvacuous_witnesses :
    (let U := wignerTachyonicTrivialInduced 1 zero_lt_one
     let hU_trans : ∀ ψ, Continuous fun a : Momentum => U (poincareTrans a) ψ :=
       fun ψ => (wignerTachyonicTrivialInduced_strongly_continuous 1 zero_lt_one ψ).comp continuous_poincareTrans
     WignerAllFourOrbitsConclusion U hU_trans .tachyonic) ∧
    (let U := wignerTachyonicPrincipalInduced 1 zero_lt_one 0 false
     let hU_trans : ∀ ψ, Continuous fun a : Momentum => U (poincareTrans a) ψ :=
       fun ψ => (wignerTachyonicPrincipalInduced_strongly_continuous 1 zero_lt_one 0 false ψ).comp continuous_poincareTrans
     WignerAllFourOrbitsConclusion U hU_trans .tachyonic) ∧
    IsEmpty (PoincareUnitaryEquiv
      (wignerTachyonicTrivialInduced 1 zero_lt_one)
      (wignerTachyonicPrincipalInduced 1 zero_lt_one 0 false)) ∧
    IsEmpty (PoincareUnitaryEquiv
      (wignerTachyonicTrivialInduced 1 zero_lt_one)
      (wignerTachyonicTrivialInduced 2 two_pos)) := by
  have hirr_triv := (wigner_tachyonic_bargmann_all_irreducible zero_lt_one).1
  have hirr_prin := (wigner_tachyonic_bargmann_all_irreducible zero_lt_one).2.1 0
  have hsep_triv : SeparableSpace (TachyonicInducedL2 1 ℂ) := tachyonInducedL2_separable 1
  have hsep_prin : SeparableSpace (TachyonicInducedL2 1 SU11CircleL2) := by
    have : SeparableSpace SU11CircleL2 :=
      su11_irred_separable (su11PrincipalRep 0 false) (su11PrincipalRep_strongly_continuous 0 false)
        (su11PrincipalRep_even_isIrreducible 0)
    exact tachyonInducedL2_separable 1
  refine ⟨?_, ?_, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · exact wigner_tachyonic_full_exhaustiveness hirr_triv
      (fun ψ => (wignerTachyonicTrivialInduced_strongly_continuous 1 zero_lt_one ψ).comp continuous_poincareTrans)
      (fun ψ => (wignerTachyonicTrivialInduced_strongly_continuous 1 zero_lt_one ψ).comp continuous_poincareRot)
      (snag_wignerTachyonicInduced_regimeTachyonic 1 zero_lt_one _ _)
  · exact wigner_tachyonic_full_exhaustiveness hirr_prin
      (fun ψ => (wignerTachyonicPrincipalInduced_strongly_continuous 1 zero_lt_one 0 false ψ).comp continuous_poincareTrans)
      (fun ψ => (wignerTachyonicPrincipalInduced_strongly_continuous 1 zero_lt_one 0 false ψ).comp continuous_poincareRot)
      (snag_wignerTachyonicInduced_regimeTachyonic 1 zero_lt_one _ _)
  · obtain ⟨e₁⟩ := su11TrivialRep_realizes_trivial
    obtain ⟨e₂⟩ := su11PrincipalRep_even_realizes 0 le_rfl
    have h := (wignerTachyonicInducedRep_bargmann_equiv_iff zero_lt_one zero_lt_one
      su11TrivialRep su11TrivialRep_strongly_continuous su11TrivialRep_isIrreducible
      (su11PrincipalRep 0 false) (su11PrincipalRep_strongly_continuous 0 false)
      (su11PrincipalRep_even_isIrreducible 0) e₁ e₂).mp ⟨e⟩
    exact BargmannFamily.noConfusion h.2
  · obtain ⟨e₁⟩ := su11TrivialRep_realizes_trivial
    have h := (wignerTachyonicInducedRep_bargmann_equiv_iff zero_lt_one two_pos
      su11TrivialRep su11TrivialRep_strongly_continuous su11TrivialRep_isIrreducible
      su11TrivialRep su11TrivialRep_strongly_continuous su11TrivialRep_isIrreducible e₁ e₁).mp ⟨e⟩
    norm_num at h

end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
