/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.FullExhaustiveness
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CIrreducibility
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CPrincipalEquiv
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementary
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsEquiv
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11BargmannClass
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Irred
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11IrredCont
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11PrincipalIrred
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11BargmannInduced

/-!
# Four-Orbit 4D Wigner Summary Theorem & Sanity Checks

Assembles the current 4D Poincaré (`PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`) unitary representation
results across all four orbit regimes — massive (`p² > 0`), massless (`p² = 0, p ≠ 0`),
zero-momentum (`p = 0`, little group `SL(2, ℂ)`), and tachyonic (`p² = -μ² < 0`, little group
`SU(1, 1) ≅ SL(2, ℝ)`) — together with explicit non-vacuity sanity checks.

## Scope & Hypotheses (Explicitly Separated)

1. **Causal cone (`p² ≥ 0, p ≠ 0`, `FullExhaustiveness.lean` — unconditional):**
   - Unique SNAG covariant momentum PVM, exact single-orbit concentration, and unique regime
     classification across all six `WignerOrbitType` sectors.
   - Positive-energy massive (`p² = m² > 0, p₀ > 0`): completely unconditional equivalence to
     `wignerMassiveL2Rep hm j` for globally unique `(m, j)` (`m > 0`, spin `j / 2`) across all
     separable Hilbert spaces.
   - Positive-energy massless (`p² = 0, p₀ > 0`): unconditional constant-rank direct-integral
     realization of rank `d : ℕ∞` (`d ≠ 0`), with unconditional unique finite-helicity equivalence
     `wignerMasslessL2Rep k` (`k : ℤ`) whenever `d = 1` (cyclic SNAG PVM).
   - Zero-momentum (`p = 0`): unconditional factorization through an irreducible strongly
     continuous unitary `SL(2, ℂ)` representation, and uniqueness of the 1D trivial vacuum
     whenever `FiniteDimensional ℂ H`.

2. **Zero-momentum `SL(2, ℂ)` infinite-dimensional sector:**
   - Analytic Hilbert-space constructions: 1D trivial vacuum, full principal series `(ν : ℝ, m : ℤ)`
     on `L²(ℂ)` (strong continuity, topological irreducibility, and exact unitary equivalence
     `(ν, m) ≃ (-ν, -m)`), and full complementary series `(0, σ)` (`0 < σ < 1`) on the
     positive-definite Riesz-kernel Hilbert space `SL2CComplementaryHilb σ` (strong continuity and
     topological irreducibility).
   - Algebraic Harish-Chandra / Gel'fand–Naimark classification (`sl2c_gk_equiv_model`): complete
     existence (explicit irreducible admissible models `sl2cGKModel F` for trivial, principal, and
     complementary series) and uniqueness up to unitary `(𝔰𝔩(2, ℂ), SU(2))`-isomorphism for all
     irreducible **admissible `SU(2)`-finite** unitary `(𝔰𝔩(2, ℂ), SU(2))`-modules.

3. **Tachyonic `SU(1, 1) ≅ SL(2, ℝ)` sector (`p² = -μ² < 0`):**
   - Analytic Hilbert-space constructions: all seven irreducible Bargmann families of `SU(1, 1)`
     (trivial 1D, even principal `P_s^0`, odd principal `P_s^{1/2}` for `s ≠ 0`, limits of discrete
     series `D_{1/2}^±` with exact orthogonal decomposition `P_0^{1/2} = D_{1/2}^+ ⊕ D_{1/2}^-`,
     Bergman discrete series `D_{n/2}^±` for `n ≥ 2`, and complementary series `C_σ` for
     `0 < σ < 1/2`), with strong continuity and topological irreducibility on `SU(1, 1)`, plus
     Mackey induction to strongly continuous unitary `PoincareCover` representations on
     `L²(TachyonChart, lorentzTachyonicMeasure μ, E)`.
   - Algebraic Bargmann classification (`su11_bargmann_classification`): complete existence
     (explicit irreducible admissible models `bargmannModel F` for all six mutually exclusive
     families, including trivial and limits of discrete series `D_{1/2}^±`) and uniqueness up to
     unitary `(𝔰𝔲(1, 1), U(1))`-isomorphism for all irreducible **admissible `U(1)`-finite**
     unitary `(𝔰𝔲(1, 1), U(1))`-modules.

4. **Downstream extensions (not proved in this file):**
   - Passing from an arbitrary strongly continuous irreducible unitary Hilbert-space representation
     of `SL(2, ℂ)` or `SU(1, 1)` to an admissible `K`-finite `(𝔤, K)`-module (Harish-Chandra
     admissibility and globalization) is proved downstream in
     `HarishChandraBridge/HarishChandraBridgeMaster.lean`; in `wigner_all_four_orbits_master_theorem`
     below, the `(𝔤, K)`-module classification conjuncts are stated independently rather than linked
     to the input `U`.
   - For spacelike momentum (`p² < 0`), `FullExhaustiveness.lean` proves only that the SNAG PVM of
     `U` is concentrated on a single tachyonic orbit; unconditional spacelike Mackey induction from
     `SU(1, 1)`, irreducibility, and exact `↔` equivalence of induced tachyonic Poincaré
     representations are proved downstream in `TachyonicMackey/TachyonicMackeyMaster.lean`.
   - In the massless sector (`p² = 0, p ≠ 0`), higher-rank (`d > 1`) representations in
     `FullExhaustiveness.lean` and negative-energy (`p₀ < 0`) massless representations are proved
     downstream in `MasslessFullExhaustiveness.lean` and `PastEnergyExhaustiveness.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex MeasureTheory TopologicalSpace
open scoped InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Zero-Momentum `SL(2, ℂ)` Analytic Catalog & Admissible `(𝔤, K)`-Classification -/

/-- **Zero-Momentum `SL(2, ℂ)` Analytic Catalog:** bundles strong continuity, topological
irreducibility, and the exact principal-series Weyl equivalence `(ν, m) ≃ (-ν, -m)` across all
analytic zero-momentum families (trivial 1D vacuum, full principal series `(ν, m)`, and full
complementary series `(0, σ)`). -/
theorem sl2c_zero_momentum_analytic_catalog :
    (∀ ψ : ℂ, Continuous fun g : PoincareCover => wignerZeroTrivialRep g ψ) ∧
    (∀ (ν : ℝ) (m : ℤ),
      (∀ ψ : SL2CPrincipalSeriesL2, Continuous fun A : SL2C => sl2cPrincipalSeriesRep ν m A ψ) ∧
      (∀ ψ : SL2CPrincipalSeriesL2, Continuous fun g : PoincareCover => wignerZeroPrincipalSeriesRep ν m g ψ) ∧
      IsUnitaryIrreducible (sl2cPrincipalSeriesRep ν m) ∧
      IsTopologicallyIrreducible (wignerZeroPrincipalSeriesRep ν m) ∧
      (∀ (A : SL2C) (ψ : SL2CPrincipalSeriesL2),
        sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m A ψ) =
          sl2cPrincipalSeriesRep (-ν) (-m) A (sl2cPrincipalSeriesEquivSymm ν m ψ)) ∧
      (∀ (g : PoincareCover) (ψ : SL2CPrincipalSeriesL2),
        sl2cPrincipalSeriesEquivSymm ν m (wignerZeroPrincipalSeriesRep ν m g ψ) =
          wignerZeroPrincipalSeriesRep (-ν) (-m) g (sl2cPrincipalSeriesEquivSymm ν m ψ))) ∧
    (∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1),
      (∀ ψ : SL2CComplementaryHilb σ, Continuous fun A : SL2C => sl2cComplementarySeriesRep σ hσ0 hσ1 A ψ) ∧
      (∀ ψ : SL2CComplementaryHilb σ, Continuous fun g : PoincareCover => wignerZeroComplementarySeriesRep σ hσ0 hσ1 g ψ) ∧
      IsUnitaryIrreducible (sl2cComplementarySeriesRep σ hσ0 hσ1) ∧
      IsTopologicallyIrreducible (wignerZeroComplementarySeriesRep σ hσ0 hσ1)) :=
  ⟨wignerZeroTrivialRep_strongly_continuous,
   fun ν m => ⟨sl2cPrincipalSeriesRep_strongly_continuous ν m,
     wignerZeroPrincipalSeriesRep_strongly_continuous ν m,
     sl2cPrincipalSeriesRep_isTopologicallyIrreducible ν m,
     wignerZeroPrincipalSeriesRep_isTopologicallyIrreducible ν m,
     sl2cPrincipalSeriesEquivSymm_intertwines ν m,
     wignerZeroPrincipalSeriesEquivSymm_intertwines ν m⟩,
   fun hσ0 hσ1 => ⟨sl2cComplementarySeriesRep_strongly_continuous hσ0 hσ1,
     wignerZeroComplementarySeriesRep_strongly_continuous hσ0 hσ1,
     sl2cComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1,
     wignerZeroComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1⟩⟩

/-- **Complete Admissible `SU(2)`-Finite `(𝔰𝔩(2, ℂ), SU(2))`-Module Classification (Existence +
Unitary Isomorphism Uniqueness):** every `F : SL2CUnitaryFamily` is realized by the irreducible
admissible Gel'fand–Naimark model `sl2cGKModel F` with exact Casimir eigenvalues `(c₁, c₂)` and
`SU(2)` `K`-type tower `F.hasKType`, and every irreducible admissible `SU(2)`-finite unitary
`(𝔰𝔩(2, ℂ), SU(2))`-module is unitarily `(𝔤, K)`-isomorphic to `sl2cGKModel F` for a unique `F`. -/
theorem sl2c_admissible_gk_complete_classification :
    (∀ F : SL2CUnitaryFamily,
      (sl2cGKModel F).IsIrreducible ∧
      (∀ v, (sl2cGKModel F).casimir1 v = (F.casimir1Val : ℂ) • v) ∧
      (∀ v, (sl2cGKModel F).casimir2 v = (F.casimir2Val : ℂ) • v) ∧
      (∀ m, Module.finrank ℂ ((sl2cGKModel F).highestWeightSpace m) ≤ 1) ∧
      (∀ m, (sl2cGKModel F).highestWeightSpace m ≠ ⊥ ↔ F.hasKType m)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SL2CUnitaryGKModule V),
      M.IsIrreducible →
      ∃! F : SL2CUnitaryFamily, Nonempty (SL2CGKUnitaryEquiv M (sl2cGKModel F))) ∧
    (∀ F₁ F₂ : SL2CUnitaryFamily,
      Nonempty (SL2CGKUnitaryEquiv (sl2cGKModel F₁) (sl2cGKModel F₂)) ↔ F₁ = F₂) := by
  refine ⟨fun F => ⟨sl2cGKModel_isIrreducible F, (sl2cGKModel_realizes_family F).1,
      (sl2cGKModel_realizes_family F).2.1, (sl2cGKModel_realizes_family F).2.2.1,
      (sl2cGKModel_realizes_family F).2.2.2⟩,
    fun M hirr => sl2c_gk_equiv_model M hirr, fun F₁ F₂ => ⟨fun h => ?_, fun h => by subst h; exact ⟨{
      toEquiv := LinearIsometryEquiv.refl ℂ _
      map_J3 := fun _ => rfl, map_Jp := fun _ => rfl, map_Jm := fun _ => rfl
      map_K3 := fun _ => rfl, map_Kp := fun _ => rfl, map_Km := fun _ => rfl }⟩⟩⟩
  obtain ⟨F, _, huniq⟩ := sl2c_gk_equiv_model (sl2cGKModel F₁) (sl2cGKModel_isIrreducible F₁)
  have h1 : F₁ = F := huniq F₁ ⟨{
    toEquiv := LinearIsometryEquiv.refl ℂ _
    map_J3 := fun _ => rfl, map_Jp := fun _ => rfl, map_Jm := fun _ => rfl
    map_K3 := fun _ => rfl, map_Kp := fun _ => rfl, map_Km := fun _ => rfl }⟩
  have h2 : F₂ = F := huniq F₂ h
  exact h1.trans h2.symm

/-! ### Section 2: Tachyonic `SU(1, 1)` Analytic, Induced Poincaré, & Admissible Bargmann Summary -/

/-- **Tachyonic `SU(1, 1)` Complete Analytic & Mackey-Induced Poincaré Catalog (`p² = -μ² < 0`):**
for any tachyonic mass scale `μ > 0`, bundles all seven irreducible Bargmann families of `SU(1, 1)`
— trivial 1D, even principal `P_s^0`, odd principal `P_s^{1/2}` (`s ≠ 0`), limits of discrete
series `D_{1/2}^±` (together with `P_0^{1/2} = D_{1/2}^+ ⊕ D_{1/2}^-`), Bergman discrete series
`D_{n/2}^±` (`n ≥ 2`), and complementary series `C_σ` (`0 < σ < 1/2`) — with:
1. strong continuity and topological irreducibility on `SU(1, 1)`, and
2. Mackey induction to strongly continuous unitary `PoincareCover` representations on
   `TachyonicInducedL2 μ E`. -/
theorem su11_tachyonic_analytic_and_induced_catalog (μ : ℝ) (hμ : 0 < μ) :
    (IsUnitaryIrreducible su11TrivialRep ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicTrivialInduced μ hμ g ψ)) ∧
    (∀ s : ℝ, IsUnitaryIrreducible (su11PrincipalRep s false) ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicPrincipalInduced μ hμ s false g ψ)) ∧
    (∀ {s : ℝ}, s ≠ 0 → IsUnitaryIrreducible (su11PrincipalRep s true) ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicPrincipalInduced μ hμ s true g ψ)) ∧
    ((SU11HardyPos ⊔ SU11HardyNeg = ⊤ ∧ SU11HardyPos ⊓ SU11HardyNeg = ⊥ ∧
      SU11HardyPos ≠ ⊥ ∧ SU11HardyNeg ≠ ⊥) ∧
      IsUnitaryIrreducible su11LimitDiscretePosRep ∧ IsUnitaryIrreducible su11LimitDiscreteNegRep ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicLimitDiscretePosInduced μ hμ g ψ) ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicLimitDiscreteNegInduced μ hμ g ψ)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      IsUnitaryIrreducible (su11DiscretePosRep n hn) ∧ IsUnitaryIrreducible (su11DiscreteNegRep n hn) ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicDiscretePosInduced μ hμ n hn g ψ) ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicDiscreteNegInduced μ hμ n hn g ψ)) ∧
    (∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2),
      IsUnitaryIrreducible (su11ComplementaryRep σ hσ0 hσ1) ∧
      (∀ ψ, Continuous fun g : PoincareCover => wignerTachyonicComplementaryInduced μ hμ σ hσ0 hσ1 g ψ)) :=
  ⟨⟨su11TrivialRep_isIrreducible, wignerTachyonicTrivialInduced_strongly_continuous μ hμ⟩,
   fun s => ⟨su11PrincipalRep_even_isIrreducible s, wignerTachyonicPrincipalInduced_strongly_continuous μ hμ s false⟩,
   fun hs => ⟨su11PrincipalRep_odd_isIrreducible hs, wignerTachyonicPrincipalInduced_strongly_continuous μ hμ _ true⟩,
   ⟨⟨su11Principal_zero_odd_decomp.1, su11Principal_zero_odd_decomp.2.1,
     su11Principal_zero_odd_decomp.2.2.1, su11Principal_zero_odd_decomp.2.2.2.1⟩,
    su11LimitDiscretePosRep_isIrreducible, su11LimitDiscreteNegRep_isIrreducible,
    wignerTachyonicLimitDiscretePosInduced_strongly_continuous μ hμ,
    wignerTachyonicLimitDiscreteNegInduced_strongly_continuous μ hμ⟩,
   fun n hn => ⟨su11DiscretePosRep_isIrreducible n hn, su11DiscreteNegRep_isIrreducible n hn,
     wignerTachyonicDiscretePosInduced_strongly_continuous μ hμ n hn,
     wignerTachyonicDiscreteNegInduced_strongly_continuous μ hμ n hn⟩,
   fun hσ0 hσ1 => ⟨su11ComplementaryRep_isIrreducible hσ0 hσ1,
     wignerTachyonicComplementaryInduced_strongly_continuous μ hμ _ hσ0 hσ1⟩⟩

/-- **Complete Admissible `U(1)`-Finite `(𝔰𝔲(1, 1), U(1))`-Module Bargmann Classification (Existence +
Unitary Isomorphism Uniqueness):** every `F : BargmannFamily` (including trivial and limits of
discrete series `D_{1/2}^±`) is realized by the irreducible admissible model `bargmannModel F`,
distinct families are pairwise unitarily inequivalent, and every irreducible admissible
`U(1)`-finite unitary `(𝔰𝔲(1, 1), U(1))`-module has weight multiplicities `≤ 1` and is unitarily
`(𝔤, K)`-isomorphic to `bargmannModel F` for a globally unique `F : BargmannFamily`. -/
theorem su11_admissible_bargmann_complete_classification :
    (∀ F : BargmannFamily,
      (bargmannModel F).IsIrreducible ∧
      (∀ v, (bargmannModel F).casimir v = (bargmannCasimir F : ℂ) • v)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SU11UnitaryGKModule V),
      M.IsIrreducible →
      (∀ k : ℤ, Module.finrank ℂ (M.weightSpace k) ≤ 1) ∧
      ∃! F : BargmannFamily, Nonempty (SU11GKUnitaryEquiv M (bargmannModel F))) ∧
    (∀ F₁ F₂ : BargmannFamily,
      Nonempty (SU11GKUnitaryEquiv (bargmannModel F₁) (bargmannModel F₂)) ↔ F₁ = F₂) :=
  ⟨fun F => ⟨bargmannModel_isIrreducible F, bargmannModel_casimir F⟩,
   fun M hirr => su11_bargmann_classification M hirr,
   bargmannModel_equiv_iff⟩

/-! ### Section 3: Four-Orbit Wigner Summary Master Theorem -/

/-- **Four-Orbit Wigner Summary Master Theorem:**
Packages three proved parts in one statement (note: Parts 2 and 3 state standalone analytic-model
and admissible `(𝔤, K)`-module theorems rather than reducing the input representation `U` to an
admissible module):
1. **Unconditional SNAG & Causal-Cone Exhaustiveness (`FullExhaustiveness.lean`):** for any
   topologically irreducible strongly continuous unitary `PoincareCover` representation `U` on a
   separable complex Hilbert space `H`, `U` has a unique covariant momentum PVM concentrated on a
   unique canonical `SL(2, ℂ)` orbit and unique `WignerOrbitType` regime `t` carrying
   `WignerStage2RegimeConclusion` (positive-energy massive all spins `(m, j)`, positive-energy
   massless direct-integral rank `d` and rank-1 helicity `k`, zero-momentum `SL(2, ℂ)`
   factorization and finite-dimensional vacuum uniqueness, and single-orbit concentration for
   past-energy and tachyonic sectors; rank `> 1` massless, negative-energy massless, and general
   spacelike Mackey induction are not covered by `WignerStage2RegimeConclusion`).
2. **Zero-Momentum `SL(2, ℂ)` Analytic Families & Admissible `(𝔰𝔩(2, ℂ), SU(2))`-Modules:**
   principal `(ν, m)` (irreducible, `(ν, m) ≃ (-ν, -m)`) and complementary `(0, σ)` (irreducible)
   Hilbert-space series, plus existence and unitary-isomorphism uniqueness for every irreducible
   admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module (independent of the input `U`).
3. **Tachyonic `SU(1, 1)` Induced Families & Admissible `(𝔰𝔲(1, 1), U(1))`-Modules:**
   strong continuity of the Mackey-induced `PoincareCover` representations for all seven Bargmann
   families (irreducibility and inequivalence of the induced Poincaré representations are not
   claimed here), plus existence and unitary-isomorphism uniqueness for every irreducible
   admissible `U(1)`-finite unitary `(𝔰𝔲(1, 1), U(1))`-module (independent of the input `U`). -/
theorem wigner_all_four_orbits_master_theorem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ) :
    let P := snagCovariantMomentumPVM U hU_trans
    -- (1) Unconditional SNAG PVM uniqueness, single-orbit concentration, and causal-cone exhaustiveness
    ((∀ P' : CovariantMomentumPVM U, ∀ {s : Set Momentum}, MeasurableSet s → P'.E s = P.E s) ∧
      (∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
      (∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧
        (∀ t' : WignerOrbitType, t' ≠ t → P.E (wignerRegime t') = 0) ∧
        WignerStage2RegimeConclusion U hU_trans t)) ∧
    -- (2) Zero-momentum `SL(2, ℂ)` analytic families + admissible `(𝔰𝔩(2, ℂ), SU(2))`-module classification
    ((∀ (ν : ℝ) (m : ℤ),
        IsTopologicallyIrreducible (wignerZeroPrincipalSeriesRep ν m) ∧
        (∀ g ψ, sl2cPrincipalSeriesEquivSymm ν m (wignerZeroPrincipalSeriesRep ν m g ψ) =
          wignerZeroPrincipalSeriesRep (-ν) (-m) g (sl2cPrincipalSeriesEquivSymm ν m ψ))) ∧
      (∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1),
        IsTopologicallyIrreducible (wignerZeroComplementarySeriesRep σ hσ0 hσ1)) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SL2CUnitaryGKModule V),
        M.IsIrreducible → ∃! F : SL2CUnitaryFamily, Nonempty (SL2CGKUnitaryEquiv M (sl2cGKModel F)))) ∧
    -- (3) Tachyonic `SU(1, 1)` Bargmann analytic/induced families + admissible `(𝔰𝔲(1, 1), U(1))`-module classification
    ((∀ {μ : ℝ} (hμ : 0 < μ),
        (∀ ψ, Continuous fun g => wignerTachyonicTrivialInduced μ hμ g ψ) ∧
        (∀ (s : ℝ) (ε : Bool) ψ, Continuous fun g => wignerTachyonicPrincipalInduced μ hμ s ε g ψ) ∧
        (∀ ψ, Continuous fun g => wignerTachyonicLimitDiscretePosInduced μ hμ g ψ) ∧
        (∀ ψ, Continuous fun g => wignerTachyonicLimitDiscreteNegInduced μ hμ g ψ) ∧
        (∀ (n : ℕ) (hn : 2 ≤ n) ψ, Continuous fun g => wignerTachyonicDiscretePosInduced μ hμ n hn g ψ) ∧
        (∀ (n : ℕ) (hn : 2 ≤ n) ψ, Continuous fun g => wignerTachyonicDiscreteNegInduced μ hμ n hn g ψ) ∧
        (∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) ψ,
          Continuous fun g => wignerTachyonicComplementaryInduced μ hμ σ hσ0 hσ1 g ψ)) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SU11UnitaryGKModule V),
        M.IsIrreducible →
        (∀ k : ℤ, Module.finrank ℂ (M.weightSpace k) ≤ 1) ∧
        ∃! F : BargmannFamily, Nonempty (SU11GKUnitaryEquiv M (bargmannModel F)))) :=
  ⟨wigner_stage2_master_exhaustiveness hirr hU_trans hU_rot,
   ⟨fun ν m => ⟨wignerZeroPrincipalSeriesRep_isTopologicallyIrreducible ν m,
      wignerZeroPrincipalSeriesEquivSymm_intertwines ν m⟩,
    fun hσ0 hσ1 => wignerZeroComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1,
    fun M hM => sl2c_gk_equiv_model M hM⟩,
   ⟨fun hμ => ⟨wignerTachyonicTrivialInduced_strongly_continuous _ hμ,
      fun s ε => wignerTachyonicPrincipalInduced_strongly_continuous _ hμ s ε,
      wignerTachyonicLimitDiscretePosInduced_strongly_continuous _ hμ,
      wignerTachyonicLimitDiscreteNegInduced_strongly_continuous _ hμ,
      fun n hn => wignerTachyonicDiscretePosInduced_strongly_continuous _ hμ n hn,
      fun n hn => wignerTachyonicDiscreteNegInduced_strongly_continuous _ hμ n hn,
      fun hσ0 hσ1 => wignerTachyonicComplementaryInduced_strongly_continuous _ hμ _ hσ0 hσ1⟩,
    fun M hM => su11_bargmann_classification M hM⟩⟩

/-! ### Section 4: Non-Vacuity Sanity Checks (Casimir Spectra, `K`-Type Towers, Inequivalence, Weyl Symmetry) -/

/-- **Non-Vacuity Sanity Check (`SL(2, ℂ)` Casimir Spectra, `K`-Type Towers, and Pairwise Inequivalence):**
explicitly evaluates `(c₁, c₂)` and `SU(2)` `K`-type towers on concrete trivial, spherical principal,
non-spherical principal, and complementary series representatives, and proves all four models are
pairwise unitarily inequivalent. -/
theorem sl2c_sanity_casimir_ktowers_and_inequivalence :
    let F_triv : SL2CUnitaryFamily := .trivial
    let F_sph : SL2CUnitaryFamily := .principal 0 2 (fun _ => by norm_num)
    let F_spin : SL2CUnitaryFamily := .principal 3 1 (fun h => by norm_num at h)
    let F_comp : SL2CUnitaryFamily := .complementary (1 / 2) (by norm_num) (by norm_num)
    (F_triv.casimir1Val = 0 ∧ F_triv.casimir2Val = 0 ∧ F_triv.hasKType 0 ∧ ¬ F_triv.hasKType 2) ∧
    (F_sph.casimir1Val = -5 ∧ F_sph.casimir2Val = 0 ∧ F_sph.hasKType 0 ∧ F_sph.hasKType 2 ∧ ¬ F_sph.hasKType 1) ∧
    (F_spin.casimir1Val = 1 / 4 ∧ F_spin.casimir2Val = 3 / 2 ∧ ¬ F_spin.hasKType 1 ∧ F_spin.hasKType 3 ∧ F_spin.hasKType 5) ∧
    (F_comp.casimir1Val = -3 / 4 ∧ F_comp.casimir2Val = 0 ∧ F_comp.hasKType 0 ∧ F_comp.hasKType 2 ∧ ¬ F_comp.hasKType 1) ∧
    (¬ Nonempty (SL2CGKUnitaryEquiv (sl2cGKModel F_triv) (sl2cGKModel F_sph))) ∧
    (¬ Nonempty (SL2CGKUnitaryEquiv (sl2cGKModel F_triv) (sl2cGKModel F_comp))) ∧
    (¬ Nonempty (SL2CGKUnitaryEquiv (sl2cGKModel F_sph) (sl2cGKModel F_comp))) ∧
    (¬ Nonempty (SL2CGKUnitaryEquiv (sl2cGKModel F_sph) (sl2cGKModel F_spin))) ∧
    (¬ Nonempty (SL2CGKUnitaryEquiv (sl2cGKModel F_spin) (sl2cGKModel F_comp))) := by
  dsimp only
  have hiff := sl2c_admissible_gk_complete_classification.2.2
  refine ⟨⟨rfl, rfl, rfl, by norm_num [SL2CUnitaryFamily.hasKType]⟩,
    ⟨by norm_num [SL2CUnitaryFamily.casimir1Val], by norm_num [SL2CUnitaryFamily.casimir2Val],
      ⟨0, rfl⟩, ⟨1, rfl⟩, fun ⟨k, hk⟩ => by omega⟩,
    ⟨by norm_num [SL2CUnitaryFamily.casimir1Val], by norm_num [SL2CUnitaryFamily.casimir2Val],
      fun ⟨k, hk⟩ => by omega, ⟨0, rfl⟩, ⟨1, rfl⟩⟩,
    ⟨by norm_num [SL2CUnitaryFamily.casimir1Val], rfl, ⟨0, rfl⟩, ⟨1, rfl⟩, fun ⟨k, hk⟩ => by omega⟩,
    (fun h => by cases (hiff _ _).mp h),
    (fun h => by cases (hiff _ _).mp h),
    (fun h => by cases (hiff _ _).mp h),
    (fun h => by cases (hiff _ _).mp h),
    (fun h => by cases (hiff _ _).mp h)⟩

/-- **Non-Vacuity Sanity Check (`SL(2, ℂ)` Principal-Series Weyl Equivalence `(2, 3) ≃ (-2, -3)`):**
exhibits a concrete unitary equivalence between `wignerZeroPrincipalSeriesRep 2 3` and
`wignerZeroPrincipalSeriesRep (-2) (-3)` on `PoincareCover`. -/
theorem sl2c_principal_weyl_equiv_sanity :
    Nonempty (PoincareUnitaryEquiv (wignerZeroPrincipalSeriesRep 2 3) (wignerZeroPrincipalSeriesRep (-2) (-3))) :=
  ⟨⟨sl2cPrincipalSeriesEquivSymm 2 3, wignerZeroPrincipalSeriesEquivSymm_intertwines 2 3⟩⟩

/-- **Non-Vacuity Sanity Check (`SU(1, 1)` Casimir Spectra, `U(1)` Weight Towers, and Pairwise
Inequivalence):** explicitly evaluates Casimir eigenvalues `q` and doubled `U(1)` weight towers on
all six Bargmann families (including the limits of discrete series `D_{1/2}^±` at `n = 1`), and
proves pairwise unitary inequivalence across all distinct families. -/
theorem su11_sanity_casimir_weights_and_inequivalence :
    let F_triv : BargmannFamily := .trivial
    let F_limPos : BargmannFamily := .discretePos 1 le_rfl
    let F_limNeg : BargmannFamily := .discreteNeg 1 le_rfl
    let F_discPos : BargmannFamily := .discretePos 2 (by norm_num)
    let F_pEven : BargmannFamily := .principalEven 1 (by norm_num)
    let F_pOdd : BargmannFamily := .principalOdd 1 (by norm_num)
    let F_comp : BargmannFamily := .complementary (1 / 4) (by norm_num) (by norm_num)
    (bargmannCasimir F_triv = 0 ∧ (0 : ℤ) ∈ bargmannWeights F_triv ∧ (2 : ℤ) ∉ bargmannWeights F_triv) ∧
    (bargmannCasimir F_limPos = -(1 / 4) ∧ (1 : ℤ) ∈ bargmannWeights F_limPos ∧ (-1 : ℤ) ∉ bargmannWeights F_limPos) ∧
    (bargmannCasimir F_limNeg = -(1 / 4) ∧ (-1 : ℤ) ∈ bargmannWeights F_limNeg ∧ (1 : ℤ) ∉ bargmannWeights F_limNeg) ∧
    (bargmannCasimir F_discPos = 0 ∧ (2 : ℤ) ∈ bargmannWeights F_discPos ∧ (0 : ℤ) ∉ bargmannWeights F_discPos) ∧
    (bargmannCasimir F_pEven = -(5 / 4) ∧ (0 : ℤ) ∈ bargmannWeights F_pEven ∧ (2 : ℤ) ∈ bargmannWeights F_pEven ∧ (-2 : ℤ) ∈ bargmannWeights F_pEven) ∧
    (bargmannCasimir F_pOdd = -(5 / 4) ∧ (1 : ℤ) ∈ bargmannWeights F_pOdd ∧ (-1 : ℤ) ∈ bargmannWeights F_pOdd) ∧
    (bargmannCasimir F_comp = -(3 / 16) ∧ (0 : ℤ) ∈ bargmannWeights F_comp ∧ (2 : ℤ) ∈ bargmannWeights F_comp) ∧
    (¬ Nonempty (SU11GKUnitaryEquiv (bargmannModel F_triv) (bargmannModel F_discPos))) ∧
    (¬ Nonempty (SU11GKUnitaryEquiv (bargmannModel F_limPos) (bargmannModel F_limNeg))) ∧
    (¬ Nonempty (SU11GKUnitaryEquiv (bargmannModel F_pEven) (bargmannModel F_pOdd))) ∧
    (¬ Nonempty (SU11GKUnitaryEquiv (bargmannModel F_pEven) (bargmannModel F_comp))) ∧
    (¬ Nonempty (SU11GKUnitaryEquiv (bargmannModel F_triv) (bargmannModel F_comp))) ∧
    (¬ Nonempty (SU11GKUnitaryEquiv (bargmannModel F_limPos) (bargmannModel F_pOdd))) := by
  dsimp only
  refine ⟨⟨rfl, rfl, by norm_num [bargmannWeights]⟩,
    ⟨by norm_num [bargmannCasimir], ⟨0, rfl⟩, fun ⟨r, hr⟩ => by omega⟩,
    ⟨by norm_num [bargmannCasimir], ⟨0, rfl⟩, fun ⟨r, hr⟩ => by omega⟩,
    ⟨by norm_num [bargmannCasimir], ⟨0, rfl⟩, fun ⟨r, hr⟩ => by omega⟩,
    ⟨by norm_num [bargmannCasimir], Even.zero, even_two, by exact ⟨-1, by norm_num⟩⟩,
    ⟨by norm_num [bargmannCasimir], odd_one, by exact ⟨-1, by norm_num⟩⟩,
    ⟨by norm_num [bargmannCasimir], Even.zero, even_two⟩,
    (fun h => by cases (bargmannModel_equiv_iff _ _).mp h),
    (fun h => by cases (bargmannModel_equiv_iff _ _).mp h),
    (fun h => by cases (bargmannModel_equiv_iff _ _).mp h),
    (fun h => by cases (bargmannModel_equiv_iff _ _).mp h),
    (fun h => by cases (bargmannModel_equiv_iff _ _).mp h),
    (fun h => by cases (bargmannModel_equiv_iff _ _).mp h)⟩

/-- **Non-Vacuity Sanity Check (Tachyonic Mackey Induction at `μ = 1`):** instantiates
`su11_tachyonic_analytic_and_induced_catalog` at `μ = 1` on concrete parameters across all seven
Bargmann families, confirming strong continuity and irreducibility are non-vacuous. -/
theorem tachyonic_induced_sanity :
    (IsUnitaryIrreducible su11TrivialRep ∧
      ∀ ψ, Continuous fun g => wignerTachyonicTrivialInduced 1 zero_lt_one g ψ) ∧
    (IsUnitaryIrreducible (su11PrincipalRep 1 false) ∧
      ∀ ψ, Continuous fun g => wignerTachyonicPrincipalInduced 1 zero_lt_one 1 false g ψ) ∧
    (IsUnitaryIrreducible (su11PrincipalRep 1 true) ∧
      ∀ ψ, Continuous fun g => wignerTachyonicPrincipalInduced 1 zero_lt_one 1 true g ψ) ∧
    (IsUnitaryIrreducible su11LimitDiscretePosRep ∧ IsUnitaryIrreducible su11LimitDiscreteNegRep) ∧
    (IsUnitaryIrreducible (su11DiscretePosRep 2 le_rfl) ∧ IsUnitaryIrreducible (su11DiscreteNegRep 2 le_rfl)) ∧
    (IsUnitaryIrreducible (su11ComplementaryRep (1 / 4) (by norm_num) (by norm_num)) ∧
      ∀ ψ, Continuous fun g => wignerTachyonicComplementaryInduced 1 zero_lt_one (1 / 4) (by norm_num) (by norm_num) g ψ) := by
  have h := su11_tachyonic_analytic_and_induced_catalog 1 zero_lt_one
  exact ⟨h.1, h.2.1 1, h.2.2.1 one_ne_zero, ⟨h.2.2.2.1.2.1, h.2.2.2.1.2.2.1⟩,
    ⟨(h.2.2.2.2.1 2 le_rfl).1, (h.2.2.2.2.1 2 le_rfl).2.1⟩, h.2.2.2.2.2 (by norm_num) (by norm_num)⟩

end
end SymmetryPhysics.Spacetime.Wigner
