/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11ModelRealization
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CModelRealization
import SymmetryPhysics.Spacetime.Wigner.FullExhaustiveness

/-!
# Harish-Chandra Admissibility, Hilbert-to-`(𝔤, K)`-Module Bridge & Complete Hilbert-Space Bijections (`SU(1, 1)` & `SL(2, ℂ)`)

Master entry module transitively importing the entire `HarishChandraBridge` package and assembling
the unconditional Hilbert-space classification, exact `↔` global unitary equivalence criteria, and
concrete Hilbert-space surjectivity realizations for both `SU(1, 1) ≅ SL(2, ℝ)` and `SL(2, ℂ)`,
together with complete unconditional Hilbert-space classification of the zero-momentum (`p = 0`)
4D Poincaré orbit and non-vacuous witnesses on concrete Hilbert-space representations.

## Exact Mathematical Scope

1. **`SU(1, 1)` (complete proved Hilbert-space classification bijection):**
   - **Admissibility & uniqueness:** For EVERY strongly continuous topologically irreducible unitary
     representation `(H, U)` of `SU(1, 1)` on ANY complex Hilbert space `H`, every `U(1)` weight
     space `H(k)` has `dim_ℂ H(k) ≤ 1` (via commutative `KAK` transpose-invariant spherical Hecke
     algebras), every `U(1)`-finite vector is automatically Gårding-smooth, the canonical admissible
     `(𝔰𝔲(1, 1), U(1))`-module `su11IrredToGKModule U hU hirr` is algebraically irreducible (via
     real-analytic boost vectors), and it is unitarily `(𝔤, K)`-isomorphic to `bargmannModel F` for
     a **unique** `F : BargmannFamily`.
   - **Exact `↔` global unitary equivalence:** Two strongly continuous irreducible unitary
     representations of `SU(1, 1)` are globally unitarily equivalent if and only if they have the
     same `BargmannFamily` (`su11_unitary_equiv_iff_same_family`).
   - **Surjectivity:** Every `F : BargmannFamily` is realized by a concrete strongly continuous
     topologically irreducible unitary Hilbert-space representation of `SU(1, 1)`
     (`su11_bargmann_realization`).

2. **`SL(2, ℂ)` and the Zero-Momentum `PoincareCover` Orbit (complete proved Hilbert-space classification bijection):**
   - **Admissibility & uniqueness:** For EVERY strongly continuous topologically irreducible unitary
     representation `(H, U)` of `SL(2, ℂ)` on ANY complex Hilbert space `H`, every spin-`j/2`
     highest-weight space has `dim_ℂ ≤ 1` and every `SU(2)` isotypic space has `dim_ℂ ≤ j + 1` (for
     EVERY spin `j`, via `End(V_j)`-valued `K`-bi-equivariant Hecke algebras, multiplicity-one
     diagonal torus `M = U(1)` weights on `V_j`, and Cartan `KAK` transpose symmetry), every
     `SU(2)`-finite vector is automatically Gårding-smooth, the canonical admissible
     `(𝔰𝔩(2, ℂ), SU(2))`-module `sl2cIrredToGKModule U hU hirr` is algebraically irreducible, and
     it is unitarily `(𝔤, K)`-isomorphic to `sl2cGKModel F` for a **unique** `F : SL2CUnitaryFamily`.
   - **Exact `↔` global unitary equivalence:** Two strongly continuous irreducible unitary
     representations of `SL(2, ℂ)` are globally unitarily equivalent if and only if they have the
     same `SL2CUnitaryFamily` (`sl2c_unitary_equiv_iff_same_family`).
   - **Surjectivity:** Every `F : SL2CUnitaryFamily` is realized by a concrete strongly continuous
     topologically irreducible unitary Hilbert-space representation of `SL(2, ℂ)`
     (`sl2c_gelfandNaimark_realization`) and of zero-momentum `PoincareCover`
     (`wigner_zero_orbit_realization`).
   - Composing with `wigner_zero_orbit_exhaustiveness` completely settles unconditional Hilbert-space
     classification and global `PoincareCover` unitary equivalence for the entire zero-momentum
     (`p = 0`) sector of 4D Wigner theory.

3. **Scope Boundary for the Tachyonic `PoincareCover` Orbit (`p² < 0`):**
   This package completely classifies all irreducible unitary Hilbert-space representations of the
   tachyonic little group `SU(1, 1)`. The separate Mackey-imprimitivity step showing that every
   strongly continuous irreducible unitary representation of `PoincareCover` on a separable Hilbert
   space concentrated on a spacelike orbit `p² = -μ² < 0` is induced from an irreducible unitary
   representation of `SU(1, 1)` (together with converse irreducibility and exact `↔` equivalence)
   is proved downstream in `TachyonicMackey/TachyonicMackeyMaster.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Master Unconditional Hilbert-Space Classification & Bijection Theorems -/

/-- **Unconditional Hilbert-Space Classification of `SU(1, 1)`:**
Bundles finite `U(1)`-multiplicity (`dim H(k) ≤ 1`), algebraic irreducibility of the canonical
`(𝔰𝔲(1, 1), U(1))`-module, unique Bargmann family classification, and the exact `↔` global
Hilbert-space unitary equivalence criterion for arbitrary strongly continuous topologically
irreducible unitary representations of `SU(1, 1)`. -/
theorem su11_hilbert_complete_classification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) :
    (∀ k : ℤ, FiniteDimensional ℂ (su11WeightSpace U k) ∧
      Module.finrank ℂ (su11WeightSpace U k) ≤ 1) ∧
    (su11IrredToGKModule U hU hirr).IsIrreducible ∧
    (∃! F : BargmannFamily,
      Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F))) ∧
    (∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      (U' : SU11 →* (H' →ₗᵢ[ℂ] H')) (hU' : ∀ v : H', Continuous fun g : SU11 => U' g v)
      (hirr' : IsUnitaryIrreducible U') {F₁ F₂ : BargmannFamily},
      SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F₁) →
      SU11GKUnitaryEquiv (su11IrredToGKModule U' hU' hirr') (bargmannModel F₂) →
      ((∃ V : H ≃ₗᵢ[ℂ] H', ∀ (g : SU11) (x : H), V (U g x) = U' g (V x)) ↔ F₁ = F₂)) :=
  ⟨su11_irred_weightSpace_finrank_le_one U hU hirr,
   su11IrredToGKModule_isIrreducible U hU hirr,
   (su11_unconditional_gk_classification U hU hirr).2,
   fun U' hU' hirr' _ _ e₁ e₂ => su11_unitary_equiv_iff_same_family U hU hirr U' hU' hirr' e₁ e₂⟩

/-- **Unconditional Hilbert-Space Classification of `SL(2, ℂ)`:**
Bundles finite `SU(2)`-multiplicities (`dim H(j, top) ≤ 1`, `dim H(j) ≤ j + 1`), algebraic
irreducibility of the canonical `(𝔰𝔩(2, ℂ), SU(2))`-module, unique Gel'fand–Naimark family
classification, and the exact `↔` global Hilbert-space unitary equivalence criterion for arbitrary
strongly continuous topologically irreducible unitary representations of `SL(2, ℂ)`. -/
theorem sl2c_hilbert_complete_classification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) :
    (∀ j : ℕ, FiniteDimensional ℂ (sl2cHighestWeightSubspace U hU j) ∧
      Module.finrank ℂ (sl2cHighestWeightSubspace U hU j) ≤ 1) ∧
    (∀ j : ℕ, FiniteDimensional ℂ (sl2cIsotypicSubspace U hU j) ∧
      Module.finrank ℂ (sl2cIsotypicSubspace U hU j) ≤ j + 1) ∧
    (sl2cIrredToGKModule U hU hirr).IsIrreducible ∧
    (∃! F : SL2CUnitaryFamily,
      Nonempty (SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F))) ∧
    (∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      (U' : SL2C →* (H' →ₗᵢ[ℂ] H')) (hU' : ∀ v : H', Continuous fun g : SL2C => U' g v)
      (hirr' : IsUnitaryIrreducible U') {F₁ F₂ : SL2CUnitaryFamily},
      SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F₁) →
      SL2CGKUnitaryEquiv (sl2cIrredToGKModule U' hU' hirr') (sl2cGKModel F₂) →
      ((∃ V : H ≃ₗᵢ[ℂ] H', ∀ (g : SL2C) (x : H), V (U g x) = U' g (V x)) ↔ F₁ = F₂)) :=
  ⟨sl2c_irred_highestWeight_finrank_le_one U hU hirr,
   sl2c_irred_isotypic_finrank_le U hU hirr,
   sl2cIrredToGKModule_isIrreducible U hU hirr,
   (sl2c_unconditional_gk_classification U hU hirr).2.2,
   fun U' hU' hirr' _ _ e₁ e₂ => sl2c_unitary_equiv_iff_same_family U hU hirr U' hU' hirr' e₁ e₂⟩

/-- **Unconditional Zero-Momentum 4D Wigner Hilbert-Space Classification:**
Every strongly continuous topologically irreducible unitary `PoincareCover` representation `U`
whose SNAG momentum PVM concentrates on `RegimeZero = {0}` has trivial translations, factors
through a strongly continuous topologically irreducible unitary `SL(2, ℂ)` representation `ρ`, has
finite `SU(2)` multiplicities (`dim H(j, top) ≤ 1`, `dim H(j) ≤ j + 1`), is uniquely classified by
`F : SL2CUnitaryFamily` via its irreducible `(𝔰𝔩(2, ℂ), SU(2))`-module, and is globally unitarily
equivalent on `PoincareCover` to another zero-momentum irreducible representation if and only if
both carry the same `SL2CUnitaryFamily`. -/
theorem wigner_zero_orbit_unconditional_hilbert_classification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hzero : (snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1) :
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
        ((∃ V : H ≃ₗᵢ[ℂ] H', ∀ (g : PoincareCover) (x : H), V (U g x) = U' g (V x)) ↔ F₁ = F₂)) := by
  obtain ⟨htriv, ρ, hfac, hρ_cont, hρ_irr⟩ := wigner_zero_orbit_exhaustiveness hirr hU_trans hU_rot hzero
  refine ⟨htriv, ρ, hρ_cont, hρ_irr, hfac,
    sl2c_irred_highestWeight_finrank_le_one ρ hρ_cont hρ_irr,
    sl2c_irred_isotypic_finrank_le ρ hρ_cont hρ_irr,
    (sl2c_unconditional_gk_classification ρ hρ_cont hρ_irr).2.2, ?_⟩
  intro H' _ _ _ U' ρ' hρ'_cont hρ'_irr hfac' F₁ F₂ e₁ e₂
  have hiff := sl2c_unitary_equiv_iff_same_family ρ hρ_cont hρ_irr ρ' hρ'_cont hρ'_irr e₁ e₂
  refine ⟨fun ⟨V, hV⟩ => hiff.mp ⟨V, fun A x => by
      have h1 := hV (poincareRot A) x; rwa [hfac (poincareRot A), hfac' (poincareRot A)] at h1⟩,
    fun hF => ?_⟩
  obtain ⟨V, hV⟩ := hiff.mpr hF
  exact ⟨V, fun g x => by rw [hfac g, hfac' g]; exact hV g.rot x⟩

/-! ### Section 2: Zero-Momentum `PoincareCover` Surjectivity & Concrete Non-Vacuous Witnesses -/

/-- Helper constructing the Dirac-at-`0` covariant momentum PVM for any translation-trivial
`PoincareCover` representation, certifying `(snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1`. -/
private lemma snag_regimeZero_eq_one_of_trans_trivial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (htriv : ∀ a : Momentum, U (poincareTrans a) = 1)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    (snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1 := by
  classical
  let base : MomentumPVM H :=
    { E := fun s => if (0 : Momentum) ∈ s then 1 else 0
      idem := fun _ => ContinuousLinearMap.ext fun ψ => by split_ifs <;> simp
      selfAdj := fun _ => by split_ifs <;> [exact ContinuousLinearMap.adjoint_id; exact map_zero ContinuousLinearMap.adjoint]
      univ := by simp
      empty := by simp
      inter := fun {s t} _ _ => ContinuousLinearMap.ext fun ψ => by
        by_cases h1 : (0 : Momentum) ∈ s <;> by_cases h2 : (0 : Momentum) ∈ t <;> simp [h1, h2]
      sUnion_hasSum := fun f _ hd ψ => by
        by_cases h0 : (0 : Momentum) ∈ ⋃ n, f n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp h0; rw [if_pos h0]
          have hterm (n : ℕ) : (if (0 : Momentum) ∈ f n then (1 : H →L[ℂ] H) else 0) ψ = if n = n₀ then ψ else 0 := by
            by_cases hn : n = n₀
            · subst hn; simp [hn₀]
            · simp [hn, show (0 : Momentum) ∉ f n from fun h => Set.disjoint_left.mp (hd hn) h hn₀]
          simp_rw [hterm]; exact hasSum_ite_eq n₀ ψ
        · rw [if_neg h0]
          have hterm (n : ℕ) : (if (0 : Momentum) ∈ f n then (1 : H →L[ℂ] H) else 0) ψ = 0 := by
            rw [if_neg fun h => h0 (Set.mem_iUnion.mpr ⟨n, h⟩)]; rfl
          simp_rw [hterm]; exact hasSum_zero }
  let P0 : CovariantMomentumPVM U :=
    { toMomentumPVM := base
      comm_trans := fun _ a => by rw [htriv a]; ext ψ; simp
      covariant := fun A {s} _ => ContinuousLinearMap.ext fun ψ => by
        have h0 : (0 : Momentum) ∈ sl2Act A '' s ↔ (0 : Momentum) ∈ s := by
          rw [sl2Act_image_eq_preimage, Set.mem_preimage, sl2Act_zero]
        change (U (poincareRot A)).toContinuousLinearMap.comp
            ((if (0 : Momentum) ∈ s then (1 : H →L[ℂ] H) else 0).comp
              (U (poincareRot A⁻¹)).toContinuousLinearMap) ψ =
          (if (0 : Momentum) ∈ sl2Act A '' s then (1 : H →L[ℂ] H) else 0) ψ
        rw [h0]; by_cases hm : (0 : Momentum) ∈ s
        · simp only [if_pos hm, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
          change (U (poincareRot A) * U (poincareRot A⁻¹)) ψ = ψ
          rw [← map_mul, show poincareRot A * poincareRot A⁻¹ = 1 from
            PoincareCover.ext (mul_inv_cancel A) (by change (0 : Momentum) + sl2Act A 0 = 0; simp [sl2Act_zero]),
            map_one]; rfl
        · simp [hm]
      trans_spectral := fun a ψ => by
        have hμ : base.spectralMeasure ψ = ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac 0 := Measure.ext fun s hs => by
          rw [base.spectralMeasure_apply ψ hs, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
          change ENNReal.ofReal (‖(if (0 : Momentum) ∈ s then (1 : H →L[ℂ] H) else 0) ψ‖ ^ 2) = _
          by_cases h0 : (0 : Momentum) ∈ s <;> simp [h0]
        rw [htriv a]; change ⟪ψ, ψ⟫_ℂ = _
        rw [hμ, integral_smul_measure, integral_dirac, minkDot_comm, minkDot_zero_left]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ENNReal.toReal_ofReal (sq_nonneg _),
          Complex.real_smul, mul_one, inner_self_eq_norm_sq_to_K]; norm_cast }
  exact (covariantMomentumPVM_unique (snagCovariantMomentumPVM U hU_trans) P0
    (measurableSet_wignerRegime .zero)).trans (by simp [P0, base, wignerRegime, RegimeZero])

/-- **Surjectivity / Concrete Zero-Momentum `PoincareCover` Realization:**
EVERY `F : SL2CUnitaryFamily` is realized by a strongly continuous topologically irreducible
unitary `PoincareCover` representation concentrated on `RegimeZero = {0}` whose `SL(2, ℂ)` factor
has canonical `(𝔰𝔩(2, ℂ), SU(2))`-module unitarily isomorphic to `sl2cGKModel F`. -/
theorem wigner_zero_orbit_realization (F : SL2CUnitaryFamily) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (_ : IsTopologicallyIrreducible U)
      (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
      (ρ : SL2C →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ ψ : H, Continuous fun A : SL2C => ρ A ψ)
      (hρ_irr : IsUnitaryIrreducible ρ),
      (∀ g : PoincareCover, U g = ρ g.rot) ∧
      (snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1 ∧
      Nonempty (SL2CGKUnitaryEquiv (sl2cIrredToGKModule ρ hρ_cont hρ_irr) (sl2cGKModel F)) := by
  obtain ⟨H, inst1, inst2, inst3, ρ, hρ_cont, hρ_irr, he⟩ := sl2c_gelfandNaimark_realization F
  let U : PoincareCover →* (H →ₗᵢ[ℂ] H) := ρ.comp poincareToSL2C
  have hfac : ∀ g : PoincareCover, U g = ρ g.rot := fun _ => rfl
  have htriv : ∀ a : Momentum, U (poincareTrans a) = 1 := fun a => by
    change ρ 1 = 1; exact map_one ρ
  have hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ := fun ψ => by
    have hfun : (fun a : Momentum => U (poincareTrans a) ψ) = fun _ => ψ := funext fun a => by
      rw [htriv a]; rfl
    rw [hfun]; exact continuous_const
  have hirr : IsTopologicallyIrreducible U :=
    ⟨hρ_irr.1, fun K hK_cl hK_inv => hρ_irr.2 K hK_cl fun A ψ hψ => hK_inv (poincareRot A) ψ hψ⟩
  exact ⟨H, inst1, inst2, inst3, U, hirr, hU_trans, ρ, hρ_cont, hρ_irr, hfac,
    snag_regimeZero_eq_one_of_trans_trivial U htriv hU_trans, he⟩

/-- **Non-Vacuous Concrete Witnesses (`SU(1, 1)` & `SL(2, ℂ)` & Zero-Momentum `PoincareCover`):**
Instantiates the complete classification and exact family realizations across every analytic
family of `SU(1, 1)` and `SL(2, ℂ)` / zero-momentum `PoincareCover`. -/
theorem harishChandraBridge_nonvacuous_witnesses :
    -- (1) Exact concrete `SU(1, 1)` realizations across all 6 `BargmannFamily` constructors
    (Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule su11TrivialRep su11TrivialRep_strongly_continuous su11TrivialRep_isIrreducible)
      (bargmannModel .trivial))) ∧
    (∀ (s : ℝ) (hs : 0 ≤ s), Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11PrincipalRep s false) (su11PrincipalRep_strongly_continuous s false)
        (su11PrincipalRep_even_isIrreducible s)) (bargmannModel (.principalEven s hs)))) ∧
    (∀ {s : ℝ} (hs : 0 < s), Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11PrincipalRep s true) (su11PrincipalRep_strongly_continuous s true)
        (su11PrincipalRep_odd_isIrreducible hs.ne')) (bargmannModel (.principalOdd s hs)))) ∧
    (Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule su11LimitDiscretePosRep su11LimitDiscretePosRep_strongly_continuous
        su11LimitDiscretePosRep_isIrreducible) (bargmannModel (.discreteNeg 1 le_rfl)))) ∧
    (Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule su11LimitDiscreteNegRep su11LimitDiscreteNegRep_strongly_continuous
        su11LimitDiscreteNegRep_isIrreducible) (bargmannModel (.discretePos 1 le_rfl)))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n), Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11DiscretePosRep n hn) (su11DiscretePosRep_strongly_continuous n hn)
        (su11DiscretePosRep_isIrreducible n hn)) (bargmannModel (.discreteNeg n (by omega))))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n), Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11DiscreteNegRep n hn) (su11DiscreteNegRep_strongly_continuous n hn)
        (su11DiscreteNegRep_isIrreducible n hn)) (bargmannModel (.discretePos n (by omega))))) ∧
    (∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2), Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11ComplementaryRep σ hσ0 hσ1) (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1)
        (su11ComplementaryRep_isIrreducible hσ0 hσ1)) (bargmannModel (.complementary σ hσ0 hσ1)))) ∧
    -- (2) Exact concrete `SL(2, ℂ)` realizations across all 3 `SL2CUnitaryFamily` constructors
    (Nonempty (SL2CGKUnitaryEquiv
      (sl2cIrredToGKModule sl2cTrivialRep sl2cTrivialRep_strongly_continuous sl2cTrivialRep_isIrreducible)
      (sl2cGKModel .trivial))) ∧
    (∀ (n : ℕ) (ρ : ℝ) (hnρ : n = 0 → 0 ≤ ρ), Nonempty (SL2CGKUnitaryEquiv
      (sl2cIrredToGKModule (sl2cPrincipalSeriesRep (-2 * ρ) (n : ℤ))
        (sl2cPrincipalSeriesRep_strongly_continuous (-2 * ρ) (n : ℤ))
        (sl2cPrincipalSeriesRep_isTopologicallyIrreducible (-2 * ρ) (n : ℤ)))
      (sl2cGKModel (.principal n ρ hnρ)))) ∧
    (∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1), Nonempty (SL2CGKUnitaryEquiv
      (sl2cIrredToGKModule (sl2cComplementarySeriesRep σ hσ0 hσ1)
        (sl2cComplementarySeriesRep_strongly_continuous hσ0 hσ1)
        (sl2cComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1))
      (sl2cGKModel (.complementary σ hσ0 hσ1)))) ∧
    -- (3) Zero-momentum `PoincareCover` witness (`wignerZeroPrincipalSeriesRep 2 3`)
    ((snagCovariantMomentumPVM (wignerZeroPrincipalSeriesRep 2 3)
        (fun ψ => (wignerZeroPrincipalSeriesRep_strongly_continuous 2 3 ψ).comp continuous_poincareTrans)).E
        RegimeZero = 1) :=
  ⟨su11TrivialRep_realizes_trivial,
   fun s hs => su11PrincipalRep_even_realizes s hs,
   fun hs => su11PrincipalRep_odd_realizes _ hs,
   su11LimitDiscretePosRep_realizes_discreteNeg_one,
   su11LimitDiscreteNegRep_realizes_discretePos_one,
   fun n hn => su11DiscretePosRep_realizes_discreteNeg n hn,
   fun n hn => su11DiscreteNegRep_realizes_discretePos n hn,
   fun hσ0 hσ1 => su11ComplementaryRep_realizes hσ0 hσ1,
   sl2cTrivialRep_realizes_trivial,
   fun n ρ hnρ => sl2cPrincipalSeriesRep_realizes n ρ hnρ,
   fun hσ0 hσ1 => sl2cComplementarySeriesRep_realizes hσ0 hσ1,
   snag_regimeZero_eq_one_of_trans_trivial (wignerZeroPrincipalSeriesRep 2 3)
     (wignerZeroPrincipalSeriesRep_trans 2 3) _⟩

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
