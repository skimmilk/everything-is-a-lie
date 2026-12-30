/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardReehSchliederCore
import SymmetryPhysics.Spacetime.Wightman.PureWightmanSpinStatistics4D

/-!
# Unconditional Operator-Level 4D Spin–Statistics from Standard Wightman Axioms

Combines the pure-Wightman 4D Spin–Statistics theorem (`PureWightmanSpinStatistics4D`: SNAG +
2-point BHW + shrinking-bump locality) with the general 4D Reeh–Schlieder theorem from standard
textbook Streater–Wightman axioms (`StandardReehSchliederCore`: strong domain continuity, compact
support density in `TestFn4D`, and unbounded `*-algebra` field separability) to prove:

1. **Operator-Level Vanishing on `F.domain` for ALL `f : TestFn4D`:**
   For every `F : StandardWightmanField4D ρ H` with `IsHolomorphicSpinorRep ρ`, wrong statistics
   (`Even ρ.parity ∧ PureStarOpSpacelikeAnticomm` or `Odd ρ.parity ∧ PureStarOpSpacelikeComm`,
   including all `(j₁, j₂)` spinors `generalSpinorRep n₁ n₂`) forces
   `F.field α f = 0 ∧ F.fieldAdj α f = 0` on all of `F.domain` for every `α : Fin d` and every
   Schwartz test function `f : TestFn4D` (not merely compactly supported ones).
2. **Hilbert-Space Collapse:**
   Every non-empty Borchers word in `localPureStarFieldMonomials F Set.univ` vanishes, forcing
   `Submodule.span ℂ {F.Ω} = ⊤`, `Module.rank ℂ H = 1`, `Module.finrank ℂ H = 1`, and
   `¬ (2 ≤ Module.rank ℂ H)`. Consequently, no non-trivial 4D Wightman theory (with either a
   non-zero field operator or a state outside `ℂ ∙ F.Ω`) can satisfy wrong statistics.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Locality Implications and Dense Extension from Compact Support -/

section CoreHelpers
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- All-pair spacelike commutativity on `F.domain` implies `PureOpSpacelikeComm`. -/
lemma pureOpSpacelikeComm_of_star {F : PureWightmanField4D ρ H}
    (hcomm : PureStarOpSpacelikeComm F) : PureOpSpacelikeComm F :=
  fun α β f g hsep ψ => hcomm false true α β f g hsep ψ

/-- All-pair spacelike anticommutativity on `F.domain` implies `PureOpSpacelikeAnticomm`. -/
lemma pureOpSpacelikeAnticomm_of_star {F : PureWightmanField4D ρ H}
    (hanti : PureStarOpSpacelikeAnticomm F) : PureOpSpacelikeAnticomm F :=
  fun α β f g hsep ψ => hanti false true α β f g hsep ψ

/-- Any field or adjoint operator of a `StandardWightmanField4D` that vanishes on all compactly
supported Schwartz test functions vanishes on all of `TestFn4D`. -/
lemma pureFieldOrAdj_eq_zero_of_compactSupport_zero (F : StandardWightmanField4D ρ H)
    (b : Bool) (α : Fin d)
    (hcomp : ∀ g : TestFn4D, HasCompactSupport (⇑g) →
      pureFieldOrAdj F.toPureWightmanField4D b α g = 0) :
    ∀ f : TestFn4D, pureFieldOrAdj F.toPureWightmanField4D b α f = 0 := by
  intro f
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  have hzero : (fun g : TestFn4D => (pureFieldOrAdj F.toPureWightmanField4D b α g ψ : H)) =
      fun _ => (0 : H) :=
    Continuous.ext_on dense_hasCompactSupport_testFn4D
      (F.pureFieldOrAdj_domain_continuous b α ψ) continuous_const fun g hg => by
        rw [hcomp g hg, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  exact congr_fun hzero f

/-- If a `StandardWightmanField4D` satisfies all-pair spacelike commutativity or anticommutativity
and every smeared field and adjoint annihilates the vacuum, then every smeared field and adjoint
vanishes identically on `F.domain` for all `f : TestFn4D`. -/
theorem standardWightman_operator_zero_of_vac_zero (F : StandardWightmanField4D ρ H)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D ∨
            PureStarOpSpacelikeAnticomm F.toPureWightmanField4D)
    (hvac : ∀ (α : Fin d) (f : TestFn4D),
      F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0 := by
  have hcomp_zero : ∀ (b : Bool) (α : Fin d) (g : TestFn4D), HasCompactSupport (⇑g) →
      pureFieldOrAdj F.toPureWightmanField4D b α g = 0 := by
    intro b α g hg
    have hbdd : Bornology.IsBounded (Function.support (⇑g)) :=
      hg.isBounded.subset (subset_tsupport (⇑g))
    obtain ⟨𝒪', h𝒪'_open, h𝒪'_ne, hsp⟩ := exists_spacelike_open_ball_of_bounded hbdd
    have hvac_b : pureFieldOrAdj F.toPureWightmanField4D b α g ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
      cases b
      · exact (hvac α g).1
      · exact (hvac α g).2
    exact standardWightman_reeh_schlieder_star_field_separability F hloc h𝒪'_open h𝒪'_ne hsp
      b α Set.Subset.rfl hvac_b
  intro α f
  exact ⟨pureFieldOrAdj_eq_zero_of_compactSupport_zero F false α (hcomp_zero false α) f,
    pureFieldOrAdj_eq_zero_of_compactSupport_zero F true α (hcomp_zero true α) f⟩

/-! ### Section 2: Unconditional Operator-Level 4D Spin–Statistics on `F.domain` -/

/-- **Unconditional Operator-Level 4D Spin–Statistics Theorem (Bosons):**
For any `F : StandardWightmanField4D ρ H` transforming in a holomorphic bosonic spinor
representation (`IsHolomorphicSpinorRep ρ`, `Even ρ.parity`), all-pair spacelike anticommutativity
(`PureStarOpSpacelikeAnticomm`) forces `F.field α f = 0 ∧ F.fieldAdj α f = 0` on all of `F.domain`
for every component `α : Fin d` and every Schwartz test function `f : TestFn4D`. -/
theorem standardWightman_spin_statistics_boson (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (heven : Even ρ.parity)
    (hanti : PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0 :=
  standardWightman_operator_zero_of_vac_zero F (Or.inr hanti)
    (spin_statistics_4d_from_pure_wightman_boson hρ F.toPureWightmanField4D heven
      (pureOpSpacelikeAnticomm_of_star hanti))

/-- **Unconditional Operator-Level 4D Spin–Statistics Theorem (Fermions):**
For any `F : StandardWightmanField4D ρ H` transforming in a holomorphic fermionic spinor
representation (`IsHolomorphicSpinorRep ρ`, `Odd ρ.parity`), all-pair spacelike commutativity
(`PureStarOpSpacelikeComm`) forces `F.field α f = 0 ∧ F.fieldAdj α f = 0` on all of `F.domain`
for every component `α : Fin d` and every Schwartz test function `f : TestFn4D`. -/
theorem standardWightman_spin_statistics_fermion (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (hodd : Odd ρ.parity)
    (hcomm : PureStarOpSpacelikeComm F.toPureWightmanField4D) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0 :=
  standardWightman_operator_zero_of_vac_zero F (Or.inl hcomm)
    (spin_statistics_4d_from_pure_wightman_fermion hρ F.toPureWightmanField4D hodd
      (pureOpSpacelikeComm_of_star hcomm))

/-- Pointwise domain-vector formulation of bosonic operator-level Spin–Statistics. -/
theorem standardWightman_spin_statistics_boson_apply (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (heven : Even ρ.parity)
    (hanti : PureStarOpSpacelikeAnticomm F.toPureWightmanField4D)
    (α : Fin d) (f : TestFn4D) (ψ : F.domain) :
    F.field α f ψ = 0 ∧ F.fieldAdj α f ψ = 0 := by
  have ⟨h1, h2⟩ := standardWightman_spin_statistics_boson hρ F heven hanti α f
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- Pointwise domain-vector formulation of fermionic operator-level Spin–Statistics. -/
theorem standardWightman_spin_statistics_fermion_apply (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (hodd : Odd ρ.parity)
    (hcomm : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (α : Fin d) (f : TestFn4D) (ψ : F.domain) :
    F.field α f ψ = 0 ∧ F.fieldAdj α f ψ = 0 := by
  have ⟨h1, h2⟩ := standardWightman_spin_statistics_fermion hρ F hodd hcomm α f
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩

end CoreHelpers

/-- **Unconditional Operator-Level 4D Spin–Statistics Theorem (General `(j₁, j₂)` Spinors):**
Covers every finite-dimensional spinor representation `generalSpinorRep n₁ n₂` directly from
`StandardWightmanField4D`, forcing `F.field α f = 0 ∧ F.fieldAdj α f = 0` for all `α` and all
`f : TestFn4D` under wrong statistics. -/
theorem standardWightman_spin_statistics_general {n₁ n₂ : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D (generalSpinorRep n₁ n₂) H)
    (hwrong : (Even (n₁ + n₂) ∧ PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) ∨
              (Odd (n₁ + n₂) ∧ PureStarOpSpacelikeComm F.toPureWightmanField4D)) :
    ∀ (α : Fin (2 ^ n₁ * 2 ^ n₂)) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0 := by
  rcases hwrong with ⟨heven, hanti⟩ | ⟨hodd, hcomm⟩
  · exact standardWightman_spin_statistics_boson (isHolomorphicSpinorRep_general n₁ n₂) F
      (by rwa [generalSpinorRep_parity]) hanti
  · exact standardWightman_spin_statistics_fermion (isHolomorphicSpinorRep_general n₁ n₂) F
      (by rwa [generalSpinorRep_parity]) hcomm

/-! ### Section 3: Hilbert-Space Collapse and Non-Triviality Obstructions -/

section HilbertCollapse
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If every smeared field and adjoint vanishes identically on `F.domain`, then every non-empty
Borchers word evaluated on the vacuum equals `0`. -/
lemma evalPureStarWord_eq_zero_of_nonempty (F : StandardWightmanField4D ρ H)
    (hzero : ∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) :
    ∀ w : List (Bool × Fin d × TestFn4D), w ≠ [] →
      evalPureStarWord F.toPureWightmanField4D w = 0 := by
  intro w hw
  cases w with
  | nil => exact absurd rfl hw
  | cons p ps =>
    rcases p with ⟨b, α, f⟩
    simp only [evalPureStarWord]
    cases b
    · simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, (hzero α f).1, LinearMap.zero_apply]
    · simp only [pureFieldOrAdj, ↓reduceIte, (hzero α f).2, LinearMap.zero_apply]

/-- **Hilbert-Space Collapse from Vanishing Field Operators:**
If `F.field α f = 0 ∧ F.fieldAdj α f = 0` for all `α, f`, then every non-empty monomial in
`localPureStarFieldMonomials F Set.univ` equals `0`, the cyclic span equals the closed 1D line
`Submodule.span ℂ {F.Ω}`, and therefore `H` collapses to a 1-dimensional Hilbert space:
`∀ v : H, v ∈ Submodule.span ℂ {F.Ω}`, `Module.rank ℂ H = 1`, `Module.finrank ℂ H = 1`, and
`¬ (2 ≤ Module.rank ℂ H)`. -/
theorem standardWightman_hilbert_collapse_of_field_zero (F : StandardWightmanField4D ρ H)
    (hzero : ∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) :
    (∀ w : List (Bool × Fin d × TestFn4D), w ≠ [] →
      evalPureStarWord F.toPureWightmanField4D w = 0) ∧
    (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D Set.univ) =
      Submodule.span ℂ {F.Ω}) ∧
    (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
    Module.rank ℂ H = 1 ∧
    Module.finrank ℂ H = 1 ∧
    ¬ (2 ≤ Module.rank ℂ H) := by
  have hnonempty : ∀ w : List (Bool × Fin d × TestFn4D), w ≠ [] →
      evalPureStarWord F.toPureWightmanField4D w = 0 :=
    evalPureStarWord_eq_zero_of_nonempty F hzero
  have hspan_eq :
      Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D Set.univ) =
        Submodule.span ℂ {F.Ω} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨w, _, rfl⟩
      cases w with
      | nil => exact Submodule.subset_span (Set.mem_singleton F.Ω)
      | cons p ps =>
        rw [hnonempty (p :: ps) (List.cons_ne_nil p ps), ZeroMemClass.coe_zero]
        exact Submodule.zero_mem _
    · rintro _ rfl
      exact Submodule.subset_span ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  have hclosed : IsClosed (Submodule.span ℂ ({F.Ω} : Set H) : Set H) :=
    Submodule.closed_of_finiteDimensional (Submodule.span ℂ ({F.Ω} : Set H))
  have hdense_line : Dense (Submodule.span ℂ ({F.Ω} : Set H) : Set H) := by
    simpa only [hspan_eq] using F.vacuum_cyclic
  have hall : ∀ v : H, v ∈ Submodule.span ℂ ({F.Ω} : Set H) := by
    intro v
    have hcl : (Submodule.span ℂ ({F.Ω} : Set H) : Set H) = Set.univ := by
      rw [← hclosed.closure_eq, hdense_line.closure_eq]
    have hv : v ∈ (Set.univ : Set H) := trivial
    rwa [← hcl] at hv
  have hinner_Ω : ⟪F.Ω, F.Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, F.Ω_norm]; simp
  have hrep : ∀ v : H, ⟪F.Ω, v⟫_ℂ • F.Ω = v := fun v => by
    rcases Submodule.mem_span_singleton.mp (hall v) with ⟨c, rfl⟩
    rw [inner_smul_right, hinner_Ω, mul_one]
  let e : ℂ ≃ₗ[ℂ] H :=
    { toFun := fun c => c • F.Ω
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ F.Ω
      map_smul' := fun c₁ c₂ => smul_assoc c₁ c₂ F.Ω
      invFun := fun v => ⟪F.Ω, v⟫_ℂ
      left_inv := fun c => by dsimp only; rw [inner_smul_right, hinner_Ω, mul_one]
      right_inv := hrep }
  have hrank : Module.rank ℂ H = 1 := by
    have hlift := e.lift_rank_eq
    rw [Module.rank_self, Cardinal.lift_one, Cardinal.lift_id'] at hlift
    exact hlift.symm
  have hfinrank : Module.finrank ℂ H = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  have hnot_two : ¬ (2 ≤ Module.rank ℂ H) := by
    rw [hrank]
    norm_num
  exact ⟨hnonempty, hspan_eq, hall, hrank, hfinrank, hnot_two⟩

/-- **Bosonic Spin–Statistics Hilbert-Space Collapse:**
Wrong statistics for a holomorphic bosonic `StandardWightmanField4D` collapses `H` to `ℂ ∙ F.Ω`. -/
theorem standardWightman_spin_statistics_boson_collapse (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (heven : Even ρ.parity)
    (hanti : PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) :
    (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
    Module.rank ℂ H = 1 ∧
    Module.finrank ℂ H = 1 ∧
    ¬ (2 ≤ Module.rank ℂ H) :=
  let hc := standardWightman_hilbert_collapse_of_field_zero F
    (standardWightman_spin_statistics_boson hρ F heven hanti)
  ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

/-- **Fermionic Spin–Statistics Hilbert-Space Collapse:**
Wrong statistics for a holomorphic fermionic `StandardWightmanField4D` collapses `H` to `ℂ ∙ F.Ω`. -/
theorem standardWightman_spin_statistics_fermion_collapse (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (hodd : Odd ρ.parity)
    (hcomm : PureStarOpSpacelikeComm F.toPureWightmanField4D) :
    (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
    Module.rank ℂ H = 1 ∧
    Module.finrank ℂ H = 1 ∧
    ¬ (2 ≤ Module.rank ℂ H) :=
  let hc := standardWightman_hilbert_collapse_of_field_zero F
    (standardWightman_spin_statistics_fermion hρ F hodd hcomm)
  ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

/-- **No Non-Trivial Bosonic Wightman Theory Satisfies Spacelike Anticommutativity:**
Any `StandardWightmanField4D` with a non-vanishing field/adjoint operator or a state outside
`ℂ ∙ F.Ω` (equivalently `2 ≤ Module.rank ℂ H`) cannot satisfy `PureStarOpSpacelikeAnticomm`
when `Even ρ.parity`. -/
theorem standardWightman_boson_not_anticomm_of_nontrivial (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (heven : Even ρ.parity)
    (hnt : (∃ (α : Fin d) (f : TestFn4D), F.field α f ≠ 0 ∨ F.fieldAdj α f ≠ 0) ∨
           (∃ v : H, v ∉ Submodule.span ℂ {F.Ω}) ∨
           (2 ≤ Module.rank ℂ H)) :
    ¬ PureStarOpSpacelikeAnticomm F.toPureWightmanField4D := by
  intro hanti
  have hzero := standardWightman_spin_statistics_boson hρ F heven hanti
  have hcol := standardWightman_spin_statistics_boson_collapse hρ F heven hanti
  rcases hnt with ⟨α, f, hne⟩ | ⟨v, hv⟩ | hrank
  · rcases hne with h1 | h2
    · exact h1 (hzero α f).1
    · exact h2 (hzero α f).2
  · exact hv (hcol.1 v)
  · exact hcol.2.2.2 hrank

/-- **No Non-Trivial Fermionic Wightman Theory Satisfies Spacelike Commutativity:**
Any `StandardWightmanField4D` with a non-vanishing field/adjoint operator or a state outside
`ℂ ∙ F.Ω` (equivalently `2 ≤ Module.rank ℂ H`) cannot satisfy `PureStarOpSpacelikeComm`
when `Odd ρ.parity`. -/
theorem standardWightman_fermion_not_comm_of_nontrivial (hρ : IsHolomorphicSpinorRep ρ)
    (F : StandardWightmanField4D ρ H) (hodd : Odd ρ.parity)
    (hnt : (∃ (α : Fin d) (f : TestFn4D), F.field α f ≠ 0 ∨ F.fieldAdj α f ≠ 0) ∨
           (∃ v : H, v ∉ Submodule.span ℂ {F.Ω}) ∨
           (2 ≤ Module.rank ℂ H)) :
    ¬ PureStarOpSpacelikeComm F.toPureWightmanField4D := by
  intro hcomm
  have hzero := standardWightman_spin_statistics_fermion hρ F hodd hcomm
  have hcol := standardWightman_spin_statistics_fermion_collapse hρ F hodd hcomm
  rcases hnt with ⟨α, f, hne⟩ | ⟨v, hv⟩ | hrank
  · rcases hne with h1 | h2
    · exact h1 (hzero α f).1
    · exact h2 (hzero α f).2
  · exact hv (hcol.1 v)
  · exact hcol.2.2.2 hrank

end HilbertCollapse

/-- **General `(j₁, j₂)` Spinor Spin–Statistics Hilbert-Space Collapse:** -/
theorem standardWightman_spin_statistics_general_collapse {n₁ n₂ : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D (generalSpinorRep n₁ n₂) H)
    (hwrong : (Even (n₁ + n₂) ∧ PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) ∨
              (Odd (n₁ + n₂) ∧ PureStarOpSpacelikeComm F.toPureWightmanField4D)) :
    (∀ v : H, v ∈ Submodule.span ℂ {F.Ω}) ∧
    Module.rank ℂ H = 1 ∧
    Module.finrank ℂ H = 1 ∧
    ¬ (2 ≤ Module.rank ℂ H) :=
  let hc := standardWightman_hilbert_collapse_of_field_zero F
    (standardWightman_spin_statistics_general F hwrong)
  ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

end
end SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics
