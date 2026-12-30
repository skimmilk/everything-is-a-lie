/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardFreeDiracInstance

/-!
# General 4D Reeh–Schlieder Master Module (Standard Textbook Wightman Axioms)

Single entry module transitively importing the entire `StandardReehSchlieder` package:
- `SchwartzFrechet`: Fréchet completeness, Baire property, barrelledness (`BarrelledSpace ℂ TestFn4D`),
  Banach–Steinhaus multilinear joint continuity, and translation continuity / polynomial growth.
- `SchwartzBumpDensity`: Compactly supported smooth approximation and finite 4D lattice smooth
  partition of unity proving density of translated small-ball bumps in `TestFn4D`.
- `StandardWightmanAxioms`: Standard textbook `StandardWightmanField4D` (weak domain temperedness +
  global `*-algebra` vacuum cyclicity over all `TestFn4D`) and unconditional derivation of strong
  domain continuity, `n`-point joint continuity / seminorm bounds, and `htemp`.
- `StandardReehSchliederCore`: Discharging `hglob_dense` and proving
  `standardWightman_reeh_schlieder_master` (local `*-algebra` cyclicity for fields and adjoints,
  pure-field specialization for fields only, bounded-operator separability, and unbounded field
  separability).
- `StandardFreeScalarInstance`: Universal Fock sector norm bounds and non-vacuous
  `StandardWightmanField4D` instance for the 4D free massive Klein–Gordon field (`m > 0`).
- `StandardFreeDiracInstance`: Non-vacuous `StandardWightmanField4D` instance and all-pair
  spacelike anticommutativity for the 4D free massive Dirac field (`m > 0`).

This module instantiates `standardWightman_reeh_schlieder_master` directly on both 4D free massive
Klein–Gordon and 4D free massive Dirac, together with explicit non-vanishing unit-ball witnesses.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-- **Direct Instantiation of General 4D Reeh–Schlieder on 4D Free Massive Klein–Gordon (`m > 0`):**
Obtains local cyclicity for both fields-and-adjoints (`localPureStarFieldMonomials`) and fields-only
(`localPureFieldMonomials`), local separability for boundedly supported smeared fields, and an
explicit non-vanishing unit-ball state directly from `standardWightman_reeh_schlieder_master`. -/
theorem freeScalar_standard_reeh_schlieder_instantiation {m : ℝ} (hm : 0 < m)
    {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ
      (localPureStarFieldMonomials (freeScalarStandardWightmanField hm).toPureWightmanField4D 𝒪) :
      Set (BosonicFockHilbert m)) ∧
    Dense (Submodule.span ℂ
      (localPureFieldMonomials (freeScalarStandardWightmanField hm).toPureWightmanField4D 𝒪) :
      Set (BosonicFockHilbert m)) ∧
    (Bornology.IsBounded 𝒪 → ∀ f : TestFn4D, Function.support f ⊆ 𝒪 →
      (freeScalarStandardWightmanField hm).field 0 f
        ⟨(freeScalarStandardWightmanField hm).Ω, (freeScalarStandardWightmanField hm).Ω_mem_domain⟩ = 0 →
      (freeScalarStandardWightmanField hm).field 0 f = 0) ∧
    (∃ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 ∧
      0 < ‖((freeScalarStandardWightmanField hm).field 0 f
        ⟨(freeScalarStandardWightmanField hm).Ω, (freeScalarStandardWightmanField hm).Ω_mem_domain⟩ :
        BosonicFockHilbert m)‖) :=
  let hmst := standardWightman_reeh_schlieder_master (freeScalarStandardWightmanField hm) h𝒪_open h𝒪_ne
  let hpure := hmst.2.2.2 (freeScalarPureWightmanField_global_pure_cyclic hm)
  ⟨hmst.1, hpure.1,
   fun hbdd f hsupp hvac =>
     Exists.elim (exists_spacelike_open_ball_of_bounded hbdd) fun 𝒪' h𝒪' =>
       hmst.2.2.1 (Or.inl (freeScalarPureWightmanField_star_comm hm))
         𝒪' h𝒪'.1 h𝒪'.2.1 h𝒪'.2.2 false 0 f hsupp hvac,
   (freeScalar_reeh_schlieder_unit_ball_witness hm).2.2⟩

/-- **Direct Instantiation of General 4D Reeh–Schlieder on 4D Free Massive Dirac (`m > 0`):**
Obtains local `*-algebra` cyclicity (`localPureStarFieldMonomials`, fields and adjoints), local
separability for both `ψ_α(f)` and `ψ_α†(f)` on any bounded region `𝒪`, and an explicit unit-ball
test function with both `0 < ‖ψ_0(f) Ω‖` and `0 < ‖ψ_0†(f) Ω‖` directly from
`standardWightman_reeh_schlieder_master`. -/
theorem freeDirac_standard_reeh_schlieder_instantiation {m : ℝ} (hm : 0 < m)
    {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ
      (localPureStarFieldMonomials (freeDiracStandardWightmanField hm).toPureWightmanField4D 𝒪) :
      Set (FermionicFockHilbert m)) ∧
    (Bornology.IsBounded 𝒪 → ∀ (α : Fin 4) (f : TestFn4D), Function.support f ⊆ 𝒪 →
      ((freeDiracStandardWightmanField hm).field α f
        ⟨(freeDiracStandardWightmanField hm).Ω, (freeDiracStandardWightmanField hm).Ω_mem_domain⟩ = 0 →
        (freeDiracStandardWightmanField hm).field α f = 0) ∧
      ((freeDiracStandardWightmanField hm).fieldAdj α f
        ⟨(freeDiracStandardWightmanField hm).Ω, (freeDiracStandardWightmanField hm).Ω_mem_domain⟩ = 0 →
        (freeDiracStandardWightmanField hm).fieldAdj α f = 0)) ∧
    (∃ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 ∧
      0 < ‖((freeDiracStandardWightmanField hm).field 0 f
        ⟨(freeDiracStandardWightmanField hm).Ω, (freeDiracStandardWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖ ∧
      0 < ‖((freeDiracStandardWightmanField hm).fieldAdj 0 f
        ⟨(freeDiracStandardWightmanField hm).Ω, (freeDiracStandardWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖) :=
  let hmst := standardWightman_reeh_schlieder_master (freeDiracStandardWightmanField hm) h𝒪_open h𝒪_ne
  ⟨hmst.1,
   fun hbdd α f hsupp =>
     Exists.elim (exists_spacelike_open_ball_of_bounded hbdd) fun 𝒪' h𝒪' =>
       ⟨fun hvac => hmst.2.2.1 (Or.inr (freeDiracPureWightmanField_star_anticomm hm))
          𝒪' h𝒪'.1 h𝒪'.2.1 h𝒪'.2.2 false α f hsupp hvac,
        fun hvac => hmst.2.2.1 (Or.inr (freeDiracPureWightmanField_star_anticomm hm))
          𝒪' h𝒪'.1 h𝒪'.2.1 h𝒪'.2.2 true α f hsupp hvac⟩,
   (freeDirac_reeh_schlieder_unit_ball_witness hm).2.2⟩

/-- **Non-Vacuous Unit-Ball Bundle for 4D Free Massive Klein–Gordon and Free Massive Dirac (`m > 0`):**
Demonstrates both concrete infinite-dimensional instances of `StandardWightmanField4D` satisfying
all hypotheses of `standardWightman_reeh_schlieder_master` on `Metric.ball 0 1`. -/
theorem standard_reeh_schlieder_free_models_unit_ball_bundle {m : ℝ} (hm : 0 < m) :
    Nonempty (StandardWightmanField4D scalarSpinorRep (BosonicFockHilbert m)) ∧
    Nonempty (StandardWightmanField4D diracSpinorRep4D (FermionicFockHilbert m)) ∧
    Dense (Submodule.span ℂ
      (localPureFieldMonomials (freeScalarStandardWightmanField hm).toPureWightmanField4D
        (Metric.ball (0 : Momentum) 1)) : Set (BosonicFockHilbert m)) ∧
    Dense (Submodule.span ℂ
      (localPureStarFieldMonomials (freeDiracStandardWightmanField hm).toPureWightmanField4D
        (Metric.ball (0 : Momentum) 1)) : Set (FermionicFockHilbert m)) :=
  have hball_ne : (Metric.ball (0 : Momentum) 1).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  ⟨⟨freeScalarStandardWightmanField hm⟩, ⟨freeDiracStandardWightmanField hm⟩,
   (freeScalar_standard_reeh_schlieder_instantiation hm Metric.isOpen_ball hball_ne).2.1,
   (freeDirac_standard_reeh_schlieder_instantiation hm Metric.isOpen_ball hball_ne).1⟩

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
