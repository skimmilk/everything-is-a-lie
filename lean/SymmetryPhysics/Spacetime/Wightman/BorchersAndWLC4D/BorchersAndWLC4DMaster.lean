/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCBase4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCForward4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCConverseAndIff4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.NonLocalWLCAnnihil4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.NonLocalWLCField4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.NonLocalWLCWitness4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.MultiFieldBackground4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersReehSchliederAndJost4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersPartitionOfUnity4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.StrictLocalityWLC4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersSharedCPT4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersWordSwap4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersMutualLocality4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersTheorem4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.DerivativeFieldWitness4D

/-!
# Master Module: 4D Jost `WLC ⟺ CPT` Biconditional & 4D Borchers Equivalence Class Theorem

Unifies the two axiomatic pillars proved unconditionally on top of `StandardWightmanField4D`
(with zero added analytic-continuation, nuclear-theorem, or locality hypotheses):

## Part A — Jost's Full Biconditional (`WLC ⟺ CPT`)
1. `WeakLocalCommutativity4D` & `WeakLocalCommutativityNearJost4D`: exact weak local commutativity
   for all mixed words of fields and adjoints on all real Jost points (or on a real open
   neighborhood of a single Jost point).
2. `weakLocalCommutativity_of_locality` & `weakLocalCommutativity_of_strictLocality`: full
   spacelike locality implies `WeakLocalCommutativity4D`.
3. `cpt_implies_wlc_4d` & `cpt_on_domain_implies_wlc_4d` (Jost's Converse): existence of an
   antiunitary CPT operator fixing `Ω` and transforming fields/adjoints implies WLC (no locality
   hypothesis).
4. `wlc_implies_cpt_4d` (Jost's Forward Theorem): `WeakLocalCommutativity4D` alone constructs the
   unique antiunitary CPT operator `Θ : H ≃ₗᵢ⋆[ℂ] H` with `Θ Ω = Ω`, `Θ U(a, A) = U(-a, A) Θ`,
   exact mixed field/adjoint CPT transformation, and `Θ² = 1` (bosons) / `Θ² = (-1)^F` (fermions).
5. `jost_wlc_iff_cpt_4d`: full 4-way biconditional linking `WeakLocalCommutativity4D`,
   `WeakLocalCommutativityNearJost4D`, existence of `IsCPTOperatorOn4D`, and existence of a unique
   `IsCPTOperatorOn4D` with `Θ² = (-1)^F`.
6. Witnesses:
   - `nonlocal_wlc_cpt_strict_separation_4d`: concrete 4D `StandardWightmanField4D` satisfying WLC
     and CPT while failing full spacelike locality (strict separation; note that this direct-sum
     two-copy Fock witness has a 2D translation-invariant vacuum subspace, which is permitted since
     `StandardWightmanField4D` does not assume vacuum uniqueness).
   - `freeScalar_and_freeDirac_jost_wlc_cpt_4d`: both 4D free massive Klein–Gordon scalar and 4D
     free massive Dirac fields satisfy both sides of the biconditional.

## Part B — 4D Borchers Equivalence Class Theorem
1. `RelativelyLocal4D`: graded spacelike commutation/anticommutation on `StrictSpacelikeSeparated`
   test functions for fields sharing `(H, U, Ω, 𝒟)`.
2. `borchers_shared_cpt_on_borchers` & `borchers_shared_cpt_joint_system`: if `φ` is cyclic and
   local and `ψ` is relatively local to `φ`, then the joint system `(φ, ψ)` satisfies WLC and
   shares the unique antiunitary CPT operator `Θ` of `φ`.
3. `borchers_mutual_locality_same_parity` & `borchers_self_locality_same_parity`: if `φ` is cyclic
   and local and `ψ₁, ψ₂` are relatively local to `φ`, then `ψ₁` and `ψ₂` are mutually spacelike
   local (and each `ψ` is self-local).
4. `borchersClass4D_equivalence` & `borchersClass4D_shared_cpt`: `BorchersClassRel bg` is an exact
   `Equivalence` relation (reflexive, symmetric, transitive) on `CyclicLocalFieldOn bg`, and every
   Borchers class shares a single unique antiunitary CPT operator `Θ`. (Vacuum cyclicity is
   essential: `:φ²:` is local and relatively local to free `φ`, yet lacks vacuum cyclicity and
   cannot serve as the middle field in transitivity.)
5. `freeScalar_and_deriv_borchers_class_4d`: concrete 4D witness instantiating `φ` and its
   contravariant vector derivative field `∂^μ φ` (`vectorSpinorRep`, `parity = 2`), proving
   vacuum cyclicity via the Klein–Gordon equation, relative locality, self-locality, non-triviality,
   and shared CPT transformation under `φ`'s `Θ` with the explicit `-1` sign (`∂_μ(-x) = -∂_μ`).

## Scope
- Asymptotic S-matrix equality `S(ψ) = S(φ)` for fields in the same Borchers equivalence class
  requires Haag–Ruelle scattering theory and remains open.
- `directSumSpinorRep` combines same-parity representations (`Even ρ₁.parity ↔ Even ρ₂.parity`)
  because `SpinorRep.map_neg_one` enforces pure spin parity; among cyclic fields,
  `borchersClass4D_equivalence` is completely parity-unrestricted, whereas non-cyclic bosonic
  fields in a fermionic theory (such as bilinear currents `:ψ̄ γ_μ ψ:`) would use a `ℤ₂`-graded
  spinor representation extension.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

/-- **Master Theorem A — 4D Jost `WLC ⟺ CPT` Biconditional:**
Re-exports `jost_wlc_iff_cpt_4d` together with the bosonic/fermionic `Θ²` law from
`wlc_implies_cpt_4d` for any `StandardWightmanField4D` (with zero locality hypothesis). -/
theorem master_jost_wlc_iff_cpt_4d {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ) :
    (WeakLocalCommutativity4D F ↔ ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, IsCPTOperatorOn4D F Θ) ∧
    (WeakLocalCommutativity4D F ↔ ∃! Θ : H ≃ₗᵢ⋆[ℂ] H, IsCPTOperatorOn4D F Θ) ∧
    (WeakLocalCommutativity4D F ↔ ∃ Θ : H →ₗᵢ⋆[ℂ] H, IsCPTIsometryOn4D F Θ) ∧
    (WeakLocalCommutativityNearJost4D F ↔ WeakLocalCommutativity4D F) ∧
    (WeakLocalCommutativity4D F →
      ∃ Θ : H ≃ₗᵢ⋆[ℂ] H,
        IsCPTOperatorOn4D F Θ ∧
        (Even ρ.parity → ∀ v : H, Θ (Θ v) = v) ∧
        (Odd ρ.parity → ∀ w : BorchersWord d,
          Θ (Θ (evalPureStarWord F.toPureWightmanField4D w : H)) =
            ((-1 : ℂ) ^ w.length) • (evalPureStarWord F.toPureWightmanField4D w : H))) := by
  have hiff := jost_wlc_iff_cpt_4d F hρ
  refine ⟨hiff.1, hiff.2.1, hiff.2.2.1, hiff.2.2.2, fun hwlc => ?_⟩
  have hfwd := wlc_implies_cpt_4d F hρ hwlc
  exact ⟨cptOpOfWLC F hρ hwlc, ⟨hfwd.2.1, hfwd.2.2.1, hfwd.2.2.2.1⟩, hfwd.2.2.2.2.1, hfwd.2.2.2.2.2⟩

/-- **Master Theorem B — 4D Borchers Equivalence Class & Shared-CPT Theorem:**
Packages reflexivity, symmetry, transitivity (`borchersClass4D_equivalence`) and shared antiunitary
CPT invariance (`borchersClass4D_shared_cpt`) on `CyclicLocalFieldOn bg`. -/
theorem master_borchers_equivalence_class_4d {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (bg : WightmanBackground4D H) :
    Equivalence (BorchersClassRel bg) ∧
    ∀ (F G : CyclicLocalFieldOn bg), BorchersClassRel bg F G →
      (Even F.ρ.parity ↔ Even G.ρ.parity) →
      let FF := F.field.toStandardWightmanField4D F.cyclic
      let FG := G.field.toStandardWightmanField4D G.cyclic
      let hwlcF : WeakLocalCommutativity4D FF := weakLocalCommutativity_of_strictLocality FF F.hρ
        ((relativelyLocal4D_self_iff_strictLocal F.field F.cyclic).mp F.self_local)
      let hwlcG : WeakLocalCommutativity4D FG := weakLocalCommutativity_of_strictLocality FG G.hρ
        ((relativelyLocal4D_self_iff_strictLocal G.field G.cyclic).mp G.self_local)
      IsCPTOperatorOn4D FG (cptOpOfWLC FF F.hρ hwlcF) ∧
      ∀ v : H, cptOpOfWLC FF F.hρ hwlcF v = cptOpOfWLC FG G.hρ hwlcG v :=
  ⟨borchersClass4D_equivalence bg, fun F G hrel hpar => borchersClass4D_shared_cpt bg F G hrel hpar⟩

end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
