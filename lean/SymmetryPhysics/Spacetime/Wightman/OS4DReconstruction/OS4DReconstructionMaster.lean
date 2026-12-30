/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.WightmanClusterUniqueness
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarWitness

/-!
# 4D Wightman Cluster–Vacuum Equivalence and Osterwalder–Schrader Reconstruction Master

Master entry point exporting two bodies of machine-checked 4D Wightman / Osterwalder–Schrader
results:

1. **Unconditional 4D Wightman Spacelike Cluster Property ↔ Unique Translation-Invariant Vacuum
   (`wightman_cluster_uniqueness_master`):**
   - States `SatisfiesSpacelikeCluster` directly on all mixed-word Wightman distributions `W` and
     `HasUniqueVacuum` as uniqueness of the vacuum ray among ALL translation-invariant vectors
     (not merely Poincaré-invariant ones).
   - Proves BOTH directions unconditionally with NO mass-gap assumption (`cluster_implies_unique_vacuum`,
     `unique_vacuum_implies_cluster`) for every `StandardWightmanField4D ρ H` with strongly
     continuous `SL(2, ℂ)` action via Lorentz-boost Tonelli disintegration and 1D Riemann–Lebesgue.
   - Proves Streater–Wightman Theorem 3-7 with cluster (`wightman_reconstruction_with_cluster`) and
     verifies concrete bosonic (`freeScalarStandardWightmanField hm`) and fermionic
     (`freeDiracStandardWightmanField hm`) massive witnesses (`m > 0`).

2. **4D Scalar Osterwalder–Schrader 1975 Axioms, Unconditional OS Hilbert/Semigroup Construction,
   Conditional OS-to-Wightman Bridge Given Tube Continuation, and 4D Free Massive Scalar Witness
   (`os4d_reconstruction_master`):**
   - **Axioms (`OSSchwingerSystem4D`):** `(E0)` temperedness + vacuum normalization, `(E0')` exact
     OS 1975 linear growth condition (factorial constant bound AND a single fixed per-factor
     Schwartz seminorm order `s` independent of `n`, giving total order `s · n`), `(E1)` 4D
     Euclidean `ISO(4)` invariance, `(E2)` all-`n` unordered OS reflection positivity, `(E3)` full
     `Equiv.Perm (Fin n)` symmetry, and optional `(E4)` `SatisfiesEuclideanCluster`.
     *(Axiom domain note: `OSSchwingerSystem4D` is stated on all of `𝒮(ℝ^{4n})` with unordered
     positive-time reflection positivity, which is strictly stronger than OS 1975's coinciding-point
     vanishing test space `𝒮₀(ℝ^{4n})` and strictly ordered times `0 < t₁ < … < tₙ`.)*
   - **Unconditional OS Hilbert Space and Semigroup:** From `(E1)` and `(E2)` alone (no extra
     hypotheses), constructs the OS Hilbert space `OSHilbert E`, unit vacuum `osVac E`, strongly
     continuous 3D spatial translation unitaries `osSpaceU E`, and self-adjoint positive contraction
     semigroup `osTimeT E` (`‖osTimeT E t ht‖ ≤ 1`, strong right-continuity at `0⁺`, commuting
     with `osSpaceU E`).
   - **Conditional 4D OS-to-Wightman Bridge Given Tube Continuation (`OS4DTubeContinuation`):**
     Given any `C : OS4DTubeContinuation E` coupling `E.S` to Minkowski boundary-value distributions
     `C.W` at EVERY `n : ℕ` via `tubeLaplace`, reconstructs `F : StandardWightmanField4D scalarSpinorRep`
     with `PureStarOpSpacelikeComm`, Reeh–Schlieder local cyclicity, Dynamical CPT (`Θ² = 1`), and
     `SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F`.
   - **Concrete Non-Vacuous 4D Witness (`freeEuclidScalar_os4d_witness hm`):** Instantiates
     `OSSchwingerSystem4D`, `(E4)` `SatisfiesEuclideanCluster`, non-zero 2-point function, and
     concrete all-`n` `OS4DTubeContinuation` on the 4D free massive Euclidean scalar field (`m > 0`).

**Companion Unconditional Theorem & Non-Overclaiming Scope Note:**
The conditional bridge packaged in this file takes `OS4DTubeContinuation E` as an explicit input.
Deriving `OS4DTubeContinuation E` unconditionally from `(E0)`, `(E0')`, `(E1)`, `(E2)`, `(E3)`
alone for an arbitrary 4D Euclidean Schwinger system `E : OSSchwingerSystem4D` is proved in the
companion module `OS4DAnalyticContinuation/OS4DUnconditionalMaster.lean`
(`os4d_tube_continuation_of_axioms` and `os4d_unconditional_1975_reconstruction`). The free massive
scalar witness proves non-vacuous satisfiability of the axioms and bridge in 4D, not existence of
an interacting 4D quantum field theory.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace

noncomputable section

/-- **Master Theorem 1 — 4D Wightman Distributional Spacelike Cluster ↔ Unique Translation-Invariant
Vacuum Ray (No Mass Gap):**
Combines:
1. Unconditional equivalence `SatisfiesSpacelikeCluster (toWightmanDistSystem F) ↔ HasUniqueVacuum F`
   for every `StandardWightmanField4D ρ H` with strongly continuous `SL(2, ℂ)` action;
2. Streater–Wightman Theorem 3-7 with cluster (`SatisfiesSpacelikeCluster S ↔ HasUniqueVacuum
   (reconstructStandardWightmanField S)`) whenever `Continuous ρ.toRealRep`;
3. Concrete massive bosonic (`freeScalarStandardWightmanField hm`) and fermionic
   (`freeDiracStandardWightmanField hm`) witnesses for all `m > 0`. -/
theorem wightman_cluster_uniqueness_master :
    (∀ {d : ℕ} {ρ : SpinorRep d} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (F : StandardWightmanField4D ρ H),
      (∀ ψ : H, Continuous fun A : SL2C => F.U ⟨A, 0⟩ ψ) →
      (SatisfiesSpacelikeCluster (toWightmanDistSystem F) ↔ HasUniqueVacuum F)) ∧
    (∀ {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ),
      Continuous ρ.toRealRep →
      (SatisfiesSpacelikeCluster S ↔ HasUniqueVacuum (reconstructStandardWightmanField S))) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      HasUniqueVacuum (freeScalarStandardWightmanField hm) ∧
      SatisfiesSpacelikeCluster (toWightmanDistSystem (freeScalarStandardWightmanField hm)) ∧
      HasUniqueVacuum (reconstructStandardWightmanField
        (toWightmanDistSystem (freeScalarStandardWightmanField hm)))) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      HasUniqueVacuum (freeDiracStandardWightmanField hm) ∧
      SatisfiesSpacelikeCluster (toWightmanDistSystem (freeDiracStandardWightmanField hm)) ∧
      HasUniqueVacuum (reconstructStandardWightmanField
        (toWightmanDistSystem (freeDiracStandardWightmanField hm)))) :=
  ⟨fun F hrot => ⟨cluster_implies_unique_vacuum F, unique_vacuum_implies_cluster F hrot⟩,
   fun S hρ => wightman_reconstruction_with_cluster S hρ,
   fun hm => freeScalar_hasUniqueVacuum_and_cluster hm,
   fun hm => freeDirac_hasUniqueVacuum_and_cluster hm⟩

/-- **Master Theorem 2 — 4D Osterwalder–Schrader Hilbert/Semigroup Construction, Conditional
OS-to-Wightman Bridge Given Tube Continuation, and 4D Free Massive Scalar Witness:**
Combines:
1. Unconditional 4D OS Hilbert space, unit vacuum `osVac E`, strongly continuous 3D spatial
   translation unitaries `osSpaceU E`, and self-adjoint positive contraction semigroup `osTimeT E`
   (`‖osTimeT E t ht‖ ≤ 1`, semigroup law, strong right-continuity at `0⁺`, commutativity with
   `osSpaceU E`) for EVERY `E : OSSchwingerSystem4D`;
2. Conditional 4D OS-to-Wightman bridge (extracted from `OS4DTubeContinuation.os4d_tube_bridge_master`,
   which also yields Reeh–Schlieder local cyclicity and Dynamical CPT `Θ² = 1`): given
   `C : OS4DTubeContinuation E`, reconstructs `StandardWightmanField4D scalarSpinorRep` with exact
   all-`n` Euclidean–Minkowski matching, `PureStarOpSpacelikeComm`, and
   `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`;
3. Concrete non-vacuous 4D free massive Euclidean scalar witness (`m > 0`) satisfying
   `OSSchwingerSystem4D`, `(E4)` `SatisfiesEuclideanCluster`, non-zero 2-point function, and
   concrete all-`n` `OS4DTubeContinuation`. -/
theorem os4d_reconstruction_master :
    (∀ (E : OSSchwingerSystem4D),
      ‖osVac E‖ = 1 ∧
      (∀ (a : Fin 3 → ℝ), osSpaceU E a (osVac E) = osVac E) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), osTimeT E t ht (osVac E) = osVac E) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), ‖osTimeT E t ht‖ ≤ 1) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (ψ χ : OSHilbert E),
        ⟪osTimeT E t ht ψ, χ⟫_ℂ = ⟪ψ, osTimeT E t ht χ⟫_ℂ) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (ψ : OSHilbert E),
        0 ≤ (⟪ψ, osTimeT E t ht ψ⟫_ℂ).re) ∧
      (∀ (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (ψ : OSHilbert E),
        osTimeT E t ht (osTimeT E s hs ψ) = osTimeT E (t + s) (add_nonneg ht hs) ψ) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (a : Fin 3 → ℝ) (ψ : OSHilbert E),
        osTimeT E t ht (osSpaceU E a ψ) = osSpaceU E a (osTimeT E t ht ψ)) ∧
      (∀ ψ : OSHilbert E,
        Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT E t.1 t.2 ψ) (𝓝 ⟨0, le_rfl⟩) (𝓝 ψ))) ∧
    (∀ (E : OSSchwingerSystem4D) (C : OS4DTubeContinuation E),
      let F := C.reconstructField
      (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1), wightmanDist F b α = C.W n) ∧
      (∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D), IsTimeSeparated f →
        E.S (m + 1) (prodSchwartz f) =
          ∫ x : Fin (m + 1) → Momentum,
            (∏ k : Fin (m + 1), f k (x k)) *
              tubeLaplace m (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff m x)) ∧
      PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
      (SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F)) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      let E := freeEuclidScalarSystem hm
      let C := freeEuclidScalarTubeContinuation hm
      let F := C.reconstructField
      SatisfiesEuclideanCluster E ∧
      E.S 2 (prodSchwartz ![conjTestFn unitGauss4D, unitGauss4D]) ≠ 0 ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), ‖osTimeT E t ht‖ ≤ 1) ∧
      (∀ (n : ℕ) (f : Fin (n + 1) → TestFn4D), IsTimeSeparated f →
        E.S (n + 1) (prodSchwartz f) =
          ∫ x : Fin (n + 1) → Momentum,
            (∏ k : Fin (n + 1), f k (x k)) *
              tubeLaplace n (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff n x)) ∧
      PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
      HasUniqueVacuum F) := by
  refine ⟨fun E => ⟨osVac_norm E, osSpaceU_vac E, fun _ ht => osTimeT_vac E ht,
      fun _ ht => osTimeT_norm_le E ht, fun _ ht => osTimeT_selfAdj E ht,
      fun _ ht => osTimeT_pos E ht, fun _ _ ht hs ψ => (osTimeT_add E ht hs ψ).symm,
      fun _ ht a ψ => osTimeT_comm_spaceU E ht a ψ, osTimeT_tendsto_zero E⟩,
    fun E C => ?_, fun hm => freeEuclidScalar_os4d_witness hm⟩
  have h := C.os4d_tube_bridge_master
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
