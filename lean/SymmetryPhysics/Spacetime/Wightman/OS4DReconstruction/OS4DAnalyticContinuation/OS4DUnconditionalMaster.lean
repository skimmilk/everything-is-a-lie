/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975Master

/-!
# Unconditional 4D Osterwalder–Schrader 1975 Reconstruction Theorem (Full-`𝒮` Interface)

Derives `OS4DTubeContinuation E` and the full 4D reconstruction theorem for every
`E : OSSchwingerSystem4D` as a direct corollary of the exact 1975 reconstruction theorem
`OS1975Master.os1975_unconditional_reconstruction` via the forgetful map
`E.toOS1975 : OS1975SchwingerSystem4D`:

1. `os4d_tube_continuation_of_axioms (E : OSSchwingerSystem4D) : OS4DTubeContinuation E`:
   assembles all nine fields of `OS4DTubeContinuation E` via
   `(os1975_tube_continuation_of_axioms E.toOS1975).toOS4DTubeContinuation`.
2. `os4d_unconditional_1975_reconstruction (E : OSSchwingerSystem4D)`:
   reconstructs `F : StandardWightmanField4D scalarSpinorRep H` on ALL of Minkowski `𝒮(ℝ^{4n})`
   with exact `n`-point distribution reproduction, exact Euclidean–Minkowski agreement against
   `E.S` on all strictly time-separated Euclidean test tuples (`IsTimeSeparated f`) and positive-
   time 2-point pairs `(θ f, g)`, `PureStarOpSpacelikeComm`, Reeh–Schlieder local cyclicity,
   operator-level Dynamical CPT (`Θ² = 1`), and `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`.
3. `os4d_unconditional_1975_reconstruction_cluster (E : OSSchwingerSystem4D) (hclust : SatisfiesEuclideanCluster E)`:
   additionally derives `SatisfiesSpacelikeCluster` and `HasUniqueVacuum` from `(E4)` Euclidean
   clustering.
4. `os4d_unconditional_freeScalar_witness {m : ℝ} (hm : 0 < m)`:
   instantiates the unconditional reconstruction and cluster theorems on `freeEuclidScalarSystem hm`.

**Scope Note:**
`OSSchwingerSystem4D` uses the strengthened domain `𝒮(ℝ^{4n})` and unordered positive-time
reflection positivity; the exact 1975 axioms on `𝒮₀(ℝ^{4n})` with strictly time-ordered reflection
positivity `0 < t₁ < … < t_k` and `(E0')` linear growth of total Schwartz order `≤ s · n` are
formalized in `OS4DOrdered1975.OS1975Master` (which also supplies the non-locally-integrable 4D
Wick-square `:φ²:` witness `os1975_wickSquare_witness` and proves non-injectivity of the forgetful
map `OSSchwingerSystem4D.toOS1975` via contact terms).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators ENNReal NNReal

noncomputable section

/-- **Unconditional Analytic Tube Continuation from 4D Osterwalder–Schrader Axioms:**
Constructs `OS4DTubeContinuation E` from `E : OSSchwingerSystem4D` alone (`(E0)`, `(E0')`, `(E1)`,
`(E2)`, `(E3)`) by applying `os1975_tube_continuation_of_axioms` to `E.toOS1975`.

**Euclidean agreement domain:** `euclid_match_all` holds on all strictly time-separated Euclidean
test tuples (`IsTimeSeparated f`), and `euclid_match_two` holds on all positive-time pairs
`(θ f, g)` (`f, g : PosTestFn4D`). -/
noncomputable def os4d_tube_continuation_of_axioms (E : OSSchwingerSystem4D) :
    OS4DTubeContinuation E :=
  (os1975_tube_continuation_of_axioms E.toOS1975).toOS4DTubeContinuation

/-- **Unconditional 4D Osterwalder–Schrader 1975 Reconstruction Theorem:**
From `E : OSSchwingerSystem4D` alone, reconstructs
`F := (os4d_tube_continuation_of_axioms E).reconstructField : StandardWightmanField4D scalarSpinorRep H`
on ALL of Minkowski `𝒮(ℝ^{4n})` satisfying:
1. Exact `n`-point distribution reproduction `wightmanDist F b α = C.W n`;
2. Exact all-`n` Euclidean–Minkowski Wick-rotation agreement against `E.S (m + 1)` on strictly
   time-separated test tuples (`IsTimeSeparated f`) and at `n = 2` on all `PosTestFn4D` pairs;
3. Operator-level all-pair spacelike commutativity (`PureStarOpSpacelikeComm`, bosonic Spin–Statistics
   for `scalarSpinorRep`);
4. Automatic Reeh–Schlieder local cyclicity on every nonempty open `𝒪 ⊆ ℝ⁴`;
5. Automatic operator-level Dynamical CPT (`Θ² = 1`, antiunitary, vacuum-invariant, Poincaré
   CPT-covariant);
6. Exact cluster–vacuum equivalence `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`. -/
theorem os4d_unconditional_1975_reconstruction (E : OSSchwingerSystem4D) :
    let C := os4d_tube_continuation_of_axioms E
    let F := C.reconstructField
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1), wightmanDist F b α = C.W n) ∧
    (∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D), IsTimeSeparated f →
      E.S (m + 1) (prodSchwartz f) =
        ∫ x : Fin (m + 1) → Momentum,
          (∏ k : Fin (m + 1), f k (x k)) *
            tubeLaplace m (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff m x)) ∧
    (∀ (f g : PosTestFn4D),
      E.S 2 (prodSchwartz ![thetaTestFn f.1, g.1]) =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) ∧
    (Even scalarSpinorRep.parity ∧ PureStarOpSpacelikeComm F.toPureWightmanField4D) ∧
    (∀ {𝒪 : Set Momentum}, IsOpen 𝒪 → 𝒪.Nonempty →
      Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
        Set (ReconstructedHilbert C.toWightmanDistSystem))) ∧
    (∃ Θ : ReconstructedHilbert C.toWightmanDistSystem ≃ₗᵢ⋆[ℂ]
        ReconstructedHilbert C.toWightmanDistSystem,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert C.toWightmanDistSystem),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ ψ : ReconstructedHilbert C.toWightmanDistSystem, Θ (Θ ψ) = ψ)) ∧
    (SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F) := by
  intro C F
  obtain ⟨hW, hall, htwo, hcomm, hrs, hcpt, hcl⟩ := C.os4d_tube_bridge_master
  exact ⟨hW, hall, htwo, ⟨⟨0, rfl⟩, hcomm⟩, hrs, hcpt, hcl⟩

/-- **Unconditional 4D OS 1975 Reconstruction with `(E4)` Euclidean Clustering:**
If `E : OSSchwingerSystem4D` additionally satisfies `SatisfiesEuclideanCluster E`, then the
unconditionally reconstructed Wightman system satisfies `SatisfiesSpacelikeCluster` and its
reconstructed field `F` has a unique translation-invariant vacuum ray (`HasUniqueVacuum F`).

**Euclidean agreement domain:** inherits the strictly time-separated all-`n` and positive-time
2-point Euclidean–Minkowski agreement of `os4d_unconditional_1975_reconstruction`. -/
theorem os4d_unconditional_1975_reconstruction_cluster (E : OSSchwingerSystem4D)
    (hclust : SatisfiesEuclideanCluster E) :
    let C := os4d_tube_continuation_of_axioms E
    SatisfiesSpacelikeCluster C.toWightmanDistSystem ∧
    HasUniqueVacuum C.reconstructField := by
  intro C
  have hsp : SatisfiesSpacelikeCluster C.toWightmanDistSystem :=
    fun _ _ _ _ f₁ f₂ v hv =>
      osWightmanDist_spacelike_cluster E.toOS1975 (SatisfiesEuclideanCluster.toOS1975 hclust) f₁ f₂ v hv
  exact ⟨hsp, C.os4d_tube_bridge_master.2.2.2.2.2.2.mp hsp⟩

/-- **Non-Vacuous Witness — Unconditional 4D OS 1975 Reconstruction on the Free Massive Scalar (`m > 0`):**
Instantiates `os4d_tube_continuation_of_axioms`, `os4d_unconditional_1975_reconstruction`, and
`os4d_unconditional_1975_reconstruction_cluster` directly on `E := freeEuclidScalarSystem hm`,
producing a non-trivial 4D Wightman field (`wightmanDist F ![false, false] ![0, 0] ≠ 0`) with
exact Euclidean–Minkowski agreement on all strictly time-separated Euclidean test tuples
(`IsTimeSeparated f`) and positive-time 2-point pairs, `PureStarOpSpacelikeComm`, Reeh–Schlieder
local cyclicity, Dynamical CPT (`Θ² = 1`), `SatisfiesSpacelikeCluster`, and `HasUniqueVacuum`. -/
theorem os4d_unconditional_freeScalar_witness {m : ℝ} (hm : 0 < m) :
    let E := freeEuclidScalarSystem hm
    let C := os4d_tube_continuation_of_axioms E
    let F := C.reconstructField
    wightmanDist F ![false, false] ![0, 0] ≠ 0 ∧
    (∀ (f g : PosTestFn4D),
      E.S 2 (prodSchwartz ![thetaTestFn f.1, g.1]) =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) ∧
    (∀ (n : ℕ) (f : Fin (n + 1) → TestFn4D), IsTimeSeparated f →
      E.S (n + 1) (prodSchwartz f) =
        ∫ x : Fin (n + 1) → Momentum,
          (∏ k : Fin (n + 1), f k (x k)) *
            tubeLaplace n (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff n x)) ∧
    PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
    (∀ {𝒪 : Set Momentum}, IsOpen 𝒪 → 𝒪.Nonempty →
      Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
        Set (ReconstructedHilbert C.toWightmanDistSystem))) ∧
    (∃ Θ : ReconstructedHilbert C.toWightmanDistSystem ≃ₗᵢ⋆[ℂ]
        ReconstructedHilbert C.toWightmanDistSystem,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert C.toWightmanDistSystem),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ ψ : ReconstructedHilbert C.toWightmanDistSystem, Θ (Θ ψ) = ψ)) ∧
    SatisfiesSpacelikeCluster C.toWightmanDistSystem ∧
    HasUniqueVacuum F := by
  intro E C F
  obtain ⟨_, hall, htwo, ⟨_, hcomm⟩, hrs, hcpt, _⟩ := os4d_unconditional_1975_reconstruction E
  obtain ⟨hsp, huv⟩ := os4d_unconditional_1975_reconstruction_cluster E (freeEuclidScalarSystem_cluster hm)
  have hne : wightmanDist F ![false, false] ![0, 0] ≠ 0 := by
    intro h0
    have hdiff0 : wightmanDiffDist F ![false, false] ![0, 0] = 0 := by
      ext G; unfold wightmanDiffDist; rw [h0]; rfl
    have htl0 : ∀ z, tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) z = 0 := fun z => by
      rw [hdiff0]; unfold tubeLaplace temperedLaplace; split_ifs <;> simp
    have hS0 := htwo freeScalarPosBump1975 freeScalarPosBump1975
    have hzero_int : (∫ p : Momentum × Momentum,
        thetaTestFn freeScalarPosBump1975.1 p.1 * freeScalarPosBump1975.1 p.2 *
          tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) = 0 := by
      simp_rw [htl0, mul_zero, integral_zero]
    rw [hzero_int] at hS0
    exact freeScalarPosBump1975_two_pt_ne_zero hm hS0
  exact ⟨hne, htwo, hall, hcomm, hrs, hcpt, hsp, huv⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
