/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DHilbertSemigroup
import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.TemperedTubeLaplace

/-!
# Conditional 4D OS-to-Wightman Bridge Given Analytic Tube Continuation

Defines the analytic-continuation bridge interface `OS4DTubeContinuation E` for a 4D
Osterwalder–Schrader system `E : OSSchwingerSystem4D` and proves the downstream reconstruction
into `StandardWightmanField4D scalarSpinorRep`:

1. **All-`n` Euclidean–Minkowski Tube-Continuation Interface (`OS4DTubeContinuation E`):**
   Packages scalar 4D Minkowski boundary-value tempered distributions `W n : SchwartzConfig n →L[ℂ] ℂ`
   coupled to `E` at EVERY `n : ℕ`:
   - `n = 0`: vacuum normalization `W 0 (prodSchwartz Fin.elim0) = E.S 0 (prodSchwartz Fin.elim0)`;
   - all `n = m + 1` (`m : ℕ`): exact all-`n` Euclidean–Minkowski Wick-rotation matching
     `euclid_match_all` equating `E.S (m + 1) (prodSchwartz f)` on all strictly time-separated
     test-function tuples to Lebesgue integration against the forward-tube Fourier–Laplace
     continuation `tubeLaplace m ((W (m + 1)).comp (diffLiftCLM m unitGauss4D))` at
     `euclidWickDiff m x ∈ ForwardTube m`;
   - `n = 2` on positive-time pairs (`PosTestFn4D`): `euclid_match_two` linking
     `E.S 2 (prodSchwartz ![thetaTestFn f.1, g.1])` to `tubeLaplace 1`;
   together with Poincaré invariance, Hermiticity, Wightman positive definiteness, joint
   forward-cone Fourier support, and distributional spacelike commutativity.
2. **Conditional 4D OS-to-Wightman Bridge Given Tube Continuation (`OS4DTubeContinuation.toWightmanDistSystem`,
   `OS4DTubeContinuation.reconstructField`, `os4d_tube_bridge_master`):**
   Lifts any `C : OS4DTubeContinuation E` into `WightmanDistSystem scalarSpinorRep` with
   `DistSpacelikeComm`, invokes `WightmanReconstruction.reconstructStandardWightmanField` to obtain
   `StandardWightmanField4D scalarSpinorRep (ReconstructedHilbert C.toWightmanDistSystem)` with
   `PureStarOpSpacelikeComm`, and automatically derives Reeh–Schlieder local cyclicity, 4D bosonic
   Spin–Statistics, operator-level Dynamical CPT (`Θ² = 1`), and unique translation-invariant vacuum
   iff `SatisfiesSpacelikeCluster`.

**Scope Note:**
This module proves the conditional downstream bridge `OS4DTubeContinuation E → StandardWightmanField4D`.
It does NOT prove the abstract analytic continuation from `(E0')`, `(E1)`, `(E2)`, `(E3)` alone to
`OS4DTubeContinuation E` for arbitrary interacting 4D Euclidean Schwinger systems; deriving
`OS4DTubeContinuation E` from the Osterwalder–Schrader 1975 axioms alone remains open.
`OS4DTubeContinuation` is discharged concretely for all `n : ℕ` on the 4D free massive Euclidean
scalar field (`m > 0`) in `OS4DFreeScalarWitness.lean`, establishing satisfiability of the axiom
system and bridge (not existence of an interacting 4D field).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-- Purely scalar Borchers word: a finite list of 4D Schwartz test functions. -/
abbrev ScalarWord := List TestFn4D

/-- Scalar word adjoint: reverses order and complex-conjugates every test function. -/
def scalarWordAdj (w : ScalarWord) : ScalarWord :=
  w.reverse.map conjTestFn

/-- All-`n` Euclidean Wick-rotated difference configuration `z_k = (i(x_{k+1}⁰ - x_k⁰), x⃗_{k+1} - x⃗_k)`
in `(ℂ⁴)^m` for `n = m + 1` Euclidean points `x : Fin (m + 1) → Momentum`. -/
def euclidWickDiff (m : ℕ) (x : Fin (m + 1) → Momentum) : Fin m → (Fin 4 → ℂ) :=
  fun k => ![I * ((x k.succ 0 - x k.castSucc 0 : ℝ) : ℂ),
    ((x k.succ 1 - x k.castSucc 1 : ℝ) : ℂ),
    ((x k.succ 2 - x k.castSucc 2 : ℝ) : ℂ),
    ((x k.succ 3 - x k.castSucc 3 : ℝ) : ℂ)]

/-- Euclidean 2-point difference configuration `![ (i(y⁰ - x⁰), y⃗ - x⃗) ] ∈ ℂ⁴` for Wick rotation. -/
def euclidWickDiff1 (x y : Momentum) : Fin 1 → (Fin 4 → ℂ) :=
  euclidWickDiff 1 ![x, y]

lemma euclidWickDiff_mem_forwardTube {m : ℕ} {x : Fin (m + 1) → Momentum}
    (hx : ∀ k : Fin m, x k.castSucc 0 < x k.succ 0) :
    euclidWickDiff m x ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
  have him : imVec (euclidWickDiff m x k) = ![x k.succ 0 - x k.castSucc 0, 0, 0, 0] := by
    ext μ; fin_cases μ <;> simp [imVec, euclidWickDiff]
  rw [him]
  exact ⟨by simp [sub_pos.mpr (hx k)], by simp [minkowskiQuad]; exact sq_pos_of_pos (sub_pos.mpr (hx k))⟩

lemma euclidWickDiff1_mem_forwardTube {x y : Momentum} (hxy : x 0 < y 0) :
    euclidWickDiff1 x y ∈ Spacetime.WightmanTube.ForwardTube 1 :=
  euclidWickDiff_mem_forwardTube (m := 1) (x := ![x, y]) fun k => by
    fin_cases k; simpa using hxy

/-- Strictly time-separated `(m + 1)`-tuple of 4D Euclidean test functions: consecutive supports
are separated by a uniform Euclidean time gap `δ > 0`. -/
def IsTimeSeparated {m : ℕ} (f : Fin (m + 1) → TestFn4D) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (k : Fin m) (x y : Momentum),
    f k.castSucc x ≠ 0 → f k.succ y ≠ 0 → δ ≤ y 0 - x 0

/-- **Analytic Tube-Continuation Bridge Data (`OS4DTubeContinuation E`):**
Scalar 4D Minkowski Wightman boundary-value distributions `W n` coupled to an Osterwalder–Schrader
system `E : OSSchwingerSystem4D` at EVERY `n : ℕ` via vacuum normalization (`n = 0`), the all-`n`
Euclidean–Minkowski Wick-rotation match `euclid_match_all` (`n = m + 1`), and the positive-time
2-point match `euclid_match_two`.

Deriving an instance of `OS4DTubeContinuation E` directly from `(E0')`, `(E1)`, `(E2)`, and `(E3)`
alone for arbitrary interacting 4D Euclidean systems remains open; this structure packages the
exact analytic-continuation interface consumed by the downstream Wightman reconstruction theorem. -/
structure OS4DTubeContinuation (E : OSSchwingerSystem4D) where
  W : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ
  norm_zero : W 0 (prodSchwartz Fin.elim0) = E.S 0 (prodSchwartz Fin.elim0)
  poincare_inv : ∀ {n : ℕ} (g : PoincareCover) (Φ : SchwartzConfig n),
    W n (poincareConfigSchwartz n g Φ) = W n Φ
  hermitian : ∀ {n : ℕ} (f : Fin n → TestFn4D),
    star (W n (prodSchwartz f)) = W n (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))
  positivity : ∀ (N : ℕ) (w : Fin N → ScalarWord) (c : Fin N → ℂ),
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalSchwingerList W (scalarWordAdj (w i) ++ w j)
    Q.im = 0 ∧ 0 ≤ Q.re
  spectral_support : ∀ m : ℕ,
    HasForwardConeFourierSupport m ((W (m + 1)).comp (diffLiftCLM m unitGauss4D))
  spacelike_comm : ∀ {n : ℕ} (k : Fin (n + 1)) (f : Fin (n + 2) → TestFn4D),
    SpacelikeSeparated (f k.castSucc) (f k.succ) →
    W (n + 2) (prodSchwartz (f ∘ Equiv.swap k.castSucc k.succ)) = W (n + 2) (prodSchwartz f)
  euclid_match_all : ∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D),
    IsTimeSeparated f →
    E.S (m + 1) (prodSchwartz f) =
      ∫ x : Fin (m + 1) → Momentum,
        (∏ k : Fin (m + 1), f k (x k)) *
          tubeLaplace m ((W (m + 1)).comp (diffLiftCLM m unitGauss4D)) (euclidWickDiff m x)
  euclid_match_two : ∀ (f g : PosTestFn4D),
    E.S 2 (prodSchwartz ![thetaTestFn f.1, g.1]) =
      ∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 ((W 2).comp (diffLiftCLM 1 unitGauss4D)) (euclidWickDiff1 p.1 p.2)

namespace OS4DTubeContinuation

variable {E : OSSchwingerSystem4D} (C : OS4DTubeContinuation E)

private lemma evalWordDist_scalar_eq (W : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ) (w : ReconWord 1) :
    evalWordDist (fun {n} _ _ => W n) w = evalSchwingerList W (w.map fun p => p.2.2) := by
  unfold evalWordDist evalSchwingerList
  refine evalSchwingerList_eq_of_len_eq W (List.length_map _).symm _ _ fun i => by simp

private lemma map_wordAdj_scalar (w : ReconWord 1) :
    (wordAdj w).map (fun p => p.2.2) = scalarWordAdj (w.map fun p => p.2.2) := by
  simp [wordAdj, scalarWordAdj, List.map_reverse]

/-- Convert `OS4DTubeContinuation E` into a `WightmanDistSystem scalarSpinorRep`. -/
def toWightmanDistSystem : WightmanDistSystem scalarSpinorRep where
  W := fun {n} _ _ => C.W n
  norm_zero := C.norm_zero.trans E.norm_zero
  poincare_cov := fun {n} b α g Φ => by
    rw [C.poincare_inv g Φ]
    have huniq : ∀ β : Fin n → Fin 1, β = α := fun β => funext fun k => Subsingleton.elim _ _
    have hent (k : Fin n) (β : Fin n → Fin 1) :
        spinorOrConjEntry scalarSpinorRep (b k) g.rot (α k) (β k) = 1 := by
      have h0 : α k = 0 := Subsingleton.elim _ _
      have h1 : β k = 0 := Subsingleton.elim _ _
      rw [h0, h1]
      cases b k <;> simp [spinorOrConjEntry, scalarSpinorRep, SpinorRep.toRealRep]
    simp_rw [hent, Finset.prod_const_one, one_mul]
    rw [Finset.sum_eq_single α (fun β _ hne => absurd (huniq β) hne) (fun h => absurd (Finset.mem_univ α) h)]
  hermitian := fun _ _ f => C.hermitian f
  positivity := fun N w c => by
    have hpos := C.positivity N (fun i => (w i).map fun p => p.2.2) c
    have hsum : (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalWordDist (fun {n} _ _ => C.W n) (wordAdj (w i) ++ w j)) =
      ∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalSchwingerList C.W
          (scalarWordAdj ((w i).map fun p => p.2.2) ++ (w j).map fun p => p.2.2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [evalWordDist_scalar_eq C.W, List.map_append, map_wordAdj_scalar]
    dsimp only at hpos ⊢
    rwa [hsum]
  spectral_support := fun {m} _ _ => C.spectral_support m

/-- Distributional spacelike commutativity on `C.toWightmanDistSystem`. -/
theorem distSpacelikeComm : DistSpacelikeComm C.toWightmanDistSystem :=
  fun k _ _ f hsep => C.spacelike_comm k f hsep

/-- Reconstructed `StandardWightmanField4D scalarSpinorRep` via Streater–Wightman Theorem 3-7. -/
def reconstructField :
    StandardWightmanField4D scalarSpinorRep (ReconstructedHilbert C.toWightmanDistSystem) :=
  reconstructStandardWightmanField C.toWightmanDistSystem

/-- Exact reproduction of the `n`-point scalar Wightman distributions. -/
theorem wightmanDist_reconstructField {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1) :
    wightmanDist C.reconstructField b α = C.W n :=
  wightmanDist_reconstructStandardWightmanField C.toWightmanDistSystem b α

/-- Operator-level all-pair spacelike commutativity on `C.reconstructField.domain`. -/
theorem reconstructField_comm :
    PureStarOpSpacelikeComm C.reconstructField.toPureWightmanField4D :=
  reconstructStandardWightmanField_comm C.toWightmanDistSystem C.distSpacelikeComm

/-- **Conditional 4D OS-to-Wightman Bridge Given Tube Continuation:**
Given any `C : OS4DTubeContinuation E`, reconstructs `F := C.reconstructField : StandardWightmanField4D
scalarSpinorRep (ReconstructedHilbert C.toWightmanDistSystem)` satisfying:
1. Exact `n`-point distribution reproduction `wightmanDist F b α = C.W n`;
2. Exact all-`n` Euclidean–Minkowski Wick-rotation matching against `E.S (m + 1)` via `tubeLaplace m`
   for every `m : ℕ` on strictly time-separated test functions (and at `n = 2` on `PosTestFn4D`);
3. Operator-level all-pair spacelike commutativity (`PureStarOpSpacelikeComm`);
4. Automatic Reeh–Schlieder local cyclicity on every nonempty open `𝒪 ⊆ ℝ⁴`;
5. Automatic operator-level Dynamical CPT (`Θ² = 1`, vacuum-invariant, Poincaré CPT-covariant);
6. Unique translation-invariant vacuum ray (`HasUniqueVacuum F`) iff
   `SatisfiesSpacelikeCluster C.toWightmanDistSystem`. -/
theorem os4d_tube_bridge_master :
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
    (SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F) := by
  intro F
  have hloc : (Even scalarSpinorRep.parity → DistSpacelikeComm C.toWightmanDistSystem) ∧
      (Odd scalarSpinorRep.parity → DistSpacelikeAnticomm C.toWightmanDistSystem) :=
    ⟨fun _ => C.distSpacelikeComm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
  obtain ⟨Θ, hanti, hΩ, hpoinc, heven, _⟩ :=
    reconstructStandardWightmanField_dynamical_cpt C.toWightmanDistSystem
      isHolomorphicSpinorRep_scalar hloc
  refine ⟨fun b α => C.wightmanDist_reconstructField b α, fun m f hf => ?_, fun f g => ?_,
    C.reconstructField_comm, fun hopen hne =>
      (reconstructStandardWightmanField_reeh_schlieder C.toWightmanDistSystem hopen hne).1,
    ⟨Θ, hanti, hΩ, hpoinc, heven ⟨0, rfl⟩⟩,
    wightman_reconstruction_with_cluster C.toWightmanDistSystem continuous_const⟩
  · have hdiff : wightmanDiffDist F (fun _ => false) (fun _ => 0) =
        (C.W (m + 1)).comp (diffLiftCLM m unitGauss4D) := by
      unfold wightmanDiffDist
      rw [C.wightmanDist_reconstructField (fun _ => false) (fun _ => 0)]
    rw [hdiff]
    exact C.euclid_match_all m f hf
  · have hdiff : wightmanDiffDist F ![false, false] ![0, 0] =
        (C.W 2).comp (diffLiftCLM 1 unitGauss4D) := by
      unfold wightmanDiffDist
      rw [C.wightmanDist_reconstructField ![false, false] ![0, 0]]
    rw [hdiff]
    exact C.euclid_match_two f g

end OS4DTubeContinuation

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
