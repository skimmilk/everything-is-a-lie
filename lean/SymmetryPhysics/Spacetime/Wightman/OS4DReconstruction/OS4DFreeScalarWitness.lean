/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarGap

/-!
# 4D Free Massive Euclidean Scalar: Complete All-`n` `OS4DTubeContinuation` Witness

Discharges EVERY field of `OS4DTubeContinuation (freeEuclidScalarSystem hm)` (`m > 0`) using
`freeScalarStandardWightmanField hm` and assembles the complete 4D free massive scalar witness
`freeEuclidScalar_os4d_witness hm`:

- `freeEuclidScalarTubeContinuation hm`: verifies `norm_zero`, `poincare_inv`, `hermitian`,
  `positivity`, `spectral_support`, `spacelike_comm`, `euclid_match_all` for EVERY `n : ℕ`
  on strictly time-separated tuples, and `euclid_match_two` on all positive-time pairs
  `PosTestFn4D`.
- `freeEuclidScalar_os4d_witness hm`: combines `freeEuclidScalarSystem hm`, `(E4)` Euclidean
  cluster, unconditional `OSHilbert` / `osSpaceU` / `osTimeT`, `freeEuclidScalarTubeContinuation hm`,
  and the reconstructed `StandardWightmanField4D` with `PureStarOpSpacelikeComm`, Reeh–Schlieder
  local cyclicity, Dynamical CPT (`Θ² = 1`), and unique translation-invariant vacuum ray
  (`HasUniqueVacuum`).

**Scope Note:** This witness establishes non-vacuous satisfiability of `OSSchwingerSystem4D`,
`SatisfiesEuclideanCluster`, and `OS4DTubeContinuation` in 4D via the free massive scalar field;
it does not establish existence of an interacting 4D field theory or derive
`OS4DTubeContinuation E` from `(E0')`–`(E3)` alone for arbitrary systems.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-- **Concrete All-`n` `OS4DTubeContinuation` for the 4D Free Massive Euclidean Scalar (`m > 0`):**
Couples `freeEuclidScalarSystem hm` to `wightmanDist (freeScalarStandardWightmanField hm)` at
EVERY `n : ℕ` (`n = 0`, all `n = m + 1` on strictly time-separated test functions, and `n = 2` on
all positive-time pairs `PosTestFn4D`). -/
def freeEuclidScalarTubeContinuation {m : ℝ} (hm : 0 < m) :
    OS4DTubeContinuation (freeEuclidScalarSystem hm) where
  W n := wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0)
  norm_zero := by
    change wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0)
        (prodSchwartz Fin.elim0) = freeEuclidSchwingerDist hm 0 (prodSchwartz Fin.elim0)
    rw [freeEuclidSchwingerDist_zero hm]
    exact (toWightmanDistSystem (freeScalarStandardWightmanField hm)).norm_zero
  poincare_inv {n} g Φ := by
    have h := (toWightmanDistSystem (freeScalarStandardWightmanField hm)).poincare_cov
      (fun _ : Fin n => false) (fun _ : Fin n => (0 : Fin 1)) g Φ
    have huniq : ∀ β : Fin n → Fin 1, β = fun _ => 0 := fun β => funext fun k => Subsingleton.elim _ _
    have hent (k : Fin n) (β : Fin n → Fin 1) :
        spinorOrConjEntry scalarSpinorRep false g.rot 0 (β k) = 1 := by
      have h0 : β k = 0 := Subsingleton.elim _ _
      rw [h0]; simp [spinorOrConjEntry, scalarSpinorRep, SpinorRep.toRealRep]
    simp_rw [hent, Finset.prod_const_one, one_mul] at h
    rw [Finset.sum_eq_single (fun _ => 0) (fun β _ hne => absurd (huniq β) hne)
      (fun hmem => absurd (Finset.mem_univ _) hmem)] at h
    exact h
  hermitian {n} f := by
    have h := (toWightmanDistSystem (freeScalarStandardWightmanField hm)).hermitian
      (fun _ : Fin n => false) (fun _ : Fin n => (0 : Fin 1)) f
    dsimp only [toWightmanDistSystem] at h
    rw [h, wightmanDist_freeScalar_indep_bool hm]
  positivity N w c := by
    have h := (toWightmanDistSystem (freeScalarStandardWightmanField hm)).positivity N
      (fun i => (w i).map fun f => (false, (0 : Fin 1), f)) c
    have hterm (i j : Fin N) :
        evalWordDist (toWightmanDistSystem (freeScalarStandardWightmanField hm)).W
          (wordAdj ((w i).map fun f => (false, (0 : Fin 1), f)) ++
            (w j).map fun f => (false, (0 : Fin 1), f)) =
        evalSchwingerList (fun n => wightmanDist (freeScalarStandardWightmanField hm)
          (fun _ => false) (fun _ => 0)) (scalarWordAdj (w i) ++ w j) := by
      unfold evalWordDist evalSchwingerList
      dsimp only [toWightmanDistSystem]
      rw [wightmanDist_freeScalar_indep_bool hm]
      have hlen : (wordAdj ((w i).map fun f => (false, (0 : Fin 1), f)) ++
            (w j).map fun f => (false, (0 : Fin 1), f)).length =
          (scalarWordAdj (w i) ++ w j).length := by
        simp [wordAdj, scalarWordAdj]
      refine evalSchwingerList_eq_of_len_eq
        (fun n => wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0))
        hlen _ _ fun r => ?_
      have hmap : (wordAdj ((w i).map fun f => (false, (0 : Fin 1), f)) ++
            (w j).map fun f => (false, (0 : Fin 1), f)).map (fun p => p.2.2) =
          scalarWordAdj (w i) ++ w j := by
        simp [wordAdj, scalarWordAdj, List.map_reverse, Function.comp_def]
      have hlt2 : r.1 < (scalarWordAdj (w i) ++ w j).length := hlen ▸ r.isLt
      have hget := congr_arg (fun l : List TestFn4D => l[r.1]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem r.isLt,
        List.getElem?_eq_getElem hlt2, Option.map_some, Option.some.injEq] at hget
      exact hget
    dsimp only at h ⊢
    simp_rw [← hterm]
    exact h
  spectral_support n :=
    (toWightmanDistSystem (freeScalarStandardWightmanField hm)).spectral_support
      (fun _ => false) (fun _ => 0)
  spacelike_comm k f hsep :=
    toWightmanDistSystem_comm (freeScalarStandardWightmanField hm)
      (freeScalarPureWightmanField_star_comm hm) k (fun _ => false) (fun _ => 0) f hsep
  euclid_match_all n f hsep :=
    freeEuclidSchwingerDist_eq_tubeLaplace_of_timeSeparated hm n f hsep
  euclid_match_two f g := by
    change freeEuclidSchwingerDist hm 2 (prodSchwartz ![thetaTestFn f.1, g.1]) = _
    rw [freeEuclidSchwingerDist_two, euclidProp2_theta_eq_schwinger4D hm f g]
    refine integral_congr_ae (ae_of_all _ fun xy => ?_)
    dsimp only
    by_cases hx : 0 ≤ xy.1 0
    · have h0 : thetaTestFn f.1 xy.1 = 0 := by
        rw [thetaTestFn_apply, f.2 (timeReflect4D xy.1) (by simp [timeReflect4D]; linarith), star_zero]
      simp [h0]
    · by_cases hy : xy.2 0 ≤ 0
      · simp [g.2 xy.2 hy]
      · push Not at hx hy
        have hord : ∀ k : Fin 1, (![xy.1, xy.2] : Fin 2 → Momentum) k.castSucc 0 <
            (![xy.1, xy.2] : Fin 2 → Momentum) k.succ 0 := fun k => by
          fin_cases k; simp; linarith
        have htube := tubeLaplace_freeScalar_euclidWickDiff hm 1 ![xy.1, xy.2] hord
        let P0 : Pairing 2 := ⟨Equiv.swap 0 1,
          fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
        have hP2 : ∀ P : Pairing 2, P = P0 := fun P => by
          apply Subtype.ext; apply Equiv.ext; intro i
          have h0 : P.1 0 = 1 := by
            have hne := P.2.2 0
            match h : P.1 0 with
            | ⟨0, _⟩ => exact absurd h hne
            | ⟨1, _⟩ => rfl
          have h1 : P.1 1 = 0 := by
            have hinv := P.2.1 0
            rw [h0] at hinv; exact hinv
          fin_cases i
          · exact h0
          · exact h1
        rw [Finset.sum_eq_single P0 (fun P _ hne => absurd (hP2 P) hne)
          (fun h => absurd (Finset.mem_univ P0) h)] at htube
        have hpairs : pairsOf P0 = {0} := by
          ext i; fin_cases i <;> simp [pairsOf, P0]
        rw [Finset.prod_coe_sort (pairsOf P0)
            (fun e => schwinger4D hm ((![xy.1, xy.2] (P0.1 e)) 0 - (![xy.1, xy.2] e) 0)
              (fun a => (![xy.1, xy.2] (P0.1 e)) a.succ - (![xy.1, xy.2] e) a.succ)),
          hpairs, Finset.prod_singleton] at htube
        have hP00 : P0.1 0 = 1 := rfl
        rw [hP00] at htube
        have hdiff : euclidWickDiff1 xy.1 xy.2 = euclidWickDiff 1 ![xy.1, xy.2] := by
          ext k μ; fin_cases k; simp [euclidWickDiff1, euclidWickDiff]
        rw [hdiff]
        change thetaTestFn f.1 xy.1 * g.1 xy.2 * _ =
          thetaTestFn f.1 xy.1 * g.1 xy.2 *
            tubeLaplace 1 (wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0))
              (euclidWickDiff 1 ![xy.1, xy.2])
        rw [htube]; simp

/-- **4D Free Massive Scalar Osterwalder–Schrader Witness (`m > 0`):**
Instantiates `E := freeEuclidScalarSystem hm : OSSchwingerSystem4D` with Euclidean cluster `(E4)`,
strictly non-zero 2-point function, contraction semigroup bound `‖osTimeT E t ht‖ ≤ 1`, concrete
all-`n` `OS4DTubeContinuation E` matching Euclidean and Minkowski functions, and reconstructed
`StandardWightmanField4D` satisfying `PureStarOpSpacelikeComm` and `HasUniqueVacuum`. (3D spatial
unitaries `osSpaceU E` live in `OS4DHilbertSemigroup`, and Reeh–Schlieder local cyclicity plus
Dynamical CPT `Θ² = 1` follow directly from `OS4DTubeContinuation.os4d_tube_bridge_master`.) -/
theorem freeEuclidScalar_os4d_witness {m : ℝ} (hm : 0 < m) :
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
    HasUniqueVacuum F := by
  intro E C F
  have hbridge := C.os4d_tube_bridge_master
  have hcluster : SatisfiesSpacelikeCluster C.toWightmanDistSystem := by
    intro n₁ n₂ b₁ b₂ α₁ α₂ f₁ f₂ v hv
    have hW := (freeScalar_hasUniqueVacuum_and_cluster hm).2.1 b₁ b₂ α₁ α₂ f₁ f₂ v hv
    simpa only [C, OS4DTubeContinuation.toWightmanDistSystem, freeEuclidScalarTubeContinuation,
      toWightmanDistSystem, wightmanDist_freeScalar_indep_bool hm] using hW
  exact ⟨freeEuclidScalarSystem_cluster hm, (freeEuclidScalarSystem_nontrivial hm).2,
    fun t ht => osTimeT_norm_le E ht, hbridge.2.1, hbridge.2.2.2.1,
    hbridge.2.2.2.2.2.2.mp hcluster⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
