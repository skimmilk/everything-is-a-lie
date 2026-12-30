/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanMaster
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.NPointOSWitnesses

/-!
# Unconditional All-`n` Interacting `φ⁴₂` Minkowski Wightman Theory on `ℝ²` (Osterwalder–Schrader 1975 Theorem 4.1)

Master entry point for the `NPointOS/` package, transitively importing all modules in
`SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS`.

Unconditionally discharges `DirHDNPointOSLaplaceRep hm hlam k` and establishes the all-`n`
Minkowski Wightman axioms except uniqueness of the vacuum for the interacting Half-Dirichlet
continuum `φ⁴₂` theory `phi4R2HDSchwinger` on `ℝ²` for EVERY `m > 0`, `lam ≥ 0`, and `n : ℕ`
(ZERO extra hypotheses; exponential clustering and uniqueness of the vacuum are proved separately
in `ClusterMassGap/` at weak coupling `0 < lam ≤ c₀' m²`, and a unique vacuum is not expected for
a `φ → -φ` symmetric state at strong coupling):

1. **Unconditional OS 1975 Theorem 4.1 Discharge (`unconditionalDirHDNPointOSLaplaceRep`):**
   joint holomorphy on `ForwardTube2D k` with joint per-coordinate polynomial boundary bounds
   via Gevrey-2 polydisc continuation and `2k`-fold vertical-line inverse Laplace transform,
   exact Euclidean Schwinger match on all strictly time-ordered tuples, translation invariance,
   `H ≥ |P|` spectral support, `SO⁺(1,1) ⋉ ℝ^{1,1}` Poincaré covariance, and Jost-point `CPT`
   / total-reversal symmetry on `ExtendedTube2D k`.
2. **Exact `n = 2` Consistency (`phi4R2HDWightman_two_eq`):**
   `phi4R2HDWightman hm hlam 2 ![f, g] = dirHDWightman2 hm hlam f g` for all `f, g : TestFnR2`.
3. **Unconditional `n`-Point Wightman Positivity and Hermiticity:**
   `phi4R2HDWightman_positivity` and `phi4R2HDWightman_hermitian` for all finite sequences of
   arbitrary `TestFnR2` tuples.
4. **Unconditional `n`-Point Adjacent Spacelike Locality:**
   `phi4R2HDWightman_adjacent_spacelike_locality` for all `k : ℕ`, `j : Fin k`, and any
   `f : Fin (k + 1) → TestFnR2` with slots `j` and `j + 1` spacelike separated (with NO
   restrictions on the remaining `k - 1` slots).
5. **Concrete `n = 2, 3, 4` Instances & Non-Vacuous Witnesses (`unconditional_phi4_2d_HD_all_npoint_witnesses`):**
   - concrete `n = 3` instantiation of adjacent spacelike locality (note odd-point functions
     vanish by `φ → -φ` symmetry) and reflection-asymmetric `n = 4` adjacent spacelike locality
     instance (with slot 2 shifted off-axis to `(-3, 1)` so `x ↦ -x` does not fix the remaining
     slots) for all `m > 0, lam ≥ 0`;
   - exact `lam = 0` free-field 4-point Wick formula (`phi4R2HDWightman_free_four_wick`) and
     strict non-radial positivity (`phi4R2HDWightman_free_four_nonradial_strict_pos`);
   - unconditional weak-coupling (`0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`) strict
     connected 4-point non-Gaussianity `∃ f, phi4R2HDWightman4Conn hm hlam.le f ≠ 0`,
     matching `u₄ < 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-- **Unconditional All-`n` Interacting `φ⁴₂` Minkowski Wightman Master Theorem** on `ℝ²`
(`∀ m > 0, lam ≥ 0, k : ℕ`, ZERO extra hypotheses). -/
theorem unconditional_phi4_2d_HD_all_npoint_wightman_master {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    -- (1) Unconditional OS 1975 Theorem 4.1 tempered Laplace–Fourier representation for ALL `k : ℕ`:
    --     joint holomorphy, translation invariance, `H ≥ |P|` spectral support,
    --     `SO⁺(1, 1) ⋉ ℝ^{1,1}` Poincaré covariance, and `CPT` / total-reversal on `ExtendedTube2D k`
    (∀ k : ℕ,
      let rep := unconditionalDirHDNPointOSLaplaceRep hm hlam k
      DifferentiableOn ℂ (dirHDTemperedTube rep.data) (ForwardTube2D k) ∧
      (∀ (a : ℝ × ℝ) (f : Fin (k + 1) → TestFnR2),
        phi4R2HDWightman hm hlam (k + 1) (fun i => (f i).translate a) =
          phi4R2HDWightman hm hlam (k + 1) f) ∧
      (∀ (f : Fin (k + 1) → TestFnR2),
        (∀ p : Fin k → ℂ, (∀ j : Fin k, |(p j).im| ≤ (p j).re) →
          nPointWeightedMinkFourier rep.data.derivOrder f p = 0) →
        phi4R2HDWightman hm hlam (k + 1) f = 0) ∧
      (∀ (β : ℝ) (a : ℝ × ℝ) (f : Fin (k + 1) → TestFnR2),
        phi4R2HDWightman hm hlam (k + 1) (fun i => (f i).poincareAct β a) =
          phi4R2HDWightman hm hlam (k + 1) f) ∧
      (∀ (f : Fin (k + 1) → TestFnR2),
        (∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (f i).toFun) →
          (fun j : Fin k => (I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
            (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))) ∈ ExtendedTube2D k) →
        phi4R2HDWightman hm hlam (k + 1) (fun i => f (Fin.rev i)) =
          phi4R2HDWightman hm hlam (k + 1) f)) ∧
    -- (2) Exact Euclidean Schwinger match on all strictly time-ordered `(k + 1)`-tuples
    (∀ (k : ℕ) (g : Fin (k + 1) → TestFnR2),
      (∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
        ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1) →
      ((phi4R2HDSchwinger m hm lam hlam (k + 1) g : ℝ) : ℂ) =
        ∫ x : Fin (k + 1) → ℝ × ℝ,
          (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
            dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data (euclidDiffC x)) ∧
    -- (3) Exact agreement at `n = 2` with `dirHDWightman2`
    (∀ f g : TestFnR2, phi4R2HDWightman hm hlam 2 ![f, g] = dirHDWightman2 hm hlam f g) ∧
    -- (4) Unconditional `n`-point Wightman positivity
    (∀ {N : ℕ} (c : Fin N → ℂ) (n : Fin N → ℕ) (f : (r : Fin N) → Fin (n r) → TestFnR2),
      (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
        phi4R2HDWightman hm hlam (n r + n s) (appendRevTest (f r) (f s))).im = 0 ∧
      0 ≤ (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
        phi4R2HDWightman hm hlam (n r + n s) (appendRevTest (f r) (f s))).re) ∧
    -- (5) Unconditional `n`-point Wightman Hermiticity
    (∀ (n : ℕ) (f : Fin n → TestFnR2),
      starRingEnd ℂ (phi4R2HDWightman hm hlam n f) =
        phi4R2HDWightman hm hlam n (fun i => f (Fin.rev i))) ∧
    -- (6) Unconditional `n`-point adjacent spacelike locality (no restrictions on other slots)
    (∀ {k : ℕ} (j : Fin k) (f : Fin (k + 1) → TestFnR2),
      (∀ x ∈ tsupport (f j.castSucc).toFun, ∀ y ∈ tsupport (f j.succ).toFun,
        (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2) →
      phi4R2HDWightman hm hlam (k + 1) (f ∘ Equiv.swap j.castSucc j.succ) =
        phi4R2HDWightman hm hlam (k + 1) f) :=
  ⟨fun k => by
      have hcond := conditional_phi4_2d_HD_npoint_wightman_of_osLaplaceRep hm hlam
        (unconditionalDirHDNPointOSLaplaceRep hm hlam k)
      exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
        hcond.2.2.2.2 (unconditionalDirHDNPointOSLaplaceRep_jost_cpt hm hlam k)⟩,
   fun k g hord => (unconditionalDirHDNPointOSLaplaceRep hm hlam k).euclid_match g hord,
   phi4R2HDWightman_two_eq hm hlam,
   fun c n f => phi4R2HDWightman_positivity hm hlam c n f,
   phi4R2HDWightman_hermitian hm hlam,
   fun j f hsep => phi4R2HDWightman_adjacent_spacelike_locality hm hlam j f hsep⟩

/-- **Concrete `n = 2, 3, 4` Instances & Non-Vacuous Witnesses** for the unconditional all-`n`
interacting `φ⁴₂` Minkowski Wightman theory on `ℝ²`:
1. Concrete `n = 3` instantiation (odd-point functions vanish under `φ → -φ`) and
   reflection-asymmetric `n = 4` instantiation (slot 2 shifted off-axis by `(0, 1)`, so spatial
   reflection `x ↦ -x` does not coincide with the swap) of adjacent spacelike locality for all
   `m > 0, lam ≥ 0`;
2. Exact `lam = 0` free-field 4-point Wick formula and strict non-radial positivity (`m = 1, lam = 0`);
3. Unconditional weak-coupling (`0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`) strict connected
   4-point non-Gaussianity `∃ f, phi4R2HDWightman4Conn hm hlam.le f ≠ 0`. -/
theorem unconditional_phi4_2d_HD_all_npoint_witnesses {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (phi4R2HDWightman hm hlam 3 ![nonRadialBumpRight, nonRadialBumpLeft, nonRadialBumpPast] =
      phi4R2HDWightman hm hlam 3 ![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast]) ∧
    (phi4R2HDWightman hm hlam 4
        ![nonRadialBumpRight, nonRadialBumpLeft, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture] =
      phi4R2HDWightman hm hlam 4
        ![nonRadialBumpLeft, nonRadialBumpRight, nonRadialBumpPast.translate (0, 1), nonRadialBumpFuture]) ∧
    (∀ f : Fin 4 → TestFnR2, phi4R2HDWightman hm le_rfl 4 f = wick4 hm le_rfl f) ∧
    (∃ g : TestFnR2, (¬ ∀ θ : ℝ, g.rotate θ = g) ∧
      0 < (phi4R2HDWightman one_pos le_rfl 4 ![g, g, g, g]).re) ∧
    (0 < lam → lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2 →
      ∃ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam f ≠ 0) :=
  ⟨phi4R2HDWightman_three_nonradial_locality_witness hm hlam,
   phi4R2HDWightman_four_nonradial_locality_witness hm hlam,
   phi4R2HDWightman_free_four_wick hm,
   phi4R2HDWightman_free_four_nonradial_strict_pos,
   fun hpos hweak => phi4R2HDWightman_weak_coupling_connected4_ne_zero hm hpos hweak⟩

end

end SymmetryPhysics.QFT2D.Phi42D
