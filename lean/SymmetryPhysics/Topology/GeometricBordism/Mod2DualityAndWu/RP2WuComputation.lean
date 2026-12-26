/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2Homology
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SmoothWuAndStiefelWhitneyCore

/-!
# Unconditional Mod-2 Wu and Stiefel–Whitney Computation on Smooth `ℝℙ²`

Combining the exact mod-2 cohomology ranks of `RealProjManifold 2` (`RP2Homology`), the explicit
covering-monodromy generator `rp2ClassX` and Kronecker evaluation `rp2KroneckerEval`
(`RP2SingularCocycle`), and the Poincaré–Steenrod–Wu engine (`SmoothWuAndStiefelWhitneyCore`),
this module proves unconditionally:

1. **Exact 1-dimensional pieces over `𝔽₂`:**
   - `H^0(ℝℙ²; 𝔽₂) = {0, 1}`, `H^1(ℝℙ²; 𝔽₂) = {0, x}`, `H^2(ℝℙ²; 𝔽₂) = {0, x ⌣ x}`, and
     `H^k(ℝℙ²; 𝔽₂) = 0` for `k ≥ 3`.
   - Uniqueness of nonzero top-degree evaluation: every nonzero linear functional
     `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2` equals `rp2KroneckerEval` (and in particular,
     Kronecker evaluation against every nonzero fundamental class `μ ∈ H_2(ℝℙ²; 𝔽₂)` equals
     `rp2KroneckerEval`).
2. **Unconditional Poincaré duality on `RealProjManifold 2`:**
   `rp2_poincare_nondeg`, `rp2_poincare_nondeg_of_eval`, `rp2_finite_cohomology`, and
   `rp2_vanish_gt`.
3. **Unconditional Wu and Stiefel–Whitney classes on `RealProjManifold 2`:**
   For every nonzero `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2`, Wu duality uniquely forces
   `v_0 = 1`, `v_1 = x`, `v_k = 0` (`k ≥ 2`), hence `w_0 = 1`, `w_1 = x`, `w_2 = x ⌣ x`,
   `w_k = 0` (`k ≥ 3`), and `eval w_2 = 1`—both standalone and via `wuClassOfDuality`,
   `swClassOfDuality`, and `swNumberOfDuality`.
4. **Unconditional `PoincareSteenrodManifold 2` instance:**
   Defines `rp2PoincareSteenrodManifold := poincareSteenrodManifoldOfDuality ...` and proves
   `rp2PoincareSteenrodManifold.evalTop (rp2PoincareSteenrodManifold.w 2) = 1` and
   `swVector2 rp2PoincareSteenrodManifold = ![1, 1]`.
-/

noncomputable section

open CategoryTheory Opposite
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
open SymmetryPhysics.Topology.WuAdemCobordism
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

/-! ### 1. Uniqueness of Nonzero Elements in 1-Dimensional `ZMod 2`-Vector Spaces -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In any 1-dimensional `ZMod 2`-vector space with a nonzero vector `u`, every vector equals
either `0` or `u`. -/
theorem eq_zero_or_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hfin : Module.finrank (ZMod 2) V = 1) {u : V} (hu : u ≠ 0) (v : V) :
    v = 0 ∨ v = u := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  let e : V ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.ofFinrankEq V (ZMod 2) (by rw [hfin, Module.finrank_self])
  have heu_ne : e u ≠ 0 := fun h => hu (e.injective (h.trans (map_zero e).symm))
  have heu : e u = 1 := (zmod2_eq_zero_or_one (e u)).resolve_left heu_ne
  rcases zmod2_eq_zero_or_one (e v) with hv0 | hv1
  · left; exact e.injective (hv0.trans (map_zero e).symm)
  · right; exact e.injective (hv1.trans heu.symm)

/-- The cup square `x ⌣ x` cast explicitly into degree `2`. -/
abbrev rp2ClassX2 : (mod2SingularCohomology 2).obj (op rp2Top) :=
  cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (cup rp2ClassX rp2ClassX)

/-- The cup-product unit `1 ∈ H^0(ℝℙ²; 𝔽₂)` is nonzero. -/
theorem rp2_cohomologyOne_ne_zero : cohomologyOne rp2Top (ZMod 2) ≠ 0 := by
  intro h0
  apply rp2ClassX_ne_zero
  rw [← cup_one_left rp2ClassX, h0]
  change cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 1)
    ((cupBilin rp2Top (ZMod 2) 0) rp2ClassX) = 0
  simp

/-- The degree-2 cup square `rp2ClassX2` is nonzero. -/
theorem rp2ClassX2_ne_zero : rp2ClassX2 ≠ 0 := by
  intro h
  have h1 : rp2KroneckerEval rp2ClassX2 = 1 := rp2KroneckerEval_cup_self
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Every element of `H^0(ℝℙ²; 𝔽₂)` is either `0` or `1`. -/
theorem rp2_H0_eq_zero_or_one (a : (mod2SingularCohomology 0).obj (op rp2Top)) :
    a = 0 ∨ a = cohomologyOne rp2Top (ZMod 2) :=
  eq_zero_or_eq_of_finrank_one mod2SingularCohomology_rp2_finrank.1 rp2_cohomologyOne_ne_zero a

/-- Every element of `H^1(ℝℙ²; 𝔽₂)` is either `0` or `x`. -/
theorem rp2_H1_eq_zero_or_x (a : (mod2SingularCohomology 1).obj (op rp2Top)) :
    a = 0 ∨ a = rp2ClassX :=
  eq_zero_or_eq_of_finrank_one mod2SingularCohomology_rp2_finrank.2.1 rp2ClassX_ne_zero a

/-- Every element of `H^2(ℝℙ²; 𝔽₂)` is either `0` or `x ⌣ x`. -/
theorem rp2_H2_eq_zero_or_x2 (a : (mod2SingularCohomology 2).obj (op rp2Top)) :
    a = 0 ∨ a = rp2ClassX2 :=
  eq_zero_or_eq_of_finrank_one mod2SingularCohomology_rp2_finrank.2.2.1
    rp2ClassX2_ne_zero a

/-- The dual space `Hom_{𝔽₂}(H^2(ℝℙ²; 𝔽₂), 𝔽₂)` has dimension `1`. -/
theorem rp2_H2_dual_finrank :
    Module.finrank (ZMod 2)
      (Module.Dual (ZMod 2) ((mod2SingularCohomology 2).obj (op rp2Top))) = 1 := by
  have : FiniteDimensional (ZMod 2) ((mod2SingularCohomology 2).obj (op rp2Top)) :=
    Module.finite_of_finrank_pos (by rw [mod2SingularCohomology_rp2_finrank.2.2.1]; decide)
  let e : (mod2SingularCohomology 2).obj (op rp2Top) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [mod2SingularCohomology_rp2_finrank.2.2.1, Module.finrank_self])
  let eDual : Module.Dual (ZMod 2) ((mod2SingularCohomology 2).obj (op rp2Top)) ≃ₗ[ZMod 2] ZMod 2 :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf (ZMod 2) (ZMod 2) (ZMod 2))
  rw [eDual.finrank_eq, Module.finrank_self]

/-- `rp2KroneckerEval` is a nonzero linear functional on `H^2(ℝℙ²; 𝔽₂)`. -/
theorem rp2KroneckerEval_ne_zero : rp2KroneckerEval ≠ 0 := by
  intro h
  have h1 := rp2KroneckerEval_cup_self
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Every nonzero linear functional `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2` equals
`rp2KroneckerEval`. -/
theorem rp2_eval_eq_of_ne_zero
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (h : eval ≠ 0) :
    eval = rp2KroneckerEval :=
  (eq_zero_or_eq_of_finrank_one rp2_H2_dual_finrank rp2KroneckerEval_ne_zero eval).resolve_left h

/-- Every nonzero linear functional `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2` evaluates to `1` on
`x ⌣ x`. -/
theorem rp2_eval_cup_self_of_ne_zero
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (h : eval ≠ 0) :
    eval rp2ClassX2 = 1 := by
  rw [rp2_eval_eq_of_ne_zero eval h]
  exact rp2KroneckerEval_cup_self

/-- Kronecker evaluation `c ↦ ⟨c, μ⟩` on `H^2(ℝℙ²; 𝔽₂)` induced by any homology class
`μ ∈ H_2(ℝℙ²; 𝔽₂)` via universal coefficients. -/
def rp2KroneckerEvalOfHomology (μ : Mod2Homology (RealProjManifold 2) 2) :
    (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.applyₗ μ).comp
    ((universalCoeffEquiv (RealProjManifold 2) 2).toLinearMap.comp
      (mod2CohomologyEquivSingularCohomology (RealProjManifold 2) 2).symm.toLinearMap)

/-- Every nonzero fundamental class `μ ∈ H_2(ℝℙ²; 𝔽₂)` induces a nonzero Kronecker evaluation
functional, which therefore coincides identically with `rp2KroneckerEval`. -/
theorem rp2KroneckerEvalOfHomology_eq (μ : Mod2Homology (RealProjManifold 2) 2) (hμ : μ ≠ 0) :
    rp2KroneckerEvalOfHomology μ = rp2KroneckerEval := by
  apply rp2_eval_eq_of_ne_zero
  intro hzero
  rcases HMod2_rp2_two with ⟨e2⟩
  let eH : Mod2Homology (RealProjManifold 2) 2 ≃ₗ[ZMod 2] ZMod 2 :=
    (mod2HomologyEquivHMod2 (RealProjManifold 2) 2).trans e2
  let c : (mod2SingularCohomology 2).obj (op rp2Top) :=
    (mod2CohomologyEquivSingularCohomology (RealProjManifold 2) 2)
      ((universalCoeffEquiv (RealProjManifold 2) 2).symm eH.toLinearMap)
  have hval : rp2KroneckerEvalOfHomology μ c = eH μ := by
    simp [rp2KroneckerEvalOfHomology, c]
  rw [hzero, LinearMap.zero_apply] at hval
  exact hμ (eH.injective (hval.symm.trans (map_zero eH).symm))

/-! ### 2. Unconditional Poincaré Duality on `RealProjManifold 2` -/

/-- Every mod-2 singular cohomology group `H^k(ℝℙ²; 𝔽₂)` is finite-dimensional over `𝔽₂`. -/
theorem rp2_finite_cohomology (k : ℕ) :
    Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op rp2Top)) := by
  match k with
  | 0 => exact Module.finite_of_finrank_pos (by rw [mod2SingularCohomology_rp2_finrank.1]; decide)
  | 1 => exact Module.finite_of_finrank_pos (by rw [mod2SingularCohomology_rp2_finrank.2.1]; decide)
  | 2 => exact Module.finite_of_finrank_pos (by rw [mod2SingularCohomology_rp2_finrank.2.2.1]; decide)
  | n + 3 =>
    have : Subsingleton ((mod2SingularCohomology (n + 3)).obj (op rp2Top)) :=
      (mod2SingularCohomology_rp2_finrank.2.2.2 (n + 3) (by omega)).1
    exact Module.finite_def.mpr
      ⟨∅, Submodule.eq_top_iff'.mpr fun x => by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩

/-- Mod-2 singular cohomology of `RealProjManifold 2` vanishes strictly above dimension `2`. -/
theorem rp2_vanish_gt (k : ℕ) (hk : 2 < k) :
    Subsingleton ((mod2SingularCohomology k).obj (op rp2Top)) :=
  (mod2SingularCohomology_rp2_finrank.2.2.2 k (by omega)).1

/-- Unconditional Poincaré duality nondegeneracy on `RealProjManifold 2` for `rp2KroneckerEval`. -/
theorem rp2_poincare_nondeg (k : ℕ) (hk : k ≤ 2)
    (x : (mod2SingularCohomology k).obj (op rp2Top)) :
    (∀ y : (mod2SingularCohomology (2 - k)).obj (op rp2Top),
      rp2KroneckerEval (cohomologyCast rp2Top (ZMod 2) (Nat.add_sub_of_le hk) (cup x y)) = 0) →
    x = 0 := by
  intro h
  match k, hk, x, h with
  | 0, _, x, h =>
    rcases rp2_H0_eq_zero_or_one x with rfl | rfl
    · rfl
    · have h0 := h rp2ClassX2
      have h1 : cohomologyCast rp2Top (ZMod 2) (Nat.add_sub_of_le (Nat.zero_le 2))
          (cup (cohomologyOne rp2Top (ZMod 2)) rp2ClassX2) = rp2ClassX2 :=
        cup_one_left rp2ClassX2
      rw [h1] at h0
      exact absurd h0 (by rw [rp2KroneckerEval_cup_self]; decide)
  | 1, _, x, h =>
    rcases rp2_H1_eq_zero_or_x x with rfl | rfl
    · rfl
    · have h0 := h rp2ClassX
      exact absurd h0 (by rw [rp2KroneckerEval_cup_self]; decide)
  | 2, _, x, h =>
    rcases rp2_H2_eq_zero_or_x2 x with rfl | rfl
    · rfl
    · have h0 := h (cohomologyOne rp2Top (ZMod 2))
      have h1 : cohomologyCast rp2Top (ZMod 2) (Nat.add_sub_of_le (le_refl 2))
          (cup rp2ClassX2 (cohomologyOne rp2Top (ZMod 2))) = rp2ClassX2 :=
        cup_one_right rp2ClassX2
      rw [h1] at h0
      exact absurd h0 (by rw [rp2KroneckerEval_cup_self]; decide)

/-- Unconditional Poincaré duality nondegeneracy on `RealProjManifold 2` for every nonzero
top-degree evaluation functional `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2`. -/
theorem rp2_poincare_nondeg_of_eval
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0)
    (k : ℕ) (hk : k ≤ 2) (x : (mod2SingularCohomology k).obj (op rp2Top)) :
    (∀ y : (mod2SingularCohomology (2 - k)).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (Nat.add_sub_of_le hk) (cup x y)) = 0) →
    x = 0 := by
  rw [rp2_eval_eq_of_ne_zero eval heval]
  exact rp2_poincare_nondeg k hk x

/-! ### 3. Unconditional Steenrod Square, Wu Class, and Stiefel–Whitney Computation on `ℝℙ²` -/

/-- `Sq¹ x = x ⌣ x` on `RealProjManifold 2`. -/
theorem rp2_topSq_1_x :
    topSq rp2Top 1 1 rp2ClassX = cup rp2ClassX rp2ClassX :=
  topSq_self_eq_cup rp2Top 1 rp2ClassX

/-- Unconditional uniqueness of Wu classes on `RealProjManifold 2`: for EVERY nonzero linear
functional `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2`, any classes `v_0, v_1, v_2` satisfying Wu
duality with `eval` are forced to equal `v_0 = 1`, `v_1 = x`, `v_2 = 0`. -/
theorem rp2_wu_classes_unique
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0)
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top))
    (v2 : (mod2SingularCohomology 2).obj (op rp2Top))
    (hv0 : ∀ y : (mod2SingularCohomology 2).obj (op rp2Top),
      eval (topSq rp2Top 2 0 y) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (cup v0 y)))
    (hv1 : ∀ y : (mod2SingularCohomology 1).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (topSq rp2Top 1 1 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (cup v1 y)))
    (hv2 : ∀ y : (mod2SingularCohomology 0).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (topSq rp2Top 0 2 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.add_zero 2) (cup v2 y))) :
    v0 = cohomologyOne rp2Top (ZMod 2) ∧ v1 = rp2ClassX ∧ v2 = 0 := by
  have heq : eval = rp2KroneckerEval := rp2_eval_eq_of_ne_zero eval heval
  subst heq
  have hv0_eq : v0 = cohomologyOne rp2Top (ZMod 2) := by
    rcases rp2_H0_eq_zero_or_one v0 with rfl | rfl
    · exfalso
      have h := hv0 rp2ClassX2
      rw [topSq_zero, show cup (0 : (mod2SingularCohomology 0).obj (op rp2Top))
        rp2ClassX2 = 0 from by simp [cup], map_zero, map_zero] at h
      exact zero_ne_one (h.symm.trans rp2KroneckerEval_cup_self)
    · rfl
  have hv1_eq : v1 = rp2ClassX := by
    rcases rp2_H1_eq_zero_or_x v1 with rfl | rfl
    · exfalso
      have h := hv1 rp2ClassX
      rw [rp2_topSq_1_x, show cup (0 : (mod2SingularCohomology 1).obj (op rp2Top))
        rp2ClassX = 0 from by simp [cup], map_zero, map_zero] at h
      exact zero_ne_one (h.symm.trans rp2KroneckerEval_cup_self)
    · rfl
  have hv2_eq : v2 = 0 := by
    rcases rp2_H2_eq_zero_or_x2 v2 with rfl | rfl
    · rfl
    · exfalso
      have h := hv2 (cohomologyOne rp2Top (ZMod 2))
      rw [topSq_of_gt rp2Top (by decide : 0 < 2), map_zero, map_zero, cup_one_right] at h
      exact zero_ne_one (h.trans rp2KroneckerEval_cup_self)
  exact ⟨hv0_eq, hv1_eq, hv2_eq⟩

/-- Wu-formula degree-1 Stiefel–Whitney class from `v_0, v_1`. -/
def rp2WuFormulaW1
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top)) :
    (mod2SingularCohomology 1).obj (op rp2Top) :=
  topSq rp2Top 1 0 v1 + cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 1) (topSq rp2Top 0 1 v0)

/-- Wu-formula degree-2 Stiefel–Whitney class from `v_0, v_1, v_2`. -/
def rp2WuFormulaW2
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top))
    (v2 : (mod2SingularCohomology 2).obj (op rp2Top)) :
    (mod2SingularCohomology 2).obj (op rp2Top) :=
  topSq rp2Top 2 0 v2 +
    cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (topSq rp2Top 1 1 v1) +
    cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (topSq rp2Top 0 2 v0)

/-- Unconditional Wu-formula computation of `w_0 = 1`, `w_1 = x`, and `w_2 = x ⌣ x` on
`RealProjManifold 2` for every nonzero `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2`. -/
theorem rp2_sw_classes_unique
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0)
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top))
    (v2 : (mod2SingularCohomology 2).obj (op rp2Top))
    (hv0 : ∀ y : (mod2SingularCohomology 2).obj (op rp2Top),
      eval (topSq rp2Top 2 0 y) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (cup v0 y)))
    (hv1 : ∀ y : (mod2SingularCohomology 1).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (topSq rp2Top 1 1 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (cup v1 y)))
    (hv2 : ∀ y : (mod2SingularCohomology 0).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (topSq rp2Top 0 2 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.add_zero 2) (cup v2 y))) :
    topSq rp2Top 0 0 v0 = cohomologyOne rp2Top (ZMod 2) ∧
    rp2WuFormulaW1 v0 v1 = rp2ClassX ∧
    rp2WuFormulaW2 v0 v1 v2 = rp2ClassX2 := by
  rcases rp2_wu_classes_unique eval heval v0 v1 v2 hv0 hv1 hv2 with ⟨rfl, rfl, rfl⟩
  refine ⟨topSq_zero rp2Top 0 _, ?_, ?_⟩
  · unfold rp2WuFormulaW1
    rw [topSq_zero, topSq_of_gt rp2Top (by decide : 0 < 1), map_zero, add_zero]
  · unfold rp2WuFormulaW2
    rw [map_zero, zero_add, rp2_topSq_1_x, topSq_of_gt rp2Top (by decide : 0 < 2), map_zero,
      add_zero]

/-- On `RealProjManifold 2`, the Wu-formula second Stiefel–Whitney class equals `x ⌣ x` for
every nonzero top-degree evaluation `eval`. -/
theorem rp2_w2_eq_x2
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0)
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top))
    (v2 : (mod2SingularCohomology 2).obj (op rp2Top))
    (hv0 : ∀ y : (mod2SingularCohomology 2).obj (op rp2Top),
      eval (topSq rp2Top 2 0 y) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (cup v0 y)))
    (hv1 : ∀ y : (mod2SingularCohomology 1).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (topSq rp2Top 1 1 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (cup v1 y)))
    (hv2 : ∀ y : (mod2SingularCohomology 0).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (topSq rp2Top 0 2 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.add_zero 2) (cup v2 y))) :
    rp2WuFormulaW2 v0 v1 v2 = rp2ClassX2 :=
  (rp2_sw_classes_unique eval heval v0 v1 v2 hv0 hv1 hv2).2.2

/-- Unconditional non-vanishing of the top Stiefel–Whitney number `⟨w_2(ℝℙ²), [ℝℙ²]⟩ = 1` for
every nonzero top-degree evaluation `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2`. -/
theorem rp2_eval_w2_eq_one
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0)
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top))
    (v2 : (mod2SingularCohomology 2).obj (op rp2Top))
    (hv0 : ∀ y : (mod2SingularCohomology 2).obj (op rp2Top),
      eval (topSq rp2Top 2 0 y) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (cup v0 y)))
    (hv1 : ∀ y : (mod2SingularCohomology 1).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (topSq rp2Top 1 1 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (cup v1 y)))
    (hv2 : ∀ y : (mod2SingularCohomology 0).obj (op rp2Top),
      eval (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (topSq rp2Top 0 2 y)) =
        eval (cohomologyCast rp2Top (ZMod 2) (Nat.add_zero 2) (cup v2 y))) :
    eval (rp2WuFormulaW2 v0 v1 v2) = 1 := by
  rw [rp2_w2_eq_x2 eval heval v0 v1 v2 hv0 hv1 hv2]
  exact rp2_eval_cup_self_of_ne_zero eval heval

/-- Corollary for any nonzero fundamental class `μ ∈ H_2(ℝℙ²; 𝔽₂)`: Kronecker pairing of
`w_2(ℝℙ²)` with `μ` equals `1`. -/
theorem rp2_kronecker_w2_eq_one (μ : Mod2Homology (RealProjManifold 2) 2) (hμ : μ ≠ 0)
    (v0 : (mod2SingularCohomology 0).obj (op rp2Top))
    (v1 : (mod2SingularCohomology 1).obj (op rp2Top))
    (v2 : (mod2SingularCohomology 2).obj (op rp2Top))
    (hv0 : ∀ y : (mod2SingularCohomology 2).obj (op rp2Top),
      rp2KroneckerEvalOfHomology μ (topSq rp2Top 2 0 y) =
        rp2KroneckerEvalOfHomology μ (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (cup v0 y)))
    (hv1 : ∀ y : (mod2SingularCohomology 1).obj (op rp2Top),
      rp2KroneckerEvalOfHomology μ
          (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (topSq rp2Top 1 1 y)) =
        rp2KroneckerEvalOfHomology μ
          (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2) (cup v1 y)))
    (hv2 : ∀ y : (mod2SingularCohomology 0).obj (op rp2Top),
      rp2KroneckerEvalOfHomology μ
          (cohomologyCast rp2Top (ZMod 2) (Nat.zero_add 2) (topSq rp2Top 0 2 y)) =
        rp2KroneckerEvalOfHomology μ
          (cohomologyCast rp2Top (ZMod 2) (Nat.add_zero 2) (cup v2 y))) :
    rp2KroneckerEvalOfHomology μ (rp2WuFormulaW2 v0 v1 v2) = 1 := by
  have heval : rp2KroneckerEvalOfHomology μ ≠ 0 := by
    rw [rp2KroneckerEvalOfHomology_eq μ hμ]
    exact rp2KroneckerEval_ne_zero
  exact rp2_eval_w2_eq_one (rp2KroneckerEvalOfHomology μ) heval v0 v1 v2 hv0 hv1 hv2

/-! ### 4. Unconditional `PoincareSteenrodManifold 2` and `SmoothWuAndStiefelWhitneyCore` Values -/

/-- Exact Wu classes produced by `wuClassOfDuality` on `RealProjManifold 2` for EVERY nonzero
top-degree evaluation `eval`: `v_0 = 1`, `v_1 = x`, and `v_k = 0` for `k ≥ 2`. -/
theorem rp2_wuClassOfDuality_values
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0) :
    wuClassOfDuality rp2Top 2 eval rp2_finite_cohomology
        (rp2_poincare_nondeg_of_eval eval heval) 0 = cohomologyOne rp2Top (ZMod 2) ∧
    wuClassOfDuality rp2Top 2 eval rp2_finite_cohomology
        (rp2_poincare_nondeg_of_eval eval heval) 1 = rp2ClassX ∧
    (∀ k : ℕ, 2 ≤ k →
      wuClassOfDuality rp2Top 2 eval rp2_finite_cohomology
        (rp2_poincare_nondeg_of_eval eval heval) k = 0) := by
  let hPD := rp2_poincare_nondeg_of_eval eval heval
  have hv0 : wuClassOfDuality rp2Top 2 eval rp2_finite_cohomology hPD 0 =
      cohomologyOne rp2Top (ZMod 2) :=
    wuClassOfDuality_zero rp2Top 2 eval rp2_finite_cohomology hPD
  have hv1 : wuClassOfDuality rp2Top 2 eval rp2_finite_cohomology hPD 1 = rp2ClassX := by
    symm
    refine wuClassOfDuality_unique rp2Top 2 eval rp2_finite_cohomology hPD (by decide : 1 ≤ 2)
      fun y => ?_
    rcases rp2_H1_eq_zero_or_x y with rfl | rfl
    · simp [cup]
    · rw [rp2_topSq_1_x]
  have hvge : ∀ k : ℕ, 2 ≤ k →
      wuClassOfDuality rp2Top 2 eval rp2_finite_cohomology hPD k = 0 :=
    fun k hk => wuClassOfDuality_of_two_mul_gt rp2Top 2 eval rp2_finite_cohomology hPD (by omega)
  exact ⟨hv0, hv1, hvge⟩

/-- Unconditional `WuAdemCobordism.PoincareSteenrodManifold 2` structure on smooth `ℝℙ²`,
instantiated directly from `poincareSteenrodManifoldOfDuality`. -/
def rp2PoincareSteenrodManifold : PoincareSteenrodManifold 2 :=
  poincareSteenrodManifoldOfDuality rp2Top 2 rp2KroneckerEval
    rp2_vanish_gt rp2_finite_cohomology rp2_poincare_nondeg

/-- Exact Wu and Stiefel–Whitney classes of `rp2PoincareSteenrodManifold`:
`v_0 = 1`, `v_1 = x`, `v_k = 0` (`k ≥ 2`), and `w_0 = 1`, `w_1 = x`, `w_2 = x²`,
`w_k = 0` (`k ≥ 3`). -/
theorem rp2PoincareSteenrodManifold_classes :
    rp2PoincareSteenrodManifold.v 0 = 1 ∧
    rp2PoincareSteenrodManifold.v 1 = rp2RingX ∧
    (∀ k : ℕ, 2 ≤ k → rp2PoincareSteenrodManifold.v k = 0) ∧
    rp2PoincareSteenrodManifold.w 0 = 1 ∧
    rp2PoincareSteenrodManifold.w 1 = rp2RingX ∧
    rp2PoincareSteenrodManifold.w 2 = rp2RingX ^ 2 ∧
    (∀ k : ℕ, 3 ≤ k → rp2PoincareSteenrodManifold.w k = 0) := by
  have hwu := rp2_wuClassOfDuality_values rp2KroneckerEval rp2KroneckerEval_ne_zero
  have hv1 : rp2PoincareSteenrodManifold.v 1 = rp2RingX := by
    change DirectSum.of (fun n => (mod2SingularCohomology n).obj (op rp2Top)) 1
      (wuClassOfDuality rp2Top 2 rp2KroneckerEval rp2_finite_cohomology rp2_poincare_nondeg 1) =
      rp2RingX
    rw [hwu.2.1]; rfl
  have hvge : ∀ k : ℕ, 2 ≤ k → rp2PoincareSteenrodManifold.v k = 0 := fun k hk => by
    change DirectSum.of (fun n => (mod2SingularCohomology n).obj (op rp2Top)) k
      (wuClassOfDuality rp2Top 2 rp2KroneckerEval rp2_finite_cohomology rp2_poincare_nondeg k) = 0
    rw [hwu.2.2 k hk, map_zero]
  have hw1 : rp2PoincareSteenrodManifold.w 1 = rp2RingX := by
    rw [rp2PoincareSteenrodManifold.w_one, hv1]
  have hw2 : rp2PoincareSteenrodManifold.w 2 = rp2RingX ^ 2 := by
    rw [(rp2PoincareSteenrodManifold.sw_relations_dim2).1, hw1]
    rfl
  exact ⟨rp2PoincareSteenrodManifold.v_zero, hv1, hvge,
    rp2PoincareSteenrodManifold.w_zero, hw1, hw2,
    fun k hk => rp2PoincareSteenrodManifold.homog_eq_zero_of_gt (by omega)
      (rp2PoincareSteenrodManifold.w_mem_homog k)⟩

/-- Unconditional top Stiefel–Whitney number on smooth `ℝℙ²`:
`⟨w_2(ℝℙ²), [ℝℙ²]⟩ = 1 ∈ ZMod 2`. -/
theorem rp2PoincareSteenrodManifold_w2_eval :
    rp2PoincareSteenrodManifold.evalTop (rp2PoincareSteenrodManifold.w 2) = 1 := by
  rw [rp2PoincareSteenrodManifold_classes.2.2.2.2.2.1]
  exact rp2RingX_sq_evalTop

/-- Exact Stiefel–Whitney numbers `w_2[ℝℙ²] = 1` and `w_1²[ℝℙ²] = 1` via `swNumberOfDuality`
for every nonzero top-degree evaluation `eval : H^2(ℝℙ²; 𝔽₂) →ₗ[ZMod 2] ZMod 2`. -/
theorem rp2_swNumberOfDuality_values
    (eval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2) (heval : eval ≠ 0) :
    swNumberOfDuality rp2Top 2 eval rp2_finite_cohomology
        (rp2_poincare_nondeg_of_eval eval heval) [2] = 1 ∧
    swNumberOfDuality rp2Top 2 eval rp2_finite_cohomology
        (rp2_poincare_nondeg_of_eval eval heval) [1, 1] = 1 := by
  have heq : eval = rp2KroneckerEval := rp2_eval_eq_of_ne_zero eval heval
  subst heq
  rw [swNumberOfDuality_eq_evalTop_prod rp2Top 2 rp2KroneckerEval rp2_vanish_gt
      rp2_finite_cohomology (rp2_poincare_nondeg_of_eval rp2KroneckerEval heval) [2],
    swNumberOfDuality_eq_evalTop_prod rp2Top 2 rp2KroneckerEval rp2_vanish_gt
      rp2_finite_cohomology (rp2_poincare_nondeg_of_eval rp2KroneckerEval heval) [1, 1]]
  change rp2PoincareSteenrodManifold.evalTop (rp2PoincareSteenrodManifold.w 2 * 1) = 1 ∧
    rp2PoincareSteenrodManifold.evalTop
      (rp2PoincareSteenrodManifold.w 1 * (rp2PoincareSteenrodManifold.w 1 * 1)) = 1
  rw [mul_one, mul_one, ← sq, (rp2PoincareSteenrodManifold.sw_relations_dim2).2]
  exact ⟨rp2PoincareSteenrodManifold_w2_eval, rp2PoincareSteenrodManifold_w2_eval⟩

/-- The degree-2 Stiefel–Whitney number vector `(w_2[ℝℙ²], w_1²[ℝℙ²])` of
`rp2PoincareSteenrodManifold` equals `![1, 1]`. -/
theorem rp2PoincareSteenrodManifold_swVector2 :
    swVector2 rp2PoincareSteenrodManifold = ![1, 1] := by
  ext i
  fin_cases i
  · exact rp2PoincareSteenrodManifold_w2_eval
  · change rp2PoincareSteenrodManifold.evalTop (rp2PoincareSteenrodManifold.w 1 ^ 2) = 1
    rw [(rp2PoincareSteenrodManifold.sw_relations_dim2).2]
    exact rp2PoincareSteenrodManifold_w2_eval

end SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
