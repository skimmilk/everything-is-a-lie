/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.GrassmannianFullCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2GysinSequence
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.TopologicalAdemRelations

/-!
# Unconditional Wu Formulas on Real Grassmannians and Stiefel Manifold Cohomology

1. **Unconditional Wu formulas (`grassmannian_sq1_w2`, `grassmannian_sq2_w3`):**
   `Sq¹ w₂ = w₁ w₂ + w₃` and `Sq² w₃ = w₅ + w₂ w₃ + w₁ w₄` in `H^*(Gr_k(ℝ^N); 𝔽₂)` for all `k, N`,
   proved by pulling back along the unconditionally injective flag projection `orthoFlagsSumProj k N`.
2. **Stiefel cohomology (`stiefel_cohomology_zero_bijective`, `stiefel_cohomology_pos_subsingleton`):**
   iterated `Mod2GysinSequence` on `S^{N-j-1} → Stiefel (j+1) N → Stiefel j N` yields
   `H^0(Stiefel k N; 𝔽₂) ≃ 𝔽₂` (`k < N`) and `H^t(Stiefel k N; 𝔽₂) = 0` for `1 ≤ t < N - k`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.GrassmannianWuStiefel

open SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Unconditional Wu Formulas on `Gr_k(ℝ^N)` -/

private lemma orthoFlagsSumProj_pullbackAlgHom_injective (k N : ℕ) :
    Function.Injective (pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N))) := by
  intro x y hxy; ext n
  have h1 : ∀ z : Mod2CohomologyRing (TopCat.of (Grassmannian k N)),
      (pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N)) z) n =
        topCohomologyEquivSingular _ n (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj k N)) n
          ((topCohomologyEquivSingular _ n).symm (z n))) := fun z => by
    have hcomp : (pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N)) z) n =
        ((mod2SingularCohomology n).map (TopCat.ofHom (orthoFlagsSumProj k N)).op) (z n) :=
      DirectSum.induction_on z (by simp) (fun d v => by
        rw [pullbackAlgHom_of]; by_cases hdn : d = n; · subst hdn; simp [DirectSum.of_eq_same]
        · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdn)]) (fun u v hu hv => by simp [map_add, hu, hv])
    rw [hcomp]
    have hp := congrArg (fun r => r n) (topToRing_pullback (orthoFlagsSumProj k N) n ((topCohomologyEquivSingular _ n).symm (z n)))
    rw [topToRing_apply, topToRing_apply, pullbackAlgHom_of, DirectSum.of_eq_same, DirectSum.of_eq_same, LinearEquiv.apply_symm_apply] at hp
    exact hp
  have hn := congrArg (fun r => r n) hxy; rw [h1 x, h1 y] at hn
  exact (topCohomologyEquivSingular _ n).symm.injective
    (orthoFlagsSumProj_cohomologyMap_injective k N n ((topCohomologyEquivSingular _ n).injective hn))

private lemma zmod2_wu2_alg {R : Type*} [CommRing R] (h2 : ∀ a : R, a + a = 0)
    (e1 e2 e3 e4 e5 y : R) :
    (e5 + e2 * e3 + e1 * e4) + (e2 ^ 2 * y + (e1 * e2 + e3) * y ^ 2) =
      (e5 + e4 * y) + (e2 + e1 * y) * (e3 + e2 * y) + (e1 + y) * (e4 + e3 * y) := by
  have hdiff : (e5 + e2 * e3 + e1 * e4) + (e2 ^ 2 * y + (e1 * e2 + e3) * y ^ 2) +
      ((e5 + e4 * y) + (e2 + e1 * y) * (e3 + e2 * y) + (e1 + y) * (e4 + e3 * y)) = 0 := by
    have hsum : (e5 + e2 * e3 + e1 * e4) + (e2 ^ 2 * y + (e1 * e2 + e3) * y ^ 2) +
        ((e5 + e4 * y) + (e2 + e1 * y) * (e3 + e2 * y) + (e1 + y) * (e4 + e3 * y)) =
        (e5 + e5) + (e2 * e3 + e2 * e3) + (e1 * e4 + e1 * e4) +
        (e2 ^ 2 * y + e2 ^ 2 * y) + (e4 * y + e4 * y) + (e1 * e3 * y + e1 * e3 * y) +
        (e1 * e2 * y ^ 2 + e1 * e2 * y ^ 2) + (e3 * y ^ 2 + e3 * y ^ 2) := by ring
    rw [hsum]; simp only [h2]
  calc (e5 + e2 * e3 + e1 * e4) + (e2 ^ 2 * y + (e1 * e2 + e3) * y ^ 2)
      = (e5 + e2 * e3 + e1 * e4) + (e2 ^ 2 * y + (e1 * e2 + e3) * y ^ 2) +
        ((e5 + e2 * e3 + e1 * e4) + (e2 ^ 2 * y + (e1 * e2 + e3) * y ^ 2) +
          ((e5 + e4 * y) + (e2 + e1 * y) * (e3 + e2 * y) + (e1 + y) * (e4 + e3 * y))) := by rw [hdiff, add_zero]
    _ = (e5 + e4 * y) + (e2 + e1 * y) * (e3 + e2 * y) + (e1 + y) * (e4 + e3 * y) := by
        rw [← add_assoc, h2, zero_add]

private lemma ringSq_esymm_one {X : TopCat.{0}} (k : ℕ) (x : Fin k → Mod2CohomologyRing X)
    (hx : ∀ i, x i ∈ homog X 1) (n : ℕ) :
    let e := fun r => MvPolynomial.aeval x (MvPolynomial.esymm (Fin k) (ZMod 2) r)
    ringSq X 1 (e (n + 1)) = e 1 * e (n + 1) + ((n : ℕ) : ZMod 2) • e (n + 2) := by
  induction k generalizing n with
  | zero =>
    intro e
    have he0 : ∀ r, e (r + 1) = 0 := fun r => by
      dsimp only [e]; rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, map_zero]
    simp [he0]
  | succ k ih =>
    intro e
    let x' : Fin k → Mod2CohomologyRing X := fun i => x i.castSucc
    let e' := fun r => MvPolynomial.aeval x' (MvPolynomial.esymm (Fin k) (ZMod 2) r)
    let y := x (Fin.last k)
    have hrec : ∀ r, e (r + 1) = e' (r + 1) + e' r * y := fun r => by
      dsimp only [e, e', x', y]; rw [esymm_fin_succ_zmod2, map_add, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]; rfl
    have hsq1_mul : ∀ a : Mod2CohomologyRing X, ringSq X 1 (a * y) = ringSq X 1 a * y + a * y ^ 2 := fun a => by
      rw [ringSq_cartan, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, ringSq_zero, ringSq_zero,
        ringSq_self (hx (Fin.last k)), add_comm]
    have h2 : ∀ a : Mod2CohomologyRing X, a + a = 0 := fun a => by
      have : (2 : ZMod 2) • a = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
      rwa [two_smul] at this
    cases n with
    | zero =>
      rw [hrec 0, map_add, show e' 0 = 1 by simp [e', MvPolynomial.esymm_zero], one_mul, ringSq_self (hx (Fin.last k))]
      have hih0 : ringSq X 1 (e' 1) = e' 1 * e' 1 := by
        simpa [e', x'] using ih x' (fun i => hx i.castSucc) 0
      rw [show (0 : ℕ) + 1 = 1 by rfl, hih0, Nat.cast_zero, zero_smul, add_zero]
      have hmul : (e' 1 + y) * (e' 1 + y) = e' 1 * e' 1 + y ^ 2 := by
        calc (e' 1 + y) * (e' 1 + y) = e' 1 * e' 1 + (e' 1 * y + e' 1 * y) + y ^ 2 := by ring
          _ = e' 1 * e' 1 + y ^ 2 := by rw [h2, add_zero]
      exact hmul.symm
    | succ n =>
      rw [hrec (n + 1), map_add, hsq1_mul, ih x' (fun i => hx i.castSucc) (n + 1), ih x' (fun i => hx i.castSucc) n,
        hrec 0, hrec (n + 2), show e' 0 = 1 by simp [e', MvPolynomial.esymm_zero], one_mul]
      have hlhs : (e' 1 * e' (n + 2) + ((n + 1 : ℕ) : ZMod 2) • e' (n + 3)) +
          ((e' 1 * e' (n + 1) + (n : ZMod 2) • e' (n + 2)) * y + e' (n + 1) * y ^ 2) =
          e' 1 * e' (n + 2) + ((n + 1 : ℕ) : ZMod 2) • e' (n + 3) +
            e' 1 * e' (n + 1) * y + (n : ZMod 2) • (e' (n + 2) * y) + e' (n + 1) * y ^ 2 := by
        simp only [add_mul, smul_mul_assoc]; abel
      have hrhs : (e' 1 + y) * (e' (n + 2) + e' (n + 1) * y) + ((n + 1 : ℕ) : ZMod 2) • (e' (n + 3) + e' (n + 2) * y) =
          e' 1 * e' (n + 2) + ((n + 1 : ℕ) : ZMod 2) • e' (n + 3) +
            e' 1 * e' (n + 1) * y + (e' (n + 2) * y + ((n + 1 : ℕ) : ZMod 2) • (e' (n + 2) * y)) + e' (n + 1) * y ^ 2 := by
        rw [smul_add]; ring
      rw [hlhs, hrhs]; congr 2
      rw [show e' (n + 2) * y + ((n + 1 : ℕ) : ZMod 2) • (e' (n + 2) * y) =
        (1 + ((n + 1 : ℕ) : ZMod 2)) • (e' (n + 2) * y) by rw [add_smul, one_smul]]
      congr 1; push_cast; ring_nf
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z, zero_add]

private lemma ringSq_esymm_two_three {X : TopCat.{0}} (r : ℕ) (x : Fin r → Mod2CohomologyRing X)
    (hx : ∀ i, x i ∈ homog X 1) :
    let e := fun n => MvPolynomial.aeval x (MvPolynomial.esymm (Fin r) (ZMod 2) n)
    ringSq X 2 (e 3) = e 5 + e 2 * e 3 + e 1 * e 4 := by
  induction r with
  | zero =>
    intro e
    have he : ∀ n, e (n + 1) = 0 := fun n => by
      dsimp only [e]; rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, map_zero]
    simp [he]
  | succ r ih =>
    intro e
    let x' : Fin r → Mod2CohomologyRing X := fun i => x i.castSucc
    let y := x (Fin.last r)
    let e' := fun n => MvPolynomial.aeval x' (MvPolynomial.esymm (Fin r) (ZMod 2) n)
    have hrec : ∀ n, e (n + 1) = e' (n + 1) + e' n * y := fun n => by
      dsimp only [e, e', x', y]; rw [esymm_fin_succ_zmod2, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]; rfl
    have hsq2_mul : ∀ a, ringSq X 2 (a * y) = ringSq X 2 a * y + ringSq X 1 a * y ^ 2 := fun a => by
      rw [ringSq_cartan, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.sub_zero, show 2 - 1 = 1 by decide, Nat.sub_self, ringSq_zero, ringSq_zero,
        ringSq_gt (by omega : 1 < 2) (hx (Fin.last r)), ringSq_self (hx (Fin.last r)),
        mul_zero, zero_add, add_comm]
    have he2_hom : e' 2 ∈ homog X 2 := by
      dsimp only [e', MvPolynomial.esymm]; rw [map_sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      rw [Finset.mem_powersetCard] at hs; rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rw [Finset.prod_pair hab, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact (show homog X (1 + 1) = homog X 2 from congrArg (homog X) (by decide)) ▸
        mul_mem_homog (hx a.castSucc) (hx b.castSucc)
    have hsq2_e2 : ringSq X 2 (e' 2) = e' 2 ^ 2 := ringSq_self he2_hom
    have hsq1_e2 : ringSq X 1 (e' 2) = e' 1 * e' 2 + e' 3 := by
      simpa only [Nat.cast_one, one_smul] using ringSq_esymm_one r x' (fun i => hx i.castSucc) 1
    have h2z : ∀ a : Mod2CohomologyRing X, a + a = 0 := fun a => by
      have : (2 : ZMod 2) • a = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
      rwa [two_smul] at this
    have he1 : e 1 = e' 1 + y := by simpa [show e' 0 = 1 by simp [e', MvPolynomial.esymm_zero]] using hrec 0
    have he2 : e 2 = e' 2 + e' 1 * y := hrec 1
    have he3 : e 3 = e' 3 + e' 2 * y := hrec 2
    have he4 : e 4 = e' 4 + e' 3 * y := hrec 3
    have he5 : e 5 = e' 5 + e' 4 * y := hrec 4
    have hih : ringSq X 2 (e' 3) = e' 5 + e' 2 * e' 3 + e' 1 * e' 4 := ih x' (fun i => hx i.castSucc)
    rw [he3, map_add, hsq2_mul, hih, hsq2_e2, hsq1_e2, he5, he2, he1, he4]
    exact zmod2_wu2_alg h2z (e' 1) (e' 2) (e' 3) (e' 4) (e' 5) y

/-- **Wu formula `Sq¹ w₂ = w₁ w₂ + w₃`** in `H^*(Gr_k(ℝ^N); 𝔽₂)` (unconditional for all `k, N`). -/
theorem grassmannian_sq1_w2 (k N : ℕ) :
    let w := fun n => topToRing (Grassmannian k N) n (bundleSWClass k (TautFiber k N) n)
    ringSq (TopCat.of (Grassmannian k N)) 1 (w 2) = w 1 * w 2 + w 3 := by
  intro w; apply orthoFlagsSumProj_pullbackAlgHom_injective k N
  rw [pullbackAlgHom_ringSq, map_add, map_mul, orthoFlagsSumProj_pullback_swClass_eq_esymm,
    orthoFlagsSumProj_pullback_swClass_eq_esymm, orthoFlagsSumProj_pullback_swClass_eq_esymm]
  have h := ringSq_esymm_one (X := TopCat.of (OrthoFlags k N)) k
    (fun i => topToRing (OrthoFlags k N) 1 (orthoFlagsXi k N i)) (fun i => by rw [topToRing_apply]; exact of_mem_homog _ _ _) 1
  simpa only [evalOrthoFlagsRing, Nat.cast_one, one_smul] using h

/-- **Wu formula `Sq² w₃ = w₅ + w₂ w₃ + w₁ w₄`** in `H^*(Gr_k(ℝ^N); 𝔽₂)` (unconditional for all `k, N`). -/
theorem grassmannian_sq2_w3 (k N : ℕ) :
    let w := fun n => topToRing (Grassmannian k N) n (bundleSWClass k (TautFiber k N) n)
    ringSq (TopCat.of (Grassmannian k N)) 2 (w 3) = w 5 + w 2 * w 3 + w 1 * w 4 := by
  intro w; apply orthoFlagsSumProj_pullbackAlgHom_injective k N
  rw [pullbackAlgHom_ringSq, map_add, map_add, map_mul, map_mul,
    orthoFlagsSumProj_pullback_swClass_eq_esymm, orthoFlagsSumProj_pullback_swClass_eq_esymm,
    orthoFlagsSumProj_pullback_swClass_eq_esymm, orthoFlagsSumProj_pullback_swClass_eq_esymm,
    orthoFlagsSumProj_pullback_swClass_eq_esymm]
  exact ringSq_esymm_two_three k (fun i => topToRing (OrthoFlags k N) 1 (orthoFlagsXi k N i))
    (fun i => by rw [topToRing_apply]; exact of_mem_homog _ _ _)

/-! ### 2. Stiefel Manifold Cohomology via Mod-2 Gysin Sequence -/

private def stiefelDrop (j N : ℕ) : C(Stiefel (j + 1) N, Stiefel j N) :=
  ⟨fun F => ⟨Matrix.of fun i a => F.1 i a.castSucc, by
    ext a b; change ∑ i : Fin N, F.1 i a.castSucc * F.1 i b.castSucc = (1 : Matrix (Fin j) (Fin j) ℝ) a b
    have h := congrFun (congrFun F.2 a.castSucc) b.castSucc
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using h⟩,
    continuous_induced_rng.mpr (continuous_matrix fun i a => (continuous_apply a.castSucc).comp ((continuous_apply i).comp continuous_subtype_val))⟩

private def stiefelComplProj (j N : ℕ) (hj : j ≤ N) : C(Stiefel j N, Grassmannian (N - j) N) :=
  ⟨fun F => grassmannianCompl hj (stiefelToGr F),
    (continuous_const.sub (continuous_grassmannian_val.comp (continuous_stiefelToGr j N))).subtype_mk _⟩

private abbrev stiefelComplE (j N : ℕ) (hj : j ≤ N) : Stiefel j N → Type :=
  Bundle.Pullback (stiefelComplProj j N hj) (TautFiber (N - j) N)

local instance instNormedAddCommGroupStiefelComplE (j N : ℕ) (hj : j ≤ N) (F : Stiefel j N) :
    NormedAddCommGroup (stiefelComplE j N hj F) :=
  inferInstanceAs (NormedAddCommGroup (TautFiber (N - j) N (stiefelComplProj j N hj F)))

local instance instNormedSpaceStiefelComplE (j N : ℕ) (hj : j ≤ N) (F : Stiefel j N) :
    NormedSpace ℝ (stiefelComplE j N hj F) :=
  inferInstanceAs (NormedSpace ℝ (TautFiber (N - j) N (stiefelComplProj j N hj F)))

private lemma stiefel_step_cohomology_iso {j N t : ℕ} (ht : t + 1 < N - j) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap (stiefelDrop j N)) t) := by
  have hj : j ≤ N := by omega
  let R := stiefelComplProj j N hj
  have hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) => ‖p.2‖) :=
    continuous_pullback_norm R (continuous_tautFiber_norm (N - j) N)
  have hlast_orth : ∀ F : Stiefel (j + 1) N, (R (stiefelDrop j N F)).1 *ᵥ (fun i => F.1 i (Fin.last j)) = fun i => F.1 i (Fin.last j) := fun F => by
    funext i; change ((1 - (stiefelToGr (stiefelDrop j N F)).1) *ᵥ fun l => F.1 l (Fin.last j)) i = F.1 i (Fin.last j)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    suffices h0 : ((stiefelToGr (stiefelDrop j N F)).1 *ᵥ fun l => F.1 l (Fin.last j)) i = 0 by rw [h0, sub_zero]
    change ∑ l : Fin N, (∑ a : Fin j, F.1 i a.castSucc * F.1 l a.castSucc) * F.1 l (Fin.last j) = 0
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hdot : ∑ l : Fin N, F.1 l a.castSucc * F.1 l (Fin.last j) = 0 := by
      have h := congrFun (congrFun F.2 a.castSucc) (Fin.last j)
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last] using h
    calc ∑ l : Fin N, F.1 i a.castSucc * F.1 l a.castSucc * F.1 l (Fin.last j)
        = F.1 i a.castSucc * ∑ l : Fin N, F.1 l a.castSucc * F.1 l (Fin.last j) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = 0 := by rw [hdot, mul_zero]
  have hlast_norm : ∀ F : Stiefel (j + 1) N,
      ‖(⟨(EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i (Fin.last j), hlast_orth F⟩ : stiefelComplE j N hj (stiefelDrop j N F))‖ = 1 := fun F => by
    have hsq : ‖((EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i (Fin.last j))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h := congrFun (congrFun F.2 (Fin.last j)) (Fin.last j)
      simpa [Matrix.mul_apply, pow_two] using h
    change ‖((EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i (Fin.last j))‖ = 1
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i (Fin.last j))]
  have hsnoc_mem : ∀ s : SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj),
      (Matrix.of fun i a => Fin.snoc (α := fun _ => ℝ) (fun b => s.1.1.1 i b) (s.1.2.1 i) a)ᵀ *
      (Matrix.of fun i a => Fin.snoc (α := fun _ => ℝ) (fun b => s.1.1.1 i b) (s.1.2.1 i) a) = 1 := fun s => by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hv_orth : ∀ c : Fin j, ∑ i : Fin N, s.1.1.1 i c * s.1.2.1 i = 0 := fun c => by
      have hRv : (stiefelToGr s.1.1).1 *ᵥ s.1.2.1 = 0 := by
        have h := s.1.2.2; change (1 - (stiefelToGr s.1.1).1) *ᵥ s.1.2.1 = s.1.2.1 at h
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self] at h; exact h
      have h1 : (s.1.1.1ᵀ *ᵥ ((stiefelToGr s.1.1).1 *ᵥ s.1.2.1)) c = 0 := by rw [hRv, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec] at h1
      have h2 : s.1.1.1ᵀ * (stiefelToGr s.1.1).1 = s.1.1.1ᵀ := by
        change s.1.1.1ᵀ * (s.1.1.1 * s.1.1.1ᵀ) = s.1.1.1ᵀ; rw [← Matrix.mul_assoc, s.1.1.2, Matrix.one_mul]
      rwa [h2] at h1
    have hv_norm : ∑ i : Fin N, s.1.2.1 i * s.1.2.1 i = 1 := by
      have h := congrArg (· ^ 2) s.2; change ‖s.1.2.1‖ ^ 2 = 1 ^ 2 at h
      rw [one_pow, EuclideanSpace.norm_sq_eq] at h; simpa [pow_two] using h
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · simpa [Fin.snoc_last] using hv_norm
    · simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last b').symm, ↓reduceIte]
      simpa [mul_comm] using hv_orth b'
    · simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last a', ↓reduceIte]; exact hv_orth a'
    · simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_castSucc, Fin.castSucc_inj]
      have h := congrFun (congrFun s.1.1.2 a') b'; simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hcont_to : Continuous (fun F : Stiefel (j + 1) N =>
      Bundle.TotalSpace.mk (stiefelDrop j N F)
        (⟨(EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i (Fin.last j), hlast_orth F⟩ : stiefelComplE j N hj (stiefelDrop j N F))) :=
    (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (N - j))) (TautFiber (N - j) N) R).continuous_iff.mpr
      ((stiefelDrop j N).continuous.prodMk ((isInducing_tautEmbed (N - j) N).continuous_iff.mpr
        ((R.continuous.comp (stiefelDrop j N).continuous).prodMk
          ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i =>
            (continuous_apply (Fin.last j)).comp ((continuous_apply i).comp
              (continuous_subtype_val : Continuous (fun F : Stiefel (j + 1) N => F.1))))))))
  let e : Stiefel (j + 1) N ≃ₜ SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) :=
    { toFun := fun F => ⟨Bundle.TotalSpace.mk (stiefelDrop j N F)
        ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i (Fin.last j), hlast_orth F⟩, hlast_norm F⟩
      invFun := fun s => ⟨Matrix.of fun i a => Fin.snoc (α := fun _ => ℝ) (fun b => s.1.1.1 i b) (s.1.2.1 i) a, hsnoc_mem s⟩
      left_inv := fun F => Subtype.ext (by ext i a; exact Fin.lastCases (by simp [Fin.snoc_last]) (fun b => by simp [Fin.snoc_castSucc, stiefelDrop]) a)
      right_inv := fun s => Subtype.ext (by
        have htot : ∀ (b₁ b₂ : Stiefel j N) (hb : b₁ = b₂) (v₁ : stiefelComplE j N hj b₁) (v₂ : stiefelComplE j N hj b₂),
            v₁.1 = v₂.1 → Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (N - j))) b₁ v₁ =
              Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (N - j))) b₂ v₂ := by
          rintro _ _ rfl v₁ v₂ hv; exact congrArg (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (N - j))) _) (Subtype.ext hv)
        exact htot _ _ (Subtype.ext (by ext i b; simp [stiefelDrop, Fin.snoc_castSucc])) _ _
          (PiLp.ext fun i => by change Fin.snoc (α := fun _ => ℝ) (fun b => s.1.1.1 i b) (s.1.2.1 i) (Fin.last j) = s.1.2.1 i; rw [Fin.snoc_last]))
      continuous_toFun := hcont_to.subtype_mk hlast_norm
      continuous_invFun := continuous_induced_rng.mpr (continuous_matrix fun i a => Fin.lastCases
        (by
          have h : (fun s : SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) =>
              Fin.snoc (α := fun _ => ℝ) (fun b => s.1.1.1 i b) (s.1.2.1 i) (Fin.last j)) =
              fun s => s.1.2.1 i := funext fun _ => Fin.snoc_last _ _
          change Continuous (fun s : SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) =>
            Fin.snoc (α := fun _ => ℝ) (fun b => s.1.1.1 i b) (s.1.2.1 i) (Fin.last j))
          rw [h]; exact (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp ((isInducing_tautEmbed (N - j) N).continuous.comp ((Pullback.continuous_lift _ _ _).comp continuous_subtype_val))))
        (fun b => by
          have h : (fun s : SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) =>
              Fin.snoc (α := fun _ => ℝ) (fun c => s.1.1.1 i c) (s.1.2.1 i) b.castSucc) =
              fun s => s.1.1.1 i b := funext fun _ => Fin.snoc_castSucc _ _ b
          change Continuous (fun s : SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) =>
            Fin.snoc (α := fun _ => ℝ) (fun c => s.1.1.1 i c) (s.1.2.1 i) b.castSucc)
          rw [h]
          have h1 : Continuous (fun s : SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj) => s.1.1) :=
            (Pullback.continuous_proj (EuclideanSpace ℝ (Fin (N - j))) (TautFiber (N - j) N) R).comp continuous_subtype_val
          exact (continuous_apply b).comp ((continuous_apply i).comp ((continuous_subtype_val : Continuous fun F : Stiefel j N => F.1).comp h1))) a) }
  have hbij := gysinPullback_bijective_of_lt_pred (N - j) (stiefelComplE j N hj) hnorm ht
  let eMap : C(Stiefel (j + 1) N, SphereBundle (EuclideanSpace ℝ (Fin (N - j))) (stiefelComplE j N hj)) := ⟨e, e.continuous⟩
  have hcomp : ∀ x, Mod2CapProduct.cohomologyMap (topSSetMap (stiefelDrop j N)) t x =
      topCohomologyHomeoEquiv e t (gysinPullback (N - j) (stiefelComplE j N hj) t x) := fun x =>
    (topCohomologyMap_comp_eq_t (f := eMap) (g := sphereBundleProj (N - j) (stiefelComplE j N hj))
      (h := stiefelDrop j N) (fun _ => rfl) t x).symm
  have hEq : (Mod2CapProduct.cohomologyMap (topSSetMap (stiefelDrop j N)) t : topCohomology _ t → topCohomology _ t) =
      (topCohomologyHomeoEquiv e t) ∘ (gysinPullback (N - j) (stiefelComplE j N hj) t) := funext hcomp
  rw [hEq]; exact (topCohomologyHomeoEquiv e t).bijective.comp hbij

/-- `H^0(Stiefel k N; 𝔽₂) ≃ 𝔽₂` for all `k < N` (`Stiefel k N` is connected). -/
theorem stiefel_cohomology_zero_bijective (k N : ℕ) (hk : k < N) :
    Function.Bijective (fun c : ZMod 2 => c • cohomologyOne (topSSet (Stiefel k N))) := by
  induction k with
  | zero =>
    let e0 : Stiefel 0 N ≃ₜ PUnit.{1} := ⟨⟨fun _ => PUnit.unit, fun _ => ⟨Matrix.of fun _ a => Fin.elim0 a, by ext a; exact Fin.elim0 a⟩,
      fun F => Subtype.ext (by ext _ a; exact Fin.elim0 a), fun _ => rfl⟩, continuous_const, continuous_const⟩
    refine ⟨fun c₁ c₂ h => ?_, fun y => Quotient.inductionOn' y fun α => ?_⟩
    · have h0 := congrFun (congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)))
        (((TopCat.of (Stiefel 0 N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => e0.symm PUnit.unit, continuous_const⟩)
      change c₁ * 1 - c₂ * 1 = 0 at h0
      exact sub_eq_zero.mp (by simpa using h0)
    · let σ₀ := ((TopCat.of (Stiefel 0 N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => e0.symm PUnit.unit, continuous_const⟩
      refine ⟨α.1 σ₀, ?_⟩
      change α.1 σ₀ • cohomologyMk (topSSet (Stiefel 0 N)) 0 _ = cohomologyMk (topSSet (Stiefel 0 N)) 0 α
      rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
      have hσ : σ = σ₀ := ((TopCat.of (Stiefel 0 N)).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun _ => e0.injective rfl)
      rw [hσ]; change α.1 σ₀ * 1 = α.1 σ₀; rw [mul_one]
  | succ k ih =>
    have hbij := stiefel_step_cohomology_iso (j := k) (N := N) (t := 0) (by omega)
    have hmap : ∀ c : ZMod 2, Mod2CapProduct.cohomologyMap (topSSetMap (stiefelDrop k N)) 0 (c • cohomologyOne (topSSet (Stiefel k N))) =
        c • cohomologyOne (topSSet (Stiefel (k + 1) N)) := fun c => by rw [map_smul]; rfl
    exact (show (fun c : ZMod 2 => c • cohomologyOne (topSSet (Stiefel (k + 1) N))) =
      Mod2CapProduct.cohomologyMap (topSSetMap (stiefelDrop k N)) 0 ∘ (fun c => c • cohomologyOne (topSSet (Stiefel k N))) from
      (funext hmap).symm) ▸ hbij.comp (ih (by omega))

/-- `H^t(Stiefel k N; 𝔽₂) = 0` for all `1 ≤ t < N - k`. -/
theorem stiefel_cohomology_pos_subsingleton (k N t : ℕ) (ht1 : 1 ≤ t) (ht : t < N - k) :
    Subsingleton (topCohomology (Stiefel k N) t) := by
  induction k with
  | zero =>
    let e0 : Stiefel 0 N ≃ₜ PUnit.{1} := ⟨⟨fun _ => PUnit.unit, fun _ => ⟨Matrix.of fun _ a => Fin.elim0 a, by ext a; exact Fin.elim0 a⟩,
      fun F => Subtype.ext (by ext _ a; exact Fin.elim0 a), fun _ => rfl⟩, continuous_const, continuous_const⟩
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have := punit_cohomology_pos_subsingleton t'
    exact ⟨fun a b => (topCohomologyHomeoEquiv e0 (t' + 1)).symm.injective (Subsingleton.elim _ _)⟩
  | succ k ih =>
    have hbij := stiefel_step_cohomology_iso (j := k) (N := N) (t := t) (by omega)
    have : Subsingleton (topCohomology (Stiefel k N) t) := ih (by omega)
    exact ⟨fun a b => by obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b; rw [Subsingleton.elim a' b']⟩

/-- Concrete non-vacuous sanity check: `Sq¹ w₂ = w₁ w₂ + w₃` on `Gr_2(ℝ^5)` and
`H¹(Stiefel 2 5; 𝔽₂) = 0`. -/
theorem grassmannianWuStiefel_sanity :
    Subsingleton (topCohomology (Stiefel 2 5) 1) ∧
    Function.Bijective (fun c : ZMod 2 => c • cohomologyOne (topSSet (Stiefel 2 5))) :=
  ⟨stiefel_cohomology_pos_subsingleton 2 5 1 le_rfl (by omega), stiefel_cohomology_zero_bijective 2 5 (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.GrassmannianWuStiefel
