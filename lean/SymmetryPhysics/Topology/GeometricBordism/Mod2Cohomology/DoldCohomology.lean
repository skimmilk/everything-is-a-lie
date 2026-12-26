/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.DoldThomPair

/-!
# Mod-2 Cohomology Ring and Steenrod Squares of Dold Manifolds `P(m, n)`

Determines the complete mod-2 singular cohomology ring `H^*(DoldManifold m n; 𝔽₂)` and its
Steenrod square action on the canonical generators `c ∈ H¹(P(m, n); 𝔽₂)` and
`d ∈ H²(P(m, n); 𝔽₂)`:

1. **Split pair exact sequence:** `doldRelToAbs_injective`, `doldRelToAbs_range`,
   `doldPairRel_lt_subsingleton`, and `doldCohomologyZeroEquiv`.
2. **Generators, shift, and Steenrod squares:**
   - `doldC m n := π^*(rpGen m) ∈ H¹(P(m, n); 𝔽₂)`,
   - `doldD m n := w₂(DoldTautFiber m n) ∈ H²(P(m, n); 𝔽₂)`,
   - `doldTaut_w1_eq_doldC`: `w₁(DoldTautFiber m n) = doldC m n`,
   - `doldShift m n k : H^k(P(m, n); 𝔽₂) →ₗ H^{k+2}(P(m, n+1); 𝔽₂)`,
   - `doldShift_cup_eq`: `cup y (doldD m (n + 1)) = doldShift m n k (z₀^* y)`,
   - `doldC_sq1`, `doldD_sq1` (`Sq¹ d = c ⌣ d`), and `doldD_sq2` (`Sq² d = d ⌣ d`).
3. **Ring structure and monomial basis:**
   - `doldCPow_of_gt` (`c^a = 0` for `a > m`), `doldDPow_of_gt` (`d^b = 0` for `b > n`),
   - `doldMonomial_ne_zero` (`c^a ⌣ d^b ≠ 0` for `a ≤ m, b ≤ n`),
   - `doldCohomology_top_equiv : H^{m+2n}(P(m, n); 𝔽₂) ≃ₗ 𝔽₂` sending `c^m d^n ↦ 1`,
   - `doldCohomology_subsingleton_of_gt`, and `doldCohomology_span`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.Dold

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Split Pair Exact Sequence for `(P(m, n + 1), doldBaseSet m (n + 1))` -/

private def doldBaseSetHomeomorphRP (m n : ℕ) :
    ↥(doldBaseSet m n) ≃ₜ RealProjManifold m where
  toFun p := doldBaseProj m n p.1
  invFun r := ⟨doldZeroIncl m n r, ⟨r, rfl⟩⟩
  left_inv p := by rcases p with ⟨_, r, rfl⟩; exact Subtype.ext (congrArg (doldZeroIncl m n) (doldBaseProj_comp_zeroIncl m n r))
  right_inv := doldBaseProj_comp_zeroIncl m n
  continuous_toFun := (doldBaseProj m n).continuous.comp continuous_subtype_val
  continuous_invFun := (doldZeroIncl m n).continuous.subtype_mk _

private def doldBaseSubcomplexEquiv (m n k : ℕ) :
    Mod2CapProduct.Cohomology
      ((subspaceSubcomplex (DoldManifold m n) (doldBaseSet m n) :
        (topSSet (DoldManifold m n)).Subcomplex) : SSet.{0}) k ≃ₗ[ZMod 2]
      topCohomology (RealProjManifold m) k :=
  (LinearEquiv.ofBijective
    (Mod2CapProduct.cohomologyMap (subspaceSSetIso (DoldManifold m n) (doldBaseSet m n)).hom k)
    (cohomologyMap_bijective_of_iso (subspaceSSetIso (DoldManifold m n) (doldBaseSet m n)) k)).trans
    (topCohomologyHomeomorphEquiv (doldBaseSetHomeomorphRP m n).symm k)

private lemma doldBaseSubcomplexEquiv_comp_iota (m n k : ℕ)
    (x : topCohomology (DoldManifold m n) k) :
    doldBaseSubcomplexEquiv m n k
      (Mod2CapProduct.cohomologyMap (subspaceSubcomplex (DoldManifold m n) (doldBaseSet m n)).ι k x) =
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) k x := by
  refine Quotient.inductionOn' x fun α => ?_
  dsimp only [doldBaseSubcomplexEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    topCohomologyHomeomorphEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk]
  change cohomologyMk _ k _ = cohomologyMk _ k _
  rfl

/-- Retraction identity: `j^* ∘ π^* = id` on `H^k(ℝℙ^m; 𝔽₂)`. -/
lemma doldZeroIncl_comp_baseProj_cohomology (m n k : ℕ) (x : topCohomology (RealProjManifold m) k) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) k
      (Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m n)) k x) = x :=
  (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (doldBaseProj_comp_zeroIncl m n) k x).trans
    (topCohomologyMap_id_t (fun _ => rfl) k x)

/-- Restriction `H^k(P(m, n); 𝔽₂) → H^k(doldBaseSet m n; 𝔽₂)` is surjective in every degree. -/
lemma doldBaseSubcomplex_iota_surjective (m n k : ℕ) :
    Function.Surjective
      (Mod2CapProduct.cohomologyMap (subspaceSubcomplex (DoldManifold m n) (doldBaseSet m n)).ι k) := fun y =>
  ⟨Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m n)) k (doldBaseSubcomplexEquiv m n k y),
    (doldBaseSubcomplexEquiv m n k).injective (by rw [doldBaseSubcomplexEquiv_comp_iota, doldZeroIncl_comp_baseProj_cohomology])⟩

/-- In the pair `(P(m, n + 1), doldBaseSet m (n + 1))`, `relToAbs` is injective in every degree. -/
theorem doldRelToAbs_injective (m n k : ℕ) :
    Function.Injective
      (relToAbs (topSSet (DoldManifold m (n + 1)))
        (subspaceSubcomplex (DoldManifold m (n + 1)) (doldBaseSet m (n + 1))) k) := by
  cases k with
  | zero => exact relToAbs_zero_injective _ _
  | succ r =>
    rw [← LinearMap.ker_eq_bot, ← pairLES_exact_at_rel, LinearMap.range_eq_bot]
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := doldBaseSubcomplex_iota_surjective m (n + 1) r y
    exact LinearMap.mem_ker.mp
      ((pairLES_exact_at_sub (topSSet (DoldManifold m (n + 1)))
        (subspaceSubcomplex (DoldManifold m (n + 1)) (doldBaseSet m (n + 1))) r) ▸ ⟨x, rfl⟩)

/-- Image of `relToAbs` equals `ker (doldZeroIncl^*)` in every degree. -/
theorem doldRelToAbs_range (m n k : ℕ) :
    LinearMap.range
      (relToAbs (topSSet (DoldManifold m (n + 1)))
        (subspaceSubcomplex (DoldManifold m (n + 1)) (doldBaseSet m (n + 1))) k) =
      LinearMap.ker (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) k) := by
  rw [pairLES_exact_at_abs]; ext x; simp only [LinearMap.mem_ker]
  rw [← doldBaseSubcomplexEquiv_comp_iota m (n + 1) k x]
  exact ⟨fun h => by rw [h, map_zero], fun h => (doldBaseSubcomplexEquiv m (n + 1) k).injective (h.trans (map_zero _).symm)⟩

/-- Relative cohomology of `(P(m, n + 1), P(m, 0))` vanishes in degrees `k < 2`. -/
lemma doldPairRel_lt_subsingleton (m n : ℕ) {k : ℕ} (hk : k < 2) :
    Subsingleton (topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) k) :=
  (doldPairRelEquiv m n k).toEquiv.subsingleton_congr.mpr
    (thom_relCohomology_lt_subsingleton 2 (DoldTautFiber m n) hk)

/-- In degrees `k < 2`, `j^* : H^k(P(m, n + 1); 𝔽₂) → H^k(ℝℙ^m; 𝔽₂)` is injective (inverse to `π^*`). -/
lemma doldZeroIncl_injective_of_lt (m n : ℕ) {k : ℕ} (hk : k < 2) :
    Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) k) := by
  rw [← LinearMap.ker_eq_bot, ← doldRelToAbs_range m n k, LinearMap.range_eq_bot]
  have := doldPairRel_lt_subsingleton m n hk
  exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero]; rfl

/-- `H^0(P(m, n); 𝔽₂) ≃ₗ 𝔽₂` sending `cohomologyOne ↦ 1`. -/
def doldCohomologyZeroEquiv (m n : ℕ) : topCohomology (DoldManifold m n) 0 ≃ₗ[ZMod 2] ZMod 2 :=
  match n with
  | 0 => (topCohomologyHomeomorphEquiv (doldZeroHomeomorphRP m).symm 0).trans (rpCohomologyEquivZMod2 m 0 (Nat.zero_le m))
  | n + 1 =>
    (LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) 0)
      ⟨doldZeroIncl_injective_of_lt m n (by omega), fun y =>
        ⟨Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m (n + 1))) 0 y,
          doldZeroIncl_comp_baseProj_cohomology m (n + 1) 0 y⟩⟩).trans
      (rpCohomologyEquivZMod2 m 0 (Nat.zero_le m))

lemma doldCohomologyZeroEquiv_one (m n : ℕ) :
    doldCohomologyZeroEquiv m n (cohomologyOne (topSSet (DoldManifold m n))) = 1 := by
  cases n <;> exact rpCohomologyEquivZMod2_genPow m 0 (Nat.zero_le m)

/-! ### 2. Canonical Generators `doldC`, `doldD`, Thom Shift, and Steenrod Squares -/

/-- Canonical degree-1 generator `c := π^*(x_m) ∈ H¹(P(m, n); 𝔽₂)`. -/
def doldC (m n : ℕ) : topCohomology (DoldManifold m n) 1 :=
  Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m n)) 1 (rpGen m)

/-- Canonical degree-2 generator `d := w₂(DoldTautFiber m n) ∈ H²(P(m, n); 𝔽₂)`. -/
def doldD (m n : ℕ) : topCohomology (DoldManifold m n) 2 :=
  bundleSWClass 2 (DoldTautFiber m n) 2

lemma doldZeroIncl_pullback_c (m n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) 1 (doldC m n) = rpGen m :=
  doldZeroIncl_comp_baseProj_cohomology m n 1 (rpGen m)
lemma doldZeroIncl_pullback_d (m n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) 2 (doldD m n) = 0 :=
  (doldZeroIncl_pullback_w1_w2 m n).2
lemma doldD_zero (m : ℕ) : doldD m 0 = 0 :=
  (topCohomologyHomeomorphEquiv (doldZeroHomeomorphRP m).symm 2).injective
    ((doldZeroIncl_pullback_d m 0).trans (map_zero _).symm)
/-- First Stiefel–Whitney class of `DoldTautFiber m n` equals `doldC m n`. -/
theorem doldTaut_w1_eq_doldC (m n : ℕ) : bundleSWClass 2 (DoldTautFiber m n) 1 = doldC m n := by
  cases n with
  | zero =>
    apply (topCohomologyHomeomorphEquiv (doldZeroHomeomorphRP m).symm 1).injective
    change Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m 0)) 1 _ =
      Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m 0)) 1 _
    rw [(doldZeroIncl_pullback_w1_w2 m 0).1, doldZeroIncl_pullback_c]
  | succ n =>
    apply doldZeroIncl_injective_of_lt m n (by omega)
    rw [(doldZeroIncl_pullback_w1_w2 m (n + 1)).1, doldZeroIncl_pullback_c]
lemma doldStepIncl_pullback_c (m n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) 1 (doldC m (n + 1)) = doldC m n :=
  topCohomologyMap_comp_eq_t (h := doldBaseProj m n) (fun p => Quotient.inductionOn p fun _ => rfl) 1 (rpGen m)
lemma doldStepIncl_pullback_d (m n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) 2 (doldD m (n + 1)) = doldD m n :=
  doldStepIncl_pullback_w m n 2
/-- Thom shift map `H^k(P(m, n); 𝔽₂) →ₗ H^{k + 2}(P(m, n + 1); 𝔽₂)` via `doldPairRelEquiv`. -/
def doldShift (m n k : ℕ) :
    topCohomology (DoldManifold m n) k →ₗ[ZMod 2] topCohomology (DoldManifold m (n + 1)) (k + 2) :=
  (relToAbs (topSSet (DoldManifold m (n + 1)))
      (subspaceSubcomplex (DoldManifold m (n + 1)) (doldBaseSet m (n + 1))) (k + 2)).comp
    (((doldPairRelEquiv m n (k + 2)).symm.toLinearMap).comp (thomCupEquiv 2 (DoldTautFiber m n) k).toLinearMap)
lemma doldShift_injective (m n k : ℕ) : Function.Injective (doldShift m n k) :=
  (doldRelToAbs_injective m n (k + 2)).comp
    ((doldPairRelEquiv m n (k + 2)).symm.injective.comp (thomCupEquiv 2 (DoldTautFiber m n) k).injective)
lemma doldShift_range (m n k : ℕ) :
    LinearMap.range (doldShift m n k) =
      LinearMap.ker (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) (k + 2)) := by
  rw [← doldRelToAbs_range m n (k + 2)]
  ext y; simp only [LinearMap.mem_range, doldShift, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨z, h⟩ => ⟨(thomCupEquiv 2 (DoldTautFiber m n) k).symm (doldPairRelEquiv m n (k + 2) z),
    by rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, h]⟩⟩
private def doldDRel (m n : ℕ) : topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) 2 :=
  (doldPairRelEquiv m n 2).symm (thomClass 2 (DoldTautFiber m n))
private lemma doldPairRelEquiv_doldDRel (m n : ℕ) :
    doldPairRelEquiv m n 2 (doldDRel m n) = thomClass 2 (DoldTautFiber m n) :=
  (doldPairRelEquiv m n 2).apply_symm_apply _

private lemma doldD_succ_eq_relToAbs_doldDRel (m n : ℕ) :
    doldD m (n + 1) =
      relToAbs (topSSet (DoldManifold m (n + 1)))
        (subspaceSubcomplex (DoldManifold m (n + 1)) (doldBaseSet m (n + 1))) 2 (doldDRel m n) := by
  have hmem : doldD m (n + 1) ∈ LinearMap.range (doldShift m n 0) := by
    rw [doldShift_range]; exact LinearMap.mem_ker.mpr (doldZeroIncl_pullback_d m (n + 1))
  obtain ⟨u, hu⟩ := hmem
  have hu_ne : u ≠ 0 := fun h0 => by
    have hd0 : doldD m (n + 1) = 0 := by rw [← hu, h0, map_zero]
    have hcp : cpGen (n + 1) = 0 := by
      rw [← doldFiberIncl_pullback_w2 m (n + 1), show bundleSWClass 2 (DoldTautFiber m (n + 1)) 2 = doldD m (n + 1) from rfl,
        hd0, map_zero]
    exact cpGen_succ_ne_zero n hcp
  have hu_one : u = cohomologyOne (topSSet (DoldManifold m n)) := by
    apply (doldCohomologyZeroEquiv m n).injective; rw [doldCohomologyZeroEquiv_one]
    have hne1 : doldCohomologyZeroEquiv m n u ≠ 0 :=
      fun h => hu_ne ((doldCohomologyZeroEquiv m n).injective (h.trans (map_zero _).symm))
    revert hne1; generalize doldCohomologyZeroEquiv m n u = a; revert a; decide
  rw [← hu, hu_one]; dsimp only [doldShift, doldDRel, LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 2; exact cupRelRight_one _ _ _

lemma doldD_succ_eq_shift_one (m n : ℕ) :
    doldD m (n + 1) = doldShift m n 0 (cohomologyOne (topSSet (DoldManifold m n))) := by
  rw [doldD_succ_eq_relToAbs_doldDRel]; dsimp only [doldShift, doldDRel, LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 2; change relCohomologyCast _ _ (Nat.zero_add 2).symm (thomClass 2 (DoldTautFiber m n)) = _
  exact (cupRelRight_one _ _ _).symm

private def doldDiskContract (m n : ℕ) :
    ContinuousMap.Homotopy (doldDiskMap m n)
      ((doldStepIncl m n).comp
        ⟨fun d : DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) => d.1.1,
          (FiberBundle.continuous_proj _ (DoldTautFiber m n)).comp continuous_subtype_val⟩) :=
  have hbound : ∀ sd : unitInterval × DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n),
      ‖(Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2)).2‖ ≤ 1 := fun sd => by
    change ‖(1 - (sd.1 : ℝ)) • sd.2.1.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr sd.1.2.2)]
    nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2, norm_nonneg sd.2.1.2]
  { toFun := fun sd => doldDiskMap m n ⟨Bundle.TotalSpace.mk' _ sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2), hbound sd⟩
    continuous_toFun := (doldDiskMap m n).continuous.comp
      ((continuous_bundle_smul (DoldTautFiber m n)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk hbound)
    map_zero_left := fun ⟨⟨_, _⟩, _⟩ => congrArg (doldDiskMap m n)
      (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
    map_one_left := fun d => by
      have h0 : (⟨Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) d.1.1 ((1 - (1 : ℝ)) • d.1.2),
          hbound (1, d)⟩ : DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) =
          ⟨zeroSection (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) d.1.1, by
            show ‖(0 : DoldTautFiber m n d.1.1)‖ ≤ 1; rw [norm_zero]; exact zero_le_one⟩ :=
        Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
          change (1 - (1 : ℝ)) • d.1.2 = (0 : DoldTautFiber m n d.1.1); rw [sub_self, zero_smul])))
      exact (congrArg (doldDiskMap m n) h0).trans (doldDiskMap_zeroSection m n d.1.1) }

/-- Multiplicative shift identity: cupping with `doldD m (n + 1)` equals `doldShift m n k ∘ z₀^*`. -/
theorem doldShift_cup_eq (m n k : ℕ) (y : topCohomology (DoldManifold m (n + 1)) k) :
    cup (topSSet (DoldManifold m (n + 1))) y (doldD m (n + 1)) =
      doldShift m n k (Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) k y) := by
  let E := DoldTautFiber m n
  let hnorm := continuous_doldTautFiber_norm m n
  let z := cupRelRight (topSSet (DoldManifold m (n + 1)))
    (subspaceSubcomplex (DoldManifold m (n + 1)) (doldBaseSet m (n + 1))) y (doldDRel m n)
  have hz_abs : relToAbs _ _ (k + 2) z = cup (topSSet (DoldManifold m (n + 1))) y (doldD m (n + 1)) := by
    rw [relToAbs_cupRelRight, doldD_succ_eq_relToAbs_doldDRel]
  rw [← hz_abs]; dsimp only [doldShift, LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 1; apply (doldPairRelEquiv m n (k + 2)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (diskBundleRelEquiv E hnorm (k + 2)).injective
  apply (diskSphereRelEquiv E hnorm (k + 2)).injective
  have hlhs_simp : ∀ (r : ℕ) (w : topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) r),
      diskSphereRelEquiv E hnorm r (diskBundleRelEquiv E hnorm r (doldPairRelEquiv m n r w)) =
        doldQuotRelEquiv m n r w := fun r w => by
    change diskSphereRelEquiv E hnorm r (diskBundleRelEquiv E hnorm r
      ((diskBundleRelEquiv E hnorm r).symm ((diskSphereRelEquiv E hnorm r).symm (doldQuotRelEquiv m n r w)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hlhs_simp (k + 2) z, doldQuotRelEquiv_apply]
  have hq : topRelCohomologyMap (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) (k + 2) z =
      cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap (doldDiskMap m n)) k y)
        (diskSphereRelEquiv E hnorm 2 (diskBundleRelEquiv E hnorm 2 (thomClass 2 E))) := by
    refine (topRelCohomologyMap_cupRelRight (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) y (doldDRel m n)).trans ?_
    congr 1; rw [← doldQuotRelEquiv_apply, ← hlhs_simp 2 (doldDRel m n), doldPairRelEquiv_doldDRel]
  let pD : C(DiskBundle (EuclideanSpace ℝ (Fin 2)) E, DoldManifold m n) :=
    ⟨fun d => d.1.1, (FiberBundle.continuous_proj _ E).comp continuous_subtype_val⟩
  have hd : diskSphereRelEquiv E hnorm (k + 2) (diskBundleRelEquiv E hnorm (k + 2)
        (thomCupEquiv 2 E k (Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) k y))) =
      cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ((doldStepIncl m n).comp pD)) k y)
        (diskSphereRelEquiv E hnorm 2 (diskBundleRelEquiv E hnorm 2 (thomClass 2 E))) := by
    rw [diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
    have h1 := topRelCohomologyMap_cupRelRight (f := ⟨Subtype.val, continuous_subtype_val⟩)
      (hAB := fun _ (hp : _ ∈ diskNonzeroSet _ E) => hp)
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) k
        (Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) k y)) (thomClass 2 E)
    have h2 := topRelCohomologyMap_cupRelRight (f := ContinuousMap.id _)
      (hAB := fun p (hp : p ∈ diskSphereSet _ E) => by
        intro hv; change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp)
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) k
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) k
          (Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) k y)))
      (diskBundleRelEquiv E hnorm 2 (thomClass 2 E))
    refine (congrArg (topRelCohomologyMap (ContinuousMap.id _) _ (k + 2)) h1).trans (h2.trans ?_)
    rw [topCohomologyMap_id_t (fun _ => rfl), ← diskSphereRelEquiv_apply E hnorm,
      topCohomologyMap_comp_eq_t (h := pD) (fun _ => rfl),
      topCohomologyMap_comp_eq_t (h := (doldStepIncl m n).comp pD) (fun _ => rfl)]
  rw [hq, hd, topCohomologyMap_eq_of_homotopy (doldDiskContract m n) k]

private lemma doldRelToAbs_relSq {X : Type} [TopologicalSpace X] {A : Set X} (k i : ℕ)
    (z : topRelCohomology X A k) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) (k + i)
        (relSq (topSSet X) (subspaceSubcomplex X A) k i z) =
      ssetSq (topSSet X) k i (relToAbs (topSSet X) (subspaceSubcomplex X A) k z) := by
  by_cases hik : i ≤ k
  · refine Quotient.inductionOn' z fun α => ?_
    change relToAbs _ _ (k + i) (relSq _ _ k i (relCohomologyMk _ _ k α)) =
      ssetSq _ k i (Mod2CapProduct.cohomologyMk _ k ⟨α.1, α.2.2⟩)
    rw [relSq_mk_of_le _ _ hik α, ssetSq_mk_of_le _ hik]; rfl
  · rw [relSq_of_gt _ _ (lt_of_not_ge hik), ssetSq_of_gt _ (lt_of_not_ge hik), map_zero]

/-- Steenrod squares on `doldC` and `doldD`: `Sq¹ c = c²`, `Sq² d = d²`, and `Sq¹ d = c ⌣ d`. -/
theorem doldC_sq1 (m n : ℕ) :
    ssetSq (topSSet (DoldManifold m n)) 1 1 (doldC m n) =
      cup (topSSet (DoldManifold m n)) (doldC m n) (doldC m n) :=
  ssetSq_self_eq_cup (topSSet (DoldManifold m n)) 1 (doldC m n)

theorem doldD_sq2 (m n : ℕ) :
    ssetSq (topSSet (DoldManifold m n)) 2 2 (doldD m n) =
      cup (topSSet (DoldManifold m n)) (doldD m n) (doldD m n) :=
  ssetSq_self_eq_cup (topSSet (DoldManifold m n)) 2 (doldD m n)

theorem doldD_sq1 (m n : ℕ) :
    ssetSq (topSSet (DoldManifold m n)) 2 1 (doldD m n) =
      cup (topSSet (DoldManifold m n)) (doldC m n) (doldD m n) := by
  cases n with
  | zero => rw [doldD_zero, map_zero, map_zero]
  | succ n =>
    rw [doldShift_cup_eq m n 1 (doldC m (n + 1)), doldStepIncl_pullback_c, ← doldTaut_w1_eq_doldC,
      doldD_succ_eq_relToAbs_doldDRel, ← doldRelToAbs_relSq]
    dsimp only [doldShift, LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 1; apply (doldPairRelEquiv m n 3).injective
    rw [LinearEquiv.apply_symm_apply, doldPairRelEquiv_relSq m n 2 1, doldPairRelEquiv_doldDRel]
    exact (bundleSWClass_spec 2 (DoldTautFiber m n) 1).symm

/-! ### 3. Monomial Basis, Truncation Relations, and Top Cohomology of `P(m, n)` -/

/-- Cup powers `c^a ∈ H^a(P(m, n); 𝔽₂)`. -/
def doldCPow (m n a : ℕ) : topCohomology (DoldManifold m n) a :=
  match a with
  | 0 => cohomologyOne (topSSet (DoldManifold m n))
  | a + 1 => cup (topSSet (DoldManifold m n)) (doldCPow m n a) (doldC m n)

/-- Cup powers `d^b ∈ H^{2b}(P(m, n); 𝔽₂)`. -/
def doldDPow (m n b : ℕ) : topCohomology (DoldManifold m n) (2 * b) :=
  match b with
  | 0 => cohomologyOne (topSSet (DoldManifold m n))
  | b + 1 => cup (topSSet (DoldManifold m n)) (doldDPow m n b) (doldD m n)

/-- Monomial `c^a ⌣ d^b ∈ H^{a + 2b}(P(m, n); 𝔽₂)`. -/
def doldMonomial (m n a b : ℕ) : topCohomology (DoldManifold m n) (a + 2 * b) :=
  cup (topSSet (DoldManifold m n)) (doldCPow m n a) (doldDPow m n b)

private lemma doldMonomial_cast_ab (m n : ℕ) {a₁ a₂ b₁ b₂ k : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h1 : a₁ + 2 * b₁ = k) (h2 : a₂ + 2 * b₂ = k) :
    topCohomologyCast h1 (doldMonomial m n a₁ b₁) = topCohomologyCast h2 (doldMonomial m n a₂ b₂) := by
  subst ha; subst hb; rfl

lemma doldCPow_eq_pullback (m n a : ℕ) :
    doldCPow m n a = Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m n)) a (rpGenPow m a) := by
  induction a with
  | zero => rfl
  | succ a ih => change cup _ (doldCPow m n a) (doldC m n) = _; rw [ih, doldC, ← topCohomologyMap_cup_t]; rfl
/-- Truncation relation `c^a = 0` for `a > m`. -/
theorem doldCPow_of_gt (m n : ℕ) {a : ℕ} (h : m < a) : doldCPow m n a = 0 := by
  rw [doldCPow_eq_pullback, @Subsingleton.elim _ (rpCohomology_subsingleton_of_gt m a h) (rpGenPow m a) 0, map_zero]
lemma doldZeroIncl_pullback_cPow (m n a : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) a (doldCPow m n a) = rpGenPow m a := by
  rw [doldCPow_eq_pullback, doldZeroIncl_comp_baseProj_cohomology]
lemma doldZeroIncl_pullback_monomial_zero (m n a : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) a (doldMonomial m n a 0) = rpGenPow m a := by
  have h1 : doldMonomial m n a 0 = doldCPow m n a := cup_one_right _ (doldCPow m n a)
  rw [h1]; exact doldZeroIncl_pullback_cPow m n a
lemma doldStepIncl_pullback_cPow (m n a : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) a (doldCPow m (n + 1) a) = doldCPow m n a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change Mod2CapProduct.cohomologyMap _ (a + 1) (cup _ (doldCPow m (n + 1) a) (doldC m (n + 1))) = _
    rw [topCohomologyMap_cup_t, ih, doldStepIncl_pullback_c]; rfl
lemma doldStepIncl_pullback_dPow (m n b : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) (2 * b) (doldDPow m (n + 1) b) = doldDPow m n b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change Mod2CapProduct.cohomologyMap _ (2 * b + 2) (cup _ (doldDPow m (n + 1) b) (doldD m (n + 1))) = _
    rw [topCohomologyMap_cup_t, ih, doldStepIncl_pullback_d]; rfl
lemma doldStepIncl_pullback_monomial (m n a b : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) (a + 2 * b) (doldMonomial m (n + 1) a b) =
      doldMonomial m n a b := by
  rw [doldMonomial, topCohomologyMap_cup_t, doldStepIncl_pullback_cPow, doldStepIncl_pullback_dPow]; rfl
lemma doldMonomial_succ_b (m n a b : ℕ) :
    doldMonomial m (n + 1) a (b + 1) =
      topCohomologyCast (Nat.add_assoc a (2 * b) 2) (doldShift m n (a + 2 * b) (doldMonomial m n a b)) := by
  rw [doldMonomial]; change cup _ (doldCPow m (n + 1) a) (cup _ (doldDPow m (n + 1) b) (doldD m (n + 1))) = _
  rw [← cup_assoc, ← doldMonomial, doldShift_cup_eq, doldStepIncl_pullback_monomial]; rfl

/-- Truncation relation `d^b = 0` for `b > n`. -/
theorem doldDPow_of_gt (m n : ℕ) {b : ℕ} (h : n < b) : doldDPow m n b = 0 := by
  induction n generalizing b with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    change cup _ (doldDPow m 0 r) (doldD m 0) = 0; rw [doldD_zero, map_zero]
  | succ n ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    change cup _ (doldDPow m (n + 1) r) (doldD m (n + 1)) = 0
    rw [doldShift_cup_eq, doldStepIncl_pullback_dPow, ih (by omega), map_zero]

/-- Non-vanishing of every monomial `c^a ⌣ d^b` with `a ≤ m` and `b ≤ n`. -/
theorem doldMonomial_ne_zero (m n a b : ℕ) (ha : a ≤ m) (hb : b ≤ n) :
    doldMonomial m n a b ≠ 0 := by
  induction n generalizing b with
  | zero =>
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb
    intro h0; have h1 := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m 0)) a) h0
    rw [doldZeroIncl_pullback_monomial_zero, map_zero] at h1; exact rpGenPow_ne_zero m a ha h1
  | succ n ih =>
    cases b with
    | zero =>
      intro h0; have h1 := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) a) h0
      rw [doldZeroIncl_pullback_monomial_zero, map_zero] at h1; exact rpGenPow_ne_zero m a ha h1
    | succ r =>
      rw [doldMonomial_succ_b]; intro h0
      have h1 : doldShift m n (a + 2 * r) (doldMonomial m n a r) = 0 := by
        simpa using congrArg (topCohomologyCast (Nat.add_assoc a (2 * r) 2).symm) h0
      exact ih r (Nat.le_of_succ_le_succ hb) ((doldShift_injective m n (a + 2 * r)) (h1.trans (map_zero _).symm))

/-- Split decomposition in `H^{k + 2}(P(m, n + 1); 𝔽₂)`. -/
lemma doldCohomology_split_succ (m n k : ℕ) (x : topCohomology (DoldManifold m (n + 1)) (k + 2)) :
    ∃ y : topCohomology (DoldManifold m n) k,
      x = Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m (n + 1))) (k + 2)
            (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) (k + 2) x) +
          doldShift m n k y := by
  let x₀ := Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m (n + 1))) (k + 2)
    (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) (k + 2) x)
  have hker : x - x₀ ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) (k + 2)) := by
    rw [LinearMap.mem_ker, map_sub, doldZeroIncl_comp_baseProj_cohomology, sub_self]
  rw [← doldShift_range m n k] at hker; obtain ⟨y, hy⟩ := hker; exact ⟨y, by rw [hy]; abel⟩

/-- Vanishing above the manifold dimension `m + 2n`. -/
theorem doldCohomology_subsingleton_of_gt (m n : ℕ) :
    ∀ {k : ℕ}, m + 2 * n < k → Subsingleton (topCohomology (DoldManifold m n) k) := by
  induction n with
  | zero =>
    intro k hk
    exact (topCohomologyHomeomorphEquiv (doldZeroHomeomorphRP m).symm k).toEquiv.subsingleton_congr.mpr
      (rpCohomology_subsingleton_of_gt m k (by omega))
  | succ n ih =>
    intro k hk
    by_cases hk2 : k < 2
    · exact subsingleton_iff.mpr fun x y => doldZeroIncl_injective_of_lt m n hk2
        (@Subsingleton.elim _ (rpCohomology_subsingleton_of_gt m k (by omega)) _ _)
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      refine subsingleton_iff.mpr fun x y => ?_
      suffices h0 : ∀ z : topCohomology (DoldManifold m (n + 1)) (r + 2), z = 0 by rw [h0 x, h0 y]
      intro z; obtain ⟨w, hw⟩ := doldCohomology_split_succ m n r z
      have h1 : Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) (r + 2) z = 0 :=
        @Subsingleton.elim _ (rpCohomology_subsingleton_of_gt m (r + 2) (by omega)) _ 0
      rw [hw, h1, @Subsingleton.elim _ (ih (by omega)) w 0, map_zero, map_zero, add_zero]

/-- Monomial spanning theorem: every `x ∈ H^k(P(m, n); 𝔽₂)` is a `ZMod 2`-linear combination
of monomials `c^a ⌣ d^b` with `a ≤ m`, `b ≤ n`, `a + 2b = k`. -/
theorem doldCohomology_span (m n : ℕ) :
    ∀ (k : ℕ) (x : topCohomology (DoldManifold m n) k),
      ∃ coeff : ℕ → ZMod 2,
        x = ∑ b ∈ Finset.range (n + 1),
          if h : 2 * b ≤ k ∧ k - 2 * b ≤ m then
            coeff b • topCohomologyCast (by omega : (k - 2 * b) + 2 * b = k)
              (doldMonomial m n (k - 2 * b) b)
          else 0 := by
  induction n with
  | zero =>
    intro k x
    by_cases hkm : k ≤ m
    · let e := (topCohomologyHomeomorphEquiv (doldZeroHomeomorphRP m).symm k).trans (rpCohomologyEquivZMod2 m k hkm)
      refine ⟨fun _ => e x, ?_⟩
      rw [Finset.sum_range_one, dif_pos ⟨Nat.zero_le k, hkm⟩]
      apply e.injective
      rw [map_smul, doldMonomial_cast_ab m 0 (Nat.sub_zero k) rfl _ (Nat.add_zero k)]
      have h1 : e (topCohomologyCast (Nat.add_zero k) (doldMonomial m 0 k 0)) = 1 := by
        change rpCohomologyEquivZMod2 m k hkm (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m 0)) k
          (doldMonomial m 0 k 0)) = 1
        rw [doldZeroIncl_pullback_monomial_zero, rpCohomologyEquivZMod2_genPow]
      rw [h1, smul_eq_mul, mul_one]
    · refine ⟨fun _ => 0, ?_⟩
      have := doldCohomology_subsingleton_of_gt m 0 (by omega : m + 2 * 0 < k); exact Subsingleton.elim _ _
  | succ n ih =>
    intro k x
    have hx0 : ∃ c0 : ZMod 2,
        Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m (n + 1))) k
          (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) k x) =
        if h : 2 * 0 ≤ k ∧ k - 2 * 0 ≤ m then
          c0 • topCohomologyCast (by omega : (k - 2 * 0) + 2 * 0 = k) (doldMonomial m (n + 1) (k - 2 * 0) 0)
        else 0 := by
      by_cases hkm : k ≤ m
      · let y := Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) k x
        let c0 := rpCohomologyEquivZMod2 m k hkm y
        refine ⟨c0, ?_⟩; rw [dif_pos ⟨Nat.zero_le k, hkm⟩]
        have hy : y = c0 • rpGenPow m k :=
          (rpCohomologyEquivZMod2 m k hkm).injective (by rw [map_smul, rpCohomologyEquivZMod2_genPow, smul_eq_mul, mul_one])
        change Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m (n + 1))) k y = _
        rw [hy, map_smul, ← doldCPow_eq_pullback, doldMonomial_cast_ab m (n + 1) (Nat.sub_zero k) rfl _ (Nat.add_zero k)]
        exact congrArg (c0 • ·) (cup_one_right _ (doldCPow m (n + 1) k)).symm
      · refine ⟨0, ?_⟩; rw [dif_neg (fun h => hkm h.2)]
        have h0 : Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) k x = 0 :=
          @Subsingleton.elim _ (rpCohomology_subsingleton_of_gt m k (by omega)) _ 0
        rw [h0, map_zero]
    obtain ⟨c0, hc0⟩ := hx0
    by_cases hk2 : k < 2
    · refine ⟨fun b => if b = 0 then c0 else 0, ?_⟩
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun b _ => dif_neg (by omega)), zero_add]
      dsimp only; rw [if_pos rfl]
      have hx_eq : x = Mod2CapProduct.cohomologyMap (topSSetMap (doldBaseProj m (n + 1))) k
          (Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m (n + 1))) k x) :=
        doldZeroIncl_injective_of_lt m n hk2 (doldZeroIncl_comp_baseProj_cohomology m (n + 1) k _).symm
      exact hx_eq.trans hc0
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      obtain ⟨y, hy⟩ := doldCohomology_split_succ m n r x
      obtain ⟨coeff, hcoeff⟩ := ih r y
      refine ⟨fun b => Nat.casesOn b c0 coeff, ?_⟩
      rw [Finset.sum_range_succ', hy, hc0, hcoeff, map_sum]
      rw [add_comm (∑ b ∈ Finset.range (n + 1), _)]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => ?_)
      have hiff : (2 * b ≤ r ∧ r - 2 * b ≤ m) ↔ (2 * (b + 1) ≤ r + 2 ∧ (r + 2) - 2 * (b + 1) ≤ m) := by omega
      by_cases hb : 2 * b ≤ r ∧ r - 2 * b ≤ m
      · rw [dif_pos hb, dif_pos (hiff.mp hb), map_smul]; congr 1
        have hcast_shift : ∀ {u v : ℕ} (h : u = v) (z : topCohomology (DoldManifold m n) u),
            doldShift m n v (topCohomologyCast h z) = topCohomologyCast (congrArg (· + 2) h) (doldShift m n u z) := by
          rintro _ _ rfl _; rfl
        have hcomp : ∀ {u v w : ℕ} (h1 : u = v) (h2 : v = w) (z : topCohomology (DoldManifold m (n + 1)) u),
            topCohomologyCast h2 (topCohomologyCast h1 z) = topCohomologyCast (h1.trans h2) z := by
          rintro _ _ _ rfl rfl _; rfl
        rw [hcast_shift, doldMonomial_cast_ab m (n + 1) (by omega : (r + 2) - 2 * (b + 1) = r - 2 * b) rfl
          _ (by omega : (r - 2 * b) + 2 * (b + 1) = r + 2), doldMonomial_succ_b, hcomp]
      · rw [dif_neg hb, dif_neg (mt hiff.mpr hb), map_zero]

/-- Top-degree cohomology `H^{m + 2n}(P(m, n); 𝔽₂) ≃ₗ 𝔽₂` sending `c^m ⌣ d^n ↦ 1`. -/
def doldCohomology_top_equiv (m n : ℕ) :
    topCohomology (DoldManifold m n) (m + 2 * n) ≃ₗ[ZMod 2] ZMod 2 := by
  let g := doldMonomial m n m n
  have hg : g ≠ 0 := doldMonomial_ne_zero m n m n le_rfl le_rfl
  let f : ZMod 2 →ₗ[ZMod 2] topCohomology (DoldManifold m n) (m + 2 * n) :=
    { toFun := (· • g), map_add' := fun a b => add_smul a b g, map_smul' := fun r a => smul_assoc r a g }
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
      · rfl
      · exact absurd (by simpa [f] using hab.symm) hg
      · exact absurd (by simpa [f] using hab) hg
      · rfl
    · obtain ⟨coeff, hx⟩ := doldCohomology_span m n (m + 2 * n) x
      refine ⟨coeff n, ?_⟩
      rw [hx, Finset.sum_eq_single n]
      · rw [dif_pos ⟨by omega, by omega⟩]
        exact congrArg (coeff n • ·) (doldMonomial_cast_ab m n (by omega) rfl rfl _)
      · intro b hb hbn
        have hlt : b < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hbn
        exact dif_neg (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  exact (LinearEquiv.ofBijective f hbij).symm

@[simp] lemma doldCohomology_top_equiv_monomial (m n : ℕ) :
    doldCohomology_top_equiv m n (doldMonomial m n m n) = 1 := by
  apply (doldCohomology_top_equiv m n).symm.injective
  rw [LinearEquiv.symm_apply_apply]; exact (one_smul (ZMod 2) _).symm

/-- Non-vacuous sanity check on `P(1, 2)`: `c d² ≠ 0` in `H⁵(P(1, 2); 𝔽₂)`, `Sq¹ d = c d`,
`c² = 0`, `d³ = 0`, and `H⁶(P(1, 2); 𝔽₂) = 0`. -/
theorem doldCohomology_p12_sanity :
    doldMonomial 1 2 1 2 ≠ 0 ∧
    ssetSq (topSSet (DoldManifold 1 2)) 2 1 (doldD 1 2) =
      cup (topSSet (DoldManifold 1 2)) (doldC 1 2) (doldD 1 2) ∧
    doldCPow 1 2 2 = 0 ∧
    doldDPow 1 2 3 = 0 ∧
    Subsingleton (topCohomology (DoldManifold 1 2) 6) :=
  ⟨doldMonomial_ne_zero 1 2 1 2 le_rfl le_rfl, doldD_sq1 1 2,
   doldCPow_of_gt 1 2 (by omega), doldDPow_of_gt 1 2 (by omega),
   doldCohomology_subsingleton_of_gt 1 2 (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.Dold
