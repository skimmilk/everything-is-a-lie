/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ZHomologyMV

/-!
# Unconditional Mayer–Vietoris Duality Data on Locally Compact Hausdorff Spaces

Building on `CompactCohomologyMV` and `ZHomologyMV`, this module proves cap-product
compatibility with the Mayer–Vietoris connecting homomorphism (`mvCompactDelta_comm_duality`)
and assembles `mvDualityDataOfLocallyCompact : MVDualityData O U V hU hV` unconditionally on
any locally compact Hausdorff space `M` equipped with `O : Mod2OrientationSystem M d`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

private lemma chainCap_chainCast_comm {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {n m : ℕ} (h : n = m)
    (z : Mod2CapProduct.Mod2Chain S₁ n) :
    Mod2CapProduct.chainMap f m (Mod2CapProduct.chainCast S₁ h z) = Mod2CapProduct.chainCast S₂ h (Mod2CapProduct.chainMap f n z) := by
  subst h; rw [Mod2CapProduct.chainCast_refl, Mod2CapProduct.chainCast_refl]

private lemma subcomplexChains_cast {S : SSet.{0}} {A : S.Subcomplex} {n m : ℕ} (h : n = m)
    {z : Mod2CapProduct.Mod2Chain S n} (hz : z ∈ Mod2CapProduct.subcomplexChains S A n) :
    Mod2CapProduct.chainCast S h z ∈ Mod2CapProduct.subcomplexChains S A m := by
  subst h; rw [Mod2CapProduct.chainCast_refl]; exact hz

/-- Core chain-level proof of `comm_δ` on a single pair `(K, L)` with `k < d`. -/
private lemma mvCompactDelta_comm_duality_at {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {d : ℕ} (O : Mod2OrientationSystem M d)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (K : CompactIn U) (L : CompactIn V)
    {k : ℕ} (hk : k < d) (α : topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactUnion K L)) k) :
    dualityMap O (U ∩ V) (hU.inter hV) (k + 1) (mvCompactDelta hU hV k (compactCohomologyOf (U ∪ V) k (compactUnion K L) α)) =
      mvZHomDelta hU hV d k (dualityMap O (U ∪ V) (hU.union hV) k (compactCohomologyOf (U ∪ V) k (compactUnion K L) α)) := by
  classical
  let X := ↥(U ∪ V : Set M)
  let A : Set X := uCompl (U ∪ V) (compactInUnionL K); let B : Set X := uCompl (U ∪ V) (compactInUnionR L)
  let p := d - (k + 1)
  have hdp : d = p + (k + 1) := by omega
  have hdk : d - k = p + 1 := by omega
  have hpZ : (p : ℤ) = (d : ℤ) - ((k : ℤ) + 1) := by omega
  have hp1Z : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - (k : ℤ) := by omega
  let iU : C(↥U, X) := openIncl Set.subset_union_left; let iV : C(↥V, X) := openIncl Set.subset_union_right
  let iUV : C(↥(U ∩ V : Set M), X) := openIncl (Set.inter_subset_left.trans Set.subset_union_left)
  let jU : C(↥(U ∩ V : Set M), ↥U) := openIncl Set.inter_subset_left; let jV : C(↥(U ∩ V : Set M), ↥V) := openIncl Set.inter_subset_right
  obtain ⟨z, cUV, cUL, cVK, hzMk, hcUV_fund, hzSplit, hzUL_B, hzVK_A⟩ := exists_threeSet_fundCycle O hU hV K L hdp
  let zUV := Mod2CapProduct.chainMap (topSSetMap iUV) (p + (k + 1)) cUV.1
  let zUL := Mod2CapProduct.chainMap (topSSetMap iU) (p + (k + 1)) cUL
  let zVK := Mod2CapProduct.chainMap (topSSetMap iV) (p + (k + 1)) cVK
  have hbdz_A := subcomplexChains_mono (A := uCompl (U ∪ V) (compactUnion K L)) (B := A) (fun _ hx hK ↦ hx (Or.inl hK)) z.2
  have hbdz_B := subcomplexChains_mono (A := uCompl (U ∪ V) (compactUnion K L)) (B := B) (fun _ hx hL ↦ hx (Or.inr hL)) z.2
  have hbdSplit : Mod2CapProduct.boundary (topSSet X) (p + k) z.1 =
      Mod2CapProduct.boundary (topSSet X) (p + k) zUV + Mod2CapProduct.boundary (topSSet X) (p + k) zUL +
      Mod2CapProduct.boundary (topSSet X) (p + k) zVK := by
    have h1 := congrArg (Mod2CapProduct.boundary (topSSet X) (p + k)) hzSplit
    rwa [map_add, map_add] at h1
  refine Quotient.inductionOn' α fun αc ↦ ?_
  let αA := cochainSplitA A k αc.1; let αB := cochainSplitB A k αc.1
  have hαA_mem : αA ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) k := cochainSplitA_mem A k αc.1
  have hαB_mem : αB ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X B) k :=
    cochainSplitB_mem (A := A) (B := B) (funext fun ⟨σ, hσ⟩ ↦ congrFun αc.2.1 ⟨σ, (uCompl_union_eq_inter K L).symm ▸ hσ⟩)
  have hδαEq : Mod2CapProduct.coboundary (topSSet X) k αA = Mod2CapProduct.coboundary (topSSet X) k αB :=
    coboundary_cochainSplitA_eq_splitB A αc.2.2
  have hδαB : Mod2CapProduct.coboundary (topSSet X) k αA ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X B) (k + 1) := by
    rw [hδαEq]; exact Mod2CapProduct.coboundary_mem_relCochains _ _ hαB_mem
  have hδαA : Mod2CapProduct.coboundary (topSSet X) k αB ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) (k + 1) := by
    rw [← hδαEq]; exact Mod2CapProduct.coboundary_mem_relCochains _ _ hαA_mem
  let wU : Mod2CapProduct.Mod2Chain (topSSet ↥U) (p + 1) :=
    Mod2CapProduct.chainCap (topSSet ↥U) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1)
      (Mod2CapProduct.chainMap (topSSetMap jU) (p + (k + 1)) cUV.1 + cUL)) (Mod2CapProduct.cochainMap (topSSetMap iU) k αA)
  let wV : Mod2CapProduct.Mod2Chain (topSSet ↥V) (p + 1) :=
    Mod2CapProduct.chainCap (topSSet ↥V) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1)
      (Mod2CapProduct.chainMap (topSSetMap jV) (p + (k + 1)) cUV.1 + cVK)) (Mod2CapProduct.cochainMap (topSSetMap iV) k αB)
  let wUV : Mod2CapProduct.Mod2Chain (topSSet ↥(U ∩ V : Set M)) p :=
    Mod2CapProduct.chainCap (topSSet ↥(U ∩ V : Set M)) cUV.1 (Mod2CapProduct.cochainMap (topSSetMap iUV) (k + 1) (Mod2CapProduct.coboundary (topSSet X) k αA))
  have hiU_cU : Mod2CapProduct.chainMap (topSSetMap iU) (p + k + 1) (Mod2CapProduct.chainMap (topSSetMap jU) (p + (k + 1)) cUV.1 + cUL) = zUV + zUL := by
    rw [map_add]; change Mod2CapProduct.chainMap (topSSetMap iU) (p + (k + 1)) (Mod2CapProduct.chainMap (topSSetMap jU) (p + (k + 1)) cUV.1) + zUL = zUV + zUL
    rw [← ssetChainMap_comp]; rfl
  have hiV_cV : Mod2CapProduct.chainMap (topSSetMap iV) (p + k + 1) (Mod2CapProduct.chainMap (topSSetMap jV) (p + (k + 1)) cUV.1 + cVK) = zUV + zVK := by
    rw [map_add]; change Mod2CapProduct.chainMap (topSSetMap iV) (p + (k + 1)) (Mod2CapProduct.chainMap (topSSetMap jV) (p + (k + 1)) cUV.1) + zVK = zUV + zVK
    rw [← ssetChainMap_comp]; rfl
  have hPushSum : Mod2CapProduct.chainMap (topSSetMap iU) (p + 1) wU + Mod2CapProduct.chainMap (topSSetMap iV) (p + 1) wV =
      Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1) z.1) αc.1 := by
    rw [Mod2CapProduct.chainMap_chainCap, Mod2CapProduct.chainMap_chainCap, chainCap_chainCast_comm, chainCap_chainCast_comm, hiU_cU, hiV_cV]
    have hUL0 : Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1) zUL) αB = 0 :=
      Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ (subcomplexChains_cast (Nat.add_right_comm p k 1) hzUL_B) hαB_mem
    have hVK0 : Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1) zVK) αA = 0 :=
      Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ (subcomplexChains_cast (Nat.add_right_comm p k 1) hzVK_A) hαA_mem
    have hzSplit' : z.1 = zUV + zUL + zVK := hzSplit
    rw [hzSplit', ← cochainSplit_add A k αc.1]
    simp only [map_add, LinearMap.add_apply]
    change _ + _ + (_ + _) = _ + _ + _ + (_ + _ + _)
    rw [show Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1) zVK) (cochainSplitA A k αc.1) = 0 from hVK0,
      show Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1) zUL) (cochainSplitB A k αc.1) = 0 from hUL0,
      add_zero, add_zero]
  have hUbd : Mod2CapProduct.boundary (topSSet ↥U) p wU = Mod2CapProduct.chainMap (topSSetMap jU) p wUV := by
    apply chainMap_openIncl_injective (Set.subset_union_left (t := V)) p
    rw [Mod2CapProduct.chainMap_boundary, Mod2CapProduct.chainMap_chainCap, chainCap_chainCast_comm, hiU_cU, Mod2CapProduct.boundary_chainCap]
    have hT1 : Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.boundary (topSSet X) (p + k) (zUV + zUL)) αA = 0 := by
      rw [map_add, zmod2_add3_eq12 hbdSplit]
      exact Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ (Submodule.add_mem _ hbdz_A (boundary_mem_subcomplexChains hzVK_A)) hαA_mem
    rw [hT1, zero_add, map_add, LinearMap.add_apply, Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ hzUL_B hδαB,
      add_zero, ← Mod2CapProduct.chainMap_chainCap, ← ssetChainMap_comp]; rfl
  have hVbd : Mod2CapProduct.boundary (topSSet ↥V) p wV = Mod2CapProduct.chainMap (topSSetMap jV) p wUV := by
    apply chainMap_openIncl_injective (Set.subset_union_right (s := U)) p
    rw [Mod2CapProduct.chainMap_boundary, Mod2CapProduct.chainMap_chainCap, chainCap_chainCast_comm, hiV_cV, Mod2CapProduct.boundary_chainCap]
    have hT1 : Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.boundary (topSSet X) (p + k) (zUV + zVK)) αB = 0 := by
      rw [map_add, zmod2_add3_eq13 hbdSplit]
      exact Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ (Submodule.add_mem _ hbdz_B (boundary_mem_subcomplexChains hzUL_B)) hαB_mem
    rw [hT1, zero_add, map_add, LinearMap.add_apply, Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ hzVK_A hδαA,
      add_zero, ← hδαEq, ← Mod2CapProduct.chainMap_chainCap, ← ssetChainMap_comp]; rfl
  have hUVcyc : wUV ∈ Mod2CapProduct.cycles (topSSet ↥(U ∩ V : Set M)) p := by
    have haux : ∀ (n : ℕ) (w : Mod2CapProduct.Mod2Chain (topSSet ↥(U ∩ V : Set M)) n)
        (w' : Mod2CapProduct.Mod2Chain (topSSet ↥U) (n + 1)),
        Mod2CapProduct.boundary (topSSet ↥U) n w' = Mod2CapProduct.chainMap (topSSetMap jU) n w →
        w ∈ Mod2CapProduct.cycles (topSSet ↥(U ∩ V : Set M)) n := by
      intro n w w' h
      cases n with
      | zero => trivial
      | succ n' =>
        change Mod2CapProduct.boundary _ n' w = 0
        apply chainMap_openIncl_injective (Set.inter_subset_left (t := V)) n'
        rw [map_zero, Mod2CapProduct.chainMap_boundary, ← h, Mod2CapProduct.boundary_boundary]
    exact haux p wUV wU hUbd
  have hUbd' : Mod2RelativeHomology.boundary ↥U p ((mod2ChainToTop ↥U (p + 1)).symm wU) =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_left) p ((mod2ChainToTop ↥(U ∩ V : Set M) p).symm wUV) :=
    (mod2ChainToTop ↥U p).injective (by rw [mod2ChainToTop_boundary, mod2ChainToTop_chainMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hUbd)
  have hVbd' : Mod2RelativeHomology.boundary ↥V p ((mod2ChainToTop ↥V (p + 1)).symm wV) =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_right) p ((mod2ChainToTop ↥(U ∩ V : Set M) p).symm wUV) :=
    (mod2ChainToTop ↥V p).injective (by rw [mod2ChainToTop_boundary, mod2ChainToTop_chainMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hVbd)
  have hSpec := absMVConnecting_spec hU hV p
    ((mod2ChainToTop ↥U (p + 1)).symm wU) ((mod2ChainToTop ↥V (p + 1)).symm wV) ((mod2ChainToTop ↥(U ∩ V : Set M) p).symm wUV)
    hUbd' hVbd'
  let eS := supRelCohomologyEquiv (uCompl_isOpen (U ∪ V) (compactInUnionL K)) (uCompl_isOpen (U ∪ V) (compactInUnionR L)) (k + 1)
  let δSup := relCohDeltaSup A B k (topRelCohomologyCastSet (uCompl_union_eq_inter K L) k (Mod2CapProduct.relCohomologyMk _ _ k αc))
  obtain ⟨βc, hβc⟩ := Submodule.Quotient.mk_surjective _ (eS.symm δSup)
  have hβ_diff : βc.1 - Mod2CapProduct.coboundary (topSSet X) k αA ∈
      LinearMap.range ((Mod2CapProduct.coboundary (topSSet X) k).domRestrict
        (Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k)) := by
    have hβ_mem : βc.1 ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) := by
      rw [relCochains_sup_eq]
      exact ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun βc.2.1 ⟨σ, hσ.trans Set.subset_union_left⟩,
        funext fun ⟨σ, hσ⟩ ↦ congrFun βc.2.1 ⟨σ, hσ.trans Set.subset_union_right⟩⟩
    have hδα_mem : Mod2CapProduct.coboundary (topSSet X) k αA ∈
        Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) := by
      rw [relCochains_sup_eq]; exact ⟨Mod2CapProduct.coboundary_mem_relCochains _ _ hαA_mem, hδαB⟩
    have hEq0 : Mod2CapProduct.relCohomologyMk (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) ⟨βc.1, hβ_mem, βc.2.2⟩ =
        Mod2CapProduct.relCohomologyMk (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1)
          ⟨Mod2CapProduct.coboundary (topSSet X) k αA, hδα_mem, Mod2CapProduct.coboundary_coboundary _ _ _⟩ := by
      have hβ_eq : eS (Mod2CapProduct.relCohomologyMk _ _ (k + 1) βc) = δSup := by
        rw [show Mod2CapProduct.relCohomologyMk _ _ (k + 1) βc = eS.symm δSup from hβc, eS.apply_symm_apply]
      have hcastα : topRelCohomologyCastSet (uCompl_union_eq_inter K L) k (Mod2CapProduct.relCohomologyMk _ _ k αc) =
          Mod2CapProduct.relCohomologyMk (topSSet X) (subspaceSubcomplex X (A ∩ B)) k
            ⟨αc.1, ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun αc.2.1 ⟨σ, (uCompl_union_eq_inter K L).symm ▸ hσ⟩, αc.2.2⟩⟩ := by
        have haux : ∀ (S : Set X) (hS : uCompl (U ∪ V) (compactUnion K L) = S)
            (f : Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (compactUnion K L))) k),
            topRelCohomologyCastSet hS k (Mod2CapProduct.relCohomologyMk _ _ k f) =
              Mod2CapProduct.relCohomologyMk _ _ k ⟨f.1, ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun f.2.1 ⟨σ, hS ▸ hσ⟩, f.2.2⟩⟩ := by rintro _ rfl _; rfl
        exact haux _ (uCompl_union_eq_inter K L) αc
      dsimp only [δSup] at hβ_eq; rw [hcastα] at hβ_eq; exact hβ_eq
    rw [← sub_eq_zero, ← map_sub] at hEq0
    obtain ⟨γ, hγ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hEq0; exact ⟨γ, congrArg Subtype.val hγ⟩
  obtain ⟨⟨γ, hγmem⟩, hγeq⟩ := hβ_diff
  have hγAB : γ ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) k ∧
      γ ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X B) k := by rw [relCochains_sup_eq] at hγmem; exact hγmem
  have hβ_wUV : Mod2CapProduct.homologyMk (topSSet ↥(U ∩ V : Set M)) p ⟨wUV, hUVcyc⟩ =
      Mod2CapProduct.relCapRel (topSSet ↥(U ∩ V : Set M)) (subspaceSubcomplex ↥(U ∩ V : Set M) (uCompl (U ∩ V) (compactInter K L)))
        (Mod2CapProduct.relHomologyCast _ _ hdp (O.fundClass (U ∩ V) (hU.inter hV) (compactInter K L)))
        (mvDeltaAt hU hV K L k (Mod2CapProduct.relCohomologyMk _ _ k αc)) := by
    rw [← hcUV_fund]
    have hmv : mvDeltaAt hU hV K L k (Mod2CapProduct.relCohomologyMk _ _ k αc) =
        Mod2CapProduct.relCohomologyMk _ _ (k + 1) ⟨Mod2CapProduct.cochainMap (topSSetMap iUV) (k + 1) βc.1,
          ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun βc.2.1 ⟨(topSSetMap iUV).app (op ⦋k + 1⦌) σ, by
              rintro _ ⟨t, rfl⟩; exact (not_and_or.mp (hσ ⟨t, rfl⟩)).elim Or.inl Or.inr⟩,
           by change Mod2CapProduct.coboundary _ (k + 1) _ = 0; rw [← Mod2CapProduct.cochainMap_coboundary, βc.2.2, map_zero]⟩⟩ := by
      dsimp only [mvDeltaAt, relCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [show (supRelCohomologyEquiv _ _ (k + 1)).symm δSup = Mod2CapProduct.relCohomologyMk _ _ (k + 1) βc from hβc.symm]
      have haux : ∀ (S : Set X) (hS : A ∪ B = S) (hMap : Set.MapsTo iUV (uCompl (U ∩ V) (compactInter K L)) S)
          (f : Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X (A ∪ B)) (k + 1)),
          topRelCohomologyMap iUV hMap (k + 1) (topRelCohomologyCastSet hS (k + 1) (Mod2CapProduct.relCohomologyMk _ _ (k + 1) f)) =
            Mod2CapProduct.relCohomologyMk _ _ (k + 1) ⟨Mod2CapProduct.cochainMap (topSSetMap iUV) (k + 1) f.1,
              ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun f.2.1 ⟨(topSSetMap iUV).app (op ⦋k + 1⦌) σ, hS ▸ (by rintro _ ⟨t, rfl⟩; exact hMap (hσ ⟨t, rfl⟩))⟩,
               by change Mod2CapProduct.coboundary _ (k + 1) _ = 0; rw [← Mod2CapProduct.cochainMap_coboundary, f.2.2, map_zero]⟩⟩ := by
        rintro _ rfl _ _; rfl
      exact haux _ (uCompl_inter_eq_union K L).symm (uCompl_openIncl_mapsTo _ (compactInter K L)) βc
    rw [hmv]; change Mod2CapProduct.homologyMk _ p ⟨wUV, hUVcyc⟩ = Mod2CapProduct.homologyMk _ p _
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨Mod2CapProduct.chainCap (topSSet ↥(U ∩ V : Set M))
        (Mod2CapProduct.chainCast _ (Nat.add_right_comm p k 1) cUV.1) (Mod2CapProduct.cochainMap (topSSetMap iUV) k γ),
      Subtype.ext (chainMap_openIncl_injective (T := U ∪ V) (Set.inter_subset_left.trans Set.subset_union_left) p ?_)⟩
    change Mod2CapProduct.chainMap (topSSetMap iUV) p (Mod2CapProduct.boundary _ p _) =
      Mod2CapProduct.chainMap (topSSetMap iUV) p (wUV - Mod2CapProduct.chainCap _ cUV.1 (Mod2CapProduct.cochainMap (topSSetMap iUV) (k + 1) βc.1))
    rw [Mod2CapProduct.chainMap_boundary, Mod2CapProduct.chainMap_chainCap, chainCap_chainCast_comm, Mod2CapProduct.boundary_chainCap]
    have hbdγ : Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.boundary (topSSet X) (p + k) zUV) γ = 0 := by
      have hbdz_A' : Mod2CapProduct.boundary (topSSet X) (p + k) z.1 ∈
          Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) (p + k) := hbdz_A
      rw [zmod2_add3_eq hbdSplit, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ hbdz_A' hγAB.1,
        Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ (boundary_mem_subcomplexChains hzUL_B) hγAB.2,
        Mod2CapProduct.chainCap_eq_zero_of_subcomplex_rel _ _ (boundary_mem_subcomplexChains hzVK_A) hγAB.1, add_zero, add_zero]
    change Mod2CapProduct.chainCap (topSSet X) (Mod2CapProduct.boundary (topSSet X) (p + k) zUV) γ +
        Mod2CapProduct.chainCap (topSSet X) zUV (Mod2CapProduct.coboundary (topSSet X) k γ) = _
    rw [hbdγ, zero_add, show Mod2CapProduct.coboundary (topSSet X) k γ = βc.1 - Mod2CapProduct.coboundary (topSSet X) k αA from hγeq]
    rw [map_sub, map_sub, Mod2CapProduct.chainMap_chainCap, Mod2CapProduct.chainMap_chainCap,
      zmod2_mod_sub_eq_add, zmod2_mod_sub_eq_add, add_comm]
  apply (zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ).injective
  have hLHS : zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ (dualityMap O (U ∩ V) (hU.inter hV) (k + 1)
      (mvCompactDelta hU hV k (compactCohomologyOf (U ∪ V) k (compactUnion K L) (Mod2CapProduct.relCohomologyMk _ _ k αc)))) =
      topHomologyEquivMod2 ↥(U ∩ V : Set M) p (Mod2CapProduct.homologyMk _ p ⟨wUV, hUVcyc⟩) := by
    rw [mvCompactDelta_of_union, zHomEquivMod2Nat_eq_subEquiv (Nat.succ_le_of_lt hk) rfl hpZ]
    have hEval : zHomologySubEquiv ↥(U ∩ V : Set M) (Nat.succ_le_of_lt hk) (dualityMap O (U ∩ V) (hU.inter hV) (k + 1)
        (compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L) (mvDeltaAt hU hV K L k (Mod2CapProduct.relCohomologyMk _ _ k αc)))) =
        Mod2CapProduct.relCapRel _ _ (Mod2CapProduct.relHomologyCast _ _ hdp (O.fundClass (U ∩ V) (hU.inter hV) (compactInter K L)))
          (mvDeltaAt hU hV K L k (Mod2CapProduct.relCohomologyMk _ _ k αc)) := by
      simp only [dualityMap, Nat.succ_le_of_lt hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift,
        compactCohomologyOf, Module.DirectLimit.lift_of]
      exact (zHomologySubEquiv ↥(U ∩ V : Set M) (Nat.succ_le_of_lt hk)).apply_symm_apply _
    rw [hEval, ← hβ_wUV]; rfl
  have hRHS : zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ (mvZHomDelta hU hV d k (dualityMap O (U ∪ V) (hU.union hV) k
      (compactCohomologyOf (U ∪ V) k (compactUnion K L) (Mod2CapProduct.relCohomologyMk _ _ k αc)))) =
      absMVConnecting hU hV p (topHomologyEquivMod2 X (p + 1) (Mod2CapProduct.homologyCast (topSSet X) hdk
        (Mod2CapProduct.relCapRel (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (compactUnion K L)))
          (Mod2CapProduct.relHomologyCast _ _ (Nat.sub_add_cancel (le_of_lt hk)).symm
            (O.fundClass (U ∪ V) (hU.union hV) (compactUnion K L))) (Mod2CapProduct.relCohomologyMk _ _ k αc)))) := by
    rw [zHomEquivMod2Nat_mvZHomDelta hU hV hdp hpZ hp1Z, zHomEquivMod2Nat_eq_subEquiv (le_of_lt hk) hdk hp1Z]
    have hEvalX : zHomologySubEquiv X (le_of_lt hk) (dualityMap O (U ∪ V) (hU.union hV) k
        (compactCohomologyOf (U ∪ V) k (compactUnion K L) (Mod2CapProduct.relCohomologyMk _ _ k αc))) =
        Mod2CapProduct.relCapRel _ _ (Mod2CapProduct.relHomologyCast _ _ (Nat.sub_add_cancel (le_of_lt hk)).symm
          (O.fundClass (U ∪ V) (hU.union hV) (compactUnion K L))) (Mod2CapProduct.relCohomologyMk _ _ k αc) := by
      simp only [dualityMap, le_of_lt hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift,
        compactCohomologyOf, Module.DirectLimit.lift_of]
      exact (zHomologySubEquiv X (le_of_lt hk)).apply_symm_apply _
    rw [hEvalX]
  have hCastCap : Mod2CapProduct.homologyCast (topSSet X) hdk
      (Mod2CapProduct.relCapRel (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (compactUnion K L)))
        (Mod2CapProduct.relHomologyCast _ _ (Nat.sub_add_cancel (le_of_lt hk)).symm (O.fundClass (U ∪ V) (hU.union hV) (compactUnion K L)))
        (Mod2CapProduct.relCohomologyMk _ _ k αc)) =
      Mod2CapProduct.relCapRel (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (compactUnion K L)))
        (Mod2CapProduct.relHomologyCast _ _ (Nat.add_right_comm p k 1) (Mod2CapProduct.relHomologyMk _ _ (p + (k + 1)) z))
        (Mod2CapProduct.relCohomologyMk _ _ k αc) := by
    rw [hzMk]
    have hswap : ∀ (m : ℕ) (hm : m = p + 1) (w : topRelHomology X (uCompl (U ∪ V) (compactUnion K L)) (m + k)),
        Mod2CapProduct.homologyCast (topSSet X) hm (Mod2CapProduct.relCapRel _ _ w (Mod2CapProduct.relCohomologyMk _ _ k αc)) =
          Mod2CapProduct.relCapRel _ _ (Mod2CapProduct.relHomologyCast _ _ (congrArg (· + k) hm) w) (Mod2CapProduct.relCohomologyMk _ _ k αc) := by rintro _ rfl _; rfl
    have hcomp : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (w : topRelHomology X (uCompl (U ∪ V) (compactUnion K L)) a),
        Mod2CapProduct.relHomologyCast _ _ h2 (Mod2CapProduct.relHomologyCast _ _ h1 w) = Mod2CapProduct.relHomologyCast _ _ (h1.trans h2) w := by rintro _ _ _ rfl rfl _; rfl
    rw [hswap _ hdk, hcomp, hcomp]
  change zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ (dualityMap O (U ∩ V) (hU.inter hV) (k + 1)
      (mvCompactDelta hU hV k (compactCohomologyOf (U ∪ V) k (compactUnion K L) (Mod2CapProduct.relCohomologyMk _ _ k αc)))) =
    zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ (mvZHomDelta hU hV d k (dualityMap O (U ∪ V) (hU.union hV) k
      (compactCohomologyOf (U ∪ V) k (compactUnion K L) (Mod2CapProduct.relCohomologyMk _ _ k αc))))
  rw [hLHS, hRHS, hCastCap]
  refine (topHomologyEquivMod2_mk _ _ _).trans (hSpec.symm.trans (congrArg (absMVConnecting hU hV p) ?_))
  have hcast_z := Mod2CapProduct.relHomologyCast_mk (topSSet X)
    (subspaceSubcomplex X (uCompl (U ∪ V) (compactUnion K L))) (Nat.add_right_comm p k 1) z
  change _ = topHomologyEquivMod2 X (p + 1) (Mod2CapProduct.relCapRel _ _
    (Mod2CapProduct.relHomologyCast _ _ (Nat.add_right_comm p k 1) (Mod2CapProduct.relHomologyMk _ _ (p + k + 1) z)) _)
  rw [hcast_z]
  change _ = topHomologyEquivMod2 X (p + 1) (Mod2CapProduct.homologyMk (topSSet X) (p + 1) _)
  rw [topHomologyEquivMod2_mk]; congr 1; apply Subtype.ext; apply (mod2ChainToTop X (p + 1)).injective
  rw [LinearEquiv.apply_symm_apply, map_add, mod2ChainToTop_chainMap, mod2ChainToTop_chainMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hPushSum

/-- Commutativity of `dualityMap` with the Mayer–Vietoris connecting homomorphisms (`comm_δ`). -/
theorem mvCompactDelta_comm_duality {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {d : ℕ} (O : Mod2OrientationSystem M d)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) (x : CompactCohomology (U ∪ V) k) :
    dualityMap O (U ∩ V) (hU.inter hV) (k + 1) (mvCompactDelta hU hV k x) =
      mvZHomDelta hU hV d k (dualityMap O (U ∪ V) (hU.union hV) k x) := by
  by_cases hk : k < d
  · obtain ⟨C, α, rfl⟩ := compactCohomology_exists_of (U ∪ V) k x
    obtain ⟨K, L, hC⟩ := compact_union_decomp hU hV C
    rw [← compactCohomologyOf_res (K₂ := compactUnion K L) hC]
    exact mvCompactDelta_comm_duality_at O hU hV K L hk _
  · have hS := zHomology_subsingleton_of_neg ↥(U ∩ V : Set M) (m := (d : ℤ) - ((k : ℤ) + 1)) (by omega)
    exact @Subsingleton.elim _ hS _ _

/-- Unconditional Mayer–Vietoris duality data on any locally compact Hausdorff space `M`
equipped with a mod-2 orientation system `O : Mod2OrientationSystem M d`. -/
def mvDualityDataOfLocallyCompact {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {d : ℕ} (O : Mod2OrientationSystem M d)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) :
    MVDualityData O U V hU hV where
  iC := mvCompactIncl hU hV
  jC := mvCompactSum hU hV
  δC := mvCompactDelta hU hV
  exactC_j := mvCompact_exact_j hU hV
  exactC_δ := mvCompact_exact_δ hU hV
  exactC_i := mvCompact_exact_i hU hV
  iH := mvZHomIncl d
  jH := mvZHomSum d
  δH := mvZHomDelta hU hV d
  exactH_j := mvZHom_exact_j hU hV d
  exactH_δ := mvZHom_exact_δ hU hV d
  exactH_i := mvZHom_exact_i hU hV d
  comm_i k x := Prod.ext
    (dualityMap_compactCohomologyPush O (hU.inter hV) hU Set.inter_subset_left k x)
    (dualityMap_compactCohomologyPush O (hU.inter hV) hV Set.inter_subset_right k x)
  comm_j k p := by
    change dualityMap O (U ∪ V) (hU.union hV) k
      (compactCohomologyPush hU Set.subset_union_left k p.1 +
       compactCohomologyPush hV Set.subset_union_right k p.2) = _
    rw [map_add, dualityMap_compactCohomologyPush, dualityMap_compactCohomologyPush]; rfl
  comm_δ := mvCompactDelta_comm_duality O hU hV

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
