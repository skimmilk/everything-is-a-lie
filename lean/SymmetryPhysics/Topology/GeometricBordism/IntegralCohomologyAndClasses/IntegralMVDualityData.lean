/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralZHomMV

/-!
# Unconditional Integral Mayer–Vietoris Duality Data

Building on `IntegralZHomMV`, proves chain-level compatibility of `intDualityMap` with the
integral Mayer–Vietoris connecting homomorphisms (`intMvCompactDelta_comm_duality`) and
assembles `intMVDualityDataOfLocallyCompact : IntMVDualityData O U V hU hV` unconditionally on
any locally compact Hausdorff space `M` equipped with `O : IntOrientationSystem M d`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

/-- Core chain-level proof of `comm_δ` on a single pair `(K, L)` with `k < d`. -/
private lemma intMvCompactDelta_comm_duality_at {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {d : ℕ} (O : IntOrientationSystem M d)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (K : CompactIn U) (L : CompactIn V)
    {k : ℕ} (hk : k < d) (α : IntTopRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactUnion K L)) k) :
    intDualityMap O (U ∩ V) (hU.inter hV) (k + 1) (intMvCompactDelta hU hV k (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) α)) =
      intMvZHomDelta hU hV d k (intDualityMap O (U ∪ V) (hU.union hV) k (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) α)) := by
  classical
  let X := ↥(U ∪ V : Set M)
  let A : Set X := uCompl (U ∪ V) (intCompactInUnionL K); let B : Set X := uCompl (U ∪ V) (intCompactInUnionR L)
  let p := d - (k + 1)
  have hdp : d = p + (k + 1) := by omega
  have hdk : d - k = p + 1 := by omega
  have hpZ : (p : ℤ) = (d : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
  have hp1Z : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - (k : ℤ) := by omega
  let iU : C(↥U, X) := openIncl Set.subset_union_left; let iV : C(↥V, X) := openIncl Set.subset_union_right
  let iUV : C(↥(U ∩ V : Set M), X) := openIncl (Set.inter_subset_left.trans Set.subset_union_left)
  let jU : C(↥(U ∩ V : Set M), ↥U) := openIncl Set.inter_subset_left; let jV : C(↥(U ∩ V : Set M), ↥V) := openIncl Set.inter_subset_right
  obtain ⟨z, cUV, cUL, cVK, hzMk, hcUV_fund, hzSplit, hzUL_B, hzVK_A⟩ := exists_intThreeSet_fundCycle O hU hV K L hdp
  let zUV := intChainMap (topSSetMap iUV) (p + (k + 1)) cUV.1
  let zUL := intChainMap (topSSetMap iU) (p + (k + 1)) cUL
  let zVK := intChainMap (topSSetMap iV) (p + (k + 1)) cVK
  have hbdz_A := intSubcomplexChains_mono (A := uCompl (U ∪ V) (intCompactUnion K L)) (B := A) (fun _ hx hK => hx (Or.inl hK)) z.2
  have hbdz_B := intSubcomplexChains_mono (A := uCompl (U ∪ V) (intCompactUnion K L)) (B := B) (fun _ hx hL => hx (Or.inr hL)) z.2
  have hbdSplit : intBoundary (topSSet X) (p + k) z.1 =
      intBoundary (topSSet X) (p + k) zUV + intBoundary (topSSet X) (p + k) zUL + intBoundary (topSSet X) (p + k) zVK := by
    have h1 := congrArg (intBoundary (topSSet X) (p + k)) hzSplit; rwa [map_add, map_add] at h1
  refine Quotient.inductionOn' α fun αc => ?_
  let αA := intCochainSplitA A k αc.1; let αB := intCochainSplitB A k αc.1
  have hαA_mem : αA ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A) k := intCochainSplitA_mem A k αc.1
  have hαB_mem : αB ∈ intRelCochains (topSSet X) (subspaceSubcomplex X B) k :=
    intCochainSplitB_mem (A := A) (B := B) (funext fun ⟨σ, hσ⟩ => congrFun αc.2.1 ⟨σ, (intUCompl_union_eq_inter K L).symm ▸ hσ⟩)
  have hδαEq : intCoboundary (topSSet X) k αA = -intCoboundary (topSSet X) k αB := intCoboundary_splitA_eq_neg_splitB A αc.2.2
  have hδαB : intCoboundary (topSSet X) k αA ∈ intRelCochains (topSSet X) (subspaceSubcomplex X B) (k + 1) := by
    rw [hδαEq]; exact Submodule.neg_mem _ (intCoboundary_mem_relCochains _ _ hαB_mem)
  have hδαA : intCoboundary (topSSet X) k αB ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A) (k + 1) := by
    rw [show intCoboundary (topSSet X) k αB = -intCoboundary (topSSet X) k αA by rw [hδαEq, neg_neg]]
    exact Submodule.neg_mem _ (intCoboundary_mem_relCochains _ _ hαA_mem)
  let wU : IntChain (topSSet ↥U) (p + 1) :=
    intChainCap (topSSet ↥U) (intChainCast _ (Nat.add_right_comm p k 1) (intChainMap (topSSetMap jU) (p + (k + 1)) cUV.1 + cUL))
      (intCochainMap (topSSetMap iU) k αA)
  let wV : IntChain (topSSet ↥V) (p + 1) :=
    -(intChainCap (topSSet ↥V) (intChainCast _ (Nat.add_right_comm p k 1) (intChainMap (topSSetMap jV) (p + (k + 1)) cUV.1 + cVK))
      (intCochainMap (topSSetMap iV) k αB))
  let wUV : IntChain (topSSet ↥(U ∩ V : Set M)) p :=
    (-1 : ℤ) ^ (p + 1) • intChainCap (topSSet ↥(U ∩ V : Set M)) cUV.1
      (intCochainMap (topSSetMap iUV) (k + 1) (intCoboundary (topSSet X) k αA))
  have hiU_cU : intChainMap (topSSetMap iU) (p + k + 1) (intChainMap (topSSetMap jU) (p + (k + 1)) cUV.1 + cUL) = zUV + zUL := by
    rw [map_add]; change intChainMap (topSSetMap iU) (p + (k + 1)) (intChainMap (topSSetMap jU) (p + (k + 1)) cUV.1) + zUL = zUV + zUL
    rw [← intChainMap_comp]; rfl
  have hiV_cV : intChainMap (topSSetMap iV) (p + k + 1) (intChainMap (topSSetMap jV) (p + (k + 1)) cUV.1 + cVK) = zUV + zVK := by
    rw [map_add]; change intChainMap (topSSetMap iV) (p + (k + 1)) (intChainMap (topSSetMap jV) (p + (k + 1)) cUV.1) + zVK = zUV + zVK
    rw [← intChainMap_comp]; rfl
  have hPushDiff : intChainMap (topSSetMap iU) (p + 1) wU - intChainMap (topSSetMap iV) (p + 1) wV =
      intChainCap (topSSet X) (intChainCast _ (Nat.add_right_comm p k 1) z.1) αc.1 := by
    dsimp only [wU, wV]; rw [map_neg, sub_neg_eq_add, intChainMap_intChainCap, intChainMap_intChainCap,
      intChainMap_intChainCast, intChainMap_intChainCast, hiU_cU, hiV_cV]
    have hUL0 : intChainCap (topSSet X) (intChainCast _ (Nat.add_right_comm p k 1) zUL) αB = 0 :=
      intChainCap_eq_zero_of_subcomplex_rel _ _ (intSubcomplexChains_cast (Nat.add_right_comm p k 1) hzUL_B) hαB_mem
    have hVK0 : intChainCap (topSSet X) (intChainCast _ (Nat.add_right_comm p k 1) zVK) αA = 0 :=
      intChainCap_eq_zero_of_subcomplex_rel _ _ (intSubcomplexChains_cast (Nat.add_right_comm p k 1) hzVK_A) hαA_mem
    have hzSplit' : z.1 = zUV + zUL + zVK := hzSplit
    rw [hzSplit', ← intCochainSplit_add A k αc.1]; simp only [map_add, LinearMap.add_apply]
    change _ + _ + (_ + _) = _ + _ + _ + (_ + _ + _)
    rw [show intChainCap (topSSet X) (intChainCast _ (Nat.add_right_comm p k 1) zVK) (intCochainSplitA A k αc.1) = 0 from hVK0,
      show intChainCap (topSSet X) (intChainCast _ (Nat.add_right_comm p k 1) zUL) (intCochainSplitB A k αc.1) = 0 from hUL0]; abel
  have hUbd : intBoundary (topSSet ↥U) p wU = intChainMap (topSSetMap jU) p wUV := by
    apply intChainMap_openIncl_inj (Set.subset_union_left (t := V)) p
    rw [intChainMap_boundary, intChainMap_intChainCap, intChainMap_intChainCast, hiU_cU, intBoundary_intChainCap]
    have hT1 : intChainCap (topSSet X) (intBoundary (topSSet X) (p + k) (zUV + zUL)) αA = 0 := by
      have hEq : intBoundary (topSSet X) (p + k) (zUV + zUL) = intBoundary (topSSet X) (p + k) z.1 - intBoundary (topSSet X) (p + k) zVK := by
        rw [map_add, hbdSplit]; abel
      rw [hEq]; exact intChainCap_eq_zero_of_subcomplex_rel _ _ (Submodule.sub_mem _ hbdz_A (intBoundary_mem_subcomplexChains hzVK_A)) hαA_mem
    dsimp only [wUV]; rw [hT1, zero_sub, map_add, LinearMap.add_apply, intChainCap_eq_zero_of_subcomplex_rel _ _ hzUL_B hδαB, add_zero,
      map_zsmul, map_zsmul, ← intChainMap_comp, show topSSetMap jU ≫ topSSetMap iU = topSSetMap iUV from rfl, intChainMap_intChainCap,
      pow_succ, mul_neg_one, neg_smul]
  have hVbd : intBoundary (topSSet ↥V) p wV = intChainMap (topSSetMap jV) p wUV := by
    apply intChainMap_openIncl_inj (Set.subset_union_right (s := U)) p
    dsimp only [wV, wUV]; rw [map_neg, map_neg, intChainMap_boundary, intChainMap_intChainCap, intChainMap_intChainCast, hiV_cV, intBoundary_intChainCap]
    have hT1 : intChainCap (topSSet X) (intBoundary (topSSet X) (p + k) (zUV + zVK)) αB = 0 := by
      have hEq : intBoundary (topSSet X) (p + k) (zUV + zVK) = intBoundary (topSSet X) (p + k) z.1 - intBoundary (topSSet X) (p + k) zUL := by
        rw [map_add, hbdSplit]; abel
      rw [hEq]; exact intChainCap_eq_zero_of_subcomplex_rel _ _ (Submodule.sub_mem _ hbdz_B (intBoundary_mem_subcomplexChains hzUL_B)) hαB_mem
    rw [hT1, zero_sub, neg_neg, map_add, LinearMap.add_apply, intChainCap_eq_zero_of_subcomplex_rel _ _ hzVK_A hδαA, add_zero,
      show intCoboundary (topSSet X) k αB = -intCoboundary (topSSet X) k αA by rw [hδαEq, neg_neg], map_neg, smul_neg,
      map_zsmul, map_zsmul, ← intChainMap_comp, show topSSetMap jV ≫ topSSetMap iV = topSSetMap iUV from rfl, intChainMap_intChainCap,
      pow_succ, mul_neg_one, neg_smul]
  obtain ⟨hcyc, hUVcyc, hSpec⟩ := intAbsMVConnecting_spec hU hV p wU wV wUV hUbd hVbd
  let eS := intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)
  let δSup := intRelCohDeltaSup A B k (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k (intRelCohomologyMk _ _ k αc))
  obtain ⟨βc, hβc⟩ := Submodule.Quotient.mk_surjective _ (eS.symm δSup)
  have hβ_diff : βc.1 - intCoboundary (topSSet X) k αA ∈
      LinearMap.range ((intCoboundary (topSSet X) k).domRestrict (intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k)) := by
    have hβ_mem : βc.1 ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) := by
      rw [intRelCochains_sup_eq]
      exact ⟨funext fun ⟨σ, hσ⟩ => congrFun βc.2.1 ⟨σ, hσ.trans Set.subset_union_left⟩,
        funext fun ⟨σ, hσ⟩ => congrFun βc.2.1 ⟨σ, hσ.trans Set.subset_union_right⟩⟩
    have hδα_mem : intCoboundary (topSSet X) k αA ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) := by
      rw [intRelCochains_sup_eq]; exact ⟨intCoboundary_mem_relCochains _ _ hαA_mem, hδαB⟩
    have hEq0 : intRelCohomologyMk (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) ⟨βc.1, hβ_mem, βc.2.2⟩ =
        intRelCohomologyMk (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1)
          ⟨intCoboundary (topSSet X) k αA, hδα_mem, intCoboundary_intCoboundary _ _ _⟩ := by
      have hβ_eq : eS (intRelCohomologyMk _ _ (k + 1) βc) = δSup := by
        rw [show intRelCohomologyMk _ _ (k + 1) βc = eS.symm δSup from hβc, eS.apply_symm_apply]
      have hcastα : intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k (intRelCohomologyMk _ _ k αc) =
          intRelCohomologyMk (topSSet X) (subspaceSubcomplex X (A ∩ B)) k
            ⟨αc.1, ⟨funext fun ⟨σ, hσ⟩ => congrFun αc.2.1 ⟨σ, (intUCompl_union_eq_inter K L).symm ▸ hσ⟩, αc.2.2⟩⟩ := by
        have haux : ∀ (S : Set X) (hS : uCompl (U ∪ V) (intCompactUnion K L) = S)
            (f : intRelCocycles (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (intCompactUnion K L))) k),
            intTopRelCohomologyCastSet hS k (intRelCohomologyMk _ _ k f) =
              intRelCohomologyMk _ _ k ⟨f.1, ⟨funext fun ⟨σ, hσ⟩ => congrFun f.2.1 ⟨σ, hS ▸ hσ⟩, f.2.2⟩⟩ := by rintro _ rfl _; rfl
        exact haux _ (intUCompl_union_eq_inter K L) αc
      dsimp only [δSup] at hβ_eq; rw [hcastα] at hβ_eq; exact hβ_eq
    rw [← sub_eq_zero, ← map_sub] at hEq0
    obtain ⟨γ, hγ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hEq0; exact ⟨γ, congrArg Subtype.val hγ⟩
  obtain ⟨⟨γ, hγmem⟩, hγeq⟩ := hβ_diff
  have hγAB : γ ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A) k ∧ γ ∈ intRelCochains (topSSet X) (subspaceSubcomplex X B) k := by
    rw [intRelCochains_sup_eq] at hγmem; exact hγmem
  have hβ_wUV : (-1 : ℤ) ^ (p + 1) • intHomologyMk (topSSet ↥(U ∩ V : Set M)) p ⟨wUV, hUVcyc⟩ =
      intRelCapRel (topSSet ↥(U ∩ V : Set M)) (subspaceSubcomplex ↥(U ∩ V : Set M) (uCompl (U ∩ V) (intCompactInter K L)))
        (intRelHomologyCast _ _ hdp (O.fundClass (U ∩ V) (hU.inter hV) (intCompactInter K L)))
        (intMvDeltaAt hU hV K L k (intRelCohomologyMk _ _ k αc)) := by
    rw [← hcUV_fund]
    have hmv : intMvDeltaAt hU hV K L k (intRelCohomologyMk _ _ k αc) =
        intRelCohomologyMk _ _ (k + 1) ⟨intCochainMap (topSSetMap iUV) (k + 1) βc.1,
          ⟨funext fun ⟨σ, hσ⟩ => congrFun βc.2.1 ⟨(topSSetMap iUV).app (op ⦋k + 1⦌) σ, by
              rintro _ ⟨t, rfl⟩; exact (not_and_or.mp (hσ ⟨t, rfl⟩)).elim Or.inl Or.inr⟩,
           by change intCoboundary _ (k + 1) _ = 0; rw [← intCochainMap_coboundary, βc.2.2, map_zero]⟩⟩ := by
      dsimp only [intMvDeltaAt, intRelCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [show eS.symm δSup = intRelCohomologyMk _ _ (k + 1) βc from hβc.symm]
      have haux : ∀ (S : Set X) (hS : A ∪ B = S) (hMap : Set.MapsTo iUV (uCompl (U ∩ V) (intCompactInter K L)) S)
          (f : intRelCocycles (topSSet X) (subspaceSubcomplex X (A ∪ B)) (k + 1)),
          intTopRelCohomologyMap iUV hMap (k + 1) (intTopRelCohomologyCastSet hS (k + 1) (intRelCohomologyMk _ _ (k + 1) f)) =
            intRelCohomologyMk _ _ (k + 1) ⟨intCochainMap (topSSetMap iUV) (k + 1) f.1,
              ⟨funext fun ⟨σ, hσ⟩ => congrFun f.2.1 ⟨(topSSetMap iUV).app (op ⦋k + 1⦌) σ, hS ▸ (by rintro _ ⟨t, rfl⟩; exact hMap (hσ ⟨t, rfl⟩))⟩,
               by change intCoboundary _ (k + 1) _ = 0; rw [← intCochainMap_coboundary, f.2.2, map_zero]⟩⟩ := by rintro _ rfl _ _; rfl
      exact haux _ (intUCompl_inter_eq_union K L).symm (uCompl_openIncl_mapsTo _ (intCompactInter K L)) βc
    rw [hmv, ← map_zsmul]; change intHomologyMk _ p _ = intHomologyMk _ p _; rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(-1 : ℤ) ^ p • intChainCap (topSSet ↥(U ∩ V : Set M))
        (intChainCast _ (Nat.add_right_comm p k 1) cUV.1) (intCochainMap (topSSetMap iUV) k γ),
      Subtype.ext (intChainMap_openIncl_inj (T := U ∪ V) (Set.inter_subset_left.trans Set.subset_union_left) p ?_)⟩
    change intChainMap (topSSetMap iUV) p (intBoundary _ p _) =
      intChainMap (topSSetMap iUV) p (((-1 : ℤ) ^ (p + 1) • wUV) - intChainCap _ cUV.1 (intCochainMap (topSSetMap iUV) (k + 1) βc.1))
    rw [map_zsmul, map_zsmul, intChainMap_boundary, intChainMap_intChainCap, intChainMap_intChainCast, intBoundary_intChainCap]
    have hbdγ : intChainCap (topSSet X) (intBoundary (topSSet X) (p + k) zUV) γ = 0 := by
      have hEq : intBoundary (topSSet X) (p + k) zUV = intBoundary (topSSet X) (p + k) z.1 - intBoundary (topSSet X) (p + k) zUL - intBoundary (topSSet X) (p + k) zVK := by
        rw [hbdSplit]; abel
      have hbdz_A' : intBoundary (topSSet X) (p + k) z.1 ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) (p + k) := hbdz_A
      rw [hEq, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
        intChainCap_eq_zero_of_subcomplex_rel _ _ hbdz_A' hγAB.1,
        intChainCap_eq_zero_of_subcomplex_rel _ _ (intBoundary_mem_subcomplexChains hzUL_B) hγAB.2,
        intChainCap_eq_zero_of_subcomplex_rel _ _ (intBoundary_mem_subcomplexChains hzVK_A) hγAB.1, sub_zero, sub_zero]
    have hsq : ∀ m : ℕ, (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := fun m => by rw [← pow_add, show m + m = 2 * m by ring, pow_mul]; norm_num
    dsimp only [zUV] at hbdγ; dsimp only [wUV]
    rw [show intChainCap (topSSet X) (intBoundary (topSSet X) (p + k) (intChainMap (topSSetMap iUV) (p + k + 1) cUV.1)) γ = 0 from hbdγ,
      zero_sub, smul_neg, smul_smul, hsq p, one_smul,
      show intCoboundary (topSSet X) k γ = βc.1 - intCoboundary (topSSet X) k αA from hγeq,
      map_sub, map_sub, map_zsmul, map_zsmul, smul_smul, hsq (p + 1), one_smul, intChainMap_intChainCap, intChainMap_intChainCap, neg_sub]; rfl
  apply (intZHomEquivNat ↥(U ∩ V : Set M) hpZ).injective
  have hLHS : intZHomEquivNat ↥(U ∩ V : Set M) hpZ (intDualityMap O (U ∩ V) (hU.inter hV) (k + 1)
      (intMvCompactDelta hU hV k (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) (intRelCohomologyMk _ _ k αc)))) =
      (-1 : ℤ) ^ (p + 1) • intHomologyMk _ p ⟨wUV, hUVcyc⟩ := by
    rw [intMvCompactDelta_of_union, intZHomEquivNat_eq_subEquiv _ (Nat.succ_le_of_lt hk) rfl hpZ]
    have hEval : intZHomologySubEquiv ↥(U ∩ V : Set M) (Nat.succ_le_of_lt hk) (intDualityMap O (U ∩ V) (hU.inter hV) (k + 1)
        (intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K L) (intMvDeltaAt hU hV K L k (intRelCohomologyMk _ _ k αc)))) =
        intRelCapRel _ _ (intRelHomologyCast _ _ hdp (O.fundClass (U ∩ V) (hU.inter hV) (intCompactInter K L)))
          (intMvDeltaAt hU hV K L k (intRelCohomologyMk _ _ k αc)) := by
      dsimp only [intDualityMap]; rw [dif_pos (Nat.succ_le_of_lt hk)]
      change intZHomologySubEquiv _ _ ((intZHomologySubEquiv _ _).symm _) = _
      rw [LinearEquiv.apply_symm_apply, intCompactCohomologyLift_of]
    rw [hEval, ← hβ_wUV]; rfl
  have hRHS : intZHomEquivNat ↥(U ∩ V : Set M) hpZ (intMvZHomDelta hU hV d k (intDualityMap O (U ∪ V) (hU.union hV) k
      (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) (intRelCohomologyMk _ _ k αc)))) =
      (-1 : ℤ) ^ (p + 1) • intAbsMVConnecting hU hV p (intHomologyCast (topSSet X) hdk
        (intRelCapRel (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (intCompactUnion K L)))
          (intRelHomologyCast _ _ (Nat.sub_add_cancel (le_of_lt hk)).symm (O.fundClass (U ∪ V) (hU.union hV) (intCompactUnion K L)))
          (intRelCohomologyMk _ _ k αc))) := by
    rw [intZHomEquivNat_mvDelta hU hV hdp hpZ hp1Z, intZHomEquivNat_eq_subEquiv _ (le_of_lt hk) hdk hp1Z]
    have hEvalX : intZHomologySubEquiv X (le_of_lt hk) (intDualityMap O (U ∪ V) (hU.union hV) k
        (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) (intRelCohomologyMk _ _ k αc))) =
        intRelCapRel _ _ (intRelHomologyCast _ _ (Nat.sub_add_cancel (le_of_lt hk)).symm (O.fundClass (U ∪ V) (hU.union hV) (intCompactUnion K L)))
          (intRelCohomologyMk _ _ k αc) := by
      dsimp only [intDualityMap]; rw [dif_pos (le_of_lt hk)]
      change intZHomologySubEquiv _ _ ((intZHomologySubEquiv _ _).symm _) = _
      rw [LinearEquiv.apply_symm_apply, intCompactCohomologyLift_of]
    rw [hEvalX]
  have hCastCap : intHomologyCast (topSSet X) hdk
      (intRelCapRel (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (intCompactUnion K L)))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel (le_of_lt hk)).symm (O.fundClass (U ∪ V) (hU.union hV) (intCompactUnion K L)))
        (intRelCohomologyMk _ _ k αc)) =
      intHomologyMk (topSSet X) (p + 1) ⟨_, hcyc⟩ := by
    have hswap : ∀ (m : ℕ) (hm : m = p + 1) (w : IntTopRelHomology X (uCompl (U ∪ V) (intCompactUnion K L)) (m + k)),
        intHomologyCast (topSSet X) hm (intRelCapRel _ _ w (intRelCohomologyMk _ _ k αc)) =
          intRelCapRel _ _ (intRelHomologyCast _ _ (congrArg (· + k) hm) w) (intRelCohomologyMk _ _ k αc) := by rintro _ rfl _; rfl
    have hcomp : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (w : IntTopRelHomology X (uCompl (U ∪ V) (intCompactUnion K L)) a),
        intRelHomologyCast _ _ h2 (intRelHomologyCast _ _ h1 w) = intRelHomologyCast _ _ (h1.trans h2) w := by rintro _ _ _ rfl rfl _; rfl
    have hcast_mk : ∀ (a b : ℕ) (hab : a = b) (zc : intRelCycles (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) (intCompactUnion K L))) a),
        intRelHomologyCast _ _ hab (intRelHomologyMk _ _ a zc) = intRelHomologyMk _ _ b ⟨intChainCast _ hab zc.1, by subst hab; simp [zc.2]⟩ := by
      rintro _ _ rfl zc; change intRelHomologyMk _ _ _ zc = intRelHomologyMk _ _ _ _
      congr 1; apply Subtype.ext; exact (intChainCast_refl _ _ zc.1).symm
    rw [hswap _ hdk, hcomp, ← hcomp d (p + (k + 1)) (p + 1 + k) hdp (Nat.add_right_comm p k 1), ← hzMk, hcast_mk]
    exact congrArg (intHomologyMk (topSSet X) (p + 1)) (Subtype.ext hPushDiff.symm)
  change intZHomEquivNat ↥(U ∩ V : Set M) hpZ (intDualityMap O (U ∩ V) (hU.inter hV) (k + 1)
      (intMvCompactDelta hU hV k (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) (intRelCohomologyMk _ _ k αc)))) =
    intZHomEquivNat ↥(U ∩ V : Set M) hpZ (intMvZHomDelta hU hV d k (intDualityMap O (U ∪ V) (hU.union hV) k
      (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) (intRelCohomologyMk _ _ k αc))))
  rw [hLHS, hRHS, hCastCap, hSpec]

/-- Commutativity of `intDualityMap` with the integral Mayer–Vietoris connecting homomorphisms. -/
theorem intMvCompactDelta_comm_duality {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {d : ℕ} (O : IntOrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (x : IntCompactCohomology (U ∪ V) k) :
    intDualityMap O (U ∩ V) (hU.inter hV) (k + 1) (intMvCompactDelta hU hV k x) =
      intMvZHomDelta hU hV d k (intDualityMap O (U ∪ V) (hU.union hV) k x) := by
  by_cases hk : k < d
  · obtain ⟨C, α, rfl⟩ := intCompactCohomology_exists_of (U ∪ V) k x
    obtain ⟨K, L, hC⟩ := intCompact_union_decomp hU hV C
    rw [← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) hC]
    exact intMvCompactDelta_comm_duality_at O hU hV K L hk _
  · exact (intZHomology_subsingleton_of_neg ↥(U ∩ V : Set M) (m := (d : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)).elim _ _

/-- Unconditional integral Mayer–Vietoris duality data on any locally compact Hausdorff space `M`
equipped with `O : IntOrientationSystem M d`. -/
def intMVDualityDataOfLocallyCompact {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {d : ℕ} (O : IntOrientationSystem M d) (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) :
    IntMVDualityData O U V hU hV where
  iC := intMvCompactIncl hU hV
  jC := intMvCompactSum hU hV
  δC := intMvCompactDelta hU hV
  exactC_j := intMvCompact_exact_j hU hV
  exactC_δ := intMvCompact_exact_δ hU hV
  exactC_i := intMvCompact_exact_i hU hV
  iH := intMvZHomIncl d
  jH := intMvZHomSum d
  δH := intMvZHomDelta hU hV d
  exactH_j := intMvZHom_exact_j hU hV d
  exactH_δ := intMvZHom_exact_δ hU hV d
  exactH_i := intMvZHom_exact_i hU hV d
  comm_i k x := Prod.ext
    (intDualityMap_compactCohomologyPush O (hU.inter hV) hU Set.inter_subset_left k x)
    (intDualityMap_compactCohomologyPush O (hU.inter hV) hV Set.inter_subset_right k x)
  comm_j k p := by
    change intDualityMap O (U ∪ V) (hU.union hV) k
      (intCompactCohomologyPush hU Set.subset_union_left k p.1 -
       intCompactCohomologyPush hV Set.subset_union_right k p.2) = _
    rw [map_sub, intDualityMap_compactCohomologyPush, intDualityMap_compactCohomologyPush]; rfl
  comm_δ := intMvCompactDelta_comm_duality O hU hV

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
