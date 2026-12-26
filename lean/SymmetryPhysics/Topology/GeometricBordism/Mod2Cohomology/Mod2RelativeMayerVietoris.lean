/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2AbsoluteMayerVietoris

/-!
# Unconditional Relative Mod-2 Mayer–Vietoris Sequence

Building unconditionally on `Mod2AbsoluteMayerVietoris`, this module proves the relative
Mayer–Vietoris long exact sequence for any topological space `X` and open subsets `U, V : Set X`:

1. **Subspace chain intersection (`subspaceChains_inf`):**
   `subspaceChains X U n ⊓ subspaceChains X V n = subspaceChains X (U ∩ V) n`.
2. **Relative Mayer–Vietoris short exact sequence (`relMVShortComplex_shortExact`):**
   `0 → C_*(X, U ∩ V) → C_*(X, U) ⊞ C_*(X, V) → C_*(X) / (S_U ⊔ S_V) → 0`.
3. **Quasi-isomorphism onto `C_*(X, U ∪ V)` (`sumRelToUnionRel_quasiIso`):** via
   `HomologicalComplex.HomologySequence.quasiIso_τ₃` and `smallToUnion_quasiIso`.
4. **Exactness on `Mod2RelHomology` (`relMV_exact_at_prod`, `relMV_exact_at_inter`,
   `relMV_exact_at_union`):** exactness at all three positions of the relative
   Mayer–Vietoris long exact sequence.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits HomologicalComplex
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Subspace Chain Monotonicity & Intersection -/

lemma subspaceChains_mono {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) (n : ℕ) :
    subspaceChains X A n ≤ subspaceChains X B n := by
  rintro _ ⟨a, rfl⟩
  refine ⟨chainMap (subsetIncl hAB) n a, ?_⟩
  rw [← LinearMap.comp_apply, ← chainMap_comp]; rfl

/-- `subspaceChains X U n ⊓ subspaceChains X V n = subspaceChains X (U ∩ V) n`. -/
theorem subspaceChains_inf {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    subspaceChains X U n ⊓ subspaceChains X V n = subspaceChains X (U ∩ V) n := by
  classical
  refine le_antisymm ?_ (le_inf (subspaceChains_mono Set.inter_subset_left n)
    (subspaceChains_mono Set.inter_subset_right n))
  rintro c ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let f := mod2ChainEquivFinsupp X n c
  have hsupp : ∀ σ ∈ f.support,
      Set.range ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n)) σ) ⊆ U ∩ V := by
    intro σ hσ
    have hne : f σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hUσ : Set.range ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n)) σ) ⊆ U := by
      have hfa : f = Finsupp.mapDomain
          ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion U))).app (.op (SimplexCategory.mk n)))
          (mod2ChainEquivFinsupp ↥U n a) := by
        dsimp only [f]; rw [← ha]; exact mod2ChainEquivFinsupp_chainMap (subspaceInclusion U) n a
      rw [hfa] at hne
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      rintro _ ⟨t, rfl⟩; exact ((TopCat.of ↥U).toSSetObjEquiv (.op (SimplexCategory.mk n)) τ t).2
    have hVσ : Set.range ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n)) σ) ⊆ V := by
      have hfb : f = Finsupp.mapDomain
          ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion V))).app (.op (SimplexCategory.mk n)))
          (mod2ChainEquivFinsupp ↥V n b) := by
        dsimp only [f]; rw [← hb]; exact mod2ChainEquivFinsupp_chainMap (subspaceInclusion V) n b
      rw [hfb] at hne
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      rintro _ ⟨t, rfl⟩; exact ((TopCat.of ↥V).toSSetObjEquiv (.op (SimplexCategory.mk n)) τ t).2
    exact Set.subset_inter hUσ hVσ
  have hc : c = ∑ σ ∈ f.support.attach,
      f σ.1 • (mod2ChainEquivFinsupp X n).symm (Finsupp.single σ.1 1) := by
    apply (mod2ChainEquivFinsupp X n).injective
    rw [map_sum]; simp only [map_smul, LinearEquiv.apply_symm_apply]
    ext σ; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : σ ∈ f.support
    · rw [Finset.sum_eq_single ⟨σ, h⟩
        (fun τ _ hτ ↦ by
          rw [Finsupp.single_eq_of_ne (fun h' : σ = τ.1 ↦ hτ (Subtype.ext h'.symm)), mul_zero])
        (fun h' ↦ absurd (Finset.mem_attach _ _) h'),
        Finsupp.single_eq_same, mul_one]
    · rw [Finset.sum_eq_zero fun τ _ ↦ by
        rw [Finsupp.single_eq_of_ne (fun h' : σ = τ.1 ↦ h (h' ▸ τ.2)), mul_zero]]
      exact Finsupp.notMem_support_iff.mp h
  rw [hc]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  let τ := liftSimplexToSubspace (X := TopCat.of X) (S := U ∩ V) σ.1 (hsupp σ.1 σ.2)
  refine ⟨(mod2ChainEquivFinsupp ↥(U ∩ V : Set X) n).symm (Finsupp.single τ 1), ?_⟩
  apply (mod2ChainEquivFinsupp X n).injective
  rw [mod2ChainEquivFinsupp_chainMap, LinearEquiv.apply_symm_apply, Finsupp.mapDomain_single,
    LinearEquiv.apply_symm_apply]
  exact congrArg (fun s ↦ Finsupp.single s (1 : ZMod 2))
    (map_subspaceIncl_lift (X := TopCat.of X) σ.1 (hsupp σ.1 σ.2))

/-! ### 2. Relative Mayer–Vietoris Short Exact Sequence and Quasi-Isomorphism -/

private abbrev sumRelSubmodule (X : Type) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Submodule (ZMod 2) (Mod2Chain X n) :=
  subspaceChains X U n ⊔ subspaceChains X V n

private def sumRelBoundary (X : Type) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (Mod2Chain X (n + 1) ⧸ sumRelSubmodule X U V (n + 1)) →ₗ[ZMod 2]
      (Mod2Chain X n ⧸ sumRelSubmodule X U V n) :=
  Submodule.mapQ _ _ (boundary X n) (sup_le
    (fun _ hc ↦ Submodule.mem_sup_left (boundary_mem_subspaceChains hc))
    (fun _ hc ↦ Submodule.mem_sup_right (boundary_mem_subspaceChains hc)))

private def sumRelChainComplex (X : Type) [TopologicalSpace X] (U V : Set X) :
    ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of (ZMod 2) (Mod2Chain X n ⧸ sumRelSubmodule X U V n))
    (fun n ↦ ModuleCat.ofHom (sumRelBoundary X U V n))
    (fun n ↦ ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ by
      change (sumRelSubmodule X U V n).mkQ (boundary X n (boundary X (n + 1) c)) = 0
      rw [boundary_boundary, map_zero])

private lemma sumRelChainComplex_d (X : Type) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    ((sumRelChainComplex X U V).d (n + 1) n).hom = sumRelBoundary X U V n := by
  dsimp only [sumRelChainComplex]; rw [ChainComplex.of_d]; rfl

private def relToSumLeft (X : Type) [TopologicalSpace X] (U V : Set X) :
    mod2RelChainComplex X U ⟶ sumRelChainComplex X U V where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id le_sup_left)
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    apply ModuleCat.hom_ext; refine Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ ?_
    change ((sumRelChainComplex X U V).d (n + 1) n).hom ((sumRelSubmodule X U V (n + 1)).mkQ c) =
      Submodule.mapQ _ _ LinearMap.id le_sup_left
        (((mod2RelChainComplex X U).d (n + 1) n).hom (relChainMk X U (n + 1) c))
    rw [sumRelChainComplex_d, mod2RelChainComplex_d]
    exact congrArg (Submodule.mapQ _ _ LinearMap.id le_sup_left) (relBoundary_mk X U n c).symm

private def relToSumRight (X : Type) [TopologicalSpace X] (U V : Set X) :
    mod2RelChainComplex X V ⟶ sumRelChainComplex X U V where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id le_sup_right)
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    apply ModuleCat.hom_ext; refine Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ ?_
    change ((sumRelChainComplex X U V).d (n + 1) n).hom ((sumRelSubmodule X U V (n + 1)).mkQ c) =
      Submodule.mapQ _ _ LinearMap.id le_sup_right
        (((mod2RelChainComplex X V).d (n + 1) n).hom (relChainMk X V (n + 1) c))
    rw [sumRelChainComplex_d, mod2RelChainComplex_d]
    exact congrArg (Submodule.mapQ _ _ LinearMap.id le_sup_right) (relBoundary_mk X V n c).symm

private lemma relChainMap_relInclPairMap_mk {X : Type} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (n : ℕ) (c : Mod2Chain X n) :
    relChainMap (relInclPairMap hAB) n (relChainMk X A n c) = relChainMk X B n c := by
  change relChainMk X B n (chainMap (ContinuousMap.id X) n c) = relChainMk X B n c
  rw [chainMap_id, LinearMap.id_apply]

private def sumRelToUnionRel (X : Type) [TopologicalSpace X] (U V : Set X) :
    sumRelChainComplex X U V ⟶ mod2RelChainComplex X (U ∪ V) where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id
    (sup_le (subspaceChains_mono Set.subset_union_left n) (subspaceChains_mono Set.subset_union_right n)))
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    apply ModuleCat.hom_ext; refine Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ ?_
    change ((mod2RelChainComplex X (U ∪ V)).d (n + 1) n).hom (relChainMk X (U ∪ V) (n + 1) c) =
      Submodule.mapQ _ _ LinearMap.id
        (sup_le (subspaceChains_mono Set.subset_union_left n) (subspaceChains_mono Set.subset_union_right n))
        (((sumRelChainComplex X U V).d (n + 1) n).hom ((sumRelSubmodule X U V (n + 1)).mkQ c))
    rw [sumRelChainComplex_d, mod2RelChainComplex_d]; exact relBoundary_mk X (U ∪ V) n c

private def relMVShortComplex (X : Type) [TopologicalSpace X] (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
  ShortComplex.mk
    (biprod.lift (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left))
      (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right)))
    (biprod.desc (relToSumLeft X U V) (relToSumRight X U V))
    (by
      rw [biprod.lift_desc]
      refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
        Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ ?_
      change ((mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left) ≫ relToSumLeft X U V).f n).hom
          (relChainMk X (U ∩ V) n c) +
        ((mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right) ≫ relToSumRight X U V).f n).hom
          (relChainMk X (U ∩ V) n c) = 0
      have h1 : ((mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left) ≫ relToSumLeft X U V).f n).hom
          (relChainMk X (U ∩ V) n c) = (sumRelSubmodule X U V n).mkQ c := by
        change Submodule.mapQ _ _ LinearMap.id le_sup_left
          (relChainMap (relInclPairMap Set.inter_subset_left) n (relChainMk X (U ∩ V) n c)) = _
        rw [relChainMap_relInclPairMap_mk]; rfl
      have h2 : ((mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right) ≫ relToSumRight X U V).f n).hom
          (relChainMk X (U ∩ V) n c) = (sumRelSubmodule X U V n).mkQ c := by
        change Submodule.mapQ _ _ LinearMap.id le_sup_right
          (relChainMap (relInclPairMap Set.inter_subset_right) n (relChainMk X (U ∩ V) n c)) = _
        rw [relChainMap_relInclPairMap_mk]; rfl
      rw [h1, h2]
      let q : Mod2Chain X n ⧸ sumRelSubmodule X U V n := (sumRelSubmodule X U V n).mkQ c
      change q + q = 0
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul])

private lemma relMVShortComplex_shortExact (X : Type) [TopologicalSpace X] (U V : Set X) :
    (relMVShortComplex X U V).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let CU := mod2RelChainComplex X U; let CV := mod2RelChainComplex X V
  let fN : (mod2RelChainComplex X (U ∩ V)).X n ⟶ (CU ⊞ CV).X n := (relMVShortComplex X U V).f.f n
  let gN : (CU ⊞ CV).X n ⟶ (sumRelChainComplex X U V).X n := (relMVShortComplex X U V).g.f n
  have hzero : fN ≫ gN = 0 := HomologicalComplex.congr_hom (relMVShortComplex X U V).zero n
  let eB : (CU ⊞ CV).X n ≅ ModuleCat.of (ZMod 2) (Mod2RelChain X U n × Mod2RelChain X V n) :=
    { hom := ModuleCat.ofHom (LinearMap.prod ((biprod.fst : CU ⊞ CV ⟶ CU).f n).hom
        ((biprod.snd : CU ⊞ CV ⟶ CV).f n).hom)
      inv := ModuleCat.ofHom (LinearMap.coprod ((biprod.inl : CU ⟶ CU ⊞ CV).f n).hom
        ((biprod.inr : CV ⟶ CU ⊞ CV).f n).hom)
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun w ↦
        congrArg (fun φ : CU ⊞ CV ⟶ CU ⊞ CV ↦ (φ.f n).hom w) (biprod.total (X := CU) (Y := CV))
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
        let a' : (CU.X n : Type) := a; let b' : (CV.X n : Type) := b
        have h1 := congrArg (fun φ : CU ⟶ CU ↦ (φ.f n).hom a') (biprod.inl_fst (X := CU) (Y := CV))
        have h2 := congrArg (fun φ : CV ⟶ CU ↦ (φ.f n).hom b') (biprod.inr_fst (X := CU) (Y := CV))
        have h3 := congrArg (fun φ : CU ⟶ CV ↦ (φ.f n).hom a') (biprod.inl_snd (X := CU) (Y := CV))
        have h4 := congrArg (fun φ : CV ⟶ CV ↦ (φ.f n).hom b') (biprod.inr_snd (X := CU) (Y := CV))
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, HomologicalComplex.zero_f,
          ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero] at h1 h2 h3 h4
        exact Prod.ext
          (by change ((biprod.fst : CU ⊞ CV ⟶ CU).f n).hom
                (((biprod.inl : CU ⟶ CU ⊞ CV).f n).hom a' + ((biprod.inr : CV ⟶ CU ⊞ CV).f n).hom b') = a'
              rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (add_zero a'))
          (by change ((biprod.snd : CU ⊞ CV ⟶ CV).f n).hom
                (((biprod.inl : CU ⟶ CU ⊞ CV).f n).hom a' + ((biprod.inr : CV ⟶ CU ⊞ CV).f n).hom b') = b'
              rw [map_add]; exact (congrArg₂ (· + ·) h3 h4).trans (zero_add b')) }
  have hf : ∀ c : Mod2Chain X n, eB.hom.hom (fN.hom (relChainMk X (U ∩ V) n c)) =
      (relChainMk X U n c, relChainMk X V n c) := fun c ↦ by
    have h1 := congrArg (fun φ : mod2RelChainComplex X (U ∩ V) ⟶ CU ↦
      (φ.f n).hom (relChainMk X (U ∩ V) n c))
      (biprod.lift_fst (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left))
        (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right)))
    have h2 := congrArg (fun φ : mod2RelChainComplex X (U ∩ V) ⟶ CV ↦
      (φ.f n).hom (relChainMk X (U ∩ V) n c))
      (biprod.lift_snd (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left))
        (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right)))
    exact Prod.ext (h1.trans (relChainMap_relInclPairMap_mk _ n c))
      (h2.trans (relChainMap_relInclPairMap_mk _ n c))
  have hg : ∀ a b : Mod2Chain X n, gN.hom (eB.inv.hom (relChainMk X U n a, relChainMk X V n b)) =
      (sumRelSubmodule X U V n).mkQ (a + b) := fun a b ↦ by
    have h1 := congrArg (fun φ : CU ⟶ sumRelChainComplex X U V ↦ (φ.f n).hom (relChainMk X U n a))
      (biprod.inl_desc (relToSumLeft X U V) (relToSumRight X U V))
    have h2 := congrArg (fun φ : CV ⟶ sumRelChainComplex X U V ↦ (φ.f n).hom (relChainMk X V n b))
      (biprod.inr_desc (relToSumLeft X U V) (relToSumRight X U V))
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp] at h1 h2
    change gN.hom (((biprod.inl : CU ⟶ CU ⊞ CV).f n).hom (relChainMk X U n a) +
      ((biprod.inr : CV ⟶ CU ⊞ CV).f n).hom (relChainMk X V n b)) = _
    rw [map_add]
    exact (congrArg₂ (· + ·) h1 h2).trans (map_add (sumRelSubmodule X U V n).mkQ a b).symm
  have hMono : Mono fN := (ModuleCat.mono_iff_injective fN).mpr (by
    rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (subspaceChains X (U ∩ V) n) q
    have hp : eB.hom.hom (fN.hom (relChainMk X (U ∩ V) n c)) = 0 := by
      change eB.hom.hom (fN.hom (Submodule.Quotient.mk c)) = 0; rw [hq, map_zero]
    rw [hf c] at hp
    have hU : c ∈ subspaceChains X U n := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hp)
    have hV : c ∈ subspaceChains X V n := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hp)
    exact (Submodule.Quotient.mk_eq_zero _).mpr (subspaceChains_inf U V n ▸ ⟨hU, hV⟩))
  have hEpi : Epi gN := (ModuleCat.epi_iff_surjective gN).mpr (fun q ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (sumRelSubmodule X U V n) q
    refine ⟨eB.inv.hom (relChainMk X U n c, relChainMk X V n 0), ?_⟩
    rw [hg c 0, add_zero]; rfl)
  change (ShortComplex.mk fN gN hzero).ShortExact
  refine ShortComplex.ShortExact.mk ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_)
  ext w; constructor
  · rintro ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hzero) x
  · intro hw; rw [LinearMap.mem_ker] at hw
    let p := eB.hom.hom w
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (subspaceChains X U n) p.1
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (subspaceChains X V n) p.2
    have hwp : w = eB.inv.hom (relChainMk X U n a, relChainMk X V n b) := by
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eB.hom_inv_id) w
      have h2 : p = (relChainMk X U n a, relChainMk X V n b) := Prod.ext ha.symm hb.symm
      exact h1.symm.trans (congrArg eB.inv.hom h2)
    have hzero' : (sumRelSubmodule X U V n).mkQ (a + b) = 0 := by
      rw [← hg a b, ← hwp]; exact hw
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hzero')
    refine ⟨relChainMk X (U ∩ V) n (a + u), (isoToLinearEquiv eB).injective ?_⟩
    have hinv : eB.hom.hom (eB.inv.hom (relChainMk X U n a, relChainMk X V n b)) =
        (relChainMk X U n a, relChainMk X V n b) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eB.inv_hom_id) _
    change eB.hom.hom (fN.hom (relChainMk X (U ∩ V) n (a + u))) = eB.hom.hom w
    rw [hf (a + u), hwp, hinv]; apply Prod.ext
    · exact (Submodule.Quotient.eq (subspaceChains X U n)).mpr (by simpa [mod2_neg_eq] using hu)
    · have hbv : (a + u) - b = v := by
        calc (a + u) - b = (a + b) + u := by rw [sub_eq_add_neg, mod2_neg_eq]; abel
          _ = (u + v) + u := by rw [← huv]
          _ = (u + u) + v := by abel
          _ = v := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, zero_add]
      exact (Submodule.Quotient.eq (subspaceChains X V n)).mpr (by rw [hbv]; exact hv)

private def sumRelπ (X : Type) [TopologicalSpace X] (U V : Set X) :
    singularChainComplex (TopCat.of X) ⟶ sumRelChainComplex X U V where
  f n := ModuleCat.ofHom (sumRelSubmodule X U V n).mkQ
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ ?_
    change ((sumRelChainComplex X U V).d (n + 1) n).hom ((sumRelSubmodule X U V (n + 1)).mkQ c) = _
    rw [sumRelChainComplex_d]; rfl

private lemma sumRelToUnionRel_quasiIso {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) : QuasiIso (sumRelToUnionRel X U V) := by
  let S₁ : ShortComplex (ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
    ShortComplex.mk (smallChainsIncl (TopCat.of X) (pairCover (X := TopCat.of X) U V))
      (sumRelπ X U V)
      (HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun σ ↦ by
        rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero, ← Category.assoc]
        dsimp only [smallChainsIncl]; rw [SSet.ι_chainComplexMap_f]
        apply ModuleCat.hom_ext; refine LinearMap.ext fun r ↦ ?_
        have hmem : ∀ (W : Set X),
            Set.range ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n)) σ.1) ⊆ W →
            (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) σ.1).hom r :
              Mod2Chain X n) ∈ subspaceChains X W n := by
          intro W hW
          let τ := liftSimplexToSubspace (X := TopCat.of X) (S := W) σ.1 hW
          refine ⟨((TopCat.toSSet.obj (TopCat.of ↥W)).ιChainComplex
            (R := ModuleCat.of (ZMod 2) (ZMod 2)) τ).hom r, ?_⟩
          have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            (SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (SingularSubdivision.subspaceIncl (X := TopCat.of X) W))
              (R := ModuleCat.of (ZMod 2) (ZMod 2)) (x := τ))) r
          rw [← map_subspaceIncl_lift (X := TopCat.of X) σ.1 hW]
          exact h1
        change (sumRelSubmodule X U V n).mkQ
          (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) σ.1).hom r) = 0
        refine (Submodule.Quotient.mk_eq_zero (sumRelSubmodule X U V n)).mpr ?_
        rcases σ.2 with ⟨b, hb⟩; cases b
        · exact Submodule.mem_sup_right (hmem V hb)
        · exact Submodule.mem_sup_left (hmem U hb))
  let S₂ : ShortComplex (ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
    ShortComplex.mk (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) (U ∪ V)))
      (mod2RelChainComplexπ X (U ∪ V))
      (HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩)
  have hS₁ : S₁.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    let fN := (smallChainsIncl (TopCat.of X) (pairCover (X := TopCat.of X) U V)).f n
    let gN := (sumRelπ X U V).f n
    have hz : fN ≫ gN = 0 := HomologicalComplex.congr_hom S₁.zero n
    have : Mono fN := mono_smallChainsIncl_f (TopCat.of X) (pairCover (X := TopCat.of X) U V) n
    have : Epi gN := (ModuleCat.epi_iff_surjective gN).mpr (Submodule.Quotient.mk_surjective (sumRelSubmodule X U V n))
    change (ShortComplex.mk fN gN hz).ShortExact
    refine ShortComplex.ShortExact.mk ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_)
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) x
    · intro hc
      let c' : Mod2Chain X n := c
      have hc' : c' ∈ sumRelSubmodule X U V n :=
        (Submodule.Quotient.mk_eq_zero (sumRelSubmodule X U V n)).mp hc
      obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, hEq⟩ := Submodule.mem_sup.mp hc'
      refine ⟨((pairLeftIncl (X := TopCat.of X) U V).f n).hom a +
        ((pairRightIncl (X := TopCat.of X) U V).f n).hom b, ?_⟩
      have hl : pairLeftIncl (X := TopCat.of X) U V ≫
          smallChainsIncl (TopCat.of X) (pairCover (X := TopCat.of X) U V) =
          singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) U) :=
        HomologicalComplex.hom_ext _ _ fun m ↦ SSet.chainComplex_hom_ext fun τ ↦ by
          rw [HomologicalComplex.comp_f, ← Category.assoc]
          dsimp only [pairLeftIncl, smallChainsIncl, singularChainMap]
          rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
      have hr : pairRightIncl (X := TopCat.of X) U V ≫
          smallChainsIncl (TopCat.of X) (pairCover (X := TopCat.of X) U V) =
          singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) V) :=
        HomologicalComplex.hom_ext _ _ fun m ↦ SSet.chainComplex_hom_ext fun τ ↦ by
          rw [HomologicalComplex.comp_f, ← Category.assoc]
          dsimp only [pairRightIncl, smallChainsIncl, singularChainMap]
          rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
      exact (map_add fN.hom _ _).trans ((congrArg₂ (· + ·)
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.f n) hl)) a)
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.f n) hr)) b)).trans hEq)
  have hS₂ : S₂.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    let fN := (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) (U ∪ V))).f n
    let gN := (mod2RelChainComplexπ X (U ∪ V)).f n
    have hz : fN ≫ gN = 0 := HomologicalComplex.congr_hom S₂.zero n
    have : Mono fN := (ModuleCat.mono_iff_injective fN).mpr (chainMap_injective Subtype.val_injective n)
    have : Epi gN := (ModuleCat.epi_iff_surjective gN).mpr (Submodule.Quotient.mk_surjective (subspaceChains X (U ∪ V) n))
    change (ShortComplex.mk fN gN hz).ShortExact
    refine ShortComplex.ShortExact.mk ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_)
    ext c; exact (Submodule.Quotient.mk_eq_zero (subspaceChains X (U ∪ V) n)).symm
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := smallToUnion U V, τ₂ := 𝟙 _, τ₃ := sumRelToUnionRel X U V
      comm₁₂ := by rw [Category.comp_id]; exact smallToUnion_comp_subspaceIncl U V
      comm₂₃ := by
        rw [Category.id_comp]
        exact HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  have h1 : QuasiIso φ.τ₁ := smallToUnion_quasiIso hU hV
  have h2 : QuasiIso φ.τ₂ := inferInstanceAs (QuasiIso (𝟙 (singularChainComplex (TopCat.of X))))
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂ h1 h2

private def sumRelToUnionRelHomologyIso {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    (sumRelChainComplex X U V).homology k ≅ (mod2RelChainComplex X (U ∪ V)).homology k :=
  haveI : QuasiIsoAt (sumRelToUnionRel X U V) k :=
    (quasiIso_iff (sumRelToUnionRel X U V)).mp (sumRelToUnionRel_quasiIso hU hV) k
  haveI : IsIso (HomologicalComplex.homologyMap (sumRelToUnionRel X U V) k) :=
    (quasiIsoAt_iff_isIso_homologyMap (sumRelToUnionRel X U V) k).mp inferInstance
  asIso (HomologicalComplex.homologyMap (sumRelToUnionRel X U V) k)

/-! ### 3. Relative Mayer–Vietoris Exactness on `Mod2RelHomology` -/

/-- `H_k(X, U ∩ V; 𝔽₂) → H_k(X, U; 𝔽₂) × H_k(X, V; 𝔽₂)`. -/
def relMVIncl {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    Mod2RelHomology X (U ∩ V) k →ₗ[ZMod 2] Mod2RelHomology X U k × Mod2RelHomology X V k :=
  LinearMap.prod (relHomologyMap (relInclPairMap Set.inter_subset_left) k)
    (relHomologyMap (relInclPairMap Set.inter_subset_right) k)

/-- `H_k(X, U; 𝔽₂) × H_k(X, V; 𝔽₂) → H_k(X, U ∪ V; 𝔽₂)`. -/
def relMVSum {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    Mod2RelHomology X U k × Mod2RelHomology X V k →ₗ[ZMod 2] Mod2RelHomology X (U ∪ V) k :=
  LinearMap.coprod (relHomologyMap (relInclPairMap Set.subset_union_left) k)
    (relHomologyMap (relInclPairMap Set.subset_union_right) k)

private def relMVProdEquiv {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    (Mod2RelHomology X U k × Mod2RelHomology X V k) ≃ₗ[ZMod 2]
      (mod2RelChainComplex X U ⊞ mod2RelChainComplex X V).homology k :=
  ((mod2RelHomologyEquivComplexHomology X U k).prodCongr
    (mod2RelHomologyEquivComplexHomology X V k)).trans
    (isoToLinearEquiv (homologyBiprodIsoProd k).symm)

private def relMVSumEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    Mod2RelHomology X (U ∪ V) k ≃ₗ[ZMod 2] (sumRelChainComplex X U V).homology k :=
  (mod2RelHomologyEquivComplexHomology X (U ∪ V) k).trans
    (isoToLinearEquiv (sumRelToUnionRelHomologyIso hU hV k).symm)

/-- Relative Mayer–Vietoris connecting homomorphism `H_{k+1}(X, U ∪ V; 𝔽₂) →ₗ H_k(X, U ∩ V; 𝔽₂)`. -/
def relMVConnecting {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    Mod2RelHomology X (U ∪ V) (k + 1) →ₗ[ZMod 2] Mod2RelHomology X (U ∩ V) k :=
  ((mod2RelHomologyEquivComplexHomology X (U ∩ V) k).symm.toLinearMap.comp
    ((relMVShortComplex_shortExact X U V).δ (k + 1) k
      (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)).hom).comp
    (relMVSumEquiv hU hV (k + 1)).toLinearMap

private lemma relMV_comm_f {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ)
    (x : Mod2RelHomology X (U ∩ V) k) :
    relMVProdEquiv U V k (relMVIncl U V k x) =
      (HomologicalComplex.homologyMap (relMVShortComplex X U V).f k).hom
        (mod2RelHomologyEquivComplexHomology X (U ∩ V) k x) := by
  apply (isoToLinearEquiv (homologyBiprodIsoProd k)).injective
  have hinv : (homologyBiprodIsoProd k).hom.hom (relMVProdEquiv U V k (relMVIncl U V k x)) =
      (mod2RelHomologyEquivComplexHomology X U k (relMVIncl U V k x).1,
        mod2RelHomologyEquivComplexHomology X V k (relMVIncl U V k x).2) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (homologyBiprodIsoProd k).inv_hom_id) _
  have h1 := congrArg (fun φ : mod2RelChainComplex X (U ∩ V) ⟶ mod2RelChainComplex X U ↦
    (HomologicalComplex.homologyMap φ k).hom (mod2RelHomologyEquivComplexHomology X (U ∩ V) k x))
    (biprod.lift_fst (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left))
      (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right)))
  have h2 := congrArg (fun φ : mod2RelChainComplex X (U ∩ V) ⟶ mod2RelChainComplex X V ↦
    (HomologicalComplex.homologyMap φ k).hom (mod2RelHomologyEquivComplexHomology X (U ∩ V) k x))
    (biprod.lift_snd (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_left))
      (mod2RelChainComplexMap (relInclPairMap Set.inter_subset_right)))
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  exact hinv.trans (Prod.ext (h1.trans (mod2RelHomologyEquivComplexHomology_natural _ k x)).symm
    (h2.trans (mod2RelHomologyEquivComplexHomology_natural _ k x)).symm)

private lemma relMV_comm_g {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (p : Mod2RelHomology X U k × Mod2RelHomology X V k) :
    relMVSumEquiv hU hV k (relMVSum U V k p) =
      (HomologicalComplex.homologyMap (relMVShortComplex X U V).g k).hom
        (relMVProdEquiv U V k p) := by
  let CU := mod2RelChainComplex X U; let CV := mod2RelChainComplex X V
  have hl : (biprod.inl : CU ⟶ CU ⊞ CV) ≫
      biprod.desc (relToSumLeft X U V) (relToSumRight X U V) ≫ sumRelToUnionRel X U V =
      mod2RelChainComplexMap (relInclPairMap Set.subset_union_left) := by
    rw [biprod.inl_desc_assoc]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
      Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ ?_
    exact (relChainMap_relInclPairMap_mk Set.subset_union_left n c).symm
  have hr : (biprod.inr : CV ⟶ CU ⊞ CV) ≫
      biprod.desc (relToSumLeft X U V) (relToSumRight X U V) ≫ sumRelToUnionRel X U V =
      mod2RelChainComplexMap (relInclPairMap Set.subset_union_right) := by
    rw [biprod.inr_desc_assoc]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
      Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ ?_
    exact (relChainMap_relInclPairMap_mk Set.subset_union_right n c).symm
  apply (isoToLinearEquiv (sumRelToUnionRelHomologyIso hU hV k)).injective
  have hinv : (sumRelToUnionRelHomologyIso hU hV k).hom.hom (relMVSumEquiv hU hV k (relMVSum U V k p)) =
      mod2RelHomologyEquivComplexHomology X (U ∪ V) k (relMVSum U V k p) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumRelToUnionRelHomologyIso hU hV k).inv_hom_id) _
  have h1 := congrArg (fun φ : CU ⟶ mod2RelChainComplex X (U ∪ V) ↦
    (HomologicalComplex.homologyMap φ k).hom (mod2RelHomologyEquivComplexHomology X U k p.1)) hl
  have h2 := congrArg (fun φ : CV ⟶ mod2RelChainComplex X (U ∪ V) ↦
    (HomologicalComplex.homologyMap φ k).hom (mod2RelHomologyEquivComplexHomology X V k p.2)) hr
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  have hR : (sumRelToUnionRelHomologyIso hU hV k).hom.hom
      ((HomologicalComplex.homologyMap (relMVShortComplex X U V).g k).hom (relMVProdEquiv U V k p)) =
      (HomologicalComplex.homologyMap (sumRelToUnionRel X U V) k).hom
        ((HomologicalComplex.homologyMap (biprod.desc (relToSumLeft X U V) (relToSumRight X U V)) k).hom
          ((HomologicalComplex.homologyMap (biprod.inl : CU ⟶ CU ⊞ CV) k).hom
              (mod2RelHomologyEquivComplexHomology X U k p.1) +
           (HomologicalComplex.homologyMap (biprod.inr : CV ⟶ CU ⊞ CV) k).hom
              (mod2RelHomologyEquivComplexHomology X V k p.2))) := by
    simp only [sumRelToUnionRelHomologyIso, asIso_hom]; rfl
  refine hinv.trans (Eq.symm (hR.trans ?_))
  rw [map_add, map_add, h1, h2, mod2RelHomologyEquivComplexHomology_natural,
    mod2RelHomologyEquivComplexHomology_natural, ← map_add]; rfl

private lemma relMV_comm_δ {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) (y : Mod2RelHomology X (U ∪ V) (k + 1)) :
    mod2RelHomologyEquivComplexHomology X (U ∩ V) k (relMVConnecting hU hV k y) =
      ((relMVShortComplex_shortExact X U V).δ (k + 1) k
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)).hom (relMVSumEquiv hU hV (k + 1) y) :=
  (mod2RelHomologyEquivComplexHomology X (U ∩ V) k).apply_symm_apply _

theorem relMV_exact_at_prod {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.range (relMVIncl U V k) = LinearMap.ker (relMVSum U V k) :=
  exact_of_linearEquiv (mod2RelHomologyEquivComplexHomology X (U ∩ V) k) (relMVProdEquiv U V k)
    (relMVSumEquiv hU hV k) (relMV_comm_f U V k) (relMV_comm_g hU hV k)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((relMVShortComplex_shortExact X U V).homology_exact₂ k))

theorem relMV_exact_at_union {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.range (relMVSum U V (k + 1)) = LinearMap.ker (relMVConnecting hU hV k) :=
  exact_of_linearEquiv (relMVProdEquiv U V (k + 1)) (relMVSumEquiv hU hV (k + 1))
    (mod2RelHomologyEquivComplexHomology X (U ∩ V) k) (relMV_comm_g hU hV (k + 1))
    (relMV_comm_δ hU hV k)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((relMVShortComplex_shortExact X U V).homology_exact₃ (k + 1) k
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)))

theorem relMV_exact_at_inter {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.range (relMVConnecting hU hV k) = LinearMap.ker (relMVIncl U V k) :=
  exact_of_linearEquiv (relMVSumEquiv hU hV (k + 1))
    (mod2RelHomologyEquivComplexHomology X (U ∩ V) k) (relMVProdEquiv U V k)
    (relMV_comm_δ hU hV k) (relMV_comm_f U V k)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((relMVShortComplex_shortExact X U V).homology_exact₁ (k + 1) k
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)))

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
