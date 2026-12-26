/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SimplicialRelCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2AbsoluteMayerVietoris

/-!
# Relative Cohomology Mayer–Vietoris and Cycle-Level Connecting Homomorphism

Establishes `absMVConnecting_spec`, `supRelCohomologyEquiv`, `relCohDeltaSup`, `relCohMVDelta`,
and `exact_relCohSup_mv`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

/-! ### 1. Cycle-Level Specification of `absMVConnecting` -/

private def chainHom {X : Type} [TopologicalSpace X] (m : ℕ) (w : Mod2RelativeHomology.Mod2Chain X m) :
    ModuleCat.of (ZMod 2) (ZMod 2) ⟶ (singularChainComplex (TopCat.of X)).X m :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (Mod2RelativeHomology.Mod2Chain X m) w)

private lemma chainHom_comp_one {X : Type} [TopologicalSpace X] {m : ℕ}
    (w : Mod2RelativeHomology.Mod2Chain X m) {B : ModuleCat.{0} (ZMod 2)}
    (f : (singularChainComplex (TopCat.of X)).X m ⟶ B) :
    (chainHom m w ≫ f).hom (1 : ZMod 2) = f.hom w := by
  change f.hom ((1 : ZMod 2) • w) = f.hom w; rw [one_smul]

private lemma mod2HomologyEquivHMod2_eq_liftCycles {X : Type} [TopologicalSpace X]
    (m : ℕ) (z : Mod2RelativeHomology.Mod2Cycles X m) :
    mod2HomologyEquivHMod2 X m (Mod2RelativeHomology.homologyMk X m z) =
      ((singularChainComplex (TopCat.of X)).liftCycles (chainHom m z.1)
        (m - 1) (by cases m <;> simp) (by
          apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
          rw [chainHom_comp_one]
          cases m with
          | zero =>
            change ((singularChainComplex (TopCat.of X)).d 0 0).hom z.1 = 0
            rw [(singularChainComplex (TopCat.of X)).shape 0 0 (by simp)]; rfl
          | succ n => exact z.2) ≫
        (singularChainComplex (TopCat.of X)).homologyπ m).hom (1 : ZMod 2) := by
  let C := singularChainComplex (TopCat.of X)
  let S := C.sc' (m + 1) m (m - 1)
  have hprev : (ComplexShape.down ℕ).prev m = m + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)
  have hnext : (ComplexShape.down ℕ).next m = m - 1 := by
    cases m with
    | zero => exact (ComplexShape.down ℕ).next_eq_self 0 (by simp)
    | succ n => exact (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)
  let xK : S.moduleCatLeftHomologyData.K :=
    ⟨z.1, by cases m with
      | zero => change (C.d 0 0).hom z.1 = 0; rw [C.shape 0 0 (by simp)]; rfl
      | succ n => exact z.2⟩
  have hπ1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_π) xK
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ1
  have hL : mod2HomologyEquivHMod2 X m (Mod2RelativeHomology.homologyMk X m z) =
      (C.homologyIsoSc' (m + 1) m (m - 1) hprev hnext).inv.hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom xK)) := by
    change (C.homologyIsoSc' (m + 1) m (m - 1) hprev hnext).inv.hom
        (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom xK)) = _
    rw [← hπ1]
  rw [hL]
  let fC : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ (C.sc m).cycles :=
    C.liftCycles (chainHom m z.1) (m - 1) hnext (by
      apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_; rw [chainHom_comp_one]
      cases m with
      | zero => change (C.d 0 0).hom z.1 = 0; rw [C.shape 0 0 (by simp)]; rfl
      | succ n => exact z.2)
  let cIso := C.isoSc' (m + 1) m (m - 1) hprev hnext
  have hcyc : fC ≫ ShortComplex.cyclesMap cIso.hom =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) S.moduleCatLeftHomologyData.K xK) ≫ S.moduleCatCyclesIso.inv := by
    rw [← cancel_mono S.iCycles, Category.assoc, ShortComplex.cyclesMap_i, Category.assoc, S.moduleCatCyclesIso_inv_iCycles]
    have h1 : fC ≫ (C.sc m).iCycles ≫ cIso.hom.τ₂ = chainHom m z.1 := by
      rw [show (C.sc m).iCycles ≫ cIso.hom.τ₂ = (C.sc m).iCycles from Category.comp_id _]
      exact HomologicalComplex.liftCycles_i C _ _ _ _
    rw [h1]; exact ModuleCat.hom_ext (LinearMap.ext_ring rfl)
  have hnatEq : ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) S.moduleCatLeftHomologyData.K xK) ≫
        S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ ShortComplex.homologyMap cIso.inv = fC ≫ (C.sc m).homologyπ := by
    rw [← Category.assoc, ← hcyc, Category.assoc, ← Category.assoc (ShortComplex.cyclesMap cIso.hom),
      ← ShortComplex.homologyπ_naturality, Category.assoc,
      ← ShortComplex.homologyMap_comp, Iso.hom_inv_id, ShortComplex.homologyMap_id, Category.comp_id]
  have h1 := congrArg (fun g : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ (C.sc m).homology ↦ g.hom (1 : ZMod 2)) hnatEq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at h1
  exact h1

private lemma mvSum_mem_cycles {M : Type} [TopologicalSpace M] {U V : Set M} {m : ℕ}
    {wU : Mod2RelativeHomology.Mod2Chain ↥U (m + 1)}
    {wV : Mod2RelativeHomology.Mod2Chain ↥V (m + 1)}
    {wUV : Mod2RelativeHomology.Mod2Chain ↥(U ∩ V : Set M) m}
    (hUbd : Mod2RelativeHomology.boundary ↥U m wU =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_left) m wUV)
    (hVbd : Mod2RelativeHomology.boundary ↥V m wV =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_right) m wUV) :
    Mod2RelativeHomology.chainMap (subsetIncl Set.subset_union_left) (m + 1) wU +
        Mod2RelativeHomology.chainMap (subsetIncl Set.subset_union_right) (m + 1) wV ∈
      Mod2RelativeHomology.Mod2Cycles ↥(U ∪ V : Set M) (m + 1) := by
  change Mod2RelativeHomology.boundary ↥(U ∪ V : Set M) m _ = 0
  rw [map_add, Mod2RelativeHomology.boundary_chainMap, Mod2RelativeHomology.boundary_chainMap,
    hUbd, hVbd, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← Mod2RelativeHomology.chainMap_comp, ← Mod2RelativeHomology.chainMap_comp]
  have hEq : (subsetIncl (T := U ∪ V) Set.subset_union_left).comp (subsetIncl Set.inter_subset_left) =
      (subsetIncl (T := U ∪ V) Set.subset_union_right).comp (subsetIncl Set.inter_subset_right) := by
    ext x; rfl
  rw [hEq, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma mvInter_mem_cycles {M : Type} [TopologicalSpace M] {U V : Set M} {m : ℕ}
    {wU : Mod2RelativeHomology.Mod2Chain ↥U (m + 1)}
    {wUV : Mod2RelativeHomology.Mod2Chain ↥(U ∩ V : Set M) m}
    (hUbd : Mod2RelativeHomology.boundary ↥U m wU =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_left) m wUV) :
    wUV ∈ Mod2RelativeHomology.Mod2Cycles ↥(U ∩ V : Set M) m := by
  cases m with
  | zero => trivial
  | succ m' =>
    change Mod2RelativeHomology.boundary ↥(U ∩ V : Set M) m' wUV = 0
    apply Mod2RelativeHomology.chainMap_injective (f := subsetIncl Set.inter_subset_left)
      (fun (a b : ↥(U ∩ V : Set M)) (h : subsetIncl Set.inter_subset_left a = subsetIncl Set.inter_subset_left b) ↦
        Subtype.ext (congrArg (Subtype.val : ↥U → M) h)) m'
    rw [map_zero, ← Mod2RelativeHomology.boundary_chainMap, ← hUbd,
      Mod2RelativeHomology.boundary_boundary]

private lemma mvLeft_comp_smallToUnion {M : Type} [TopologicalSpace M] (U V : Set M) :
    (biprod.inl : singularChainComplex (TopCat.of ↥U) ⟶
        singularChainComplex (TopCat.of ↥U) ⊞ singularChainComplex (TopCat.of ↥V)) ≫
      (mayerVietorisShortComplex (X := TopCat.of M) U V).g ≫ smallToUnion U V =
    singularChainMap (TopCat.ofHom (subsetIncl Set.subset_union_left)) := by
  rw [← Category.assoc, show _ ≫ (mayerVietorisShortComplex (X := TopCat.of M) U V).g =
      pairLeftIncl (X := TopCat.of M) U V from biprod.inl_desc _ _]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
  rw [HomologicalComplex.comp_f, ← Category.assoc]; dsimp only [pairLeftIncl, smallToUnion, singularChainMap]
  rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl

private lemma mvRight_comp_smallToUnion {M : Type} [TopologicalSpace M] (U V : Set M) :
    (biprod.inr : singularChainComplex (TopCat.of ↥V) ⟶
        singularChainComplex (TopCat.of ↥U) ⊞ singularChainComplex (TopCat.of ↥V)) ≫
      (mayerVietorisShortComplex (X := TopCat.of M) U V).g ≫ smallToUnion U V =
    singularChainMap (TopCat.ofHom (subsetIncl Set.subset_union_right)) := by
  rw [← Category.assoc, show _ ≫ (mayerVietorisShortComplex (X := TopCat.of M) U V).g =
      pairRightIncl (X := TopCat.of M) U V from biprod.inr_desc _ _]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
  rw [HomologicalComplex.comp_f, ← Category.assoc]; dsimp only [pairRightIncl, smallToUnion, singularChainMap]
  rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl

/-- Explicit chain-level specification of `absMVConnecting`: if `w_U ∈ C_{m+1}(U)` and
`w_V ∈ C_{m+1}(V)` have the same boundary `w_UV ∈ C_m(U ∩ V)`, then
`absMVConnecting hU hV m [w_U + w_V] = [w_UV]`. -/
theorem absMVConnecting_spec {M : Type} [TopologicalSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (m : ℕ)
    (wU : Mod2RelativeHomology.Mod2Chain ↥U (m + 1))
    (wV : Mod2RelativeHomology.Mod2Chain ↥V (m + 1))
    (wUV : Mod2RelativeHomology.Mod2Chain ↥(U ∩ V : Set M) m)
    (hUbd : Mod2RelativeHomology.boundary ↥U m wU =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_left) m wUV)
    (hVbd : Mod2RelativeHomology.boundary ↥V m wV =
      Mod2RelativeHomology.chainMap (subsetIncl Set.inter_subset_right) m wUV) :
    absMVConnecting hU hV m
        (Mod2RelativeHomology.homologyMk ↥(U ∪ V : Set M) (m + 1)
          ⟨_, mvSum_mem_cycles hUbd hVbd⟩) =
      Mod2RelativeHomology.homologyMk ↥(U ∩ V : Set M) m ⟨wUV, mvInter_mem_cycles hUbd⟩ := by
  let S := mayerVietorisShortComplex (X := TopCat.of M) U V
  let hSE := mayerVietorisShortComplex_shortExact (X := TopCat.of M) U V
  let CU := singularChainComplex (TopCat.of ↥U)
  let CV := singularChainComplex (TopCat.of ↥V)
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let x₁ : R ⟶ S.X₁.X m := chainHom m wUV
  let xU : R ⟶ CU.X (m + 1) := chainHom (m + 1) wU
  let xV : R ⟶ CV.X (m + 1) := chainHom (m + 1) wV
  let x₂ : R ⟶ S.X₂.X (m + 1) :=
    xU ≫ (biprod.inl : CU ⟶ CU ⊞ CV).f (m + 1) +
    xV ≫ (biprod.inr : CV ⟶ CU ⊞ CV).f (m + 1)
  let x₃ : R ⟶ S.X₃.X (m + 1) := x₂ ≫ S.g.f (m + 1)
  have hfst : (x₁ ≫ S.f.f m) ≫ (biprod.fst : CU ⊞ CV ⟶ CU).f m =
      (x₂ ≫ S.X₂.d (m + 1) m) ≫ (biprod.fst : CU ⊞ CV ⟶ CU).f m := by
    have hf1 : S.f.f m ≫ (biprod.fst : CU ⊞ CV ⟶ CU).f m =
        (singularChainMap (TopCat.ofHom (subsetIncl (X := M) Set.inter_subset_left))).f m :=
      congrArg (fun φ : S.X₁ ⟶ CU ↦ φ.f m) (biprod.lift_fst _ _)
    have hd1 : S.X₂.d (m + 1) m ≫ (biprod.fst : CU ⊞ CV ⟶ CU).f m =
        (biprod.fst : CU ⊞ CV ⟶ CU).f (m + 1) ≫ CU.d (m + 1) m :=
      ((biprod.fst : CU ⊞ CV ⟶ CU).comm (m + 1) m).symm
    rw [Category.assoc, hf1, Category.assoc, hd1]; dsimp only [x₂]
    have hinl : (biprod.inl : CU ⟶ CU ⊞ CV).f (m + 1) ≫ (biprod.fst : CU ⊞ CV ⟶ CU).f (m + 1) = 𝟙 _ :=
      congrArg (fun φ : CU ⟶ CU ↦ φ.f (m + 1)) (biprod.inl_fst (X := CU) (Y := CV))
    have hinr : (biprod.inr : CV ⟶ CU ⊞ CV).f (m + 1) ≫ (biprod.fst : CU ⊞ CV ⟶ CU).f (m + 1) = 0 :=
      congrArg (fun φ : CV ⟶ CU ↦ φ.f (m + 1)) (biprod.inr_fst (X := CU) (Y := CV))
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      ← Category.assoc _ ((biprod.fst : CU ⊞ CV ⟶ CU).f (m + 1)), hinl, Category.id_comp,
      ← Category.assoc _ ((biprod.fst : CU ⊞ CV ⟶ CU).f (m + 1)), hinr, zero_comp, comp_zero, add_zero]
    apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
    dsimp only [x₁, xU]; rw [chainHom_comp_one, chainHom_comp_one]; exact hUbd.symm
  have hsnd : (x₁ ≫ S.f.f m) ≫ (biprod.snd : CU ⊞ CV ⟶ CV).f m =
      (x₂ ≫ S.X₂.d (m + 1) m) ≫ (biprod.snd : CU ⊞ CV ⟶ CV).f m := by
    have hf2 : S.f.f m ≫ (biprod.snd : CU ⊞ CV ⟶ CV).f m =
        (singularChainMap (TopCat.ofHom (subsetIncl (X := M) Set.inter_subset_right))).f m :=
      congrArg (fun φ : S.X₁ ⟶ CV ↦ φ.f m) (biprod.lift_snd _ _)
    have hd2 : S.X₂.d (m + 1) m ≫ (biprod.snd : CU ⊞ CV ⟶ CV).f m =
        (biprod.snd : CU ⊞ CV ⟶ CV).f (m + 1) ≫ CV.d (m + 1) m :=
      ((biprod.snd : CU ⊞ CV ⟶ CV).comm (m + 1) m).symm
    rw [Category.assoc, hf2, Category.assoc, hd2]; dsimp only [x₂]
    have hinl : (biprod.inl : CU ⟶ CU ⊞ CV).f (m + 1) ≫ (biprod.snd : CU ⊞ CV ⟶ CV).f (m + 1) = 0 :=
      congrArg (fun φ : CU ⟶ CV ↦ φ.f (m + 1)) (biprod.inl_snd (X := CU) (Y := CV))
    have hinr : (biprod.inr : CV ⟶ CU ⊞ CV).f (m + 1) ≫ (biprod.snd : CU ⊞ CV ⟶ CV).f (m + 1) = 𝟙 _ :=
      congrArg (fun φ : CV ⟶ CV ↦ φ.f (m + 1)) (biprod.inr_snd (X := CU) (Y := CV))
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      ← Category.assoc _ ((biprod.snd : CU ⊞ CV ⟶ CV).f (m + 1)), hinl, zero_comp, comp_zero, zero_add,
      ← Category.assoc _ ((biprod.snd : CU ⊞ CV ⟶ CV).f (m + 1)), hinr, Category.id_comp]
    apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
    dsimp only [x₁, xV]; rw [chainHom_comp_one, chainHom_comp_one]; exact hVbd.symm
  have hx₁ : x₁ ≫ S.f.f m = x₂ ≫ S.X₂.d (m + 1) m := by
    have htot : (biprod.fst : CU ⊞ CV ⟶ CU).f m ≫ (biprod.inl : CU ⟶ CU ⊞ CV).f m +
        (biprod.snd : CU ⊞ CV ⟶ CV).f m ≫ (biprod.inr : CV ⟶ CU ⊞ CV).f m = 𝟙 (S.X₂.X m) :=
      congrArg (fun φ : CU ⊞ CV ⟶ CU ⊞ CV ↦ φ.f m) (biprod.total (X := CU) (Y := CV))
    rw [← Category.comp_id (x₁ ≫ S.f.f m), ← Category.comp_id (x₂ ≫ S.X₂.d (m + 1) m), ← htot,
      Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc,
      congrArg (fun g ↦ g ≫ (biprod.inl : CU ⟶ CU ⊞ CV).f m) hfst,
      congrArg (fun g ↦ g ≫ (biprod.inr : CV ⟶ CU ⊞ CV).f m) hsnd]
  have hx₃ : x₃ ≫ S.X₃.d (m + 1) m = 0 := by
    dsimp only [x₃]; rw [Category.assoc, S.g.comm (m + 1) m, ← Category.assoc, ← hx₁, Category.assoc]
    rw [show S.f.f m ≫ S.g.f m = 0 from HomologicalComplex.congr_hom S.zero m, comp_zero]
  have hδ := hSE.δ_eq (m + 1) m (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)
    x₃ hx₃ x₂ rfl x₁ hx₁ (m - 1) (by cases m <;> simp)
  have hδ1 := congrArg (fun g : R ⟶ S.X₁.homology m ↦ g.hom (1 : ZMod 2)) hδ
  apply (mod2HomologyEquivHMod2 ↥(U ∩ V : Set M) m).injective
  have hQI : IsIso (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap (smallToUnion U V) (m + 1)).mp
      ((quasiIso_iff (smallToUnion U V)).mp (smallToUnion_quasiIso hU hV) (m + 1))
  have hRHS := mod2HomologyEquivHMod2_eq_liftCycles m ⟨wUV, mvInter_mem_cycles hUbd⟩
  rw [hRHS]
  have hLHS : ∀ z : Mod2RelativeHomology.Mod2Homology ↥(U ∪ V : Set M) (m + 1),
      mod2HomologyEquivHMod2 ↥(U ∩ V : Set M) m (absMVConnecting hU hV m z) =
      (hSE.δ (m + 1) m (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)).hom
        ((asIso (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1))).inv.hom
          (mod2HomologyEquivHMod2 ↥(U ∪ V : Set M) (m + 1) z)) := fun z ↦ by
    dsimp only [absMVConnecting, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (mod2HomologyEquivHMod2 ↥(U ∩ V : Set M) m).apply_symm_apply _
  rw [hLHS, ← hδ1]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  have hSmall : (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1)).hom
      ((S.X₃.liftCycles x₃ m (by simp) hx₃ ≫ S.X₃.homologyπ (m + 1)).hom (1 : ZMod 2)) =
      mod2HomologyEquivHMod2 ↥(U ∪ V : Set M) (m + 1)
        (Mod2RelativeHomology.homologyMk ↥(U ∪ V : Set M) (m + 1) ⟨_, mvSum_mem_cycles hUbd hVbd⟩) := by
    rw [mod2HomologyEquivHMod2_eq_liftCycles (m + 1)]
    have hMap : S.X₃.liftCycles x₃ m (by simp) hx₃ ≫ S.X₃.homologyπ (m + 1) ≫
        HomologicalComplex.homologyMap (smallToUnion U V) (m + 1) =
      (singularChainComplex (TopCat.of ↥(U ∪ V : Set M))).liftCycles
        (x₃ ≫ (smallToUnion U V).f (m + 1)) m (by simp) (by
          rw [Category.assoc, (smallToUnion U V).comm (m + 1) m, reassoc_of% hx₃, zero_comp]) ≫
        (singularChainComplex (TopCat.of ↥(U ∪ V : Set M))).homologyπ (m + 1) := by
      rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc]; congr 1
      rw [← cancel_mono ((singularChainComplex (TopCat.of ↥(U ∪ V : Set M))).iCycles (m + 1)),
        Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
        HomologicalComplex.liftCycles_i]
    have hEqX : x₃ ≫ (smallToUnion U V).f (m + 1) =
        chainHom (m + 1)
          (Mod2RelativeHomology.chainMap (subsetIncl Set.subset_union_left) (m + 1) wU +
           Mod2RelativeHomology.chainMap (subsetIncl Set.subset_union_right) (m + 1) wV) := by
      dsimp only [x₃, x₂]
      rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc,
        show (biprod.inl : CU ⟶ CU ⊞ CV).f (m + 1) ≫ S.g.f (m + 1) ≫ (smallToUnion U V).f (m + 1) =
          (singularChainMap (TopCat.ofHom (subsetIncl Set.subset_union_left))).f (m + 1) from
          congrArg (fun φ ↦ φ.f (m + 1)) (mvLeft_comp_smallToUnion U V),
        show (biprod.inr : CV ⟶ CU ⊞ CV).f (m + 1) ≫ S.g.f (m + 1) ≫ (smallToUnion U V).f (m + 1) =
          (singularChainMap (TopCat.ofHom (subsetIncl Set.subset_union_right))).f (m + 1) from
          congrArg (fun φ ↦ φ.f (m + 1)) (mvRight_comp_smallToUnion U V)]
      apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
      simp only [ModuleCat.hom_add, LinearMap.add_apply]; dsimp only [xU, xV]
      rw [chainHom_comp_one, chainHom_comp_one]
      change _ = (1 : ZMod 2) • (Mod2RelativeHomology.chainMap (subsetIncl Set.subset_union_left) (m + 1) wU +
        Mod2RelativeHomology.chainMap (subsetIncl Set.subset_union_right) (m + 1) wV)
      rw [one_smul]; rfl
    have hM1 := congrArg (fun g : R ⟶ _ ↦ g.hom (1 : ZMod 2)) hMap
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hM1 ⊢
    rw [hM1]; congr 1
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (by
      rw [← cancel_mono ((singularChainComplex (TopCat.of ↥(U ∪ V : Set M))).iCycles (m + 1)),
        HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]; exact hEqX)) 1
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1))).mp inferInstance
  have hInv : ∀ y, (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1)).hom
      ((asIso (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1))).inv.hom y) = y := fun y ↦
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (asIso (HomologicalComplex.homologyMap (smallToUnion U V) (m + 1))).inv_hom_id) y
  exact (hInv _).trans hSmall.symm

/-! ### 2. Subcomplex Join Equivalence `supRelCohomologyEquiv` -/

/-- For open `A, B : Set X`, `H^k(X, A ∪ B; 𝔽₂) ≃ₗ RelCohomology (topSSet X) (S_A ⊔ S_B) k`. -/
def supRelCohomologyEquiv {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (k : ℕ) :
    topRelCohomology X (A ∪ B) k ≃ₗ[ZMod 2]
      Mod2CapProduct.RelCohomology (topSSet X)
        (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k := by
  have h1 : (∀ m (σ : (topSSet X).obj m), σ ∈ (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B).obj m →
      σ ∈ (subspaceSubcomplex X (A ∪ B)).obj m) := fun _ _ hσ ↦
    hσ.elim (fun h ↦ h.trans Set.subset_union_left) (fun h ↦ h.trans Set.subset_union_right)
  refine LinearEquiv.ofBijective (relCohMapSSet (𝟙 (topSSet X)) h1 k)
    (relCohMapSSet_bijective_of_homology_bijective (𝟙 (topSSet X)) h1 (fun m ↦ by
      have hid : Mod2CapProduct.homologyMap (𝟙 (topSSet X)) m = LinearMap.id :=
        LinearMap.ext fun z ↦ Quotient.inductionOn' z fun z ↦
          congrArg (Mod2CapProduct.homologyMk (topSSet X) m) (Subtype.ext (ssetChainMap_id (topSSet X) m z.1))
      rw [hid]; exact Function.bijective_id) (fun m ↦ ?_) k)
  let eSmall : ((subspaceSubcomplex X A ⊔ subspaceSubcomplex X B : (topSSet X).Subcomplex) : SSet.{0}) ≅
      smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) A B) :=
    { hom := { app := fun _ ↦ TypeCat.ofHom fun σ ↦ ⟨σ.1, σ.2.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)⟩,
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun _ ↦ TypeCat.ofHom fun σ ↦ ⟨σ.1, by rcases σ.2 with ⟨b, hb⟩; cases b; exact Or.inr hb; exact Or.inl hb⟩,
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  have hComm : SSet.homologyMap (subRestrictHom (𝟙 (topSSet X)) h1) (ModuleCat.of (ZMod 2) (ZMod 2)) m =
      SSet.homologyMap eSmall.hom (ModuleCat.of (ZMod 2) (ZMod 2)) m ≫
        HomologicalComplex.homologyMap (smallToUnion A B) m ≫
        SSet.homologyMap (subspaceSSetIso X (A ∪ B)).hom (ModuleCat.of (ZMod 2) (ZMod 2)) m := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    refine congrArg (fun φ ↦ HomologicalComplex.homologyMap φ m) (HomologicalComplex.hom_ext _ _ fun n ↦
      SSet.chainComplex_hom_ext fun σ ↦ ?_)
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc]
    dsimp only [smallToUnion]
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
    congr 1
  have : IsIso (HomologicalComplex.homologyMap (smallToUnion A B) m) :=
    (quasiIsoAt_iff_isIso_homologyMap (smallToUnion A B) m).mp
      ((quasiIso_iff (smallToUnion A B)).mp (smallToUnion_quasiIso hA hB) m)
  let F := (SSet.chainComplexFunctor (ModuleCat (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) (ComplexShape.down ℕ) m
  have : IsIso (SSet.homologyMap eSmall.hom (ModuleCat.of (ZMod 2) (ZMod 2)) m) := (F.mapIso eSmall).isIso_hom
  have : IsIso (SSet.homologyMap (subspaceSSetIso X (A ∪ B)).hom (ModuleCat.of (ZMod 2) (ZMod 2)) m) :=
    (F.mapIso (subspaceSSetIso X (A ∪ B))).isIso_hom
  exact ssetHomology_bijective_of_isIso _ m (by rw [hComm]; exact IsIso.comp_isIso)

/-! ### 3. Explicit Cochain Connecting Homomorphism and Relative MV Exactness -/

section CochainMV

open Classical

/-- Indicator split of a cochain on `topSSet X`: zero on `A`, unchanged outside `A`. -/
def cochainSplitA {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (α : Mod2CapProduct.Mod2Cochain (topSSet X) m) : Mod2CapProduct.Mod2Cochain (topSSet X) m :=
  fun σ ↦ if σ ∈ (subspaceSubcomplex X A).obj (op ⦋m⦌) then 0 else α σ

/-- Complementary indicator split: unchanged on `A`, zero outside `A`. -/
def cochainSplitB {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (α : Mod2CapProduct.Mod2Cochain (topSSet X) m) : Mod2CapProduct.Mod2Cochain (topSSet X) m :=
  fun σ ↦ if σ ∈ (subspaceSubcomplex X A).obj (op ⦋m⦌) then α σ else 0

lemma cochainSplit_add {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (α : Mod2CapProduct.Mod2Cochain (topSSet X) m) : cochainSplitA A m α + cochainSplitB A m α = α :=
  funext fun σ ↦ by change (if _ then 0 else α σ) + (if _ then α σ else 0) = α σ; split_ifs <;> simp

lemma cochainSplitA_mem {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (α : Mod2CapProduct.Mod2Cochain (topSSet X) m) :
    cochainSplitA A m α ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) m :=
  funext fun ⟨_, hσ⟩ ↦ if_pos hσ

lemma cochainSplitB_mem {X : Type} [TopologicalSpace X] {A B : Set X} {m : ℕ}
    {α : Mod2CapProduct.Mod2Cochain (topSSet X) m}
    (hα : α ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X (A ∩ B)) m) :
    cochainSplitB A m α ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X B) m :=
  funext fun ⟨σ, hσB⟩ ↦ by
    change (if σ ∈ (subspaceSubcomplex X A).obj (op ⦋m⦌) then α σ else 0) = 0
    split_ifs with hσA; exact congrFun hα ⟨σ, Set.subset_inter hσA hσB⟩; rfl

lemma coboundary_cochainSplitA_eq_splitB {X : Type} [TopologicalSpace X] (A : Set X) {m : ℕ}
    {α : Mod2CapProduct.Mod2Cochain (topSSet X) m} (hα : α ∈ Mod2CapProduct.cocycles (topSSet X) m) :
    Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m α) =
      Mod2CapProduct.coboundary (topSSet X) m (cochainSplitB A m α) := by
  have h0 : Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m α) +
      Mod2CapProduct.coboundary (topSSet X) m (cochainSplitB A m α) = 0 := by
    rw [← map_add, cochainSplit_add]; exact hα
  funext σ; exact zmod2_eq_of_add_eq_zero (congrFun h0 σ)

/-- Explicit cochain-level Mayer–Vietoris connecting homomorphism
`H^k(X, A ∩ B; 𝔽₂) →ₗ RelCohomology (topSSet X) (S_A ⊔ S_B) (k + 1)` sending `[α] ↦ [δ α_A]`. -/
def relCohDeltaSup {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    topRelCohomology X (A ∩ B) k →ₗ[ZMod 2]
      Mod2CapProduct.RelCohomology (topSSet X)
        (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) :=
  have hd_mem : ∀ α : Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X (A ∩ B)) k,
      Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α.1) ∈
        Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) :=
    fun α ↦ ⟨(relCochains_sup_eq _ _ (k + 1)).symm ▸
      ⟨Mod2CapProduct.coboundary_mem_relCochains _ _ (cochainSplitA_mem A k α.1),
       (coboundary_cochainSplitA_eq_splitB A α.2.2) ▸
         Mod2CapProduct.coboundary_mem_relCochains _ _ (cochainSplitB_mem α.2.1)⟩,
      Mod2CapProduct.coboundary_coboundary _ k _⟩
  Submodule.liftQ (Mod2CapProduct.relCoboundaries (topSSet X) (subspaceSubcomplex X (A ∩ B)) k)
    { toFun := fun α ↦ Mod2CapProduct.relCohomologyMk _ _ (k + 1) ⟨_, hd_mem α⟩
      map_add' := fun α₁ α₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k (α₁.1 + α₂.1)) =
          Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α₁.1) +
          Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α₂.1)
        rw [← map_add]; congr 1; funext σ
        change (if _ then 0 else α₁.1 σ + α₂.1 σ) = (if _ then 0 else α₁.1 σ) + (if _ then 0 else α₂.1 σ)
        split_ifs <;> simp
      map_smul' := fun r α ↦ by
        rw [← map_smul]; congr 1; apply Subtype.ext
        change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k (r • α.1)) =
          r • Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α.1)
        rw [← map_smul]; congr 1; funext σ
        change (if _ then 0 else r * α.1 σ) = r * (if _ then 0 else α.1 σ); split_ifs <;> simp }
    (by
      cases k with
      | zero => simp [Mod2CapProduct.relCoboundaries]
      | succ m =>
        rintro _ ⟨γ, rfl⟩
        have hdiff : cochainSplitA A (m + 1) (Mod2CapProduct.coboundary (topSSet X) m γ.1) +
            Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m γ.1) ∈
            Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (m + 1) := by
          rw [relCochains_sup_eq]
          refine ⟨Submodule.add_mem _ (cochainSplitA_mem A _ _)
            (Mod2CapProduct.coboundary_mem_relCochains _ _ (cochainSplitA_mem A _ _)), ?_⟩
          have hEqB : cochainSplitA A (m + 1) (Mod2CapProduct.coboundary (topSSet X) m γ.1) +
              Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m γ.1) =
              cochainSplitB A (m + 1) (Mod2CapProduct.coboundary (topSSet X) m γ.1) +
              Mod2CapProduct.coboundary (topSSet X) m (cochainSplitB A m γ.1) := funext fun σ ↦ by
            have h1 := congrFun (cochainSplit_add A (m + 1) (Mod2CapProduct.coboundary (topSSet X) m γ.1)) σ
            have h2 := congrFun (congrArg (Mod2CapProduct.coboundary (topSSet X) m) (cochainSplit_add A m γ.1)) σ
            rw [map_add, Pi.add_apply] at h2
            exact zmod2_add_eq_add_swap (h1.trans h2.symm)
          rw [hEqB]
          exact Submodule.add_mem _ (cochainSplitB_mem (Mod2CapProduct.coboundary_mem_relCochains _ _ γ.2))
            (Mod2CapProduct.coboundary_mem_relCochains _ _ (cochainSplitB_mem γ.2))
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
        change Mod2CapProduct.coboundary (topSSet X) (m + 1)
            (cochainSplitA A (m + 1) (Mod2CapProduct.coboundary (topSSet X) m γ.1) +
             Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m γ.1)) =
          Mod2CapProduct.coboundary (topSSet X) (m + 1)
            (cochainSplitA A (m + 1) (Mod2CapProduct.coboundary (topSSet X) m γ.1))
        rw [map_add, Mod2CapProduct.coboundary_coboundary, add_zero])

/-- Relative cohomological Mayer–Vietoris connecting homomorphism
`H^k(X, A ∩ B; 𝔽₂) →ₗ H^{k+1}(X, A ∪ B; 𝔽₂)`. -/
def relCohMVDelta {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (k : ℕ) :
    topRelCohomology X (A ∩ B) k →ₗ[ZMod 2] topRelCohomology X (A ∪ B) (k + 1) :=
  (supRelCohomologyEquiv hA hB (k + 1)).symm.toLinearMap.comp (relCohDeltaSup A B k)

/-- Inclusion map in the `S_A ⊔ S_B` relative cohomology MV sequence. -/
def relCohSupIncl {X : Type} [TopologicalSpace X] (A B : Set X) (m : ℕ) :
    Mod2CapProduct.RelCohomology (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) m →ₗ[ZMod 2]
      topRelCohomology X A m × topRelCohomology X B m :=
  LinearMap.prod
    (relCohMapSSet (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X A)
      (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (fun _ _ h ↦ Or.inl h) m)
    (relCohMapSSet (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X B)
      (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (fun _ _ h ↦ Or.inr h) m)

/-- Sum map in the `S_A ⊔ S_B` relative cohomology MV sequence. -/
def relCohSupSum {X : Type} [TopologicalSpace X] (A B : Set X) (m : ℕ) :
    topRelCohomology X A m × topRelCohomology X B m →ₗ[ZMod 2] topRelCohomology X (A ∩ B) m :=
  LinearMap.coprod (topRelCohomologyMap (ContinuousMap.id X) (fun _ h ↦ h.1) m)
    (topRelCohomologyMap (ContinuousMap.id X) (fun _ h ↦ h.2) m)

/-- Exactness of the relative cohomology Mayer–Vietoris sequence on `S_A ⊔ S_B`. -/
lemma exact_relCohSup_mv {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    LinearMap.ker (relCohSupSum A B k) = LinearMap.range (relCohSupIncl A B k) ∧
      LinearMap.ker (relCohDeltaSup A B k) = LinearMap.range (relCohSupSum A B k) ∧
      LinearMap.ker (relCohSupIncl A B (k + 1)) = LinearMap.range (relCohDeltaSup A B k) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y⟩; refine Quotient.inductionOn' x fun α ↦ Quotient.inductionOn' y fun β ↦ ?_
    simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro h0; change Mod2CapProduct.relCohomologyMk _ _ k ⟨α.1 + β.1, _⟩ = 0 at h0
      cases k with
      | zero =>
        have hEq : α.1 = β.1 := funext fun σ ↦
          zmod2_eq_of_add_eq_zero (congrFun (congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0)) σ)
        refine ⟨Mod2CapProduct.relCohomologyMk _ _ 0 ⟨α.1, (relCochains_sup_eq _ _ 0).symm ▸
          ⟨α.2.1, hEq ▸ β.2.1⟩, α.2.2⟩, Prod.ext rfl (congrArg (Mod2CapProduct.relCohomologyMk _ _ 0) (Subtype.ext hEq))⟩
      | succ m =>
        rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨γ, hγ⟩
        have hγ' : Mod2CapProduct.coboundary (topSSet X) m γ.1 = α.1 + β.1 := congrArg Subtype.val hγ
        let ω := α.1 + Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m γ.1)
        have hωEq : ω = β.1 + Mod2CapProduct.coboundary (topSSet X) m (cochainSplitB A m γ.1) :=
          funext fun σ ↦ by
            have h1 := congrFun hγ' σ; rw [← cochainSplit_add A m γ.1, map_add, Pi.add_apply] at h1
            exact zmod2_add_eq_add_swap h1.symm
        have hωSup : ω ∈ Mod2CapProduct.relCochains (topSSet X)
            (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (m + 1) :=
          (relCochains_sup_eq _ _ (m + 1)).symm ▸
            ⟨Submodule.add_mem _ α.2.1 (Mod2CapProduct.coboundary_mem_relCochains _ _ (cochainSplitA_mem A m γ.1)),
             hωEq ▸ Submodule.add_mem _ β.2.1 (Mod2CapProduct.coboundary_mem_relCochains _ _ (cochainSplitB_mem γ.2))⟩
        have hωCoc : ω ∈ Mod2CapProduct.cocycles (topSSet X) (m + 1) := by
          change Mod2CapProduct.coboundary (topSSet X) (m + 1) ω = 0
          rw [map_add, show Mod2CapProduct.coboundary (topSSet X) (m + 1) α.1 = 0 from α.2.2,
            Mod2CapProduct.coboundary_coboundary, add_zero]
        refine ⟨Mod2CapProduct.relCohomologyMk _ _ (m + 1) ⟨ω, hωSup, hωCoc⟩, Prod.ext ?_ ?_⟩
        · change Mod2CapProduct.relCohomologyMk _ _ (m + 1) ⟨ω, _⟩ = Mod2CapProduct.relCohomologyMk _ _ (m + 1) α
          rw [← sub_eq_zero, ← map_sub]
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, cochainSplitA_mem A m γ.1⟩, Subtype.ext (funext fun σ ↦ ?_)⟩
          change Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m γ.1) σ =
            (α.1 σ + Mod2CapProduct.coboundary (topSSet X) m (cochainSplitA A m γ.1) σ) - α.1 σ
          rw [Mod2CapProduct.zmod2_sub_eq_add, add_comm (α.1 σ), add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]
        · change Mod2CapProduct.relCohomologyMk _ _ (m + 1) ⟨ω, _⟩ = Mod2CapProduct.relCohomologyMk _ _ (m + 1) β
          rw [← sub_eq_zero, ← map_sub]
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, cochainSplitB_mem γ.2⟩, Subtype.ext (funext fun σ ↦ ?_)⟩
          change Mod2CapProduct.coboundary (topSSet X) m (cochainSplitB A m γ.1) σ = ω σ - β.1 σ
          rw [hωEq, Pi.add_apply, Mod2CapProduct.zmod2_sub_eq_add, add_comm (β.1 σ), add_assoc,
            Mod2CapProduct.zmod2_add_self, add_zero]
    · rintro ⟨w, hw⟩; refine Quotient.inductionOn' w (fun ω hω ↦ ?_) hw; rw [← hω]
      change Mod2CapProduct.relCohomologyMk _ _ k _ = 0
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      convert Submodule.zero_mem (Mod2CapProduct.relCoboundaries (topSSet X) (subspaceSubcomplex X (A ∩ B)) k)
      exact Subtype.ext (funext fun σ ↦ Mod2CapProduct.zmod2_add_self _)
  · ext x; refine Quotient.inductionOn' x fun α ↦ ?_; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0; rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨γ, hγ⟩
      have hγ' : Mod2CapProduct.coboundary (topSSet X) k γ.1 =
          Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α.1) := congrArg Subtype.val hγ
      have hγr : γ.1 ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) k ⊓
          Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X B) k :=
        (relCochains_sup_eq _ _ k) ▸ γ.2
      have h1 : cochainSplitA A k α.1 + γ.1 ∈ Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X A) k :=
        ⟨Submodule.add_mem _ (cochainSplitA_mem A k α.1) hγr.1, by
          change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α.1 + γ.1) = 0
          rw [map_add, hγ']; funext σ; exact Mod2CapProduct.zmod2_add_self _⟩
      have h2 : cochainSplitB A k α.1 + γ.1 ∈ Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X B) k :=
        ⟨Submodule.add_mem _ (cochainSplitB_mem α.2.1) hγr.2, by
          change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitB A k α.1 + γ.1) = 0
          rw [map_add, hγ', coboundary_cochainSplitA_eq_splitB A α.2.2]
          funext σ; exact Mod2CapProduct.zmod2_add_self _⟩
      refine ⟨(Mod2CapProduct.relCohomologyMk _ _ k ⟨_, h1⟩, Mod2CapProduct.relCohomologyMk _ _ k ⟨_, h2⟩), ?_⟩
      change Mod2CapProduct.relCohomologyMk _ _ k _ = Mod2CapProduct.relCohomologyMk _ _ k α
      congr 1; apply Subtype.ext; funext σ
      change (cochainSplitA A k α.1 σ + γ.1 σ) + (cochainSplitB A k α.1 σ + γ.1 σ) = α.1 σ
      have hs := congrFun (cochainSplit_add A k α.1) σ
      calc (cochainSplitA A k α.1 σ + γ.1 σ) + (cochainSplitB A k α.1 σ + γ.1 σ)
          = (cochainSplitA A k α.1 σ + cochainSplitB A k α.1 σ) + (γ.1 σ + γ.1 σ) := by ring
        _ = α.1 σ := by rw [Mod2CapProduct.zmod2_add_self, add_zero]; exact hs
    · rintro ⟨⟨x₁, x₂⟩, hx⟩
      refine Quotient.inductionOn' x₁ (fun β₁ h ↦ Quotient.inductionOn' x₂ (fun β₂ h' ↦ ?_) h) hx
      rw [← h']
      have hdiff : cochainSplitA A k (β₁.1 + β₂.1) + β₁.1 ∈
          Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k := by
        rw [relCochains_sup_eq]
        refine ⟨Submodule.add_mem _ (cochainSplitA_mem A k _) β₁.2.1, funext fun ⟨σ, hσB⟩ ↦ ?_⟩
        change (if σ ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then 0 else β₁.1 σ + β₂.1 σ) + β₁.1 σ = 0
        split_ifs with hσA
        · rw [zero_add]; exact congrFun β₁.2.1 ⟨σ, hσA⟩
        · rw [show β₂.1 σ = 0 from congrFun β₂.2.1 ⟨σ, hσB⟩, add_zero, Mod2CapProduct.zmod2_add_self]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
      change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k (β₁.1 + β₂.1) + β₁.1) =
        Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k (β₁.1 + β₂.1))
      rw [map_add, show Mod2CapProduct.coboundary (topSSet X) k β₁.1 = 0 from β₁.2.2, add_zero]
  · ext w; refine Quotient.inductionOn' w fun ω ↦ ?_; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst h0) with ⟨α, hα⟩
      rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd h0) with ⟨β, hβ⟩
      have hα' : Mod2CapProduct.coboundary (topSSet X) k α.1 = ω.1 := congrArg Subtype.val hα
      have hβ' : Mod2CapProduct.coboundary (topSSet X) k β.1 = ω.1 := congrArg Subtype.val hβ
      have hc : α.1 + β.1 ∈ Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X (A ∩ B)) k :=
        ⟨funext fun ⟨σ, hσ⟩ ↦ by
            change α.1 σ + β.1 σ = 0
            rw [show α.1 σ = 0 from congrFun α.2 ⟨σ, hσ.trans Set.inter_subset_left⟩,
              show β.1 σ = 0 from congrFun β.2 ⟨σ, hσ.trans Set.inter_subset_right⟩, add_zero],
         by change Mod2CapProduct.coboundary (topSSet X) k (α.1 + β.1) = 0
            rw [map_add, hα', hβ']; funext σ; exact Mod2CapProduct.zmod2_add_self _⟩
      refine ⟨Mod2CapProduct.relCohomologyMk _ _ k ⟨α.1 + β.1, hc⟩, ?_⟩
      change Mod2CapProduct.relCohomologyMk _ _ (k + 1) _ = Mod2CapProduct.relCohomologyMk _ _ (k + 1) ω
      rw [← sub_eq_zero, ← map_sub]
      have hdiff : cochainSplitA A k (α.1 + β.1) + α.1 ∈
          Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k := by
        rw [relCochains_sup_eq]
        refine ⟨Submodule.add_mem _ (cochainSplitA_mem A k _) α.2, funext fun ⟨σ, hσB⟩ ↦ ?_⟩
        change (if σ ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then 0 else α.1 σ + β.1 σ) + α.1 σ = 0
        split_ifs with hσA
        · rw [zero_add]; exact congrFun α.2 ⟨σ, hσA⟩
        · rw [show β.1 σ = 0 from congrFun β.2 ⟨σ, hσB⟩, add_zero, Mod2CapProduct.zmod2_add_self]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext (funext fun σ ↦ ?_)⟩
      change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k (α.1 + β.1) + α.1) σ =
        Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k (α.1 + β.1)) σ - ω.1 σ
      rw [map_add, Pi.add_apply, hα', Mod2CapProduct.zmod2_sub_eq_add]
    · rintro ⟨x, hx⟩; refine Quotient.inductionOn' x (fun α hα ↦ ?_) hx; rw [← hα]
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, cochainSplitA_mem A k α.1⟩, rfl⟩)
        ((Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, cochainSplitB_mem α.2.1⟩,
          Subtype.ext (coboundary_cochainSplitA_eq_splitB A α.2.2).symm⟩)

end CochainMV

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
