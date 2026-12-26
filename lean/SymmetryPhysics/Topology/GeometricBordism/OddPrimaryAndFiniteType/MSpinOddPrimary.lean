/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.MSpinModPCohomology
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPWhitehead

/-!
# Zero Odd-Primary Torsion in `π_{k+5}((ℍℙ^n)_+ ∧ MSpin_k)`

Combines the odd-primary cohomology of `MSpin_k` and `ℍℙ^n`, the product mod-`p` Serre spectral
sequence, and the three-step Whitehead killing theorem (`no_p_torsion_of_mspin_modP_profile`) to
prove that `π_{k+5}((ℍℙ^n)_+ ∧ MSpin_k)` (`k ≥ 8`, `n : ℕ`) is finite of order coprime to every
odd prime `p` and therefore has zero odd torsion:

1. **Product relative cohomology via Serre `E_2` (`prod_modP_rel_vanish_of_e2`,
   `prod_modP_rel_finrank_le_one`):** splits `H^m(X × Y; 𝔽_p)` along `x ↦ (x, y₀)` and bounds
   `H^m(X × Y, X × {y₀}; 𝔽_p)` by the positive-fiber `E_2` column of `prodTrivialFibration`.
2. **Mod-`p` cohomology and Thom classifying map of `(ℍℙ^n)_+ ∧ MSpin_k`
   (`hpSmashMSpin_modP_vanish`, `hpSmashMSpin_modP_finrank_k_le_one`, `hpSmashMSpinIntThomClass`,
   `hpSmashMSpinClassifyingMap`, `hpSmashMSpinClassifyingMap_modP_bijective`).**
3. **Zero odd torsion (`hpSmashMSpin_connected_lt`, `hpSmashMSpin_no_p_torsion_level_kanPi`,
   `hpSmashMSpin_no_odd_torsion_level`):** applies `no_p_torsion_of_mspin_modP_profile` at every
   odd prime `p` and transfers along `singPiAddEquiv` to `PointedHomotopyGroup (k + 5)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open FiberBundle Topology Metric Set Function
open scoped BigOperators TensorProduct Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.BSpinManifoldAndThom SymmetryPhysics.Topology.GeometricBordism.Generators
  SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
  SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
  SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct SymmetryPhysics.Topology.GeometricBordism.ModPKZ
  SymmetryPhysics.Topology.GeometricBordism.ModPSerre SymmetryPhysics.Topology.GeometricBordism.ModPWhitehead
  SymmetryPhysics.Topology.GeometricBordism.MSpinFiniteType SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
  SymmetryPhysics.Topology.GeometricBordism.PoincareDuality SymmetryPhysics.Topology.GeometricBordism.QuatProj
  SymmetryPhysics.Topology.GeometricBordism.RationalTopology SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
  SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre SymmetryPhysics.Topology.GeometricBordism.SingKan
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.Tangential
  SymmetryPhysics.Topology.GeometricBordism.Theta SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Product Relative Cohomology via the Mod-`p` Serre Spectral Sequence -/

section ProductRelModP

private def topSSetProdIsoModP (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    topSSet (X × Y) ≅ topSSet X ⊗ topSSet Y where
  hom :=
    { app := fun k => TypeCat.ofHom fun s =>
        (((TopCat.of X).toSSetObjEquiv k).symm (ContinuousMap.fst.comp ((TopCat.of (X × Y)).toSSetObjEquiv k s)),
         ((TopCat.of Y).toSSetObjEquiv k).symm (ContinuousMap.snd.comp ((TopCat.of (X × Y)).toSSetObjEquiv k s)))
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext; intro _
        exact Prod.ext
          (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))
          (((TopCat.of Y).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)) }
  inv :=
    { app := fun k => TypeCat.ofHom fun p => ((TopCat.of (X × Y)).toSSetObjEquiv k).symm
        (((TopCat.of X).toSSetObjEquiv k p.1).prodMk ((TopCat.of Y).toSSetObjEquiv k p.2))
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext; intro ⟨_, _⟩
        exact ((TopCat.of (X × Y)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => Prod.ext rfl rfl) }
  hom_inv_id := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro _
    exact ((TopCat.of (X × Y)).toSSetObjEquiv k).injective (ContinuousMap.ext fun _ => Prod.ext rfl rfl)
  inv_hom_id := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro _
    exact Prod.ext (((TopCat.of X).toSSetObjEquiv k).injective (ContinuousMap.ext fun _ => rfl))
      (((TopCat.of Y).toSSetObjEquiv k).injective (ContinuousMap.ext fun _ => rfl))

private lemma prod_modP_relToAbs_injective (p : ℕ) [Fact (Nat.Prime p)]
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) (m : ℕ) :
    Function.Injective (modPRelToAbs p (topSSet (X × Y))
      (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) m) := by
  let A := subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))
  let r : C(X × Y, X × Y) := ⟨fun q => (q.1, y₀), continuous_fst.prodMk continuous_const⟩
  let rA : topSSet (X × Y) ⟶ (A : SSet.{0}) :=
    { app := fun k => TypeCat.ofHom fun s => ⟨(topSSetMap r).app k s, by rintro _ ⟨t, rfl⟩; exact ⟨trivial, rfl⟩⟩
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
        exact ((TopCat.of (X × Y)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl) }
  have hsec : ∀ (n : ℕ) (z : ModPCohomology p (A : SSet.{0}) n),
      modPCohomologyMap p A.ι n (modPCohomologyMap p rA n z) = z := fun n z =>
    Quotient.inductionOn' z fun α => congrArg (modPCohomologyMk p _ n) (Subtype.ext (funext fun s =>
      congrArg α.1 (Subtype.ext (((TopCat.of (X × Y)).toSSetObjEquiv _).injective (ContinuousMap.ext fun t =>
        Prod.ext rfl (Set.mem_singleton_iff.mp (s.2 ⟨t, rfl⟩).2).symm)))))
  rw [injective_iff_map_eq_zero]; intro u hu
  cases m with
  | zero =>
    refine Quotient.inductionOn' u (fun α hα => ?_) hu
    have hmem : (⟨α.1, α.2.2⟩ : modPCocycles p (topSSet (X × Y)) 0) ∈ modPCoboundaries p (topSSet (X × Y)) 0 :=
      (Submodule.Quotient.mk_eq_zero _).mp hα
    rw [modPCoboundaries, Submodule.mem_bot] at hmem
    have hval : α.1 = 0 := congrArg Subtype.val hmem
    exact congrArg (modPRelCohomologyMk p _ _ 0) (Subtype.ext hval)
  | succ n =>
    rcases ((modPPairLES_exact_rel p _ A n).symm ▸ hu : u ∈ LinearMap.range (modPCoboundaryConnect p _ A n)) with ⟨v, rfl⟩
    rw [← hsec n v]
    exact LinearMap.mem_ker.mp ((modPPairLES_exact_sub p _ A n).symm ▸ ⟨modPCohomologyMap p rA n v, rfl⟩)

private lemma prod_modP_rel_eq_zero_of_mem_fst_range (p : ℕ) [Fact (Nat.Prime p)]
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) (m : ℕ)
    (u : ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m)
    (hmem : modPRelToAbs p (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) m u ∈
      LinearMap.range (modPTopCohomologyMap p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) m)) :
    u = 0 := by
  let A := subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))
  let i₀ : C(X, X × Y) := ⟨fun x => (x, y₀), continuous_id.prodMk continuous_const⟩
  obtain ⟨w, hw⟩ := hmem
  have hi₀_u : modPTopCohomologyMap p i₀ m (modPRelToAbs p _ A m u) = 0 :=
    Quotient.inductionOn' u fun α => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun s =>
      (modPRelCochains_mem_iff p _ A α.1).mp α.2.1 ((topSSetMap i₀).app (op ⦋m⦌) s)
        (by rintro _ ⟨_, rfl⟩; exact ⟨trivial, rfl⟩)))
  have hw0 : w = 0 := by
    have hcomp : modPTopCohomologyMap p i₀ m (modPTopCohomologyMap p ⟨Prod.fst, continuous_fst⟩ m w) = w :=
      Quotient.inductionOn' w fun β => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun _ =>
        congrArg β.1 (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
    rw [← hcomp, hw, hi₀_u]
  apply prod_modP_relToAbs_injective p X Y y₀ m; rw [← hw, hw0, map_zero, map_zero]

private lemma modPTrivRel_symm_cast_omega' (p : ℕ) [Fact (Nat.Prime p)]
    {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F) {r : ℕ} (b : B _⦋r⦌) :
    (modPTrivRelCohomologyEquiv p T b (0 + r)).symm
      (modPNormRelCohomologyCast p _ _ (Nat.add_comm r 0) (modPNormRelCohomologyMap p (A₁ := pullbackBoundary pMap b) (A₂ := SSet.boundary r)
        (simplexPullbackProj pMap b) (fun _ _ h => h) r (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩))) =
      modPNormRelCohomologyCast p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (Nat.add_comm r 0)
        (modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F) (A₂ := SSet.boundary r) (fst Δ[r] F) (fun _ _ h => h) r
          (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩)) := by
  apply (modPTrivRelCohomologyEquiv p T b (0 + r)).injective; rw [LinearEquiv.apply_symm_apply]
  have hnat : ∀ {a c : ℕ} (h : a = c) (x : ModPNormRelCohomology p Δ[r] (SSet.boundary r) a),
      modPNormRelCohomologyCast p _ _ h (modPNormRelCohomologyMap p (A₁ := pullbackBoundary pMap b) (A₂ := SSet.boundary r) (simplexPullbackProj pMap b) (fun _ _ h => h) a x) =
        modPTrivRelCohomologyEquiv p T b c (modPNormRelCohomologyCast p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) h
          (modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F) (A₂ := SSet.boundary r) (fst Δ[r] F) (fun _ _ h => h) a x)) := by
    rintro _ _ rfl x; refine Quotient.inductionOn' x fun c =>
      congrArg (modPNormRelCohomologyMk p _ _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
    change c.1.1.1 ((simplexPullbackProj pMap b).app _ σ) = c.1.1.1 (((T.triv b).hom ≫ fst Δ[r] F).app _ σ); rw [T.triv_fst b]
  exact hnat (Nat.add_comm r 0) _

private lemma modPE1BaseMap_bijective_of_st (p : ℕ) [Fact (Nat.Prime p)]
    {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F) (f₀ : F _⦋0⦌)
    (hF0 : ∀ u : ModPCohomology p F 0, u = modPEvalAtBasepoint p f₀ u • modPCohomologyOne p F) (r : ℕ) :
    Function.Bijective (modPE1BaseMap p pMap r) := by
  let Φ : (modPSerreDGA p pMap).E 1 r 0 ≃ₗ[ZMod p] (B.nonDegenerate r → ZMod p) :=
    (modPE1FunEquiv p T r 0).trans (LinearEquiv.piCongrRight fun _ => h0EvalEquiv p f₀ hF0)
  suffices hcomp : ⇑Φ ∘ ⇑(modPE1BaseMap p pMap r) = ⇑(modPNormCochainND p B r) by
    exact (Function.Bijective.of_comp_iff' Φ.bijective _).mp (hcomp ▸ (modPNormCochainND p B r).bijective)
  funext α; funext b
  change h0EvalEquiv p f₀ hF0 ((modPCrossOmegaEquiv p r 0 F).symm ((modPTrivRelCohomologyEquiv p T b.1 (0 + r)).symm
    (modPNormRelCohomologyCast p _ _ (Nat.add_comm r 0) (modPE1PullbackEquiv p pMap r (r + 0)
      (modPE1BaseMap p pMap r α) b)))) = α.1 b.1
  rw [modPE1Pullback_baseMap, LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul,
    modPTrivRel_symm_cast_omega', crossOmega_one_eq, LinearEquiv.symm_apply_apply]
  change α.1 b.1 * modPEvalAtBasepoint p f₀ (modPNormCohomologyEquiv p F 0 ((modPNormCohomologyEquiv p F 0).symm (modPCohomologyOne p F))) = α.1 b.1
  rw [LinearEquiv.apply_symm_apply]; change α.1 b.1 * 1 = α.1 b.1; rw [mul_one]

private lemma modPSerre_fst_baseEdge_comp (p : ℕ) [Fact (Nat.Prime p)] (B F : SSet.{0}) (m : ℕ) :
    modPCohomologyMap p (fst B F) m =
      ((modPNormCohomologyEquiv p (B ⊗ F) m).toLinearMap.comp ((modPSerreDGA p (fst B F)).baseEdge m)).comp
        (modPSerreBaseEdgeMap p (fst B F) 2 m le_rfl) := by
  let C := modPSerreDGA p (fst B F)
  refine LinearMap.ext fun y => ?_; obtain ⟨w, rfl⟩ := (modPNormCohomologyEquiv p B m).surjective y
  refine Submodule.Quotient.induction_on _ w fun η => ?_
  have hbase : modPSerreBaseEdgeMap p (fst B F) 2 m le_rfl
      (modPNormCohomologyEquiv p B m (modPNormCohomologyMk p B m η)) =
      C.pageMk 2 m (m + 0) ⟨modPNormCochainMap p (fst B F) m η.1, modPNormCochainMap_mem_baseFilt p (fst B F) m η.1, by
        change modPNormCoboundary p (B ⊗ F) m (modPNormCochainMap p (fst B F) m η.1) ∈ modPBaseFilt p (fst B F) (m + 2) (m + 1)
        rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p B m η.1 = 0 from η.2, map_zero]
        exact (modPBaseFilt p (fst B F) _ _).zero_mem⟩ := by
    unfold modPSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  change modPCohomologyMap p (fst B F) m (modPNormCohomologyEquiv p B m (modPNormCohomologyMk p B m η)) =
    modPNormCohomologyEquiv p (B ⊗ F) m (C.baseEdge m (modPSerreBaseEdgeMap p (fst B F) 2 m le_rfl
      (modPNormCohomologyEquiv p B m (modPNormCohomologyMk p B m η))))
  rw [hbase]; rfl

private lemma prod_e2_subsingleton_of_factors (p : ℕ) [Fact (Nat.Prime p)]
    (B F : SSet.{0}) {r q : ℕ} [Module.Finite (ZMod p) (ModPNormCohomology p F q)]
    (hvan : Subsingleton (ModPCohomology p B r) ∨ Subsingleton (ModPCohomology p F q)) :
    Subsingleton ((modPSerreDGA p (fst B F)).E 2 r q) := by
  let e := modPSerreE2EquivGen p (prodTrivialFibration B F) r q (hasTrivialModPMonodromyAt_prod p B F q)
  have hT : Subsingleton (ModPCohomology p B r ⊗[ZMod p] ModPCohomology p F q) := by
    rcases hvan with hB | hF
    · exact ⟨fun a b => by
        have hz : ∀ t : ModPCohomology p B r ⊗[ZMod p] ModPCohomology p F q, t = 0 := fun t =>
          TensorProduct.induction_on t rfl (fun x _ => by rw [hB.elim x 0, TensorProduct.zero_tmul])
            (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
        rw [hz a, hz b]⟩
    · exact ⟨fun a b => by
        have hz : ∀ t : ModPCohomology p B r ⊗[ZMod p] ModPCohomology p F q, t = 0 := fun t =>
          TensorProduct.induction_on t rfl (fun _ y => by rw [hF.elim y 0, TensorProduct.tmul_zero])
            (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
        rw [hz a, hz b]⟩
  exact e.toEquiv.subsingleton_congr.mpr hT

private lemma prod_modP_hom_inv_cancel (p : ℕ) [Fact (Nat.Prime p)]
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (m : ℕ) (z : ModPTopCohomology p (X × Y) m) :
    modPCohomologyMap p (topSSetProdIsoModP X Y).hom m
      (modPCohomologyMap p (topSSetProdIsoModP X Y).inv m z) = z :=
  Quotient.inductionOn' z fun α => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun s => by
    change α.1 (((topSSetProdIsoModP X Y).hom ≫ (topSSetProdIsoModP X Y).inv).app (op ⦋m⦌) s) = α.1 s
    rw [(topSSetProdIsoModP X Y).hom_inv_id]; rfl))

private lemma prod_modP_rel_vanish_of_e2 (p : ℕ) [Fact (Nat.Prime p)]
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y)
    (hY0 : ∀ u : ModPTopCohomology p Y 0,
      u = modPEvalAtBasepoint p (((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => y₀, continuous_const⟩) u •
        modPCohomologyOne p (topSSet Y))
    (hYfin : ∀ q, Module.Finite (ZMod p) (ModPNormCohomology p (topSSet Y) q))
    {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ r q, r + q = m → 0 < q →
      Subsingleton (ModPTopCohomology p X r) ∨ Subsingleton (ModPTopCohomology p Y q)) :
    Subsingleton (ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m) := by
  let B := topSSet X; let F := topSSet Y; let C := modPSerreDGA p (fst B F)
  let f₀ : F _⦋0⦌ := ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => y₀, continuous_const⟩
  have hE2_van : ∀ r q, r + q = m → 0 < q → Subsingleton (C.E 2 r q) := fun r q hrq hq => by
    have := hYfin q; exact prod_e2_subsingleton_of_factors p B F (hvan r q hrq hq)
  have htot := C.dga_exact_at_total hm (fun r hr hrm => hE2_van r (m - r) (by omega) (by omega))
  have hfib0 : Subsingleton (C.Page 2 0 m) :=
    (C.pageCast 2 rfl (Nat.zero_add m)).toEquiv.subsingleton_congr.mp (hE2_van 0 m (Nat.zero_add m) (by omega))
  have hbase_surj : Function.Surjective (C.baseEdge m) := fun x => by
    have hx : x ∈ LinearMap.ker (C.fiberEdge m) := by rw [LinearMap.mem_ker]; exact hfib0.elim _ 0
    rw [← htot] at hx; exact hx
  have hE2_base := modPSerreBaseEdgeMap_bijective_of_e1Bij p (fst B F) (modPE1BaseMap_bijective_of_st p (prodTrivialFibration B F) f₀ hY0) m
  have hfst_surj : Function.Surjective (modPCohomologyMap p (fst B F) m) := by
    rw [modPSerre_fst_baseEdge_comp p B F m]
    exact ((modPNormCohomologyEquiv p (B ⊗ F) m).surjective.comp hbase_surj).comp hE2_base.2
  have hpr1_surj : Function.Surjective (modPTopCohomologyMap p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) m) := fun z => by
    obtain ⟨w, hw⟩ := hfst_surj (modPCohomologyMap p (topSSetProdIsoModP X Y).inv m z)
    refine ⟨w, ?_⟩
    have h1 : modPTopCohomologyMap p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) m w =
        modPCohomologyMap p (topSSetProdIsoModP X Y).hom m (modPCohomologyMap p (fst B F) m w) :=
      Quotient.inductionOn' w fun β => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun _ =>
        congrArg β.1 (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
    rw [h1, hw, prod_modP_hom_inv_cancel]
  exact ⟨fun a b => by
    rw [prod_modP_rel_eq_zero_of_mem_fst_range p X Y y₀ m a (hpr1_surj _),
      prod_modP_rel_eq_zero_of_mem_fst_range p X Y y₀ m b (hpr1_surj _)]⟩

private lemma prod_modP_rel_finrank_le_one (p : ℕ) [Fact (Nat.Prime p)]
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y)
    (hY0 : ∀ u : ModPTopCohomology p Y 0,
      u = modPEvalAtBasepoint p (((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => y₀, continuous_const⟩) u •
        modPCohomologyOne p (topSSet Y))
    (hYfin : ∀ q, Module.Finite (ZMod p) (ModPNormCohomology p (topSSet Y) q))
    {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ r, 0 < r → r < m →
      Subsingleton (ModPTopCohomology p X r) ∨ Subsingleton (ModPTopCohomology p Y (m - r)))
    (eX0 : ModPTopCohomology p X 0 ≃ₗ[ZMod p] ZMod p)
    (eYm : ZMod p ≃ₗ[ZMod p] ModPTopCohomology p Y m) :
    FiniteDimensional (ZMod p) (ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m) ∧
      Module.finrank (ZMod p) (ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m) ≤ 1 := by
  let B := topSSet X; let F := topSSet Y; let C := modPSerreDGA p (fst B F)
  let f₀ : F _⦋0⦌ := ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => y₀, continuous_const⟩
  let eP := topSSetProdIsoModP X Y
  have htot := C.dga_exact_at_total hm fun r hr hrm => by
    have := hYfin (m - r); exact prod_e2_subsingleton_of_factors p B F (hvan r hr hrm)
  have hE2_base := modPSerreBaseEdgeMap_bijective_of_e1Bij p (fst B F) (modPE1BaseMap_bijective_of_st p (prodTrivialFibration B F) f₀ hY0) m
  let φ : ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m →ₗ[ZMod p] C.Page 2 0 m :=
    (C.fiberEdge m).comp (((modPNormCohomologyEquiv p (B ⊗ F) m).symm.toLinearMap.comp
      (modPCohomologyMap p eP.inv m)).comp (modPRelToAbs p _ _ m))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨c, hc⟩ : (modPNormCohomologyEquiv p (B ⊗ F) m).symm (modPCohomologyMap p eP.inv m (modPRelToAbs p _ _ m u)) ∈
        LinearMap.range (C.baseEdge m) := by rw [htot]; exact hu
    obtain ⟨w, rfl⟩ := hE2_base.2 c
    have hfst : modPCohomologyMap p (fst B F) m w = modPCohomologyMap p eP.inv m (modPRelToAbs p _ _ m u) := by
      rw [modPSerre_fst_baseEdge_comp p B F m]
      change modPNormCohomologyEquiv p (B ⊗ F) m (C.baseEdge m (modPSerreBaseEdgeMap p (fst B F) 2 m le_rfl w)) = _
      rw [hc, LinearEquiv.apply_symm_apply]
    have hpr1 : modPTopCohomologyMap p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) m w = modPRelToAbs p _ _ m u := by
      have h1 : modPTopCohomologyMap p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) m w =
          modPCohomologyMap p eP.hom m (modPCohomologyMap p (fst B F) m w) :=
        Quotient.inductionOn' w fun β => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun _ =>
          congrArg β.1 (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
      rw [h1, hfst, prod_modP_hom_inv_cancel]
    exact prod_modP_rel_eq_zero_of_mem_fst_range p X Y y₀ m u ⟨w, hpr1⟩
  have := hYfin m
  let eTarget : C.Page 2 0 m ≃ₗ[ZMod p] ZMod p :=
    ((C.pageCast 2 rfl (Nat.zero_add m).symm).trans
      (modPSerreE2EquivGen p (prodTrivialFibration B F) 0 m (hasTrivialModPMonodromyAt_prod p B F m))).trans
      ((TensorProduct.congr eX0 eYm.symm).trans (TensorProduct.lid (ZMod p) (ZMod p)))
  have : FiniteDimensional (ZMod p) (C.Page 2 0 m) := Module.Finite.equiv eTarget.symm
  have hfinD : FiniteDimensional (ZMod p) (ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m) :=
    Module.Finite.of_injective φ hφ_inj
  refine ⟨hfinD, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
  rwa [eTarget.finrank_eq, Module.finrank_self] at hle

end ProductRelModP

/-! ### 2. Odd-Primary Cohomology and Classifying Map of `(ℍℙ^n)_+ ∧ MSpin_k` -/

section HPSmashMSpinCohomology

private lemma mspin_modP_norm_finite (p : ℕ) [Fact (Nat.Prime p)] {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Module.Finite (ZMod p) (ModPNormCohomology p (topSSet (mspinSpectrum.space k)) q) := by
  have hfin : FiniteDimensional (ZMod p) (ModPTopCohomology p (mspinSpectrum.space k) q) :=
    finiteDimensional_modPCohomology_of_intHomology p (topSSet (mspinSpectrum.space k)) q
      (mspin_intHomology_finite hk q) (Or.inr (mspin_intHomology_finite hk (q - 1)))
  exact Module.Finite.equiv (modPNormCohomologyEquiv p (topSSet (mspinSpectrum.space k)) q).symm

private lemma mspin_modP_h0_eval (p : ℕ) [Fact (Nat.Prime p)] {k : ℕ} (hk : 1 ≤ k)
    (u : ModPTopCohomology p (mspinSpectrum.space k) 0) :
    u = modPEvalAtBasepoint p (((TopCat.of (mspinSpectrum.space k)).toSSetObjEquiv (op ⦋0⦌)).symm
      ⟨fun _ => mspinSpectrum.base k, continuous_const⟩) u • modPCohomologyOne p (topSSet (mspinSpectrum.space k)) := by
  let e := mspin_modP_zero_equiv p k hk
  apply e.injective; rw [map_smul]; change e u = modPEvalAtBasepoint p _ u • (1 : ZMod p)
  rw [smul_eq_mul, mul_one]; exact Quotient.inductionOn' u fun _ => rfl

/-- For every odd prime `p`, `n : ℕ`, and `k ≥ 5`, `H^{k+d}((ℍℙ^n)_+ ∧ MSpin_k; 𝔽_p) = 0`
for `d ∈ {1, 2, 5}`. -/
theorem hpSmashMSpin_modP_vanish (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (n k : ℕ) (hk : 5 ≤ k) {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 5) :
    Subsingleton (ModPTopCohomology p ((hpSmashMSpinSpectrum n).space k) (k + d)) := by
  let c := thomPointedCollar (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm
  let eHS : ModPTopCohomology p ((hpSmashMSpinSpectrum n).space k) (k + d) ≃ₗ[ZMod p]
      ModPTopRelCohomology p (QuatProjManifold n × mspinSpectrum.space k)
        (Set.univ ×ˢ ({mspinSpectrum.base k} : Set (mspinSpectrum.space k))) (k + d) :=
    (modPPointRelAbsEquiv p ((hpSmashMSpinSpectrum n).base k) (by omega)).symm.trans
      (modPHalfSmashRelCohEquiv p (QuatProjManifold n) c (k + d))
  have hRel := prod_modP_rel_vanish_of_e2 p (QuatProjManifold n) (mspinSpectrum.space k) (mspinSpectrum.base k)
    (mspin_modP_h0_eval p (by omega)) (mspin_modP_norm_finite p (by omega)) (m := k + d) (by omega)
    fun r q hrq hq => by
      by_cases hqk : q < k
      · exact Or.inr (mspin_modP_lt_subsingleton p (by omega) hqk)
      · have hr5 : r ≤ 5 := by rcases hd with rfl | rfl | rfl <;> omega
        by_cases hr4 : r % 4 ≠ 0
        · exact Or.inl (quatProj_modP_vanish p n r (Or.inl hr4))
        · have hr_cases : r = 0 ∨ r = 4 := by omega
          rcases hr_cases with rfl | rfl
          · have hqd : q = k + d := by omega
            rw [hqd]; exact Or.inr (mspin_modP_vanish p hp2 hk (by rcases hd with rfl | rfl | rfl <;> simp))
          · have hq1 : q = k + 1 := by rcases hd with rfl | rfl | rfl <;> omega
            rw [hq1]; exact Or.inr (mspin_modP_vanish p hp2 hk (Or.inl rfl))
  exact eHS.toEquiv.subsingleton_congr.mpr hRel

/-- For every odd prime `p`, `n : ℕ`, and `k ≥ 5`, `H^k((ℍℙ^n)_+ ∧ MSpin_k; 𝔽_p)` has
`ZMod p`-dimension `≤ 1`. -/
theorem hpSmashMSpin_modP_finrank_k_le_one (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (n k : ℕ) (hk : 5 ≤ k) :
    FiniteDimensional (ZMod p) (ModPTopCohomology p ((hpSmashMSpinSpectrum n).space k) k) ∧
      Module.finrank (ZMod p) (ModPTopCohomology p ((hpSmashMSpinSpectrum n).space k) k) ≤ 1 := by
  let c := thomPointedCollar (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm
  let eHS : ModPTopCohomology p ((hpSmashMSpinSpectrum n).space k) k ≃ₗ[ZMod p]
      ModPTopRelCohomology p (QuatProjManifold n × mspinSpectrum.space k)
        (Set.univ ×ˢ ({mspinSpectrum.base k} : Set (mspinSpectrum.space k))) k :=
    (modPPointRelAbsEquiv p ((hpSmashMSpinSpectrum n).base k) (by omega)).symm.trans
      (modPHalfSmashRelCohEquiv p (QuatProjManifold n) c k)
  obtain ⟨hfin, hle⟩ := prod_modP_rel_finrank_le_one p (QuatProjManifold n) (mspinSpectrum.space k)
    (mspinSpectrum.base k) (mspin_modP_h0_eval p (by omega)) (mspin_modP_norm_finite p (by omega))
    (by omega) (fun r hr hrk => Or.inr (mspin_modP_lt_subsingleton p (by omega) (by omega)))
    (quatProj_modP_zero_equiv p n) (mspin_modP_thom_equiv p hp2 k hk)
  exact ⟨Module.Finite.equiv eHS.symm, by rwa [eHS.finrank_eq]⟩

/-- Relative integral Thom generator `U_rel ∈ H^k((ℍℙ^n)_+ ∧ MSpin_k, *; ℤ)` (`k ≥ 1`). -/
def hpSmashMSpinIntRelThomClass (n k : ℕ) (hk : 1 ≤ k) :
    IntTopRelCohomology ((hpSmashMSpinSpectrum n).space k) {(hpSmashMSpinSpectrum n).base k} k :=
  let c := thomPointedCollar (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm
  let uRelProd := intTopRelCohomologyMap (A := Set.univ ×ˢ ({mspinSpectrum.base k} : Set (mspinSpectrum.space k)))
    (B := {mspinSpectrum.base k}) (⟨Prod.snd, continuous_snd⟩ : C(QuatProjManifold n × mspinSpectrum.space k, mspinSpectrum.space k))
    (fun _ h => h.2) k ((intPointRelAbsEquiv (mspinSpectrum.base k) hk).symm (mspinIntThomClass k hk))
  (intHalfSmashRelCohEquiv (QuatProjManifold n) c k).symm uRelProd

/-- Integral Thom generator `U ∈ H^k((ℍℙ^n)_+ ∧ MSpin_k; ℤ)` (`k ≥ 1`). -/
def hpSmashMSpinIntThomClass (n k : ℕ) (hk : 1 ≤ k) :
    IntTopCohomology ((hpSmashMSpinSpectrum n).space k) k :=
  intPointRelAbsEquiv ((hpSmashMSpinSpectrum n).base k) hk (hpSmashMSpinIntRelThomClass n k hk)

lemma hpSmashMSpinIntThomClass_pullback_mspin (n k : ℕ) (hk : 1 ≤ k) :
    let j : C(mspinSpectrum.space k, (hpSmashMSpinSpectrum n).space k) :=
      ⟨fun y => halfSmashMk (hpBasepoint n) y, continuous_halfSmashMk.comp (continuous_const.prodMk continuous_id)⟩
    intTopCohomologyMap j k (hpSmashMSpinIntThomClass n k hk) = mspinIntThomClass k hk := by
  intro j
  let c := thomPointedCollar (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm
  let iy : C(mspinSpectrum.space k, QuatProjManifold n × mspinSpectrum.space k) :=
    ⟨fun y => (hpBasepoint n, y), continuous_const.prodMk continuous_id⟩
  let q : C(QuatProjManifold n × mspinSpectrum.space k, (hpSmashMSpinSpectrum n).space k) :=
    ⟨fun p => halfSmashMk p.1 p.2, continuous_halfSmashMk⟩
  have hiy : Set.MapsTo iy {mspinSpectrum.base k} (Set.univ ×ˢ ({mspinSpectrum.base k} : Set _)) := fun _ hy => ⟨trivial, hy⟩
  have hq : Set.MapsTo q (Set.univ ×ˢ ({mspinSpectrum.base k} : Set _)) {(hpSmashMSpinSpectrum n).base k} :=
    fun p hp => by change halfSmashMk p.1 p.2 = _; rw [Set.mem_singleton_iff.mp hp.2, halfSmashMk_base]; rfl
  have hj : Set.MapsTo j {mspinSpectrum.base k} {(hpSmashMSpinSpectrum n).base k} := fun _ hy => hq (hiy hy)
  have hrel_j : intTopRelCohomologyMap j hj k (hpSmashMSpinIntRelThomClass n k hk) =
      (intPointRelAbsEquiv (mspinSpectrum.base k) hk).symm (mspinIntThomClass k hk) := by
    have h1 := intTopRelCohomologyMap_comp_eq_rg (f := iy) (g := q) (h := j)
      (hf := hiy) (hg := hq) (hh := hj) (fun _ => rfl) k (hpSmashMSpinIntRelThomClass n k hk)
    rw [← h1]
    have h2 : intTopRelCohomologyMap q hq k (hpSmashMSpinIntRelThomClass n k hk) =
        intTopRelCohomologyMap (⟨Prod.snd, continuous_snd⟩ : C(QuatProjManifold n × mspinSpectrum.space k, mspinSpectrum.space k))
          (fun _ h => h.2) k ((intPointRelAbsEquiv (mspinSpectrum.base k) hk).symm (mspinIntThomClass k hk)) :=
      (intHalfSmashRelCohEquiv (QuatProjManifold n) c k).apply_symm_apply _
    rw [h2]
    have h3 := intTopRelCohomologyMap_comp_eq_rg (f := iy)
      (g := (⟨Prod.snd, continuous_snd⟩ : C(QuatProjManifold n × mspinSpectrum.space k, mspinSpectrum.space k)))
      (h := ContinuousMap.id _) (hf := hiy) (hg := fun _ h => h.2) (hh := fun _ h => h) (fun _ => rfl) k
      ((intPointRelAbsEquiv (mspinSpectrum.base k) hk).symm (mspinIntThomClass k hk))
    exact h3.trans (Quotient.inductionOn' ((intPointRelAbsEquiv (mspinSpectrum.base k) hk).symm (mspinIntThomClass k hk))
      fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
        congrArg α.1 (((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)))))
  have hnat : intTopCohomologyMap j k (hpSmashMSpinIntThomClass n k hk) =
      intPointRelAbsEquiv (mspinSpectrum.base k) hk (intTopRelCohomologyMap j hj k (hpSmashMSpinIntRelThomClass n k hk)) := by
    change intCohomologyMap (topSSetMap j) k (intRelToAbs _ _ k (hpSmashMSpinIntRelThomClass n k hk)) =
      intRelToAbs _ _ k (intRelCohomologyMap (topSSetMap j) _ k (hpSmashMSpinIntRelThomClass n k hk))
    exact Quotient.inductionOn' (hpSmashMSpinIntRelThomClass n k hk) fun _ => rfl
  rw [hnat, hrel_j, LinearEquiv.apply_symm_apply]

private lemma intCoboundary_eq_simp (S : SSet.{0}) (k : ℕ) (α : IntCochain S k) :
    intCoboundary S k α = SimplicialEM.coboundary ℤ S k α :=
  funext fun σ => by simp [intCoboundary_apply, SimplicialEM.coboundary_apply]

/-- Pointed simplicial map `Sing((ℍℙ^n)_+ ∧ MSpin_k) ⟶ K(ℤ, k)` classifying
`hpSmashMSpinIntThomClass n k`. -/
def hpSmashMSpinClassifyingMap (n k : ℕ) (hk : 1 ≤ k) :
    topSSet ((hpSmashMSpinSpectrum n).space k) ⟶ simplicialEM ℤ k :=
  let α := Classical.choose (Submodule.Quotient.mk_surjective _ (hpSmashMSpinIntRelThomClass n k hk))
  (simplicialEMHomEquivCocycles ℤ (topSSet ((hpSmashMSpinSpectrum n).space k)) k).symm
    ⟨α.1, by change SimplicialEM.coboundary ℤ _ k α.1 = 0; rw [← intCoboundary_eq_simp]; exact α.2.2⟩

lemma hpSmashMSpinClassifyingMap_base (n k : ℕ) (hk : 1 ≤ k) :
    (hpSmashMSpinClassifyingMap n k hk).app (op ⦋0⦌)
      (TopCat.toSSetObj₀Equiv.symm ((hpSmashMSpinSpectrum n).base k)) = simplicialEMBase ℤ k := by
  let Z := (hpSmashMSpinSpectrum n).space k; let z₀ := (hpSmashMSpinSpectrum n).base k
  let A := subspaceSubcomplex Z {z₀}
  let α := Classical.choose (Submodule.Quotient.mk_surjective _ (hpSmashMSpinIntRelThomClass n k hk))
  let f := hpSmashMSpinClassifyingMap n k hk
  have hcomp : A.ι ≫ f = SSet.const (simplicialEMBase ℤ k) :=
    (simplicialEMHomEquivCocycles_comp_eq_zero_iff ℤ A k f).mpr <| by
      have hf : (simplicialEMHomEquivCocycles ℤ (topSSet Z) k f).1 = α.1 :=
        congrArg Subtype.val ((simplicialEMHomEquivCocycles ℤ (topSSet Z) k).apply_symm_apply _)
      change SimplicialEM.cochainMap ℤ A.ι k (simplicialEMHomEquivCocycles ℤ (topSSet Z) k f).1 = 0
      rw [hf]; exact funext fun s => (intRelCochains_mem_iff _ A α.1).mp α.2.1 s.1 s.2
  let x₀A : (A : SSet.{0}) _⦋0⦌ := ⟨TopCat.toSSetObj₀Equiv.symm z₀, by
    rintro _ ⟨t, rfl⟩
    have ht : t = stdSimplex.vertex 0 := Subtype.ext (funext fun i => by fin_cases i; simpa [Fin.sum_univ_one] using t.2.2)
    rw [ht]; exact (TopCat.toSSetObj₀Equiv (X := TopCat.of Z)).apply_symm_apply z₀⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) x₀A

/-- For every odd prime `p`, `n : ℕ`, and `k ≥ 5`, `hpSmashMSpinClassifyingMap n k` induces a
bijection on `H^k(-; 𝔽_p)`. -/
theorem hpSmashMSpinClassifyingMap_modP_bijective (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (n k : ℕ) (hk : 5 ≤ k) :
    Function.Bijective (modPCohomologyMap p (hpSmashMSpinClassifyingMap n k (by omega)) k) := by
  let Z := (hpSmashMSpinSpectrum n).space k
  let f := hpSmashMSpinClassifyingMap n k (by omega)
  let α := Classical.choose (Submodule.Quotient.mk_surjective _ (hpSmashMSpinIntRelThomClass n k (by omega)))
  have hα_mk : intRelCohomologyMk (topSSet Z) _ k α = hpSmashMSpinIntRelThomClass n k (by omega) :=
    Classical.choose_spec (Submodule.Quotient.mk_surjective _ (hpSmashMSpinIntRelThomClass n k (by omega)))
  let ι := simplicialEMHomEquivCocycles ℤ (simplicialEM ℤ k) k (𝟙 (simplicialEM ℤ k))
  let ιInt : IntCohomology (simplicialEM ℤ k) k :=
    intCohomologyMk (simplicialEM ℤ k) k ⟨ι.1, by change intCoboundary _ k ι.1 = 0; rw [intCoboundary_eq_simp]; exact ι.2⟩
  have hpull : modPCohomologyMap p f k (reduceModP p (simplicialEM ℤ k) k ιInt) =
      reduceModP p (topSSet Z) k (hpSmashMSpinIntThomClass n k (by omega)) := by
    have hnat : intCohomologyMap f k ιInt = hpSmashMSpinIntThomClass n k (by omega) := by
      have hcoc : intCochainMap f k ι.1 = α.1 := by
        have h1 := simplicialEMHomEquivCocycles_natural ℤ k f (𝟙 (simplicialEM ℤ k))
        rw [Category.comp_id] at h1
        have h2 := congrArg Subtype.val ((simplicialEMHomEquivCocycles ℤ (topSSet Z) k).apply_symm_apply
          ⟨α.1, by change SimplicialEM.coboundary ℤ _ k α.1 = 0; rw [← intCoboundary_eq_simp]; exact α.2.2⟩)
        exact h1.symm.trans h2
      have hmk : intCohomologyMk (topSSet Z) k ⟨α.1, α.2.2⟩ = hpSmashMSpinIntThomClass n k (by omega) := by
        change intRelToAbs (topSSet Z) _ k (intRelCohomologyMk (topSSet Z) _ k α) =
          intRelToAbs (topSSet Z) _ k (hpSmashMSpinIntRelThomClass n k (by omega))
        rw [hα_mk]
      exact (congrArg (intCohomologyMk (topSSet Z) k) (Subtype.ext hcoc)).trans hmk
    rw [← reduceModP_natural, hnat]
  have hne : reduceModP p (topSSet Z) k (hpSmashMSpinIntThomClass n k (by omega)) ≠ 0 := fun h0 => by
    let j : C(mspinSpectrum.space k, Z) :=
      ⟨fun y => halfSmashMk (hpBasepoint n) y, continuous_halfSmashMk.comp (continuous_const.prodMk continuous_id)⟩
    have hj0 : reduceModP p (topSSet (mspinSpectrum.space k)) k (mspinIntThomClass k (by omega)) = 0 := by
      rw [← hpSmashMSpinIntThomClass_pullback_mspin n k (by omega)]
      exact (reduceModP_natural p (topSSetMap j) k (hpSmashMSpinIntThomClass n k (by omega))).trans (by rw [h0, map_zero])
    rw [← mspin_modP_thom_equiv_one p hp2 k hk] at hj0
    exact one_ne_zero ((mspin_modP_thom_equiv p hp2 k hk).injective (hj0.trans (map_zero _).symm))
  let eK := kz_modP_Hm_equiv p k (by omega)
  have : FiniteDimensional (ZMod p) (ModPCohomology p (simplicialEM ℤ k) k) := Module.Finite.equiv eK.symm
  obtain ⟨hfinZ, hleZ⟩ := hpSmashMSpin_modP_finrank_k_le_one p hp2 n k hk
  have hinj : Function.Injective (modPCohomologyMap p f k) := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hnz : reduceModP p (simplicialEM ℤ k) k ιInt ≠ 0 := fun h0 => hne (by rw [← hpull, h0, map_zero])
    let c := eK (reduceModP p (simplicialEM ℤ k) k ιInt)
    have hc : c ≠ 0 := fun h0 => hnz (eK.injective (h0.trans (map_zero _).symm))
    have hu_eq : u = (eK u * c⁻¹) • reduceModP p (simplicialEM ℤ k) k ιInt := eK.injective (by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one])
    rw [hu_eq, map_smul, hpull] at hu
    have hcoeff : eK u * c⁻¹ = 0 := (smul_eq_zero.mp hu).resolve_right hne
    rw [hu_eq, hcoeff, zero_smul]
  have hrankK : Module.finrank (ZMod p) (ModPCohomology p (simplicialEM ℤ k) k) = 1 := by
    rw [eK.finrank_eq, Module.finrank_self]
  change Module.finrank (ZMod p) (ModPCohomology p (topSSet Z) k) ≤ 1 at hleZ
  have hrankZ : Module.finrank (ZMod p) (ModPCohomology p (topSSet Z) k) = 1 :=
    le_antisymm hleZ (by have h := LinearMap.finrank_le_finrank_of_injective hinj; rw [hrankK] at h; omega)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hrankK, hrankZ])).mp hinj⟩

end HPSmashMSpinCohomology

/-! ### 3. Connectivity and Zero Odd Torsion in `π_{k+5}((ℍℙ^n)_+ ∧ MSpin_k)` -/

section OddTorsionElimination

/-- For every `n : ℕ` and `k ≥ 2`, `topSSet ((ℍℙ^n)_+ ∧ MSpin_k)` is `(k - 1)`-connected. -/
theorem hpSmashMSpin_connected_lt (n k : ℕ) (hk : 2 ≤ k) :
    ∀ j < k, Subsingleton (kanPi (topSSet ((hpSmashMSpinSpectrum n).space k))
      (TopCat.toSSetObj₀Equiv.symm ((hpSmashMSpinSpectrum n).base k)) j) := fun j hj => by
  cases j with
  | zero =>
    exact kanPi_zero_subsingleton_of_pathConnected ((hpSmashMSpinSpectrum n).base k)
      (halfSmash_pathConnected (thomSpace_pathConnected (k := k) (by omega)
        (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle))
  | succ m =>
    have : SOEquivariantStructure (mspinSpectrumData.theta k) := inferInstanceAs (SOEquivariantStructure (spinStructure _ _ _))
    have htop := halfSmash_pointedHomotopyGroup_subsingleton_of_lt (m := m + 1) (mspinSpectrumData.theta k) (QuatProjManifold n) (by omega) (by omega)
    have hadd := (singPiAddEquiv m ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)).toEquiv.subsingleton_congr.mpr htop
    exact ⟨fun a b => Additive.ofMul.injective (@Subsingleton.elim _ hadd (Additive.ofMul a) (Additive.ofMul b))⟩

/-- **Zero `p`-torsion for every odd prime `p` (`kanPi`):** for `n : ℕ`, `k ≥ 8`, and every odd
prime `p`, `π_{k+5}((ℍℙ^n)_+ ∧ MSpin_k)` is finite of order coprime to `p`. -/
theorem hpSmashMSpin_no_p_torsion_level_kanPi (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (n k : ℕ) (hk : 8 ≤ k) :
    let X := topSSet ((hpSmashMSpinSpectrum n).space k)
    let x₀ : X _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm ((hpSmashMSpinSpectrum n).base k)
    Finite (Additive (kanPi X x₀ (k + 5))) ∧ ¬ p ∣ Nat.card (Additive (kanPi X x₀ (k + 5))) ∧
      ∀ x : Additive (kanPi X x₀ (k + 5)), Nat.card (Additive (kanPi X x₀ (k + 5))) • x = 0 :=
  no_p_torsion_of_mspin_modP_profile p hp2 _ hk
    (hpSmashMSpin_connected_lt n k (by omega)) (hpSmashMSpinClassifyingMap n k (by omega))
    (hpSmashMSpinClassifyingMap_base n k (by omega)) (hpSmashMSpinClassifyingMap_modP_bijective p hp2 n k (by omega))
    (hpSmashMSpin_modP_vanish p hp2 n k (by omega) (Or.inl rfl))
    (hpSmashMSpin_modP_vanish p hp2 n k (by omega) (Or.inr (Or.inl rfl)))
    (hpSmashMSpin_modP_vanish p hp2 n k (by omega) (Or.inr (Or.inr rfl)))
    fun m _ => by
      have := hpSmashMSpin_level_pi_finite_succ n k m (by omega)
      exact Module.Finite.iff_addGroup_fg.mp
        (Module.Finite.equiv (singPiAddEquiv (m + 1) ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)).symm.toIntLinearEquiv)

/-- **Zero Odd-Primary Torsion in `π_{k+5}((ℍℙ^n)_+ ∧ MSpin_k)`:** for every `n : ℕ` and `k ≥ 8`,
`PointedHomotopyGroup (k + 5) ((ℍℙ^n)_+ ∧ MSpin_k)` is finite of order coprime to every odd prime
(i.e. a finite `2`-group), so every odd-order torsion element vanishes. -/
theorem hpSmashMSpin_no_odd_torsion_level (n k : ℕ) (hk : 8 ≤ k) :
    Finite (PointedHomotopyGroup (k + 5) ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)) ∧
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ p ∣ Nat.card (PointedHomotopyGroup (k + 5) ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k))) ∧
    (∀ (x : PointedHomotopyGroup (k + 5) ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)) (r : ℕ), Odd r → r • x = 0 → x = 0) := by
  let Z := (hpSmashMSpinSpectrum n).space k; let z₀ := (hpSmashMSpinSpectrum n).base k
  let X := topSSet Z; let x₀ : X _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm z₀
  let e : Additive (kanPi X x₀ (k + 5)) ≃+ PointedHomotopyGroup (k + 5) Z z₀ := singPiAddEquiv (k + 4) Z z₀
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨_, _, hannK⟩ := hpSmashMSpin_no_p_torsion_level_kanPi 3 (by decide) n k hk
  have hfin : Finite (PointedHomotopyGroup (k + 5) Z z₀) := Finite.of_equiv _ e.toEquiv
  have hcard_eq : Nat.card (PointedHomotopyGroup (k + 5) Z z₀) = Nat.card (Additive (kanPi X x₀ (k + 5))) := Nat.card_congr e.symm.toEquiv
  have hcop : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ p ∣ Nat.card (PointedHomotopyGroup (k + 5) Z z₀) := fun p hp hp2 => by
    have : Fact (Nat.Prime p) := ⟨hp⟩; rw [hcard_eq]; exact (hpSmashMSpin_no_p_torsion_level_kanPi p hp2 n k hk).2.1
  have hann : ∀ x : PointedHomotopyGroup (k + 5) Z z₀, Nat.card (PointedHomotopyGroup (k + 5) Z z₀) • x = 0 := fun x => by
    rw [hcard_eq, ← e.apply_symm_apply x, ← map_nsmul, hannK, map_zero]
  refine ⟨hfin, hcop, fun x r hr hrx => ?_⟩
  have hcop_r : Nat.Coprime r (Nat.card (PointedHomotopyGroup (k + 5) Z z₀)) := by
    by_contra hnc; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnc
    have hp2 : p ≠ 2 := fun h2 => by subst h2; obtain ⟨m, hm⟩ := hr; obtain ⟨q, hq⟩ := dvd_trans hpd (Nat.gcd_dvd_left _ _); omega
    exact hcop p hp hp2 (dvd_trans hpd (Nat.gcd_dvd_right _ _))
  let N := Nat.card (PointedHomotopyGroup (k + 5) Z z₀)
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r N + (N : ℤ) * Nat.gcdB r N := by
    have hg := Nat.gcd_eq_gcd_ab r N; rw [hcop_r.gcd_eq_one] at hg; simpa using hg
  have hrxZ : (r : ℤ) • x = 0 := by rwa [natCast_zsmul]
  have hNxZ : (N : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hann x
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((r : ℤ) * Nat.gcdA r N + (N : ℤ) * Nat.gcdB r N) • x := by rw [← hbez]
    _ = Nat.gcdA r N • ((r : ℤ) • x) + Nat.gcdB r N • ((N : ℤ) • x) := by rw [add_zsmul, mul_comm (r : ℤ), mul_comm (N : ℤ), mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hrxZ, hNxZ, smul_zero, smul_zero, add_zero]

end OddTorsionElimination

/-- Concrete non-vacuous sanity check: `π_{13}((ℍℙ^2)_+ ∧ MSpin_8)` is finite with no `3`-torsion
and no `5`-torsion, and `H^8((ℍℙ^2)_+ ∧ MSpin_8; 𝔽_3)` is nontrivial. -/
theorem mspinOddPrimary_sanity :
    Finite (PointedHomotopyGroup 13 ((hpSmashMSpinSpectrum 2).space 8) ((hpSmashMSpinSpectrum 2).base 8)) ∧
    ¬ 3 ∣ Nat.card (PointedHomotopyGroup 13 ((hpSmashMSpinSpectrum 2).space 8) ((hpSmashMSpinSpectrum 2).base 8)) ∧
    ¬ 5 ∣ Nat.card (PointedHomotopyGroup 13 ((hpSmashMSpinSpectrum 2).space 8) ((hpSmashMSpinSpectrum 2).base 8)) ∧
    Nontrivial (ModPTopCohomology 3 ((hpSmashMSpinSpectrum 2).space 8) 8) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hfin, hcop, _⟩ := hpSmashMSpin_no_odd_torsion_level 2 8 (by omega)
  have hbij := hpSmashMSpinClassifyingMap_modP_bijective 3 (by decide) 2 8 (by omega)
  have hK : Nontrivial (ModPCohomology 3 (simplicialEM ℤ 8) 8) := (kz_modP_Hm_equiv 3 8 (by omega)).toEquiv.nontrivial
  exact ⟨hfin, hcop 3 (by decide) (by decide), hcop 5 (by decide) (by decide),
    (Equiv.ofBijective _ hbij).symm.nontrivial⟩

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
