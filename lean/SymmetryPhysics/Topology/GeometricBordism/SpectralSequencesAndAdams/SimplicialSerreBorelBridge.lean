/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.BorelTransgression
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreGeneral

/-!
# Borel Transgression Bridge and Finite-Type Propagation for Simplicial Serre Spectral Sequences

Connects `SimplicialSerreGeneral` to `BorelTransgression` and establishes algebraic finite-type
propagation for filtered mod-2 DGAs:

1. **Cohomology graded algebra (`cohomologyGradedAlg`):** equips `H^*(S; 𝔽₂)` with
   `BorelSS.GradedCommMod2Alg`.
2. **Fiber identification & transgression bridge (`fiberSubcomplexIso`, `serreE2EquivGen_fiber`,
   `transgressiveSystem_of_isTransgression`):** identifies `fiberSubcomplex p b₀ ≅ F`, relates
   `serreE2EquivGen` on the fiber edge to `serreFiberEdgeMap`, and upgrades any
   `TransgressionSS.IsTransgression` family into a `BorelSS.TransgressiveSystem`.
3. **Finite-type propagation (`tensor_finite_zmod2`, `totalCohomology_finite_of_E2_finite`,
   `prod_cohomology_finite`, `finite_type_of_acyclic_serre`):** deduces finite-dimensionality of
   total cohomology (and products `B ⊗ F`) from `E_2`, and finite-dimensionality of the base `B^*`
   of any acyclic mod-2 Serre spectral sequence with finite-type fiber `F^*`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.BorelSS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. `GradedCommMod2Alg` on `H^*(S; 𝔽₂)` -/

private lemma zmod2_eq_zero_or_one' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma degCast_eq_cohomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) (x : Mod2CapProduct.Cohomology S m) :
    degCast (A := Mod2CapProduct.Cohomology S) h x = Mod2CapProduct.cohomologyCast S h x := by subst h; rfl

private lemma ssetCohomologyEquiv_cup' (S : SSet.{0}) {p q : ℕ}
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q) :
    ssetCohomologyEquiv S (p + q) (cup S x y) =
      cohomologyCup (ssetToFaceComplex S) p q (ssetCohomologyEquiv S p x) (ssetCohomologyEquiv S q y) :=
  Quotient.inductionOn₂' x y fun α β => by
    have hα : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) p α.1 = 0 := by
      rw [coboundary_sset_eq]; exact α.2
    have hβ : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) q β.1 = 0 := by
      rw [coboundary_sset_eq]; exact β.2
    have hαβ : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) (p + q) (cochainCup S α.1 β.1) = 0 := by
      rw [coboundary_sset_eq]; change Mod2CapProduct.coboundary S (p + q) (cochainCup S α.1 β.1) = 0
      rw [coboundary_cochainCup, show Mod2CapProduct.coboundary S p α.1 = 0 from α.2,
        show Mod2CapProduct.coboundary S q β.1 = 0 from β.2]; simp [cochainCup_zero_r]
    change cohomologyClass (cochainCup S α.1 β.1) hαβ =
      cohomologyCup (ssetToFaceComplex S) p q (cohomologyClass α.1 hα) (cohomologyClass β.1 hβ)
    rw [cohomologyCup_class]; congr 1; exact (cupIAt_zero_eq_cochainCup S α.1 β.1).symm

/-- Graded-commutative mod-2 cohomology algebra `H^*(S; 𝔽₂)` as a `BorelSS.GradedCommMod2Alg`. -/
def cohomologyGradedAlg (S : SSet.{0}) : GradedCommMod2Alg.{0} where
  A := Mod2CapProduct.Cohomology S
  instAdd := fun _ => inferInstance
  instMod := fun _ => inferInstance
  one := cohomologyOne S
  mul := fun {p q} => cup S (p := p) (q := q)
  one_mul := fun {q} x => Quotient.inductionOn' x fun α => by
    rw [degCast_eq_cohomologyCast]
    change Mod2CapProduct.cohomologyCast S (Nat.zero_add q) (cup S (cohomologyMk S 0 _) (cohomologyMk S q α)) = cohomologyMk S q α
    rw [cup_mk, cohomologyCast_mk]; congr 1; apply Subtype.ext
    have hbf : ∀ (N : ℕ) (hN : q = N) (ι : ⦋q⦌ ⟶ ⦋N⦌) (_ : ∀ k : Fin (q + 1), (ι.toOrderHom k).1 = k.1)
        (w : S _⦋N⦌), α.1 (S.map ι.op w) = cochainCast S hN α.1 w := by
      rintro _ rfl ι hι w; rw [cochainCast_refl, show ι = 𝟙 ⦋q⦌ from by ext k; exact hι k, op_id]
      exact congrArg α.1 (ConcreteCategory.congr_hom (S.map_id (op ⦋q⦌)) w)
    have hcup : cochainCup S (fun _ => (1 : ZMod 2)) α.1 = cochainCast S (Nat.zero_add q).symm α.1 := funext fun w => by
      change (1 : ZMod 2) * α.1 (S.map (backFace 0 q).op w) = cochainCast S (Nat.zero_add q).symm α.1 w
      rw [one_mul]; exact hbf (0 + q) (Nat.zero_add q).symm (backFace 0 q) (fun k => Nat.zero_add k.1) w
    change cochainCast S (Nat.zero_add q) (cochainCup S (fun _ => 1) α.1) = α.1
    rw [hcup, cochainCast_trans, cochainCast_refl]
  mul_one := fun {p} x => Quotient.inductionOn' x fun α => by
    change cup S (cohomologyMk S p α) (cohomologyMk S 0 _) = cohomologyMk S p α
    rw [cup_mk]; congr 1; apply Subtype.ext; funext σ
    change α.1 (S.map (frontFace p 0).op σ) * (1 : ZMod 2) = α.1 σ
    rw [mul_one, show frontFace p 0 = 𝟙 ⦋p⦌ from by ext k; rfl, op_id]
    exact congrArg α.1 (ConcreteCategory.congr_hom (S.map_id (op ⦋p⦌)) σ)
  mul_assoc := fun {p q r} x y z => Quotient.inductionOn₃' x y z fun α β γ => by
    rw [degCast_eq_cohomologyCast]
    change Mod2CapProduct.cohomologyCast S (Nat.add_assoc p q r)
      (cup S (cup S (cohomologyMk S p α) (cohomologyMk S q β)) (cohomologyMk S r γ)) =
      cup S (cohomologyMk S p α) (cup S (cohomologyMk S q β) (cohomologyMk S r γ))
    rw [cup_mk, cup_mk, cup_mk, cup_mk, cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCup_assoc S α.1 β.1 γ.1)
  mul_comm := fun {p q} x y => by
    apply (ssetCohomologyEquiv S (q + p)).injective
    have hc : ∀ {m n : ℕ} (h : m = n) (u : Mod2CapProduct.Cohomology S m),
        ssetCohomologyEquiv S n (degCast (A := Mod2CapProduct.Cohomology S) h u) =
          SteenrodSquares.cohomologyCast h (ssetCohomologyEquiv S m u) := by rintro _ _ rfl _; rfl
    rw [hc, ssetCohomologyEquiv_cup', ssetCohomologyEquiv_cup', cohomologyCup_comm,
      SteenrodSquares.cohomologyCast_trans, SteenrodSquares.cohomologyCast_rfl]

/-! ### 2. Fiber Identification and `IsTransgression → TransgressiveSystem` Bridge -/

private lemma eq_const_zero_hom {q : SimplexCategory} (f : q ⟶ ⦋0⦌) : f = SimplexCategory.const q ⦋0⦌ 0 := by
  ext k; exact congrArg Fin.val (Fin.eq_zero (f.toOrderHom k))

/-- Canonical isomorphism between `fiberSubcomplex p b₀` and the abstract fiber `F` of a
`SimplexTrivialFibration p F`. -/
def fiberSubcomplexIso {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌) :
    (fiberSubcomplex p b₀ : SSet.{0}) ≅ F where
  hom :=
    { app := fun q => TypeCat.ofHom fun x =>
        ((T.triv b₀).hom.app q ⟨(x.1, SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop ⦋0⦌ 0)), by
          rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ (p.app q x.1)).mp x.2 with ⟨f, hf⟩
          rw [← hf, eq_const_zero_hom f]; rfl⟩).2
      naturality := fun q₁ q₂ φ => by
        ext x
        have hnat := ConcreteCategory.congr_hom ((T.triv b₀).hom.naturality φ)
          ⟨(x.1, SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q₁.unop ⦋0⦌ 0)), by
            rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ (p.app q₁ x.1)).mp x.2 with ⟨f, hf⟩
            rw [← hf, eq_const_zero_hom f]; rfl⟩
        exact (congrArg (fun u => ((T.triv b₀).hom.app q₂ u).2)
          (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega))))).trans
          (congrArg Prod.snd hnat) }
  inv :=
    { app := fun q => TypeCat.ofHom fun f =>
        ⟨(fiberIncl T b₀).app q f, (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr
          ⟨SimplexCategory.const q.unop ⦋0⦌ 0, by
            have h2 := ((T.triv b₀).inv.app q ((prodZeroIso F).inv.app q f)).2
            rw [triv_inv_fst] at h2; exact h2.symm⟩⟩
      naturality := fun q₁ q₂ φ => by
        ext f; apply Subtype.ext; exact ConcreteCategory.congr_hom ((fiberIncl T b₀).naturality φ) f }
  hom_inv_id := by
    ext q x; apply Subtype.ext
    let y : (simplexPullback p b₀).obj q :=
      ⟨(x.1, SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop ⦋0⦌ 0)), by
        rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ (p.app q x.1)).mp x.2 with ⟨f, hf⟩
        rw [← hf, eq_const_zero_hom f]; rfl⟩
    have hprod : (prodZeroIso F).inv.app q ((T.triv b₀).hom.app q y).2 = (T.triv b₀).hom.app q y :=
      Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
    change (((T.triv b₀).inv.app q ((prodZeroIso F).inv.app q ((T.triv b₀).hom.app q y).2)).1.1) = x.1
    rw [hprod]
    exact congrArg (fun u => u.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b₀).hom_inv_id q) y)
  inv_hom_id := by
    ext q f; let z := (prodZeroIso F).inv.app q f
    have hsub : (⟨(((T.triv b₀).inv.app q z).1.1, SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop ⦋0⦌ 0)),
        by have h2 := ((T.triv b₀).inv.app q z).2; rw [triv_inv_fst] at h2; exact h2⟩ :
        (simplexPullback p b₀).obj q) = (T.triv b₀).inv.app q z :=
      Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)))
    exact (congrArg (fun u => ((T.triv b₀).hom.app q u).2) hsub).trans
      (congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b₀).inv_hom_id q) z))

lemma fiberSubcomplexIso_inv_comp {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌) :
    (fiberSubcomplexIso T b₀).inv ≫ (fiberSubcomplex p b₀).ι = fiberIncl T b₀ := rfl

lemma serreE2EquivGen_fiber {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (b₀ : B _⦋0⦌) (hB0 : ∀ u : Mod2CapProduct.Cohomology B 0, u = evalAtBasepoint b₀ u • cohomologyOne B)
    (q : ℕ) [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (hTq : HasTrivialMonodromyAt T q)
    (α : (serreDGA p).Z 2 0 (0 + q)) :
    serreE2EquivGen T 0 q hTq ((serreDGA p).pageMk 2 0 (0 + q) α) =
      cohomologyOne B ⊗ₜ[ZMod 2]
        Mod2CapProduct.cohomologyMap (fiberSubcomplexIso T b₀).inv q
          (serreFiberEdgeMap p b₀ q ((serreDGA p).pageMk 2 0 q
            ⟨(serreDGA p).castA (Nat.zero_add q) α.1, (serreDGA p).castA_mem_Z (Nat.zero_add q) α.2⟩)) := by
  have : Module.Finite (ZMod 2) (NormCohomology F q) := Module.Finite.equiv (normCohomologyEquiv F q).symm
  have h1 : ∀ t : Mod2CapProduct.Cohomology B 0 ⊗[ZMod 2] Mod2CapProduct.Cohomology F q,
      t = cohomologyOne B ⊗ₜ[ZMod 2] evalBasepointTensor b₀ q t := fun t =>
    TensorProduct.induction_on t (by simp)
      (fun u v => by
        conv_lhs => rw [hB0 u]
        have hc := zmod2_eq_zero_or_one' (evalAtBasepoint b₀ u)
        change (evalAtBasepoint b₀ u • cohomologyOne B) ⊗ₜ v = cohomologyOne B ⊗ₜ (evalAtBasepoint b₀ u • v)
        rcases hc with hc | hc
        · rw [hc, zero_smul, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        · rw [hc, one_smul, one_smul])
      (fun _ _ ha hb => by rw [map_add, TensorProduct.tmul_add, ← ha, ← hb])
  rw [h1 (serreE2EquivGen T 0 q hTq ((serreDGA p).pageMk 2 0 (0 + q) α))]
  congr 1; apply (normCohomologyEquiv F q).symm.injective
  let e1FromE2 : (serreDGA p).E 2 0 q →ₗ[ZMod 2] (serreDGA p).E 1 0 q :=
    (LinearMap.ker ((serreDGA p).diff 1 0 (0 + q))).subtype.comp <|
      (Submodule.liftQ (Submodule.comap (LinearMap.ker ((serreDGA p).diff 1 0 (0 + q))).subtype
        ((serreDGA p).incomingRange 1 0 (0 + q))) LinearMap.id fun ⟨x, _⟩ hx =>
          Subtype.ext ((mem_incomingRange1_dga_gen (r := 0) x).mp hx)).comp
        ((serreDGA p).pageSuccEquiv 1 0 (0 + q)).toLinearMap
  have heval : ∀ s : NormCohomology B 0 ⊗[ZMod 2] NormCohomology F q,
      e1FunEquiv T 0 q (e1FromE2 (e2FromNormTensorGen T 0 q hTq s)) ⟨b₀, mem_nonDegenerate_zero B b₀⟩ =
        (normCohomologyEquiv F q).symm (evalBasepointTensor b₀ q
          (TensorProduct.congr (normCohomologyEquiv B 0) (normCohomologyEquiv F q) s)) := fun s =>
    TensorProduct.induction_on s (by simp)
      (fun b v => Quotient.inductionOn' b fun β => by
        change e1FunEquiv T 0 q (e1FromE2 (e2FromNormTensorGen T 0 q hTq (normCohomologyMk B 0 β ⊗ₜ v))) _ = _
        simp only [e1FromE2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [pageSuccEquiv_e2FromNormTensorGen_tmul]
        change e1FunEquiv T 0 q (e1OfNormCochain T 0 q β.1 v) ⟨b₀, mem_nonDegenerate_zero B b₀⟩ =
          (normCohomologyEquiv F q).symm (β.1.1 b₀ • normCohomologyEquiv F q v)
        rw [map_smul, LinearEquiv.symm_apply_apply]; simp [e1OfNormCochain])
      (fun _ _ ha hb => by simp only [map_add, Pi.add_apply, ha, hb])
  have hL : (normCohomologyEquiv F q).symm (evalBasepointTensor b₀ q (serreE2EquivGen T 0 q hTq ((serreDGA p).pageMk 2 0 (0 + q) α))) =
      e1FunEquiv T 0 q ((serreDGA p).pageMk 1 0 (0 + q) ⟨α.1, (serreDGA p).Z_antitone_r (Nat.le_succ 1) 0 (0 + q) α.2⟩)
        ⟨b₀, mem_nonDegenerate_zero B b₀⟩ := by
    obtain ⟨s, hs⟩ := (e2FromNormTensorGen_bijective T 0 q hTq).2 ((serreDGA p).pageMk 2 0 (0 + q) α)
    rw [← hs, serreE2EquivGen_apply_fromTensor, ← heval s, hs]
    simp only [e1FromE2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FilteredMod2DGA.pageSuccEquiv_mk]; rfl
  rw [hL]; apply (crossOmegaEquiv 0 q F).injective
  have hbd_empty : ∀ σ : (Δ[0] ⊗ F) _⦋q + 0⦌, σ ∉ (prodSubcomplex (SSet.boundary 0) F).obj (op ⦋q + 0⦌) := fun σ hσ => by
    have : σ.1 ∈ (SSet.boundary 0).obj (op ⦋q + 0⦌) := hσ
    rw [SSet.mem_boundary_iff_notMem_range] at this; rcases this with ⟨j, hj⟩; exact hj ⟨0, Fin.ext (by omega)⟩
  let a : NormCochain E q := (serreDGA p).castA (Nat.zero_add q) α.1
  let c0 : NormCochain (Δ[0] ⊗ F) (q + 0) :=
    ⟨cochainCast (Δ[0] ⊗ F) (Nat.add_comm 0 q) (normCochainMap ((T.triv b₀).inv ≫ simplexPullbackMap p b₀) (0 + q) α.1).1,
      cochainCast_mem_norm _ _ (normCochainMap _ _ _).2⟩
  have hca_val : a.1 = cochainCast E (Nat.zero_add q) α.1.1 := by
    have : ∀ {m n : ℕ} (h : m = n) (u : NormCochain E m), ((serreDGA p).castA h u).1 = cochainCast E h u.1 := by
      rintro _ _ rfl _; rw [cochainCast_refl]; rfl
    exact this (Nat.zero_add q) α.1
  have hc0_raw : c0.1 = Mod2CapProduct.cochainMap ((T.triv b₀).inv ≫ simplexPullbackMap p b₀) q a.1 := by
    change cochainCast _ (Nat.add_comm 0 q) (Mod2CapProduct.cochainMap _ (0 + q) α.1.1) = _
    rw [hca_val, ← cochainCast_cochainMap]; rfl
  have hc0_eq : c0.1 = (relCrossCochain (SSet.boundary 0) F (normCochainMap (fiberIncl T b₀) q a) (omegaCochain 0)).1.1 := by
    rw [hc0_raw]; funext σ
    change a.1 (((T.triv b₀).inv ≫ simplexPullbackMap p b₀).app (op ⦋q⦌) σ) =
      Mod2CapProduct.cochainMap (snd Δ[0] F) q (Mod2CapProduct.cochainMap (fiberIncl T b₀) q a.1) ((Δ[0] ⊗ F).map (frontFace q 0).op σ) *
        (if ((Δ[0] ⊗ F).map (backFace q 0).op σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌) then 1 else 0)
    rw [if_pos (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)), mul_one,
      show (Δ[0] ⊗ F).map (frontFace q 0).op σ = σ by
        rw [show frontFace q 0 = 𝟙 ⦋q⦌ from by ext k; rfl, op_id]
        exact ConcreteCategory.congr_hom ((Δ[0] ⊗ F).map_id (op ⦋q⦌)) σ]
    have hprod : (prodZeroIso F).inv.app (op ⦋q⦌) σ.2 = σ := Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
    change a.1 (((T.triv b₀).inv ≫ simplexPullbackMap p b₀).app (op ⦋q⦌) σ) =
      a.1 (((T.triv b₀).inv ≫ simplexPullbackMap p b₀).app (op ⦋q⦌) ((prodZeroIso F).inv.app (op ⦋q⦌) σ.2)); rw [hprod]
  have hdaF : normCoboundary F q (normCochainMap (fiberIncl T b₀) q a) = 0 := by
    rw [← normCochainMap_coboundary, ← fiberSubcomplexIso_inv_comp T b₀]
    change normCochainMap (fiberSubcomplexIso T b₀).inv (q + 1)
      (normCochainMap (fiberSubcomplex p b₀).ι (q + 1) (normCoboundary E q a)) = 0
    have hZ2 : normCoboundary E q a ∈ baseFilt p (0 + 2) (q + 1) := ((serreDGA p).castA_mem_Z (Nat.zero_add q) α.2).2
    rw [baseFilt_vanish_on_fiber p b₀ (by decide : 1 ≤ 0 + 2) hZ2, map_zero]
  have hcoc : normRelCoboundary (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) (q + 0)
      ⟨c0, fun σ h => absurd h (hbd_empty σ)⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change Mod2CapProduct.coboundary (Δ[0] ⊗ F) q c0.1 = 0; rw [hc0_eq]
    have := congrArg Subtype.val hdaF
    change Mod2CapProduct.coboundary (Δ[0] ⊗ F) (q + 0)
      (cochainCup _ (Mod2CapProduct.cochainMap (snd Δ[0] F) q (normCochainMap (fiberIncl T b₀) q a).1)
        (Mod2CapProduct.cochainMap (fst Δ[0] F) 0 (omegaCochain 0).1.1)) = 0
    rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
      show Mod2CapProduct.coboundary Δ[0] 0 (omegaCochain 0).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle 0),
      show Mod2CapProduct.coboundary F q (normCochainMap (fiberIncl T b₀) q a).1 = 0 from this]; simp [cochainCup_zero_r]
  rw [crossOmegaEquiv_e1FunEquiv, trivRel_cast_pullback_mk T (Nat.add_comm 0 q) ⟨b₀, mem_nonDegenerate_zero B b₀⟩ _
    ⟨⟨c0, fun σ h => absurd h (hbd_empty σ)⟩, hcoc⟩ rfl]
  have hR : (normCohomologyEquiv F q).symm (Mod2CapProduct.cohomologyMap (fiberSubcomplexIso T b₀).inv q
      (serreFiberEdgeMap p b₀ q ((serreDGA p).pageMk 2 0 q ⟨a, (serreDGA p).castA_mem_Z (Nat.zero_add q) α.2⟩))) =
      normCohomologyMk F q ⟨normCochainMap (fiberIncl T b₀) q a, hdaF⟩ := by
    change (normCohomologyEquiv F q).symm (Mod2CapProduct.cohomologyMap (fiberSubcomplexIso T b₀).inv q
      (normCohomologyEquiv _ q (normCohomologyMk _ q _))) = _
    rw [normCohomologyEquiv_map, LinearEquiv.symm_apply_apply]; congr 1
  rw [hR, crossOmegaEquiv_mk]; congr 1; exact Subtype.ext (Subtype.ext (Subtype.ext hc0_eq))

/-- **Bridge from `TransgressionSS.IsTransgression` to `BorelSS.TransgressiveSystem`:** any family
of simplicial transgressions `{x_i ↦ y_i}` (`d i > 0`) builds a `TransgressiveSystem` for
`serreDGA p` with `serreE2EquivGen`. -/
def transgressiveSystem_of_isTransgression {I : Type} {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌)
    (hB0 : ∀ u : Mod2CapProduct.Cohomology B 0, u = evalAtBasepoint b₀ u • cohomologyOne B)
    [∀ q, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)]
    (hT : ∀ q, HasTrivialMonodromyAt T q)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (x : ∀ i, Mod2CapProduct.Cohomology F (d i))
    (y : ∀ i, Mod2CapProduct.Cohomology B (d i + 1))
    (ht : ∀ i, IsTransgression p b₀ (d i)
      (Mod2CapProduct.cohomologyMap (fiberSubcomplexIso T b₀).hom (d i) (x i)) (y i)) :
    TransgressiveSystem (serreDGA p) (cohomologyGradedAlg B) (cohomologyGradedAlg F)
      (fun r q => serreE2EquivGen T r q (hT q)) d x y := by
  choose α hαF hαB using fun i => (ht i).serre_transgressive (hd i)
  refine ⟨hd, fun i => ⟨(serreDGA p).castA (Nat.zero_add (d i)).symm (α i).1,
      (serreDGA p).castA_mem_Z (Nat.zero_add (d i)).symm (α i).2⟩, fun i => ?_, fun i => ?_⟩
  · refine (serreE2EquivGen_fiber T b₀ hB0 (d i) (hT (d i)) _).trans ?_
    have hcast : ∀ {m n : ℕ} (h : m = n) (u : (serreDGA p).A m), (serreDGA p).castA h.symm ((serreDGA p).castA h u) = u := by
      rintro _ _ rfl _; rfl
    have heq : (⟨(serreDGA p).castA (Nat.zero_add (d i)) ((serreDGA p).castA (Nat.zero_add (d i)).symm (α i).1),
        (serreDGA p).castA_mem_Z (Nat.zero_add (d i)) ((serreDGA p).Z_antitone_r (by have := hd i; omega) 0 (0 + d i)
          ((serreDGA p).castA_mem_Z (Nat.zero_add (d i)).symm (α i).2))⟩ : (serreDGA p).Z 2 0 (d i)) =
        ⟨(α i).1, (serreDGA p).Z_antitone_r (by have := hd i; omega) 0 (d i) (α i).2⟩ := Subtype.ext (hcast _ _)
    rw [heq, hαF i]
    have hinv : Mod2CapProduct.cohomologyMap (fiberSubcomplexIso T b₀).inv (d i)
        (Mod2CapProduct.cohomologyMap (fiberSubcomplexIso T b₀).hom (d i) (x i)) = x i :=
      Quotient.inductionOn' (x i) fun c => congrArg (cohomologyMk F (d i)) <| Subtype.ext <| funext fun σ => by
        change c.1 (((fiberSubcomplexIso T b₀).inv ≫ (fiberSubcomplexIso T b₀).hom).app (op ⦋d i⦌) σ) = c.1 σ
        rw [(fiberSubcomplexIso T b₀).inv_hom_id]; rfl
    rw [hinv]; rfl
  · have hsymm : (serreE2EquivGen T (d i + 1) 0 (hT 0)).symm (y i ⊗ₜ[ZMod 2] (cohomologyGradedAlg F).one) =
        baseClassEr p 2 (d i + 1) (le_refl 2) (y i) := serreE2EquivGen_symm_base T (d i + 1) (hT 0) (y i)
    have hbase : baseProj (serreDGA p) (d i + 1) (d i + 1) (by have := hd i; omega)
        (baseClassEr p 2 (d i + 1) (le_refl 2) (y i)) =
        serreBaseEdgeMap p (d i + 1) (d i + 1) (by have := hd i; omega) (y i) := by
      obtain ⟨w, hw⟩ := (normCohomologyEquiv B (d i + 1)).surjective (y i)
      rw [← hw]; refine Quotient.inductionOn' w fun β => ?_
      simp only [baseClassEr, serreBaseEdgeMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
    have hdp : ∀ (m : ℕ) (hm : 0 + d i = m) (z : (serreDGA p).Z (d i + 1) 0 m),
        (serreDGA p).dPage (d i + 1) 0 (d i) (le_refl _)
            ((serreDGA p).pageMk (d i + 1) 0 (0 + d i) ⟨(serreDGA p).castA hm.symm z.1, (serreDGA p).castA_mem_Z hm.symm z.2⟩) =
          bidegCast (E := (serreDGA p).E (d i + 1)) (Nat.zero_add (d i + 1)).symm (Nat.sub_self (d i + 1)).symm
            ((serreDGA p).pageCast (d i + 1) (Nat.zero_add (d i + 1)) (by omega)
              ((serreDGA p).diff (d i + 1) 0 m ((serreDGA p).pageMk (d i + 1) 0 m z))) := by
      rintro _ rfl z
      change (serreDGA p).pageCast (d i + 1) rfl _ ((serreDGA p).diff (d i + 1) 0 (0 + d i) ((serreDGA p).pageMk (d i + 1) 0 (0 + d i) z)) = _
      have hbc : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (u : (serreDGA p).E (d i + 1) p₁ q₁),
          bidegCast (E := (serreDGA p).E (d i + 1)) hp hq u = (serreDGA p).pageCast (d i + 1) hp (by omega) u := by
        rintro _ _ _ _ rfl rfl _; rfl
      rw [hbc, pageCast_trans_eq]
    exact (hdp (d i) (Nat.zero_add (d i)) (α i)).trans
      (congrArg (bidegCast (E := (serreDGA p).E (d i + 1)) _ _) ((hαB i).trans (hbase.symm.trans (congrArg _ hsymm.symm))))

/-! ### 3. Algebraic Finite-Type Propagation for Filtered Mod-2 DGAs -/

private def finBasisZMod2' (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] :
    Σ d : ℕ, Module.Basis (Fin d) (ZMod 2) V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨Module.finrank (ZMod 2) V, Module.finBasis (ZMod 2) V⟩

lemma tensor_finite_zmod2 (M N : Type*) [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    [Module.Finite (ZMod 2) M] [Module.Finite (ZMod 2) N] : Module.Finite (ZMod 2) (M ⊗[ZMod 2] N) := by
  rcases finBasisZMod2' M with ⟨dM, bM⟩; rcases finBasisZMod2' N with ⟨dN, bN⟩
  let φ : (Fin dM × Fin dN → ZMod 2) →ₗ[ZMod 2] M ⊗[ZMod 2] N :=
    { toFun := fun f => ∑ p, f p • (bM p.1 ⊗ₜ[ZMod 2] bN p.2)
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c _ => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  refine Module.Finite.of_surjective φ fun t => TensorProduct.induction_on t ⟨0, by simp [φ]⟩
    (fun m n => ⟨fun p => bM.repr m p.1 * bN.repr n p.2, by
      dsimp only [φ]
      conv_rhs => rw [← bM.sum_repr m, ← bN.sum_repr n, TensorProduct.sum_tmul]
      simp_rw [TensorProduct.tmul_sum]; rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 := zmod2_eq_zero_or_one' (bM.repr m p.1)
      have h2 := zmod2_eq_zero_or_one' (bN.repr n p.2)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]⟩)
    (fun _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩)

private lemma finite_of_subsingleton_zmod2 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Subsingleton V] :
    Module.Finite (ZMod 2) V :=
  Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] V) fun x => ⟨0, Subsingleton.elim 0 x⟩

private lemma page_finite_of_prev {C : FilteredMod2DGA.{0}} {r p q : ℕ} (_hr : 1 ≤ r)
    [Module.Finite (ZMod 2) (C.E r p q)] : Module.Finite (ZMod 2) (C.E (r + 1) p q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Module.Finite (ZMod 2) (LinearMap.ker (C.diff r p (p + q))) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact Module.Finite.equiv (C.pageSuccEquiv r p (p + q)).symm

private lemma page_finite_of_E2 {C : FilteredMod2DGA.{0}} {p q : ℕ}
    [Module.Finite (ZMod 2) (C.E 2 p q)] : ∀ r ≥ 2, Module.Finite (ZMod 2) (C.E r p q) := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base => infer_instance
  | succ k hk ih => exact @page_finite_of_prev C k p q (by omega) ih

private lemma filtCohomology_antitone' (C : FilteredMod2DGA.{0}) (p n : ℕ) :
    C.filtCohomology (p + 1) n ≤ C.filtCohomology p n := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, C.F_antitone p n hz, rfl⟩

private lemma filtCohomology_eq_bot' (C : FilteredMod2DGA.{0}) {p n : ℕ} (h : n < p) :
    C.filtCohomology p n = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := Subtype.ext (C.eq_zero_of_mem_F_of_lt h hz)
  rw [hz0, map_zero]; exact Submodule.zero_mem _

private lemma filtCohomology_zero' (C : FilteredMod2DGA.{0}) (n : ℕ) :
    C.filtCohomology 0 n = ⊤ := by
  rw [eq_top_iff]; intro x _; refine Quotient.inductionOn' x fun z => ⟨z, by simp [C.F_zero], rfl⟩

private def assocGradedCast (C : FilteredMod2DGA.{0}) {p q n : ℕ} (h : p + q = n) :
    C.AssocGraded p q ≃ₗ[ZMod 2]
      (C.filtCohomology p n ⧸ Submodule.comap (C.filtCohomology p n).subtype (C.filtCohomology (p + 1) n)) := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

private lemma finite_of_le_sub_quot {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (N M : Submodule (ZMod 2) V) (hNM : N ≤ M)
    [Module.Finite (ZMod 2) N] [Module.Finite (ZMod 2) (M ⧸ Submodule.comap M.subtype N)] :
    Module.Finite (ZMod 2) M := by
  let e : Submodule.comap M.subtype N ≃ₗ[ZMod 2] N :=
    LinearEquiv.ofBijective
      ((M.subtype.comp (Submodule.subtype (Submodule.comap M.subtype N))).codRestrict N (fun x => x.2))
      ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : N => (u : V)) h)),
       fun ⟨y, hy⟩ => ⟨⟨⟨y, hNM hy⟩, hy⟩, rfl⟩⟩
  have : Module.Finite (ZMod 2) (Submodule.comap M.subtype N) := Module.Finite.equiv e.symm
  exact Module.Finite.of_submodule_quotient (Submodule.comap M.subtype N)

/-- **Total cohomology finite-type from `E_2`:** if `C.E 2 p q` is finite-dimensional for all
`p + q = n`, then `C.Cohomology n` is finite-dimensional. -/
theorem totalCohomology_finite_of_E2_finite (C : FilteredMod2DGA.{0}) (n : ℕ)
    (hE2 : ∀ p q, p + q = n → Module.Finite (ZMod 2) (C.E 2 p q)) :
    Module.Finite (ZMod 2) (C.Cohomology n) := by
  have hstep : ∀ p ≤ n, Module.Finite (ZMod 2) (C.filtCohomology (p + 1) n) →
      Module.Finite (ZMod 2) (C.filtCohomology p n) := fun p hp hfin => by
    have : Module.Finite (ZMod 2) (C.E 2 p (n - p)) := hE2 p (n - p) (by omega)
    have : Module.Finite (ZMod 2) (C.E (n + 2) p (n - p)) := page_finite_of_E2 (n + 2) (by omega)
    have : Module.Finite (ZMod 2) (C.filtCohomology p n ⧸
        Submodule.comap (C.filtCohomology p n).subtype (C.filtCohomology (p + 1) n)) :=
      Module.Finite.equiv ((C.convergenceEquiv (r := n + 2) (p := p) (q := n - p) (by omega) (by omega)).trans
        (assocGradedCast C (by omega)))
    exact finite_of_le_sub_quot (C.filtCohomology (p + 1) n) (C.filtCohomology p n) (filtCohomology_antitone' C p n)
  have hall : ∀ k ≤ n + 1, Module.Finite (ZMod 2) (C.filtCohomology (n + 1 - k) n) := fun k => by
    induction k with
    | zero =>
      intro _; rw [Nat.sub_zero, filtCohomology_eq_bot' C (Nat.lt_succ_self n)]
      exact finite_of_subsingleton_zmod2 _
    | succ k ih =>
      intro hk; have h1 : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
      exact hstep (n + 1 - (k + 1)) (by omega) (h1 ▸ ih (by omega))
  have h0 := hall (n + 1) (le_refl _)
  rw [Nat.sub_self, filtCohomology_zero' C n] at h0
  exact Module.Finite.equiv Submodule.topEquiv

/-- **Product cohomology finite-type:** if `B` and `F` have finite-dimensional mod-2 cohomology
in every degree, then so does `B ⊗ F`. -/
theorem prod_cohomology_finite (B F : SSet.{0})
    [∀ p, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology B p)]
    [∀ q, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (n : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (B ⊗ F) n) := by
  have : Module.Finite (ZMod 2) ((serreDGA (fst B F)).Cohomology n) :=
    totalCohomology_finite_of_E2_finite (serreDGA (fst B F)) n fun p q _ =>
      have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology B p ⊗[ZMod 2] Mod2CapProduct.Cohomology F q) :=
        tensor_finite_zmod2 _ _
      Module.Finite.equiv (serreE2EquivGen (prodTrivialFibration B F) p q (hasTrivialMonodromyAt_prod B F q)).symm
  exact Module.Finite.equiv (serreDGACohomologyEquiv (fst B F) n)

/-- **Algebraic Serre finite-type propagation:** in any acyclic filtered mod-2 DGA `C` with
`E_2^{p, q} ≃ₗ B p ⊗ F q`, `F q` finite-dimensional for all `q`, `F 0 ≃ₗ 𝔽₂`, and
`C.Cohomology 0 ≃ₗ 𝔽₂`, the base `B p` is finite-dimensional for EVERY `p : ℕ`. -/
theorem finite_type_of_acyclic_serre (C : FilteredMod2DGA.{0})
    (B F : ℕ → Type) [∀ p, AddCommGroup (B p)] [∀ p, Module (ZMod 2) (B p)]
    [∀ q, AddCommGroup (F q)] [∀ q, Module (ZMod 2) (F q)]
    (e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B p ⊗[ZMod 2] F q)
    (eH0 : C.Cohomology 0 ≃ₗ[ZMod 2] ZMod 2)
    (hHpos : ∀ n, Subsingleton (C.Cohomology (n + 1)))
    (hF : ∀ q, Module.Finite (ZMod 2) (F q))
    (eF0 : F 0 ≃ₗ[ZMod 2] ZMod 2) :
    ∀ p, Module.Finite (ZMod 2) (B p) := by
  have eB : ∀ p, B p ≃ₗ[ZMod 2] C.E 2 p 0 := fun p =>
    ((TensorProduct.rid (ZMod 2) (B p)).symm.trans (TensorProduct.congr (LinearEquiv.refl _ _) eF0.symm)).trans (e2 p 0).symm
  intro p; induction p using Nat.strongRecOn with
  | ind p ih =>
    cases p with
    | zero =>
      have h0 : C.E 2 0 0 ≃ₗ[ZMod 2] C.Cohomology 0 :=
        (C.convergenceEquiv (r := 2) (p := 0) (q := 0) (by omega) (by omega)).trans <|
          LinearEquiv.ofBijective
            (Submodule.liftQ _ (Submodule.subtype _) (fun _ h => by
              change _ ∈ C.filtCohomology 1 0 at h
              rw [filtCohomology_eq_bot' C (Nat.lt_succ_self 0), Submodule.mem_bot] at h; exact h))
            ⟨fun x y h => Quotient.inductionOn₂' x y (fun a b hab => (Submodule.Quotient.eq _).mpr <| by
              change (a : C.Cohomology 0) - b ∈ C.filtCohomology 1 0
              rw [filtCohomology_eq_bot' C (Nat.lt_succ_self 0), Submodule.mem_bot, sub_eq_zero]; exact hab) h,
             fun x => ⟨Submodule.Quotient.mk ⟨x, filtCohomology_zero' C 0 ▸ Submodule.mem_top⟩, rfl⟩⟩
      exact Module.Finite.equiv (eB 0 |>.trans (h0.trans eH0)).symm
    | succ p' =>
      have hsub_end : Subsingleton (C.E (p' + 2) (p' + 1) 0) := by
        have := hHpos p'
        have : Subsingleton (C.AssocGraded (p' + 1) 0) := inferInstance
        exact (C.convergenceEquiv (r := p' + 2) (p := p' + 1) (q := 0) (by omega) (by omega)).toEquiv.subsingleton
      have hdown : ∀ k ≤ p', Module.Finite (ZMod 2) (C.E (p' + 2 - k) (p' + 1) 0) := fun k => by
        induction k with
        | zero => intro _; rw [Nat.sub_zero]; exact finite_of_subsingleton_zmod2 _
        | succ k ihk =>
          intro hk; let r := p' + 2 - (k + 1)
          have hr2 : 2 ≤ r := by omega
          have hrle : r ≤ p' + 1 := by omega
          have hr1 : r + 1 = p' + 2 - k := by omega
          have : Module.Finite (ZMod 2) (C.E (r + 1) (p' + 1) 0) := hr1 ▸ ihk (by omega)
          have : Module.Finite (ZMod 2) (B (p' + 1 - r)) := ih (p' + 1 - r) (by omega)
          have : Module.Finite (ZMod 2) (F (r - 1)) := hF (r - 1)
          have : Module.Finite (ZMod 2) (B (p' + 1 - r) ⊗[ZMod 2] F (r - 1)) := tensor_finite_zmod2 _ _
          have : Module.Finite (ZMod 2) (C.E 2 (p' + 1 - r) (r - 1)) := Module.Finite.equiv (e2 (p' + 1 - r) (r - 1)).symm
          have : Module.Finite (ZMod 2) (C.E r (p' + 1 - r) (r - 1)) := page_finite_of_E2 r hr2
          have hker_top : LinearMap.ker (C.diff r (p' + 1) (p' + 1 + 0)) = ⊤ := by
            rw [eq_top_iff]; intro x _; rw [LinearMap.mem_ker]
            refine Quotient.inductionOn' x fun z => ?_
            change C.diff r (p' + 1) (p' + 1 + 0) (C.pageMk r (p' + 1) (p' + 1 + 0) z) = 0
            rw [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMk_eq_zero_iff]
            have hd0 : C.d (p' + 1 + 0) z.1 = 0 := C.eq_zero_of_mem_F_of_lt (by omega) z.2.2; simp [hd0]
          let imMap : C.E r (p' + 1 - r) (r - 1) →ₗ[ZMod 2] C.E r (p' + 1) 0 :=
            (C.pageCast r (Nat.sub_add_cancel hrle) (by omega)).toLinearMap.comp
              ((C.diff r (p' + 1 - r) (p' + 1 - 1)).comp (C.pageCast r rfl (by omega)).toLinearMap)
          have him : LinearMap.range imMap = C.incomingRange r (p' + 1) (p' + 1 + 0) := by
            unfold FilteredMod2DGA.incomingRange; rw [dif_pos (by omega : r ≤ p' + 1 ∧ 1 ≤ p' + 1 + 0)]
            ext y; simp only [LinearMap.mem_range, imMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            exact ⟨fun ⟨u, hu⟩ => ⟨C.pageCast r rfl (by omega) u, hu⟩,
              fun ⟨u, hu⟩ => ⟨C.pageCast r rfl (by omega) u, by
                have hrfl : ∀ {a b : ℕ} (v : C.Page r a b), C.pageCast r rfl rfl v = v := fun v =>
                  Quotient.inductionOn' v fun _ => by change C.pageCast r rfl rfl (C.pageMk r _ _ _) = _; rw [FilteredMod2DGA.pageCast_mk]; rfl
                simpa [pageCast_trans_eq, hrfl] using hu⟩⟩
          have : Module.Finite (ZMod 2) (C.incomingRange r (p' + 1) (p' + 1 + 0)) := by
            rw [← him]; exact Module.Finite.range imMap
          have : Module.Finite (ZMod 2) (C.E r (p' + 1) 0 ⧸ C.incomingRange r (p' + 1) (p' + 1 + 0)) := by
            let eKer : LinearMap.ker (C.diff r (p' + 1) (p' + 1 + 0)) ≃ₗ[ZMod 2] C.E r (p' + 1) 0 :=
              (LinearEquiv.ofEq _ _ hker_top).trans Submodule.topEquiv
            let eQ : (C.E r (p' + 1) 0 ⧸ C.incomingRange r (p' + 1) (p' + 1 + 0)) ≃ₗ[ZMod 2] C.E (r + 1) (p' + 1) 0 :=
              (Submodule.Quotient.equiv _ _ eKer (by
                ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
                exact ⟨fun ⟨⟨y, _⟩, hy, hxy⟩ => (show y = x from hxy) ▸ hy,
                  fun hx => ⟨⟨x, hker_top.symm ▸ Submodule.mem_top⟩, hx, rfl⟩⟩)).symm.trans
                (C.pageSuccEquiv r (p' + 1) (p' + 1 + 0)).symm
            exact Module.Finite.equiv eQ.symm
          exact Module.Finite.of_submodule_quotient (C.incomingRange r (p' + 1) (p' + 1 + 0))
      have h2 := hdown p' (le_refl p'); rw [show p' + 2 - p' = 2 by omega] at h2
      exact Module.Finite.equiv (eB (p' + 1)).symm

/-- Concrete non-vacuous sanity check: `H^n(K(ℤ/2, 1) ⊗ K(ℤ/2, 1); 𝔽₂)` is finite-dimensional
for every `n : ℕ`. -/
theorem prod_K1_cohomology_finite_sanity (n : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (K1 ⊗ K1) n) := by
  have : ∀ p, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology K1 p) := fun p =>
    Module.Finite.equiv (em1CohomologyEquiv p).symm
  exact prod_cohomology_finite K1 K1 n

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
