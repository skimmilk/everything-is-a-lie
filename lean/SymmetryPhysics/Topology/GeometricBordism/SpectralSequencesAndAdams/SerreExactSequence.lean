/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.FilteredDGASerreExact
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumHofib

/-!
# Serre Exact Sequence in Mod-2 Cohomology for Kan Fibrations

Establishes the mod-2 cohomology Serre exact sequence and transgression-Steenrod commutativity
for every Kan fibration `p : E ⟶ B` over an `(m - 1)`-connected Kan complex `B` (`m ≥ 2`) with
connected fiber `F = kanFiber p b₀` satisfying `H^q(F; 𝔽₂) = 0` for `0 < q < n`:

1. **Topological Serre exact sequence (`serreTransgression`, `serreTransgression_isTransgression`,
   `serreTransgression_unique`, `serreTransgression_sq`, `serre_exact_at_total`,
   `serre_exact_at_fiber`, `serre_exact_at_base`, `cohomology_iso_of_fiber_acyclic`).**
2. **Specialization to `kanHofibR` (`kanHofibR_serre_exact`)** and non-vacuous sanity check.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv
open SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASerre
open SymmetryPhysics.Topology.GeometricBordism.KanSpectrumHofib

namespace SymmetryPhysics.Topology.GeometricBordism.SerreExact

/-! ### 1. Topological Serre Exact Sequence and Steenrod Commutativity -/

section TopologicalSerre

private def cohomologyEquivOfIso {X Y : SSet.{0}} (e : X ≅ Y) (k : ℕ) :
    Mod2CapProduct.Cohomology Y k ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology X k :=
  LinearEquiv.ofLinearMap (Mod2CapProduct.cohomologyMap e.hom k) (Mod2CapProduct.cohomologyMap e.inv k)
    (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun c => by
      change cohomologyMk _ k _ = cohomologyMk _ k c; congr 1; apply Subtype.ext; funext σ
      exact congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋k⦌)) σ))
    (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun c => by
      change cohomologyMk _ k _ = cohomologyMk _ k c; congr 1; apply Subtype.ext; funext σ
      exact congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋k⦌)) σ))

private lemma kanPi_subsingleton_of_iso {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (e : X ≅ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hxy : e.hom.app (op ⦋0⦌) x₀ = y₀)
    {n : ℕ} (hY : Subsingleton (kanPi Y y₀ n)) : Subsingleton (kanPi X x₀ n) := ⟨fun a b => by
  have hyx : e.inv.app (op ⦋0⦌) y₀ = x₀ := by
    rw [← hxy]; exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x₀
  have h1 := congrArg (kanPiMap e.inv hyx n) (hY.elim (kanPiMap e.hom hxy n a) (kanPiMap e.hom hxy n b))
  rw [← kanPiMap_comp, ← kanPiMap_comp] at h1
  have h2 : kanPiMap (𝟙 X) rfl n a = kanPiMap (𝟙 X) rfl n b := by simpa [e.hom_inv_id] using h1
  rwa [kanPiMap_id, kanPiMap_id] at h2⟩

private lemma eilenbergSub_reduced {B : SSet.{0}} (b₀ : B _⦋0⦌) (m : ℕ) :
    ∀ j < m, ∀ σ : (eilenbergSub B b₀ m : SSet.{0}) _⦋j⦌, σ = constSimplex (eilenbergSubBase B b₀ m) j :=
  fun _ hj σ => Subtype.ext (eilenbergSub_eq_const_of_lt hj σ.2)

private lemma eilenbergSub_zero_unique {B : SSet.{0}} (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m)
    (v : (eilenbergSub B b₀ m : SSet.{0}) _⦋0⦌) : v = eilenbergSubBase B b₀ m :=
  (eilenbergSub_reduced b₀ m 0 (by omega) v).trans <| by
    change (eilenbergSub B b₀ m : SSet.{0}).map (⦋0⦌.const ⦋0⦌ 0).op _ = _
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
      show (𝟙 ⦋0⦌).op = 𝟙 (op ⦋0⦌) from rfl]
    exact ConcreteCategory.congr_hom ((eilenbergSub B b₀ m : SSet.{0}).map_id (op ⦋0⦌)) _

private lemma e2_vanish_eilenbergPullback {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m)
    (hF : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (kanFiber p b₀ : SSet.{0}) q))
    (r q : ℕ) (hr : 0 < r) (hq : 0 < q) (hrq : r + q < m + n) :
    Subsingleton ((serreDGA (eilenbergPullbackProj p b₀ m)).E 2 r q) := by
  let p' := eilenbergPullbackProj p b₀ m
  have hF' : ∀ q', 0 < q' → q' < n → Subsingleton (Mod2CapProduct.Cohomology (kanFiber p' (eilenbergSubBase B b₀ m) : SSet.{0}) q') :=
    fun q' hq0 hqn => (cohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) q').toEquiv.subsingleton_congr.mp (hF q' hq0 hqn)
  have h1 : Subsingleton ((serreDGA p').E 1 r q) :=
    if hrm : r < m then e1_vanish_of_lt_m p' (eilenbergSub_reduced b₀ m) hr hrm q
    else e1_vanish_of_fiber_vanish p' (eilenbergSub_zero_unique b₀ hm) (hF' q hq (by omega)) r
  have hsub : Subsingleton (LinearMap.ker ((serreDGA p').diff 1 r (r + q))) := ⟨fun a b => Subtype.ext (h1.elim a.1 b.1)⟩
  let S := Submodule.comap (LinearMap.ker ((serreDGA p').diff 1 r (r + q))).subtype ((serreDGA p').incomingRange 1 r (r + q))
  have : Subsingleton (LinearMap.ker ((serreDGA p').diff 1 r (r + q)) ⧸ S) :=
    ⟨fun a b => Submodule.Quotient.induction_on S a fun u => Submodule.Quotient.induction_on S b fun v =>
      (Submodule.Quotient.eq S).mpr (by rw [hsub.elim u v, sub_self]; exact S.zero_mem)⟩
  exact ((serreDGA p').pageSuccEquiv 1 r (r + q)).toEquiv.subsingleton

private def eilenbergFiberEdgeEquiv {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (serreDGA (eilenbergPullbackProj p b₀ m)).Page 2 0 k ≃ₗ[ZMod 2]
      Mod2CapProduct.Cohomology (fiberSubcomplex (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) k :=
  LinearEquiv.ofBijective (serreFiberEdgeMap (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) k)
    (serreFiberEdgeMap_bijective _ hm (eilenbergSub_reduced b₀ m) k)

private def eilenbergBaseEdgeEquiv {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m) (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌)
    (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0)) (k : ℕ) :
    Mod2CapProduct.Cohomology (eilenbergSub B b₀ m : SSet.{0}) k ≃ₗ[ZMod 2]
      (serreDGA (eilenbergPullbackProj p b₀ m)).E 2 k 0 :=
  let isoK : (kanFiber (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) ≅ (kanFiber p b₀ : SSet.{0}) :=
    eilenbergPullback_fiberIso p b₀ m
  LinearEquiv.ofBijective (serreBaseEdgeMap (eilenbergPullbackProj p b₀ m) 2 k le_rfl)
    (serreBaseEdgeMap_bijective _ (eilenbergSub_zero_unique b₀ hm) (isoK.inv.app (op ⦋0⦌) f₀)
      (kanPi_subsingleton_of_iso isoK (by
        change (isoK.inv ≫ isoK.hom).app (op ⦋0⦌) f₀ = f₀; rw [isoK.inv_hom_id]; rfl) hF0) k)

private def serreDGAEquiv {E' B' : SSet.{0}} (p' : E' ⟶ B') (k : ℕ) :
    (serreDGA p').Cohomology k ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology E' k :=
  normCohomologyEquiv E' k

private lemma baseEdge_comp_serreBaseEdge {E' B' : SSet.{0}} (p' : E' ⟶ B') (k : ℕ)
    (y : Mod2CapProduct.Cohomology B' k) :
    serreDGAEquiv p' k ((serreDGA p').baseEdge k (serreBaseEdgeMap p' 2 k le_rfl y)) =
      Mod2CapProduct.cohomologyMap p' k y := by
  obtain ⟨w, rfl⟩ := (normCohomologyEquiv B' k).surjective y
  refine Submodule.Quotient.induction_on _ w fun η => ?_
  have hbase : serreBaseEdgeMap p' 2 k le_rfl (normCohomologyEquiv B' k (normCohomologyMk B' k η)) =
      (serreDGA p').pageMk 2 k k ⟨normCochainMap p' k η.1, normCochainMap_mem_baseFilt p' k η.1, by
        change normCoboundary E' k (normCochainMap p' k η.1) ∈ baseFilt p' (k + 2) (k + 1)
        rw [← normCochainMap_coboundary, show normCoboundary B' k η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩ := by
    unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  change serreDGAEquiv p' k ((serreDGA p').baseEdge k
    (serreBaseEdgeMap p' 2 k le_rfl (normCohomologyEquiv B' k (normCohomologyMk B' k η)))) = _
  rw [hbase, FilteredMod2DGA.baseEdge_mk]; rfl

private lemma serreFiberEdge_comp_fiberEdge {E' B' : SSet.{0}} (p' : E' ⟶ B') (b₀' : B' _⦋0⦌) (k : ℕ)
    (x : (serreDGA p').Cohomology k) :
    serreFiberEdgeMap p' b₀' k ((serreDGA p').fiberEdge k x) =
      Mod2CapProduct.cohomologyMap (fiberSubcomplex p' b₀').ι k (serreDGAEquiv p' k x) :=
  Submodule.Quotient.induction_on _ x fun _ => rfl

/-- **Serre Transgression Linear Map:** `τ : H^k(F; 𝔽₂) →ₗ H^{k+1}(B; 𝔽₂)` for `1 ≤ k`, `k + 1 < m + n`. -/
def serreTransgression {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m) (hB : ∀ j < m, Subsingleton (kanPi B b₀ j))
    (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0))
    (hF : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (kanFiber p b₀ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) k →ₗ[ZMod 2] Mod2CapProduct.Cohomology B (k + 1) :=
  (eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)).symm.toLinearMap.comp <|
    (eilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)).symm.toLinearMap.comp <|
      (dgaTransgression (serreDGA (eilenbergPullbackProj p b₀ m)) hk
        (fun r q hr hq h => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega))
        (fun r q hr hq h => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega))).comp <|
        (eilenbergFiberEdgeEquiv p b₀ hm k).symm.toLinearMap.comp (cohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k).toLinearMap

section MainTheorems

variable {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
  (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m) (hB : ∀ j < m, Subsingleton (kanPi B b₀ j))
  (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0))
  (hF : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (kanFiber p b₀ : SSet.{0}) q))

include hm hB f₀ hF0 hF

/-- `serreTransgression` satisfies `IsTransgression p b₀ k x (τ x)` for every `x ∈ H^k(F; 𝔽₂)`. -/
theorem serreTransgression_isTransgression {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n)
    (x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) k) :
    IsTransgression p b₀ k x (serreTransgression p b₀ hm hB f₀ hF0 hF hk hkn x) := by
  let p' := eilenbergPullbackProj p b₀ m; let b₀' := eilenbergSubBase B b₀ m; let isoF := eilenbergPullback_fiberIso p b₀ m
  let y := serreTransgression p b₀ hm hB f₀ hF0 hF hk hkn x
  let hvanK := fun r q hr hq (h : r + q = k) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (h : r + q = k + 1) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let eF := fiberPageEquiv (serreDGA p') hk hvanK1; let eB := basePageEquiv (serreDGA p') hk hvanK
  let eFib := eilenbergFiberEdgeEquiv p b₀ hm k; let eBas := eilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)
  obtain ⟨α, hα⟩ := Quotient.exists_rep (eF.symm (eFib.symm (Mod2CapProduct.cohomologyMap isoF.hom k x)))
  change (serreDGA p').pageMk (k + 1) 0 k α = _ at hα
  have hαF : serreFiberEdgeMap p' b₀' k ((serreDGA p').pageMk 2 0 k ⟨α.1, (serreDGA p').Z_antitone_r (by omega) 0 k α.2⟩) =
      Mod2CapProduct.cohomologyMap isoF.hom k x := by
    rw [← fiberPageEquiv_mk (serreDGA p') hk hvanK1 α]
    change eFib (eF ((serreDGA p').pageMk (k + 1) 0 k α)) = _; rw [hα, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hαB : (serreDGA p').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl ((serreDGA p').diff (k + 1) 0 k ((serreDGA p').pageMk (k + 1) 0 k α)) =
      serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (Mod2CapProduct.cohomologyMap (eilenbergSub B b₀ m).ι (k + 1) y) := by
    apply eB.injective
    have hy' : Mod2CapProduct.cohomologyMap (eilenbergSub B b₀ m).ι (k + 1) y =
        eBas.symm (eB ((serreDGA p').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl ((serreDGA p').diff (k + 1) 0 k ((serreDGA p').pageMk (k + 1) 0 k α)))) := by
      change (eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)) ((eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)).symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      change eBas.symm (eB ((serreDGA p').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl
        ((serreDGA p').diff (k + 1) 0 k (eF.symm (eFib.symm (Mod2CapProduct.cohomologyMap isoF.hom k x)))))) = _
      rw [← hα]
    have hbase_comm : ∀ v, eB (serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) v) = eBas v := fun v => by
      obtain ⟨w, rfl⟩ := (normCohomologyEquiv _ (k + 1)).surjective v
      refine Submodule.Quotient.induction_on _ w fun η => ?_
      have h1 : serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η)) =
          (serreDGA p').pageMk (k + 1) (k + 1) (k + 1) ⟨normCochainMap p' (k + 1) η.1, normCochainMap_mem_baseFilt p' (k + 1) η.1, by
            change normCoboundary _ (k + 1) (normCochainMap p' (k + 1) η.1) ∈ baseFilt p' ((k + 1) + (k + 1)) (k + 1 + 1)
            rw [← normCochainMap_coboundary, show normCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩ := by
        unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
      have h2 : eBas (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η)) =
          (serreDGA p').pageMk 2 (k + 1) (k + 1) ⟨normCochainMap p' (k + 1) η.1, normCochainMap_mem_baseFilt p' (k + 1) η.1, by
            change normCoboundary _ (k + 1) (normCochainMap p' (k + 1) η.1) ∈ baseFilt p' ((k + 1) + 2) (k + 1 + 1)
            rw [← normCochainMap_coboundary, show normCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩ := by
        change serreBaseEdgeMap p' 2 (k + 1) le_rfl (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η)) = _
        unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
      change eB (serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η))) =
        eBas (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η))
      rw [h1, h2]; exact basePageEquiv_mk (serreDGA p') hk hvanK _
    rw [hbase_comm, hy', eBas.apply_symm_apply]
  have htr' := isTransgression_of_dga_diff p' b₀' hk α _ hαB; rw [hαF] at htr'
  obtain ⟨rE, _, rB, HB, hrE, _, _, hrB, hHB0, hHB1, hcomm⟩ := eilenbergPullbackRetract p b₀ m hB
  have hrb0 : rB.app (op ⦋0⦌) b₀ = b₀' := ConcreteCategory.congr_hom (NatTrans.congr_app hrB (op ⦋0⦌)) b₀'
  have hfF : isoF.inv ≫ (fiberSubcomplex p' b₀').ι = (fiberSubcomplex p b₀).ι ≫ rE := by
    ext q u; apply Subtype.ext; exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hrE q) (isoF.inv.app q u).1).symm
  have htr := isTransgression_natural rE rB hcomm hrb0 isoF.inv hfF htr'
  have hx : Mod2CapProduct.cohomologyMap isoF.inv k (Mod2CapProduct.cohomologyMap isoF.hom k x) = x := Submodule.Quotient.induction_on _ x fun _ => rfl
  have hy : Mod2CapProduct.cohomologyMap rB (k + 1) (Mod2CapProduct.cohomologyMap (eilenbergSub B b₀ m).ι (k + 1) y) = y := by
    have hcomp : Mod2CapProduct.cohomologyMap rB (k + 1) (Mod2CapProduct.cohomologyMap (eilenbergSub B b₀ m).ι (k + 1) y) =
        Mod2CapProduct.cohomologyMap (rB ≫ (eilenbergSub B b₀ m).ι) (k + 1) y := Submodule.Quotient.induction_on _ y fun _ => rfl
    rw [hcomp]
    have hht := congrArg (fun f => f y) (cohomologyMap_eq_of_homotopy
      { h := HB, h₀ := hHB0, h₁ := hHB1, rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim } (k + 1))
    exact hht.symm.trans (Submodule.Quotient.induction_on _ y fun _ => rfl)
  rwa [hx, hy] at htr

/-- **Uniqueness of Serre transgression:** every `IsTransgression p b₀ k x y` forces `y = τ x`. -/
theorem serreTransgression_unique {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n)
    {x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) k}
    {y : Mod2CapProduct.Cohomology B (k + 1)} (htr : IsTransgression p b₀ k x y) :
    y = serreTransgression p b₀ hm hB f₀ hF0 hF hk hkn x := by
  let p' := eilenbergPullbackProj p b₀ m; let isoF := eilenbergPullback_fiberIso p b₀ m
  have htr' := isTransgression_natural (eilenbergPullback p b₀ m).ι (eilenbergSub B b₀ m).ι
    (eilenbergPullbackProj_comm p b₀ m).symm rfl isoF.hom (by ext _ _; rfl) htr
  obtain ⟨α, hαF, hαB⟩ := htr'.serre_transgressive hk
  let hvanK := fun r q hr hq (h : r + q = k) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (h : r + q = k + 1) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let eF := fiberPageEquiv (serreDGA p') hk hvanK1; let eB := basePageEquiv (serreDGA p') hk hvanK
  let eFib := eilenbergFiberEdgeEquiv p b₀ hm k; let eBas := eilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)
  apply (eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)).injective
  change Mod2CapProduct.cohomologyMap (eilenbergSub B b₀ m).ι (k + 1) y =
    (eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)) ((eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)).symm _)
  rw [LinearEquiv.apply_symm_apply]; apply eBas.injective
  change eBas (Mod2CapProduct.cohomologyMap (eilenbergSub B b₀ m).ι (k + 1) y) =
    eBas (eBas.symm (eB ((serreDGA p').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl
      ((serreDGA p').diff (k + 1) 0 k (eF.symm (eFib.symm (Mod2CapProduct.cohomologyMap isoF.hom k x)))))))
  rw [eBas.apply_symm_apply]
  have hbase_comm : ∀ v, eB (serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) v) = eBas v := fun v => by
    obtain ⟨w, rfl⟩ := (normCohomologyEquiv _ (k + 1)).surjective v
    refine Submodule.Quotient.induction_on _ w fun η => ?_
    have h1 : serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η)) =
        (serreDGA p').pageMk (k + 1) (k + 1) (k + 1) ⟨normCochainMap p' (k + 1) η.1, normCochainMap_mem_baseFilt p' (k + 1) η.1, by
          change normCoboundary _ (k + 1) (normCochainMap p' (k + 1) η.1) ∈ baseFilt p' ((k + 1) + (k + 1)) (k + 1 + 1)
          rw [← normCochainMap_coboundary, show normCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩ := by
      unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
    have h2 : eBas (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η)) =
        (serreDGA p').pageMk 2 (k + 1) (k + 1) ⟨normCochainMap p' (k + 1) η.1, normCochainMap_mem_baseFilt p' (k + 1) η.1, by
          change normCoboundary _ (k + 1) (normCochainMap p' (k + 1) η.1) ∈ baseFilt p' ((k + 1) + 2) (k + 1 + 1)
          rw [← normCochainMap_coboundary, show normCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩ := by
      change serreBaseEdgeMap p' 2 (k + 1) le_rfl (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η)) = _
      unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
    change eB (serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η))) =
      eBas (normCohomologyEquiv _ (k + 1) (normCohomologyMk _ (k + 1) η))
    rw [h1, h2]; exact basePageEquiv_mk (serreDGA p') hk hvanK _
  have hαeq : eF.symm (eFib.symm (Mod2CapProduct.cohomologyMap isoF.hom k x)) = (serreDGA p').pageMk (k + 1) 0 k α := by
    apply eF.injective; rw [LinearEquiv.apply_symm_apply, fiberPageEquiv_mk]; apply eFib.injective
    rw [LinearEquiv.apply_symm_apply]; exact hαF.symm
  rw [hαeq, hαB, hbase_comm]

/-- **Steenrod square commutativity of Serre transgression:** `τ(Sq^i x) = Sq^i(τ x)`. -/
theorem serreTransgression_sq {k i : ℕ} (hk : 1 ≤ k) (hkin : k + i + 1 < m + n)
    (x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) k) :
    serreTransgression p b₀ hm hB f₀ hF0 hF (by omega : 1 ≤ k + i) hkin (ssetSq _ k i x) =
      TransgressionSS.cohomologyCast B (by omega : (k + 1) + i = (k + i) + 1)
        (ssetSq B (k + 1) i (serreTransgression p b₀ hm hB f₀ hF0 hF hk (by omega) x)) :=
  (serreTransgression_unique p b₀ hm hB f₀ hF0 hF (by omega) hkin
    ((serreTransgression_isTransgression p b₀ hm hB f₀ hF0 hF hk (by omega) x).sq i)).symm

/-- **Serre exactness at `H^k(E; 𝔽₂)`:** `im(p^*) = ker(i^*)` for `1 ≤ k < m + n`. -/
theorem serre_exact_at_total {k : ℕ} (hk : 1 ≤ k) (hkn : k < m + n) :
    LinearMap.range (Mod2CapProduct.cohomologyMap p k) =
      LinearMap.ker (Mod2CapProduct.cohomologyMap (fiberSubcomplex p b₀).ι k) := by
  let p' := eilenbergPullbackProj p b₀ m; let b₀' := eilenbergSubBase B b₀ m
  let eE := eilenbergPullback_cohomologyEquiv p b₀ m hB k; let eB := eilenbergBase_cohomologyEquiv b₀ m hB k
  let eN := serreDGAEquiv p' k
  let eFiso := cohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k
  let eFib := eilenbergFiberEdgeEquiv p b₀ hm k; let eBas := eilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 k
  have hdga := dga_exact_at_total (serreDGA p') hk (fun r hr hrk =>
    e2_vanish_eilenbergPullback p b₀ hm hF r (k - r) hr (by omega) (by omega))
  ext x; constructor
  · rintro ⟨y, rfl⟩
    have hpE : eE (Mod2CapProduct.cohomologyMap p k y) = Mod2CapProduct.cohomologyMap p' k (eB y) := Submodule.Quotient.induction_on _ y fun _ => rfl
    have hmem : ((serreDGA p').baseEdge k) (eBas (eB y)) = eN.symm (eE (Mod2CapProduct.cohomologyMap p k y)) :=
      eN.injective (by rw [LinearEquiv.apply_symm_apply, hpE]; exact baseEdge_comp_serreBaseEdge p' k (eB y))
    have hker : (serreDGA p').fiberEdge k (eN.symm (eE (Mod2CapProduct.cohomologyMap p k y))) = 0 := by
      have : eN.symm (eE (Mod2CapProduct.cohomologyMap p k y)) ∈ LinearMap.range ((serreDGA p').baseEdge k) :=
        ⟨eBas (eB y), hmem⟩
      rw [hdga] at this; exact this
    have hfi := (congrArg (serreFiberEdgeMap p' b₀' k) hker).trans (map_zero _)
    rw [serreFiberEdge_comp_fiberEdge, LinearEquiv.apply_symm_apply] at hfi
    rw [LinearMap.mem_ker]; apply eFiso.injective; rw [map_zero]
    have hfi' : eFiso (Mod2CapProduct.cohomologyMap (fiberSubcomplex p b₀).ι k (Mod2CapProduct.cohomologyMap p k y)) =
        Mod2CapProduct.cohomologyMap (fiberSubcomplex p' b₀').ι k (eE (Mod2CapProduct.cohomologyMap p k y)) :=
      Submodule.Quotient.induction_on _ y fun _ => rfl
    exact hfi'.trans hfi
  · intro hx; rw [LinearMap.mem_ker] at hx
    have hfi : serreFiberEdgeMap p' b₀' k ((serreDGA p').fiberEdge k (eN.symm (eE x))) = 0 := by
      rw [serreFiberEdge_comp_fiberEdge, LinearEquiv.apply_symm_apply]
      rw [show Mod2CapProduct.cohomologyMap (fiberSubcomplex p' b₀').ι k (eE x) =
        eFiso (Mod2CapProduct.cohomologyMap (fiberSubcomplex p b₀).ι k x) from Submodule.Quotient.induction_on _ x fun _ => rfl, hx, map_zero]
    have hker : eN.symm (eE x) ∈ LinearMap.ker ((serreDGA p').fiberEdge k) :=
      eFib.injective (hfi.trans (map_zero _).symm)
    rw [← hdga] at hker; rcases hker with ⟨z, hz⟩; obtain ⟨y', rfl⟩ := eBas.surjective z
    refine ⟨eB.symm y', eE.injective ?_⟩
    have hpE : eE (Mod2CapProduct.cohomologyMap p k (eB.symm y')) = Mod2CapProduct.cohomologyMap p' k y' := by
      have h1 : eE (Mod2CapProduct.cohomologyMap p k (eB.symm y')) = Mod2CapProduct.cohomologyMap p' k (eB (eB.symm y')) :=
        Submodule.Quotient.induction_on _ (eB.symm y') fun _ => rfl
      rw [h1, LinearEquiv.apply_symm_apply]
    rw [hpE, ← baseEdge_comp_serreBaseEdge p' k y']; exact (congrArg eN hz).trans (eN.apply_symm_apply _)

/-- **Serre exactness at `H^k(F; 𝔽₂)`:** `im(i^*) = ker(τ)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem serre_exact_at_fiber {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    LinearMap.range (Mod2CapProduct.cohomologyMap (fiberSubcomplex p b₀).ι k) =
      LinearMap.ker (serreTransgression p b₀ hm hB f₀ hF0 hF hk hkn) := by
  let p' := eilenbergPullbackProj p b₀ m; let b₀' := eilenbergSubBase B b₀ m
  let eE := eilenbergPullback_cohomologyEquiv p b₀ m hB k; let eB := eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)
  let eN := serreDGAEquiv p' k
  let eFiso := cohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k
  let eFib := eilenbergFiberEdgeEquiv p b₀ hm k; let eBas := eilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)
  let hvanK := fun r q hr hq (h : r + q = k) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (h : r + q = k + 1) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  have hdga := dga_exact_at_fiber (serreDGA p') hk hvanK hvanK1
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  have hker_iff : serreTransgression p b₀ hm hB f₀ hF0 hF hk hkn x = 0 ↔
      eFib.symm (eFiso x) ∈ LinearMap.ker (dgaTransgression (serreDGA p') hk hvanK hvanK1) := by
    change eB.symm (eBas.symm (dgaTransgression (serreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso x)))) = 0 ↔ _
    simp only [LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]
  rw [hker_iff, ← hdga, LinearMap.mem_range]; constructor
  · rintro ⟨u, rfl⟩; refine ⟨eN.symm (eE u), eFib.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]; change serreFiberEdgeMap p' b₀' k ((serreDGA p').fiberEdge k (eN.symm (eE u))) = _
    rw [serreFiberEdge_comp_fiberEdge, LinearEquiv.apply_symm_apply]; exact Submodule.Quotient.induction_on _ u fun _ => rfl
  · rintro ⟨w, hw⟩; refine ⟨eE.symm (eN w), eFiso.injective ?_⟩
    have h1 : serreFiberEdgeMap p' b₀' k ((serreDGA p').fiberEdge k w) = eFiso x := by
      have := congrArg eFib hw; rwa [LinearEquiv.apply_symm_apply] at this
    rw [serreFiberEdge_comp_fiberEdge] at h1
    have h2 : eFiso (Mod2CapProduct.cohomologyMap (fiberSubcomplex p b₀).ι k (eE.symm (eN w))) =
        Mod2CapProduct.cohomologyMap (fiberSubcomplex p' b₀').ι k (eE (eE.symm (eN w))) :=
      Submodule.Quotient.induction_on _ (eE.symm (eN w)) fun _ => rfl
    rw [h2, LinearEquiv.apply_symm_apply, h1]

/-- **Serre exactness at `H^{k+1}(B; 𝔽₂)`:** `ker(p^*) = im(τ)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem serre_exact_at_base {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    LinearMap.ker (Mod2CapProduct.cohomologyMap p (k + 1)) =
      LinearMap.range (serreTransgression p b₀ hm hB f₀ hF0 hF hk hkn) := by
  let p' := eilenbergPullbackProj p b₀ m
  let eE := eilenbergPullback_cohomologyEquiv p b₀ m hB (k + 1); let eB := eilenbergBase_cohomologyEquiv b₀ m hB (k + 1)
  let eN := serreDGAEquiv p' (k + 1)
  let eFiso := cohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k
  let eFib := eilenbergFiberEdgeEquiv p b₀ hm k; let eBas := eilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)
  let hvanK := fun r q hr hq (h : r + q = k) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (h : r + q = k + 1) => e2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  have hdga := dga_exact_at_base (serreDGA p') hk hvanK hvanK1
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  have hp_iff : Mod2CapProduct.cohomologyMap p (k + 1) y = 0 ↔
      eBas (eB y) ∈ LinearMap.ker ((serreDGA p').baseEdge (k + 1)) := by
    rw [LinearMap.mem_ker]
    have h1 : eN ((serreDGA p').baseEdge (k + 1) (eBas (eB y))) = eE (Mod2CapProduct.cohomologyMap p (k + 1) y) := by
      have h2 : Mod2CapProduct.cohomologyMap p' (k + 1) (eB y) = eE (Mod2CapProduct.cohomologyMap p (k + 1) y) :=
        Submodule.Quotient.induction_on _ y fun _ => rfl
      exact (baseEdge_comp_serreBaseEdge p' (k + 1) (eB y)).trans h2
    rw [← eE.map_eq_zero_iff, ← h1, eN.map_eq_zero_iff]
  rw [hp_iff, hdga, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨eFiso.symm (eFib z), eB.injective (eBas.injective ?_)⟩
    change eBas (eB (eB.symm (eBas.symm (dgaTransgression (serreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso (eFiso.symm (eFib z)))))))) = _
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]; exact hz
  · rintro ⟨x, rfl⟩; refine ⟨eFib.symm (eFiso x), ?_⟩
    change dgaTransgression (serreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso x)) =
      eBas (eB (eB.symm (eBas.symm (dgaTransgression (serreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso x))))))
    simp only [LinearEquiv.apply_symm_apply]

end MainTheorems

/-- **Mod-2 Acyclic-Fiber Isomorphism:** if `B` is simply connected and the fiber `F = kanFiber p b₀`
is connected with `H^q(F; 𝔽₂) = 0` for all `q > 0`, then `p^* : H^k(B; 𝔽₂) →ₗ H^k(E; 𝔽₂)` is
bijective for every `k ≥ 1`. -/
theorem cohomology_iso_of_fiber_acyclic {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) (hB : ∀ j < 2, Subsingleton (kanPi B b₀ j))
    (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0))
    (hF : ∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (kanFiber p b₀ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) : Function.Bijective (Mod2CapProduct.cohomologyMap p k) := by
  have hsurj : Function.Surjective (Mod2CapProduct.cohomologyMap p k) := fun x => by
    have hx : x ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (fiberSubcomplex p b₀).ι k) := by
      rw [LinearMap.mem_ker]; exact (hF k hk).elim _ 0
    rw [← serre_exact_at_total p b₀ le_rfl hB f₀ hF0 (fun q hq _ => hF q hq) hk (n := k) (by omega)] at hx; exact hx
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy => ?_), hsurj⟩
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      exact ((simpCohomologyZMod2Equiv B 1).toEquiv.subsingleton_congr.mp
        (hurewicz_cohomology_vanish (ZMod 2) b₀ (by omega) (by omega) hB)).elim y 0
    | succ k'' =>
      rw [serre_exact_at_base p b₀ le_rfl hB f₀ hF0 (fun q hq _ => hF q hq) (k := k'' + 1) (by omega) (n := k'' + 2) (by omega)] at hy
      rcases hy with ⟨x, rfl⟩
      have hx0 : x = 0 := (hF (k'' + 1) (by omega)).elim x 0
      rw [hx0, map_zero]; exact Submodule.zero_mem _

end TopologicalSerre

/-! ### 2. Specialization to `kanHofibR` and Sanity Check -/

section KanHofibRSerre

/-- **Serre exact sequence for `kanHofibR f y₀`:** exact sequence
`H^k(X) → H^k(kanHofibR f y₀) → H^k(Ω_R Y) --τ--> H^{k+1}(X)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem kanHofibR_serre_exact {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {m n : ℕ} (hm : 2 ≤ m) (hX : ∀ j < m, Subsingleton (kanPi X x₀ j))
    (hL0 : Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) 0))
    (hL : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR Y y₀) q))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    ∃ τ : Mod2CapProduct.Cohomology (kanLoopSpaceR Y y₀) k →ₗ[ZMod 2] Mod2CapProduct.Cohomology X (k + 1),
      LinearMap.range (Mod2CapProduct.cohomologyMap (kanHofibRProj f y₀) k) =
        LinearMap.ker (Mod2CapProduct.cohomologyMap (kanHofibRFiberIncl f hfx) k) ∧
      LinearMap.range (Mod2CapProduct.cohomologyMap (kanHofibRFiberIncl f hfx) k) = LinearMap.ker τ ∧
      LinearMap.ker (Mod2CapProduct.cohomologyMap (kanHofibRProj f y₀) (k + 1)) = LinearMap.range τ := by
  let iso := kanLoopRIsoHofibRFiber f hfx
  let f₀ : (kanFiber (kanHofibRProj f y₀) x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase Y y₀)
  have hF0 : Subsingleton (kanPi (kanFiber (kanHofibRProj f y₀) x₀) f₀ 0) :=
    kanPi_subsingleton_of_iso iso.symm (by
      change (iso.hom ≫ iso.inv).app (op ⦋0⦌) (kanLoopRBase Y y₀) = _; rw [iso.hom_inv_id]; rfl) hL0
  have hF : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (kanFiber (kanHofibRProj f y₀) x₀ : SSet.{0}) q) :=
    fun q hq0 hqn => (cohomologyEquivOfIso iso q).toEquiv.subsingleton_congr.mpr (hL q hq0 hqn)
  let eL : Mod2CapProduct.Cohomology (fiberSubcomplex (kanHofibRProj f y₀) x₀ : SSet.{0}) k ≃ₗ[ZMod 2]
      Mod2CapProduct.Cohomology (kanLoopSpaceR Y y₀) k := cohomologyEquivOfIso iso k
  have hcomp_incl : Mod2CapProduct.cohomologyMap (kanHofibRFiberIncl f hfx) k =
      eL.toLinearMap.comp (Mod2CapProduct.cohomologyMap (fiberSubcomplex (kanHofibRProj f y₀) x₀).ι k) :=
    LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun _ => rfl
  let τ₀ := serreTransgression (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk hkn
  refine ⟨τ₀.comp eL.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [serre_exact_at_total (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk (by omega), hcomp_incl]; ext u; simp [LinearMap.mem_ker]
  · rw [hcomp_incl, LinearMap.range_comp, serre_exact_at_fiber (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk hkn]
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, huv⟩ => by rw [← huv, LinearEquiv.symm_apply_apply]; exact hu, fun hv => ⟨eL.symm v, hv, LinearEquiv.apply_symm_apply _ _⟩⟩
  · rw [serre_exact_at_base (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk hkn]
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu⟩ => ⟨eL u, by rw [LinearEquiv.symm_apply_apply]; exact hu⟩, fun ⟨v, hv⟩ => ⟨eL.symm v, hv⟩⟩

/-- Concrete non-vacuous sanity check: `cohomology_iso_of_fiber_acyclic` gives an isomorphism
`H^k(K(𝔽₂, 2); 𝔽₂) ≃ₗ H^k(K(𝔽₂, 2) ⊗ Δ[0]; 𝔽₂)` for all `k ≥ 1` (nontrivial at `k = 2`). -/
theorem serreExactSequence_sanity (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (fst (simplicialEM (ZMod 2) 2) (Δ[0] : SSet.{0})) k) := by
  let B := simplicialEM (ZMod 2) 2; let b₀ := simplicialEMBase (ZMod 2) 2
  let d₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hsub0 : ∀ (r : ℕ) (x y : (Δ[0] : SSet.{0}) _⦋r⦌), x = y := fun _ x y =>
    stdSimplex.objEquiv.injective (by
      ext a
      have hx : ((stdSimplex.objEquiv x).toOrderHom a).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x).toOrderHom a).2)
      have hy : ((stdSimplex.objEquiv y).toOrderHom a).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv y).toOrderHom a).2)
      exact hx.trans hy.symm)
  have : HomotopicalAlgebra.Fibration (fst B (Δ[0] : SSet.{0})) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨r, ⟨i⟩⟩ := h
    refine ⟨fun {u v} huv => ⟨⟨⟨lift v (SSet.const d₀), ?_, by simp⟩⟩⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]; exact huv.w.symm
    · ext
  have hB : ∀ j < 2, Subsingleton (kanPi B b₀ j) := fun _ hj => kanPi_simplicialEM_ne (ZMod 2) (by omega)
  let f₀ : (kanFiber (fst B (Δ[0] : SSet.{0})) b₀ : SSet.{0}) _⦋0⦌ :=
    ⟨(b₀, d₀), (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩
  have hFsub : ∀ (r : ℕ) (x y : (kanFiber (fst B (Δ[0] : SSet.{0})) b₀ : SSet.{0}) _⦋r⦌), x = y := fun _ x y => by
    apply Subtype.ext; refine Prod.ext ?_ (hsub0 _ _ _)
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp x.2 with ⟨φx, hφx⟩
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp y.2 with ⟨φy, hφy⟩
    have hφ : φx = φy := by
      ext a
      have hx : (φx.toOrderHom a).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φx.toOrderHom a).2)
      have hy : (φy.toOrderHom a).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φy.toOrderHom a).2)
      exact hx.trans hy.symm
    change (fst B (Δ[0] : SSet.{0})).app _ x.1 = (fst B (Δ[0] : SSet.{0})).app _ y.1; rw [← hφx, ← hφy, hφ]
  have hFpi : ∀ j, Subsingleton (kanPi (kanFiber (fst B (Δ[0] : SSet.{0})) b₀) f₀ j) := fun j => ⟨fun a b => by
    dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
    congr 1; apply RelativeMorphism.ext; ext q x; exact hFsub _ _ _⟩
  have hF : ∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (kanFiber (fst B (Δ[0] : SSet.{0})) b₀ : SSet.{0}) q) := fun q hq =>
    (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) f₀ hq (Nat.lt_succ_self q) (fun j _ => hFpi j))
  exact cohomology_iso_of_fiber_acyclic (fst B (Δ[0] : SSet.{0})) b₀ hB f₀ (hFpi 0) hF hk

end KanHofibRSerre

end SymmetryPhysics.Topology.GeometricBordism.SerreExact
