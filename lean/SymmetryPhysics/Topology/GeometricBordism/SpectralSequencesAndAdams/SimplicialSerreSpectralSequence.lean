/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreMul

/-!
# Multiplicative Mod-2 Simplicial Serre Spectral Sequence

Assembles `serreE2Equiv`, multiplicativity `serreE2Equiv_mul`, edge homomorphisms
`serreBaseEdge_eq_cohomologyMap` and `serreFiberEdge_eq_cohomologyMap`, base-line naturality
`mapPage_e2_base`, degree-1 exactness `serre_d2_injective_kills_H2`, and a sanity check on
`Δ[0] ⊗ K(ℤ/2, 1) ⟶ Δ[0]`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. `E_2` Page Identification `serreE2Equiv` -/

private lemma zmod2_equiv_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (hV : Module.finrank (ZMod 2) V ≤ 1) : Subsingleton V ∨ Nonempty (ZMod 2 ≃ₗ[ZMod 2] V) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; rcases finrank_le_one_iff.mp hV with ⟨w, hw⟩
  by_cases hw0 : w = 0
  · refine Or.inl ⟨fun x y => ?_⟩; rcases hw x with ⟨cx, rfl⟩; rcases hw y with ⟨cy, rfl⟩; simp [hw0]
  · refine Or.inr ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod 2) V w) ⟨fun a b hab => ?_, hw⟩⟩
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr hab)).resolve_right hw0)

/-- Identification of normalized `r`-cochains on `B` with functions on non-degenerate `r`-simplices. -/
def normCochainFunEquiv (B : SSet.{0}) (r : ℕ) : NormCochain B r ≃ₗ[ZMod 2] (B.nonDegenerate r → ZMod 2) where
  toFun α b := α.1 b.1
  invFun f := ⟨fun σ => if h : σ ∈ B.nonDegenerate r then f ⟨σ, h⟩ else 0,
    fun σ hdeg => dif_neg (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not])⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv α := Subtype.ext <| funext fun σ => by
    dsimp only; by_cases h : σ ∈ B.nonDegenerate r
    · exact dif_pos h
    · rw [dif_neg h]; exact (α.2 σ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at h)).symm
  right_inv f := funext fun b => dif_pos b.2

private lemma normCochainFunEquiv_apply_symm {B : SSet.{0}} {r : ℕ} (f : B.nonDegenerate r → ZMod 2) (b : B.nonDegenerate r) :
    ((normCochainFunEquiv B r).symm f).1 b.1 = f b := dif_pos b.2

/-- Bilinear map embedding `NormCochain B r × NormCohomology F q` into `(serreDGA p).E 1 r q`. -/
def e1OfNormCochain {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ) :
    NormCochain B r →ₗ[ZMod 2] NormCohomology F q →ₗ[ZMod 2] (serreDGA p).E 1 r q where
  toFun α :=
    { toFun := fun v => (e1FunEquiv T r q).symm (fun b => α.1 b.1 • v)
      map_add' := fun _ _ => (e1FunEquiv T r q).injective <| funext fun _ => by simp only [map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, smul_add]
      map_smul' := fun _ _ => (e1FunEquiv T r q).injective <| funext fun _ => by simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply]; exact smul_comm _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => (e1FunEquiv T r q).injective <| funext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, Submodule.coe_add, add_smul]
  map_smul' _ _ := LinearMap.ext fun _ => (e1FunEquiv T r q).injective <| funext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, SetLike.val_smul, smul_eq_mul, mul_smul]

lemma e1OfNormCochain_dPage {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1) (α : NormCochain B r) (v : NormCohomology F q) :
    (serreDGA p).dPage 1 r q (by omega) (e1OfNormCochain T r q α v) = e1OfNormCochain T (r + 1) q (normCoboundary B r α) v := by
  apply (e1FunEquiv T (r + 1) q).injective; funext b; rw [e1FunEquiv_d1 T r q hF]
  simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  change (∑ i : Fin (r + 2), if hi : B.δ i b.1 ∈ B.nonDegenerate r then α.1 (B.δ i b.1) • v else 0) = (∑ i : Fin (r + 2), α.1 (B.δ i b.1)) • v
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
  · rw [dif_pos hi]
  · rw [dif_neg hi, α.2 _ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hi), zero_smul]

lemma e1OfNormCochain_mul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q₁)] (hF₁ : Module.finrank (ZMod 2) (NormCohomology F q₁) ≤ 1)
    [Module.Finite (ZMod 2) (NormCohomology F q₂)] (hF₂ : Module.finrank (ZMod 2) (NormCohomology F q₂) ≤ 1)
    (α₁ : NormCochain B r₁) (v₁ : NormCohomology F q₁) (α₂ : NormCochain B r₂) (v₂ : NormCohomology F q₂) :
    (serreDGA p).eMul 1 (e1OfNormCochain T r₁ q₁ α₁ v₁) (e1OfNormCochain T r₂ q₂ α₂ v₂) =
      e1OfNormCochain T (r₁ + r₂) (q₁ + q₂) (normCup B α₁ α₂) (normCohomologyCup F v₁ v₂) := by
  apply (e1FunEquiv T (r₁ + r₂) (q₁ + q₂)).injective; funext b; rw [e1FunEquiv_mul T r₁ q₁ r₂ q₂ hF₁ hF₂]
  simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  change (if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then
      if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then normCohomologyCup F (α₁.1 _ • v₁) (α₂.1 _ • v₂) else 0 else 0) =
    (α₁.1 (B.map (frontFace r₁ r₂).op b.1) * α₂.1 (B.map (backFace r₁ r₂).op b.1)) • normCohomologyCup F v₁ v₂
  by_cases h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁
  · by_cases h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂
    · rw [dif_pos h₁, dif_pos h₂, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    · rw [dif_pos h₁, dif_neg h₂, α₂.2 _ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at h₂), mul_zero, zero_smul]
  · rw [dif_neg h₁, α₁.2 _ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at h₁), zero_mul, zero_smul]

private lemma mem_ker_diff1_iff {E B : SSet.{0}} {p : E ⟶ B} {r q : ℕ} (x : (serreDGA p).E 1 r q) :
    x ∈ LinearMap.ker ((serreDGA p).diff 1 r (r + q)) ↔ (serreDGA p).dPage 1 r q (by omega) x = 0 := by
  simp only [LinearMap.mem_ker, FilteredMod2DGA.dPage, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]

private lemma mem_incomingRange1_dga {C : FilteredMod2DGA.{0}} {r q : ℕ} (x : C.E 1 r q) :
    x ∈ C.incomingRange 1 r (r + q) ↔
      match r with
      | 0 => x = 0
      | r' + 1 => ∃ y : C.E 1 r' q, C.dPage 1 r' q (by omega) y = x := by
  cases r with
  | zero => unfold FilteredMod2DGA.incomingRange; rw [dif_neg (by omega), Submodule.mem_bot]
  | succ r' =>
    unfold FilteredMod2DGA.incomingRange; rw [dif_pos (by omega : 1 ≤ r' + 1 ∧ 1 ≤ r' + 1 + q)]
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy⟩ => ⟨C.pageCast 1 (by omega) (by omega) y, by
        change C.pageCast 1 rfl (by omega) (C.diff 1 r' (r' + q) (C.pageCast 1 (by omega) (by omega) y)) = x
        rw [pageCast_diff_eq, pageCast_trans_eq]; exact hy⟩,
      fun ⟨y, hy⟩ => ⟨C.pageCast 1 (by omega) (by omega) y, by rw [pageCast_diff_eq, pageCast_trans_eq]; exact hy⟩⟩

private def toE2 (C : FilteredMod2DGA.{0}) (r q : ℕ) : LinearMap.ker (C.diff 1 r (r + q)) →ₗ[ZMod 2] C.E 2 r q :=
  (C.pageSuccEquiv 1 r (r + q)).symm.toLinearMap.comp
    (Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))).mkQ

private def e1OfCocycleKer {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1) :
    normCocycles B r →ₗ[ZMod 2] NormCohomology F q →ₗ[ZMod 2] LinearMap.ker ((serreDGA p).diff 1 r (r + q)) where
  toFun α := (e1OfNormCochain T r q α.1).codRestrict (LinearMap.ker ((serreDGA p).diff 1 r (r + q))) fun _ =>
    (mem_ker_diff1_iff _).mpr <| by rw [e1OfNormCochain_dPage T r q hF, show normCoboundary B r α.1 = 0 from α.2, map_zero, LinearMap.zero_apply]
  map_add' α₁ α₂ := LinearMap.ext fun v => Subtype.ext <| by
    change e1OfNormCochain T r q (α₁.1 + α₂.1) v = e1OfNormCochain T r q α₁.1 v + e1OfNormCochain T r q α₂.1 v
    rw [map_add, LinearMap.add_apply]
  map_smul' c α := LinearMap.ext fun v => Subtype.ext <| by
    change e1OfNormCochain T r q (c • α.1) v = c • e1OfNormCochain T r q α.1 v
    rw [map_smul, LinearMap.smul_apply]

/-- Canonical basis-free map `NormCohomology B r ⊗[ZMod 2] NormCohomology F q →ₗ (serreDGA p).E 2 r q`. -/
def e2FromNormTensor {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1) :
    NormCohomology B r ⊗[ZMod 2] NormCohomology F q →ₗ[ZMod 2] (serreDGA p).E 2 r q :=
  let fCoc := (LinearMap.llcomp (ZMod 2) (NormCohomology F q) _ _ (toE2 (serreDGA p) r q)).comp (e1OfCocycleKer T r q hF)
  TensorProduct.lift <| Submodule.liftQ (normCoboundaries B r) fCoc fun α hα => LinearMap.ext fun v => by
    change ((serreDGA p).pageSuccEquiv 1 r (r + q)).symm ((Submodule.comap _ ((serreDGA p).incomingRange 1 r (r + q))).mkQ _) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change e1OfNormCochain T r q α.1 v ∈ (serreDGA p).incomingRange 1 r (r + q); rw [mem_incomingRange1_dga]
    cases r with
    | zero => rw [normCoboundaries, Submodule.mem_bot] at hα; rw [show α.1 = 0 from congrArg Subtype.val hα, map_zero, LinearMap.zero_apply]
    | succ r' => rcases hα with ⟨β, hβ⟩; exact ⟨e1OfNormCochain T r' q β v, by rw [e1OfNormCochain_dPage T r' q hF]; exact congrArg (fun x => e1OfNormCochain T (r' + 1) q x v) (congrArg Subtype.val hβ)⟩

lemma pageSuccEquiv_e2FromNormTensor_tmul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (α : normCocycles B r) (v : NormCohomology F q) :
    (serreDGA p).pageSuccEquiv 1 r (r + q) (e2FromNormTensor T r q hF (normCohomologyMk B r α ⊗ₜ v)) =
      (Submodule.comap (LinearMap.ker ((serreDGA p).diff 1 r (r + q))).subtype ((serreDGA p).incomingRange 1 r (r + q))).mkQ
        ⟨e1OfNormCochain T r q α.1 v, (mem_ker_diff1_iff _).mpr <| by
          rw [e1OfNormCochain_dPage T r q hF, show normCoboundary B r α.1 = 0 from α.2, map_zero, LinearMap.zero_apply]⟩ := by
  change (serreDGA p).pageSuccEquiv 1 r (r + q) (((serreDGA p).pageSuccEquiv 1 r (r + q)).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

lemma e2FromNormTensor_bijective {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1) :
    Function.Bijective (e2FromNormTensor T r q hF) := by
  rcases zmod2_equiv_of_finrank_le_one hF with hsub | hne
  · have : Subsingleton (NormCohomology B r ⊗[ZMod 2] NormCohomology F q) := ⟨fun a b => by
      have hz : ∀ t : NormCohomology B r ⊗[ZMod 2] NormCohomology F q, t = 0 := fun t =>
        TensorProduct.induction_on t rfl (fun _ v => by rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]) (fun _ _ ha hb => by rw [ha, hb, add_zero])
      rw [hz a, hz b]⟩
    have : Subsingleton ((serreDGA p).E 1 r q) := (e1FunEquiv T r q).toEquiv.subsingleton
    have : Subsingleton ((serreDGA p).E 2 r q) := ((serreDGA p).pageSuccEquiv 1 r (r + q)).toEquiv.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨eV⟩ := hne; let v₀ : NormCohomology F q := eV 1
    have hv₀ : v₀ ≠ 0 := fun h => one_ne_zero (eV.injective (h.trans (map_zero eV).symm))
    have hrep : ∀ t : NormCohomology B r ⊗[ZMod 2] NormCohomology F q, ∃ x : NormCohomology B r, t = x ⊗ₜ v₀ := fun t =>
      TensorProduct.induction_on t ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
        (fun x v => ⟨eV.symm v • x, by
          have hv : v = eV (eV.symm v) := (eV.apply_symm_apply v).symm
          have hc : eV.symm v = 0 ∨ eV.symm v = 1 := by
            have hlt := (eV.symm v).val_lt
            by_cases h0 : (eV.symm v).val = 0
            · left; exact ZMod.val_injective 2 h0
            · right; exact ZMod.val_injective 2 (by rw [ZMod.val_one 2]; omega)
          rcases hc with hc | hc
          · rw [hc] at hv ⊢; rw [hv, map_zero, TensorProduct.tmul_zero, zero_smul, TensorProduct.zero_tmul]
          · rw [hc] at hv ⊢; rw [hv, one_smul]⟩)
        (fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨x₁ + x₂, by rw [TensorProduct.add_tmul, h₁, h₂]⟩)
    have hfactor : ∀ (k : ℕ) (y : (serreDGA p).E 1 k q),
        y = e1OfNormCochain T k q ((normCochainFunEquiv B k).symm (fun b => eV.symm (e1FunEquiv T k q y b))) v₀ := fun k y =>
      (e1FunEquiv T k q).injective <| funext fun b => by
        simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, normCochainFunEquiv_apply_symm]
        simpa [v₀] using (map_smul eV (eV.symm (e1FunEquiv T k q y b)) 1)
    constructor
    · rw [injective_iff_map_eq_zero]; intro t ht; obtain ⟨x, rfl⟩ := hrep t; refine Quotient.inductionOn' x (fun α hα => ?_) ht
      change e2FromNormTensor T r q hF (normCohomologyMk B r α ⊗ₜ v₀) = 0 at hα
      have hq := congrArg ((serreDGA p).pageSuccEquiv 1 r (r + q)) hα
      rw [pageSuccEquiv_e2FromNormTensor_tmul, map_zero ((serreDGA p).pageSuccEquiv 1 r (r + q)), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      change e1OfNormCochain T r q α.1 v₀ ∈ (serreDGA p).incomingRange 1 r (r + q) at hq; rw [mem_incomingRange1_dga] at hq
      have h0 : normCohomologyMk B r α = 0 := by
        cases r with
        | zero =>
          have hα0 : α = 0 := Subtype.ext <| (normCochainFunEquiv B 0).injective <| funext fun b => by
            have hb := congrFun (congrArg (e1FunEquiv T 0 q) hq) b
            simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at hb
            exact (smul_eq_zero.mp hb).resolve_right hv₀
          rw [hα0, map_zero]
        | succ r' =>
          rcases hq with ⟨y, hy⟩
          let β : NormCochain B r' := (normCochainFunEquiv B r').symm (fun b => eV.symm (e1FunEquiv T r' q y b))
          rw [hfactor r' y, e1OfNormCochain_dPage T r' q hF] at hy
          have hbd : normCoboundary B r' β = α.1 := (normCochainFunEquiv B (r' + 1)).injective <| funext fun b => by
            have hb := congrFun (congrArg (e1FunEquiv T (r' + 1) q) hy) b
            simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply] at hb
            exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr hb)).resolve_right hv₀)
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext hbd⟩
      change normCohomologyMk B r α ⊗ₜ v₀ = 0; rw [h0, TensorProduct.zero_tmul]
    · intro z; obtain ⟨⟨y, hy⟩, hzy⟩ := Quotient.exists_rep ((serreDGA p).pageSuccEquiv 1 r (r + q) z)
      let α : NormCochain B r := (normCochainFunEquiv B r).symm (fun b => eV.symm (e1FunEquiv T r q y b))
      have hyα : y = e1OfNormCochain T r q α v₀ := hfactor r y
      have hα_coc : normCoboundary B r α = 0 := (normCochainFunEquiv B (r + 1)).injective <| funext fun b => by
        have hd : e1OfNormCochain T (r + 1) q (normCoboundary B r α) v₀ = 0 := by
          rw [← e1OfNormCochain_dPage T r q hF, ← hyα]; exact (mem_ker_diff1_iff y).mp hy
        have hb := congrFun (congrArg (e1FunEquiv T (r + 1) q) hd) b
        simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at hb
        exact (smul_eq_zero.mp hb).resolve_right hv₀
      refine ⟨normCohomologyMk B r ⟨α, hα_coc⟩ ⊗ₜ v₀, ((serreDGA p).pageSuccEquiv 1 r (r + q)).injective ?_⟩
      exact (pageSuccEquiv_e2FromNormTensor_tmul T r q hF ⟨α, hα_coc⟩ v₀).trans
        ((congrArg (Submodule.mkQ _) (Subtype.ext hyα.symm)).trans hzy)

/-- Normalized `E_2` identification `(serreDGA p).E 2 r q ≃ₗ NormCohomology B r ⊗ NormCohomology F q`. -/
def e2NormEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1) :
    (serreDGA p).E 2 r q ≃ₗ[ZMod 2] NormCohomology B r ⊗[ZMod 2] NormCohomology F q :=
  (LinearEquiv.ofBijective (e2FromNormTensor T r q hF) (e2FromNormTensor_bijective T r q hF)).symm

/-- **`E_2`-page identification**: `(serreDGA p).E 2 r q ≃ₗ H^r(B; 𝔽₂) ⊗ H^q(F; 𝔽₂)`. -/
def serreE2Equiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (hF : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F q) ≤ 1) :
    (serreDGA p).E 2 r q ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology B r ⊗[ZMod 2] Mod2CapProduct.Cohomology F q :=
  letI : Module.Finite (ZMod 2) (NormCohomology F q) := Module.Finite.equiv (normCohomologyEquiv F q).symm
  let hFn : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1 := by rwa [(normCohomologyEquiv F q).finrank_eq]
  (e2NormEquiv T r q hFn).trans (TensorProduct.congr (normCohomologyEquiv B r) (normCohomologyEquiv F q))

/-! ### 2. Multiplicativity on the `E_2` Page -/

/-- Tensor product of cup products on `H^*(B; 𝔽₂) ⊗ H^*(F; 𝔽₂)`. -/
def tensorCup (B F : SSet.{0}) {r₁ q₁ r₂ q₂ : ℕ} :
    (Mod2CapProduct.Cohomology B r₁ ⊗[ZMod 2] Mod2CapProduct.Cohomology F q₁) →ₗ[ZMod 2]
      (Mod2CapProduct.Cohomology B r₂ ⊗[ZMod 2] Mod2CapProduct.Cohomology F q₂) →ₗ[ZMod 2]
      (Mod2CapProduct.Cohomology B (r₁ + r₂) ⊗[ZMod 2] Mod2CapProduct.Cohomology F (q₁ + q₂)) :=
  TensorProduct.lift
    { toFun := fun b₁ =>
        { toFun := fun f₁ => TensorProduct.map (Mod2CapProduct.cup B b₁) (Mod2CapProduct.cup F f₁)
          map_add' := fun _ _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_add]
          map_smul' := fun _ _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_smul] }
      map_add' := fun _ _ => LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.add_tmul]
      map_smul' := fun _ _ => LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul'] }

@[simp] lemma tensorCup_tmul (B F : SSet.{0}) {r₁ q₁ r₂ q₂ : ℕ} (b₁ : Mod2CapProduct.Cohomology B r₁) (f₁ : Mod2CapProduct.Cohomology F q₁)
    (b₂ : Mod2CapProduct.Cohomology B r₂) (f₂ : Mod2CapProduct.Cohomology F q₂) :
    tensorCup B F (b₁ ⊗ₜ[ZMod 2] f₁) (b₂ ⊗ₜ[ZMod 2] f₂) = Mod2CapProduct.cup B b₁ b₂ ⊗ₜ[ZMod 2] Mod2CapProduct.cup F f₁ f₂ := rfl

private lemma eMul_mk (C : FilteredMod2DGA.{0}) (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (z₁ : C.Z r p₁ (p₁ + q₁)) (z₂ : C.Z r p₂ (p₂ + q₂)) :
    C.eMul r (C.pageMk r p₁ (p₁ + q₁) z₁) (C.pageMk r p₂ (p₂ + q₂) z₂) = C.pageMk r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))
      ⟨C.castA (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1), C.castA_mem_Z (by omega) (C.mul_mem_Z z₁.2 z₂.2)⟩ := by
  unfold FilteredMod2DGA.eMul; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]

private lemma pageCast_rfl (C : FilteredMod2DGA.{0}) {r p n : ℕ} (x : C.Page r p n) : C.pageCast r rfl rfl x = x :=
  Quotient.inductionOn' x fun _ => by change C.pageCast r rfl rfl (C.pageMk r p n _) = _; rw [FilteredMod2DGA.pageCast_mk]; rfl
private lemma pageCast_mem_incomingRange (C : FilteredMod2DGA.{0}) {r p p' n n' : ℕ} (hp : p = p') (hn : n = n')
    {x : C.Page r p n} (hx : x ∈ C.incomingRange r p n) : C.pageCast r hp hn x ∈ C.incomingRange r p' n' := by subst hp; subst hn; rwa [pageCast_rfl]

private lemma pageMul_mem_incomingRange_right (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} (hx : C.diff r p₁ n₁ x = 0) {y : C.Page r p₂ n₂} (hy : y ∈ C.incomingRange r p₂ n₂) :
    C.pageMul r x y ∈ C.incomingRange r (p₁ + p₂) (n₁ + n₂) := by
  unfold FilteredMod2DGA.incomingRange at hy ⊢; split_ifs at hy with h₂
  · rw [dif_pos ⟨by omega, by omega⟩]; rcases hy with ⟨w, hw⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw
    have hdw : C.diff r (p₂ - r) (n₂ - 1) w = C.pageCast r (Nat.sub_add_cancel h₂.1).symm (Nat.sub_add_cancel h₂.2).symm y := by rw [← hw, pageCast_trans_eq, pageCast_rfl]
    refine ⟨C.pageCast r (by omega) (by omega) (C.pageMul r x w), ?_⟩
    change C.pageCast r (Nat.sub_add_cancel (by omega : r ≤ p₁ + p₂)) (Nat.sub_add_cancel (by omega : 1 ≤ n₁ + n₂))
      (C.diff r _ _ (C.pageCast r _ _ (C.pageMul r x w))) = C.pageMul r x y
    rw [pageCast_diff_eq, pageCast_trans_eq, FilteredMod2DGA.diff_pageMul, hx, hdw, map_zero (C.pageMul r), LinearMap.zero_apply,
      map_zero (C.pageCast r (Nat.add_right_comm p₁ r (p₂ - r)) _), zero_add, pageCast_trans_eq, pageMul_pageCast_right, pageCast_trans_eq, pageCast_rfl]
  · rw [Submodule.mem_bot] at hy; rw [hy, map_zero (C.pageMul r x)]; exact Submodule.zero_mem _

private lemma pageMul_mem_incomingRange_left (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} (hx : x ∈ C.incomingRange r p₁ n₁) {y : C.Page r p₂ n₂} (hy : C.diff r p₂ n₂ y = 0) :
    C.pageMul r x y ∈ C.incomingRange r (p₁ + p₂) (n₁ + n₂) := by
  unfold FilteredMod2DGA.incomingRange at hx ⊢; split_ifs at hx with h₁
  · rw [dif_pos ⟨by omega, by omega⟩]; rcases hx with ⟨w, hw⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw
    have hdw : C.diff r (p₁ - r) (n₁ - 1) w = C.pageCast r (Nat.sub_add_cancel h₁.1).symm (Nat.sub_add_cancel h₁.2).symm x := by rw [← hw, pageCast_trans_eq, pageCast_rfl]
    refine ⟨C.pageCast r (by omega) (by omega) (C.pageMul r w y), ?_⟩
    change C.pageCast r (Nat.sub_add_cancel (by omega : r ≤ p₁ + p₂)) (Nat.sub_add_cancel (by omega : 1 ≤ n₁ + n₂))
      (C.diff r _ _ (C.pageCast r _ _ (C.pageMul r w y))) = C.pageMul r x y
    rw [pageCast_diff_eq, pageCast_trans_eq, FilteredMod2DGA.diff_pageMul, hy, hdw, map_zero (C.pageMul r w),
      map_zero (C.pageCast r (Nat.add_assoc (p₁ - r) p₂ r).symm rfl), add_zero, pageCast_trans_eq, pageMul_pageCast_left, pageCast_trans_eq, pageCast_rfl]
  · rw [Submodule.mem_bot] at hx; rw [hx, map_zero (C.pageMul r), LinearMap.zero_apply]; exact Submodule.zero_mem _

private lemma eMul_mem_ker_diff1 (C : FilteredMod2DGA.{0}) {r₁ q₁ r₂ q₂ : ℕ} {y₁ : C.E 1 r₁ q₁} {y₂ : C.E 1 r₂ q₂}
    (hy₁ : y₁ ∈ LinearMap.ker (C.diff 1 r₁ (r₁ + q₁))) (hy₂ : y₂ ∈ LinearMap.ker (C.diff 1 r₂ (r₂ + q₂))) :
    C.eMul 1 y₁ y₂ ∈ LinearMap.ker (C.diff 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))) := by
  rw [LinearMap.mem_ker]; change C.diff 1 _ _ (C.pageCast 1 rfl _ (C.pageMul 1 y₁ y₂)) = 0
  rw [pageCast_diff_eq, FilteredMod2DGA.diff_pageMul, show C.diff 1 r₁ (r₁ + q₁) y₁ = 0 from hy₁,
    show C.diff 1 r₂ (r₂ + q₂) y₂ = 0 from hy₂, map_zero (C.pageMul 1), LinearMap.zero_apply, map_zero (C.pageMul 1 y₁),
    map_zero (C.pageCast 1 (Nat.add_right_comm r₁ 1 r₂) _), map_zero (C.pageCast 1 (Nat.add_assoc r₁ r₂ 1).symm rfl),
    add_zero, map_zero (C.pageCast 1 rfl _)]

private lemma pageSuccEquiv_eMul2 (C : FilteredMod2DGA.{0}) {r₁ q₁ r₂ q₂ : ℕ}
    (x₁ : C.E 2 r₁ q₁) (x₂ : C.E 2 r₂ q₂) (y₁ : C.E 1 r₁ q₁) (y₂ : C.E 1 r₂ q₂)
    (hy₁ : y₁ ∈ LinearMap.ker (C.diff 1 r₁ (r₁ + q₁))) (hy₂ : y₂ ∈ LinearMap.ker (C.diff 1 r₂ (r₂ + q₂)))
    (hx₁ : C.pageSuccEquiv 1 r₁ (r₁ + q₁) x₁ = (Submodule.comap _ (C.incomingRange 1 r₁ (r₁ + q₁))).mkQ ⟨y₁, hy₁⟩)
    (hx₂ : C.pageSuccEquiv 1 r₂ (r₂ + q₂) x₂ = (Submodule.comap _ (C.incomingRange 1 r₂ (r₂ + q₂))).mkQ ⟨y₂, hy₂⟩) :
    C.pageSuccEquiv 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)) (C.eMul 2 x₁ x₂) =
      (Submodule.comap _ (C.incomingRange 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)))).mkQ ⟨C.eMul 1 y₁ y₂, eMul_mem_ker_diff1 C hy₁ hy₂⟩ := by
  refine Quotient.inductionOn' x₁ (fun z₁ h₁ => Quotient.inductionOn' x₂ (fun z₂ h₂ => ?_) hx₂) hx₁
  change C.pageSuccEquiv 1 r₁ (r₁ + q₁) (C.pageMk 2 r₁ (r₁ + q₁) z₁) = _ at h₁
  change C.pageSuccEquiv 1 r₂ (r₂ + q₂) (C.pageMk 2 r₂ (r₂ + q₂) z₂) = _ at h₂
  rw [FilteredMod2DGA.pageSuccEquiv_mk] at h₁ h₂
  let u₁ := C.pageMk 1 r₁ (r₁ + q₁) ⟨z₁.1, C.Z_antitone_r (Nat.le_succ 1) _ _ z₁.2⟩
  let u₂ := C.pageMk 1 r₂ (r₂ + q₂) ⟨z₂.1, C.Z_antitone_r (Nat.le_succ 1) _ _ z₂.2⟩
  have h1 : u₁ - y₁ ∈ C.incomingRange 1 r₁ (r₁ + q₁) :=
    (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff 1 r₁ (r₁ + q₁))).subtype (C.incomingRange 1 r₁ (r₁ + q₁)))).mp h₁
  have h2 : u₂ - y₂ ∈ C.incomingRange 1 r₂ (r₂ + q₂) :=
    (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff 1 r₂ (r₂ + q₂))).subtype (C.incomingRange 1 r₂ (r₂ + q₂)))).mp h₂
  change C.pageSuccEquiv 1 _ _ (C.eMul 2 (C.pageMk 2 r₁ (r₁ + q₁) z₁) (C.pageMk 2 r₂ (r₂ + q₂) z₂)) = _
  rw [eMul_mk C 2 z₁ z₂, FilteredMod2DGA.pageSuccEquiv_mk]
  refine (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)))).subtype
    (C.incomingRange 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))))).mpr ?_
  change C.pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
      ⟨C.castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1),
        C.castA_mem_Z (by omega) (C.mul_mem_Z (C.Z_antitone_r (Nat.le_succ 1) _ _ z₁.2) (C.Z_antitone_r (Nat.le_succ 1) _ _ z₂.2))⟩ -
      C.eMul 1 y₁ y₂ ∈ C.incomingRange 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
  rw [(eMul_mk C 1 ⟨z₁.1, C.Z_antitone_r (Nat.le_succ 1) _ _ z₁.2⟩ ⟨z₂.1, C.Z_antitone_r (Nat.le_succ 1) _ _ z₂.2⟩).symm]
  rw [show C.eMul 1 u₁ u₂ - C.eMul 1 y₁ y₂ = C.eMul 1 u₁ (u₂ - y₂) + C.eMul 1 (u₁ - y₁) y₂ by
    rw [map_sub (C.eMul 1 u₁) u₂ y₂, map_sub (C.eMul 1) u₁ y₁, LinearMap.sub_apply, sub_add_sub_cancel]]
  exact (C.incomingRange 1 _ _).add_mem
    (pageCast_mem_incomingRange C rfl _ (pageMul_mem_incomingRange_right C (C.pageSuccIncl 1 r₁ (r₁ + q₁) z₁).2 h2))
    (pageCast_mem_incomingRange C rfl _ (pageMul_mem_incomingRange_left C h1 hy₂))

private lemma serreE2Equiv_apply_fromTensor {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (hF : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F q) ≤ 1)
    {instN : Module.Finite (ZMod 2) (NormCohomology F q)} (hFn : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (t : NormCohomology B r ⊗[ZMod 2] NormCohomology F q) :
    serreE2Equiv T r q hF (@e2FromNormTensor E B F p T r q instN hFn t) =
      TensorProduct.congr (normCohomologyEquiv B r) (normCohomologyEquiv F q) t := by
  simp only [serreE2Equiv, LinearEquiv.trans_apply]
  have hinv : @e2NormEquiv E B F p T r q instN hFn (@e2FromNormTensor E B F p T r q instN hFn t) = t :=
    LinearEquiv.apply_symm_apply (@e2NormEquiv E B F p T r q instN hFn) t
  rw [hinv]

private lemma e2FromNormTensor_mul_tmul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q₁)] (hFn₁ : Module.finrank (ZMod 2) (NormCohomology F q₁) ≤ 1)
    [Module.Finite (ZMod 2) (NormCohomology F q₂)] (hFn₂ : Module.finrank (ZMod 2) (NormCohomology F q₂) ≤ 1)
    [Module.Finite (ZMod 2) (NormCohomology F (q₁ + q₂))] (hFn₁₂ : Module.finrank (ZMod 2) (NormCohomology F (q₁ + q₂)) ≤ 1)
    (α₁ : normCocycles B r₁) (v₁ : NormCohomology F q₁) (α₂ : normCocycles B r₂) (v₂ : NormCohomology F q₂) :
    (serreDGA p).eMul 2 (e2FromNormTensor T r₁ q₁ hFn₁ (normCohomologyMk B r₁ α₁ ⊗ₜ v₁)) (e2FromNormTensor T r₂ q₂ hFn₂ (normCohomologyMk B r₂ α₂ ⊗ₜ v₂)) =
      e2FromNormTensor T (r₁ + r₂) (q₁ + q₂) hFn₁₂ (normCohomologyCup B (normCohomologyMk B r₁ α₁) (normCohomologyMk B r₂ α₂) ⊗ₜ normCohomologyCup F v₁ v₂) := by
  apply ((serreDGA p).pageSuccEquiv 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))).injective
  have h1 := pageSuccEquiv_e2FromNormTensor_tmul T r₁ q₁ hFn₁ α₁ v₁; have h2 := pageSuccEquiv_e2FromNormTensor_tmul T r₂ q₂ hFn₂ α₂ v₂
  rw [normCohomologyCup_mk, pageSuccEquiv_e2FromNormTensor_tmul]
  exact (pageSuccEquiv_eMul2 (serreDGA p) _ _ _ _ _ _ h1 h2).trans (congrArg (Submodule.mkQ _) (Subtype.ext (e1OfNormCochain_mul T r₁ q₁ r₂ q₂ hFn₁ hFn₂ α₁.1 v₁ α₂.1 v₂)))

private lemma e2FromNormTensor_mul_all {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q₁)] (hFn₁ : Module.finrank (ZMod 2) (NormCohomology F q₁) ≤ 1)
    [Module.Finite (ZMod 2) (NormCohomology F q₂)] (hFn₂ : Module.finrank (ZMod 2) (NormCohomology F q₂) ≤ 1)
    [Module.Finite (ZMod 2) (NormCohomology F (q₁ + q₂))] (hFn₁₂ : Module.finrank (ZMod 2) (NormCohomology F (q₁ + q₂)) ≤ 1)
    (t₁ : NormCohomology B r₁ ⊗[ZMod 2] NormCohomology F q₁) (t₂ : NormCohomology B r₂ ⊗[ZMod 2] NormCohomology F q₂) :
    (serreDGA p).eMul 2 (e2FromNormTensor T r₁ q₁ hFn₁ t₁) (e2FromNormTensor T r₂ q₂ hFn₂ t₂) =
      e2FromNormTensor T (r₁ + r₂) (q₁ + q₂) hFn₁₂ ((TensorProduct.congr (normCohomologyEquiv B (r₁ + r₂)) (normCohomologyEquiv F (q₁ + q₂))).symm
        (tensorCup B F (TensorProduct.congr (normCohomologyEquiv B r₁) (normCohomologyEquiv F q₁) t₁) (TensorProduct.congr (normCohomologyEquiv B r₂) (normCohomologyEquiv F q₂) t₂))) := by
  let LHS := (((serreDGA p).eMul 2).comp (e2FromNormTensor T r₁ q₁ hFn₁)).compl₂ (e2FromNormTensor T r₂ q₂ hFn₂)
  let RHS := (((tensorCup B F).comp (TensorProduct.congr (normCohomologyEquiv B r₁) (normCohomologyEquiv F q₁)).toLinearMap).compl₂ (TensorProduct.congr (normCohomologyEquiv B r₂) (normCohomologyEquiv F q₂)).toLinearMap).compr₂ ((e2FromNormTensor T (r₁ + r₂) (q₁ + q₂) hFn₁₂).comp (TensorProduct.congr (normCohomologyEquiv B (r₁ + r₂)) (normCohomologyEquiv F (q₁ + q₂))).symm.toLinearMap)
  have h : LHS = RHS := TensorProduct.ext' fun b₁ v₁ => TensorProduct.ext' fun b₂ v₂ => Quotient.inductionOn' b₁ fun α₁ => Quotient.inductionOn' b₂ fun α₂ => by
    simp only [LHS, RHS, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hrhs : (TensorProduct.congr (normCohomologyEquiv B (r₁ + r₂)) (normCohomologyEquiv F (q₁ + q₂))).symm
        (tensorCup B F (TensorProduct.congr (normCohomologyEquiv B r₁) (normCohomologyEquiv F q₁) (normCohomologyMk B r₁ α₁ ⊗ₜ v₁))
          (TensorProduct.congr (normCohomologyEquiv B r₂) (normCohomologyEquiv F q₂) (normCohomologyMk B r₂ α₂ ⊗ₜ v₂))) =
        normCohomologyCup B (normCohomologyMk B r₁ α₁) (normCohomologyMk B r₂ α₂) ⊗ₜ normCohomologyCup F v₁ v₂ := by rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, tensorCup_tmul, TensorProduct.congr_symm, TensorProduct.congr_tmul]; rfl
    exact (e2FromNormTensor_mul_tmul T r₁ q₁ r₂ q₂ hFn₁ hFn₂ hFn₁₂ α₁ v₁ α₂ v₂).trans (congrArg (e2FromNormTensor T (r₁ + r₂) (q₁ + q₂) hFn₁₂) hrhs.symm)
  simpa only [LHS, RHS, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using congrArg (fun φ => φ t₁ t₂) h

/-- **Multiplicativity on `E_2`**: `serreE2Equiv` intertwines `(serreDGA p).eMul 2` with `tensorCup B F`. -/
theorem serreE2Equiv_mul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q₁)] (hF₁ : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F q₁) ≤ 1)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q₂)] (hF₂ : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F q₂) ≤ 1)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F (q₁ + q₂))] (hF₁₂ : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F (q₁ + q₂)) ≤ 1)
    (x₁ : (serreDGA p).E 2 r₁ q₁) (x₂ : (serreDGA p).E 2 r₂ q₂) :
    serreE2Equiv T (r₁ + r₂) (q₁ + q₂) hF₁₂ ((serreDGA p).eMul 2 x₁ x₂) =
      tensorCup B F (serreE2Equiv T r₁ q₁ hF₁ x₁) (serreE2Equiv T r₂ q₂ hF₂ x₂) := by
  have inst₁ : Module.Finite (ZMod 2) (NormCohomology F q₁) := Module.Finite.equiv (normCohomologyEquiv F q₁).symm
  have inst₂ : Module.Finite (ZMod 2) (NormCohomology F q₂) := Module.Finite.equiv (normCohomologyEquiv F q₂).symm
  have inst₁₂ : Module.Finite (ZMod 2) (NormCohomology F (q₁ + q₂)) := Module.Finite.equiv (normCohomologyEquiv F (q₁ + q₂)).symm
  have hFn₁ : Module.finrank (ZMod 2) (NormCohomology F q₁) ≤ 1 := by rwa [(normCohomologyEquiv F q₁).finrank_eq]
  have hFn₂ : Module.finrank (ZMod 2) (NormCohomology F q₂) ≤ 1 := by rwa [(normCohomologyEquiv F q₂).finrank_eq]
  have hFn₁₂ : Module.finrank (ZMod 2) (NormCohomology F (q₁ + q₂)) ≤ 1 := by rwa [(normCohomologyEquiv F (q₁ + q₂)).finrank_eq]
  obtain ⟨t₁, rfl⟩ := (e2FromNormTensor_bijective T r₁ q₁ hFn₁).2 x₁; obtain ⟨t₂, rfl⟩ := (e2FromNormTensor_bijective T r₂ q₂ hFn₂).2 x₂
  have h1 := serreE2Equiv_apply_fromTensor T r₁ q₁ hF₁ (instN := inst₁) hFn₁ t₁; have h2 := serreE2Equiv_apply_fromTensor T r₂ q₂ hF₂ (instN := inst₂) hFn₂ t₂
  rw [e2FromNormTensor_mul_all T r₁ q₁ r₂ q₂ hFn₁ hFn₂ hFn₁₂ t₁ t₂, serreE2Equiv_apply_fromTensor T (r₁ + r₂) (q₁ + q₂) hF₁₂ (instN := inst₁₂) hFn₁₂, LinearEquiv.apply_symm_apply, h1, h2]

/-! ### 3. Edge Homomorphisms and Naturality -/

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (k : Fin n) : f k = k := by
  have hle : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.1 = d → (f i).1 ≤ i.1 := fun d => by
    induction d with
    | zero => intro i _; have := (f i).2; omega
    | succ d ih =>
      intro i hi; let i' : Fin n := ⟨i.1 + 1, by omega⟩
      have hlt : (f i).1 < (f i').1 := hf (show i < i' by change i.1 < i.1 + 1; omega)
      have := ih i' (show n - 1 - (i.1 + 1) = d by omega); have : i'.1 = i.1 + 1 := rfl; omega
  exact Fin.ext (le_antisymm (hle (n - 1 - k.1) k rfl) (hf.id_le k))

private lemma cochainCast_zero_add (X : SSet.{0}) {r : ℕ} (f : Mod2Cochain X r) (σ : X _⦋0 + r⦌) :
    cochainCast X (Nat.add_comm r 0) f σ = f (X.map (backFace 0 r).op σ) :=
  (show ∀ (N : ℕ) (hN : r = N) (ι : ⦋r⦌ ⟶ ⦋N⦌) (_ : ∀ k : Fin (r + 1), (ι.toOrderHom k).1 = k.1) (w : X _⦋N⦌),
      cochainCast X hN f w = f (X.map ι.op w) by
    rintro _ rfl ι hι w; rw [cochainCast_refl, show ι = 𝟙 ⦋r⦌ from by ext k; exact hι k, op_id, X.map_id]; rfl)
    (0 + r) (Nat.add_comm r 0) (backFace 0 r) (fun k => Nat.zero_add k.1) σ

lemma e1FunEquiv_pullback_base {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r : ℕ} (α : normCocycles B r) (b : B.nonDegenerate r) :
    e1FunEquiv T r 0 ((serreDGA p).pageMk 1 r (r + 0) ⟨normCochainMap p r α.1, pullback_mem_Z α⟩) b = α.1.1 b.1 • normUnitClass F := by
  apply (crossOmegaEquiv r 0 F).injective
  let c0 : NormCochain (Δ[r] ⊗ F) (0 + r) :=
    ⟨cochainCast (Δ[r] ⊗ F) (Nat.add_comm r 0) (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) r (normCochainMap p r α.1)).1,
      cochainCast_mem_norm _ _ (normCochainMap _ _ _).2⟩
  have hval : c0.1 = (α.1.1 b.1 • relCrossCochain (SSet.boundary r) F (normCochainOne F) (omegaCochain r)).1.1 := by
    funext σ; change cochainCast (Δ[r] ⊗ F) (Nat.add_comm r 0) _ σ = _; rw [cochainCast_zero_add]
    let w := (Δ[r] ⊗ F).map (backFace 0 r).op σ
    change α.1.1 (p.app (op ⦋r⦌) (((T.triv b.1).inv.app (op ⦋r⦌) w).1.1)) =
      α.1.1 b.1 * ((1 : ZMod 2) * if w.1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r⦌) then 1 else 0)
    have h2 := ((T.triv b.1).inv.app (op ⦋r⦌) w).2; rw [triv_inv_fst] at h2; rw [h2, one_mul]
    by_cases hid : w.1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r⦌)
    · rw [hid, if_pos rfl, mul_one, Equiv.apply_symm_apply, op_id, B.map_id]; rfl
    · rw [if_neg hid, mul_zero]
      rcases boundary_factors_lt (show w ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋r⦌) from
        (SSet.mem_boundary_iff_notMem_range w.1).mpr (by
          by_contra hnot; push Not at hnot
          exact hid <| SSet.stdSimplex.ext _ _ fun k => strictMono_fin_eq_id
            ((SSet.stdSimplex.monotone_apply w.1).strictMono_of_injective (Finite.injective_iff_surjective.mpr hnot)) k)) with ⟨k, hk, φ, j, hj⟩
      exact α.1.2 _ ⟨k, hk, φ, B.map j.op b.1, by rw [← hj, op_comp, B.map_comp]; rfl⟩
  have hbd : c0 ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (0 + r) := fun σ hσ => by
    rw [hval]; exact (α.1.1 b.1 • relCrossCochain (SSet.boundary r) F (normCochainOne F) (omegaCochain r)).2 σ hσ
  have hcoc : normRelCoboundary _ _ (0 + r) ⟨c0, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change Mod2CapProduct.coboundary _ _ c0.1 = 0; rw [hval]
    change Mod2CapProduct.coboundary _ _ (α.1.1 b.1 • cochainCup _ (Mod2CapProduct.cochainMap (snd Δ[r] F) 0 (normCochainOne F).1)
      (Mod2CapProduct.cochainMap (fst Δ[r] F) r (omegaCochain r).1.1)) = 0
    rw [map_smul, coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
      show Mod2CapProduct.coboundary F 0 (normCochainOne F).1 = 0 from funext fun _ => by rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two]; exact Mod2CapProduct.zmod2_add_self 1,
      show Mod2CapProduct.coboundary Δ[r] r (omegaCochain r).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle r)]; simp [cochainCup_zero_r]
  rw [crossOmegaEquiv_e1FunEquiv, trivRel_cast_pullback_mk T (Nat.add_comm r 0) b _ ⟨⟨c0, hbd⟩, hcoc⟩ rfl, map_smul]; unfold normUnitClass; rw [crossOmegaEquiv_mk]
  change normRelCohomologyMk _ _ _ _ = α.1.1 b.1 • normRelCohomologyMk _ _ _ _; rw [← map_smul]; congr 1; exact Subtype.ext (Subtype.ext (Subtype.ext hval))

lemma serreE2Equiv_symm_base {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F 0)] (hF0 : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F 0) ≤ 1) (x : Mod2CapProduct.Cohomology B r) :
    (serreE2Equiv T r 0 hF0).symm (x ⊗ₜ[ZMod 2] cohomologyOne F) = baseClassEr p 2 r (le_refl 2) x := by
  let _ : Module.Finite (ZMod 2) (NormCohomology F 0) := Module.Finite.equiv (normCohomologyEquiv F 0).symm
  have hFn0 : Module.finrank (ZMod 2) (NormCohomology F 0) ≤ 1 := by rwa [(normCohomologyEquiv F 0).finrank_eq]
  obtain ⟨y, rfl⟩ := (normCohomologyEquiv B r).surjective x; refine Quotient.inductionOn' y fun α => ?_
  apply ((serreDGA p).pageSuccEquiv 1 r (r + 0)).injective
  simp only [serreE2Equiv, baseClassEr, cohomologyOne, LinearEquiv.symm_trans_apply, TensorProduct.congr_symm,
    TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (serreDGA p).pageSuccEquiv 1 r (r + 0) (e2FromNormTensor T r 0 hFn0 (normCohomologyMk B r α ⊗ₜ normUnitClass F)) =
    (serreDGA p).pageSuccEquiv 1 r (r + 0) ((serreDGA p).pageMk 2 r (r + 0) ⟨normCochainMap p r α.1, pullback_mem_Z α⟩)
  rw [pageSuccEquiv_e2FromNormTensor_tmul, FilteredMod2DGA.pageSuccEquiv_mk]
  congr 1; apply Subtype.ext; apply (e1FunEquiv T r 0).injective; funext b
  change e1FunEquiv T r 0 (e1OfNormCochain T r 0 α.1 (normUnitClass F)) b =
    e1FunEquiv T r 0 ((serreDGA p).pageMk 1 r (r + 0) ⟨normCochainMap p r α.1, pullback_mem_Z α⟩) b
  rw [e1FunEquiv_pullback_base T α b]; simp [e1OfNormCochain]

/-- **Base edge homomorphism**: under `serreE2Equiv`, `(serreDGA p).baseEdge r` coincides with `Mod2CapProduct.cohomologyMap p r`. -/
theorem serreBaseEdge_eq_cohomologyMap {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F 0)] (hF0 : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F 0) ≤ 1) (x : Mod2CapProduct.Cohomology B r) :
    serreDGACohomologyEquiv p r ((serreDGA p).baseEdge r ((serreE2Equiv T r 0 hF0).symm (x ⊗ₜ[ZMod 2] cohomologyOne F))) = Mod2CapProduct.cohomologyMap p r x := by
  rw [serreE2Equiv_symm_base T r hF0 x]; obtain ⟨y, rfl⟩ := (normCohomologyEquiv B r).surjective x; refine Quotient.inductionOn' y fun α => ?_
  change serreDGACohomologyEquiv p r ((serreDGA p).baseEdge r (baseClassEr p 2 r (le_refl 2) (normCohomologyEquiv B r (normCohomologyMk B r α)))) =
    Mod2CapProduct.cohomologyMap p r (normCohomologyEquiv B r (normCohomologyMk B r α))
  simp only [baseClassEr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change serreDGACohomologyEquiv p r ((serreDGA p).baseEdge r ((serreDGA p).pageMk 2 r r ⟨normCochainMap p r α.1, pullback_mem_Z α⟩)) = _
  rw [FilteredMod2DGA.baseEdge_mk, normCohomologyEquiv_map]; rfl

/-- Evaluate the `H^0(B; 𝔽₂)` factor at `b₀` on `H^0(B; 𝔽₂) ⊗ H^q(F; 𝔽₂)`. -/
def evalBasepointTensor {B F : SSet.{0}} (b₀ : B _⦋0⦌) (q : ℕ) :
    Mod2CapProduct.Cohomology B 0 ⊗[ZMod 2] Mod2CapProduct.Cohomology F q →ₗ[ZMod 2] Mod2CapProduct.Cohomology F q :=
  TensorProduct.lift ((LinearMap.lsmul (ZMod 2) (Mod2CapProduct.Cohomology F q)).comp (evalAtBasepoint b₀))

private lemma serreDGA_castA_val {E B : SSet.{0}} (p : E ⟶ B) {m n : ℕ} (h : m = n) (x : NormCochain E m) : ((serreDGA p).castA h x).1 = cochainCast E h x.1 := by
  subst h; rw [cochainCast_refl]; rfl

private lemma fiber_cocycle_mem_Z {E B : SSet.{0}} (p : E ⟶ B) {r q : ℕ} (α : normCocycles E q) : ((serreDGA p).castA (Nat.zero_add q).symm α.1) ∈ (serreDGA p).Z r 0 (0 + q) :=
  (serreDGA p).castA_mem_Z (Nat.zero_add q).symm ⟨(serreDGA p).F_zero q ▸ Submodule.mem_top, by
    change normCoboundary E q α.1 ∈ (serreDGA p).F (0 + r) (q + 1); rw [show normCoboundary E q α.1 = 0 from α.2]; exact ((serreDGA p).F _ _).zero_mem⟩

lemma e1FunEquiv_fiberEdge {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌) (q : ℕ) (α : normCocycles E q) :
    e1FunEquiv T 0 q ((serreDGA p).pageMk 1 0 (0 + q) ⟨(serreDGA p).castA (Nat.zero_add q).symm α.1, fiber_cocycle_mem_Z p α⟩)
      ⟨b₀, mem_nonDegenerate_zero B b₀⟩ =
      (normCohomologyEquiv F q).symm (Mod2CapProduct.cohomologyMap (fiberIncl T b₀) q (normCohomologyEquiv E q (normCohomologyMk E q α))) := by
  rw [normCohomologyEquiv_map, LinearEquiv.symm_apply_apply]; apply (crossOmegaEquiv 0 q F).injective
  have hbd_empty : ∀ σ : (Δ[0] ⊗ F) _⦋q + 0⦌, σ ∉ (prodSubcomplex (SSet.boundary 0) F).obj (op ⦋q + 0⦌) := fun σ hσ => by
    have : σ.1 ∈ (SSet.boundary 0).obj (op ⦋q + 0⦌) := hσ
    rw [SSet.mem_boundary_iff_notMem_range] at this; rcases this with ⟨j, hj⟩; exact hj ⟨0, Fin.ext (by omega)⟩
  let c0 : NormCochain (Δ[0] ⊗ F) (q + 0) :=
    ⟨cochainCast (Δ[0] ⊗ F) (Nat.add_comm 0 q) (normCochainMap ((T.triv b₀).inv ≫ simplexPullbackMap p b₀) (0 + q) ((serreDGA p).castA (Nat.zero_add q).symm α.1)).1,
      cochainCast_mem_norm _ _ (normCochainMap _ _ _).2⟩
  have hc0_raw : c0.1 = Mod2CapProduct.cochainMap ((T.triv b₀).inv ≫ simplexPullbackMap p b₀) q α.1.1 := by
    change cochainCast _ (Nat.add_comm 0 q) (Mod2CapProduct.cochainMap _ (0 + q) ((serreDGA p).castA (Nat.zero_add q).symm α.1).1) = _
    rw [serreDGA_castA_val, ← cochainCast_cochainMap, cochainCast_trans, cochainCast_refl]; rfl
  have hc0_eq : c0.1 = (relCrossCochain (SSet.boundary 0) F (normCochainMap (fiberIncl T b₀) q α.1) (omegaCochain 0)).1.1 := by
    rw [hc0_raw]; funext σ
    change α.1.1 (((T.triv b₀).inv ≫ simplexPullbackMap p b₀).app (op ⦋q⦌) σ) =
      Mod2CapProduct.cochainMap (snd Δ[0] F) q (Mod2CapProduct.cochainMap (fiberIncl T b₀) q α.1.1) ((Δ[0] ⊗ F).map (frontFace q 0).op σ) *
        (if ((Δ[0] ⊗ F).map (backFace q 0).op σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌) then 1 else 0)
    rw [if_pos (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)), mul_one,
      show (Δ[0] ⊗ F).map (frontFace q 0).op σ = σ by
        rw [show frontFace q 0 = 𝟙 ⦋q⦌ from by ext k; rfl, op_id]
        exact ConcreteCategory.congr_hom ((Δ[0] ⊗ F).map_id (op ⦋q⦌)) σ]
    have hprod : (prodZeroIso F).inv.app (op ⦋q⦌) σ.2 = σ := Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
    change α.1.1 (((T.triv b₀).inv ≫ simplexPullbackMap p b₀).app (op ⦋q⦌) σ) =
      α.1.1 (((T.triv b₀).inv ≫ simplexPullbackMap p b₀).app (op ⦋q⦌) ((prodZeroIso F).inv.app (op ⦋q⦌) σ.2)); rw [hprod]
  have hcoc : normRelCoboundary (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) (q + 0) ⟨c0, fun σ h => absurd h (hbd_empty σ)⟩ = 0 :=
    Subtype.ext <| Subtype.ext <| by
      change Mod2CapProduct.coboundary (Δ[0] ⊗ F) q c0.1 = 0
      rw [hc0_raw, ← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary E q α.1.1 = 0 from congrArg Subtype.val α.2, map_zero]
  rw [crossOmegaEquiv_e1FunEquiv, trivRel_cast_pullback_mk T (Nat.add_comm 0 q) ⟨b₀, mem_nonDegenerate_zero B b₀⟩ _
    ⟨⟨c0, fun σ h => absurd h (hbd_empty σ)⟩, hcoc⟩ rfl, crossOmegaEquiv_mk]
  congr 1; exact Subtype.ext (Subtype.ext (Subtype.ext hc0_eq))

private def e1FromE2Zero {E B : SSet.{0}} (p : E ⟶ B) (q : ℕ) : (serreDGA p).E 2 0 q →ₗ[ZMod 2] (serreDGA p).E 1 0 q :=
  (LinearMap.ker ((serreDGA p).diff 1 0 (0 + q))).subtype.comp <|
    (Submodule.liftQ (Submodule.comap (LinearMap.ker ((serreDGA p).diff 1 0 (0 + q))).subtype ((serreDGA p).incomingRange 1 0 (0 + q)))
      LinearMap.id fun ⟨x, _⟩ hx => Subtype.ext ((mem_incomingRange1_dga (r := 0) x).mp hx)).comp
      ((serreDGA p).pageSuccEquiv 1 0 (0 + q)).toLinearMap

private lemma e1FromE2Zero_eval {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌) (q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hFnq : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (s : NormCohomology B 0 ⊗[ZMod 2] NormCohomology F q) :
    e1FunEquiv T 0 q (e1FromE2Zero p q (e2FromNormTensor T 0 q hFnq s)) ⟨b₀, mem_nonDegenerate_zero B b₀⟩ =
      (normCohomologyEquiv F q).symm (evalBasepointTensor b₀ q (TensorProduct.congr (normCohomologyEquiv B 0) (normCohomologyEquiv F q) s)) := by
  let LHS := (LinearMap.proj ⟨b₀, mem_nonDegenerate_zero B b₀⟩).comp ((e1FunEquiv T 0 q).toLinearMap.comp ((e1FromE2Zero p q).comp (e2FromNormTensor T 0 q hFnq)))
  let RHS := (normCohomologyEquiv F q).symm.toLinearMap.comp ((evalBasepointTensor b₀ q).comp (TensorProduct.congr (normCohomologyEquiv B 0) (normCohomologyEquiv F q)).toLinearMap)
  suffices h : LHS = RHS from congrArg (fun φ => φ s) h
  refine TensorProduct.ext' fun c v => Quotient.inductionOn' c fun γ => ?_
  change e1FunEquiv T 0 q (e1FromE2Zero p q (e2FromNormTensor T 0 q hFnq (normCohomologyMk B 0 γ ⊗ₜ v))) ⟨b₀, mem_nonDegenerate_zero B b₀⟩ =
    (normCohomologyEquiv F q).symm (evalBasepointTensor b₀ q (TensorProduct.congr (normCohomologyEquiv B 0) (normCohomologyEquiv F q) (normCohomologyMk B 0 γ ⊗ₜ v)))
  have h0 : e1FromE2Zero p q (e2FromNormTensor T 0 q hFnq (normCohomologyMk B 0 γ ⊗ₜ v)) = e1OfNormCochain T 0 q γ.1 v := by
    simp only [e1FromE2Zero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [pageSuccEquiv_e2FromNormTensor_tmul T 0 q hFnq γ v]; rfl
  rw [h0, TensorProduct.congr_tmul]
  simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
    evalBasepointTensor, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, map_smul, LinearEquiv.symm_apply_apply]; rfl

/-- **Fiber edge homomorphism**: evaluating the `H^0(B)` factor of `serreE2Equiv` on `(serreDGA p).fiberEdge q`
at `b₀ : B _⦋0⦌` yields the fiber restriction `cohomologyMap (fiberIncl T b₀) q`. -/
theorem serreFiberEdge_eq_cohomologyMap {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌) (q : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (hFq : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F q) ≤ 1) (y : Mod2CapProduct.Cohomology E q) :
    evalBasepointTensor b₀ q (serreE2Equiv T 0 q hFq ((serreDGA p).pageCast 2 rfl (Nat.zero_add q).symm
      ((serreDGA p).fiberEdge q ((serreDGACohomologyEquiv p q).symm y)))) = Mod2CapProduct.cohomologyMap (fiberIncl T b₀) q y := by
  have instq : Module.Finite (ZMod 2) (NormCohomology F q) := Module.Finite.equiv (normCohomologyEquiv F q).symm
  have hFnq : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1 := by rwa [(normCohomologyEquiv F q).finrank_eq]
  obtain ⟨u, rfl⟩ := (normCohomologyEquiv E q).surjective y; refine Quotient.inductionOn' u fun α => ?_
  let z : (serreDGA p).E 2 0 q := (serreDGA p).pageMk 2 0 (0 + q) ⟨(serreDGA p).castA (Nat.zero_add q).symm α.1, fiber_cocycle_mem_Z p α⟩
  have hz_eq : (serreDGA p).pageCast 2 rfl (Nat.zero_add q).symm
      ((serreDGA p).fiberEdge q ((serreDGACohomologyEquiv p q).symm (normCohomologyEquiv E q (normCohomologyMk E q α)))) = z := by
    have hce : (serreDGACohomologyEquiv p q).symm (normCohomologyEquiv E q (normCohomologyMk E q α)) = (serreDGA p).cohomologyMk q ⟨α.1, α.2⟩ :=
      LinearEquiv.symm_apply_apply (serreDGACohomologyEquiv p q) ((serreDGA p).cohomologyMk q ⟨α.1, α.2⟩)
    rw [hce, FilteredMod2DGA.fiberEdge_mk, FilteredMod2DGA.pageCast_mk]
  obtain ⟨t, ht⟩ := (e2FromNormTensor_bijective T 0 q hFnq).2 z
  have hz1 : e1FromE2Zero p q z = (serreDGA p).pageMk 1 0 (0 + q) ⟨(serreDGA p).castA (Nat.zero_add q).symm α.1, fiber_cocycle_mem_Z p α⟩ := by
    simp only [e1FromE2Zero, z, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FilteredMod2DGA.pageSuccEquiv_mk]; rfl
  change evalBasepointTensor b₀ q (serreE2Equiv T 0 q hFq ((serreDGA p).pageCast 2 rfl (Nat.zero_add q).symm
    ((serreDGA p).fiberEdge q ((serreDGACohomologyEquiv p q).symm (normCohomologyEquiv E q (normCohomologyMk E q α)))))) = _
  rw [hz_eq, ← ht, serreE2Equiv_apply_fromTensor T 0 q hFq (instN := instq) hFnq t]
  apply (normCohomologyEquiv F q).symm.injective; rw [← e1FromE2Zero_eval T b₀ q hFnq t, ht, hz1, e1FunEquiv_fiberEdge T b₀ q α]; rfl

/-- Naturality on `E_2^{r, 0}`: `mapPage 2 r r` agrees with `cohomologyMap M.fB r`. -/
theorem mapPage_e2_base {E₁ B₁ F₁ E₂ B₂ F₂ : SSet.{0}} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    {T₁ : SimplexTrivialFibration p₁ F₁} {T₂ : SimplexTrivialFibration p₂ F₂} (M : SimplexTrivialFibrationMorph T₁ T₂) (r : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F₁ 0)] (hF₁ : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F₁ 0) ≤ 1)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F₂ 0)] (hF₂ : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F₂ 0) ≤ 1) (x : Mod2CapProduct.Cohomology B₂ r) :
    M.toDGAMorph.mapPage 2 r r ((serreE2Equiv T₂ r 0 hF₂).symm (x ⊗ₜ[ZMod 2] cohomologyOne F₂)) =
      (serreE2Equiv T₁ r 0 hF₁).symm (Mod2CapProduct.cohomologyMap M.fB r x ⊗ₜ[ZMod 2] cohomologyOne F₁) := by
  rw [serreE2Equiv_symm_base, serreE2Equiv_symm_base, M.mapPage_baseClassEr 2 r (le_refl 2) x]

/-! ### 4. Degree-1 Exactness, `d_2` Injectivity, and Non-Vacuous Sanity Check -/

/-- Exactness in low degrees: if `H^1(E; 𝔽₂) = 0`, then `d_2 : E_2^{0, 1} →ₗ E_2^{2, 0}` is injective and its image lies in `ker p^*`. -/
theorem serre_d2_injective_kills_H2 {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    [Subsingleton (Mod2CapProduct.Cohomology E 1)] [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F 0)]
    (hF0 : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F 0) ≤ 1) :
    Function.Injective ((serreDGA p).diff 2 0 1) ∧
      ∀ (x : (serreDGA p).E 2 0 1) (b : Mod2CapProduct.Cohomology B 2),
        (serreDGA p).diff 2 0 1 x = (serreE2Equiv T 2 0 hF0).symm (b ⊗ₜ[ZMod 2] cohomologyOne F) → Mod2CapProduct.cohomologyMap p 2 b = 0 := by
  have : Subsingleton ((serreDGA p).Cohomology 1) := (serreDGACohomologyEquiv p 1).toEquiv.subsingleton
  refine ⟨(serreDGA p).d2_injective_of_subsingleton_H1, fun x b hxb => ?_⟩
  rw [← serreBaseEdge_eq_cohomologyMap T 2 hF0 b, ← hxb]
  exact congrArg (serreDGACohomologyEquiv p 2) (LinearMap.mem_ker.mp ((serreDGA p).ker_baseEdge_two_eq_range_d2 ▸ ⟨x, rfl⟩)) |>.trans (map_zero _)

/-- Non-vacuous sanity check: for `Δ[0] ⊗ K(ℤ/2, 1) ⟶ Δ[0]`, `dim E_2^{0, 1} = 1`. -/
theorem serreE2_sanity_K1 :
    Module.finrank (ZMod 2) ((serreDGA (fst Δ[0] (SimplicialEM.simplicialEM (ZMod 2) 1))).E 2 0 1) = 1 := by
  let K1 := SimplicialEM.simplicialEM (ZMod 2) 1
  have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology K1 1) := Module.Finite.equiv (em1CohomologyEquiv 1).symm
  have hK1 : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology K1 1) = 1 := em1Cohomology_finrank 1
  have hΔ0 : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology Δ[0] 0) = 1 := by
    let e0 : Mod2CapProduct.Cohomology Δ[0] 0 ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.ofBijective (evalAtBasepoint (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)))
      ⟨fun x y h => Quotient.inductionOn' x (fun α => Quotient.inductionOn' y fun β h => congrArg (Mod2CapProduct.cohomologyMk Δ[0] 0) <| Subtype.ext <| funext fun σ => by
          rw [show σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌) from SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)]; exact h) h,
       fun c => ⟨Mod2CapProduct.cohomologyMk Δ[0] 0 ⟨fun _ => c, funext fun _ => by rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two]; exact Mod2CapProduct.zmod2_add_self c⟩, rfl⟩⟩
    rw [e0.finrank_eq, Module.finrank_self]
  have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology Δ[0] 0) := Module.finite_of_finrank_pos (by omega)
  rw [(serreE2Equiv (prodTrivialFibration Δ[0] K1) 0 1 (le_of_eq hK1)).finrank_eq, Module.finrank_tensorProduct, hΔ0, hK1, mul_one]

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
