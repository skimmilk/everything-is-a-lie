/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreSpectralSequence
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreTrivialMonodromy

/-!
# General Trivial-Monodromy `E_2` Page of the Simplicial Serre Spectral Sequence

Extends `SimplicialSerreSpectralSequence` from fibers with `finrank H^q(F; 𝔽₂) ≤ 1` to arbitrary
finite-dimensional trivial-monodromy fibers:

1. `e2FromNormTensorGen` and `e2FromNormTensorGen_bijective`: constructs the canonical map
   `NormCohomology B r ⊗ NormCohomology F q →ₗ (serreDGA p).E 2 r q` under `HasTrivialMonodromyAt T q`
   and proves bijectivity for any `[Module.Finite (ZMod 2) (NormCohomology F q)]` via `Module.finBasis`.
2. `serreE2EquivGen`, `serreE2EquivGen_mul`, and `serreE2EquivGen_symm_base`: establishes the
   multiplicative `E_2` isomorphism `(serreDGA p).E 2 r q ≃ₗ H^r(B; 𝔽₂) ⊗ H^q(F; 𝔽₂)` and its
   compatibility with the base-line inclusion `baseClassEr`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. `E_1` Differential and Product on `e1OfNormCochain` under Trivial Monodromy -/

lemma e1OfNormCochain_dPage_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r q : ℕ) (hT : HasTrivialMonodromyAt T q)
    (α : NormCochain B r) (v : NormCohomology F q) :
    (serreDGA p).dPage 1 r q (by omega) (e1OfNormCochain T r q α v) =
      e1OfNormCochain T (r + 1) q (normCoboundary B r α) v := by
  apply (e1FunEquiv T (r + 1) q).injective; funext b
  rw [e1FunEquiv_d1_of_trivialMonodromy T r q hT]
  simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  change (∑ i : Fin (r + 2), if hi : B.δ i b.1 ∈ B.nonDegenerate r then α.1 (B.δ i b.1) • v else 0) =
    (∑ i : Fin (r + 2), α.1 (B.δ i b.1)) • v
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
  · rw [dif_pos hi]
  · rw [dif_neg hi, α.2 _ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hi), zero_smul]

lemma e1OfNormCochain_mul_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    (hT₁ : HasTrivialMonodromyAt T q₁) (hT₂ : HasTrivialMonodromyAt T q₂)
    (α₁ : NormCochain B r₁) (v₁ : NormCohomology F q₁) (α₂ : NormCochain B r₂) (v₂ : NormCohomology F q₂) :
    (serreDGA p).eMul 1 (e1OfNormCochain T r₁ q₁ α₁ v₁) (e1OfNormCochain T r₂ q₂ α₂ v₂) =
      e1OfNormCochain T (r₁ + r₂) (q₁ + q₂) (normCup B α₁ α₂) (normCohomologyCup F v₁ v₂) := by
  apply (e1FunEquiv T (r₁ + r₂) (q₁ + q₂)).injective; funext b
  rw [e1FunEquiv_mul_of_trivialMonodromy T r₁ q₁ r₂ q₂ hT₁ hT₂]
  simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  change (if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then
      if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then
        normCohomologyCup F (α₁.1 _ • v₁) (α₂.1 _ • v₂) else 0 else 0) =
    (α₁.1 (B.map (frontFace r₁ r₂).op b.1) * α₂.1 (B.map (backFace r₁ r₂).op b.1)) • normCohomologyCup F v₁ v₂
  by_cases h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁
  · by_cases h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂
    · rw [dif_pos h₁, dif_pos h₂, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    · rw [dif_pos h₁, dif_neg h₂, α₂.2 _ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at h₂), mul_zero, zero_smul]
  · rw [dif_neg h₁, α₁.2 _ (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at h₁), zero_mul, zero_smul]

/-! ### 2. General `E_2` Page Map `e2FromNormTensorGen` and Bijectivity -/

private lemma mem_ker_diff1_iff' {E B : SSet.{0}} {p : E ⟶ B} {r q : ℕ} (x : (serreDGA p).E 1 r q) :
    x ∈ LinearMap.ker ((serreDGA p).diff 1 r (r + q)) ↔ (serreDGA p).dPage 1 r q (by omega) x = 0 := by
  simp only [LinearMap.mem_ker, FilteredMod2DGA.dPage, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff]

lemma mem_incomingRange1_dga_gen {C : FilteredMod2DGA.{0}} {r q : ℕ} (x : C.E 1 r q) :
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

private def toE2' (C : FilteredMod2DGA.{0}) (r q : ℕ) :
    LinearMap.ker (C.diff 1 r (r + q)) →ₗ[ZMod 2] C.E 2 r q :=
  (C.pageSuccEquiv 1 r (r + q)).symm.toLinearMap.comp
    (Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))).mkQ

private def e1OfCocycleKerGen {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    (hT : HasTrivialMonodromyAt T q) :
    normCocycles B r →ₗ[ZMod 2] NormCohomology F q →ₗ[ZMod 2] LinearMap.ker ((serreDGA p).diff 1 r (r + q)) where
  toFun α := (e1OfNormCochain T r q α.1).codRestrict (LinearMap.ker ((serreDGA p).diff 1 r (r + q))) fun _ =>
    (mem_ker_diff1_iff' _).mpr <| by
      rw [e1OfNormCochain_dPage_of_trivialMonodromy T r q hT, show normCoboundary B r α.1 = 0 from α.2, map_zero, LinearMap.zero_apply]
  map_add' α₁ α₂ := LinearMap.ext fun v => Subtype.ext <| by
    change e1OfNormCochain T r q (α₁.1 + α₂.1) v = e1OfNormCochain T r q α₁.1 v + e1OfNormCochain T r q α₂.1 v
    rw [map_add, LinearMap.add_apply]
  map_smul' c α := LinearMap.ext fun v => Subtype.ext <| by
    change e1OfNormCochain T r q (c • α.1) v = c • e1OfNormCochain T r q α.1 v
    rw [map_smul, LinearMap.smul_apply]

/-- Canonical map `NormCohomology B r ⊗ NormCohomology F q →ₗ (serreDGA p).E 2 r q` under trivial monodromy. -/
def e2FromNormTensorGen {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    (hT : HasTrivialMonodromyAt T q) :
    NormCohomology B r ⊗[ZMod 2] NormCohomology F q →ₗ[ZMod 2] (serreDGA p).E 2 r q :=
  let fCoc := (LinearMap.llcomp (ZMod 2) (NormCohomology F q) _ _ (toE2' (serreDGA p) r q)).comp
    (e1OfCocycleKerGen T r q hT)
  TensorProduct.lift <| Submodule.liftQ (normCoboundaries B r) fCoc fun α hα => LinearMap.ext fun v => by
    change ((serreDGA p).pageSuccEquiv 1 r (r + q)).symm
      ((Submodule.comap _ ((serreDGA p).incomingRange 1 r (r + q))).mkQ _) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change e1OfNormCochain T r q α.1 v ∈ (serreDGA p).incomingRange 1 r (r + q); rw [mem_incomingRange1_dga_gen]
    cases r with
    | zero =>
      rw [normCoboundaries, Submodule.mem_bot] at hα
      rw [show α.1 = 0 from congrArg Subtype.val hα, map_zero, LinearMap.zero_apply]
    | succ r' =>
      rcases hα with ⟨β, hβ⟩
      exact ⟨e1OfNormCochain T r' q β v, by
        rw [e1OfNormCochain_dPage_of_trivialMonodromy T r' q hT]
        exact congrArg (fun x => e1OfNormCochain T (r' + 1) q x v) (congrArg Subtype.val hβ)⟩

lemma pageSuccEquiv_e2FromNormTensorGen_tmul {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r q : ℕ) (hT : HasTrivialMonodromyAt T q)
    (α : normCocycles B r) (v : NormCohomology F q) :
    (serreDGA p).pageSuccEquiv 1 r (r + q) (e2FromNormTensorGen T r q hT (normCohomologyMk B r α ⊗ₜ v)) =
      (Submodule.comap (LinearMap.ker ((serreDGA p).diff 1 r (r + q))).subtype
        ((serreDGA p).incomingRange 1 r (r + q))).mkQ
        ⟨e1OfNormCochain T r q α.1 v, (mem_ker_diff1_iff' _).mpr <| by
          rw [e1OfNormCochain_dPage_of_trivialMonodromy T r q hT, show normCoboundary B r α.1 = 0 from α.2,
            map_zero, LinearMap.zero_apply]⟩ := by
  change (serreDGA p).pageSuccEquiv 1 r (r + q) (((serreDGA p).pageSuccEquiv 1 r (r + q)).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

private lemma pageSuccEquiv_sum_zero_mem {C : FilteredMod2DGA.{0}} {r q d : ℕ}
    (z : Fin d → C.E 2 r q) (y : Fin d → LinearMap.ker (C.diff 1 r (r + q)))
    (hy : ∀ i, C.pageSuccEquiv 1 r (r + q) (z i) =
      (Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))).mkQ (y i))
    (hsum : ∑ i : Fin d, z i = 0) :
    (∑ i : Fin d, (y i).1) ∈ C.incomingRange 1 r (r + q) := by
  have h1 : (Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))).mkQ
      (∑ i : Fin d, y i) = 0 := by
    rw [map_sum]
    calc ∑ i : Fin d, _ = ∑ i : Fin d, C.pageSuccEquiv 1 r (r + q) (z i) :=
        Finset.sum_congr rfl fun i _ => (hy i).symm
      _ = C.pageSuccEquiv 1 r (r + q) (∑ i : Fin d, z i) := (map_sum _ _ _).symm
      _ = 0 := by rw [hsum, map_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  simpa [Submodule.mem_comap] using h1

private lemma pageSuccEquiv_sum_eq {C : FilteredMod2DGA.{0}} {r q d : ℕ}
    (z : Fin d → C.E 2 r q) (y : Fin d → LinearMap.ker (C.diff 1 r (r + q)))
    (w : LinearMap.ker (C.diff 1 r (r + q))) (hw : (∑ i : Fin d, (y i).1) = w.1)
    (hy : ∀ i, C.pageSuccEquiv 1 r (r + q) (z i) =
      (Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))).mkQ (y i)) :
    C.pageSuccEquiv 1 r (r + q) (∑ i : Fin d, z i) =
      (Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))).mkQ w := by
  rw [map_sum]
  calc ∑ i : Fin d, C.pageSuccEquiv 1 r (r + q) (z i)
      = ∑ i : Fin d, (Submodule.comap _ _).mkQ (y i) := Finset.sum_congr rfl fun i _ => hy i
    _ = (Submodule.comap _ _).mkQ (∑ i : Fin d, y i) := (map_sum _ _ _).symm
    _ = (Submodule.comap _ _).mkQ w := congrArg _ (Subtype.ext (by simpa using hw))

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private def finBasisZMod2 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] :
    Σ d : ℕ, Module.Basis (Fin d) (ZMod 2) V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨Module.finrank (ZMod 2) V, Module.finBasis (ZMod 2) V⟩

/-- Bijectivity of `e2FromNormTensorGen` for any finite-dimensional trivial-monodromy fiber `F`. -/
lemma e2FromNormTensorGen_bijective {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hT : HasTrivialMonodromyAt T q) :
    Function.Bijective (e2FromNormTensorGen T r q hT) := by
  rcases finBasisZMod2 (NormCohomology F q) with ⟨d, basis⟩
  have hrep : ∀ t : NormCohomology B r ⊗[ZMod 2] NormCohomology F q,
      ∃ x : Fin d → NormCohomology B r, t = ∑ i : Fin d, x i ⊗ₜ[ZMod 2] basis i := fun t =>
    TensorProduct.induction_on t ⟨0, by simp⟩
      (fun u v => ⟨fun i => (basis.repr v i) • u, by
        conv_lhs => rw [← basis.sum_repr v]
        rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rcases zmod2_eq_zero_or_one (basis.repr v i) with hc | hc
        · rw [hc, zero_smul, zero_smul, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        · rw [hc, one_smul, one_smul]⟩)
      (fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨x₁ + x₂, by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (TensorProduct.add_tmul _ _ _).symm⟩)
  have hfactor : ∀ (k : ℕ) (y : (serreDGA p).E 1 k q),
      y = ∑ i : Fin d, e1OfNormCochain T k q
        ((normCochainFunEquiv B k).symm (fun s => basis.repr (e1FunEquiv T k q y s) i)) (basis i) := fun k y =>
    (e1FunEquiv T k q).injective <| funext fun s => by
      rw [map_sum, Finset.sum_apply]
      conv_lhs => rw [← basis.sum_repr (e1FunEquiv T k q y s)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
      change basis.repr (e1FunEquiv T k q y s) i • basis i =
        (if h : s.1 ∈ B.nonDegenerate k then basis.repr (e1FunEquiv T k q y ⟨s.1, h⟩) i else 0) • basis i
      rw [dif_pos s.2]
  have hcoord : ∀ (k : ℕ) (f : Fin d → NormCochain B k) (s : B.nonDegenerate k) (i : Fin d),
      basis.repr (e1FunEquiv T k q (∑ j : Fin d, e1OfNormCochain T k q (f j) (basis j)) s) i = (f i).1 s.1 :=
    fun k f s i => by
      rw [map_sum, Finset.sum_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
          map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro j _ hji
        simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
          map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  constructor
  · rw [injective_iff_map_eq_zero]; intro t ht
    obtain ⟨x, rfl⟩ := hrep t; choose α hα using fun i => Quotient.exists_rep (x i)
    have hx : (∑ i : Fin d, x i ⊗ₜ[ZMod 2] basis i) = ∑ i : Fin d, normCohomologyMk B r (α i) ⊗ₜ[ZMod 2] basis i :=
      Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ basis i) (hα i).symm
    rw [hx] at ht ⊢; rw [map_sum] at ht
    have hinc := pageSuccEquiv_sum_zero_mem (C := serreDGA p)
      (fun i => e2FromNormTensorGen T r q hT (normCohomologyMk B r (α i) ⊗ₜ basis i))
      (fun i => ⟨e1OfNormCochain T r q (α i).1 (basis i), (mem_ker_diff1_iff' _).mpr <| by
        rw [e1OfNormCochain_dPage_of_trivialMonodromy T r q hT, show normCoboundary B r (α i).1 = 0 from (α i).2,
          map_zero, LinearMap.zero_apply]⟩)
      (fun i => pageSuccEquiv_e2FromNormTensorGen_tmul T r q hT (α i) (basis i)) ht
    rw [mem_incomingRange1_dga_gen] at hinc
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : normCohomologyMk B r (α i) = 0 := by
      cases r with
      | zero =>
        have hα0 : α i = 0 := Subtype.ext <| (normCochainFunEquiv B 0).injective <| funext fun s => by
          have := hcoord 0 (fun j => (α j).1) s i
          rw [hinc, map_zero, Pi.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this; exact this.symm
        rw [hα0, map_zero]
      | succ r' =>
        rcases hinc with ⟨y, hy⟩
        let β : Fin d → NormCochain B r' := fun j =>
          (normCochainFunEquiv B r').symm (fun s => basis.repr (e1FunEquiv T r' q y s) j)
        have hdy : (serreDGA p).dPage 1 r' q (by omega) y =
            ∑ j : Fin d, e1OfNormCochain T (r' + 1) q (normCoboundary B r' (β j)) (basis j) := by
          conv_lhs => rw [hfactor r' y]
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => e1OfNormCochain_dPage_of_trivialMonodromy T r' q hT (β j) (basis j)
        have hbd : normCoboundary B r' (β i) = (α i).1 := (normCochainFunEquiv B (r' + 1)).injective <| funext fun s => by
          have h1 := hcoord (r' + 1) (fun j => normCoboundary B r' (β j)) s i
          have h2 := hcoord (r' + 1) (fun j => (α j).1) s i
          rw [← hdy, hy] at h1; exact h1.symm.trans h2
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β i, Subtype.ext hbd⟩
    rw [h0, TensorProduct.zero_tmul]
  · intro z; obtain ⟨⟨y, hy⟩, hzy⟩ := Quotient.exists_rep ((serreDGA p).pageSuccEquiv 1 r (r + q) z)
    let α : Fin d → NormCochain B r := fun i =>
      (normCochainFunEquiv B r).symm (fun s => basis.repr (e1FunEquiv T r q y s) i)
    have hyα : y = ∑ i : Fin d, e1OfNormCochain T r q (α i) (basis i) := hfactor r y
    have hα_coc : ∀ i : Fin d, normCoboundary B r (α i) = 0 := fun i =>
      (normCochainFunEquiv B (r + 1)).injective <| funext fun s => by
        have hd : ∑ j : Fin d, e1OfNormCochain T (r + 1) q (normCoboundary B r (α j)) (basis j) = 0 := by
          calc _ = ∑ j : Fin d, (serreDGA p).dPage 1 r q (by omega) (e1OfNormCochain T r q (α j) (basis j)) :=
                Finset.sum_congr rfl fun j _ => (e1OfNormCochain_dPage_of_trivialMonodromy T r q hT (α j) (basis j)).symm
            _ = (serreDGA p).dPage 1 r q (by omega) y := by rw [← map_sum, ← hyα]
            _ = 0 := (mem_ker_diff1_iff' y).mp hy
        have := hcoord (r + 1) (fun j => normCoboundary B r (α j)) s i
        rw [hd, map_zero, Pi.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this; exact this.symm
    refine ⟨∑ i : Fin d, normCohomologyMk B r ⟨α i, hα_coc i⟩ ⊗ₜ[ZMod 2] basis i,
      ((serreDGA p).pageSuccEquiv 1 r (r + q)).injective ?_⟩
    rw [map_sum (e2FromNormTensorGen T r q hT)]
    have hzy' : (Submodule.comap (LinearMap.ker ((serreDGA p).diff 1 r (r + q))).subtype
        ((serreDGA p).incomingRange 1 r (r + q))).mkQ ⟨y, hy⟩ = (serreDGA p).pageSuccEquiv 1 r (r + q) z := hzy
    let zVec : Fin d → (serreDGA p).E 2 r q := fun i =>
      e2FromNormTensorGen T r q hT (normCohomologyMk B r ⟨α i, hα_coc i⟩ ⊗ₜ basis i)
    let yVec : Fin d → LinearMap.ker ((serreDGA p).diff 1 r (r + q)) := fun i =>
      ⟨e1OfNormCochain T r q (α i) (basis i), (mem_ker_diff1_iff' _).mpr <| by
        rw [e1OfNormCochain_dPage_of_trivialMonodromy T r q hT, hα_coc i, map_zero, LinearMap.zero_apply]⟩
    exact (pageSuccEquiv_sum_eq (C := serreDGA p) zVec yVec ⟨y, hy⟩ hyα.symm
      (fun i => pageSuccEquiv_e2FromNormTensorGen_tmul T r q hT ⟨α i, hα_coc i⟩ (basis i))).trans hzy'

/-- Normalized `E_2` identification `(serreDGA p).E 2 r q ≃ₗ NormCohomology B r ⊗ NormCohomology F q`. -/
def e2NormEquivGen {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hT : HasTrivialMonodromyAt T q) :
    (serreDGA p).E 2 r q ≃ₗ[ZMod 2] NormCohomology B r ⊗[ZMod 2] NormCohomology F q :=
  (LinearEquiv.ofBijective (e2FromNormTensorGen T r q hT) (e2FromNormTensorGen_bijective T r q hT)).symm

/-- **General `E_2` identification:** `(serreDGA p).E 2 r q ≃ₗ H^r(B; 𝔽₂) ⊗ H^q(F; 𝔽₂)` for any
finite-dimensional trivial-monodromy fiber `F`. -/
def serreE2EquivGen {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (hT : HasTrivialMonodromyAt T q) :
    (serreDGA p).E 2 r q ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology B r ⊗[ZMod 2] Mod2CapProduct.Cohomology F q :=
  let _ : Module.Finite (ZMod 2) (NormCohomology F q) := Module.Finite.equiv (normCohomologyEquiv F q).symm
  (e2NormEquivGen T r q hT).trans (TensorProduct.congr (normCohomologyEquiv B r) (normCohomologyEquiv F q))

lemma serreE2EquivGen_apply_fromTensor {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r q : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)] (hT : HasTrivialMonodromyAt T q)
    (t : NormCohomology B r ⊗[ZMod 2] NormCohomology F q) :
    serreE2EquivGen T r q hT (e2FromNormTensorGen T r q hT t) =
      TensorProduct.congr (normCohomologyEquiv B r) (normCohomologyEquiv F q) t := by
  simp only [serreE2EquivGen, LinearEquiv.trans_apply]
  let _ : Module.Finite (ZMod 2) (NormCohomology F q) := Module.Finite.equiv (normCohomologyEquiv F q).symm
  have h : e2NormEquivGen T r q hT (e2FromNormTensorGen T r q hT t) = t :=
    LinearEquiv.apply_symm_apply (e2NormEquivGen T r q hT) t
  rw [h]

/-! ### 3. Multiplicativity and Base-Line Compatibility of `serreE2EquivGen` -/

private lemma eMul_mk' (C : FilteredMod2DGA.{0}) (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ}
    (z₁ : C.Z r p₁ (p₁ + q₁)) (z₂ : C.Z r p₂ (p₂ + q₂)) :
    C.eMul r (C.pageMk r p₁ (p₁ + q₁) z₁) (C.pageMk r p₂ (p₂ + q₂) z₂) =
      C.pageMk r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))
        ⟨C.castA (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1),
          C.castA_mem_Z (by omega) (C.mul_mem_Z z₁.2 z₂.2)⟩ := by
  unfold FilteredMod2DGA.eMul; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]

private lemma pageCast_rfl' (C : FilteredMod2DGA.{0}) {r p n : ℕ} (x : C.Page r p n) :
    C.pageCast r rfl rfl x = x :=
  Quotient.inductionOn' x fun _ => by change C.pageCast r rfl rfl (C.pageMk r p n _) = _; rw [FilteredMod2DGA.pageCast_mk]; rfl

private lemma pageCast_mem_incomingRange' (C : FilteredMod2DGA.{0}) {r p p' n n' : ℕ} (hp : p = p') (hn : n = n')
    {x : C.Page r p n} (hx : x ∈ C.incomingRange r p n) : C.pageCast r hp hn x ∈ C.incomingRange r p' n' := by
  subst hp; subst hn; rwa [pageCast_rfl']

private lemma pageMul_mem_incomingRange_right' (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} (hx : C.diff r p₁ n₁ x = 0) {y : C.Page r p₂ n₂} (hy : y ∈ C.incomingRange r p₂ n₂) :
    C.pageMul r x y ∈ C.incomingRange r (p₁ + p₂) (n₁ + n₂) := by
  unfold FilteredMod2DGA.incomingRange at hy ⊢; split_ifs at hy with h₂
  · rw [dif_pos ⟨by omega, by omega⟩]; rcases hy with ⟨w, hw⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw
    have hdw : C.diff r (p₂ - r) (n₂ - 1) w = C.pageCast r (Nat.sub_add_cancel h₂.1).symm (Nat.sub_add_cancel h₂.2).symm y := by
      rw [← hw, pageCast_trans_eq, pageCast_rfl']
    refine ⟨C.pageCast r (by omega) (by omega) (C.pageMul r x w), ?_⟩
    change C.pageCast r (Nat.sub_add_cancel (by omega : r ≤ p₁ + p₂)) (Nat.sub_add_cancel (by omega : 1 ≤ n₁ + n₂))
      (C.diff r _ _ (C.pageCast r _ _ (C.pageMul r x w))) = C.pageMul r x y
    rw [pageCast_diff_eq, pageCast_trans_eq, FilteredMod2DGA.diff_pageMul, hx, hdw, map_zero (C.pageMul r),
      LinearMap.zero_apply, map_zero (C.pageCast r (Nat.add_right_comm p₁ r (p₂ - r)) _), zero_add,
      pageCast_trans_eq, pageMul_pageCast_right, pageCast_trans_eq, pageCast_rfl']
  · rw [Submodule.mem_bot] at hy; rw [hy, map_zero (C.pageMul r x)]; exact Submodule.zero_mem _

private lemma pageMul_mem_incomingRange_left' (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} (hx : x ∈ C.incomingRange r p₁ n₁) {y : C.Page r p₂ n₂} (hy : C.diff r p₂ n₂ y = 0) :
    C.pageMul r x y ∈ C.incomingRange r (p₁ + p₂) (n₁ + n₂) := by
  unfold FilteredMod2DGA.incomingRange at hx ⊢; split_ifs at hx with h₁
  · rw [dif_pos ⟨by omega, by omega⟩]; rcases hx with ⟨w, hw⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw
    have hdw : C.diff r (p₁ - r) (n₁ - 1) w = C.pageCast r (Nat.sub_add_cancel h₁.1).symm (Nat.sub_add_cancel h₁.2).symm x := by
      rw [← hw, pageCast_trans_eq, pageCast_rfl']
    refine ⟨C.pageCast r (by omega) (by omega) (C.pageMul r w y), ?_⟩
    change C.pageCast r (Nat.sub_add_cancel (by omega : r ≤ p₁ + p₂)) (Nat.sub_add_cancel (by omega : 1 ≤ n₁ + n₂))
      (C.diff r _ _ (C.pageCast r _ _ (C.pageMul r w y))) = C.pageMul r x y
    rw [pageCast_diff_eq, pageCast_trans_eq, FilteredMod2DGA.diff_pageMul, hy, hdw, map_zero (C.pageMul r w),
      map_zero (C.pageCast r (Nat.add_assoc (p₁ - r) p₂ r).symm rfl), add_zero,
      pageCast_trans_eq, pageMul_pageCast_left, pageCast_trans_eq, pageCast_rfl']
  · rw [Submodule.mem_bot] at hx; rw [hx, map_zero (C.pageMul r), LinearMap.zero_apply]; exact Submodule.zero_mem _

private lemma eMul_mem_ker_diff1' (C : FilteredMod2DGA.{0}) {r₁ q₁ r₂ q₂ : ℕ} {y₁ : C.E 1 r₁ q₁} {y₂ : C.E 1 r₂ q₂}
    (hy₁ : y₁ ∈ LinearMap.ker (C.diff 1 r₁ (r₁ + q₁))) (hy₂ : y₂ ∈ LinearMap.ker (C.diff 1 r₂ (r₂ + q₂))) :
    C.eMul 1 y₁ y₂ ∈ LinearMap.ker (C.diff 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))) := by
  rw [LinearMap.mem_ker]; change C.diff 1 _ _ (C.pageCast 1 rfl _ (C.pageMul 1 y₁ y₂)) = 0
  rw [pageCast_diff_eq, FilteredMod2DGA.diff_pageMul, show C.diff 1 r₁ (r₁ + q₁) y₁ = 0 from hy₁,
    show C.diff 1 r₂ (r₂ + q₂) y₂ = 0 from hy₂, map_zero (C.pageMul 1), LinearMap.zero_apply, map_zero (C.pageMul 1 y₁),
    map_zero (C.pageCast 1 (Nat.add_right_comm r₁ 1 r₂) _), map_zero (C.pageCast 1 (Nat.add_assoc r₁ r₂ 1).symm rfl),
    add_zero, map_zero (C.pageCast 1 rfl _)]

private lemma pageSuccEquiv_eMul2' (C : FilteredMod2DGA.{0}) {r₁ q₁ r₂ q₂ : ℕ}
    (x₁ : C.E 2 r₁ q₁) (x₂ : C.E 2 r₂ q₂) (y₁ : C.E 1 r₁ q₁) (y₂ : C.E 1 r₂ q₂)
    (hy₁ : y₁ ∈ LinearMap.ker (C.diff 1 r₁ (r₁ + q₁))) (hy₂ : y₂ ∈ LinearMap.ker (C.diff 1 r₂ (r₂ + q₂)))
    (hx₁ : C.pageSuccEquiv 1 r₁ (r₁ + q₁) x₁ = (Submodule.comap _ (C.incomingRange 1 r₁ (r₁ + q₁))).mkQ ⟨y₁, hy₁⟩)
    (hx₂ : C.pageSuccEquiv 1 r₂ (r₂ + q₂) x₂ = (Submodule.comap _ (C.incomingRange 1 r₂ (r₂ + q₂))).mkQ ⟨y₂, hy₂⟩) :
    C.pageSuccEquiv 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)) (C.eMul 2 x₁ x₂) =
      (Submodule.comap _ (C.incomingRange 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)))).mkQ ⟨C.eMul 1 y₁ y₂, eMul_mem_ker_diff1' C hy₁ hy₂⟩ := by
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
  rw [eMul_mk' C 2 z₁ z₂, FilteredMod2DGA.pageSuccEquiv_mk]
  refine (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)))).subtype
    (C.incomingRange 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))))).mpr ?_
  change C.pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
      ⟨C.castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1),
        C.castA_mem_Z (by omega) (C.mul_mem_Z (C.Z_antitone_r (Nat.le_succ 1) _ _ z₁.2) (C.Z_antitone_r (Nat.le_succ 1) _ _ z₂.2))⟩ -
      C.eMul 1 y₁ y₂ ∈ C.incomingRange 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
  rw [(eMul_mk' C 1 ⟨z₁.1, C.Z_antitone_r (Nat.le_succ 1) _ _ z₁.2⟩ ⟨z₂.1, C.Z_antitone_r (Nat.le_succ 1) _ _ z₂.2⟩).symm]
  rw [show C.eMul 1 u₁ u₂ - C.eMul 1 y₁ y₂ = C.eMul 1 u₁ (u₂ - y₂) + C.eMul 1 (u₁ - y₁) y₂ by
    rw [map_sub (C.eMul 1 u₁) u₂ y₂, map_sub (C.eMul 1) u₁ y₁, LinearMap.sub_apply, sub_add_sub_cancel]]
  exact (C.incomingRange 1 _ _).add_mem
    (pageCast_mem_incomingRange' C rfl _ (pageMul_mem_incomingRange_right' C (C.pageSuccIncl 1 r₁ (r₁ + q₁) z₁).2 h2))
    (pageCast_mem_incomingRange' C rfl _ (pageMul_mem_incomingRange_left' C h1 hy₂))

private lemma e2FromNormTensorGen_mul_tmul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r₁ q₁ r₂ q₂ : ℕ) (hT₁ : HasTrivialMonodromyAt T q₁) (hT₂ : HasTrivialMonodromyAt T q₂)
    (hT₁₂ : HasTrivialMonodromyAt T (q₁ + q₂))
    (α₁ : normCocycles B r₁) (v₁ : NormCohomology F q₁) (α₂ : normCocycles B r₂) (v₂ : NormCohomology F q₂) :
    (serreDGA p).eMul 2 (e2FromNormTensorGen T r₁ q₁ hT₁ (normCohomologyMk B r₁ α₁ ⊗ₜ v₁))
        (e2FromNormTensorGen T r₂ q₂ hT₂ (normCohomologyMk B r₂ α₂ ⊗ₜ v₂)) =
      e2FromNormTensorGen T (r₁ + r₂) (q₁ + q₂) hT₁₂
        (normCohomologyCup B (normCohomologyMk B r₁ α₁) (normCohomologyMk B r₂ α₂) ⊗ₜ normCohomologyCup F v₁ v₂) := by
  apply ((serreDGA p).pageSuccEquiv 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))).injective
  have h1 := pageSuccEquiv_e2FromNormTensorGen_tmul T r₁ q₁ hT₁ α₁ v₁
  have h2 := pageSuccEquiv_e2FromNormTensorGen_tmul T r₂ q₂ hT₂ α₂ v₂
  rw [normCohomologyCup_mk, pageSuccEquiv_e2FromNormTensorGen_tmul]
  exact (pageSuccEquiv_eMul2' (serreDGA p) _ _ _ _ _ _ h1 h2).trans
    (congrArg (Submodule.mkQ _) (Subtype.ext (e1OfNormCochain_mul_of_trivialMonodromy T r₁ q₁ r₂ q₂ hT₁ hT₂ α₁.1 v₁ α₂.1 v₂)))

private lemma e2FromNormTensorGen_mul_all {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r₁ q₁ r₂ q₂ : ℕ) (hT₁ : HasTrivialMonodromyAt T q₁) (hT₂ : HasTrivialMonodromyAt T q₂)
    (hT₁₂ : HasTrivialMonodromyAt T (q₁ + q₂))
    (t₁ : NormCohomology B r₁ ⊗[ZMod 2] NormCohomology F q₁) (t₂ : NormCohomology B r₂ ⊗[ZMod 2] NormCohomology F q₂) :
    (serreDGA p).eMul 2 (e2FromNormTensorGen T r₁ q₁ hT₁ t₁) (e2FromNormTensorGen T r₂ q₂ hT₂ t₂) =
      e2FromNormTensorGen T (r₁ + r₂) (q₁ + q₂) hT₁₂
        ((TensorProduct.congr (normCohomologyEquiv B (r₁ + r₂)) (normCohomologyEquiv F (q₁ + q₂))).symm
          (tensorCup B F (TensorProduct.congr (normCohomologyEquiv B r₁) (normCohomologyEquiv F q₁) t₁)
            (TensorProduct.congr (normCohomologyEquiv B r₂) (normCohomologyEquiv F q₂) t₂))) := by
  let LHS := (((serreDGA p).eMul 2).comp (e2FromNormTensorGen T r₁ q₁ hT₁)).compl₂ (e2FromNormTensorGen T r₂ q₂ hT₂)
  let RHS := (((tensorCup B F).comp (TensorProduct.congr (normCohomologyEquiv B r₁) (normCohomologyEquiv F q₁)).toLinearMap).compl₂
    (TensorProduct.congr (normCohomologyEquiv B r₂) (normCohomologyEquiv F q₂)).toLinearMap).compr₂
      ((e2FromNormTensorGen T (r₁ + r₂) (q₁ + q₂) hT₁₂).comp
        (TensorProduct.congr (normCohomologyEquiv B (r₁ + r₂)) (normCohomologyEquiv F (q₁ + q₂))).symm.toLinearMap)
  have h : LHS = RHS := TensorProduct.ext' fun b₁ v₁ => TensorProduct.ext' fun b₂ v₂ =>
    Quotient.inductionOn' b₁ fun α₁ => Quotient.inductionOn' b₂ fun α₂ => by
      simp only [LHS, RHS, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hrhs : (TensorProduct.congr (normCohomologyEquiv B (r₁ + r₂)) (normCohomologyEquiv F (q₁ + q₂))).symm
          (tensorCup B F (TensorProduct.congr (normCohomologyEquiv B r₁) (normCohomologyEquiv F q₁) (normCohomologyMk B r₁ α₁ ⊗ₜ v₁))
            (TensorProduct.congr (normCohomologyEquiv B r₂) (normCohomologyEquiv F q₂) (normCohomologyMk B r₂ α₂ ⊗ₜ v₂))) =
          normCohomologyCup B (normCohomologyMk B r₁ α₁) (normCohomologyMk B r₂ α₂) ⊗ₜ normCohomologyCup F v₁ v₂ := by
        rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, tensorCup_tmul, TensorProduct.congr_symm, TensorProduct.congr_tmul]; rfl
      exact (e2FromNormTensorGen_mul_tmul T r₁ q₁ r₂ q₂ hT₁ hT₂ hT₁₂ α₁ v₁ α₂ v₂).trans
        (congrArg (e2FromNormTensorGen T (r₁ + r₂) (q₁ + q₂) hT₁₂) hrhs.symm)
  simpa only [LHS, RHS, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    congrArg (fun φ => φ t₁ t₂) h

/-- **Multiplicativity of `serreE2EquivGen`:** intertwines `(serreDGA p).eMul 2` with `tensorCup B F`. -/
theorem serreE2EquivGen_mul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q₁)] (hT₁ : HasTrivialMonodromyAt T q₁)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q₂)] (hT₂ : HasTrivialMonodromyAt T q₂)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F (q₁ + q₂))] (hT₁₂ : HasTrivialMonodromyAt T (q₁ + q₂))
    (x₁ : (serreDGA p).E 2 r₁ q₁) (x₂ : (serreDGA p).E 2 r₂ q₂) :
    serreE2EquivGen T (r₁ + r₂) (q₁ + q₂) hT₁₂ ((serreDGA p).eMul 2 x₁ x₂) =
      tensorCup B F (serreE2EquivGen T r₁ q₁ hT₁ x₁) (serreE2EquivGen T r₂ q₂ hT₂ x₂) := by
  have : Module.Finite (ZMod 2) (NormCohomology F q₁) := Module.Finite.equiv (normCohomologyEquiv F q₁).symm
  have : Module.Finite (ZMod 2) (NormCohomology F q₂) := Module.Finite.equiv (normCohomologyEquiv F q₂).symm
  obtain ⟨t₁, rfl⟩ := (e2FromNormTensorGen_bijective T r₁ q₁ hT₁).2 x₁
  obtain ⟨t₂, rfl⟩ := (e2FromNormTensorGen_bijective T r₂ q₂ hT₂).2 x₂
  rw [e2FromNormTensorGen_mul_all T r₁ q₁ r₂ q₂ hT₁ hT₂ hT₁₂ t₁ t₂,
    serreE2EquivGen_apply_fromTensor, serreE2EquivGen_apply_fromTensor, serreE2EquivGen_apply_fromTensor,
    LinearEquiv.apply_symm_apply]

lemma serreE2EquivGen_symm_base {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F 0)] (hT0 : HasTrivialMonodromyAt T 0)
    (x : Mod2CapProduct.Cohomology B r) :
    (serreE2EquivGen T r 0 hT0).symm (x ⊗ₜ[ZMod 2] cohomologyOne F) = baseClassEr p 2 r (le_refl 2) x := by
  obtain ⟨y, rfl⟩ := (normCohomologyEquiv B r).surjective x; refine Quotient.inductionOn' y fun α => ?_
  rw [LinearEquiv.symm_apply_eq]
  have h1 : baseClassEr p 2 r (le_refl 2) (normCohomologyEquiv B r (normCohomologyMk B r α)) =
      e2FromNormTensorGen T r 0 hT0 (normCohomologyMk B r α ⊗ₜ normUnitClass F) := by
    apply ((serreDGA p).pageSuccEquiv 1 r (r + 0)).injective
    simp only [baseClassEr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (serreDGA p).pageSuccEquiv 1 r (r + 0) ((serreDGA p).pageMk 2 r (r + 0) ⟨normCochainMap p r α.1, pullback_mem_Z α⟩) = _
    rw [pageSuccEquiv_e2FromNormTensorGen_tmul, FilteredMod2DGA.pageSuccEquiv_mk]
    congr 1; apply Subtype.ext; apply (e1FunEquiv T r 0).injective; funext b
    change e1FunEquiv T r 0 ((serreDGA p).pageMk 1 r (r + 0) ⟨normCochainMap p r α.1, pullback_mem_Z α⟩) b =
      e1FunEquiv T r 0 (e1OfNormCochain T r 0 α.1 (normUnitClass F)) b
    rw [e1FunEquiv_pullback_base T α b]; simp [e1OfNormCochain]
  change normCohomologyEquiv B r (normCohomologyMk B r α) ⊗ₜ cohomologyOne F =
    serreE2EquivGen T r 0 hT0 (baseClassEr p 2 r (le_refl 2) (normCohomologyEquiv B r (normCohomologyMk B r α)))
  rw [h1, serreE2EquivGen_apply_fromTensor]; rfl

/-- Concrete non-vacuous sanity check: the product fibration `K(ℤ/2, 1) ⊗ K(ℤ/2, 1) ⟶ K(ℤ/2, 1)`
has nontrivial `E_2^{1, 1}` isomorphic to `H^1(K(ℤ/2, 1)) ⊗ H^1(K(ℤ/2, 1))`. -/
theorem serreE2EquivGen_K1_prod_sanity :
    let _ : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology K1 1) := Module.Finite.equiv (em1CohomologyEquiv 1).symm
    (serreE2EquivGen (prodTrivialFibration K1 K1) 1 1 (hasTrivialMonodromyAt_prod K1 K1 1)).symm
      (em1Gen ⊗ₜ[ZMod 2] em1Gen) ≠ 0 := by
  intro _ h
  have h1 := (serreE2EquivGen (prodTrivialFibration K1 K1) 1 1 (hasTrivialMonodromyAt_prod K1 K1 1)).symm.injective
    (Eq.trans h (map_zero _).symm)
  have h2 := congrArg (TensorProduct.congr (em1CohomologyEquiv 1) (em1CohomologyEquiv 1)) h1
  rw [TensorProduct.congr_tmul] at h2; unfold em1Gen at h2; rw [em1CohomologyEquiv_genPow, map_zero] at h2
  have h3 := congrArg (TensorProduct.lid (ZMod 2) (ZMod 2)) h2
  simp at h3

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
