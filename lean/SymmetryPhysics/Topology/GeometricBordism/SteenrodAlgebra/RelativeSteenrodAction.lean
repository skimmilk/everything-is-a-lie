/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.RelativeCupSteenrod
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SimplicialAdemRelations
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAModules

/-!
# Relative Mod-2 Steenrod Algebra Action and Shifted `𝒜`-Modules

Lifts the full simplicial Adem relations to relative mod-2 cohomology `RelCohomology S A n`
and `topRelCohomology X A n`, equipping relative cohomology with a natural graded left action
of the full mod-2 Steenrod algebra `SteenrodAlgebra`:

1. **Quotient face complex (`quotientFaceComplex`, `relToQuotCohomology_injective`):**
   collapsing `A : S.Subcomplex` to a basepoint `none` gives a `SimplicialFaceComplex` with
   an injective linear map `H^n(S, A; 𝔽₂) ↪ H^n(S / A; 𝔽₂)` intertwining `relSq` and `sq`.
2. **Relative Adem relations (`relSq_adem_relation`):** full Adem relations for all
   `0 < a < 2 * b` on `RelCohomology S A n`.
3. **Graded `𝒜`-module action (`relSteenrodAct`, `topRelSteenrodAct`, `relAModule`,
   `shiftedRelAModule`):** natural left `𝒜`-module structure on `topRelCohomology X A`, with
   degree-shifted `shiftedRelAModule X A k` (`carrier t = topRelCohomology X A (t + k)`) for
   Thom spaces `Mθ θ`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

universe u

/-! ### 1. Quotient Face Complex `S / A` and Relative Adem Relations -/

private lemma subcomplex_delta_mem {S : SSet.{u}} (A : S.Subcomplex) {n : ℕ}
    (i : Fin (n + 2)) {σ : S _⦋n + 1⦌} (hσ : σ ∈ A.obj (op ⦋n + 1⦌)) :
    S.δ i σ ∈ A.obj (op ⦋n⦌) :=
  A.map (SimplexCategory.δ i).op hσ

/-- Face complex obtained by collapsing a subcomplex `A : S.Subcomplex` to a single point `none`. -/
abbrev quotientFaceComplex (S : SSet.{u}) (A : S.Subcomplex) : SimplicialFaceComplex.{u} where
  simplex n := Option { σ : S _⦋n⦌ // σ ∉ A.obj (op ⦋n⦌) }
  face i τ := match τ with
    | none => none
    | some ⟨σ, _⟩ => if h : S.δ i σ ∈ A.obj (op ⦋_⦌) then none else some ⟨S.δ i σ, h⟩
  face_face i j τ hij := by
    cases τ with
    | none => rfl
    | some s =>
      rcases s with ⟨σ, hσ⟩
      have hff : S.δ i (S.δ j.succ σ) = S.δ j (S.δ i.castSucc σ) :=
        (ssetToFaceComplex S).face_face i j σ hij
      by_cases h1 : S.δ j.succ σ ∈ A.obj (op ⦋_⦌)
      · have h1' : S.δ j (S.δ i.castSucc σ) ∈ A.obj (op ⦋_⦌) := hff ▸ subcomplex_delta_mem A i h1
        by_cases h2 : S.δ i.castSucc σ ∈ A.obj (op ⦋_⦌)
        · simp [h1, h2]
        · simp [h1, h2, h1']
      · by_cases h2 : S.δ i.castSucc σ ∈ A.obj (op ⦋_⦌)
        · have h2' : S.δ i (S.δ j.succ σ) ∈ A.obj (op ⦋_⦌) := hff.symm ▸ subcomplex_delta_mem A j h2
          simp [h1, h2, h2']
        · simp only [dif_neg h1, dif_neg h2, hff]

/-- Canonical quotient simplicial map `ssetToFaceComplex S → quotientFaceComplex S A`. -/
def quotProjMap (S : SSet.{u}) (A : S.Subcomplex) :
    SimplicialMap (ssetToFaceComplex S) (quotientFaceComplex S A) where
  toFun σ := if h : σ ∈ A.obj (op ⦋_⦌) then none else some ⟨σ, h⟩
  map_face i σ := by
    by_cases hσ : σ ∈ A.obj (op ⦋_⦌)
    · simp [quotientFaceComplex, hσ, subcomplex_delta_mem A i hσ]
    · simp [quotientFaceComplex, hσ]

private lemma restrictFace_none (S : SSet.{u}) (A : S.Subcomplex) {p m : ℕ}
    (f : Fin (p + 1) ↪o Fin (m + 1)) :
    (quotientFaceComplex S A).restrictFace f none = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb f)
  induction d with
  | zero =>
    have hf : f = RelEmbedding.refl (· ≤ ·) := orderEmb_fin_self_eq_refl f
    subst hf; exact (quotientFaceComplex S A).restrictFace_refl none
  | succ d ih =>
    let k := maxMissing f
    let f' := factorThroughSuccAbove f k (maxMissing_not_mem f)
    rw [← factorThroughSuccAbove_trans f k (maxMissing_not_mem f),
      (quotientFaceComplex S A).restrictFace_factor, ih f']

/-- Embed a relative cochain `α ∈ relCochains S A n` as a cochain on `quotientFaceComplex S A`
vanishing on the collapsed basepoint `none`. -/
def relCochainToQuot (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ} (α : relCochains S A n)
    (τ : (quotientFaceComplex S A).simplex n) : ZMod 2 :=
  match τ with
  | none => 0
  | some ⟨σ, _⟩ => α.1 σ

private lemma relCochainToQuot_comp_proj (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ}
    (α : relCochains S A n) (σ : S _⦋n⦌) :
    relCochainToQuot S A α ((quotProjMap S A).toFun σ) = α.1 σ := by
  simp only [quotProjMap]
  split_ifs with h
  · exact ((relCochains_mem_iff S A α.1).mp α.2 σ h).symm
  · rfl

private lemma coboundary_relCochainToQuot (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ}
    (α : relCochains S A n) :
    SimplicialOrderFaces.coboundary (quotientFaceComplex S A) n (relCochainToQuot S A α) =
      relCochainToQuot S A ⟨Mod2CapProduct.coboundary S n α.1,
        (relCochains_mem_iff S A _).mpr fun σ hσ => by
          change ∑ i : Fin (n + 2), α.1 (S.δ i σ) = 0
          exact Finset.sum_eq_zero fun i _ => (relCochains_mem_iff S A α.1).mp α.2 (S.δ i σ) (subcomplex_delta_mem A i hσ)⟩ := by
  funext τ
  cases τ with
  | none => change ∑ _ : Fin (n + 2), (0 : ZMod 2) = 0; simp
  | some s =>
    rcases s with ⟨σ, hσ⟩
    change ∑ i : Fin (n + 2), relCochainToQuot S A α ((quotientFaceComplex S A).face i (some ⟨σ, hσ⟩)) =
      ∑ i : Fin (n + 2), α.1 (S.δ i σ)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hface : (quotientFaceComplex S A).face i (some ⟨σ, hσ⟩) = (quotProjMap S A).toFun (S.δ i σ) := rfl
    rw [hface, relCochainToQuot_comp_proj]

private lemma cupIAt_relCochainToQuot (S : SSet.{u}) (A : S.Subcomplex) (p q i m : ℕ)
    (α : relCochains S A p) (β : relCochains S A q) :
    cupIAt (quotientFaceComplex S A) p q i m (relCochainToQuot S A α) (relCochainToQuot S A β) =
      relCochainToQuot S A ⟨cupIAt (ssetToFaceComplex S) p q i m α.1 β.1,
        cupIAt_mem_relCochains_left S A p q i m α.2 β.1⟩ := by
  funext τ
  cases τ with
  | none =>
    refine Finset.sum_eq_zero fun U _ => ?_
    have hev : evalFace (quotientFaceComplex S A) (relCochainToQuot S A α) (cupASet U) none = 0 := by
      unfold evalFace; split_ifs with h
      · rw [restrictFace_none]; rfl
      · rfl
    rw [hev, zero_mul]
  | some s =>
    rcases s with ⟨σ, hσ⟩
    have hproj : (quotProjMap S A).toFun σ = some ⟨σ, hσ⟩ := dif_neg hσ
    rw [← hproj]
    have hpb := congrFun (pullback_cupIAt (quotProjMap S A) p q i m
      (relCochainToQuot S A α) (relCochainToQuot S A β)) σ
    have hα : pullback (quotProjMap S A) p (relCochainToQuot S A α) = α.1 :=
      funext (relCochainToQuot_comp_proj S A α)
    have hβ : pullback (quotProjMap S A) q (relCochainToQuot S A β) = β.1 :=
      funext (relCochainToQuot_comp_proj S A β)
    rw [hα, hβ] at hpb
    exact hpb.trans (relCochainToQuot_comp_proj S A ⟨cupIAt (ssetToFaceComplex S) p q i m α.1 β.1,
      cupIAt_mem_relCochains_left S A p q i m α.2 β.1⟩ σ).symm

/-- Canonical linear map `H^n(S, A; 𝔽₂) →ₗ H^n(S / A; 𝔽₂)` induced by collapsing `A`. -/
def relToQuotCohomology (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    RelCohomology S A n →ₗ[ZMod 2] SimplicialOrderFaces.Cohomology (quotientFaceComplex S A) n :=
  Submodule.mapQ (relCoboundaries S A n) (CoboundaryInCocycle (quotientFaceComplex S A) n)
    { toFun := fun α => ⟨relCochainToQuot S A ⟨α.1, α.2.1⟩, by
        change SimplicialOrderFaces.coboundary (quotientFaceComplex S A) n _ = 0
        rw [coboundary_relCochainToQuot]
        funext τ; cases τ with
        | none => rfl
        | some s => exact congrFun (show Mod2CapProduct.coboundary S n α.1 = 0 from α.2.2) s.1⟩
      map_add' := fun _ _ => Subtype.ext (funext fun τ => by cases τ <;> simp [relCochainToQuot])
      map_smul' := fun _ _ => Subtype.ext (funext fun τ => by cases τ <;> simp [relCochainToQuot]) }
    (by
      cases n with
      | zero => simp [relCoboundaries]
      | succ m =>
        rintro _ ⟨β, rfl⟩
        exact ⟨relCochainToQuot S A β, coboundary_relCochainToQuot S A β⟩)

/-- `relToQuotCohomology` is injective in every degree `n : ℕ`. -/
theorem relToQuotCohomology_injective (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Function.Injective (relToQuotCohomology S A n) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Quotient.inductionOn' x (fun α h => ?_) hx
  have hmem : (⟨relCochainToQuot S A ⟨α.1, α.2.1⟩, by
      change SimplicialOrderFaces.coboundary (quotientFaceComplex S A) n _ = 0
      rw [coboundary_relCochainToQuot]; funext τ; cases τ with
      | none => rfl
      | some s => exact congrFun (show Mod2CapProduct.coboundary S n α.1 = 0 from α.2.2) s.1⟩ :
      Cocycle (quotientFaceComplex S A) n) ∈ CoboundaryInCocycle (quotientFaceComplex S A) n :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  cases n with
  | zero =>
    rw [CoboundaryInCocycle, Submodule.mem_comap, Submodule.coe_subtype, Coboundary, Submodule.mem_bot] at hmem
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [relCoboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ
    rw [← relCochainToQuot_comp_proj S A ⟨α.1, α.2.1⟩ σ]
    exact congrFun hmem ((quotProjMap S A).toFun σ)
  | succ m =>
    rw [CoboundaryInCocycle, Submodule.mem_comap, Submodule.coe_subtype] at hmem
    rcases hmem with ⟨β, hβ⟩
    have hnone : ∑ _ : Fin (m + 2), β none = 0 := congrFun hβ none
    let β' : Cochain (quotientFaceComplex S A) m := fun τ => β τ + β none
    let β₀ : Mod2Cochain S m := fun σ => β' ((quotProjMap S A).toFun σ)
    have hβ₀_rel : β₀ ∈ relCochains S A m :=
      (relCochains_mem_iff S A β₀).mpr fun σ hσ => by
        simp only [β₀, β', quotProjMap, dif_pos hσ, Mod2CapProduct.zmod2_add_self]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨β₀, hβ₀_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
    change ∑ i : Fin (m + 2), (β ((quotProjMap S A).toFun (S.δ i σ)) + β none) = α.1 σ
    rw [Finset.sum_add_distrib, hnone, add_zero]
    have hsum : ∑ i : Fin (m + 2), β ((quotProjMap S A).toFun (S.δ i σ)) =
        SimplicialOrderFaces.coboundary (quotientFaceComplex S A) m β ((quotProjMap S A).toFun σ) :=
      Finset.sum_congr rfl fun i _ => congrArg β ((quotProjMap S A).map_face i σ)
    rw [hsum, hβ]; exact relCochainToQuot_comp_proj S A ⟨α.1, α.2.1⟩ σ

private lemma relToQuotCohomology_cast (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (x : RelCohomology S A m) :
    relToQuotCohomology S A n (relCohomologyCast S A h x) =
      SteenrodSquares.cohomologyCast h (relToQuotCohomology S A m x) := by
  subst h; rfl

private lemma relToQuotCohomology_relSq (S : SSet.{u}) (A : S.Subcomplex) (n k : ℕ)
    (x : RelCohomology S A n) :
    relToQuotCohomology S A (n + k) (relSq S A n k x) =
      sq (quotientFaceComplex S A) n k (relToQuotCohomology S A n x) := by
  by_cases hkn : k ≤ n
  · refine Quotient.inductionOn' x fun α => ?_
    change relToQuotCohomology S A (n + k) (relSq S A n k (relCohomologyMk S A n α)) = _
    rw [relSq_mk_of_le S A hkn α]
    have hL : ∀ (hc : cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) α.1 α.1 ∈ relCocycles S A (n + k)),
        relToQuotCohomology S A (n + k) (relCohomologyMk S A (n + k) ⟨_, hc⟩) =
        cohomologyClass (relCochainToQuot S A ⟨cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) α.1 α.1, hc.1⟩) (by
          change SimplicialOrderFaces.coboundary (quotientFaceComplex S A) (n + k) _ = 0
          rw [coboundary_relCochainToQuot]; funext τ; cases τ with
          | none => rfl
          | some s => exact congrFun (show Mod2CapProduct.coboundary S (n + k) _ = 0 from hc.2) s.1) := fun _ => rfl
    have hR : relToQuotCohomology S A n (relCohomologyMk S A n α) =
        cohomologyClass (relCochainToQuot S A ⟨α.1, α.2.1⟩) (by
          change SimplicialOrderFaces.coboundary (quotientFaceComplex S A) n _ = 0
          rw [coboundary_relCochainToQuot]; funext τ; cases τ with
          | none => rfl
          | some s => exact congrFun (show Mod2CapProduct.coboundary S n α.1 = 0 from α.2.2) s.1) := rfl
    rw [hL _, show relToQuotCohomology S A n (Quotient.mk'' α) = _ from hR,
      sq_class_of_le (quotientFaceComplex S A) hkn]
    exact congrArg (Submodule.Quotient.mk (p := CoboundaryInCocycle (quotientFaceComplex S A) (n + k)))
      (Subtype.ext (cupIAt_relCochainToQuot S A n n (n - k) (n + k) ⟨α.1, α.2.1⟩ ⟨α.1, α.2.1⟩).symm)
  · rw [relSq_of_gt S A (lt_of_not_ge hkn), sq_of_gt (quotientFaceComplex S A) (lt_of_not_ge hkn), map_zero]

lemma relSq_zero (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) (x : RelCohomology S A n) :
    relSq S A n 0 x = x := by
  have h := relToQuotCohomology_relSq S A n 0 x
  rw [sq_zero] at h
  exact relToQuotCohomology_injective S A n h

/-- **Full Relative Simplicial Adem Relations:** for every `S : SSet`, `A : S.Subcomplex`,
`n, a, b : ℕ` with `0 < a < 2 * b`, and `x : RelCohomology S A n`,
`Sq^a (Sq^b x) = ∑_{c = 0}^{⌊a/2⌋} C(b - c - 1, a - 2c) • Sq^{a + b - c} (Sq^c x)`. -/
theorem relSq_adem_relation (S : SSet.{u}) (A : S.Subcomplex) (n a b : ℕ)
    (ha : 0 < a) (hab : a < 2 * b) (x : RelCohomology S A n) :
    relSq S A (n + b) a (relSq S A n b x) =
      ∑ c : Fin (a / 2 + 1),
        (Nat.choose (b - c.1 - 1) (a - 2 * c.1) : ZMod 2) •
          relCohomologyCast S A (by have := c.isLt; omega : (n + c.1) + (a + b - c.1) = (n + b) + a)
            (relSq S A (n + c.1) (a + b - c.1) (relSq S A n c.1 x)) := by
  apply relToQuotCohomology_injective S A ((n + b) + a)
  rw [relToQuotCohomology_relSq, relToQuotCohomology_relSq,
    simplicial_steenrod_adem_relation (quotientFaceComplex S A) n a b ha hab (relToQuotCohomology S A n x),
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, relToQuotCohomology_cast, relToQuotCohomology_relSq, relToQuotCohomology_relSq]

/-! ### 2. Graded Left `𝒜`-Module Action on Relative Cohomology -/

/-- Direct-sum relative Steenrod square `Sq^k` on `⨁_n H^n(S, A; 𝔽₂)`. -/
def relDirectSumSq (S : SSet.{u}) (A : S.Subcomplex) (k : ℕ) :
    DirectSum ℕ (RelCohomology S A) →ₗ[ZMod 2] DirectSum ℕ (RelCohomology S A) :=
  DirectSum.toModule (ZMod 2) ℕ (DirectSum ℕ (RelCohomology S A)) fun n =>
    (DirectSum.lof (ZMod 2) ℕ (RelCohomology S A) (n + k)).comp (relSq S A n k)

private lemma relDirectSumSq_of (S : SSet.{u}) (A : S.Subcomplex) (k n : ℕ) (x : RelCohomology S A n) :
    relDirectSumSq S A k (DirectSum.of (RelCohomology S A) n x) =
      DirectSum.of (RelCohomology S A) (n + k) (relSq S A n k x) := by
  rw [← DirectSum.lof_eq_of (ZMod 2), relDirectSumSq, DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]

private lemma of_relCohomologyCast (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (x : RelCohomology S A m) :
    DirectSum.of (RelCohomology S A) n (relCohomologyCast S A h x) =
      DirectSum.of (RelCohomology S A) m x := by subst h; rfl

/-- Full `SteenrodAlgebra` action `𝒜 →ₐ End_{𝔽₂}(⨁_n H^n(S, A; 𝔽₂))` sending `sqGen k ↦ relDirectSumSq S A k`. -/
def relSteenrodAlgHom (S : SSet.{u}) (A : S.Subcomplex) :
    SteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (DirectSum ℕ (RelCohomology S A)) :=
  steenrodLift (relDirectSumSq S A)
    (LinearMap.ext fun z => DirectSum.induction_on z (map_zero _)
      (fun n x => by rw [relDirectSumSq_of, relSq_zero]; rfl) (fun u v hu hv => by rw [map_add, hu, hv]; rfl))
    (fun a b ha hab => LinearMap.ext fun z => DirectSum.induction_on z
      (by simp only [map_zero])
      (fun n x => by
        change relDirectSumSq S A a (relDirectSumSq S A b (DirectSum.of _ n x)) =
          (∑ c ∈ Finset.range (a / 2 + 1), (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
            (relDirectSumSq S A (a + b - c) * relDirectSumSq S A c)) (DirectSum.of _ n x)
        rw [LinearMap.sum_apply, relDirectSumSq_of, relDirectSumSq_of, relSq_adem_relation S A n a b ha hab x,
          map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [LinearMap.smul_apply, Module.End.mul_apply, ← DirectSum.lof_eq_of (ZMod 2), map_smul,
          DirectSum.lof_eq_of, of_relCohomologyCast, relDirectSumSq_of, relDirectSumSq_of])
      (fun u v hu hv => by simp only [Module.End.mul_apply, map_add, LinearMap.sum_apply, LinearMap.smul_apply] at hu hv ⊢; rw [hu, hv]))

private lemma relSteenrodAlgHom_mem_deg (S : SSet.{u}) (A : S.Subcomplex) {p : ℕ}
    {a : SteenrodAlgebra} (ha : a ∈ steenrodDeg p) (q : ℕ) (x : RelCohomology S A q) :
    relSteenrodAlgHom S A a (DirectSum.of (RelCohomology S A) q x) =
      DirectSum.of (RelCohomology S A) (q + p) ((relSteenrodAlgHom S A a (DirectSum.of (RelCohomology S A) q x)) (q + p)) := by
  induction ha using Submodule.span_induction generalizing q x with
  | mem y hy =>
    rcases hy with ⟨I, rfl, rfl⟩
    induction I generalizing q x with
    | nil =>
      rw [sqMonomial_nil, map_one, Module.End.one_apply, List.sum_nil, Nat.add_zero, DirectSum.of_eq_same]
    | cons k L ih =>
      rw [sqMonomial_cons, map_mul, Module.End.mul_apply, ih q x, relSteenrodAlgHom, steenrodLift_sqGen,
        relDirectSumSq_of]
      have hdeg : q + L.sum + k = q + (k :: L).sum := by rw [List.sum_cons]; omega
      rw [← of_relCohomologyCast S A hdeg, DirectSum.of_eq_same]
  | zero => simp
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, DirectSum.add_apply, map_add, ← ih₁, ← ih₂]
  | smul r y _ ih =>
    rw [map_smul, LinearMap.smul_apply, DirectSum.smul_apply]
    have hsm : DirectSum.of (RelCohomology S A) (q + p) (r • (relSteenrodAlgHom S A y (DirectSum.of _ q x)) (q + p)) =
        r • DirectSum.of (RelCohomology S A) (q + p) ((relSteenrodAlgHom S A y (DirectSum.of _ q x)) (q + p)) := by
      rw [← DirectSum.lof_eq_of (ZMod 2), map_smul, DirectSum.lof_eq_of]
    rw [hsm, ← ih]

/-- Homogeneous left action of `𝒜_p` on `RelCohomology S A q →ₗ RelCohomology S A (q + p)`. -/
def relSteenrodAct (S : SSet.{u}) (A : S.Subcomplex) (p q : ℕ) :
    steenrodDeg p →ₗ[ZMod 2] (RelCohomology S A q →ₗ[ZMod 2] RelCohomology S A (q + p)) where
  toFun a :=
    { toFun := fun x => (relSteenrodAlgHom S A a.1 (DirectSum.of (RelCohomology S A) q x)) (q + p)
      map_add' := fun x y => by simp [map_add, DirectSum.add_apply]
      map_smul' := fun r x => by
        change (relSteenrodAlgHom S A a.1 (DirectSum.lof (ZMod 2) ℕ (RelCohomology S A) q (r • x))) (q + p) = _
        rw [map_smul, map_smul, DirectSum.smul_apply]; rfl }
  map_add' a b := LinearMap.ext fun x => by simp [map_add, LinearMap.add_apply, DirectSum.add_apply]
  map_smul' r a := LinearMap.ext fun x => by simp [map_smul, LinearMap.smul_apply, DirectSum.smul_apply]

@[simp] lemma relSteenrodAct_sqGen (S : SSet.{u}) (A : S.Subcomplex) (p q : ℕ)
    (x : RelCohomology S A q) :
    relSteenrodAct S A p q ⟨sqGen p, sqGen_mem_steenrodDeg p⟩ x = relSq S A q p x := by
  change (relSteenrodAlgHom S A (sqGen p) (DirectSum.of _ q x)) (q + p) = _
  rw [relSteenrodAlgHom, steenrodLift_sqGen, relDirectSumSq_of, DirectSum.of_eq_same]

lemma relSteenrodAct_one (S : SSet.{u}) (A : S.Subcomplex) (q : ℕ) (x : RelCohomology S A q) :
    relSteenrodAct S A 0 q ⟨1, one_mem_steenrodDeg⟩ x = x := by
  change (relSteenrodAlgHom S A 1 (DirectSum.of _ q x)) (q + 0) = x
  rw [map_one, Module.End.one_apply]
  exact DirectSum.of_eq_same q x

lemma relSteenrodAct_mul (S : SSet.{u}) (A : S.Subcomplex) (p₁ p₂ q : ℕ)
    (a : steenrodDeg p₁) (b : steenrodDeg p₂) (x : RelCohomology S A q) :
    relSteenrodAct S A (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩ x =
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸
        relSteenrodAct S A p₁ (q + p₂) a (relSteenrodAct S A p₂ q b x) := by
  have hcast : ∀ {m n : ℕ} (h : m = n) (z : RelCohomology S A m),
      (DirectSum.of (RelCohomology S A) m z) n = h ▸ z := by rintro _ _ rfl _; exact DirectSum.of_eq_same _ _
  change (relSteenrodAlgHom S A (a.1 * b.1) (DirectSum.of _ q x)) (q + (p₁ + p₂)) = _
  rw [map_mul, Module.End.mul_apply, relSteenrodAlgHom_mem_deg S A b.2 q x,
    relSteenrodAlgHom_mem_deg S A a.2 (q + p₂) _]
  exact hcast (by omega) _

/-- Naturality of `relSteenrodAct` under simplicial pair maps `(S₁, A₁) → (S₂, A₂)`. -/
theorem relCohomologyMap_relSteenrodAct {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (p q : ℕ) (a : steenrodDeg p) (x : RelCohomology S₂ A₂ q) :
    relCohomologyMap f hf (q + p) (relSteenrodAct S₂ A₂ p q a x) =
      relSteenrodAct S₁ A₁ p q a (relCohomologyMap f hf q x) := by
  let fDS : DirectSum ℕ (RelCohomology S₂ A₂) →ₗ[ZMod 2] DirectSum ℕ (RelCohomology S₁ A₁) :=
    DirectSum.toModule (ZMod 2) ℕ _ fun n =>
      (DirectSum.lof (ZMod 2) ℕ (RelCohomology S₁ A₁) n).comp (relCohomologyMap f hf n)
  have hfDS_of : ∀ n (y : RelCohomology S₂ A₂ n),
      fDS (DirectSum.of _ n y) = DirectSum.of _ n (relCohomologyMap f hf n y) := fun n y => by
    rw [← DirectSum.lof_eq_of (ZMod 2), DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]
  have hfDS_comm : ∀ (α : SteenrodAlgebra) (z : DirectSum ℕ (RelCohomology S₂ A₂)),
      fDS (relSteenrodAlgHom S₂ A₂ α z) = relSteenrodAlgHom S₁ A₁ α (fDS z) := fun α => by
    obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel α
    induction u using FreeAlgebra.induction with
    | grade0 r => intro z; simp [Algebra.algebraMap_eq_smul_one]
    | grade1 k =>
      intro z; refine DirectSum.induction_on z (by simp) (fun n y => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
      change fDS (relSteenrodAlgHom S₂ A₂ (sqGen k) (DirectSum.of _ n y)) =
        relSteenrodAlgHom S₁ A₁ (sqGen k) (fDS (DirectSum.of _ n y))
      rw [relSteenrodAlgHom, relSteenrodAlgHom, steenrodLift_sqGen, steenrodLift_sqGen,
        relDirectSumSq_of, hfDS_of, hfDS_of, relDirectSumSq_of, relCohomologyMap_relSq]
    | add u v ihu ihv =>
      intro z
      have h : RingQuot.mkAlgHom (ZMod 2) SteenrodRel (u + v) =
          RingQuot.mkAlgHom (ZMod 2) SteenrodRel u + RingQuot.mkAlgHom (ZMod 2) SteenrodRel v := map_add _ u v
      rw [h]; simp only [map_add, LinearMap.add_apply, ihu, ihv]
    | mul u v ihu ihv =>
      intro z
      have h : RingQuot.mkAlgHom (ZMod 2) SteenrodRel (u * v) =
          RingQuot.mkAlgHom (ZMod 2) SteenrodRel u * RingQuot.mkAlgHom (ZMod 2) SteenrodRel v := map_mul _ u v
      rw [h]; simp only [map_mul, Module.End.mul_apply, ihu, ihv]
  have h1 := congrArg (fun z : DirectSum ℕ (RelCohomology S₁ A₁) => z (q + p)) (hfDS_comm a.1 (DirectSum.of _ q x))
  rw [relSteenrodAlgHom_mem_deg S₂ A₂ a.2 q x, hfDS_of, DirectSum.of_eq_same, hfDS_of] at h1
  exact h1

/-- Topological relative `𝒜`-action `𝒜_p × H^q(X, A; 𝔽₂) → H^{q+p}(X, A; 𝔽₂)`. -/
def topRelSteenrodAct (X : Type) [TopologicalSpace X] (A : Set X) (p q : ℕ) :
    steenrodDeg p →ₗ[ZMod 2] (topRelCohomology X A q →ₗ[ZMod 2] topRelCohomology X A (q + p)) :=
  relSteenrodAct (topSSet X) (subspaceSubcomplex X A) p q

lemma topRelCohomologyMap_relSteenrodAct {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B)
    (p q : ℕ) (a : steenrodDeg p) (x : topRelCohomology Y B q) :
    topRelCohomologyMap f hAB (q + p) (topRelSteenrodAct Y B p q a x) =
      topRelSteenrodAct X A p q a (topRelCohomologyMap f hAB q x) :=
  relCohomologyMap_relSteenrodAct (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex Y B)
    (topSSetMap f) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)) p q a x

/-- `GradedAModule` structure on `topRelCohomology X A`. -/
def relAModule (X : Type) [TopologicalSpace X] (A : Set X) : GradedAModule where
  carrier := topRelCohomology X A
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA := topRelSteenrodAct X A
  actA_one := relSteenrodAct_one (topSSet X) (subspaceSubcomplex X A)
  actA_mul := relSteenrodAct_mul (topSSet X) (subspaceSubcomplex X A)

/-- Degree-shifted `GradedAModule` on `topRelCohomology X A` with degree `t` equal to
`topRelCohomology X A (t + k)` (matching Thom spaces `H̃^{t+k}(Mθ θ; 𝔽₂)`). -/
def shiftedRelAModule (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) : GradedAModule where
  carrier t := topRelCohomology X A (t + k)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (by omega : q + k + p = q + p + k)).toLinearMap.comp
          (topRelSteenrodAct X A p (q + k) a)
      map_add' := fun a b => LinearMap.ext fun x => by simp [map_add]
      map_smul' := fun r a => LinearMap.ext fun x => by simp [map_smul] }
  actA_one q x := by
    change relCohomologyCast _ _ rfl (relSteenrodAct _ _ 0 (q + k) ⟨1, one_mem_steenrodDeg⟩ x) = x
    rw [relSteenrodAct_one]; rfl
  actA_mul p₁ p₂ q a b x := by
    have htr : ∀ {m n : ℕ} (h : m = n) (y : topRelCohomology X A m),
        relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h y = h ▸ y := by rintro _ _ rfl _; rfl
    have hact_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : topRelCohomology X A m₁),
        topRelSteenrodAct X A p₁ m₂ a (h ▸ y) = (congrArg (· + p₁) h) ▸ topRelSteenrodAct X A p₁ m₁ a y := by
      rintro _ _ rfl _; rfl
    change relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (by omega : q + k + (p₁ + p₂) = q + (p₁ + p₂) + k)
        (relSteenrodAct (topSSet X) (subspaceSubcomplex X A) (p₁ + p₂) (q + k) ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩ x) =
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸
        relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (by omega : q + p₂ + k + p₁ = q + p₂ + p₁ + k)
          (topRelSteenrodAct X A p₁ (q + p₂ + k) a
            (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (by omega : q + k + p₂ = q + p₂ + k)
              (topRelSteenrodAct X A p₂ (q + k) b x)))
    rw [relSteenrodAct_mul, htr, htr, htr, hact_eq]
    have h1 : ∀ {m₁ m₂ m₃ : ℕ} (h12 : m₁ = m₂) (h23 : m₂ = m₃) (y : topRelCohomology X A m₁),
        h23 ▸ (h12 ▸ y) = (h12.trans h23) ▸ y := by rintro _ _ _ rfl rfl _; rfl
    have h2 : ∀ {t₁ t₂ : ℕ} (h : t₁ = t₂) (y : topRelCohomology X A (t₁ + k)),
        (h ▸ y : topRelCohomology X A (t₂ + k)) = (congrArg (· + k) h) ▸ y := by rintro _ _ rfl _; rfl
    rw [h1, h2, h1, h1]; rfl

private def punitRelOne : topRelCohomology PUnit.{1} (∅ : Set PUnit.{1}) 0 :=
  relCohomologyMk (topSSet PUnit.{1}) (subspaceSubcomplex PUnit.{1} ∅) 0
    ⟨cochainOne (topSSet PUnit.{1}), (relCochains_mem_iff _ _ _).mpr fun _ h =>
        False.elim (h ⟨⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, rfl⟩),
      by change Mod2CapProduct.coboundary _ 0 _ = 0; funext σ; change (1 : ZMod 2) + 1 = 0; decide⟩

/-- Concrete non-vacuous sanity check: `Sq¹ Sq¹ = 0` on `H^*(Δ[2], ∂Δ[2]; 𝔽₂)` and the
shifted relative `𝒜`-module of `(PUnit, ∅)` acts by `Sq⁰ = id` on the nonzero generator `1`. -/
theorem relativeSteenrod_sanity :
    (∀ x : RelCohomology (SSet.stdSimplex.obj ⦋2⦌) (SSet.boundary 2) 1,
      relSq _ _ 2 1 (relSq _ _ 1 1 x) = 0) ∧
    (shiftedRelAModule PUnit.{1} (∅ : Set PUnit.{1}) 0).actA 0 0 ⟨1, one_mem_steenrodDeg⟩
      punitRelOne ≠ 0 := by
  refine ⟨fun x => ?_, ?_⟩
  · have h := relSq_adem_relation (SSet.stdSimplex.obj ⦋2⦌) (SSet.boundary 2) 1 1 1 (by omega) (by omega) x
    simpa using h
  · have hact : (shiftedRelAModule PUnit.{1} (∅ : Set PUnit.{1}) 0).actA 0 0 ⟨1, one_mem_steenrodDeg⟩ punitRelOne = punitRelOne :=
      (shiftedRelAModule PUnit.{1} (∅ : Set PUnit.{1}) 0).actA_one 0 punitRelOne
    intro h0; rw [hact] at h0
    have hm := (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [relCoboundaries, Submodule.mem_bot] at hm
    have hv := congrFun (congrArg Subtype.val hm)
      (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩)
    exact one_ne_zero hv

end SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
