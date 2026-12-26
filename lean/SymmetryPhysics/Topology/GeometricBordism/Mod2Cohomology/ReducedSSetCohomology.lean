/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanLoopSpace
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SimplicialAdemRelations

/-!
# Reduced Simplicial Mod-2 Cohomology and Loop Cohomology Suspension

Constructs reduced mod-2 cohomology `H̃^n(X, x₀; 𝔽₂)` for any pointed simplicial set `(X, x₀)`
together with Steenrod squares and strict cochain-level loop suspension:

1. `ofSSet` / `ofSSetHom`: view any `X : SSet.{0}` as a `SimplicialFaceComplex.{0}`, with
   `ofSSet_restrictFace` identifying `restrictFace` with `X.map`.
2. `ReducedCohomology X x₀ n` (from cochains vanishing on `constSimplex X x₀ ⦋n⦌`), canonical
   injection `reducedToAbs : H̃^n(X, x₀; 𝔽₂) →ₗ H^n(X; 𝔽₂)` (`reducedToAbs_injective` in every
   degree `n : ℕ`), functoriality `reducedCohomologyMap`, reduced Steenrod squares `reducedSq`,
   and full Adem relations `reducedSq_adem_relation`.
3. Cochain-level loop suspension `loopCochain` and `loopCohomologyMap : H̃^{m+1}(X, x₀) →ₗ H̃^m(Ω X, *)`,
   proved to commute **strictly at the cochain level** with Steenrod `cupI` (`loopCochain_cupIAt_succ`,
   `loopCochain_cupIAt_zero`), yielding `loopCohomologyMap_sq` for every `m, k : ℕ`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology

/-! ### 1. Degree Casts and `ofSSet` -/

/-- Cast a homogeneous element across equal degrees in a graded family of `𝔽₂`-vector spaces. -/
def gradCast {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    {t₁ t₂ : ℕ} (h : t₁ = t₂) : M t₁ ≃ₗ[ZMod 2] M t₂ := h ▸ LinearEquiv.refl (ZMod 2) (M t₁)

lemma gradCast_trans {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    {t₁ t₂ t₃ : ℕ} (h1 : t₁ = t₂) (h2 : t₂ = t₃) (x : M t₁) :
    gradCast h2 (gradCast h1 x) = gradCast (h1.trans h2) x := by subst h1; subst h2; rfl

/-- View any `X : SSet.{0}` as a `SimplicialFaceComplex.{0}`. -/
abbrev ofSSet (X : SSet.{0}) : SimplicialFaceComplex.{0} where
  simplex n := X _⦋n⦌; face i σ := X.δ i σ; face_face _ _ σ hij := X.δ_comp_δ_apply hij σ

/-- Morphism of `SimplicialFaceComplex.{0}` induced by `f : X ⟶ Y` in `SSet.{0}`. -/
def ofSSetHom {X Y : SSet.{0}} (f : X ⟶ Y) : SimplicialMap (ofSSet X) (ofSSet Y) where
  toFun := fun {n} σ => f.app (op ⦋n⦌) σ
  map_face i σ := congrArg (fun g => g σ) (f.naturality (SimplexCategory.δ i).op)

lemma ofSSet_restrictFace (X : SSet.{0}) :
    ∀ {p m : ℕ} (e : Fin (p + 1) ↪o Fin (m + 1)) (σ : X _⦋m⦌),
      (ofSSet X).restrictFace e σ = X.map (SimplexCategory.mkHom e.toOrderHom).op σ := by
  intro p m e σ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb e)
  induction d with
  | zero =>
    have he : e = RelEmbedding.refl (· ≤ ·) := orderEmb_fin_self_eq_refl e
    subst he; rw [SimplicialFaceComplex.restrictFace_refl]
    have hid : SimplexCategory.mkHom
        (OrderEmbedding.toOrderHom (RelEmbedding.refl (· ≤ ·) : Fin (p + 1) ↪o Fin (p + 1))) = 𝟙 ⦋p⦌ := by
      ext i; rfl
    rw [hid, op_id]; exact (congrArg (fun g => g σ) (X.map_id (op ⦋p⦌))).symm
  | succ d ih =>
    let k := maxMissing e
    let e' := factorThroughSuccAbove e k (maxMissing_not_mem e)
    have hfac : e'.trans k.succAboveOrderEmb = e := factorThroughSuccAbove_trans e k (maxMissing_not_mem e)
    rw [← hfac, SimplicialFaceComplex.restrictFace_factor, ih e' (X.δ k σ), hfac]
    have hcomp : SimplexCategory.mkHom e'.toOrderHom ≫ SimplexCategory.δ k = SimplexCategory.mkHom e.toOrderHom := by
      ext i; exact congrArg Fin.val (by rw [← hfac]; rfl)
    rw [← hcomp, op_comp, X.map_comp]; rfl

/-! ### 2. Reduced Mod-2 Cohomology and Steenrod Squares -/

/-- Reduced `n`-cochains on `(X, x₀)`: mod-2 cochains vanishing on `constSimplex X x₀ ⦋n⦌`. -/
def ReducedCochain (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    Submodule (ZMod 2) (SimplicialOrderFaces.Cochain (ofSSet X) n) where
  carrier := { α | α (constSimplex X x₀ ⦋n⦌) = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    show a (constSimplex X x₀ ⦋n⦌) + b (constSimplex X x₀ ⦋n⦌) = 0
    rw [show a _ = 0 from ha, show b _ = 0 from hb, add_zero]
  smul_mem' r {a} ha := by
    show r * a (constSimplex X x₀ ⦋n⦌) = 0; rw [show a _ = 0 from ha, mul_zero]

lemma coboundary_mem_reduced {X : SSet.{0}} {x₀ : X _⦋0⦌} {n : ℕ}
    {α : SimplicialOrderFaces.Cochain (ofSSet X) n} (hα : α ∈ ReducedCochain X x₀ n) :
    SimplicialOrderFaces.coboundary (ofSSet X) n α ∈ ReducedCochain X x₀ (n + 1) := by
  change ∑ i : Fin (n + 2), α (X.map (SimplexCategory.δ i).op (constSimplex X x₀ ⦋n + 1⦌)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [constSimplex_map]; exact hα

lemma cupIAt_mem_reduced {X : SSet.{0}} {x₀ : X _⦋0⦌} {p q i m : ℕ}
    {a : SimplicialOrderFaces.Cochain (ofSSet X) p} {b : SimplicialOrderFaces.Cochain (ofSSet X) q}
    (ha : a ∈ ReducedCochain X x₀ p) :
    cupIAt (ofSSet X) p q i m a b ∈ ReducedCochain X x₀ m := by
  change ∑ U ∈ _, evalFace (ofSSet X) a (cupASet U) (constSimplex X x₀ ⦋m⦌) * _ = 0
  refine Finset.sum_eq_zero fun U _ => ?_
  have h0 : evalFace (ofSSet X) a (cupASet U) (constSimplex X x₀ ⦋m⦌) = 0 := by
    unfold evalFace; split_ifs with hc
    · rw [ofSSet_restrictFace, constSimplex_map]; exact ha
    · rfl
  rw [h0, zero_mul]

/-- Reduced `n`-cocycles on `(X, x₀)`. -/
abbrev ReducedCocycle (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    Submodule (ZMod 2) (SimplicialOrderFaces.Cochain (ofSSet X) n) :=
  ReducedCochain X x₀ n ⊓ SimplicialOrderFaces.Cocycle (ofSSet X) n

/-- Reduced coboundary map `C̃^m(X, x₀) →ₗ Z̃^{m + 1}(X, x₀)`. -/
def reducedCoboundaryMap (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    ReducedCochain X x₀ m →ₗ[ZMod 2] ReducedCocycle X x₀ (m + 1) where
  toFun β := ⟨SimplicialOrderFaces.coboundary (ofSSet X) m β.1,
    coboundary_mem_reduced β.2, coboundary_coboundary (ofSSet X) m β.1⟩
  map_add' _ _ := Subtype.ext (map_add (SimplicialOrderFaces.coboundary (ofSSet X) m) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (SimplicialOrderFaces.coboundary (ofSSet X) m) _ _)

/-- Reduced `n`-coboundaries inside `ReducedCocycle X x₀ n`. -/
def ReducedCoboundaryInCocycle (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    Submodule (ZMod 2) (ReducedCocycle X x₀ n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (reducedCoboundaryMap X x₀ m)

/-- Reduced mod-2 simplicial cohomology `H̃^n(X, x₀; 𝔽₂)`. -/
abbrev ReducedCohomology (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) : Type :=
  ReducedCocycle X x₀ n ⧸ ReducedCoboundaryInCocycle X x₀ n

/-- Quotient projection `Z̃^n(X, x₀) →ₗ H̃^n(X, x₀)`. -/
def reducedCohomologyMk (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    ReducedCocycle X x₀ n →ₗ[ZMod 2] ReducedCohomology X x₀ n :=
  Submodule.mkQ (ReducedCoboundaryInCocycle X x₀ n)

/-- Inclusion of reduced cocycles into absolute cocycles. -/
def reducedCocycleToAbs (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    ReducedCocycle X x₀ n →ₗ[ZMod 2] SimplicialOrderFaces.Cocycle (ofSSet X) n where
  toFun α := ⟨α.1, α.2.2⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical linear map `H̃^n(X, x₀; 𝔽₂) →ₗ H^n(X; 𝔽₂)` forgetting the basepoint condition. -/
def reducedToAbs (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    ReducedCohomology X x₀ n →ₗ[ZMod 2] SimplicialOrderFaces.Cohomology (ofSSet X) n :=
  Submodule.liftQ (ReducedCoboundaryInCocycle X x₀ n)
    ((Submodule.mkQ (CoboundaryInCocycle (ofSSet X) n)).comp (reducedCocycleToAbs X x₀ n))
    (by
      intro α hα; rw [LinearMap.mem_ker]; cases n with
      | zero =>
        rw [ReducedCoboundaryInCocycle, Submodule.mem_bot] at hα; rw [hα, map_zero]
      | succ m =>
        rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at hα
        rcases hα with ⟨β, hβ⟩
        exact (cohomologyClass_eq_zero_iff α.1 (Submodule.mem_inf.mp α.2).2).mpr
          ⟨β.1, congrArg Subtype.val hβ⟩)

lemma reducedToAbs_mk (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) (α : ReducedCocycle X x₀ n) :
    reducedToAbs X x₀ n (reducedCohomologyMk X x₀ n α) = cohomologyClass α.1 α.2.2 := rfl

/-- `reducedToAbs : H̃^n(X, x₀; 𝔽₂) →ₗ H^n(X; 𝔽₂)` is injective in EVERY degree `n : ℕ`. -/
theorem reducedToAbs_injective (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    Function.Injective (reducedToAbs X x₀ n) := by
  rw [← LinearMap.ker_eq_bot]; ext q
  refine Submodule.Quotient.induction_on _ q fun α => ?_
  simp only [LinearMap.mem_ker, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h => ?_, fun h => by
    have : Submodule.Quotient.mk α = (0 : ReducedCohomology X x₀ n) :=
      (Submodule.Quotient.mk_eq_zero _).mpr h
    simpa using congrArg (reducedToAbs X x₀ n) this⟩
  have hcl := (cohomologyClass_eq_zero_iff α.1 (Submodule.mem_inf.mp α.2).2).mp h
  cases n with
  | zero => rw [ReducedCoboundaryInCocycle, Submodule.mem_bot]; exact Subtype.ext hcl
  | succ m =>
    rw [ReducedCoboundaryInCocycle, LinearMap.mem_range]
    rcases hcl with ⟨β, hβ⟩
    cases m with
    | zero =>
      let β' : SimplicialOrderFaces.Cochain (ofSSet X) 0 := fun σ => β σ + β (constSimplex X x₀ ⦋0⦌)
      refine ⟨⟨β', by change β _ + β _ = 0; exact zmod2_add_self _⟩, Subtype.ext ?_⟩
      funext σ; change ∑ i : Fin 2, β' (X.δ i σ) = α.1 σ
      have hβσ : β (X.δ 0 σ) + β (X.δ 1 σ) = α.1 σ := by
        simpa [Fin.sum_univ_two] using congrFun hβ σ
      rw [Fin.sum_univ_two, ← hβσ]; dsimp only [β']
      calc (β (X.δ 0 σ) + β (constSimplex X x₀ ⦋0⦌)) + (β (X.δ 1 σ) + β (constSimplex X x₀ ⦋0⦌))
          = (β (X.δ 0 σ) + β (X.δ 1 σ)) + (β (constSimplex X x₀ ⦋0⦌) + β (constSimplex X x₀ ⦋0⦌)) := by abel
        _ = β (X.δ 0 σ) + β (X.δ 1 σ) := by rw [zmod2_add_self, add_zero]
    | succ k =>
      have hconst_cob : ∀ (r : ℕ) (c : ZMod 2),
          SimplicialOrderFaces.coboundary (ofSSet X) r (fun _ => c) (constSimplex X x₀ ⦋r + 1⦌) =
            ((r + 2 : ℕ) : ZMod 2) * c := fun r c => by
        change ∑ _ : Fin (r + 2), c = _; simp
      have hodd_cast : ∀ (t : ℕ), ((2 * t + 1 : ℕ) : ZMod 2) = 1 := fun t => by
        push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2]; ring
      by_cases hpar : Even k
      · have hβ0 : β (constSimplex X x₀ ⦋k + 1⦌) = 0 := by
          have h1 := congrFun hβ (constSimplex X x₀ ⦋k + 2⦌)
          rw [show α.1 (constSimplex X x₀ ⦋k + 2⦌) = 0 from α.2.1] at h1
          have hsum : SimplicialOrderFaces.coboundary (ofSSet X) (k + 1) β (constSimplex X x₀ ⦋k + 2⦌) =
              ((k + 3 : ℕ) : ZMod 2) * β (constSimplex X x₀ ⦋k + 1⦌) := by
            change ∑ i : Fin (k + 3), β (X.map (SimplexCategory.δ i).op (constSimplex X x₀ ⦋k + 2⦌)) = _
            simp_rw [constSimplex_map]; simp
          rw [hsum] at h1; rcases hpar with ⟨t, rfl⟩
          rw [show t + t + 3 = 2 * (t + 1) + 1 by omega, hodd_cast, one_mul] at h1; exact h1
        exact ⟨⟨β, hβ0⟩, Subtype.ext hβ⟩
      · let c : ZMod 2 := β (constSimplex X x₀ ⦋k + 1⦌)
        let β' : SimplicialOrderFaces.Cochain (ofSSet X) (k + 1) :=
          β + SimplicialOrderFaces.coboundary (ofSSet X) k (fun _ => c)
        have hβ'0 : β' (constSimplex X x₀ ⦋k + 1⦌) = 0 := by
          change c + SimplicialOrderFaces.coboundary (ofSSet X) k (fun _ => c) (constSimplex X x₀ ⦋k + 1⦌) = 0
          rw [hconst_cob k c]; obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hpar
          rw [show k + 2 = 2 * (t + 1) + 1 by omega, hodd_cast, one_mul]; exact zmod2_add_self c
        refine ⟨⟨β', hβ'0⟩, Subtype.ext ?_⟩
        change SimplicialOrderFaces.coboundary (ofSSet X) (k + 1) (β + SimplicialOrderFaces.coboundary (ofSSet X) k _) = α.1
        rw [map_add, SimplicialOrderFaces.coboundary_coboundary, add_zero]; exact hβ

lemma map_constSimplex {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) :
    f.app (op ⦋n⦌) (constSimplex X x₀ ⦋n⦌) = constSimplex Y y₀ ⦋n⦌ := by
  have hnat := ConcreteCategory.congr_hom (f.naturality (toZero ⦋n⦌).op) x₀
  change f.app (op ⦋n⦌) (constSimplex X x₀ ⦋n⦌) = Y.map (toZero ⦋n⦌).op (f.app (op ⦋0⦌) x₀) at hnat
  rw [hnat, hf]; rfl

/-- Reduced cocycle pullback induced by a pointed simplicial map. -/
def reducedCocyclePullback {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) :
    ReducedCocycle Y y₀ n →ₗ[ZMod 2] ReducedCocycle X x₀ n where
  toFun α := ⟨pullback (ofSSetHom f) n α.1,
    by change α.1 (f.app (op ⦋n⦌) (constSimplex X x₀ ⦋n⦌)) = 0; rw [map_constSimplex f hf n]; exact α.2.1,
    by change SimplicialOrderFaces.coboundary (ofSSet X) n (pullback (ofSSetHom f) n α.1) = 0
       rw [← pullback_coboundary, show SimplicialOrderFaces.coboundary (ofSSet Y) n α.1 = 0 from α.2.2]; rfl⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl

/-- Functorial pullback on reduced mod-2 cohomology induced by a pointed simplicial map. -/
def reducedCohomologyMap {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) :
    ReducedCohomology Y y₀ n →ₗ[ZMod 2] ReducedCohomology X x₀ n :=
  Submodule.liftQ (ReducedCoboundaryInCocycle Y y₀ n)
    ((reducedCohomologyMk X x₀ n).comp (reducedCocyclePullback f hf n)) (fun α hα => by
      rw [LinearMap.mem_ker]; cases n with
      | zero => rw [ReducedCoboundaryInCocycle, Submodule.mem_bot] at hα; rw [hα, map_zero]
      | succ m =>
        rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at hα; rcases hα with ⟨β, hβ⟩
        change reducedCohomologyMk X x₀ (m + 1) _ = 0
        rw [reducedCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          ReducedCoboundaryInCocycle, LinearMap.mem_range]
        refine ⟨⟨pullback (ofSSetHom f) m β.1, by
          change β.1 (f.app (op ⦋m⦌) (constSimplex X x₀ ⦋m⦌)) = 0; rw [map_constSimplex f hf m]; exact β.2⟩,
          Subtype.ext ?_⟩
        change SimplicialOrderFaces.coboundary (ofSSet X) m (pullback (ofSSetHom f) m β.1) = _
        rw [← pullback_coboundary]; exact congrArg (pullback (ofSSetHom f) (m + 1)) (congrArg Subtype.val hβ))

lemma reducedToAbs_natural {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) (x : ReducedCohomology Y y₀ n) :
    reducedToAbs X x₀ n (reducedCohomologyMap f hf n x) =
      cohomologyMap (ofSSetHom f) n (reducedToAbs Y y₀ n x) :=
  Submodule.Quotient.induction_on _ x fun _ => rfl

private def reducedSqCocycle (X : SSet.{0}) (x₀ : X _⦋0⦌) (n k : ℕ) (hkn : k ≤ n) :
    ReducedCocycle X x₀ n →ₗ[ZMod 2] ReducedCohomology X x₀ (n + k) where
  toFun α := reducedCohomologyMk X x₀ (n + k)
    ⟨cupIAt (ofSSet X) n n (n - k) (n + k) α.1 α.1,
     cupIAt_mem_reduced α.2.1, cupIAt_self_cocycle (ofSSet X) n (n - k) (n + k) α.1 α.2.2⟩
  map_add' a b := reducedToAbs_injective X x₀ (n + k) (by
    rw [map_add, reducedToAbs_mk, reducedToAbs_mk, reducedToAbs_mk,
      ← sq_class_of_le (ofSSet X) hkn (a + b).1 (a + b).2.2,
      ← sq_class_of_le (ofSSet X) hkn a.1 a.2.2, ← sq_class_of_le (ofSSet X) hkn b.1 b.2.2, ← map_add]; rfl)
  map_smul' r a := reducedToAbs_injective X x₀ (n + k) (by
    rw [RingHom.id_apply, map_smul, reducedToAbs_mk, reducedToAbs_mk,
      ← sq_class_of_le (ofSSet X) hkn (r • a).1 (r • a).2.2,
      ← sq_class_of_le (ofSSet X) hkn a.1 a.2.2, ← map_smul]; rfl)

/-- Reduced Steenrod squares `Sq^k : H̃^n(X, x₀) →ₗ H̃^{n+k}(X, x₀)`. -/
def reducedSq (X : SSet.{0}) (x₀ : X _⦋0⦌) (n k : ℕ) :
    ReducedCohomology X x₀ n →ₗ[ZMod 2] ReducedCohomology X x₀ (n + k) :=
  if hkn : k ≤ n then
    Submodule.liftQ (ReducedCoboundaryInCocycle X x₀ n) (reducedSqCocycle X x₀ n k hkn) (fun a ha => by
      rw [LinearMap.mem_ker]; apply reducedToAbs_injective X x₀ (n + k)
      rw [map_zero]; change reducedToAbs X x₀ (n + k) (reducedCohomologyMk X x₀ (n + k) _) = 0
      rw [reducedToAbs_mk, ← sq_class_of_le (ofSSet X) hkn a.1 a.2.2]
      have hq : reducedCohomologyMk X x₀ n a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
      have h0 : cohomologyClass a.1 a.2.2 = 0 := by rw [← reducedToAbs_mk X x₀ n a, hq, map_zero]
      rw [h0, map_zero])
  else 0

lemma reducedToAbs_reducedSq (X : SSet.{0}) (x₀ : X _⦋0⦌) (n k : ℕ) (x : ReducedCohomology X x₀ n) :
    reducedToAbs X x₀ (n + k) (reducedSq X x₀ n k x) = sq (ofSSet X) n k (reducedToAbs X x₀ n x) := by
  refine Submodule.Quotient.induction_on _ x fun α => ?_
  by_cases hkn : k ≤ n
  · simp only [reducedSq, dif_pos hkn, Submodule.liftQ_apply, reducedSqCocycle, LinearMap.coe_mk, AddHom.coe_mk]
    rw [reducedToAbs_mk]; exact (sq_class_of_le (ofSSet X) hkn α.1 α.2.2).symm
  · simp only [reducedSq, dif_neg hkn, LinearMap.zero_apply, map_zero]
    exact (sq_of_gt (ofSSet X) (Nat.lt_of_not_ge hkn) _).symm

lemma reducedSq_zero (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) (x : ReducedCohomology X x₀ n) :
    reducedSq X x₀ n 0 x = x :=
  reducedToAbs_injective X x₀ n (by simpa [sq_zero] using reducedToAbs_reducedSq X x₀ n 0 x)

lemma reducedCohomologyMap_sq {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (n k : ℕ) (x : ReducedCohomology Y y₀ n) :
    reducedCohomologyMap f hf (n + k) (reducedSq Y y₀ n k x) =
      reducedSq X x₀ n k (reducedCohomologyMap f hf n x) :=
  reducedToAbs_injective X x₀ (n + k) (by
    rw [reducedToAbs_natural, reducedToAbs_reducedSq, reducedToAbs_reducedSq, reducedToAbs_natural, cohomologyMap_sq])

lemma reducedToAbs_gradCast (X : SSet.{0}) (x₀ : X _⦋0⦌) {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : ReducedCohomology X x₀ m₁) :
    reducedToAbs X x₀ m₂ (gradCast (M := ReducedCohomology X x₀) h x) = cohomologyCast h (reducedToAbs X x₀ m₁ x) := by
  subst h; rfl

/-- Full Adem relations on reduced mod-2 cohomology `ReducedCohomology X x₀`. -/
theorem reducedSq_adem_relation (X : SSet.{0}) (x₀ : X _⦋0⦌) (n a b : ℕ)
    (ha : 0 < a) (hab : a < 2 * b) (x : ReducedCohomology X x₀ n) :
    reducedSq X x₀ (n + b) a (reducedSq X x₀ n b x) =
      ∑ c : Fin (a / 2 + 1),
        (Nat.choose (b - c.1 - 1) (a - 2 * c.1) : ZMod 2) •
          gradCast (M := ReducedCohomology X x₀) (by omega : (n + c.1) + (a + b - c.1) = (n + b) + a)
            (reducedSq X x₀ (n + c.1) (a + b - c.1) (reducedSq X x₀ n c.1 x)) := by
  apply reducedToAbs_injective X x₀ ((n + b) + a)
  rw [reducedToAbs_reducedSq, reducedToAbs_reducedSq,
    simplicial_steenrod_adem_relation (ofSSet X) n a b ha hab (reducedToAbs X x₀ n x), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, reducedToAbs_gradCast, reducedToAbs_reducedSq, reducedToAbs_reducedSq]

/-! ### 3. Loop Cohomology Suspension and Strict `Sq^k` Commutation -/

/-- Cochain-level loop suspension `C̃^{m + 1}(X, x₀) → C̃^m(Ω X, *)`: `α ↦ (σ ↦ α σ.1)`. -/
def loopCochain (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    ReducedCochain X x₀ (m + 1) →ₗ[ZMod 2] ReducedCochain (kanLoopSpace X x₀) (kanLoopBase X x₀) m where
  toFun α := ⟨fun σ => α.1 σ.1, by
    change α.1 (X.map (shiftMap (toZero ⦋m⦌)).op (constSimplex X x₀ (shiftObj ⦋0⦌))) = 0
    rw [constSimplex_map]; exact α.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma loopCochain_coboundary (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ)
    (α : ReducedCochain X x₀ (m + 1)) :
    SimplicialOrderFaces.coboundary (ofSSet (kanLoopSpace X x₀)) m (loopCochain X x₀ m α).1 =
      (loopCochain X x₀ (m + 1) ⟨SimplicialOrderFaces.coboundary (ofSSet X) (m + 1) α.1,
        coboundary_mem_reduced α.2⟩).1 := by
  funext τ
  change (∑ j : Fin (m + 2), α.1 (X.map (shiftMap (SimplexCategory.δ j)).op τ.1)) =
    ∑ r : Fin (m + 3), α.1 (X.δ r τ.1)
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [show α.1 (X.δ 0 τ.1) = 0 by change α.1 (faceZero τ.1) = 0; rw [τ.2.2]; exact α.2, zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [shiftMap_δ]; rfl

/-- Loop cocycle suspension `Z̃^{m + 1}(X, x₀) →ₗ Z̃^m(Ω X, *)`. -/
def loopCocycle (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    ReducedCocycle X x₀ (m + 1) →ₗ[ZMod 2] ReducedCocycle (kanLoopSpace X x₀) (kanLoopBase X x₀) m where
  toFun α := ⟨(loopCochain X x₀ m ⟨α.1, α.2.1⟩).1, (loopCochain X x₀ m ⟨α.1, α.2.1⟩).2, by
    change SimplicialOrderFaces.coboundary (ofSSet (kanLoopSpace X x₀)) m _ = 0
    rw [loopCochain_coboundary]; funext τ
    exact congrFun (show SimplicialOrderFaces.coboundary (ofSSet X) (m + 1) α.1 = 0 from α.2.2) τ.1⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl

/-- Loop cohomology suspension `H̃^{m + 1}(X, x₀; 𝔽₂) →ₗ H̃^m(Ω(X, x₀), *; 𝔽₂)`. -/
def loopCohomologyMap (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    ReducedCohomology X x₀ (m + 1) →ₗ[ZMod 2]
      ReducedCohomology (kanLoopSpace X x₀) (kanLoopBase X x₀) m :=
  Submodule.liftQ (ReducedCoboundaryInCocycle X x₀ (m + 1))
    ((reducedCohomologyMk (kanLoopSpace X x₀) (kanLoopBase X x₀) m).comp (loopCocycle X x₀ m))
    (fun α hα => by
      rw [LinearMap.mem_ker]; rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at hα
      rcases hα with ⟨β, hβ⟩; change reducedCohomologyMk _ _ m _ = 0
      rw [reducedCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      cases m with
      | zero =>
        rw [ReducedCoboundaryInCocycle, Submodule.mem_bot]; apply Subtype.ext; funext τ; change α.1 τ.1 = 0
        have hβτ : SimplicialOrderFaces.coboundary (ofSSet X) 0 β.1 τ.1 = α.1 τ.1 :=
          congrFun (congrArg Subtype.val hβ) τ.1
        change ∑ i : Fin 2, β.1 (X.δ i τ.1) = α.1 τ.1 at hβτ; rw [Fin.sum_univ_two] at hβτ; rw [← hβτ]
        have hd1 : X.δ 1 τ.1 = constSimplex X x₀ ⦋0⦌ := by
          have h1 : fromZero ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by ext a; fin_cases a; rfl
          have hv := τ.2.1; rw [vertexZero, h1] at hv; exact hv.trans (constSimplex_zero X x₀).symm
        rw [show X.δ 0 τ.1 = constSimplex X x₀ ⦋0⦌ from τ.2.2, hd1, β.2, add_zero]
      | succ m' =>
        rw [ReducedCoboundaryInCocycle, LinearMap.mem_range]; refine ⟨loopCochain X x₀ m' β, Subtype.ext ?_⟩
        change SimplicialOrderFaces.coboundary (ofSSet (kanLoopSpace X x₀)) m' (loopCochain X x₀ m' β).1 = _
        rw [loopCochain_coboundary]; funext τ; exact congrFun (congrArg Subtype.val hβ) τ.1)

private lemma blockIdx_insert_zero_succ {n : ℕ} (U' : Finset (Fin (n + 1))) (x : Fin (n + 1)) :
    blockIdx (insert (0 : Fin (n + 2)) (U'.map (Fin.succEmb (n + 1)))) x.succ =
      blockIdx U' x + 1 := by
  unfold blockIdx
  rw [Finset.filter_insert, if_pos (Fin.succ_pos x), Finset.card_insert_of_notMem (by simp)]
  congr 1
  have hmap : (U'.map (Fin.succEmb (n + 1))).filter (· < x.succ) =
      (U'.filter (· < x)).map (Fin.succEmb (n + 1)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_map, Fin.coe_succEmb]
    exact ⟨fun ⟨⟨a, ha, hya⟩, hlt⟩ => ⟨a, ⟨ha, Fin.succ_lt_succ_iff.mp (hya ▸ hlt)⟩, hya⟩,
      fun ⟨a, ⟨ha, hlt⟩, hya⟩ => ⟨⟨a, ha, hya⟩, hya ▸ Fin.succ_lt_succ_iff.mpr hlt⟩⟩
  rw [hmap, Finset.card_map]

private lemma cupASet_insert_zero {n : ℕ} (U' : Finset (Fin (n + 1))) :
    cupASet (insert (0 : Fin (n + 2)) (U'.map (Fin.succEmb (n + 1)))) =
      insert 0 ((cupBSet U').map (Fin.succEmb (n + 1))) := by
  ext y; refine Fin.cases (by simp [cupASet]) (fun x => ?_) y
  simp only [cupASet, cupBSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
    Fin.coe_succEmb, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right, blockIdx_insert_zero_succ]
  exact or_congr_right (by omega)

private lemma cupBSet_insert_zero {n : ℕ} (U' : Finset (Fin (n + 1))) :
    cupBSet (insert (0 : Fin (n + 2)) (U'.map (Fin.succEmb (n + 1)))) =
      insert 0 ((cupASet U').map (Fin.succEmb (n + 1))) := by
  ext y; refine Fin.cases (by simp [cupBSet]) (fun x => ?_) y
  simp only [cupASet, cupBSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
    Fin.coe_succEmb, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right, blockIdx_insert_zero_succ]
  exact or_congr_right (by omega)

private lemma zero_notMem_cupBSet {m : ℕ} {U : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ U) :
    (0 : Fin (m + 2)) ∉ cupBSet U := by
  simp only [cupBSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or]; refine ⟨h0, ?_⟩; unfold blockIdx; simp

private lemma evalFace_of_notMem_zero {X : SSet.{0}} {x₀ : X _⦋0⦌} {p m : ℕ}
    (α : ReducedCochain X x₀ p) {S : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ S)
    (τ : (kanLoopSpace X x₀) _⦋m⦌) :
    evalFace (ofSSet X) α.1 S τ.1 = 0 := by
  unfold evalFace; split_ifs with hc
  · rw [ofSSet_restrictFace]
    let e := S.orderEmbOfFin hc
    have hnz : ∀ j : Fin (p + 1), e j ≠ 0 := fun j hj => h0 (hj ▸ S.orderEmbOfFin_mem hc j)
    let e' : ⦋p⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
      ⟨fun j => (e j).pred (hnz j), fun _ _ h => Nat.sub_le_sub_right (e.monotone h) 1⟩
    have hfac : SimplexCategory.mkHom e.toOrderHom = e' ≫ SimplexCategory.δ (0 : Fin (m + 2)) := by
      ext j; change (e j).1 = ((e j).pred (hnz j)).1 + 1
      have : (e j).1 ≠ 0 := fun h => hnz j (Fin.ext h); simp [Fin.val_pred]; omega
    rw [hfac, op_comp, X.map_comp]
    change α.1 (X.map e'.op (faceZero τ.1)) = 0
    rw [τ.2.2, constSimplex_map]; exact α.2
  · rfl

private lemma evalFace_insert_zero {X : SSet.{0}} {x₀ : X _⦋0⦌} {p m : ℕ}
    (α : ReducedCochain X x₀ (p + 1)) (T : Finset (Fin (m + 1))) (τ : (kanLoopSpace X x₀) _⦋m⦌) :
    evalFace (ofSSet X) α.1 (insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))) τ.1 =
      evalFace (ofSSet (kanLoopSpace X x₀)) (loopCochain X x₀ p α).1 T τ := by
  unfold evalFace
  have hcard : (insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))).card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  by_cases hc : T.card = p + 1
  · have hc' : (insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))).card = p + 1 + 1 := by omega
    rw [dif_pos hc', dif_pos hc, ofSSet_restrictFace, ofSSet_restrictFace]
    let f : Fin (p + 2) → Fin (m + 2) := Fin.cases 0 fun a => (T.orderEmbOfFin hc a).succ
    have hf_strict : StrictMono f := by
      intro x y hxy
      refine Fin.cases (fun h => ?_) (fun a h => ?_) x hxy
      · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun b _ => Fin.succ_pos _) y h
      · refine Fin.cases (fun h0 => absurd h0 (not_lt_of_ge (Fin.zero_le _))) (fun b hab => ?_) y h
        exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hc).strictMono (Fin.succ_lt_succ_iff.mp hab))
    have hf_eq : f = (insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))).orderEmbOfFin hc' := by
      refine Finset.orderEmbOfFin_unique hc' (fun x => ?_) hf_strict
      refine Fin.cases (by simp [f]) (fun a => by simp [f, Finset.orderEmbOfFin_mem]) x
    have hval : ∀ i, ((insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))).orderEmbOfFin hc') i = f i :=
      fun i => (congrFun hf_eq i).symm
    have hhom : SimplexCategory.mkHom
        ((insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))).orderEmbOfFin hc').toOrderHom =
        shiftMap (SimplexCategory.mkHom (T.orderEmbOfFin hc).toOrderHom) := by
      ext x; refine Fin.cases (congrArg Fin.val (hval 0)) (fun a => congrArg Fin.val (hval a.succ)) x
    change α.1 (X.map (SimplexCategory.mkHom _).op τ.1) =
      α.1 (X.map (shiftMap (SimplexCategory.mkHom (T.orderEmbOfFin hc).toOrderHom)).op τ.1)
    rw [hhom]
  · have hc' : ¬ (insert (0 : Fin (m + 2)) (T.map (Fin.succEmb (m + 1)))).card = p + 1 + 1 := by omega
    rw [dif_neg hc', dif_neg hc]

/-- **Strict Cochain-Level Cup-`i` Shift:** for every reduced `(p + 1)`-cochain `α` on `(X, x₀)`,
`loopCochain (α ⌣_{i + 1} α) = (loopCochain α) ⌣_i (loopCochain α)`. -/
theorem loopCochain_cupIAt_succ (X : SSet.{0}) (x₀ : X _⦋0⦌) (p i m : ℕ)
    (α : ReducedCochain X x₀ (p + 1)) :
    (loopCochain X x₀ m ⟨cupIAt (ofSSet X) (p + 1) (p + 1) (i + 1) (m + 1) α.1 α.1,
      cupIAt_mem_reduced α.2⟩).1 =
    cupIAt (ofSSet (kanLoopSpace X x₀)) p p i m (loopCochain X x₀ p α).1 (loopCochain X x₀ p α).1 := by
  funext τ
  change ∑ U ∈ (Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun U => U.card = i + 2),
      evalFace (ofSSet X) α.1 (cupASet U) τ.1 * evalFace (ofSSet X) α.1 (cupBSet U) τ.1 =
    ∑ U' ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun U' => U'.card = i + 1),
      evalFace (ofSSet (kanLoopSpace X x₀)) (loopCochain X x₀ p α).1 (cupASet U') τ *
      evalFace (ofSSet (kanLoopSpace X x₀)) (loopCochain X x₀ p α).1 (cupBSet U') τ
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun U => (0 : Fin (m + 2)) ∈ U)]
  have hzero : ∑ U ∈ ((Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun U => U.card = i + 2)).filter
      (fun U => (0 : Fin (m + 2)) ∉ U),
      evalFace (ofSSet X) α.1 (cupASet U) τ.1 * evalFace (ofSSet X) α.1 (cupBSet U) τ.1 = 0 :=
    Finset.sum_eq_zero fun U hU => by
      rw [evalFace_of_notMem_zero α (zero_notMem_cupBSet (Finset.mem_filter.mp hU).2) τ, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun U _ => U.preimage Fin.succ (Fin.succ_injective _).injOn) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    have heq : insert (0 : Fin (m + 2)) ((U.preimage Fin.succ (Fin.succ_injective _).injOn).map (Fin.succEmb (m + 1))) = U := by
      ext x; refine Fin.cases (by simp [hU.2]) (fun a => by simp) x
    have hcard : (U.preimage Fin.succ (Fin.succ_injective _).injOn).card + 1 = U.card := by
      conv_rhs => rw [← heq]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
    omega
  · intro U₁ h₁ U₂ h₂ heq
    ext x; refine Fin.cases (by simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]) (fun a => ?_) x
    have := Finset.ext_iff.mp heq a; simpa using this
  · intro U' hU'
    refine ⟨insert 0 (U'.map (Fin.succEmb (m + 1))), ?_, by ext a; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, and_true] at hU' ⊢
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hU']
  · intro U hU
    let U' := U.preimage Fin.succ (Fin.succ_injective _).injOn
    have hUeq : U = insert 0 (U'.map (Fin.succEmb (m + 1))) := by
      ext x; refine Fin.cases (by simp [(Finset.mem_filter.mp hU).2]) (fun a => by simp [U']) x
    conv_lhs => rw [hUeq, cupASet_insert_zero, cupBSet_insert_zero]
    rw [evalFace_insert_zero, evalFace_insert_zero, mul_comm]

/-- **Strict Cochain-Level Cup-0 Vanishing:** `loopCochain (α ⌣_0 α) = 0` for reduced `(p + 1)`-cochains. -/
theorem loopCochain_cupIAt_zero (X : SSet.{0}) (x₀ : X _⦋0⦌) (p m : ℕ)
    (α : ReducedCochain X x₀ (p + 1)) :
    (loopCochain X x₀ m ⟨cupIAt (ofSSet X) (p + 1) (p + 1) 0 (m + 1) α.1 α.1,
      cupIAt_mem_reduced α.2⟩).1 = 0 := by
  funext τ
  change ∑ U ∈ (Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun U => U.card = 1),
      evalFace (ofSSet X) α.1 (cupASet U) τ.1 * evalFace (ofSSet X) α.1 (cupBSet U) τ.1 = 0
  refine Finset.sum_eq_zero fun U hU => ?_
  by_cases h0 : (0 : Fin (m + 2)) ∈ U
  · have hU0 : U = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx =>
      Finset.card_le_one.mp (Finset.mem_filter.mp hU).2.le x hx 0 h0⟩
    have hA : cupASet U = {0} := by
      rw [hU0]; ext x; refine Fin.cases (by simp [cupASet]) (fun a => ?_) x
      simp [cupASet, blockIdx_singleton, Fin.succ_pos]
    rw [hA]; unfold evalFace; rw [dif_neg (by simp)]; exact zero_mul _
  · rw [evalFace_of_notMem_zero α (zero_notMem_cupBSet h0) τ, mul_zero]

private lemma reducedToAbs_loop_gradCast_sq (X : SSet.{0}) (x₀ : X _⦋0⦌)
    {m k d : ℕ} (hkm1 : k ≤ m + 1) (hd : (m + 1) + k = d + 1) (α : ReducedCocycle X x₀ (m + 1)) :
    reducedToAbs (kanLoopSpace X x₀) (kanLoopBase X x₀) d
      (loopCohomologyMap X x₀ d (gradCast (M := ReducedCohomology X x₀) hd
        (reducedSq X x₀ (m + 1) k (Submodule.Quotient.mk α)))) =
    cohomologyClass (loopCochain X x₀ d ⟨cupIAt (ofSSet X) (m + 1) (m + 1) (m + 1 - k) (d + 1) α.1 α.1,
      cupIAt_mem_reduced α.2.1⟩).1
      (by rw [loopCochain_coboundary]; funext τ
          exact congrFun (cupIAt_self_cocycle (ofSSet X) (m + 1) (m + 1 - k) (d + 1) α.1 α.2.2) τ.1) := by
  have hstep : ∀ {r : ℕ} (hr : r = d + 1) (c : ReducedCocycle X x₀ r),
      reducedToAbs (kanLoopSpace X x₀) (kanLoopBase X x₀) d
        (loopCohomologyMap X x₀ d (gradCast (M := ReducedCohomology X x₀) hr (reducedCohomologyMk X x₀ r c))) =
      cohomologyClass (loopCochain X x₀ d ⟨(hr ▸ c : ReducedCocycle X x₀ (d + 1)).1, (hr ▸ c).2.1⟩).1
        (loopCocycle X x₀ d (hr ▸ c)).2.2 := by rintro _ rfl _; rfl
  have hcast_eq : ∀ {r : ℕ} (hr : r = d + 1) (h1 h2) (τ : (kanLoopSpace X x₀) _⦋d⦌),
      (hr ▸ (⟨cupIAt (ofSSet X) (m + 1) (m + 1) (m + 1 - k) r α.1 α.1, h1, h2⟩ :
        ReducedCocycle X x₀ r)).1 τ.1 = cupIAt (ofSSet X) (m + 1) (m + 1) (m + 1 - k) (d + 1) α.1 α.1 τ.1 := by
    rintro _ rfl _ _ _; rfl
  simp only [reducedSq, dif_pos hkm1, Submodule.liftQ_apply, reducedSqCocycle, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hstep hd]; congr 1; funext τ
  exact hcast_eq hd (cupIAt_mem_reduced α.2.1)
    (cupIAt_self_cocycle (ofSSet X) (m + 1) (m + 1 - k) ((m + 1) + k) α.1 α.2.2) τ

/-- **Steenrod Square Commutation with Loop Suspension:**
`loopCohomologyMap (Sq^k x) = Sq^k (loopCohomologyMap x)` for ALL `m, k : ℕ`. -/
theorem loopCohomologyMap_sq (X : SSet.{0}) (x₀ : X _⦋0⦌) (m k : ℕ)
    (x : ReducedCohomology X x₀ (m + 1)) :
    loopCohomologyMap X x₀ (m + k) (gradCast (M := ReducedCohomology X x₀) (by omega)
      (reducedSq X x₀ (m + 1) k x)) =
    reducedSq (kanLoopSpace X x₀) (kanLoopBase X x₀) m k (loopCohomologyMap X x₀ m x) := by
  refine Submodule.Quotient.induction_on _ x fun α => ?_
  by_cases hkm : k ≤ m
  · apply reducedToAbs_injective (kanLoopSpace X x₀) (kanLoopBase X x₀) (m + k)
    rw [reducedToAbs_loop_gradCast_sq X x₀ (by omega) (by omega) α, reducedToAbs_reducedSq]
    have hcl := sq_class_of_le (ofSSet (kanLoopSpace X x₀)) hkm
      (loopCochain X x₀ m ⟨α.1, (Submodule.mem_inf.mp α.2).1⟩).1 (Submodule.mem_inf.mp (loopCocycle X x₀ m α).2).2
    refine Eq.trans ?_ hcl.symm
    congr 1; rw [show m + 1 - k = (m - k) + 1 by omega]
    exact loopCochain_cupIAt_succ X x₀ m (m - k) (m + k) ⟨α.1, (Submodule.mem_inf.mp α.2).1⟩
  · by_cases heq : k = m + 1
    · subst heq
      apply reducedToAbs_injective (kanLoopSpace X x₀) (kanLoopBase X x₀) (m + (m + 1))
      rw [reducedToAbs_reducedSq, sq_of_gt _ (by omega : m < m + 1),
        reducedToAbs_loop_gradCast_sq X x₀ (le_refl (m + 1)) (by omega) α]
      simp only [Nat.sub_self]
      rw [cohomologyClass_eq_zero_iff, loopCochain_cupIAt_zero X x₀ m (m + (m + 1)) ⟨α.1, α.2.1⟩]
      exact Submodule.zero_mem _
    · have h1 : reducedSq X x₀ (m + 1) k (Submodule.Quotient.mk α) = 0 := by simp [reducedSq, dif_neg (show ¬ k ≤ m + 1 by omega)]
      have h2 : reducedSq (kanLoopSpace X x₀) (kanLoopBase X x₀) m k (loopCohomologyMap X x₀ m (Submodule.Quotient.mk α)) = 0 := by
        simp [reducedSq, dif_neg hkm]
      rw [h1, map_zero, map_zero, h2]

/-- Concrete sanity check: `H̃⁰(K(𝔽₂, 0), 0; 𝔽₂)` contains a nonzero class fixed by `Sq⁰`. -/
theorem reducedSSetCohomology_sanity :
    Function.Injective (reducedToAbs (simplicialEM (ZMod 2) 0) (simplicialEMBase (ZMod 2) 0) 0) ∧
    ∃ x : ReducedCohomology (simplicialEM (ZMod 2) 0) (simplicialEMBase (ZMod 2) 0) 0,
      reducedSq (simplicialEM (ZMod 2) 0) (simplicialEMBase (ZMod 2) 0) 0 0 x = x ∧ x ≠ 0 := by
  refine ⟨reducedToAbs_injective _ _ 0, ?_⟩
  let K0 := simplicialEM (ZMod 2) 0; let k0 := simplicialEMBase (ZMod 2) 0
  let ι0 : SimplicialOrderFaces.Cochain (ofSSet K0) 0 :=
    (simplicialEMHomEquivCocycles (ZMod 2) K0 0 (𝟙 K0)).1
  have hι0_coc : ι0 ∈ SimplicialOrderFaces.Cocycle (ofSSet K0) 0 := by
    have hc := (simplicialEMHomEquivCocycles (ZMod 2) K0 0 (𝟙 K0)).2
    funext σ; simpa [SimplicialEM.coboundary_apply, Mod2CapProduct.zmod2_neg_eq] using congrFun hc σ
  refine ⟨reducedCohomologyMk K0 k0 0 ⟨ι0, rfl, hι0_coc⟩, reducedSq_zero _ _ _ _, fun h0 => ?_⟩
  have hz : ι0 = 0 :=
    congrArg Subtype.val ((Submodule.mem_bot (R := ZMod 2)).mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
  let pt1 : Cocycles (ZMod 2) Δ[0] 0 := ⟨fun _ => 1, by
    funext _; change (-1 : ℤ) ^ 0 • (1 : ZMod 2) + (-1 : ℤ) ^ 1 • (1 : ZMod 2) = 0; decide⟩
  exact one_ne_zero (congrFun hz pt1)

end SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
