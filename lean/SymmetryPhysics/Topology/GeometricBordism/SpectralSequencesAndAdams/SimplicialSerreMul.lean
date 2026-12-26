/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreE1
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodRelativeCoboundary

/-!
# Multiplicative Structure on the `E_1` Page of the Simplicial Serre Spectral Sequence

Proves that under `e1FunEquiv T`, the spectral sequence product `(serreDGA p).eMul 1` on
`E_1^{r₁, q₁} × E_1^{r₂, q₂} → E_1^{r₁+r₂, q₁+q₂}` coincides with the Alexander–Whitney
cup product on base simplices tensored with the fiber cup product `normCohomologyCup F`
whenever `finrank (ZMod 2) (NormCohomology F q₁) ≤ 1` and `finrank (ZMod 2) (NormCohomology F q₂) ≤ 1`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. Retraction Helpers and Relative Normalization -/

/-- `normRetract` preserves vanishing on any subcomplex `A : S.Subcomplex`. -/
lemma normRetract_mem_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) {α : Mod2Cochain S n}
    (hα : ∀ σ ∈ A.obj (op ⦋n⦌), α σ = 0) : normRetract S n α ∈ NormRelCochain S A n := by
  intro σ hσ; have hnat := normRetract_natural A.ι n α
  rw [show Mod2CapProduct.cochainMap A.ι n α = 0 from funext fun x => hα x.1 x.2, map_zero] at hnat
  exact congrFun (congrArg Subtype.val hnat) ⟨σ, hσ⟩

private def retFrontHom (r₁ r₂ : ℕ) : ⦋r₁ + r₂⦌ ⟶ ⦋r₁⦌ :=
  SimplexCategory.mkHom ⟨fun k => ⟨min k.1 r₁, by omega⟩, fun _ _ hab => by change min _ r₁ ≤ min _ r₁; omega⟩
private def retBackHom (r₁ r₂ : ℕ) : ⦋r₁ + r₂⦌ ⟶ ⦋r₂⦌ :=
  SimplexCategory.mkHom ⟨fun k => ⟨k.1 - r₁, by omega⟩, fun _ _ hab => by change _ - r₁ ≤ _ - r₁; omega⟩
private def retFront (r₁ r₂ : ℕ) : (Δ[r₁ + r₂] : SSet.{0}) ⟶ Δ[r₁] := SSet.stdSimplex.map (retFrontHom r₁ r₂)
private def retBack (r₁ r₂ : ℕ) : (Δ[r₁ + r₂] : SSet.{0}) ⟶ Δ[r₂] := SSet.stdSimplex.map (retBackHom r₁ r₂)
private def retFrontProd (r₁ r₂ : ℕ) (F : SSet.{0}) : Δ[r₁ + r₂] ⊗ F ⟶ Δ[r₁] ⊗ F := mapProd (retFrontHom r₁ r₂) F
private def retBackProd (r₁ r₂ : ℕ) (F : SSet.{0}) : Δ[r₁ + r₂] ⊗ F ⟶ Δ[r₂] ⊗ F := mapProd (retBackHom r₁ r₂) F
private def zetaFront (r₁ r₂ : ℕ) : NormCochain Δ[r₁ + r₂] r₁ := normCochainMap (retFront r₁ r₂) r₁ (omegaCochain r₁).1
private def zetaBack (r₁ r₂ : ℕ) : NormCochain Δ[r₁ + r₂] r₂ := normCochainMap (retBack r₁ r₂) r₂ (omegaCochain r₂).1

private lemma normCup_zetaFront_zetaBack (r₁ r₂ : ℕ) :
    normCup Δ[r₁ + r₂] (zetaFront r₁ r₂) (zetaBack r₁ r₂) = (omegaCochain (r₁ + r₂)).1 := by
  apply Subtype.ext; funext σ
  change (if Δ[r₁].map (frontFace r₁ r₂).op ((retFront r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁⦌) then (1 : ZMod 2) else 0) *
      (if Δ[r₂].map (backFace r₁ r₂).op ((retBack r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₂⦌) then (1 : ZMod 2) else 0) =
    if σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁ + r₂⦌) then 1 else 0
  have hiff : (Δ[r₁].map (frontFace r₁ r₂).op ((retFront r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁⦌) ∧
      Δ[r₂].map (backFace r₁ r₂).op ((retBack r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₂⦌)) ↔
      σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁ + r₂⦌) := by
    constructor
    · rintro ⟨h1, h2⟩; refine SSet.stdSimplex.ext _ _ fun k => Fin.ext ?_; change (σ k).1 = k.1
      by_cases hk : k.1 < r₁
      · have h := congrArg Fin.val (congrArg (fun w => w ⟨k.1, by omega⟩) h1)
        change min (σ ⟨k.1, by omega⟩).1 r₁ = k.1 at h
        rw [show (⟨k.1, by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext rfl] at h; omega
      · by_cases hke : k.1 = r₁
        · have ha := congrArg Fin.val (congrArg (fun w => w ⟨r₁, by omega⟩) h1)
          have hb := congrArg Fin.val (congrArg (fun w => w ⟨0, by omega⟩) h2)
          change min (σ ⟨r₁, by omega⟩).1 r₁ = r₁ at ha; change (σ ⟨r₁ + 0, by omega⟩).1 - r₁ = 0 at hb
          rw [show (⟨r₁, by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext hke.symm] at ha
          rw [show (⟨r₁ + 0, by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext (by simp [hke])] at hb; omega
        · have hb := congrArg Fin.val (congrArg (fun w => w ⟨k.1 - r₁, by omega⟩) h2)
          change (σ ⟨r₁ + (k.1 - r₁), by omega⟩).1 - r₁ = k.1 - r₁ at hb
          rw [show (⟨r₁ + (k.1 - r₁), by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext (by dsimp; omega)] at hb; omega
    · rintro rfl; exact ⟨SSet.stdSimplex.ext _ _ fun k => Fin.ext (by change min k.1 r₁ = k.1; omega),
        SSet.stdSimplex.ext _ _ fun k => Fin.ext (by change (r₁ + k.1) - r₁ = k.1; omega)⟩
  by_cases h : σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁ + r₂⦌)
  · rcases hiff.mpr h with ⟨h1, h2⟩; rw [if_pos h1, if_pos h2, if_pos h, mul_one]
  · rw [if_neg h]; by_cases h1 : Δ[r₁].map (frontFace r₁ r₂).op ((retFront r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁⦌)
    · rw [if_pos h1, if_neg (fun h2 => h (hiff.mp ⟨h1, h2⟩)), mul_zero]
    · rw [if_neg h1, zero_mul]

private def retFrontSub (r₁ r₂ : ℕ) (F : SSet.{0}) : (Δ[r₁ + r₂] ⊗ F).Subcomplex where
  obj q := { x | (retFront r₁ r₂).app q x.1 ∈ (SSet.boundary r₁).obj q }
  map f x hx := by have hnat : (retFront r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) = Δ[r₁].map f ((retFront r₁ r₂).app _ x.1) := ConcreteCategory.congr_hom ((retFront r₁ r₂).naturality f) x.1; change (retFront r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) ∈ (SSet.boundary r₁).obj _; rw [hnat]; exact (SSet.boundary r₁).map f hx

private def retBackSub (r₁ r₂ : ℕ) (F : SSet.{0}) : (Δ[r₁ + r₂] ⊗ F).Subcomplex where
  obj q := { x | (retBack r₁ r₂).app q x.1 ∈ (SSet.boundary r₂).obj q }
  map f x hx := by have hnat : (retBack r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) = Δ[r₂].map f ((retBack r₁ r₂).app _ x.1) := ConcreteCategory.congr_hom ((retBack r₁ r₂).naturality f) x.1; change (retBack r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) ∈ (SSet.boundary r₂).obj _; rw [hnat]; exact (SSet.boundary r₂).map f hx

private lemma cup_vanish_boundary {r₁ r₂ n₁ n₂ : ℕ} {F : SSet.{0}}
    {a : Mod2Cochain (Δ[r₁ + r₂] ⊗ F) n₁} {b : Mod2Cochain (Δ[r₁ + r₂] ⊗ F) n₂}
    (ha : ∀ σ ∈ (retFrontSub r₁ r₂ F).obj (op ⦋n₁⦌), a σ = 0)
    (hb : ∀ σ ∈ (retBackSub r₁ r₂ F).obj (op ⦋n₂⦌), b σ = 0)
    (σ : (Δ[r₁ + r₂] ⊗ F) _⦋n₁ + n₂⦌) (hσ : σ ∈ (prodSubcomplex (SSet.boundary (r₁ + r₂)) F).obj (op ⦋n₁ + n₂⦌)) :
    cochainCup (Δ[r₁ + r₂] ⊗ F) a b σ = 0 := by
  change a _ * b _ = 0; rcases (SSet.mem_boundary_iff_notMem_range σ.1).mp hσ with ⟨j, hj⟩
  by_cases hjlt : j.1 < r₁
  · rw [ha _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨j.1, by omega⟩, fun ⟨t, ht⟩ => hj ⟨(frontFace n₁ n₂).toOrderHom t, Fin.ext <| by
      have h := congrArg Fin.val ht; change min (σ.1 ((frontFace n₁ n₂).toOrderHom t)).1 r₁ = j.1 at h; omega⟩⟩), zero_mul]
  · by_cases hjgt : r₁ < j.1
    · rw [hb _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨j.1 - r₁, by omega⟩, fun ⟨t, ht⟩ => hj ⟨(backFace n₁ n₂).toOrderHom t, Fin.ext <| by
        have h := congrArg Fin.val ht; change (σ.1 ((backFace n₁ n₂).toOrderHom t)).1 - r₁ = j.1 - r₁ at h; omega⟩⟩), mul_zero]
    · have hne : (σ.1 ⟨n₁, by omega⟩).1 ≠ r₁ := fun heq => hj ⟨⟨n₁, by omega⟩, Fin.ext (by omega)⟩
      by_cases hv : (σ.1 ⟨n₁, by omega⟩).1 < r₁
      · rw [ha _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨r₁, by omega⟩, fun ⟨t, ht⟩ => by
          have h := congrArg Fin.val ht; change min (σ.1 ((frontFace n₁ n₂).toOrderHom t)).1 r₁ = r₁ at h
          have hmon : (σ.1 ((frontFace n₁ n₂).toOrderHom t)).1 ≤ (σ.1 ⟨n₁, by omega⟩).1 :=
            SSet.stdSimplex.monotone_apply σ.1 (show ((frontFace n₁ n₂).toOrderHom t).1 ≤ n₁ by change t.1 ≤ n₁; omega)
          omega⟩), zero_mul]
      · rw [hb _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨0, by omega⟩, fun ⟨t, ht⟩ => by
          have h := congrArg Fin.val ht; change (σ.1 ((backFace n₁ n₂).toOrderHom t)).1 - r₁ = 0 at h
          have hmon : (σ.1 ⟨n₁, by omega⟩).1 ≤ (σ.1 ((backFace n₁ n₂).toOrderHom t)).1 :=
            SSet.stdSimplex.monotone_apply σ.1 (show n₁ ≤ ((backFace n₁ n₂).toOrderHom t).1 by change n₁ ≤ n₁ + t.1; omega)
          omega⟩), mul_zero]

private lemma cup_eq_ret_cup {r₁ r₂ n₁ n₂ : ℕ} {F : SSet.{0}}
    (η₁ : Mod2Cochain (Δ[r₁ + r₂] ⊗ F) n₁) (η₂ : Mod2Cochain (Δ[r₁ + r₂] ⊗ F) n₂)
    (hη₁ : ∀ s : (Δ[r₁ + r₂] ⊗ F) _⦋n₁⦌, (∀ k, (s.1 k).1 < r₁) → η₁ s = 0)
    (hη₂ : ∀ s : (Δ[r₁ + r₂] ⊗ F) _⦋n₂⦌, (∀ k, r₁ < (s.1 k).1) → η₂ s = 0)
    (hbd₁ : ∀ s : (Δ[r₁] ⊗ F) _⦋n₁⦌, s.1 ∈ (SSet.boundary r₁).obj (op ⦋n₁⦌) → η₁ ((mapProd (frontFace r₁ r₂) F).app (op ⦋n₁⦌) s) = 0)
    (hbd₂ : ∀ s : (Δ[r₂] ⊗ F) _⦋n₂⦌, s.1 ∈ (SSet.boundary r₂).obj (op ⦋n₂⦌) → η₂ ((mapProd (backFace r₁ r₂) F).app (op ⦋n₂⦌) s) = 0) :
    cochainCup (Δ[r₁ + r₂] ⊗ F) η₁ η₂ =
      cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F ≫ mapProd (frontFace r₁ r₂) F) n₁ η₁)
        (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F ≫ mapProd (backFace r₁ r₂) F) n₂ η₂) := by
  funext σ
  change η₁ _ * η₂ _ = η₁ ((mapProd (frontFace r₁ r₂) F).app (op ⦋n₁⦌) ((retFrontProd r₁ r₂ F).app (op ⦋n₁⦌) _)) *
    η₂ ((mapProd (backFace r₁ r₂) F).app (op ⦋n₂⦌) ((retBackProd r₁ r₂ F).app (op ⦋n₂⦌) _))
  by_cases hlt : (σ.1 ⟨n₁, by omega⟩).1 < r₁
  · have h1 : ∀ k : Fin (n₁ + 1), (((Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ).1 k).1 < r₁ := fun k =>
      lt_of_le_of_lt (SSet.stdSimplex.monotone_apply σ.1 (show ((frontFace n₁ n₂).toOrderHom k).1 ≤ n₁ by change k.1 ≤ n₁; omega)) hlt
    rw [hη₁ _ h1, zero_mul, hbd₁ _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨r₁, by omega⟩, fun ⟨k, hk⟩ => by
      have h := congrArg Fin.val hk; change min (((Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ).1 k).1 r₁ = r₁ at h; have := h1 k; omega⟩), zero_mul]
  · by_cases hgt : r₁ < (σ.1 ⟨n₁, by omega⟩).1
    · have h2 : ∀ k : Fin (n₂ + 1), r₁ < (((Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ).1 k).1 := fun k =>
        lt_of_lt_of_le hgt (SSet.stdSimplex.monotone_apply σ.1 (show n₁ ≤ ((backFace n₁ n₂).toOrderHom k).1 by change n₁ ≤ n₁ + k.1; omega))
      rw [hη₂ _ h2, mul_zero, hbd₂ _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨0, by omega⟩, fun ⟨k, hk⟩ => by
        have h := congrArg Fin.val hk; change (((Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ).1 k).1 - r₁ = 0 at h; have := h2 k; omega⟩), mul_zero]
    · have heq : (σ.1 ⟨n₁, by omega⟩).1 = r₁ := by omega
      have hL : (mapProd (frontFace r₁ r₂) F).app (op ⦋n₁⦌) ((retFrontProd r₁ r₂ F).app (op ⦋n₁⦌) ((Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ)) =
          (Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ := Prod.ext (SSet.stdSimplex.ext _ _ fun k => Fin.ext <| by
        change min (σ.1 ((frontFace n₁ n₂).toOrderHom k)).1 r₁ = (σ.1 ((frontFace n₁ n₂).toOrderHom k)).1
        have hmon : (σ.1 ((frontFace n₁ n₂).toOrderHom k)).1 ≤ (σ.1 ⟨n₁, by omega⟩).1 :=
          SSet.stdSimplex.monotone_apply σ.1 (show ((frontFace n₁ n₂).toOrderHom k).1 ≤ n₁ by change k.1 ≤ n₁; omega)
        omega) rfl
      have hR : (mapProd (backFace r₁ r₂) F).app (op ⦋n₂⦌) ((retBackProd r₁ r₂ F).app (op ⦋n₂⦌) ((Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ)) =
          (Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ := Prod.ext (SSet.stdSimplex.ext _ _ fun k => Fin.ext <| by
        change r₁ + ((σ.1 ((backFace n₁ n₂).toOrderHom k)).1 - r₁) = (σ.1 ((backFace n₁ n₂).toOrderHom k)).1
        have hmon : (σ.1 ⟨n₁, by omega⟩).1 ≤ (σ.1 ((backFace n₁ n₂).toOrderHom k)).1 :=
          SSet.stdSimplex.monotone_apply σ.1 (show n₁ ≤ ((backFace n₁ n₂).toOrderHom k).1 by change n₁ ≤ n₁ + k.1; omega)
        omega) rfl
      rw [hL, hR]

/-! ### 2. Relative Cup-Product Commutation via `cupIAt 1` -/

private lemma rel_coboundary_of_raw {S : SSet.{0}} {A : S.Subcomplex} {n M : ℕ} (hM : M + 1 = n)
    (cL cR : normRelCocycles S A n) (μRaw : Mod2Cochain S M) (hvan : ∀ σ ∈ A.obj (op ⦋M⦌), μRaw σ = 0)
    (hd : Mod2CapProduct.coboundary S M μRaw = cochainCast S hM.symm (cL.1.1.1 - cR.1.1.1)) :
    normRelCohomologyMk S A n cL = normRelCohomologyMk S A n cR := by
  subst hM; rw [cochainCast_refl] at hd
  refine (Submodule.Quotient.eq _).mpr ⟨⟨normRetract S M μRaw, normRetract_mem_rel S A M hvan⟩, Subtype.ext <| Subtype.ext <| Subtype.ext ?_⟩
  change (normCoboundary S M (normRetract S M μRaw)).1 = cL.1.1.1 - cR.1.1.1
  rw [show (normCoboundary S M (normRetract S M μRaw)).1 = (normRetract S (M + 1) (Mod2CapProduct.coboundary S M μRaw)).1 from
    congrArg Subtype.val (normRetract_coboundary S M μRaw).symm, hd]
  exact congrArg Subtype.val (normRetract_of_norm S (M + 1) ⟨_, (NormCochain S (M + 1)).sub_mem cL.1.1.2 cR.1.1.2⟩)

private lemma zetaFront_d (r₁ r₂ : ℕ) (F : SSet.{0}) :
    Mod2CapProduct.coboundary (Δ[r₁ + r₂] ⊗ F) r₁ (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1) = 0 := by
  change (normCoboundary _ r₁ (normCochainMap (fst Δ[r₁ + r₂] F) r₁ (normCochainMap (retFront r₁ r₂) r₁ (omegaCochain r₁).1))).1 = 0
  rw [← normCochainMap_coboundary, ← normCochainMap_coboundary, show normCoboundary Δ[r₁] r₁ (omegaCochain r₁).1 = 0 from congrArg Subtype.val (omegaCochain_cocycle r₁), map_zero, map_zero]; rfl

private lemma zetaBack_d (r₁ r₂ : ℕ) (F : SSet.{0}) :
    Mod2CapProduct.coboundary (Δ[r₁ + r₂] ⊗ F) r₂ (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1) = 0 := by
  change (normCoboundary _ r₂ (normCochainMap (fst Δ[r₁ + r₂] F) r₂ (normCochainMap (retBack r₁ r₂) r₂ (omegaCochain r₂).1))).1 = 0
  rw [← normCochainMap_coboundary, ← normCochainMap_coboundary, show normCoboundary Δ[r₂] r₂ (omegaCochain r₂).1 = 0 from congrArg Subtype.val (omegaCochain_cocycle r₂), map_zero, map_zero]; rfl

private lemma cross_cup_rel_coboundary (r₁ r₂ q₁ q₂ k : ℕ) (hk : r₁ + q₂ = k + 1) (F : SSet.{0}) (c₁ : normCocycles F q₁) (c₂ : normCocycles F q₂)
    (cL cR : normRelCocycles (Δ[r₁ + r₂] ⊗ F) (prodSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = cochainCast (Δ[r₁ + r₂] ⊗ F) (by omega : (q₁ + (r₁ + q₂)) + r₂ = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup (Δ[r₁ + r₂] ⊗ F) (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1)
        (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1)))
        (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1)))
    (hcR : cR.1.1.1 = cochainCast (Δ[r₁ + r₂] ⊗ F) (by omega : (q₁ + (q₂ + r₁)) + r₂ = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup (Δ[r₁ + r₂] ⊗ F) (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1)
        (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1)))
        (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1))) : normRelCohomologyMk _ _ _ cL = normRelCohomologyMk _ _ _ cR := by
  let X := Δ[r₁ + r₂] ⊗ F; let A := prodSubcomplex (SSet.boundary (r₁ + r₂)) F
  let f₁ := Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1; let f₂ := Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1
  let z₁ := Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1; let z₂ := Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1
  have hz₁_van : ∀ σ ∈ (retFrontSub r₁ r₂ F).obj (op ⦋r₁⦌), z₁ σ = 0 := fun σ hσ => (omegaCochain r₁).2 _ hσ
  have hz₂_van : ∀ σ ∈ (retBackSub r₁ r₂ F).obj (op ⦋r₂⦌), z₂ σ = 0 := fun σ hσ => (omegaCochain r₂).2 _ hσ
  have hf₁d : Mod2CapProduct.coboundary X q₁ f₁ = 0 := by rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary F q₁ c₁.1.1 = 0 from congrArg Subtype.val c₁.2, map_zero]
  have hf₂d : Mod2CapProduct.coboundary X q₂ f₂ = 0 := by rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary F q₂ c₂.1.1 = 0 from congrArg Subtype.val c₂.2, map_zero]
  let hcup : Mod2Cochain X k := cupIAt (ssetToFaceComplex X) r₁ q₂ 1 k z₁ f₂
  have hh_van : ∀ σ ∈ (retFrontSub r₁ r₂ F).obj (op ⦋k⦌), hcup σ = 0 := fun σ hσ =>
    congrFun (cupIAt_mem_relCochains_left X (retFrontSub r₁ r₂ F) r₁ q₂ 1 k (funext fun x => hz₁_van x.1 x.2) f₂) ⟨σ, hσ⟩
  have hd_hcup : Mod2CapProduct.coboundary X k hcup = cochainCast X hk (cochainCup X z₁ f₂) + cochainCast X (by omega : q₂ + r₁ = k + 1) (cochainCup X f₂ z₁) := by
    have hcore := coboundary_cupIAt_succ (ssetToFaceComplex X) r₁ q₂ 0 k z₁ f₂
    rw [coboundary_sset_eq, coboundary_sset_eq, coboundary_sset_eq, zetaFront_d r₁ r₂ F, hf₂d,
      cupIAt_zero_left, cupIAt_zero_right, add_zero, zero_add, zero_add] at hcore
    rw [hcore, ← cochainCast_cupIAt X r₁ q₂ 0 hk z₁ f₂, cupIAt_zero_eq_cochainCup, ← cochainCast_cupIAt X q₂ r₁ 0 (by omega : q₂ + r₁ = k + 1) f₂ z₁, cupIAt_zero_eq_cochainCup]
  refine rel_coboundary_of_raw (by omega : (q₁ + k) + r₂ + 1 = (q₁ + q₂) + (r₁ + r₂)) cL cR (cochainCup X (cochainCup X f₁ hcup) z₂)
    (fun σ hσ => cup_vanish_boundary (fun τ hτ => by change f₁ _ * hcup _ = 0; rw [hh_van _ ((retFrontSub r₁ r₂ F).map (backFace q₁ k).op hτ), mul_zero]) hz₂_van σ hσ) ?_
  have hsub : cL.1.1.1 - cR.1.1.1 = cL.1.1.1 + cR.1.1.1 := funext fun σ => zmod2_sub_eq_add _ _
  rw [coboundary_cochainCup, zetaBack_d r₁ r₂ F, coboundary_cochainCup, hf₁d, hd_hcup, cochainCup_zero_l, cochainCup_zero_r,
    map_zero, zero_add, add_zero, map_add, map_add, LinearMap.add_apply, map_add, hsub, map_add, hcL, hcR, cochainCast_trans, cochainCast_trans]
  congr 1
  · have h1 := cochainCast_cup X (rfl : q₁ = q₁) hk f₁ (cochainCup X z₁ f₂); rw [cochainCast_refl] at h1
    have h2 := cochainCast_cup X (by omega : q₁ + (r₁ + q₂) = q₁ + (k + 1)) (rfl : r₂ = r₂) (cochainCup X f₁ (cochainCup X z₁ f₂)) z₂; rw [cochainCast_refl] at h2
    rw [h1, h2, cochainCast_trans]
  · have h1 := cochainCast_cup X (rfl : q₁ = q₁) (by omega : q₂ + r₁ = k + 1) f₁ (cochainCup X f₂ z₁); rw [cochainCast_refl] at h1
    have h2 := cochainCast_cup X (by omega : q₁ + (q₂ + r₁) = q₁ + (k + 1)) (rfl : r₂ = r₂) (cochainCup X f₁ (cochainCup X f₂ z₁)) z₂; rw [cochainCast_refl] at h2
    rw [h1, h2, cochainCast_trans]

private lemma cross_cup_rel_zero (r₁ r₂ q₁ q₂ : ℕ) (hr₁ : r₁ = 0) (hq₂ : q₂ = 0) (F : SSet.{0}) (c₁ : normCocycles F q₁) (c₂ : normCocycles F q₂)
    (cL cR : normRelCocycles (Δ[r₁ + r₂] ⊗ F) (prodSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = cochainCast (Δ[r₁ + r₂] ⊗ F) (by omega : (q₁ + (r₁ + q₂)) + r₂ = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup (Δ[r₁ + r₂] ⊗ F) (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1)
        (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1)))
        (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1)))
    (hcR : cR.1.1.1 = cochainCast (Δ[r₁ + r₂] ⊗ F) (by omega : (q₁ + (q₂ + r₁)) + r₂ = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup (Δ[r₁ + r₂] ⊗ F) (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1)
        (cochainCup (Δ[r₁ + r₂] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1)))
        (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1))) : normRelCohomologyMk _ _ _ cL = normRelCohomologyMk _ _ _ cR := by
  refine congrArg (normRelCohomologyMk _ _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext (hcL.trans (Eq.trans ?_ hcR.symm)))
  subst hr₁; subst hq₂; rw [show cochainCup (Δ[0 + r₂] ⊗ F) (Mod2CapProduct.cochainMap (fst Δ[0 + r₂] F) 0 (zetaFront 0 r₂).1)
      (Mod2CapProduct.cochainMap (snd Δ[0 + r₂] F) 0 c₂.1.1) = cochainCup (Δ[0 + r₂] ⊗ F)
      (Mod2CapProduct.cochainMap (snd Δ[0 + r₂] F) 0 c₂.1.1) (Mod2CapProduct.cochainMap (fst Δ[0 + r₂] F) 0 (zetaFront 0 r₂).1) by
    funext σ; simp only [cochainCup_apply]; rw [show frontFace 0 0 = backFace 0 0 from by ext k; exact (Nat.zero_add _).symm, mul_comm]]

private lemma cross_cup_rel_eq (r₁ r₂ q₁ q₂ : ℕ) (F : SSet.{0}) (c₁ : normCocycles F q₁) (c₂ : normCocycles F q₂) :
    let X := Δ[r₁ + r₂] ⊗ F; let A := prodSubcomplex (SSet.boundary (r₁ + r₂)) F
    let a₁ : Mod2Cochain X (q₁ + r₁) := cochainCup X (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1)
    let a₂ : Mod2Cochain X (q₂ + r₂) := cochainCup X (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1)
    ∃ (hbd : (⟨cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X a₁ a₂),
        cochainCast_mem_norm X _ (normCup X (normCup X (normCochainMap (snd _ F) q₁ c₁.1) (normCochainMap (fst _ F) r₁ (zetaFront r₁ r₂)))
          (normCup X (normCochainMap (snd _ F) q₂ c₂.1) (normCochainMap (fst _ F) r₂ (zetaBack r₁ r₂)))).2⟩ : NormCochain X _) ∈ NormRelCochain X A _)
      (hcoc : normRelCoboundary X A _ ⟨_, hbd⟩ = 0),
      normRelCohomologyMk X A _ ⟨⟨_, hbd⟩, hcoc⟩ =
        crossOmegaEquiv (r₁ + r₂) (q₁ + q₂) F (normCohomologyCup F (normCohomologyMk F q₁ c₁) (normCohomologyMk F q₂ c₂)) := by
  intro X A a₁ a₂
  let f₁ := Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1; let f₂ := Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1
  let z₁ := Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1; let z₂ := Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1
  have hz₁_van : ∀ σ ∈ (retFrontSub r₁ r₂ F).obj (op ⦋r₁⦌), z₁ σ = 0 := fun σ hσ => (omegaCochain r₁).2 _ hσ
  have hz₂_van : ∀ σ ∈ (retBackSub r₁ r₂ F).obj (op ⦋r₂⦌), z₂ σ = 0 := fun σ hσ => (omegaCochain r₂).2 _ hσ
  have ha₁_van : ∀ σ ∈ (retFrontSub r₁ r₂ F).obj (op ⦋q₁ + r₁⦌), a₁ σ = 0 := fun σ hσ => by change f₁ _ * z₁ _ = 0; rw [hz₁_van _ ((retFrontSub r₁ r₂ F).map (backFace q₁ r₁).op hσ), mul_zero]
  have ha₂_van : ∀ σ ∈ (retBackSub r₁ r₂ F).obj (op ⦋q₂ + r₂⦌), a₂ σ = 0 := fun σ hσ => by change f₂ _ * z₂ _ = 0; rw [hz₂_van _ ((retBackSub r₁ r₂ F).map (backFace q₂ r₂).op hσ), mul_zero]
  have hf₁d : Mod2CapProduct.coboundary X q₁ f₁ = 0 := by rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary F q₁ c₁.1.1 = 0 from congrArg Subtype.val c₁.2, map_zero]
  have hf₂d : Mod2CapProduct.coboundary X q₂ f₂ = 0 := by rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary F q₂ c₂.1.1 = 0 from congrArg Subtype.val c₂.2, map_zero]
  have hbd : (⟨cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X a₁ a₂),
      cochainCast_mem_norm X _ (normCup X (normCup X (normCochainMap (snd _ F) q₁ c₁.1) (normCochainMap (fst _ F) r₁ (zetaFront r₁ r₂)))
        (normCup X (normCochainMap (snd _ F) q₂ c₂.1) (normCochainMap (fst _ F) r₂ (zetaBack r₁ r₂)))).2⟩ : NormCochain X _) ∈ NormRelCochain X A _ := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : (q₁ + r₁) + (q₂ + r₂) = N) (w : X _⦋N⦌), w ∈ A.obj (op ⦋N⦌) → cochainCast X hN (cochainCup X a₁ a₂) w = 0 by
      rintro _ rfl w hw; rw [cochainCast_refl]; exact cup_vanish_boundary ha₁_van ha₂_van w hw) _ _ σ hσ
  have hcoc : normRelCoboundary X A _ ⟨_, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change Mod2CapProduct.coboundary X _ (cochainCast X _ (cochainCup X a₁ a₂)) = 0
    rw [cochainCast_coboundary, coboundary_cochainCup, coboundary_cochainCup, coboundary_cochainCup, hf₁d, hf₂d, zetaFront_d r₁ r₂ F, zetaBack_d r₁ r₂ F]
    simp [cochainCup_zero_r]
  refine ⟨hbd, hcoc, ?_⟩
  have hreassoc_lhs : cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X a₁ a₂) =
      cochainCast X (by omega : (q₁ + (r₁ + q₂)) + r₂ = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X (cochainCup X f₁ (cochainCup X z₁ f₂)) z₂) := cochainCup4_reassoc X _ _ f₁ z₁ f₂ z₂
  have hreassoc_rhs : (relCrossCochain (SSet.boundary (r₁ + r₂)) F (normCup F c₁.1 c₂.1) (omegaCochain (r₁ + r₂))).1.1 =
      cochainCast X (by omega : (q₁ + (q₂ + r₁)) + r₂ = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X (cochainCup X f₁ (cochainCup X f₂ z₁)) z₂) := by
    have hω : Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) (r₁ + r₂) (omegaCochain (r₁ + r₂)).1.1 = cochainCup X z₁ z₂ := by
      rw [← congrArg Subtype.val (normCup_zetaFront_zetaBack r₁ r₂)]; exact Mod2CapProduct.cochainMap_cochainCup (fst Δ[r₁ + r₂] F) _ _
    change cochainCup X (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) (q₁ + q₂) (cochainCup F c₁.1.1 c₂.1.1))
      (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) (r₁ + r₂) (omegaCochain (r₁ + r₂)).1.1) = _
    rw [hω, Mod2CapProduct.cochainMap_cochainCup (snd Δ[r₁ + r₂] F) c₁.1.1 c₂.1.1, ← cochainCast_refl X _ (cochainCup X _ _)]
    exact cochainCup4_reassoc X rfl _ f₁ f₂ z₁ z₂
  rw [normCohomologyCup_mk, crossOmegaEquiv_mk]
  by_cases h0 : r₁ + q₂ = 0
  · exact cross_cup_rel_zero r₁ r₂ q₁ q₂ (by omega) (by omega) F c₁ c₂ ⟨⟨_, hbd⟩, hcoc⟩ _ hreassoc_lhs hreassoc_rhs
  · exact cross_cup_rel_coboundary r₁ r₂ q₁ q₂ (r₁ + q₂ - 1) (by omega) F c₁ c₂ ⟨⟨_, hbd⟩, hcoc⟩ _ hreassoc_lhs hreassoc_rhs

/-! ### 3. Pullback Identification and `e1FunEquiv_mul` -/

lemma mapProd_rel_coh_bd {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m q : ℕ} (α : (serreDGA p).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) :
    let η0 : NormCochain (Δ[m] ⊗ F) (r + q) := normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1
    let η : NormCochain (Δ[m] ⊗ F) (q + r) := ⟨cochainCast _ (Nat.add_comm r q) η0.1, cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ hbd : normCochainMap (mapProd ι F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r),
      normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0 := by
  intro η0 η; let mIso := mapPullbackIso T b ι
  have hbd : normCochainMap (mapProd ι F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) := fun z hz => by
    rcases boundary_factors_lt hz with ⟨k, hk, φ, j, hj⟩; have h2 := (mIso.hom.app (op ⦋q + r⦌) z).2
    change p.app (op ⦋q + r⦌) ((mIso.hom.app (op ⦋q + r⦌) z).1.1) = B.map (SSet.stdSimplex.objEquiv.{0} z.1).op (B.map ι.op b) at h2
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌), BaseDegLT B r N (p.app (op ⦋N⦌) ((mIso.hom.app (op ⦋N⦌) w).1.1)) →
      cochainCast (Δ[m] ⊗ F) hN η0.1 ((mapProd ι F).app (op ⦋N⦌) w) = 0 by rintro _ rfl w hw; rw [cochainCast_refl]; exact α.2.1 _ hw)
      (q + r) (Nat.add_comm r q) z ⟨k, hk, φ, B.map j.op (B.map ι.op b), by rw [h2, ← hj, op_comp, B.map_comp]; rfl⟩
  refine ⟨hbd, Subtype.ext <| Subtype.ext <| funext fun z => ?_⟩
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N + 1⦌),
      Mod2CapProduct.coboundary (Δ[r] ⊗ F) N (Mod2CapProduct.cochainMap (mapProd ι F) N (cochainCast (Δ[m] ⊗ F) hN η0.1)) w = 0 by
    rintro _ rfl w; rw [cochainCast_refl, ← Mod2CapProduct.cochainMap_coboundary]
    change (Mod2CapProduct.coboundary (Δ[m] ⊗ F) (r + q) (Mod2CapProduct.cochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1.1))
      ((mapProd ι F).app (op ⦋r + q + 1⦌) w) = 0
    rw [← Mod2CapProduct.cochainMap_coboundary]
    exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} w.1, B.map ι.op b, (mIso.hom.app (op ⦋r + q + 1⦌) w).2⟩) (q + r) (Nat.add_comm r q) z

private lemma mapProd_rel_coh_pos {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m q : ℕ} [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (α : (serreDGA p).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) (hnd : B.map ι.op b ∈ B.nonDegenerate r)
    (hbd : normCochainMap (mapProd ι F) (q + r) ⟨cochainCast (Δ[m] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ ∈
      NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) :
    normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ =
      crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩) := by
  let mIso := mapPullbackIso T b ι; let ψIso : Δ[r] ⊗ F ≅ Δ[r] ⊗ F := mIso.trans (T.triv (B.map ι.op b))
  let hψ1 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      ψIso.hom.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun k σ hσ => by
    change ((T.triv (B.map ι.op b)).hom.app (op ⦋k⦌) (mIso.hom.app (op ⦋k⦌) σ)).1 ∈ (SSet.boundary r).obj (op ⦋k⦌); rw [triv_hom_fst]; exact hσ
  let hψ2 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      ψIso.inv.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun k σ hσ => by
    change ((T.triv (B.map ι.op b)).inv.app (op ⦋k⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋k⦌); rw [triv_inv_fst]; exact hσ
  let eψRel : NormRelCohomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) ≃ₗ[ZMod 2]
      NormRelCohomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    LinearEquiv.ofLinearMap (normRelCohomologyMap ψIso.hom hψ1 (q + r)) (normRelCohomologyMap ψIso.inv hψ2 (q + r))
      (LinearMap.ext fun y => Quotient.inductionOn' y fun c => congrArg (normRelCohomologyMk _ _ _) <|
        Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by change c.1.1.1 ((ψIso.hom ≫ ψIso.inv).app _ σ) = _; rw [ψIso.hom_inv_id]; rfl)
      (LinearMap.ext fun y => Quotient.inductionOn' y fun c => congrArg (normRelCohomologyMk _ _ _) <|
        Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by change c.1.1.1 ((ψIso.inv ≫ ψIso.hom).app _ σ) = _; rw [ψIso.inv_hom_id]; rfl)
  set val := e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩
  have hrel_id : eψRel (crossOmegaEquiv r q F val) = crossOmegaEquiv r q F val :=
    (LinearEquiv.symm_apply_eq (crossOmegaEquiv r q F)).mp (unique_aut_of_finrank_le_one hF
      ((crossOmegaEquiv r q F).trans (eψRel.trans (crossOmegaEquiv r q F).symm)) val)
  let cTriv : NormCochain (Δ[r] ⊗ F) (q + r) :=
    ⟨cochainCast (Δ[r] ⊗ F) (Nat.add_comm r q) (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1),
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩
  have hcTriv_bd : cTriv ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
      cochainCast (Δ[r] ⊗ F) hN (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1) σ = 0 by
      rintro _ rfl σ hσ; rw [cochainCast_refl]; exact pullback_mem_rel p (B.map ι.op b) α.2.1 _ (by
        change ((T.triv (B.map ι.op b)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌); rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
  have hcTriv_coc : normRelCoboundary _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
    (show ∀ (N : ℕ) (hN : r + q = N), Mod2CapProduct.coboundary (Δ[r] ⊗ F) N
      (cochainCast _ hN (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1)) = 0 by
      rintro _ rfl; rw [cochainCast_refl, ← Mod2CapProduct.cochainMap_coboundary]
      funext σ; change (Mod2CapProduct.coboundary E (r + q) α.1.1) (((T.triv (B.map ι.op b)).inv.app _ σ).1.1) = 0
      exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} σ.1, B.map ι.op b, by
        have := ((T.triv (B.map ι.op b)).inv.app (op ⦋r + q + 1⦌) σ).2; rwa [triv_inv_fst] at this⟩) (q + r) (Nat.add_comm r q)
  rw [← hrel_id, crossOmegaEquiv_e1FunEquiv, trivRel_cast_pullback_mk T (Nat.add_comm r q) ⟨B.map ι.op b, hnd⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl]
  refine congrArg (normRelCohomologyMk _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
      cochainCast (Δ[m] ⊗ F) hN (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1 ((mapProd ι F).app (op ⦋N⦌) w) =
        cochainCast (Δ[r] ⊗ F) hN (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
    rintro _ rfl w; simp only [cochainCast_refl]
    change α.1.1 ((mIso.hom.app (op ⦋r + q⦌) w).1.1) =
      α.1.1 ((((T.triv (B.map ι.op b)).hom ≫ (T.triv (B.map ι.op b)).inv).app (op ⦋r + q⦌) (mIso.hom.app (op ⦋r + q⦌) w)).1.1)
    rw [(T.triv (B.map ι.op b)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ

lemma mapProd_rel_coh_neg {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m q : ℕ} (α : (serreDGA p).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) (hnd : B.map ι.op b ∉ B.nonDegenerate r)
    (hbd : normCochainMap (mapProd ι F) (q + r) ⟨cochainCast (Δ[m] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ ∈
      NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) : normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = 0 := by
  have hdeg : B.map ι.op b ∈ B.degenerate r := by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hnd
  rcases hdeg with ⟨k, hk, φ, τ, hτ⟩; let mIso := mapPullbackIso T b ι
  have h0 : normCochainMap (mapProd ι F) (q + r) ⟨cochainCast (Δ[m] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ = 0 := Subtype.ext <| funext fun z =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
        cochainCast (Δ[m] ⊗ F) hN (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1 ((mapProd ι F).app (op ⦋N⦌) w) = 0 by
      rintro _ rfl w; rw [cochainCast_refl]; have hw2 := (mIso.hom.app (op ⦋r + q⦌) w).2
      change p.app (op ⦋r + q⦌) (((T.triv b).inv ≫ simplexPullbackMap p b).app (op ⦋r + q⦌) ((mapProd ι F).app (op ⦋r + q⦌) w)) = B.map (SSet.stdSimplex.objEquiv.{0} w.1).op (B.map ι.op b) at hw2
      exact α.2.1 _ ⟨k, hk, SSet.stdSimplex.objEquiv.{0} w.1 ≫ φ, τ, by rw [hw2, ← hτ, op_comp, B.map_comp]; rfl⟩) (q + r) (Nat.add_comm r q) z
  rw [show (⟨⟨_, hbd⟩, hcoc⟩ : normRelCocycles _ _ (q + r)) = 0 from Subtype.ext (Subtype.ext h0), map_zero]

private lemma mapProd_rel_coh {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m q : ℕ} [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (α : (serreDGA p).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) :
    let η0 : NormCochain (Δ[m] ⊗ F) (r + q) := normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1
    let η : NormCochain (Δ[m] ⊗ F) (q + r) := ⟨cochainCast _ (Nat.add_comm r q) η0.1, cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ (hbd : normCochainMap (mapProd ι F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
      (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0),
      normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = crossOmegaEquiv r q F
        (if h : B.map ι.op b ∈ B.nonDegenerate r then e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, h⟩ else 0) := by
  obtain ⟨hbd, hcoc⟩ := mapProd_rel_coh_bd T α b ι; refine ⟨hbd, hcoc, ?_⟩
  by_cases hnd : B.map ι.op b ∈ B.nonDegenerate r
  · rw [dif_pos hnd]; exact mapProd_rel_coh_pos T hF α b ι hnd hbd hcoc
  · rw [dif_neg hnd, map_zero]; exact mapProd_rel_coh_neg T α b ι hnd hbd hcoc

private lemma rel_diff_homotopy {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ}
    {c₁ c₂ : normRelCocycles S A n} (h : normRelCohomologyMk S A n c₁ = normRelCohomologyMk S A n c₂) :
    (c₁.1.1.1 = c₂.1.1.1) ∨
    (∃ (m : ℕ) (hm : n = m + 1) (g : NormRelCochain S A m), Mod2CapProduct.coboundary S m g.1.1 = cochainCast S hm (c₁.1.1.1 - c₂.1.1.1)) := by
  have hdiff := (Submodule.Quotient.eq _).mp h
  cases n with
  | zero => rw [normRelCoboundaries, Submodule.mem_bot] at hdiff; exact Or.inl (sub_eq_zero.mp (congrArg (fun z => z.1.1.1) hdiff))
  | succ m => rcases hdiff with ⟨g, hg⟩; exact Or.inr ⟨m, rfl, g, by rw [cochainCast_refl]; exact congrArg (fun z => z.1.1.1) hg⟩

private lemma retCrossFront_d (r₁ r₂ q₁ : ℕ) (F : SSet.{0}) (c₁ : normCocycles F q₁) :
    Mod2CapProduct.coboundary (Δ[r₁ + r₂] ⊗ F) (q₁ + r₁)
      (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1.1) = 0 := by
  rw [← Mod2CapProduct.cochainMap_coboundary]; change Mod2CapProduct.cochainMap _ _ (Mod2CapProduct.coboundary _ _
    (cochainCup _ (Mod2CapProduct.cochainMap (snd Δ[r₁] F) q₁ c₁.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁] F) r₁ (omegaCochain r₁).1.1))) = 0
  rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
    show Mod2CapProduct.coboundary Δ[r₁] r₁ (omegaCochain r₁).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle r₁),
    show Mod2CapProduct.coboundary F q₁ c₁.1.1 = 0 from congrArg Subtype.val c₁.2]; simp [cochainCup_zero_r]

private lemma cup_rel_replace_left {r₁ r₂ q₁ q₂ : ℕ} {F : SSet.{0}}
    (u₁ : NormRelCochain (Δ[r₁] ⊗ F) (prodSubcomplex (SSet.boundary r₁) F) (q₁ + r₁))
    (u₂ : NormRelCochain (Δ[r₂] ⊗ F) (prodSubcomplex (SSet.boundary r₂) F) (q₂ + r₂))
    (c₁ : normCocycles F q₁) (hu₁ : normRelCoboundary _ _ (q₁ + r₁) u₁ = 0) (hu₂ : normRelCoboundary _ _ (q₂ + r₂) u₂ = 0)
    (heq₁ : normRelCohomologyMk _ _ (q₁ + r₁) ⟨u₁, hu₁⟩ = crossOmegaEquiv r₁ q₁ F (normCohomologyMk F q₁ c₁))
    (cL cR : normRelCocycles (Δ[r₁ + r₂] ⊗ F) (prodSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = cochainCast _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup _ (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) u₁.1.1) (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1)))
    (hcR : cR.1.1.1 = cochainCast _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup _ (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1.1)
        (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1))) :
    normRelCohomologyMk _ _ _ cL = normRelCohomologyMk _ _ _ cR := by
  let X := Δ[r₁ + r₂] ⊗ F; let w₂ := Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1
  have hw₂_van : ∀ σ ∈ (retBackSub r₁ r₂ F).obj (op ⦋q₂ + r₂⦌), w₂ σ = 0 := fun σ hσ => u₂.2 _ hσ
  have hw₂d : Mod2CapProduct.coboundary X (q₂ + r₂) w₂ = 0 := by
    rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary _ _ u₂.1.1 = 0 from congrArg (fun z => z.1.1) hu₂, map_zero]
  rcases rel_diff_homotopy (heq₁.trans (crossOmegaEquiv_mk r₁ q₁ F c₁)) with h0 | ⟨m, hm, g, hg⟩
  · exact congrArg (normRelCohomologyMk X _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext (by rw [hcL, hcR, h0]))
  · refine rel_coboundary_of_raw (by omega : m + (q₂ + r₂) + 1 = (q₁ + q₂) + (r₁ + r₂)) cL cR
      (cochainCup X (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) m g.1.1) w₂)
      (fun σ hσ => cup_vanish_boundary (fun τ hτ => g.2 _ hτ) hw₂_van σ hσ) ?_
    have h1 := cochainCast_cup X hm (rfl : q₂ + r₂ = q₂ + r₂) (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁)
      (u₁.1.1 - (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1.1)) w₂
    rw [cochainCast_refl] at h1
    rw [coboundary_cochainCup, hw₂d, cochainCup_zero_r, add_zero, ← Mod2CapProduct.cochainMap_coboundary, hg, cochainCast_cochainMap]
    dsimp only; rw [h1, cochainCast_trans, hcL, hcR, ← map_sub, cochainCast_trans]
    exact congrArg (cochainCast X _) (by rw [map_sub, map_sub, LinearMap.sub_apply])

private lemma cup_rel_replace_right {r₁ r₂ q₁ q₂ : ℕ} {F : SSet.{0}}
    (u₂ : NormRelCochain (Δ[r₂] ⊗ F) (prodSubcomplex (SSet.boundary r₂) F) (q₂ + r₂))
    (c₁ : normCocycles F q₁) (c₂ : normCocycles F q₂) (hu₂ : normRelCoboundary _ _ (q₂ + r₂) u₂ = 0)
    (heq₂ : normRelCohomologyMk _ _ (q₂ + r₂) ⟨u₂, hu₂⟩ = crossOmegaEquiv r₂ q₂ F (normCohomologyMk F q₂ c₂))
    (cL cR : normRelCocycles (Δ[r₁ + r₂] ⊗ F) (prodSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = cochainCast _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup _ (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1.1)
        (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1)))
    (hcR : cR.1.1.1 = cochainCast _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (cochainCup _ (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1.1)
        (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) (relCrossCochain (SSet.boundary r₂) F c₂.1 (omegaCochain r₂)).1.1))) :
    normRelCohomologyMk _ _ _ cL = normRelCohomologyMk _ _ _ cR := by
  let X := Δ[r₁ + r₂] ⊗ F
  let a₁ := Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1.1
  have ha₁_van : ∀ σ ∈ (retFrontSub r₁ r₂ F).obj (op ⦋q₁ + r₁⦌), a₁ σ = 0 := fun σ hσ => (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).2 _ hσ
  rcases rel_diff_homotopy (heq₂.trans (crossOmegaEquiv_mk r₂ q₂ F c₂)) with h0 | ⟨m, hm, g, hg⟩
  · exact congrArg (normRelCohomologyMk X _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext (by rw [hcL, hcR, h0]))
  · refine rel_coboundary_of_raw (by omega : (q₁ + r₁) + m + 1 = (q₁ + q₂) + (r₁ + r₂)) cL cR
      (cochainCup X a₁ (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) m g.1.1))
      (fun σ hσ => cup_vanish_boundary ha₁_van (fun τ hτ => g.2 _ hτ) σ hσ) ?_
    have h1 := cochainCast_cup X (rfl : q₁ + r₁ = q₁ + r₁) hm a₁ (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂)
      (u₂.1.1 - (relCrossCochain (SSet.boundary r₂) F c₂.1 (omegaCochain r₂)).1.1))
    rw [cochainCast_refl] at h1
    rw [coboundary_cochainCup, retCrossFront_d r₁ r₂ q₁ F c₁, cochainCup_zero_l, map_zero, zero_add,
      ← Mod2CapProduct.cochainMap_coboundary, hg, cochainCast_cochainMap]
    dsimp only; rw [h1, hcL, hcR, ← map_sub, cochainCast_trans]
    exact congrArg (cochainCast X _) (by rw [map_sub, map_sub])

lemma cup_rel_homotopy {r₁ r₂ q₁ q₂ : ℕ} {F : SSet.{0}}
    (u₁ : NormRelCochain (Δ[r₁] ⊗ F) (prodSubcomplex (SSet.boundary r₁) F) (q₁ + r₁))
    (u₂ : NormRelCochain (Δ[r₂] ⊗ F) (prodSubcomplex (SSet.boundary r₂) F) (q₂ + r₂))
    (c₁ : normCocycles F q₁) (c₂ : normCocycles F q₂)
    (hu₁ : normRelCoboundary _ _ (q₁ + r₁) u₁ = 0) (hu₂ : normRelCoboundary _ _ (q₂ + r₂) u₂ = 0)
    (heq₁ : normRelCohomologyMk _ _ (q₁ + r₁) ⟨u₁, hu₁⟩ = crossOmegaEquiv r₁ q₁ F (normCohomologyMk F q₁ c₁))
    (heq₂ : normRelCohomologyMk _ _ (q₂ + r₂) ⟨u₂, hu₂⟩ = crossOmegaEquiv r₂ q₂ F (normCohomologyMk F q₂ c₂)) :
    let X := Δ[r₁ + r₂] ⊗ F; let A := prodSubcomplex (SSet.boundary (r₁ + r₂)) F
    let w₁ := normCochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) u₁.1
    let w₂ := normCochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) u₂.1
    ∃ (hbd : (⟨cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X w₁.1 w₂.1),
        cochainCast_mem_norm X _ (normCup X w₁ w₂).2⟩ : NormCochain X _) ∈ NormRelCochain X A _)
      (hcoc : normRelCoboundary X A _ ⟨_, hbd⟩ = 0),
      normRelCohomologyMk X A _ ⟨⟨_, hbd⟩, hcoc⟩ =
        crossOmegaEquiv (r₁ + r₂) (q₁ + q₂) F (normCohomologyCup F (normCohomologyMk F q₁ c₁) (normCohomologyMk F q₂ c₂)) := by
  intro X A w₁ w₂
  let a₁ := normCochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).1
  have hw₁d : Mod2CapProduct.coboundary X (q₁ + r₁) w₁.1 = 0 := by
    change (normCoboundary X _ w₁).1 = 0; rw [← normCochainMap_coboundary, show normCoboundary _ _ u₁.1 = 0 from congrArg Subtype.val hu₁, map_zero]; rfl
  have hw₂d : Mod2CapProduct.coboundary X (q₂ + r₂) w₂.1 = 0 := by
    change (normCoboundary X _ w₂).1 = 0; rw [← normCochainMap_coboundary, show normCoboundary _ _ u₂.1 = 0 from congrArg Subtype.val hu₂, map_zero]; rfl
  have hbd : (⟨cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X w₁.1 w₂.1),
      cochainCast_mem_norm X _ (normCup X w₁ w₂).2⟩ : NormCochain X _) ∈ NormRelCochain X A _ := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : (q₁ + r₁) + (q₂ + r₂) = N) (z : X _⦋N⦌), z ∈ A.obj (op ⦋N⦌) → cochainCast X hN (cochainCup X w₁.1 w₂.1) z = 0 by
      rintro _ rfl z hz; rw [cochainCast_refl]; exact cup_vanish_boundary (fun _ h => u₁.2 _ h) (fun _ h => u₂.2 _ h) z hz) _ _ σ hσ
  have hcoc : normRelCoboundary X A _ ⟨_, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change Mod2CapProduct.coboundary X _ (cochainCast X _ (cochainCup X w₁.1 w₂.1)) = 0
    rw [cochainCast_coboundary, coboundary_cochainCup, hw₁d, hw₂d, cochainCup_zero_l, cochainCup_zero_r, map_zero, add_zero, map_zero]
  refine ⟨hbd, hcoc, ?_⟩
  obtain ⟨hbdA, hcocA, hcross⟩ := cross_cup_rel_eq r₁ r₂ q₁ q₂ F c₁ c₂
  have hmid_bd : (⟨cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (cochainCup X a₁.1 w₂.1),
      cochainCast_mem_norm X _ (normCup X a₁ w₂).2⟩ : NormCochain X _) ∈ NormRelCochain X A _ := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : (q₁ + r₁) + (q₂ + r₂) = N) (z : X _⦋N⦌), z ∈ A.obj (op ⦋N⦌) → cochainCast X hN (cochainCup X a₁.1 w₂.1) z = 0 by
      rintro _ rfl z hz; rw [cochainCast_refl]
      exact cup_vanish_boundary (fun _ h => (relCrossCochain (SSet.boundary r₁) F c₁.1 (omegaCochain r₁)).2 _ h) (fun _ h => u₂.2 _ h) z hz) _ _ σ hσ
  have hmid_coc : normRelCoboundary X A _ ⟨_, hmid_bd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change Mod2CapProduct.coboundary X _ (cochainCast X _ (cochainCup X a₁.1 w₂.1)) = 0
    rw [cochainCast_coboundary, coboundary_cochainCup,
      show Mod2CapProduct.coboundary X (q₁ + r₁) a₁.1 = 0 from retCrossFront_d r₁ r₂ q₁ F c₁,
      hw₂d, cochainCup_zero_l, cochainCup_zero_r, map_zero, add_zero, map_zero]
  have hrf : cochainCup X (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₁ c₁.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₁ (zetaFront r₁ r₂).1) = a₁.1 := by
    change _ = Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (cochainCup _ _ _); rw [Mod2CapProduct.cochainMap_cochainCup]; congr 1
  have hrb : cochainCup X (Mod2CapProduct.cochainMap (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (Mod2CapProduct.cochainMap (fst Δ[r₁ + r₂] F) r₂ (zetaBack r₁ r₂).1) =
      Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) (relCrossCochain (SSet.boundary r₂) F c₂.1 (omegaCochain r₂)).1.1 := by
    change _ = Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) (cochainCup _ _ _); rw [Mod2CapProduct.cochainMap_cochainCup]; congr 1
  exact (cup_rel_replace_left u₁ u₂ c₁ hu₁ hu₂ heq₁ ⟨⟨_, hbd⟩, hcoc⟩ ⟨⟨_, hmid_bd⟩, hmid_coc⟩ rfl rfl).trans <|
    (cup_rel_replace_right u₂ c₁ c₂ hu₂ heq₂ ⟨⟨_, hmid_bd⟩, hmid_coc⟩ ⟨⟨_, hbdA⟩, hcocA⟩ rfl
      (congrArg (cochainCast X _) (congrArg₂ (fun x y => cochainCup X x y) hrf hrb))).trans hcross

lemma e1_mul_val_eq {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) {r₁ q₁ r₂ q₂ : ℕ}
    (α₁ : (serreDGA p).Z 1 r₁ (r₁ + q₁)) (α₂ : (serreDGA p).Z 1 r₂ (r₂ + q₂)) (b : B.nonDegenerate (r₁ + r₂))
    (hbd₁ : normCochainMap (mapProd (frontFace r₁ r₂) F) (q₁ + r₁) ⟨cochainCast (Δ[r₁ + r₂] ⊗ F) (Nat.add_comm r₁ q₁)
      (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₁ + q₁) α₁.1).1, cochainCast_mem_norm _ _ (normCochainMap _ _ _).2⟩ ∈
      NormRelCochain (Δ[r₁] ⊗ F) (prodSubcomplex (SSet.boundary r₁) F) (q₁ + r₁))
    (hbd₂ : normCochainMap (mapProd (backFace r₁ r₂) F) (q₂ + r₂) ⟨cochainCast (Δ[r₁ + r₂] ⊗ F) (Nat.add_comm r₂ q₂)
      (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₂ + q₂) α₂.1).1, cochainCast_mem_norm _ _ (normCochainMap _ _ _).2⟩ ∈
      NormRelCochain (Δ[r₂] ⊗ F) (prodSubcomplex (SSet.boundary r₂) F) (q₂ + r₂)) :
    let X := Δ[r₁ + r₂] ⊗ F; let η₁0 := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₁ + q₁) α₁.1
    let η₂0 := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₂ + q₂) α₂.1
    let η₁ : NormCochain X (q₁ + r₁) := ⟨cochainCast X (Nat.add_comm r₁ q₁) η₁0.1, cochainCast_mem_norm X _ η₁0.2⟩
    let η₂ : NormCochain X (q₂ + r₂) := ⟨cochainCast X (Nat.add_comm r₂ q₂) η₂0.1, cochainCast_mem_norm X _ η₂0.2⟩
    cochainCast X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
        (cochainCup X (normCochainMap (retFrontProd r₁ r₂ F) (q₁ + r₁) (normCochainMap (mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁)).1
          (normCochainMap (retBackProd r₁ r₂ F) (q₂ + r₂) (normCochainMap (mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂)).1) =
      cochainCast X (Nat.add_comm (r₁ + r₂) (q₁ + q₂))
        (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) ((r₁ + r₂) + (q₁ + q₂))
          ((serreDGA p).castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) ((serreDGA p).mul α₁.1 α₂.1)).1) := by
  intro X η₁0 η₂0 η₁ η₂
  have hη_cup : cochainCup X η₁.1 η₂.1 = cochainCup X (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F ≫ mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁.1)
      (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F ≫ mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂.1) :=
    cup_eq_ret_cup η₁.1 η₂.1
      (fun s hs => (show ∀ (N : ℕ) (hN : r₁ + q₁ = N) (w : X _⦋N⦌), (∀ k, (w.1 k).1 < r₁) → cochainCast X hN η₁0.1 w = 0 by
        rintro _ rfl w hw; rw [cochainCast_refl]; cases r₁ with
        | zero => exact absurd (hw 0) (Nat.not_lt_zero _)
        | succ r₁' =>
          let φ : ⦋r₁' + 1 + q₁⦌ ⟶ ⦋r₁'⦌ := SimplexCategory.mkHom ⟨fun k => ⟨(w.1 k).1, hw k⟩, fun _ _ h => SSet.stdSimplex.monotone_apply w.1 h⟩
          let ι : ⦋r₁'⦌ ⟶ ⦋r₁' + 1 + r₂⦌ := SimplexCategory.mkHom ⟨fun k => ⟨k.1, by omega⟩, fun _ _ h => h⟩
          exact α₁.2.1 _ ⟨r₁', Nat.lt_succ_self r₁', φ, B.map ι.op b.1, by
            have hw2 := ((T.triv b.1).inv.app (op ⦋r₁' + 1 + q₁⦌) w).2; rw [triv_inv_fst] at hw2
            have hfac : φ ≫ ι = SSet.stdSimplex.objEquiv.{0} w.1 := by ext k; rfl
            change p.app _ (((T.triv b.1).inv.app _ w).1.1) = _; rw [hw2, ← hfac, op_comp, B.map_comp]; rfl⟩) (q₁ + r₁) (Nat.add_comm r₁ q₁) s hs)
      (fun s hs => (show ∀ (N : ℕ) (hN : r₂ + q₂ = N) (w : X _⦋N⦌), (∀ k, r₁ < (w.1 k).1) → cochainCast X hN η₂0.1 w = 0 by
        rintro _ rfl w hw; rw [cochainCast_refl]; cases r₂ with
        | zero => have := (w.1 0).2; have := hw 0; omega
        | succ r₂' =>
          let φ : ⦋r₂' + 1 + q₂⦌ ⟶ ⦋r₂'⦌ := SimplexCategory.mkHom ⟨fun k => ⟨(w.1 k).1 - (r₁ + 1), by have := (w.1 k).2; omega⟩,
            fun x₁ x₂ h => by have hmon : (w.1 x₁).1 ≤ (w.1 x₂).1 := SSet.stdSimplex.monotone_apply w.1 h; change (w.1 x₁).1 - (r₁ + 1) ≤ (w.1 x₂).1 - (r₁ + 1); omega⟩
          let ι : ⦋r₂'⦌ ⟶ ⦋r₁ + (r₂' + 1)⦌ := SimplexCategory.mkHom ⟨fun k => ⟨r₁ + 1 + k.1, by omega⟩, fun _ _ h => by change r₁ + 1 + _ ≤ r₁ + 1 + _; omega⟩
          exact α₂.2.1 _ ⟨r₂', Nat.lt_succ_self r₂', φ, B.map ι.op b.1, by
            have hw2 := ((T.triv b.1).inv.app (op ⦋r₂' + 1 + q₂⦌) w).2; rw [triv_inv_fst] at hw2
            have hfac : φ ≫ ι = SSet.stdSimplex.objEquiv.{0} w.1 := by ext k; change r₁ + 1 + ((w.1 k).1 - (r₁ + 1)) = (w.1 k).1; have := hw k; omega
            change p.app _ (((T.triv b.1).inv.app _ w).1.1) = _; rw [hw2, ← hfac, op_comp, B.map_comp]; rfl⟩) (q₂ + r₂) (Nat.add_comm r₂ q₂) s hs)
      (fun s hs => hbd₁ s hs) (fun s hs => hbd₂ s hs)
  change cochainCast X _ (cochainCup X (Mod2CapProduct.cochainMap (retFrontProd r₁ r₂ F ≫ mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁.1)
    (Mod2CapProduct.cochainMap (retBackProd r₁ r₂ F ≫ mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂.1)) = _; rw [← hη_cup]
  exact (show ∀ (A1 A2 : ℕ) (e1 : (r₁ + q₁) + (r₂ + q₂) = A1) (e2 : A1 = A2) (e3 : (q₁ + r₁) + (q₂ + r₂) = A2),
      cochainCast X e3 (cochainCup X (cochainCast X (Nat.add_comm r₁ q₁) η₁0.1) (cochainCast X (Nat.add_comm r₂ q₂) η₂0.1)) =
        cochainCast X e2 (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) A1 ((serreDGA p).castA e1 ((serreDGA p).mul α₁.1 α₂.1)).1) by
    rintro _ _ rfl rfl e3; rw [cochainCast_cup, cochainCast_trans, cochainCast_refl, cochainCast_refl]
    exact (Mod2CapProduct.cochainMap_cochainCup ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) α₁.1.1 α₂.1.1).symm) _ _ (by omega) (Nat.add_comm _ _) (by omega)

/-- Multiplicativity of `e1FunEquiv` on the `E_1` page: the spectral sequence product matches the
Alexander–Whitney cup product on base simplices tensored with `normCohomologyCup F`. -/
theorem e1FunEquiv_mul {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q₁)] (hF₁ : Module.finrank (ZMod 2) (NormCohomology F q₁) ≤ 1)
    [Module.Finite (ZMod 2) (NormCohomology F q₂)] (hF₂ : Module.finrank (ZMod 2) (NormCohomology F q₂) ≤ 1)
    (x₁ : (serreDGA p).E 1 r₁ q₁) (x₂ : (serreDGA p).E 1 r₂ q₂) (b : B.nonDegenerate (r₁ + r₂)) :
    e1FunEquiv T (r₁ + r₂) (q₁ + q₂) ((serreDGA p).eMul 1 x₁ x₂) b =
      if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then
        if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then
          normCohomologyCup F (e1FunEquiv T r₁ q₁ x₁ ⟨_, h₁⟩) (e1FunEquiv T r₂ q₂ x₂ ⟨_, h₂⟩)
        else 0
      else 0 := by
  refine Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => ?_
  let v₁ := if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then e1FunEquiv T r₁ q₁ ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ⟨_, h₁⟩ else 0
  let v₂ := if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then e1FunEquiv T r₂ q₂ ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂) ⟨_, h₂⟩ else 0
  change e1FunEquiv T (r₁ + r₂) (q₁ + q₂) ((serreDGA p).eMul 1 ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂)) b = _
  let X := Δ[r₁ + r₂] ⊗ F; let η₁0 := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₁ + q₁) α₁.1
  let η₂0 := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₂ + q₂) α₂.1
  let η₁ : NormCochain X (q₁ + r₁) := ⟨cochainCast X (Nat.add_comm r₁ q₁) η₁0.1, cochainCast_mem_norm X _ η₁0.2⟩
  let η₂ : NormCochain X (q₂ + r₂) := ⟨cochainCast X (Nat.add_comm r₂ q₂) η₂0.1, cochainCast_mem_norm X _ η₂0.2⟩
  obtain ⟨hbd₁, hcoc₁, hrel₁⟩ := mapProd_rel_coh T hF₁ α₁ b.1 (frontFace r₁ r₂)
  obtain ⟨hbd₂, hcoc₂, hrel₂⟩ := mapProd_rel_coh T hF₂ α₂ b.1 (backFace r₁ r₂)
  obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep v₁; obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep v₂
  obtain ⟨hbdW, hcocW, hcup_eq⟩ := cup_rel_homotopy ⟨normCochainMap (mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁, hbd₁⟩
    ⟨normCochainMap (mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂, hbd₂⟩ c₁ c₂ hcoc₁ hcoc₂
    (hrel₁.trans (congrArg (crossOmegaEquiv r₁ q₁ F) hc₁.symm)) (hrel₂.trans (congrArg (crossOmegaEquiv r₂ q₂ F) hc₂.symm))
  have hmul_mk : (serreDGA p).eMul 1 ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂) =
      (serreDGA p).pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
        ⟨(serreDGA p).castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) ((serreDGA p).mul α₁.1 α₂.1),
          (serreDGA p).castA_mem_Z (by omega) ((serreDGA p).mul_mem_Z α₁.2 α₂.2)⟩ := by
    change (serreDGA p).pageCast 1 rfl (by omega) ((serreDGA p).pageMul 1 ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂)) = _
    rw [(serreDGA p).pageMul_mk, (serreDGA p).pageCast_mk]
  apply (crossOmegaEquiv (r₁ + r₂) (q₁ + q₂) F).injective
  have hlhs := (crossOmegaEquiv_e1FunEquiv T (r₁ + r₂) (q₁ + q₂) _ b).trans <|
    (congrArg (fun u => (trivRelCohomologyEquiv T b.1 _).symm (normRelCohomologyCast _ _ _ (e1PullbackEquiv p (r₁ + r₂) _ u b))) hmul_mk).trans <|
      trivRel_cast_pullback_mk T (Nat.add_comm (r₁ + r₂) (q₁ + q₂)) b _ ⟨⟨_, hbdW⟩, hcocW⟩ (e1_mul_val_eq T α₁ α₂ b hbd₁ hbd₂)
  refine hlhs.trans (hcup_eq.trans (congrArg (crossOmegaEquiv (r₁ + r₂) (q₁ + q₂) F) ?_))
  change normCohomologyCup F ⟦c₁⟧ ⟦c₂⟧ = _; rw [hc₁, hc₂]; dsimp only [v₁, v₂]
  by_cases h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ <;> by_cases h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ <;> simp [h₁, h₂]; rfl

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
