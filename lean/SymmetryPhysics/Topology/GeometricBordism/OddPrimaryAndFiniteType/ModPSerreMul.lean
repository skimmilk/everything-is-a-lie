/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPCupComm
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPSerreCore

/-!
# Multiplicative Structure on the `E_1` Page of the Mod-`p` Simplicial Serre Spectral Sequence

Proves that under `modPE1FunEquiv p T`, the spectral sequence product `(modPSerreDGA p pMap).eMul 1`
on `E_1^{r₁, q₁} × E_1^{r₂, q₂} → E_1^{r₁+r₂, q₁+q₂}` coincides with `(-1)^(r₁ * q₂)` times the
Alexander–Whitney cup product on base simplices tensored with `modPNormCohomologyCup p F`,
whenever `HasTrivialModPMonodromyAt p T q₁` and `HasTrivialModPMonodromyAt p T q₂`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (ModPNormRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module (ZMod p) (ModPNormRelCohomology p S A n) := Submodule.Quotient.module _

/-! ### 1. Cochain-Cast Helpers and Simplex Retractions -/

private lemma pCochainCast_coboundary (S : SSet.{0}) {m n : ℕ} (h : m = n) (α : ModPCochain p S m) :
    modPCoboundary p S n (modPCochainCast p S h α) = modPCochainCast p S (congrArg Nat.succ h) (modPCoboundary p S m α) := by subst h; simp only [modPCochainCast_refl]
private lemma pCochainCast_cup (S : SSet.{0}) {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (α : ModPCochain p S a₁) (β : ModPCochain p S b₁) :
    modPCochainCup p S (modPCochainCast p S ha α) (modPCochainCast p S hb β) = modPCochainCast p S (congrArg₂ (· + ·) ha hb) (modPCochainCup p S α β) := by subst ha; subst hb; simp only [modPCochainCast_refl]
private lemma pCochainCast_map {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {m n : ℕ} (h : m = n) (α : ModPCochain p S₂ m) :
    modPCochainMap p f n (modPCochainCast p S₂ h α) = modPCochainCast p S₁ h (modPCochainMap p f m α) := by subst h; simp only [modPCochainCast_refl]
private lemma pCochainCup_zero_l {p : ℕ} {S : SSet.{0}} {m n : ℕ} (β : ModPCochain p S n) : modPCochainCup p S (0 : ModPCochain p S m) β = 0 := by funext _; simp
private lemma pCochainCup_zero_r {p : ℕ} {S : SSet.{0}} {m n : ℕ} (α : ModPCochain p S m) : modPCochainCup p S α (0 : ModPCochain p S n) = 0 := by funext _; change _ * (0 : ZMod p) = 0; exact mul_zero _
private lemma pCoboundary_cup_zero_r {p : ℕ} {S : SSet.{0}} {m n : ℕ} (α : ModPCochain p S m) (β : ModPCochain p S n) (hβ : modPCoboundary p S n β = 0) :
    modPCoboundary p S (m + n) (modPCochainCup p S α β) = modPCochainCast p S (Nat.add_right_comm m 1 n) (modPCochainCup p S (modPCoboundary p S m α) β) := by
  rw [modPCoboundary_modPCochainCup, hβ, pCochainCup_zero_r, smul_zero, add_zero]
private lemma pCoboundary_cup_zero_l {p : ℕ} {S : SSet.{0}} {m n : ℕ} (α : ModPCochain p S m) (β : ModPCochain p S n) (hα : modPCoboundary p S m α = 0) :
    modPCoboundary p S (m + n) (modPCochainCup p S α β) = (-1 : ZMod p) ^ m • modPCochainCup p S α (modPCoboundary p S n β) := by
  rw [modPCoboundary_modPCochainCup, hα, pCochainCup_zero_l, map_zero, zero_add]
private lemma pCoboundary_cup_zero_lr {p : ℕ} {S : SSet.{0}} {m n : ℕ} (α : ModPCochain p S m) (β : ModPCochain p S n) (hα : modPCoboundary p S m α = 0) (hβ : modPCoboundary p S n β = 0) :
    modPCoboundary p S (m + n) (modPCochainCup p S α β) = 0 := by rw [pCoboundary_cup_zero_r α β hβ, hα, pCochainCup_zero_l, map_zero]
private lemma pCochainMap_cup {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {m n : ℕ} (α : ModPCochain p S₂ m) (β : ModPCochain p S₂ n) :
    modPCochainMap p f (m + n) (modPCochainCup p S₂ α β) = modPCochainCup p S₁ (modPCochainMap p f m α) (modPCochainMap p f n β) := by
  funext σ; change α (S₂.map (frontFace m n).op (f.app (op ⦋m + n⦌) σ)) * β (S₂.map (backFace m n).op (f.app (op ⦋m + n⦌) σ)) =
    α (f.app (op ⦋m⦌) (S₁.map (frontFace m n).op σ)) * β (f.app (op ⦋n⦌) (S₁.map (backFace m n).op σ))
  have hf : f.app (op ⦋m⦌) (S₁.map (frontFace m n).op σ) = S₂.map (frontFace m n).op (f.app (op ⦋m + n⦌) σ) := ConcreteCategory.congr_hom (f.naturality (frontFace m n).op) σ
  have hb : f.app (op ⦋n⦌) (S₁.map (backFace m n).op σ) = S₂.map (backFace m n).op (f.app (op ⦋m + n⦌) σ) := ConcreteCategory.congr_hom (f.naturality (backFace m n).op) σ
  rw [hf, hb]
private lemma pCochainCup4_reassoc (S : SSet.{0}) {a b c d N : ℕ} (h1 : (a + b) + (c + d) = N) (h2 : (a + (b + c)) + d = N)
    (α : ModPCochain p S a) (β : ModPCochain p S b) (γ : ModPCochain p S c) (δ : ModPCochain p S d) :
    modPCochainCast p S h1 (modPCochainCup p S (modPCochainCup p S α β) (modPCochainCup p S γ δ)) =
      modPCochainCast p S h2 (modPCochainCup p S (modPCochainCup p S α (modPCochainCup p S β γ)) δ) := by
  funext σ
  change (α (S.map (frontFace a b).op (S.map (frontFace (a + b) (c + d)).op (S.map (simplexCast h1).op σ))) *
      β (S.map (backFace a b).op (S.map (frontFace (a + b) (c + d)).op (S.map (simplexCast h1).op σ)))) *
    (γ (S.map (frontFace c d).op (S.map (backFace (a + b) (c + d)).op (S.map (simplexCast h1).op σ))) *
      δ (S.map (backFace c d).op (S.map (backFace (a + b) (c + d)).op (S.map (simplexCast h1).op σ)))) =
    (α (S.map (frontFace a (b + c)).op (S.map (frontFace (a + (b + c)) d).op (S.map (simplexCast h2).op σ))) *
      (β (S.map (frontFace b c).op (S.map (backFace a (b + c)).op (S.map (frontFace (a + (b + c)) d).op (S.map (simplexCast h2).op σ)))) *
        γ (S.map (backFace b c).op (S.map (backFace a (b + c)).op (S.map (frontFace (a + (b + c)) d).op (S.map (simplexCast h2).op σ)))))) *
      δ (S.map (backFace (a + (b + c)) d).op (S.map (simplexCast h2).op σ))
  simp only [← types_comp_apply (S.map _) (S.map _), ← S.map_comp, ← op_comp, mul_assoc]
  have hf1 : frontFace a b ≫ frontFace (a + b) (c + d) ≫ simplexCast h1 = frontFace a (b + c) ≫ frontFace (a + (b + c)) d ≫ simplexCast h2 := by ext k; rfl
  have hf2 : backFace a b ≫ frontFace (a + b) (c + d) ≫ simplexCast h1 = frontFace b c ≫ backFace a (b + c) ≫ frontFace (a + (b + c)) d ≫ simplexCast h2 := by ext k; rfl
  have hf3 : frontFace c d ≫ backFace (a + b) (c + d) ≫ simplexCast h1 = backFace b c ≫ backFace a (b + c) ≫ frontFace (a + (b + c)) d ≫ simplexCast h2 := by ext k; change a + b + k.1 = a + (b + k.1); omega
  have hf4 : backFace c d ≫ backFace (a + b) (c + d) ≫ simplexCast h1 = backFace (a + (b + c)) d ≫ simplexCast h2 := by ext k; change a + b + (c + k.1) = a + (b + c) + k.1; omega
  rw [hf1, hf2, hf3, hf4]

private def pRetFrontHom (r₁ r₂ : ℕ) : ⦋r₁ + r₂⦌ ⟶ ⦋r₁⦌ := SimplexCategory.mkHom ⟨fun k => ⟨min k.1 r₁, by omega⟩, fun _ _ hab => by change min _ r₁ ≤ min _ r₁; omega⟩
private def pRetBackHom (r₁ r₂ : ℕ) : ⦋r₁ + r₂⦌ ⟶ ⦋r₂⦌ := SimplexCategory.mkHom ⟨fun k => ⟨k.1 - r₁, by omega⟩, fun _ _ hab => by change _ - r₁ ≤ _ - r₁; omega⟩
private def pRetFront (r₁ r₂ : ℕ) : (Δ[r₁ + r₂] : SSet.{0}) ⟶ Δ[r₁] := SSet.stdSimplex.map (pRetFrontHom r₁ r₂)
private def pRetBack (r₁ r₂ : ℕ) : (Δ[r₁ + r₂] : SSet.{0}) ⟶ Δ[r₂] := SSet.stdSimplex.map (pRetBackHom r₁ r₂)
private def pRetFrontProd (r₁ r₂ : ℕ) (F : SSet.{0}) : Δ[r₁ + r₂] ⊗ F ⟶ Δ[r₁] ⊗ F := mapProd (pRetFrontHom r₁ r₂) F
private def pRetBackProd (r₁ r₂ : ℕ) (F : SSet.{0}) : Δ[r₁ + r₂] ⊗ F ⟶ Δ[r₂] ⊗ F := mapProd (pRetBackHom r₁ r₂) F
private def pZetaFront (p r₁ r₂ : ℕ) : ModPNormCochain p Δ[r₁ + r₂] r₁ := modPNormCochainMap p (pRetFront r₁ r₂) r₁ (modPOmegaCochain p r₁).1
private def pZetaBack (p r₁ r₂ : ℕ) : ModPNormCochain p Δ[r₁ + r₂] r₂ := modPNormCochainMap p (pRetBack r₁ r₂) r₂ (modPOmegaCochain p r₂).1

private lemma pNormCup_zetaFront_zetaBack (p r₁ r₂ : ℕ) :
    modPNormCup p Δ[r₁ + r₂] (pZetaFront p r₁ r₂) (pZetaBack p r₁ r₂) = (modPOmegaCochain p (r₁ + r₂)).1 := by
  apply Subtype.ext; funext σ
  change (if Δ[r₁].map (frontFace r₁ r₂).op ((pRetFront r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁⦌) then (1 : ZMod p) else 0) *
      (if Δ[r₂].map (backFace r₁ r₂).op ((pRetBack r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₂⦌) then (1 : ZMod p) else 0) =
    if σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁ + r₂⦌) then 1 else 0
  have hiff : (Δ[r₁].map (frontFace r₁ r₂).op ((pRetFront r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁⦌) ∧
      Δ[r₂].map (backFace r₁ r₂).op ((pRetBack r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₂⦌)) ↔
      σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁ + r₂⦌) := by
    constructor
    · rintro ⟨h1, h2⟩; refine SSet.stdSimplex.ext _ _ fun k => Fin.ext ?_; change (σ k).1 = k.1
      by_cases hk : k.1 < r₁
      · have h := congrArg Fin.val (congrArg (fun w => w ⟨k.1, by omega⟩) h1); change min (σ ⟨k.1, by omega⟩).1 r₁ = k.1 at h
        rw [show (⟨k.1, by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext rfl] at h; omega
      · by_cases hke : k.1 = r₁
        · have ha := congrArg Fin.val (congrArg (fun w => w ⟨r₁, by omega⟩) h1); have hb := congrArg Fin.val (congrArg (fun w => w ⟨0, by omega⟩) h2)
          change min (σ ⟨r₁, by omega⟩).1 r₁ = r₁ at ha; change (σ ⟨r₁ + 0, by omega⟩).1 - r₁ = 0 at hb
          rw [show (⟨r₁, by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext hke.symm] at ha; rw [show (⟨r₁ + 0, by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext (by simp [hke])] at hb; omega
        · have hb := congrArg Fin.val (congrArg (fun w => w ⟨k.1 - r₁, by omega⟩) h2); change (σ ⟨r₁ + (k.1 - r₁), by omega⟩).1 - r₁ = k.1 - r₁ at hb
          rw [show (⟨r₁ + (k.1 - r₁), by omega⟩ : Fin (r₁ + r₂ + 1)) = k from Fin.ext (by dsimp; omega)] at hb; omega
    · rintro rfl; exact ⟨SSet.stdSimplex.ext _ _ fun k => Fin.ext (by change min k.1 r₁ = k.1; omega),
        SSet.stdSimplex.ext _ _ fun k => Fin.ext (by change (r₁ + k.1) - r₁ = k.1; omega)⟩
  by_cases h : σ = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁ + r₂⦌)
  · rcases hiff.mpr h with ⟨h1, h2⟩; rw [if_pos h1, if_pos h2, if_pos h, mul_one]
  · rw [if_neg h]; by_cases h1 : Δ[r₁].map (frontFace r₁ r₂).op ((pRetFront r₁ r₂).app (op ⦋r₁ + r₂⦌) σ) = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r₁⦌)
    · rw [if_pos h1, if_neg (fun h2 => h (hiff.mp ⟨h1, h2⟩)), mul_zero]
    · rw [if_neg h1, zero_mul]

private def pRetFrontSub (r₁ r₂ : ℕ) (F : SSet.{0}) : (Δ[r₁ + r₂] ⊗ F).Subcomplex where
  obj q := { x | (pRetFront r₁ r₂).app q x.1 ∈ (SSet.boundary r₁).obj q }
  map f x hx := by
    have hnat : (pRetFront r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) = Δ[r₁].map f ((pRetFront r₁ r₂).app _ x.1) := ConcreteCategory.congr_hom ((pRetFront r₁ r₂).naturality f) x.1
    change (pRetFront r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) ∈ (SSet.boundary r₁).obj _; rw [hnat]; exact (SSet.boundary r₁).map f hx

private def pRetBackSub (r₁ r₂ : ℕ) (F : SSet.{0}) : (Δ[r₁ + r₂] ⊗ F).Subcomplex where
  obj q := { x | (pRetBack r₁ r₂).app q x.1 ∈ (SSet.boundary r₂).obj q }
  map f x hx := by
    have hnat : (pRetBack r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) = Δ[r₂].map f ((pRetBack r₁ r₂).app _ x.1) := ConcreteCategory.congr_hom ((pRetBack r₁ r₂).naturality f) x.1
    change (pRetBack r₁ r₂).app _ (Δ[r₁ + r₂].map f x.1) ∈ (SSet.boundary r₂).obj _; rw [hnat]; exact (SSet.boundary r₂).map f hx

private lemma pCup_vanish_boundary {p r₁ r₂ n₁ n₂ : ℕ} {F : SSet.{0}} {a : ModPCochain p (Δ[r₁ + r₂] ⊗ F) n₁} {b : ModPCochain p (Δ[r₁ + r₂] ⊗ F) n₂}
    (ha : ∀ σ ∈ (pRetFrontSub r₁ r₂ F).obj (op ⦋n₁⦌), a σ = 0) (hb : ∀ σ ∈ (pRetBackSub r₁ r₂ F).obj (op ⦋n₂⦌), b σ = 0)
    (σ : (Δ[r₁ + r₂] ⊗ F) _⦋n₁ + n₂⦌) (hσ : σ ∈ (modPProdSubcomplex (SSet.boundary (r₁ + r₂)) F).obj (op ⦋n₁ + n₂⦌)) :
    modPCochainCup p (Δ[r₁ + r₂] ⊗ F) a b σ = 0 := by
  change a _ * b _ = 0; rcases (SSet.mem_boundary_iff_notMem_range σ.1).mp hσ with ⟨j, hj⟩
  by_cases hjlt : j.1 < r₁
  · rw [ha _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨j.1, by omega⟩, fun ⟨t, ht⟩ => hj ⟨(frontFace n₁ n₂).toOrderHom t, Fin.ext <| by have h := congrArg Fin.val ht; change min (σ.1 ((frontFace n₁ n₂).toOrderHom t)).1 r₁ = j.1 at h; omega⟩⟩), zero_mul]
  · by_cases hjgt : r₁ < j.1
    · rw [hb _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨j.1 - r₁, by omega⟩, fun ⟨t, ht⟩ => hj ⟨(backFace n₁ n₂).toOrderHom t, Fin.ext <| by have h := congrArg Fin.val ht; change (σ.1 ((backFace n₁ n₂).toOrderHom t)).1 - r₁ = j.1 - r₁ at h; omega⟩⟩), mul_zero]
    · have hne : (σ.1 ⟨n₁, by omega⟩).1 ≠ r₁ := fun heq => hj ⟨⟨n₁, by omega⟩, Fin.ext (by omega)⟩
      by_cases hv : (σ.1 ⟨n₁, by omega⟩).1 < r₁
      · rw [ha _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨r₁, by omega⟩, fun ⟨t, ht⟩ => by
          have h := congrArg Fin.val ht; change min (σ.1 ((frontFace n₁ n₂).toOrderHom t)).1 r₁ = r₁ at h
          have hmon : (σ.1 ((frontFace n₁ n₂).toOrderHom t)).1 ≤ (σ.1 ⟨n₁, by omega⟩).1 := SSet.stdSimplex.monotone_apply σ.1 (show ((frontFace n₁ n₂).toOrderHom t).1 ≤ n₁ by change t.1 ≤ n₁; omega)
          omega⟩), zero_mul]
      · rw [hb _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨0, by omega⟩, fun ⟨t, ht⟩ => by
          have h := congrArg Fin.val ht; change (σ.1 ((backFace n₁ n₂).toOrderHom t)).1 - r₁ = 0 at h
          have hmon : (σ.1 ⟨n₁, by omega⟩).1 ≤ (σ.1 ((backFace n₁ n₂).toOrderHom t)).1 := SSet.stdSimplex.monotone_apply σ.1 (show n₁ ≤ ((backFace n₁ n₂).toOrderHom t).1 by change n₁ ≤ n₁ + t.1; omega)
          omega⟩), mul_zero]

private lemma pCup_eq_ret_cup {p r₁ r₂ n₁ n₂ : ℕ} {F : SSet.{0}} (η₁ : ModPCochain p (Δ[r₁ + r₂] ⊗ F) n₁) (η₂ : ModPCochain p (Δ[r₁ + r₂] ⊗ F) n₂)
    (hη₁ : ∀ s : (Δ[r₁ + r₂] ⊗ F) _⦋n₁⦌, (∀ k, (s.1 k).1 < r₁) → η₁ s = 0) (hη₂ : ∀ s : (Δ[r₁ + r₂] ⊗ F) _⦋n₂⦌, (∀ k, r₁ < (s.1 k).1) → η₂ s = 0)
    (hbd₁ : ∀ s : (Δ[r₁] ⊗ F) _⦋n₁⦌, s.1 ∈ (SSet.boundary r₁).obj (op ⦋n₁⦌) → η₁ ((mapProd (frontFace r₁ r₂) F).app (op ⦋n₁⦌) s) = 0)
    (hbd₂ : ∀ s : (Δ[r₂] ⊗ F) _⦋n₂⦌, s.1 ∈ (SSet.boundary r₂).obj (op ⦋n₂⦌) → η₂ ((mapProd (backFace r₁ r₂) F).app (op ⦋n₂⦌) s) = 0) :
    modPCochainCup p (Δ[r₁ + r₂] ⊗ F) η₁ η₂ = modPCochainCup p (Δ[r₁ + r₂] ⊗ F) (modPCochainMap p (pRetFrontProd r₁ r₂ F ≫ mapProd (frontFace r₁ r₂) F) n₁ η₁)
        (modPCochainMap p (pRetBackProd r₁ r₂ F ≫ mapProd (backFace r₁ r₂) F) n₂ η₂) := by
  funext σ; change η₁ _ * η₂ _ = η₁ ((mapProd (frontFace r₁ r₂) F).app (op ⦋n₁⦌) ((pRetFrontProd r₁ r₂ F).app (op ⦋n₁⦌) _)) * η₂ ((mapProd (backFace r₁ r₂) F).app (op ⦋n₂⦌) ((pRetBackProd r₁ r₂ F).app (op ⦋n₂⦌) _))
  by_cases hlt : (σ.1 ⟨n₁, by omega⟩).1 < r₁
  · have h1 : ∀ k : Fin (n₁ + 1), (((Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ).1 k).1 < r₁ := fun k => lt_of_le_of_lt (SSet.stdSimplex.monotone_apply σ.1 (show ((frontFace n₁ n₂).toOrderHom k).1 ≤ n₁ by change k.1 ≤ n₁; omega)) hlt
    rw [hη₁ _ h1, zero_mul, hbd₁ _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨r₁, by omega⟩, fun ⟨k, hk⟩ => by have h := congrArg Fin.val hk; change min (((Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ).1 k).1 r₁ = r₁ at h; have := h1 k; omega⟩), zero_mul]
  · by_cases hgt : r₁ < (σ.1 ⟨n₁, by omega⟩).1
    · have h2 : ∀ k : Fin (n₂ + 1), r₁ < (((Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ).1 k).1 := fun k => lt_of_lt_of_le hgt (SSet.stdSimplex.monotone_apply σ.1 (show n₁ ≤ ((backFace n₁ n₂).toOrderHom k).1 by change n₁ ≤ n₁ + k.1; omega))
      rw [hη₂ _ h2, mul_zero, hbd₂ _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨⟨0, by omega⟩, fun ⟨k, hk⟩ => by have h := congrArg Fin.val hk; change (((Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ).1 k).1 - r₁ = 0 at h; have := h2 k; omega⟩), mul_zero]
    · have heq : (σ.1 ⟨n₁, by omega⟩).1 = r₁ := by omega
      have hL : (mapProd (frontFace r₁ r₂) F).app (op ⦋n₁⦌) ((pRetFrontProd r₁ r₂ F).app (op ⦋n₁⦌) ((Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ)) = (Δ[r₁ + r₂] ⊗ F).map (frontFace n₁ n₂).op σ :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun k => Fin.ext <| by change min (σ.1 ((frontFace n₁ n₂).toOrderHom k)).1 r₁ = (σ.1 ((frontFace n₁ n₂).toOrderHom k)).1; have hmon : (σ.1 ((frontFace n₁ n₂).toOrderHom k)).1 ≤ (σ.1 ⟨n₁, by omega⟩).1 := SSet.stdSimplex.monotone_apply σ.1 (show ((frontFace n₁ n₂).toOrderHom k).1 ≤ n₁ by change k.1 ≤ n₁; omega); omega) rfl
      have hR : (mapProd (backFace r₁ r₂) F).app (op ⦋n₂⦌) ((pRetBackProd r₁ r₂ F).app (op ⦋n₂⦌) ((Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ)) = (Δ[r₁ + r₂] ⊗ F).map (backFace n₁ n₂).op σ :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun k => Fin.ext <| by change r₁ + ((σ.1 ((backFace n₁ n₂).toOrderHom k)).1 - r₁) = (σ.1 ((backFace n₁ n₂).toOrderHom k)).1; have hmon : (σ.1 ⟨n₁, by omega⟩).1 ≤ (σ.1 ((backFace n₁ n₂).toOrderHom k)).1 := SSet.stdSimplex.monotone_apply σ.1 (show n₁ ≤ ((backFace n₁ n₂).toOrderHom k).1 by change n₁ ≤ n₁ + k.1; omega); omega) rfl
      rw [hL, hR]

private lemma pRel_coboundary_of_raw {p : ℕ} {S : SSet.{0}} {A : S.Subcomplex} {n M : ℕ} (hM : M + 1 = n) (cL cR : modPNormRelCocycles p S A n)
    (μRaw : ModPCochain p S M) (hvan : ∀ σ ∈ A.obj (op ⦋M⦌), μRaw σ = 0) (hd : modPCoboundary p S M μRaw = modPCochainCast p S hM.symm (cL.1.1.1 - cR.1.1.1)) :
    modPNormRelCohomologyMk p S A n cL = modPNormRelCohomologyMk p S A n cR := by
  subst hM; rw [modPCochainCast_refl] at hd
  refine (Submodule.Quotient.eq _).mpr ⟨⟨modPNormRetract p S M μRaw, modPNormRetract_mem_rel p S A M hvan⟩, Subtype.ext <| Subtype.ext <| Subtype.ext ?_⟩
  change (modPNormCoboundary p S M (modPNormRetract p S M μRaw)).1 = cL.1.1.1 - cR.1.1.1
  rw [show (modPNormCoboundary p S M (modPNormRetract p S M μRaw)).1 = (modPNormRetract p S (M + 1) (modPCoboundary p S M μRaw)).1 from congrArg Subtype.val (modPNormRetract_coboundary p S M μRaw).symm, hd]
  exact congrArg Subtype.val (modPNormRetract_of_norm p S (M + 1) ⟨_, (ModPNormCochain p S (M + 1)).sub_mem cL.1.1.2 cR.1.1.2⟩)

private lemma pZetaFront_d (p r₁ r₂ : ℕ) (F : SSet.{0}) : modPCoboundary p (Δ[r₁ + r₂] ⊗ F) r₁ (modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1) = 0 := by
  change (modPNormCoboundary p _ r₁ (modPNormCochainMap p (fst Δ[r₁ + r₂] F) r₁ (modPNormCochainMap p (pRetFront r₁ r₂) r₁ (modPOmegaCochain p r₁).1))).1 = 0
  rw [← modPNormCochainMap_coboundary, ← modPNormCochainMap_coboundary, show modPNormCoboundary p Δ[r₁] r₁ (modPOmegaCochain p r₁).1 = 0 from congrArg Subtype.val (modPOmegaCochain_cocycle p r₁), map_zero, map_zero]; rfl
private lemma pZetaBack_d (p r₁ r₂ : ℕ) (F : SSet.{0}) : modPCoboundary p (Δ[r₁ + r₂] ⊗ F) r₂ (modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1) = 0 := by
  change (modPNormCoboundary p _ r₂ (modPNormCochainMap p (fst Δ[r₁ + r₂] F) r₂ (modPNormCochainMap p (pRetBack r₁ r₂) r₂ (modPOmegaCochain p r₂).1))).1 = 0
  rw [← modPNormCochainMap_coboundary, ← modPNormCochainMap_coboundary, show modPNormCoboundary p Δ[r₂] r₂ (modPOmegaCochain p r₂).1 = 0 from congrArg Subtype.val (modPOmegaCochain_cocycle p r₂), map_zero, map_zero]; rfl

private lemma pCross_cup_alg {p q₁ r₁' q₂' r₂ : ℕ} {S : SSet.{0}} (f₁ : ModPCochain p S q₁) (z₁ : ModPCochain p S (r₁' + 1))
    (f₂ : ModPCochain p S (q₂' + 1)) (z₂ : ModPCochain p S r₂) (hf₁d : modPCoboundary p S q₁ f₁ = 0)
    (hz₁d : modPCoboundary p S (r₁' + 1) z₁ = 0) (hf₂d : modPCoboundary p S (q₂' + 1) f₂ = 0) (hz₂d : modPCoboundary p S r₂ z₂ = 0) :
    let sgn : ZMod p := (-1 : ZMod p) ^ (q₁ + (r₁' + 1) * (q₂' + 1) + (q₂' + 1) + 1)
    modPCoboundary p S ((q₁ + (r₁' + q₂' + 1)) + r₂) (sgn • modPCochainCup p S (modPCochainCup p S f₁ (modPCochainCup1 p S z₁ f₂)) z₂) =
      modPCochainCast p S (by omega : (q₁ + (q₂' + 1)) + ((r₁' + 1) + r₂) = (q₁ + (r₁' + q₂' + 1)) + r₂ + 1)
        (modPCochainCast p S (by omega : (q₁ + ((r₁' + 1) + (q₂' + 1))) + r₂ = (q₁ + (q₂' + 1)) + ((r₁' + 1) + r₂))
          (modPCochainCup p S (modPCochainCup p S f₁ (modPCochainCup p S z₁ f₂)) z₂) - (-1 : ZMod p) ^ ((r₁' + 1) * (q₂' + 1)) •
          modPCochainCast p S (by omega : (q₁ + ((q₂' + 1) + (r₁' + 1))) + r₂ = (q₁ + (q₂' + 1)) + ((r₁' + 1) + r₂))
            (modPCochainCup p S (modPCochainCup p S f₁ (modPCochainCup p S f₂ z₁)) z₂)) := by
  intro sgn; have hd_hcup := modPCoboundary_cup1_of_cocycles p S hz₁d hf₂d
  rw [map_smul, pCoboundary_cup_zero_r (modPCochainCup p S f₁ (modPCochainCup1 p S z₁ f₂)) z₂ hz₂d, pCoboundary_cup_zero_l f₁ (modPCochainCup1 p S z₁ f₂) hf₁d, hd_hcup]
  have h1a := pCochainCast_cup p S (rfl : q₁ = q₁) (by omega : (q₂' + 1) + (r₁' + 1) = r₁' + q₂' + 2) f₁ (modPCochainCup p S f₂ z₁); rw [modPCochainCast_refl] at h1a
  have h1b := pCochainCast_cup p S (rfl : q₁ = q₁) (by omega : (r₁' + 1) + (q₂' + 1) = r₁' + q₂' + 2) f₁ (modPCochainCup p S z₁ f₂); rw [modPCochainCast_refl] at h1b
  have h2a := pCochainCast_cup p S (by omega : q₁ + ((q₂' + 1) + (r₁' + 1)) = q₁ + (r₁' + q₂' + 2)) (rfl : r₂ = r₂) (modPCochainCup p S f₁ (modPCochainCup p S f₂ z₁)) z₂; rw [modPCochainCast_refl] at h2a
  have h2b := pCochainCast_cup p S (by omega : q₁ + ((r₁' + 1) + (q₂' + 1)) = q₁ + (r₁' + q₂' + 2)) (rfl : r₂ = r₂) (modPCochainCup p S f₁ (modPCochainCup p S z₁ f₂)) z₂; rw [modPCochainCast_refl] at h2b
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1a, h1b, h2a, h2b, modPCochainCast_trans, smul_sub, smul_smul]
  have hsq : ∀ k : ℕ, (-1 : ZMod p) ^ (2 * k) = 1 := fun k => by rw [pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
  have hc1 : sgn * ((-1 : ZMod p) ^ q₁ * (-1 : ZMod p) ^ ((r₁' + 1) * (q₂' + 1) + q₂' + 1)) = -1 := by
    dsimp only [sgn]; rw [← pow_add, ← pow_add, show q₁ + (r₁' + 1) * (q₂' + 1) + (q₂' + 1) + 1 + (q₁ + ((r₁' + 1) * (q₂' + 1) + q₂' + 1)) = 1 + 2 * (q₁ + (r₁' + 1) * (q₂' + 1) + q₂' + 1) by ring, pow_add, hsq]; ring
  have hc2 : sgn * ((-1 : ZMod p) ^ q₁ * (-1 : ZMod p) ^ (q₂' + 1)) = -((-1 : ZMod p) ^ ((r₁' + 1) * (q₂' + 1))) := by
    dsimp only [sgn]; rw [← pow_add, ← pow_add, show q₁ + (r₁' + 1) * (q₂' + 1) + (q₂' + 1) + 1 + (q₁ + (q₂' + 1)) = ((r₁' + 1) * (q₂' + 1) + 1) + 2 * (q₁ + q₂' + 1) by ring, pow_add, hsq, pow_succ]; ring
  rw [hc2, hc1]; funext σ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma pCross_cup_rel_comm (p r₁ r₂ q₁ q₂ : ℕ) (F : SSet.{0}) (c₁ : modPNormCocycles p F q₁) (c₂ : modPNormCocycles p F q₂)
    (cL cR : modPNormRelCocycles p (Δ[r₁ + r₂] ⊗ F) (modPProdSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = modPCochainCast p (Δ[r₁ + r₂] ⊗ F) (by omega : (q₁ + (r₁ + q₂)) + r₂ = (q₁ + q₂) + (r₁ + r₂))
      (modPCochainCup p _ (modPCochainCup p _ (modPCochainMap p (snd Δ[r₁ + r₂] F) q₁ c₁.1.1)
        (modPCochainCup p _ (modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1) (modPCochainMap p (snd Δ[r₁ + r₂] F) q₂ c₂.1.1)))
        (modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1)))
    (hcR : cR.1.1.1 = modPCochainCast p (Δ[r₁ + r₂] ⊗ F) (by omega : (q₁ + (q₂ + r₁)) + r₂ = (q₁ + q₂) + (r₁ + r₂))
      (modPCochainCup p _ (modPCochainCup p _ (modPCochainMap p (snd Δ[r₁ + r₂] F) q₁ c₁.1.1)
        (modPCochainCup p _ (modPCochainMap p (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1)))
        (modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1))) :
    modPNormRelCohomologyMk p _ _ _ cL = (-1 : ZMod p) ^ (r₁ * q₂) • modPNormRelCohomologyMk p _ _ _ cR := by
  let X := Δ[r₁ + r₂] ⊗ F
  let f₁ := modPCochainMap p (snd Δ[r₁ + r₂] F) q₁ c₁.1.1; let f₂ := modPCochainMap p (snd Δ[r₁ + r₂] F) q₂ c₂.1.1
  let z₁ := modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1; let z₂ := modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1
  have hz₁_van : ∀ σ ∈ (pRetFrontSub r₁ r₂ F).obj (op ⦋r₁⦌), z₁ σ = 0 := fun σ hσ => (modPOmegaCochain p r₁).2 _ hσ
  have hz₂_van : ∀ σ ∈ (pRetBackSub r₁ r₂ F).obj (op ⦋r₂⦌), z₂ σ = 0 := fun σ hσ => (modPOmegaCochain p r₂).2 _ hσ
  have hf₁d : modPCoboundary p X q₁ f₁ = 0 := by rw [← modPCochainMap_coboundary, show modPCoboundary p F q₁ c₁.1.1 = 0 from congrArg Subtype.val c₁.2, map_zero]
  have hf₂d : modPCoboundary p X q₂ f₂ = 0 := by rw [← modPCochainMap_coboundary, show modPCoboundary p F q₂ c₂.1.1 = 0 from congrArg Subtype.val c₂.2, map_zero]
  rw [← map_smul]; cases r₁ with
  | zero =>
    congr 1; refine Subtype.ext <| Subtype.ext <| Subtype.ext ?_
    change cL.1.1.1 = (-1 : ZMod p) ^ (0 * q₂) • cR.1.1.1; rw [Nat.zero_mul, pow_zero, one_smul, hcL, hcR]
    have hswap : modPCochainCup p X z₁ f₂ = modPCochainCast p X (Nat.add_comm q₂ 0) (modPCochainCup p X f₂ z₁) := by
      funext σ
      have hv : z₁ (X.map (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).op σ) =
          z₁ (X.map (SimplexCategory.mkHom ⟨fun _ => Fin.last (0 + q₂), fun _ _ _ => le_rfl⟩).op σ) :=
        modPCocycle_zero_eq_verts p X (pZetaFront_d p 0 r₂ F) σ 0 (Fin.last (0 + q₂)) (Fin.zero_le _)
      change z₁ (X.map (frontFace 0 q₂).op σ) * f₂ (X.map (backFace 0 q₂).op σ) =
        f₂ (X.map (frontFace q₂ 0).op (X.map (simplexCast (Nat.add_comm q₂ 0)).op σ)) * z₁ (X.map (backFace q₂ 0).op (X.map (simplexCast (Nat.add_comm q₂ 0)).op σ))
      have hf1 : frontFace 0 q₂ = SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; rfl
      have hb2 : backFace q₂ 0 ≫ simplexCast (Nat.add_comm q₂ 0) = SimplexCategory.mkHom ⟨fun _ => Fin.last (0 + q₂), fun _ _ _ => le_rfl⟩ := by
        ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; change q₂ + 0 = 0 + q₂; omega
      have hmid : frontFace q₂ 0 ≫ simplexCast (Nat.add_comm q₂ 0) = backFace 0 q₂ := by ext i; change i.1 = 0 + i.1; omega
      rw [hf1, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp, hmid, hb2, hv, mul_comm]
    change modPCochainCast p X _ (modPCochainCup p X (modPCochainCup p X f₁ (modPCochainCup p X z₁ f₂)) z₂) = _
    rw [hswap]; have h1 := pCochainCast_cup p X (rfl : q₁ = q₁) (Nat.add_comm q₂ 0) f₁ (modPCochainCup p X f₂ z₁); rw [modPCochainCast_refl] at h1
    have h2 := pCochainCast_cup p X (by omega : q₁ + (q₂ + 0) = q₁ + (0 + q₂)) (rfl : r₂ = r₂) (modPCochainCup p X f₁ (modPCochainCup p X f₂ z₁)) z₂; rw [modPCochainCast_refl] at h2
    rw [h1, h2, modPCochainCast_trans]
  | succ r₁' =>
    cases q₂ with
    | zero =>
      congr 1; refine Subtype.ext <| Subtype.ext <| Subtype.ext ?_
      change cL.1.1.1 = (-1 : ZMod p) ^ ((r₁' + 1) * 0) • cR.1.1.1; rw [Nat.mul_zero, pow_zero, one_smul, hcL, hcR]
      have hswap : modPCochainCup p X z₁ f₂ = modPCochainCast p X (Nat.add_comm 0 (r₁' + 1)) (modPCochainCup p X f₂ z₁) := by
        funext σ; have hv := modPCocycle_zero_eq_verts p X hf₂d σ 0 (Fin.last (r₁' + 1)) (Fin.zero_le _)
        change z₁ (X.map (frontFace (r₁' + 1) 0).op σ) * f₂ (X.map (backFace (r₁' + 1) 0).op σ) =
          f₂ (X.map (frontFace 0 (r₁' + 1)).op (X.map (simplexCast (Nat.add_comm 0 (r₁' + 1))).op σ)) * z₁ (X.map (backFace 0 (r₁' + 1)).op (X.map (simplexCast (Nat.add_comm 0 (r₁' + 1))).op σ))
        have hb1 : backFace (r₁' + 1) 0 = SimplexCategory.mkHom ⟨fun _ => Fin.last (r₁' + 1), fun _ _ _ => le_rfl⟩ := by
          ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; change (r₁' + 1) + 0 = r₁' + 1; omega
        have hf2 : frontFace 0 (r₁' + 1) ≫ simplexCast (Nat.add_comm 0 (r₁' + 1)) = SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
          ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; rfl
        have hmid : backFace 0 (r₁' + 1) ≫ simplexCast (Nat.add_comm 0 (r₁' + 1)) = frontFace (r₁' + 1) 0 := by ext i; change 0 + i.1 = i.1; omega
        rw [hb1, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp, hmid, hf2, hv, mul_comm]
      change modPCochainCast p X _ (modPCochainCup p X (modPCochainCup p X f₁ (modPCochainCup p X z₁ f₂)) z₂) = _
      rw [hswap]; have h1 := pCochainCast_cup p X (rfl : q₁ = q₁) (Nat.add_comm 0 (r₁' + 1)) f₁ (modPCochainCup p X f₂ z₁); rw [modPCochainCast_refl] at h1
      have h2 := pCochainCast_cup p X (by omega : q₁ + (0 + (r₁' + 1)) = q₁ + ((r₁' + 1) + 0)) (rfl : r₂ = r₂) (modPCochainCup p X f₁ (modPCochainCup p X f₂ z₁)) z₂; rw [modPCochainCast_refl] at h2
      rw [h1, h2, modPCochainCast_trans]
    | succ q₂' =>
      refine pRel_coboundary_of_raw (by omega : (q₁ + (r₁' + q₂' + 1)) + r₂ + 1 = (q₁ + (q₂' + 1)) + ((r₁' + 1) + r₂)) cL _
        ((-1 : ZMod p) ^ (q₁ + (r₁' + 1) * (q₂' + 1) + (q₂' + 1) + 1) • modPCochainCup p X (modPCochainCup p X f₁ (modPCochainCup1 p X z₁ f₂)) z₂)
        (fun σ hσ => by rw [Pi.smul_apply, pCup_vanish_boundary (fun τ hτ => by
          change f₁ _ * modPCochainCup1 p X z₁ f₂ _ = 0
          rw [modPCochainCup1_mem_rel_left p X (pRetFrontSub (r₁' + 1) r₂ F) hz₁_van f₂ ((pRetFrontSub (r₁' + 1) r₂ F).map (backFace q₁ (r₁' + q₂' + 1)).op hτ), mul_zero]) hz₂_van σ hσ, smul_zero]) ?_
      have hsub : cL.1.1.1 - ((-1 : ZMod p) ^ ((r₁' + 1) * (q₂' + 1)) • cR).1.1.1 = cL.1.1.1 - (-1 : ZMod p) ^ ((r₁' + 1) * (q₂' + 1)) • cR.1.1.1 := rfl
      rw [hsub, hcL, hcR]; exact pCross_cup_alg f₁ z₁ f₂ z₂ hf₁d (pZetaFront_d p (r₁' + 1) r₂ F) hf₂d (pZetaBack_d p (r₁' + 1) r₂ F)

private lemma pCross_cup_rel_eq (p r₁ r₂ q₁ q₂ : ℕ) (F : SSet.{0}) (c₁ : modPNormCocycles p F q₁) (c₂ : modPNormCocycles p F q₂) :
    let X := Δ[r₁ + r₂] ⊗ F; let A := modPProdSubcomplex (SSet.boundary (r₁ + r₂)) F
    let a₁ : ModPCochain p X (q₁ + r₁) := modPCochainCup p X (modPCochainMap p (snd Δ[r₁ + r₂] F) q₁ c₁.1.1) (modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1)
    let a₂ : ModPCochain p X (q₂ + r₂) := modPCochainCup p X (modPCochainMap p (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1)
    ∃ (hbd : (⟨modPCochainCast p X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (modPCochainCup p X a₁ a₂),
        modPCochainCast_mem_norm p X _ (modPNormCup p X (modPNormCup p X (modPNormCochainMap p (snd _ F) q₁ c₁.1) (modPNormCochainMap p (fst _ F) r₁ (pZetaFront p r₁ r₂)))
          (modPNormCup p X (modPNormCochainMap p (snd _ F) q₂ c₂.1) (modPNormCochainMap p (fst _ F) r₂ (pZetaBack p r₁ r₂)))).2⟩ : ModPNormCochain p X _) ∈ ModPNormRelCochain p X A _)
      (hcoc : modPNormRelCoboundary p X A _ ⟨_, hbd⟩ = 0),
      modPNormRelCohomologyMk p X A _ ⟨⟨_, hbd⟩, hcoc⟩ =
        (-1 : ZMod p) ^ (r₁ * q₂) • modPCrossOmegaEquiv p (r₁ + r₂) (q₁ + q₂) F (modPNormCohomologyCup p F (modPNormCohomologyMk p F q₁ c₁) (modPNormCohomologyMk p F q₂ c₂)) := by
  intro X A a₁ a₂
  let f₁ := modPCochainMap p (snd Δ[r₁ + r₂] F) q₁ c₁.1.1; let f₂ := modPCochainMap p (snd Δ[r₁ + r₂] F) q₂ c₂.1.1
  let z₁ := modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1; let z₂ := modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1
  have ha₁_van : ∀ σ ∈ (pRetFrontSub r₁ r₂ F).obj (op ⦋q₁ + r₁⦌), a₁ σ = 0 := fun σ hσ =>
    mul_eq_zero_of_right _ ((modPOmegaCochain p r₁).2 _ ((pRetFrontSub r₁ r₂ F).map (backFace q₁ r₁).op hσ))
  have ha₂_van : ∀ σ ∈ (pRetBackSub r₁ r₂ F).obj (op ⦋q₂ + r₂⦌), a₂ σ = 0 := fun σ hσ =>
    mul_eq_zero_of_right _ ((modPOmegaCochain p r₂).2 _ ((pRetBackSub r₁ r₂ F).map (backFace q₂ r₂).op hσ))
  have hf₁d : modPCoboundary p X q₁ f₁ = 0 := by rw [← modPCochainMap_coboundary, show modPCoboundary p F q₁ c₁.1.1 = 0 from congrArg Subtype.val c₁.2, map_zero]
  have hf₂d : modPCoboundary p X q₂ f₂ = 0 := by rw [← modPCochainMap_coboundary, show modPCoboundary p F q₂ c₂.1.1 = 0 from congrArg Subtype.val c₂.2, map_zero]
  have hz₁d : modPCoboundary p X r₁ z₁ = 0 := pZetaFront_d p r₁ r₂ F
  have hz₂d : modPCoboundary p X r₂ z₂ = 0 := pZetaBack_d p r₁ r₂ F
  have ha₁d : modPCoboundary p X (q₁ + r₁) a₁ = 0 := pCoboundary_cup_zero_lr f₁ z₁ hf₁d hz₁d
  have ha₂d : modPCoboundary p X (q₂ + r₂) a₂ = 0 := pCoboundary_cup_zero_lr f₂ z₂ hf₂d hz₂d
  have hbd : (⟨modPCochainCast p X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (modPCochainCup p X a₁ a₂),
      modPCochainCast_mem_norm p X _ (modPNormCup p X (modPNormCup p X (modPNormCochainMap p (snd _ F) q₁ c₁.1) (modPNormCochainMap p (fst _ F) r₁ (pZetaFront p r₁ r₂)))
        (modPNormCup p X (modPNormCochainMap p (snd _ F) q₂ c₂.1) (modPNormCochainMap p (fst _ F) r₂ (pZetaBack p r₁ r₂)))).2⟩ : ModPNormCochain p X _) ∈ ModPNormRelCochain p X A _ := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : (q₁ + r₁) + (q₂ + r₂) = N) (w : X _⦋N⦌), w ∈ A.obj (op ⦋N⦌) → modPCochainCast p X hN (modPCochainCup p X a₁ a₂) w = 0 by
      rintro _ rfl w hw; rw [modPCochainCast_refl]; exact pCup_vanish_boundary ha₁_van ha₂_van w hw) _ _ σ hσ
  have hcoc : modPNormRelCoboundary p X A _ ⟨_, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change modPCoboundary p X _ (modPCochainCast p X _ (modPCochainCup p X a₁ a₂)) = 0
    rw [pCochainCast_coboundary, pCoboundary_cup_zero_lr a₁ a₂ ha₁d ha₂d, map_zero]
  refine ⟨hbd, hcoc, ?_⟩; rw [modPNormCohomologyCup_mk]
  refine pCross_cup_rel_comm p r₁ r₂ q₁ q₂ F c₁ c₂ ⟨⟨_, hbd⟩, hcoc⟩ _ (pCochainCup4_reassoc p X _ _ f₁ z₁ f₂ z₂) ?_
  have hω : modPCochainMap p (fst Δ[r₁ + r₂] F) (r₁ + r₂) (modPOmegaCochain p (r₁ + r₂)).1.1 = modPCochainCup p X z₁ z₂ := by
    rw [← congrArg Subtype.val (pNormCup_zetaFront_zetaBack p r₁ r₂)]; exact pCochainMap_cup p (fst Δ[r₁ + r₂] F) _ _
  change modPCochainCup p X (modPCochainMap p (snd Δ[r₁ + r₂] F) (q₁ + q₂) (modPCochainCup p F c₁.1.1 c₂.1.1))
    (modPCochainMap p (fst Δ[r₁ + r₂] F) (r₁ + r₂) (modPOmegaCochain p (r₁ + r₂)).1.1) = _
  rw [hω, pCochainMap_cup p (snd Δ[r₁ + r₂] F) c₁.1.1 c₂.1.1, ← modPCochainCast_refl p X _ (modPCochainCup p X _ _)]
  exact pCochainCup4_reassoc p X rfl _ f₁ f₂ z₁ z₂

/-! ### 3. Relative Homotopy Replacement and `modPE1FunEquiv_mul` -/

private lemma pCrossOmega_cocycle (p r q : ℕ) (F : SSet.{0}) (c : modPNormCocycles p F q) :
    modPNormRelCoboundary p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) (modPRelCrossCochain p (SSet.boundary r) F c.1 (modPOmegaCochain p r)) = 0 := Subtype.ext <| Subtype.ext <| by
  change modPCoboundary p _ _ (modPCochainCup p _ (modPCochainMap p (snd Δ[r] F) q c.1.1) (modPCochainMap p (fst Δ[r] F) r (modPOmegaCochain p r).1.1)) = 0
  rw [modPCoboundary_modPCochainCup, ← modPCochainMap_coboundary, ← modPCochainMap_coboundary, show modPCoboundary p F q c.1.1 = 0 from congrArg Subtype.val c.2, show modPCoboundary p Δ[r] r (modPOmegaCochain p r).1.1 = 0 from congrArg (fun z => z.1.1) (modPOmegaCochain_cocycle p r)]; simp [pCochainCup_zero_r]

private lemma pRel_diff_homotopy {p : ℕ} {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ} {c₁ c₂ : modPNormRelCocycles p S A n} (h : modPNormRelCohomologyMk p S A n c₁ = modPNormRelCohomologyMk p S A n c₂) :
    (c₁.1.1.1 = c₂.1.1.1) ∨ (∃ (m : ℕ) (hm : n = m + 1) (g : ModPNormRelCochain p S A m), modPCoboundary p S m g.1.1 = modPCochainCast p S hm (c₁.1.1.1 - c₂.1.1.1)) := by
  have hdiff := (Submodule.Quotient.eq _).mp h
  cases n with
  | zero => rw [modPNormRelCoboundaries, Submodule.mem_bot] at hdiff; exact Or.inl (sub_eq_zero.mp (congrArg (fun z => z.1.1.1) hdiff))
  | succ m => rcases hdiff with ⟨g, hg⟩; exact Or.inr ⟨m, rfl, g, by rw [modPCochainCast_refl]; exact congrArg (fun z => z.1.1.1) hg⟩

private lemma pCup_rel_replace_left {p r₁ r₂ q₁ q₂ : ℕ} {F : SSet.{0}}
    (u₁ : ModPNormRelCochain p (Δ[r₁] ⊗ F) (modPProdSubcomplex (SSet.boundary r₁) F) (q₁ + r₁))
    (u₂ : ModPNormRelCochain p (Δ[r₂] ⊗ F) (modPProdSubcomplex (SSet.boundary r₂) F) (q₂ + r₂))
    (c₁ : modPNormCocycles p F q₁) (hu₁ : modPNormRelCoboundary p _ _ (q₁ + r₁) u₁ = 0) (hu₂ : modPNormRelCoboundary p _ _ (q₂ + r₂) u₂ = 0)
    (heq₁ : modPNormRelCohomologyMk p _ _ (q₁ + r₁) ⟨u₁, hu₁⟩ = modPCrossOmegaEquiv p r₁ q₁ F (modPNormCohomologyMk p F q₁ c₁))
    (cL cR : modPNormRelCocycles p (Δ[r₁ + r₂] ⊗ F) (modPProdSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = modPCochainCast p _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (modPCochainCup p _ (modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) u₁.1.1) (modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1)))
    (hcR : cR.1.1.1 = modPCochainCast p _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (modPCochainCup p _ (modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1)
        (modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1))) :
    modPNormRelCohomologyMk p _ _ _ cL = modPNormRelCohomologyMk p _ _ _ cR := by
  let X := Δ[r₁ + r₂] ⊗ F; let w₂ := modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1
  have hw₂d : modPCoboundary p X (q₂ + r₂) w₂ = 0 := by
    rw [← modPCochainMap_coboundary, show modPCoboundary p _ _ u₂.1.1 = 0 from congrArg (fun z => z.1.1) hu₂, map_zero]
  have heq₁' : modPNormRelCohomologyMk p _ _ (q₁ + r₁) ⟨u₁, hu₁⟩ =
      modPNormRelCohomologyMk p _ _ (q₁ + r₁) ⟨modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁), pCrossOmega_cocycle p r₁ q₁ F c₁⟩ := heq₁
  rcases pRel_diff_homotopy heq₁' with h0 | ⟨m, hm, g, hg⟩
  · exact congrArg (modPNormRelCohomologyMk p X _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext (by rw [hcL, hcR, h0]))
  · refine pRel_coboundary_of_raw (by omega : m + (q₂ + r₂) + 1 = (q₁ + q₂) + (r₁ + r₂)) cL cR
      (modPCochainCup p X (modPCochainMap p (pRetFrontProd r₁ r₂ F) m g.1.1) w₂)
      (fun σ hσ => pCup_vanish_boundary (fun _ h => g.2 _ h) (fun _ h => u₂.2 _ h) σ hσ) ?_
    have h1 := pCochainCast_cup p X hm (rfl : q₂ + r₂ = q₂ + r₂) (modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁)
      (u₁.1.1 - (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1)) w₂
    rw [modPCochainCast_refl] at h1
    rw [pCoboundary_cup_zero_r _ w₂ hw₂d, ← modPCochainMap_coboundary, hg, pCochainCast_map]
    dsimp only; rw [h1, modPCochainCast_trans, hcL, hcR, ← map_sub, modPCochainCast_trans]
    exact congrArg (modPCochainCast p X _) (by rw [map_sub, map_sub, LinearMap.sub_apply])

private lemma pCup_rel_replace_right {p r₁ r₂ q₁ q₂ : ℕ} {F : SSet.{0}}
    (u₂ : ModPNormRelCochain p (Δ[r₂] ⊗ F) (modPProdSubcomplex (SSet.boundary r₂) F) (q₂ + r₂))
    (c₁ : modPNormCocycles p F q₁) (c₂ : modPNormCocycles p F q₂) (hu₂ : modPNormRelCoboundary p _ _ (q₂ + r₂) u₂ = 0)
    (heq₂ : modPNormRelCohomologyMk p _ _ (q₂ + r₂) ⟨u₂, hu₂⟩ = modPCrossOmegaEquiv p r₂ q₂ F (modPNormCohomologyMk p F q₂ c₂))
    (cL cR : modPNormRelCocycles p (Δ[r₁ + r₂] ⊗ F) (modPProdSubcomplex (SSet.boundary (r₁ + r₂)) F) ((q₁ + q₂) + (r₁ + r₂)))
    (hcL : cL.1.1.1 = modPCochainCast p _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (modPCochainCup p _ (modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1)
        (modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) u₂.1.1)))
    (hcR : cR.1.1.1 = modPCochainCast p _ (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
      (modPCochainCup p _ (modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1)
        (modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) (modPRelCrossCochain p (SSet.boundary r₂) F c₂.1 (modPOmegaCochain p r₂)).1.1))) :
    modPNormRelCohomologyMk p _ _ _ cL = modPNormRelCohomologyMk p _ _ _ cR := by
  let X := Δ[r₁ + r₂] ⊗ F
  let a₁ := modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1
  have hcd₁ : modPCoboundary p (Δ[r₁] ⊗ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1 = 0 :=
    congrArg (fun z => z.1.1) (pCrossOmega_cocycle p r₁ q₁ F c₁)
  have ha₁d : modPCoboundary p X (q₁ + r₁) a₁ = 0 := by rw [← modPCochainMap_coboundary, hcd₁, map_zero]
  have ha₁_van : ∀ σ ∈ (pRetFrontSub r₁ r₂ F).obj (op ⦋q₁ + r₁⦌), a₁ σ = 0 := fun σ hσ =>
    (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).2 _ hσ
  have heq₂' : modPNormRelCohomologyMk p _ _ (q₂ + r₂) ⟨u₂, hu₂⟩ =
      modPNormRelCohomologyMk p _ _ (q₂ + r₂) ⟨modPRelCrossCochain p (SSet.boundary r₂) F c₂.1 (modPOmegaCochain p r₂), pCrossOmega_cocycle p r₂ q₂ F c₂⟩ := heq₂
  rcases pRel_diff_homotopy heq₂' with h0 | ⟨m, hm, g, hg⟩
  · exact congrArg (modPNormRelCohomologyMk p X _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext (by rw [hcL, hcR, h0]))
  · have hg_van : ∀ σ ∈ (pRetBackSub r₁ r₂ F).obj (op ⦋m⦌), modPCochainMap p (pRetBackProd r₁ r₂ F) m g.1.1 σ = 0 := fun _ h => g.2 _ h
    refine pRel_coboundary_of_raw (by omega : (q₁ + r₁) + m + 1 = (q₁ + q₂) + (r₁ + r₂)) cL cR
      ((-1 : ZMod p) ^ (q₁ + r₁) • modPCochainCup p X a₁ (modPCochainMap p (pRetBackProd r₁ r₂ F) m g.1.1))
      (fun σ hσ => by rw [Pi.smul_apply, pCup_vanish_boundary ha₁_van hg_van σ hσ, smul_zero]) ?_
    have h1 := pCochainCast_cup p X (rfl : q₁ + r₁ = q₁ + r₁) hm a₁ (modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂)
      (u₂.1.1 - (modPRelCrossCochain p (SSet.boundary r₂) F c₂.1 (modPOmegaCochain p r₂)).1.1))
    rw [modPCochainCast_refl] at h1
    have hsq : (-1 : ZMod p) ^ (q₁ + r₁) * (-1 : ZMod p) ^ (q₁ + r₁) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [map_smul, pCoboundary_cup_zero_l a₁ _ ha₁d, smul_smul, hsq, one_smul, ← modPCochainMap_coboundary, hg, pCochainCast_map]
    dsimp only; rw [h1, hcL, hcR, ← map_sub, modPCochainCast_trans]
    exact congrArg (modPCochainCast p X _) (by rw [map_sub, map_sub])

private lemma pCup_rel_homotopy {p r₁ r₂ q₁ q₂ : ℕ} {F : SSet.{0}}
    (u₁ : ModPNormRelCochain p (Δ[r₁] ⊗ F) (modPProdSubcomplex (SSet.boundary r₁) F) (q₁ + r₁))
    (u₂ : ModPNormRelCochain p (Δ[r₂] ⊗ F) (modPProdSubcomplex (SSet.boundary r₂) F) (q₂ + r₂))
    (c₁ : modPNormCocycles p F q₁) (c₂ : modPNormCocycles p F q₂)
    (hu₁ : modPNormRelCoboundary p _ _ (q₁ + r₁) u₁ = 0) (hu₂ : modPNormRelCoboundary p _ _ (q₂ + r₂) u₂ = 0)
    (heq₁ : modPNormRelCohomologyMk p _ _ (q₁ + r₁) ⟨u₁, hu₁⟩ = modPCrossOmegaEquiv p r₁ q₁ F (modPNormCohomologyMk p F q₁ c₁))
    (heq₂ : modPNormRelCohomologyMk p _ _ (q₂ + r₂) ⟨u₂, hu₂⟩ = modPCrossOmegaEquiv p r₂ q₂ F (modPNormCohomologyMk p F q₂ c₂)) :
    let X := Δ[r₁ + r₂] ⊗ F; let A := modPProdSubcomplex (SSet.boundary (r₁ + r₂)) F
    let w₁ := modPNormCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) u₁.1
    let w₂ := modPNormCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) u₂.1
    ∃ (hbd : (⟨modPCochainCast p X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (modPCochainCup p X w₁.1 w₂.1),
        modPCochainCast_mem_norm p X _ (modPNormCup p X w₁ w₂).2⟩ : ModPNormCochain p X _) ∈ ModPNormRelCochain p X A _)
      (hcoc : modPNormRelCoboundary p X A _ ⟨_, hbd⟩ = 0),
      modPNormRelCohomologyMk p X A _ ⟨⟨_, hbd⟩, hcoc⟩ =
        (-1 : ZMod p) ^ (r₁ * q₂) • modPCrossOmegaEquiv p (r₁ + r₂) (q₁ + q₂) F (modPNormCohomologyCup p F (modPNormCohomologyMk p F q₁ c₁) (modPNormCohomologyMk p F q₂ c₂)) := by
  intro X A w₁ w₂
  let a₁ := modPNormCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1
  have hw₁d : modPCoboundary p X (q₁ + r₁) w₁.1 = 0 := by
    change (modPNormCoboundary p X _ w₁).1 = 0; rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p _ _ u₁.1 = 0 from congrArg Subtype.val hu₁, map_zero]; rfl
  have hw₂d : modPCoboundary p X (q₂ + r₂) w₂.1 = 0 := by
    change (modPNormCoboundary p X _ w₂).1 = 0; rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p _ _ u₂.1 = 0 from congrArg Subtype.val hu₂, map_zero]; rfl
  have hcd₁ : modPCoboundary p (Δ[r₁] ⊗ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1 = 0 :=
    congrArg (fun z => z.1.1) (pCrossOmega_cocycle p r₁ q₁ F c₁)
  have ha₁d : modPCoboundary p X (q₁ + r₁) a₁.1 = 0 := by
    rw [show a₁.1 = modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).1.1 from rfl,
      ← modPCochainMap_coboundary, hcd₁, map_zero]
  have hbd : (⟨modPCochainCast p X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (modPCochainCup p X w₁.1 w₂.1),
      modPCochainCast_mem_norm p X _ (modPNormCup p X w₁ w₂).2⟩ : ModPNormCochain p X _) ∈ ModPNormRelCochain p X A _ := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : (q₁ + r₁) + (q₂ + r₂) = N) (z : X _⦋N⦌), z ∈ A.obj (op ⦋N⦌) → modPCochainCast p X hN (modPCochainCup p X w₁.1 w₂.1) z = 0 by
      rintro _ rfl z hz; rw [modPCochainCast_refl]; exact pCup_vanish_boundary (fun _ h => u₁.2 _ h) (fun _ h => u₂.2 _ h) z hz) _ _ σ hσ
  have hcoc : modPNormRelCoboundary p X A _ ⟨_, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change modPCoboundary p X _ (modPCochainCast p X _ (modPCochainCup p X w₁.1 w₂.1)) = 0
    rw [pCochainCast_coboundary, pCoboundary_cup_zero_lr w₁.1 w₂.1 hw₁d hw₂d, map_zero]
  refine ⟨hbd, hcoc, ?_⟩
  obtain ⟨hbdA, hcocA, hcross⟩ := pCross_cup_rel_eq p r₁ r₂ q₁ q₂ F c₁ c₂
  have hmid_bd : (⟨modPCochainCast p X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂)) (modPCochainCup p X a₁.1 w₂.1),
      modPCochainCast_mem_norm p X _ (modPNormCup p X a₁ w₂).2⟩ : ModPNormCochain p X _) ∈ ModPNormRelCochain p X A _ := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : (q₁ + r₁) + (q₂ + r₂) = N) (z : X _⦋N⦌), z ∈ A.obj (op ⦋N⦌) → modPCochainCast p X hN (modPCochainCup p X a₁.1 w₂.1) z = 0 by
      rintro _ rfl z hz; rw [modPCochainCast_refl]; exact pCup_vanish_boundary (fun _ h => (modPRelCrossCochain p (SSet.boundary r₁) F c₁.1 (modPOmegaCochain p r₁)).2 _ h) (fun _ h => u₂.2 _ h) z hz) _ _ σ hσ
  have hmid_coc : modPNormRelCoboundary p X A _ ⟨_, hmid_bd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change modPCoboundary p X _ (modPCochainCast p X _ (modPCochainCup p X a₁.1 w₂.1)) = 0
    rw [pCochainCast_coboundary, pCoboundary_cup_zero_lr a₁.1 w₂.1 ha₁d hw₂d, map_zero]
  have hrf : modPCochainCup p X (modPCochainMap p (snd Δ[r₁ + r₂] F) q₁ c₁.1.1) (modPCochainMap p (fst Δ[r₁ + r₂] F) r₁ (pZetaFront p r₁ r₂).1) = a₁.1 := by
    change _ = modPCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPCochainCup p _ _ _); rw [pCochainMap_cup]; congr 1
  have hrb : modPCochainCup p X (modPCochainMap p (snd Δ[r₁ + r₂] F) q₂ c₂.1.1) (modPCochainMap p (fst Δ[r₁ + r₂] F) r₂ (pZetaBack p r₁ r₂).1) =
      modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) (modPRelCrossCochain p (SSet.boundary r₂) F c₂.1 (modPOmegaCochain p r₂)).1.1 := by
    change _ = modPCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) (modPCochainCup p _ _ _); rw [pCochainMap_cup]; congr 1
  exact (pCup_rel_replace_left u₁ u₂ c₁ hu₁ hu₂ heq₁ ⟨⟨_, hbd⟩, hcoc⟩ ⟨⟨_, hmid_bd⟩, hmid_coc⟩ rfl rfl).trans <|
    (pCup_rel_replace_right u₂ c₁ c₂ hu₂ heq₂ ⟨⟨_, hmid_bd⟩, hmid_coc⟩ ⟨⟨_, hbdA⟩, hcocA⟩ rfl (congrArg (modPCochainCast p X _) (congrArg₂ (fun x y => modPCochainCup p X x y) hrf hrb))).trans hcross

private lemma pMapProd_rel_coh {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    {r m q : ℕ} (hT : HasTrivialModPMonodromyAt p T q) (α : (modPSerreDGA p pMap).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) :
    let η0 : ModPNormCochain p (Δ[m] ⊗ F) (r + q) := modPNormCochainMap p ((T.triv b).inv ≫ simplexPullbackMap pMap b) (r + q) α.1
    let η : ModPNormCochain p (Δ[m] ⊗ F) (q + r) := ⟨modPCochainCast p _ (Nat.add_comm r q) η0.1, modPCochainCast_mem_norm p _ (Nat.add_comm r q) η0.2⟩
    ∃ (hbd : modPNormCochainMap p (mapProd ι F) (q + r) η ∈ ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r))
      (hcoc : modPNormRelCoboundary p _ _ (q + r) ⟨_, hbd⟩ = 0),
      modPNormRelCohomologyMk p _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = modPCrossOmegaEquiv p r q F
        (if h : B.map ι.op b ∈ B.nonDegenerate r then modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.map ι.op b, h⟩ else 0) := by
  intro η0 η; let mIso := mapPullbackIso T b ι
  have hbd : modPNormCochainMap p (mapProd ι F) (q + r) η ∈ ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) := fun z hz => by
    rcases boundary_factors_lt hz with ⟨k, hk, φ, j, hj⟩; have h2 := (mIso.hom.app (op ⦋q + r⦌) z).2
    change pMap.app (op ⦋q + r⦌) ((mIso.hom.app (op ⦋q + r⦌) z).1.1) = B.map (SSet.stdSimplex.objEquiv.{0} z.1).op (B.map ι.op b) at h2
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌), BaseDegLT B r N (pMap.app (op ⦋N⦌) ((mIso.hom.app (op ⦋N⦌) w).1.1)) →
      modPCochainCast p (Δ[m] ⊗ F) hN η0.1 ((mapProd ι F).app (op ⦋N⦌) w) = 0 by rintro _ rfl w hw; rw [modPCochainCast_refl]; exact α.2.1 _ hw)
      (q + r) (Nat.add_comm r q) z ⟨k, hk, φ, B.map j.op (B.map ι.op b), by rw [h2, ← hj, op_comp, B.map_comp]; rfl⟩
  have hcoc : modPNormRelCoboundary p _ _ (q + r) ⟨_, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| funext fun z =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N + 1⦌),
        modPCoboundary p (Δ[r] ⊗ F) N (modPCochainMap p (mapProd ι F) N (modPCochainCast p (Δ[m] ⊗ F) hN η0.1)) w = 0 by
      rintro _ rfl w; rw [modPCochainCast_refl, ← modPCochainMap_coboundary]
      change (modPCoboundary p (Δ[m] ⊗ F) (r + q) (modPCochainMap p ((T.triv b).inv ≫ simplexPullbackMap pMap b) (r + q) α.1.1)) ((mapProd ι F).app (op ⦋r + q + 1⦌) w) = 0
      rw [← modPCochainMap_coboundary]; exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} w.1, B.map ι.op b, (mIso.hom.app (op ⦋r + q + 1⦌) w).2⟩) (q + r) (Nat.add_comm r q) z
  refine ⟨hbd, hcoc, ?_⟩
  by_cases hnd : B.map ι.op b ∈ B.nonDegenerate r
  · rw [dif_pos hnd]; let ψIso : Δ[r] ⊗ F ≅ Δ[r] ⊗ F := mIso.trans (T.triv (B.map ι.op b))
    have hrel_id : modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F)
        (A₂ := modPProdSubcomplex (SSet.boundary r) F) ψIso.hom
        (fun _ σ hσ => by change ((T.triv (B.map ι.op b)).hom.app _ (mIso.hom.app _ σ)).1 ∈ (SSet.boundary r).obj _; rw [triv_hom_fst]; exact hσ) (q + r)
        (modPCrossOmegaEquiv p r q F (modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩)) =
        modPCrossOmegaEquiv p r q F (modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩) :=
      LinearMap.congr_fun (hT r m b ι) _
    let cTriv : ModPNormCochain p (Δ[r] ⊗ F) (q + r) :=
      ⟨modPCochainCast p (Δ[r] ⊗ F) (Nat.add_comm r q) (modPCochainMap p ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap pMap (B.map ι.op b)) (r + q) α.1.1),
        modPCochainCast_mem_norm p _ (Nat.add_comm r q) (modPNormCochainMap p _ (r + q) α.1).2⟩
    have hcTriv_bd : cTriv ∈ ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) :=
      (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌), σ ∈ (modPProdSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
        modPCochainCast p (Δ[r] ⊗ F) hN (modPCochainMap p ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap pMap (B.map ι.op b)) (r + q) α.1.1) σ = 0 by
        rintro _ rfl σ hσ; rw [modPCochainCast_refl]; exact modPPullback_mem_rel p pMap (B.map ι.op b) α.2.1 _ (by
          change ((T.triv (B.map ι.op b)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌); rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
    have hcTriv_coc : modPNormRelCoboundary p _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
      (show ∀ (N : ℕ) (hN : r + q = N), modPCoboundary p (Δ[r] ⊗ F) N
        (modPCochainCast p _ hN (modPCochainMap p ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap pMap (B.map ι.op b)) (r + q) α.1.1)) = 0 by
        rintro _ rfl; rw [modPCochainCast_refl, ← modPCochainMap_coboundary]
        funext σ; exact congrFun (congrArg (fun z => z.1.1) (modPE1Pullback_cocycle p pMap ⟨B.map ι.op b, hnd⟩ α)) ((T.triv (B.map ι.op b)).inv.app (op ⦋r + q + 1⦌) σ))
        (q + r) (Nat.add_comm r q)
    rw [← hrel_id, modPCrossOmegaEquiv_e1FunEquiv, modPTrivRel_cast_pullback_mk p T (Nat.add_comm r q) ⟨B.map ι.op b, hnd⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl]
    refine congrArg (modPNormRelCohomologyMk p _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
        modPCochainCast p (Δ[m] ⊗ F) hN η0.1 ((mapProd ι F).app (op ⦋N⦌) w) =
          modPCochainCast p (Δ[r] ⊗ F) hN (modPCochainMap p ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap pMap (B.map ι.op b)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
      rintro _ rfl w; simp only [modPCochainCast_refl]
      change α.1.1 ((mIso.hom.app (op ⦋r + q⦌) w).1.1) = α.1.1 ((((T.triv (B.map ι.op b)).hom ≫ (T.triv (B.map ι.op b)).inv).app (op ⦋r + q⦌) (mIso.hom.app (op ⦋r + q⦌) w)).1.1)
      rw [(T.triv (B.map ι.op b)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ
  · rw [dif_neg hnd, map_zero]
    have hdeg : B.map ι.op b ∈ B.degenerate r := by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hnd
    rcases hdeg with ⟨k, hk, φ, τ, hτ⟩
    have h0 : modPNormCochainMap p (mapProd ι F) (q + r) η = 0 := Subtype.ext <| funext fun z =>
      (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌), modPCochainCast p (Δ[m] ⊗ F) hN η0.1 ((mapProd ι F).app (op ⦋N⦌) w) = 0 by
        rintro _ rfl w; rw [modPCochainCast_refl]; have hw2 := (mIso.hom.app (op ⦋r + q⦌) w).2
        change pMap.app (op ⦋r + q⦌) (((T.triv b).inv ≫ simplexPullbackMap pMap b).app (op ⦋r + q⦌) ((mapProd ι F).app (op ⦋r + q⦌) w)) = B.map (SSet.stdSimplex.objEquiv.{0} w.1).op (B.map ι.op b) at hw2
        exact α.2.1 _ ⟨k, hk, SSet.stdSimplex.objEquiv.{0} w.1 ≫ φ, τ, by rw [hw2, ← hτ, op_comp, B.map_comp]; rfl⟩) (q + r) (Nat.add_comm r q) z
    rw [show (⟨⟨_, hbd⟩, hcoc⟩ : modPNormRelCocycles p _ _ (q + r)) = 0 from Subtype.ext (Subtype.ext h0), map_zero]

/-- **Signed Multiplicativity on `E_1`:** under `modPE1FunEquiv`, the `E_1` product equals
`(-1)^(r₁ * q₂)` times the base Alexander–Whitney cup product tensored with `modPNormCohomologyCup`. -/
theorem modPE1FunEquiv_mul {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r₁ q₁ r₂ q₂ : ℕ) (hT₁ : HasTrivialModPMonodromyAt p T q₁) (hT₂ : HasTrivialModPMonodromyAt p T q₂)
    (x₁ : (modPSerreDGA p pMap).E 1 r₁ q₁) (x₂ : (modPSerreDGA p pMap).E 1 r₂ q₂) (b : B.nonDegenerate (r₁ + r₂)) :
    modPE1FunEquiv p T (r₁ + r₂) (q₁ + q₂) ((modPSerreDGA p pMap).eMul 1 x₁ x₂) b =
      (-1 : ZMod p) ^ (r₁ * q₂) •
        if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then
          if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then
            modPNormCohomologyCup p F (modPE1FunEquiv p T r₁ q₁ x₁ ⟨_, h₁⟩) (modPE1FunEquiv p T r₂ q₂ x₂ ⟨_, h₂⟩)
          else 0
        else 0 := by
  refine Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => ?_
  let v₁ := if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then modPE1FunEquiv p T r₁ q₁ ((modPSerreDGA p pMap).pageMk 1 r₁ (r₁ + q₁) α₁) ⟨_, h₁⟩ else 0
  let v₂ := if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then modPE1FunEquiv p T r₂ q₂ ((modPSerreDGA p pMap).pageMk 1 r₂ (r₂ + q₂) α₂) ⟨_, h₂⟩ else 0
  let X := Δ[r₁ + r₂] ⊗ F
  let η₁0 := modPNormCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r₁ + q₁) α₁.1
  let η₂0 := modPNormCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r₂ + q₂) α₂.1
  let η₁ : ModPNormCochain p X (q₁ + r₁) := ⟨modPCochainCast p X (Nat.add_comm r₁ q₁) η₁0.1, modPCochainCast_mem_norm p X _ η₁0.2⟩
  let η₂ : ModPNormCochain p X (q₂ + r₂) := ⟨modPCochainCast p X (Nat.add_comm r₂ q₂) η₂0.1, modPCochainCast_mem_norm p X _ η₂0.2⟩
  obtain ⟨hbd₁, hcoc₁, hrel₁⟩ := pMapProd_rel_coh p T hT₁ α₁ b.1 (frontFace r₁ r₂)
  obtain ⟨hbd₂, hcoc₂, hrel₂⟩ := pMapProd_rel_coh p T hT₂ α₂ b.1 (backFace r₁ r₂)
  obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep v₁; obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep v₂
  obtain ⟨hbdW, hcocW, hcup_eq⟩ := pCup_rel_homotopy ⟨modPNormCochainMap p (mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁, hbd₁⟩
    ⟨modPNormCochainMap p (mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂, hbd₂⟩ c₁ c₂ hcoc₁ hcoc₂
    (hrel₁.trans (congrArg (modPCrossOmegaEquiv p r₁ q₁ F) hc₁.symm)) (hrel₂.trans (congrArg (modPCrossOmegaEquiv p r₂ q₂ F) hc₂.symm))
  have hη_cup : modPCochainCup p X η₁.1 η₂.1 = modPCochainCup p X (modPCochainMap p (pRetFrontProd r₁ r₂ F ≫ mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁.1)
      (modPCochainMap p (pRetBackProd r₁ r₂ F ≫ mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂.1) :=
    pCup_eq_ret_cup η₁.1 η₂.1
      (fun s hs => (show ∀ (N : ℕ) (hN : r₁ + q₁ = N) (w : X _⦋N⦌), (∀ k, (w.1 k).1 < r₁) → modPCochainCast p X hN η₁0.1 w = 0 by
        rintro _ rfl w hw; rw [modPCochainCast_refl]; cases r₁ with
        | zero => exact absurd (hw 0) (Nat.not_lt_zero _)
        | succ r₁' =>
          let φ : ⦋r₁' + 1 + q₁⦌ ⟶ ⦋r₁'⦌ := SimplexCategory.mkHom ⟨fun k => ⟨(w.1 k).1, hw k⟩, fun _ _ h => SSet.stdSimplex.monotone_apply w.1 h⟩
          let ι : ⦋r₁'⦌ ⟶ ⦋r₁' + 1 + r₂⦌ := SimplexCategory.mkHom ⟨fun k => ⟨k.1, by omega⟩, fun _ _ h => h⟩
          exact α₁.2.1 _ ⟨r₁', Nat.lt_succ_self r₁', φ, B.map ι.op b.1, by
            have hw2 := ((T.triv b.1).inv.app (op ⦋r₁' + 1 + q₁⦌) w).2; rw [triv_inv_fst] at hw2
            have hfac : φ ≫ ι = SSet.stdSimplex.objEquiv.{0} w.1 := by ext k; rfl
            change pMap.app _ (((T.triv b.1).inv.app _ w).1.1) = _; rw [hw2, ← hfac, op_comp, B.map_comp]; rfl⟩) (q₁ + r₁) (Nat.add_comm r₁ q₁) s hs)
      (fun s hs => (show ∀ (N : ℕ) (hN : r₂ + q₂ = N) (w : X _⦋N⦌), (∀ k, r₁ < (w.1 k).1) → modPCochainCast p X hN η₂0.1 w = 0 by
        rintro _ rfl w hw; rw [modPCochainCast_refl]; cases r₂ with
        | zero => have := (w.1 0).2; have := hw 0; omega
        | succ r₂' =>
          let φ : ⦋r₂' + 1 + q₂⦌ ⟶ ⦋r₂'⦌ := SimplexCategory.mkHom ⟨fun k => ⟨(w.1 k).1 - (r₁ + 1), by have := (w.1 k).2; omega⟩,
            fun x₁ x₂ h => by have hmon : (w.1 x₁).1 ≤ (w.1 x₂).1 := SSet.stdSimplex.monotone_apply w.1 h; change (w.1 x₁).1 - (r₁ + 1) ≤ (w.1 x₂).1 - (r₁ + 1); omega⟩
          let ι : ⦋r₂'⦌ ⟶ ⦋r₁ + (r₂' + 1)⦌ := SimplexCategory.mkHom ⟨fun k => ⟨r₁ + 1 + k.1, by omega⟩, fun _ _ h => by change r₁ + 1 + _ ≤ r₁ + 1 + _; omega⟩
          exact α₂.2.1 _ ⟨r₂', Nat.lt_succ_self r₂', φ, B.map ι.op b.1, by
            have hw2 := ((T.triv b.1).inv.app (op ⦋r₂' + 1 + q₂⦌) w).2; rw [triv_inv_fst] at hw2
            have hfac : φ ≫ ι = SSet.stdSimplex.objEquiv.{0} w.1 := by ext k; change r₁ + 1 + ((w.1 k).1 - (r₁ + 1)) = (w.1 k).1; have := hw k; omega
            change pMap.app _ (((T.triv b.1).inv.app _ w).1.1) = _; rw [hw2, ← hfac, op_comp, B.map_comp]; rfl⟩) (q₂ + r₂) (Nat.add_comm r₂ q₂) s hs)
      (fun s hs => hbd₁ s hs) (fun s hs => hbd₂ s hs)
  have hval : modPCochainCast p X (by omega : (q₁ + r₁) + (q₂ + r₂) = (q₁ + q₂) + (r₁ + r₂))
        (modPCochainCup p X (modPNormCochainMap p (pRetFrontProd r₁ r₂ F) (q₁ + r₁) (modPNormCochainMap p (mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁)).1
          (modPNormCochainMap p (pRetBackProd r₁ r₂ F) (q₂ + r₂) (modPNormCochainMap p (mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂)).1) =
      modPCochainCast p X (Nat.add_comm (r₁ + r₂) (q₁ + q₂))
        (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) ((r₁ + r₂) + (q₁ + q₂))
          ((modPSerreDGA p pMap).castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) ((modPSerreDGA p pMap).mul α₁.1 α₂.1)).1) := by
    change modPCochainCast p X _ (modPCochainCup p X (modPCochainMap p (pRetFrontProd r₁ r₂ F ≫ mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁.1)
      (modPCochainMap p (pRetBackProd r₁ r₂ F ≫ mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂.1)) = _; rw [← hη_cup]
    exact (show ∀ (A1 A2 : ℕ) (e1 : (r₁ + q₁) + (r₂ + q₂) = A1) (e2 : A1 = A2) (e3 : (q₁ + r₁) + (q₂ + r₂) = A2),
        modPCochainCast p X e3 (modPCochainCup p X (modPCochainCast p X (Nat.add_comm r₁ q₁) η₁0.1) (modPCochainCast p X (Nat.add_comm r₂ q₂) η₂0.1)) =
          modPCochainCast p X e2 (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) A1 ((modPSerreDGA p pMap).castA e1 ((modPSerreDGA p pMap).mul α₁.1 α₂.1)).1) by
      rintro _ _ rfl rfl e3; rw [pCochainCast_cup, modPCochainCast_trans, modPCochainCast_refl, modPCochainCast_refl]
      exact (pCochainMap_cup p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) α₁.1.1 α₂.1.1).symm) _ _ (by omega) (Nat.add_comm _ _) (by omega)
  have hmul_mk : (modPSerreDGA p pMap).eMul 1 ((modPSerreDGA p pMap).pageMk 1 r₁ (r₁ + q₁) α₁) ((modPSerreDGA p pMap).pageMk 1 r₂ (r₂ + q₂) α₂) =
      (modPSerreDGA p pMap).pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
        ⟨(modPSerreDGA p pMap).castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) ((modPSerreDGA p pMap).mul α₁.1 α₂.1),
          (modPSerreDGA p pMap).castA_mem_Z (by omega) ((modPSerreDGA p pMap).mul_mem_Z α₁.2 α₂.2)⟩ := by
    change (modPSerreDGA p pMap).pageCast 1 rfl (by omega) ((modPSerreDGA p pMap).pageMul 1 ((modPSerreDGA p pMap).pageMk 1 r₁ (r₁ + q₁) α₁) ((modPSerreDGA p pMap).pageMk 1 r₂ (r₂ + q₂) α₂)) = _
    rw [(modPSerreDGA p pMap).pageMul_mk, (modPSerreDGA p pMap).pageCast_mk]
  apply (modPCrossOmegaEquiv p (r₁ + r₂) (q₁ + q₂) F).injective
  have hlhs := (modPCrossOmegaEquiv_e1FunEquiv p T (r₁ + r₂) (q₁ + q₂) _ b).trans <|
    (congrArg (fun u => (modPTrivRelCohomologyEquiv p T b.1 _).symm (modPNormRelCohomologyCast p _ _ _ (modPE1PullbackEquiv p pMap (r₁ + r₂) _ u b))) hmul_mk).trans <|
      modPTrivRel_cast_pullback_mk p T (Nat.add_comm (r₁ + r₂) (q₁ + q₂)) b _ ⟨⟨_, hbdW⟩, hcocW⟩ hval
  change modPCrossOmegaEquiv p (r₁ + r₂) (q₁ + q₂) F (modPE1FunEquiv p T (r₁ + r₂) (q₁ + q₂) ((modPSerreDGA p pMap).eMul 1 ((modPSerreDGA p pMap).pageMk 1 r₁ (r₁ + q₁) α₁)
    ((modPSerreDGA p pMap).pageMk 1 r₂ (r₂ + q₂) α₂)) b) = _
  rw [map_smul]; refine hlhs.trans (hcup_eq.trans (congrArg (fun u => (-1 : ZMod p) ^ (r₁ * q₂) • modPCrossOmegaEquiv p (r₁ + r₂) (q₁ + q₂) F u) ?_))
  change modPNormCohomologyCup p F ⟦c₁⟧ ⟦c₂⟧ = _; rw [hc₁, hc₂]; dsimp only [v₁, v₂]
  by_cases h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ <;>
    by_cases h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ <;> simp [h₁, h₂]; rfl

/-- Non-vacuous sanity check: `modPE1FunEquiv_mul` applies to `prodTrivialFibration Δ[0] Δ[0]`. -/
theorem modPSerreMul_sanity (x y : (modPSerreDGA 3 (fst Δ[0] Δ[0])).E 1 0 0) (b : Δ[0].nonDegenerate 0) :
    modPE1FunEquiv 3 (prodTrivialFibration Δ[0] Δ[0]) 0 0 ((modPSerreDGA 3 (fst Δ[0] Δ[0])).eMul 1 x y) b =
      (-1 : ZMod 3) ^ (0 * 0) • if h₁ : Δ[0].map (frontFace 0 0).op b.1 ∈ Δ[0].nonDegenerate 0 then
        if h₂ : Δ[0].map (backFace 0 0).op b.1 ∈ Δ[0].nonDegenerate 0 then
          modPNormCohomologyCup 3 Δ[0] (modPE1FunEquiv 3 (prodTrivialFibration Δ[0] Δ[0]) 0 0 x ⟨_, h₁⟩)
            (modPE1FunEquiv 3 (prodTrivialFibration Δ[0] Δ[0]) 0 0 y ⟨_, h₂⟩) else 0 else 0 :=
  modPE1FunEquiv_mul 3 (prodTrivialFibration Δ[0] Δ[0]) 0 0 0 0
    (fun _ _ _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun _ => rfl)
    (fun _ _ _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun _ => rfl) x y b

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
