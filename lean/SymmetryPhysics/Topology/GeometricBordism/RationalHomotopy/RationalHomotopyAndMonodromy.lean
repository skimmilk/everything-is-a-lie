/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreCore
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMPathSerre

/-!
# Rational Homotopy Invariance and Trivial Monodromy for `W K(G, n) → K(G, n + 1)`

Establishes rational relative and absolute homotopy invariance on simplicial cohomology and
applies them to the Eilenberg–MacLane path–loop fibration `W K(G, n) ⟶ K(G, n + 1)`:

1. **Homotopy invariance (`ratNormRetract_mem_rel`, `ratNormRelCohomologyMap_eq_of_homotopy`,
   `ratCohomologyMap_eq_of_homotopy`):** simplicial homotopies induce equal maps on
   `RatNormRelCohomology` and `RatCohomology`.
2. **Contractibility of `W K(G, n)` (`emPath_ratContractible`, `emPath_ratH0_equiv`):**
   `H^{m+1}(W K(G, n); ℚ) = 0` and `H^0(W K(G, n); ℚ) ≃ₗ[ℚ] ℚ` for every abelian group `G`.
3. **Trivial rational monodromy (`emPath_transition_ratRelCohomology_id`):** every simplex-transition
   automorphism of `emPathTrivialFibration G n` (`n ≥ 1`) induces the identity on
   `RatNormRelCohomology (Δ[r] ⊗ K(G, n)) (∂Δ[r] ⊗ K(G, n)) k`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerre

/-! ### 1. Rational Relative and Absolute Homotopy Invariance -/

lemma ratNormRetract_mem_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    {α : RatCochain S n} (hα : ∀ σ ∈ A.obj (op ⦋n⦌), α σ = 0) :
    ratNormRetract S n α ∈ RatNormRelCochain S A n := by
  intro σ hσ; have hnat := ratNormRetract_natural A.ι n α
  rw [show ratCochainMap A.ι n α = 0 from funext fun x => hα x.1 x.2, map_zero] at hnat
  exact congrFun (congrArg Subtype.val hnat) ⟨σ, hσ⟩

lemma prismHomotopy_rat_coboundary (S : SSet.{0}) (m : ℕ) (η : RatCochain (S ⊗ Δ[1]) (m + 1)) :
    ratCoboundary S m (prismHomotopy ℚ S m η) + prismHomotopy ℚ S (m + 1) (ratCoboundary (S ⊗ Δ[1]) (m + 1) η) =
    ratCochainMap SSet.ι₁ (m + 1) η - ratCochainMap SSet.ι₀ (m + 1) η := by
  have h := prismHomotopy_identity ℚ S m η
  rw [← ratCoboundary_eq_simp S m, ← ratCoboundary_eq_simp (S ⊗ Δ[1]) (m + 1)] at h; exact h

/-- Relative homotopy invariance on `RatNormRelCohomology`. -/
theorem ratNormRelCohomologyMap_eq_of_homotopy {S T : SSet.{0}} {A : S.Subcomplex} {B : T.Subcomplex}
    {f g : S ⟶ T}
    (hf : ∀ k (σ : S _⦋k⦌), σ ∈ A.obj (op ⦋k⦌) → f.app (op ⦋k⦌) σ ∈ B.obj (op ⦋k⦌))
    (hg : ∀ k (σ : S _⦋k⦌), σ ∈ A.obj (op ⦋k⦌) → g.app (op ⦋k⦌) σ ∈ B.obj (op ⦋k⦌))
    (H : S ⊗ Δ[1] ⟶ T) (hH0 : SSet.ι₀ ≫ H = f) (hH1 : SSet.ι₁ ≫ H = g)
    (hHA : ∀ k (σ : (S ⊗ Δ[1]) _⦋k⦌), σ.1 ∈ A.obj (op ⦋k⦌) → H.app (op ⦋k⦌) σ ∈ B.obj (op ⦋k⦌)) (n : ℕ) :
    ratNormRelCohomologyMap f hf n = ratNormRelCohomologyMap g hg n := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _; rw [Submodule.Quotient.eq]
  cases n with
  | zero =>
    rw [ratNormRelCoboundaries, Submodule.mem_bot]
    refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_
    change c.1.1.1 (f.app (op ⦋0⦌) σ) - c.1.1.1 (g.app (op ⦋0⦌) σ) = 0
    have hcoc : ratCoboundary T 0 c.1.1.1 = 0 := congrArg (fun z => z.1.1) c.2
    let τ : (S ⊗ Δ[1]) _⦋1⦌ := (S.σ 0 σ, SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))
    have hd := congrFun (by rw [← ratCochainMap_coboundary, hcoc, map_zero] : ratCoboundary (S ⊗ Δ[1]) 0 (ratCochainMap H 0 c.1.1.1) = 0) τ
    rw [ratCoboundary_apply, Fin.sum_univ_two, Pi.zero_apply] at hd
    have hδ0 : (S ⊗ Δ[1]).δ 0 τ = (SSet.ι₁ (X := S)).app (op ⦋0⦌) σ :=
      Prod.ext (by exact ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := (0 : Fin 1))) σ)
        (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    have hδ1 : (S ⊗ Δ[1]).δ 1 τ = (SSet.ι₀ (X := S)).app (op ⦋0⦌) σ :=
      Prod.ext (by exact ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := (0 : Fin 1))) σ)
        (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    have hf0 : H.app (op ⦋0⦌) ((SSet.ι₀ (X := S)).app (op ⦋0⦌) σ) = f.app (op ⦋0⦌) σ := ConcreteCategory.congr_hom (NatTrans.congr_app hH0 (op ⦋0⦌)) σ
    have hg0 : H.app (op ⦋0⦌) ((SSet.ι₁ (X := S)).app (op ⦋0⦌) σ) = g.app (op ⦋0⦌) σ := ConcreteCategory.congr_hom (NatTrans.congr_app hH1 (op ⦋0⦌)) σ
    simp only [hδ0, hδ1, ratCochainMap, LinearMap.coe_mk, AddHom.coe_mk, hf0, hg0, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul] at hd
    linarith
  | succ m =>
    let η : RatCochain (S ⊗ Δ[1]) (m + 1) := ratCochainMap H (m + 1) c.1.1.1
    let μRaw : RatCochain S m := -prismHomotopy ℚ S m η
    have hμ_van : ∀ σ ∈ A.obj (op ⦋m⦌), μRaw σ = 0 := fun σ hσ => by
      change -(∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • c.1.1.1 (H.app (op ⦋m + 1⦌) (S.σ k σ, _))) = 0
      rw [neg_eq_zero]; refine Finset.sum_eq_zero fun k _ => ?_
      rw [c.1.2 _ (hHA (m + 1) (S.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc) (A.map (SimplexCategory.σ k).op hσ)), smul_zero]
    refine ⟨⟨ratNormRetract S m μRaw, ratNormRetract_mem_rel S A m hμ_van⟩, Subtype.ext <| Subtype.ext <| Subtype.ext ?_⟩
    have hid := prismHomotopy_rat_coboundary S m η
    have hdη : ratCoboundary (S ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← ratCochainMap_coboundary, show ratCoboundary T (m + 1) c.1.1.1 = 0 from congrArg (fun z => z.1.1) c.2, map_zero]
    rw [hdη, map_zero, add_zero] at hid
    have h1 : ratCochainMap SSet.ι₁ (m + 1) η = ratCochainMap g (m + 1) c.1.1.1 := by rw [← hH1]; rfl
    have h0 : ratCochainMap SSet.ι₀ (m + 1) η = ratCochainMap f (m + 1) c.1.1.1 := by rw [← hH0]; rfl
    rw [h1, h0] at hid
    have hret := congrArg Subtype.val (ratNormRetract_coboundary S m μRaw)
    change (ratNormCoboundary S m (ratNormRetract S m μRaw)).1 = (ratNormCochainMap f (m + 1) c.1.1 - ratNormCochainMap g (m + 1) c.1.1).1
    rw [← hret, show ratCoboundary S m μRaw = (ratNormCochainMap f (m + 1) c.1.1 - ratNormCochainMap g (m + 1) c.1.1).1 by
      change ratCoboundary S m (-prismHomotopy ℚ S m η) = _; rw [map_neg, hid, neg_sub]; rfl]
    exact congrArg Subtype.val (ratNormRetract_of_norm S (m + 1) (ratNormCochainMap f (m + 1) c.1.1 - ratNormCochainMap g (m + 1) c.1.1))

/-- Absolute homotopy invariance on `RatCohomology`. -/
theorem ratCohomologyMap_eq_of_homotopy {S T : SSet.{0}} {f g : S ⟶ T} (H : SSet.Homotopy f g) (n : ℕ) :
    ratCohomologyMap f n = ratCohomologyMap g n := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _; rw [Submodule.Quotient.eq]
  cases n with
  | zero =>
    rw [ratCoboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ
    change c.1 (f.app (op ⦋0⦌) σ) - c.1 (g.app (op ⦋0⦌) σ) = 0
    let τ : (S ⊗ Δ[1]) _⦋1⦌ := (S.σ 0 σ, SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))
    have hd := congrFun (by rw [← ratCochainMap_coboundary, show ratCoboundary T 0 c.1 = 0 from c.2, map_zero] :
      ratCoboundary (S ⊗ Δ[1]) 0 (ratCochainMap H.h 0 c.1) = 0) τ
    rw [ratCoboundary_apply, Fin.sum_univ_two, Pi.zero_apply] at hd
    have hδ0 : (S ⊗ Δ[1]).δ 0 τ = (SSet.ι₁ (X := S)).app (op ⦋0⦌) σ :=
      Prod.ext (by exact ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := (0 : Fin 1))) σ)
        (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    have hδ1 : (S ⊗ Δ[1]).δ 1 τ = (SSet.ι₀ (X := S)).app (op ⦋0⦌) σ :=
      Prod.ext (by exact ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := (0 : Fin 1))) σ)
        (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    have hf0 : H.h.app (op ⦋0⦌) ((SSet.ι₀ (X := S)).app (op ⦋0⦌) σ) = f.app (op ⦋0⦌) σ := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋0⦌)) σ
    have hg0 : H.h.app (op ⦋0⦌) ((SSet.ι₁ (X := S)).app (op ⦋0⦌) σ) = g.app (op ⦋0⦌) σ := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋0⦌)) σ
    simp only [hδ0, hδ1, ratCochainMap, LinearMap.coe_mk, AddHom.coe_mk, hf0, hg0, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul] at hd
    linarith
  | succ m =>
    let η : RatCochain (S ⊗ Δ[1]) (m + 1) := ratCochainMap H.h (m + 1) c.1
    refine ⟨-prismHomotopy ℚ S m η, Subtype.ext ?_⟩
    have hid := prismHomotopy_rat_coboundary S m η
    have hdη : ratCoboundary (S ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← ratCochainMap_coboundary, show ratCoboundary T (m + 1) c.1 = 0 from c.2, map_zero]
    rw [hdη, map_zero, add_zero] at hid
    have h1 : ratCochainMap SSet.ι₁ (m + 1) η = ratCochainMap g (m + 1) c.1 := by rw [← H.h₁]; rfl
    have h0 : ratCochainMap SSet.ι₀ (m + 1) η = ratCochainMap f (m + 1) c.1 := by rw [← H.h₀]; rfl
    rw [h1, h0] at hid; change ratCoboundary S m (-prismHomotopy ℚ S m η) = _; rw [map_neg, hid, neg_sub]; rfl

/-! ### 2. Rational Contractibility and Trivial Monodromy of `W K(G, n) → K(G, n + 1)` -/

/-- Rational contractibility of `W K(G, n)`: `H^{m+1}(W K(G, n); ℚ) = 0`. -/
theorem emPath_ratContractible (G : Type) [AddCommGroup G] (n m : ℕ) :
    Subsingleton (RatCohomology (simplicialEMPath G n) (m + 1)) := by
  have heq := ratCohomologyMap_eq_of_homotopy (simplicialEMPath_contractible G n) (m + 1)
  let p0 : simplicialEMPath G n ⟶ Δ[0] :=
    { app := fun _ => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const _ ⦋0⦌ 0), naturality := fun _ _ _ => rfl }
  let i0 : Δ[0] ⟶ simplicialEMPath G n := SSet.const (simplicialEMPathBase G n)
  have hsub : Subsingleton (RatCohomology Δ[0] (m + 1)) := ⟨fun u v => by
    have hz : ∀ w : RatCohomology Δ[0] (m + 1), w = 0 := fun w => Quotient.inductionOn' w fun α =>
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨hornCone ℚ 0 0 m α.1, Subtype.ext <| by
        have hh := hornCone_homotopy ℚ 0 0 m α.1
        rw [← ratCoboundary_eq_simp, ← ratCoboundary_eq_simp, show ratCoboundary Δ[0] (m + 1) α.1 = 0 from α.2, map_zero, add_zero] at hh; exact hh⟩
    rw [hz u, hz v]⟩
  have hconst : ratCohomologyMap (SSet.const (simplicialEMPathBase G n) : simplicialEMPath G n ⟶ simplicialEMPath G n) (m + 1) = 0 := by
    have hfac : (SSet.const (simplicialEMPathBase G n) : simplicialEMPath G n ⟶ simplicialEMPath G n) = p0 ≫ i0 := by ext q σ; rfl
    refine LinearMap.ext fun z => by
      rw [hfac, ratCohomologyMap_comp, LinearMap.comp_apply, hsub.elim (ratCohomologyMap i0 (m + 1) z) 0, map_zero]; rfl
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : RatCohomology (simplicialEMPath G n) (m + 1), w = 0 := fun w => by
    have h1 := LinearMap.congr_fun heq w; rw [ratCohomologyMap_id, LinearMap.id_apply, hconst, LinearMap.zero_apply] at h1; exact h1
  rw [h0 u, h0 v]

/-- `H^0(W K(G, n); ℚ) ≃ₗ[ℚ] ℚ` via evaluation at the basepoint `0`. -/
def emPath_ratH0_equiv (G : Type) [AddCommGroup G] (n : ℕ) : RatCohomology (simplicialEMPath G n) 0 ≃ₗ[ℚ] ℚ :=
  let ev : RatCohomology (simplicialEMPath G n) 0 →ₗ[ℚ] ℚ :=
    Submodule.liftQ (ratCoboundaries _ 0) { toFun := fun α => α.1 (simplicialEMPathBase G n), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun _ h => by rw [ratCoboundaries, Submodule.mem_bot] at h; simp [h])
  LinearEquiv.ofBijective ev ⟨fun x y h => by
    have heq := ratCohomologyMap_eq_of_homotopy (simplicialEMPath_contractible G n) 0
    have hconst : ∀ z : RatCohomology (simplicialEMPath G n) 0, z = ev z • ratCohomologyOne (simplicialEMPath G n) := fun z =>
      Quotient.inductionOn' z fun α => by
        have h1 := LinearMap.congr_fun heq (ratCohomologyMk _ 0 α)
        rw [ratCohomologyMap_id, LinearMap.id_apply] at h1
        change ratCohomologyMk _ 0 α = _; rw [h1]; change ratCohomologyMk _ 0 _ = α.1 (simplicialEMPathBase G n) • ratCohomologyMk _ 0 _
        rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
        change α.1 ((SSet.const (simplicialEMPathBase G n)).app (op ⦋0⦌) σ) = α.1 (simplicialEMPathBase G n) * 1; rw [mul_one]; rfl
    rw [hconst x, hconst y, h], fun c => ⟨c • ratCohomologyOne (simplicialEMPath G n), by rw [map_smul]; change c * 1 = c; rw [mul_one]⟩⟩

private def ratEmSimplexNullHomotopy (G : Type) [AddCommGroup G] (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    Δ[r] ⊗ Δ[1] ⟶ simplicialEM G (m + 1) :=
  let α := simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ
  let η := hornCone G r 0 m α.1
  let β : Cochain G (Δ[r] ⊗ Δ[1]) m := fun p => if p.2 0 = 0 then η p.1 else 0
  (simplicialEMHomEquivCocycles G (Δ[r] ⊗ Δ[1]) (m + 1)).symm ⟨SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m β, coboundary_coboundary G _ m β⟩

private lemma ratEmSimplexNullHomotopy_h0 (G : Type) [AddCommGroup G] (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    SSet.ι₀ ≫ ratEmSimplexNullHomotopy G m r φ = φ := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (m + 1)).injective; apply Subtype.ext
  rw [simplicialEMHomEquivCocycles_natural, ratEmSimplexNullHomotopy, AddEquiv.apply_symm_apply]
  change SimplicialEM.cochainMap G SSet.ι₀ (m + 1) (SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m _) = _
  rw [SimplicialEM.cochainMap_coboundary]
  have hβ0 : SimplicialEM.cochainMap G SSet.ι₀ m
      (fun p : (Δ[r] ⊗ Δ[1]) _⦋m⦌ => if p.2 0 = 0 then hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 p.1 else 0) =
      hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 := funext fun s => by
    have h0 : ((SSet.ι₀ (X := Δ[r])).app (op ⦋m⦌) s).2 0 = 0 := by
      change (SSet.stdSimplex.objMk₁.{0} (Fin.last (m + 1))) 0 = 0
      rw [SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (Fin.castSucc_lt_last (0 : Fin (m + 1)))]
    rw [SimplicialEM.cochainMap_apply, if_pos h0]; rfl
  rw [hβ0]; have hh := hornCone_homotopy G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1
  rwa [show SimplicialEM.coboundary G Δ[r] (m + 1) (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 = 0 from
    (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).2, map_zero, add_zero] at hh

private lemma ratEmSimplexNullHomotopy_h1 (G : Type) [AddCommGroup G] (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    SSet.ι₁ ≫ ratEmSimplexNullHomotopy G m r φ = SSet.const (simplicialEMBase G (m + 1)) := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (m + 1)).injective; apply Subtype.ext
  rw [simplicialEMHomEquivCocycles_natural, ratEmSimplexNullHomotopy, AddEquiv.apply_symm_apply]
  change SimplicialEM.cochainMap G SSet.ι₁ (m + 1) (SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m _) = _
  rw [SimplicialEM.cochainMap_coboundary]
  have hβ1 : SimplicialEM.cochainMap G SSet.ι₁ m
      (fun p : (Δ[r] ⊗ Δ[1]) _⦋m⦌ => if p.2 0 = 0 then hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 p.1 else 0) = 0 := funext fun s => by
    have h1 : ((SSet.ι₁ (X := Δ[r])).app (op ⦋m⦌) s).2 0 = 1 := by
      change (SSet.stdSimplex.objMk₁.{0} (0 : Fin (m + 2))) 0 = 1
      rw [SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (Fin.zero_le _)]
    rw [SimplicialEM.cochainMap_apply, if_neg (by rw [h1]; decide)]; rfl
  rw [hβ1, map_zero]; rfl

private lemma rat_coboundary_hornCone (G : Type) [AddCommGroup G] (n : ℕ) {m : ℕ}
    (σ : (simplicialEM G (n + 1)) _⦋m⦌) :
    SimplicialEM.coboundary G Δ[m] n (hornCone G m 0 n σ.1) = σ.1 := by
  have hh := hornCone_homotopy G m 0 n σ.1
  rwa [show SimplicialEM.coboundary G Δ[m] (n + 1) σ.1 = 0 from σ.2, map_zero, add_zero] at hh

/-- **Trivial rational monodromy of `emPathTrivialFibration G n` (`n ≥ 1`)** for every abelian group `G`. -/
theorem emPath_transition_ratRelCohomology_id (G : Type) [AddCommGroup G] (n : ℕ) (hn : 1 ≤ n)
    {r m : ℕ} (b : (simplicialEM G (n + 1)) _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) (k : ℕ) :
    let T := emPathTrivialFibration G n
    let ψIso := (mapPullbackIso T b ι).trans (T.triv ((simplicialEM G (n + 1)).map ι.op b))
    ratNormRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) (simplicialEM G n))
      (A₂ := prodSubcomplex (SSet.boundary r) (simplicialEM G n)) ψIso.hom
      (fun _ σ hσ => by change ((T.triv _).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _; rw [triv_hom_fst]; exact hσ) k =
      LinearMap.id := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  intro T ψIso
  let β_b : Cochain G Δ[m] (n' + 1) := hornCone G m 0 (n' + 1) b.1
  let β_ιb : Cochain G Δ[r] (n' + 1) := hornCone G r 0 (n' + 1) ((simplicialEM G (n' + 2)).map ι.op b).1
  let δφ : Cocycles G Δ[r] (n' + 1) :=
    ⟨SimplicialEM.cochainMap G (SSet.stdSimplex.map ι) (n' + 1) β_b - β_ιb, by
      change SimplicialEM.coboundary G Δ[r] (n' + 1) _ = 0
      rw [map_sub, ← SimplicialEM.cochainMap_coboundary, rat_coboundary_hornCone G (n' + 1) b,
        rat_coboundary_hornCone G (n' + 1) ((simplicialEM G (n' + 2)).map ι.op b)]
      exact sub_self _⟩
  let φ : Δ[r] ⟶ simplicialEM G (n' + 1) := (simplicialEMHomEquivCocycles G Δ[r] (n' + 1)).symm δφ
  let Hφ : Δ[r] ⊗ Δ[1] ⟶ simplicialEM G (n' + 1) := ratEmSimplexNullHomotopy G n' r φ
  let H : (Δ[r] ⊗ simplicialEM G (n' + 1)) ⊗ Δ[1] ⟶ Δ[r] ⊗ simplicialEM G (n' + 1) :=
    { app := fun q => TypeCat.ofHom fun z =>
        (z.1.1, ⟨z.1.2.1 + (Hφ.app q (z.1.1, z.2)).1, by
          change SimplicialEM.coboundary G Δ[q.unop.len] (n' + 1) _ = 0
          rw [map_add, show SimplicialEM.coboundary G _ _ z.1.2.1 = 0 from z.1.2.2,
            show SimplicialEM.coboundary G _ _ (Hφ.app q (z.1.1, z.2)).1 = 0 from (Hφ.app q (z.1.1, z.2)).2,
            add_zero]⟩)
      naturality := fun q₁ _ f => by
        ext z; apply Prod.ext rfl; apply Subtype.ext; funext τ
        have hnat := ConcreteCategory.congr_hom (Hφ.naturality f) ((z.1.1, z.2) : (Δ[r] ⊗ Δ[1]).obj q₁)
        have hnat' : (Hφ.app _ ((Δ[r] ⊗ Δ[1]).map f ((z.1.1, z.2) : (Δ[r] ⊗ Δ[1]).obj q₁))).1 τ =
            ((simplicialEM G (n' + 1)).map f (Hφ.app q₁ ((z.1.1, z.2) : (Δ[r] ⊗ Δ[1]).obj q₁))).1 τ :=
          congrFun (congrArg Subtype.val hnat) τ
        exact congrArg (fun v => z.1.2.1 ((SSet.stdSimplex.map f.unop).app (op ⦋n' + 1⦌) τ) + v) hnat' }
  have hH0 : SSet.ι₀ ≫ H = ψIso.hom := CartesianMonoidalCategory.hom_ext _ _ (by ext q z; rfl) (by
    ext q z; apply Subtype.ext; funext τ
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app (ratEmSimplexNullHomotopy_h0 G n' r φ) q) z.1
    have h0' : (Hφ.app q ((z.1, ((SSet.ι₀ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ =
        (φ.app q z.1).1 τ := congrFun (congrArg Subtype.val h0) τ
    have hφ : (φ.app q z.1).1 τ = SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map ι).app q z.1))) (n' + 1) β_b τ -
        SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1) β_ιb τ := by
      change (SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1)
          (SimplicialEM.cochainMap G (SSet.stdSimplex.map ι) (n' + 1) β_b - β_ιb)) τ = _
      rw [map_sub, Pi.sub_apply]; rfl
    show z.2.1 τ + (Hφ.app q ((z.1, ((SSet.ι₀ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ =
      (z.2.1 τ + SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map ι).app q z.1))) (n' + 1) β_b τ) -
        SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1) β_ιb τ
    rw [h0', hφ, add_sub_assoc])
  have hH1 : SSet.ι₁ ≫ H = 𝟙 (Δ[r] ⊗ simplicialEM G (n' + 1)) := CartesianMonoidalCategory.hom_ext _ _ (by ext q z; rfl) (by
    ext q z; apply Subtype.ext; funext τ
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (ratEmSimplexNullHomotopy_h1 G n' r φ) q) z.1
    have h1' : (Hφ.app q ((z.1, ((SSet.ι₁ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ = 0 :=
      congrFun (congrArg Subtype.val h1) τ
    show z.2.1 τ + (Hφ.app q ((z.1, ((SSet.ι₁ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ = z.2.1 τ
    rw [h1', add_zero])
  have hid := ratNormRelCohomologyMap_eq_of_homotopy (A := prodSubcomplex (SSet.boundary r) (simplicialEM G (n' + 1)))
    (B := prodSubcomplex (SSet.boundary r) (simplicialEM G (n' + 1)))
    (hf := fun _ σ hσ => by change ((T.triv _).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _; rw [triv_hom_fst]; exact hσ)
    (hg := fun _ _ hσ => hσ) H hH0 hH1 (fun _ _ hσ => hσ) k
  rw [hid]; exact LinearMap.ext fun u => Quotient.inductionOn' u fun _ => rfl

/-- Non-vacuous sanity check: `H^1(W K(ℤ, 1); ℚ) = 0` and `H^0(W K(ℤ, 1); ℚ) ≃ₗ[ℚ] ℚ`. -/
theorem rationalHomotopyAndMonodromy_sanity :
    Subsingleton (RatCohomology (simplicialEMPath ℤ 1) 1) ∧
    (emPath_ratH0_equiv ℤ 1 (ratCohomologyOne (simplicialEMPath ℤ 1)) = 1) :=
  ⟨emPath_ratContractible ℤ 1 0, rfl⟩

end SymmetryPhysics.Topology.GeometricBordism.RationalSerre
