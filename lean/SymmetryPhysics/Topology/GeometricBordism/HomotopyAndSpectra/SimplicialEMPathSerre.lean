/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMLoopFibration
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SimplicialRelKunneth
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.TransgressionSteenrod

/-!
# Serre Fibration, Contractibility, Trivial Monodromy, and Transgression for `W K(G, n) → K(G, n+1)`

Establishes the simplicial Serre spectral sequence inputs for the path–loop fibration
`emPathFibration G n : W K(G, n) ⟶ K(G, n + 1)` for every abelian group `G` and `n : ℕ`:

1. **Relative homotopy invariance (`normRelCohomologyMap_eq_of_homotopy`):** any simplicial
   homotopy of pairs `H : (S ⊗ Δ[1], A ⊗ Δ[1]) ⟶ (T, B)` induces equal maps on
   `NormRelCohomology`, via `prismHomotopy_identity` and `normRetract`.
2. **Simplex-trivial fibration & contractibility (`emPathTrivialFibration`, `emPath_contractible`,
   `emPath_H0_equiv`):** `W K(G, n) ⟶ K(G, n + 1)` is simplex-trivial with fiber `K(G, n)` via
   `hornCone G`, and `W K(G, n)` has acyclic mod-2 cohomology (`H^{m+1} = 0`, `H^0 ≃ₗ 𝔽₂`).
3. **Trivial monodromy (`emPath_transition_relCohomology_id`):** for every abelian group `G` and
   every `n ≥ 1`, every simplex-transition automorphism of `emPathTrivialFibration G n` is
   relatively homotopic to `𝟙 (Δ[r] ⊗ K(G, n))` and therefore acts as the identity on
   `NormRelCohomology (Δ[r] ⊗ K(G, n)) (∂Δ[r] ⊗ K(G, n)) (q + r)`.
4. **Fundamental class transgression (`emFundClass`, `emFundClass_transgressive`):** for every
   `n : ℕ`, the fundamental class `ι_n ∈ H^n(K(ℤ/2, n); 𝔽₂)` transgresses to `ι_{n+1}` in
   `emPathFibration (ZMod 2) n`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre

/-! ### 1. Relative Homotopy Invariance of `NormRelCohomology` and Absolute Homotopy Invariance -/

private lemma normRetract_mem_rel_sub {S : SSet.{0}} (A : S.Subcomplex) (n : ℕ)
    {α : Mod2Cochain S n} (hα : ∀ σ ∈ A.obj (op ⦋n⦌), α σ = 0) :
    normRetract S n α ∈ NormRelCochain S A n := by
  intro σ hσ
  have hnat := normRetract_natural A.ι n α
  rw [show Mod2CapProduct.cochainMap A.ι n α = 0 from funext fun x => hα x.1 x.2, map_zero] at hnat
  exact congrFun (congrArg Subtype.val hnat) ⟨σ, hσ⟩

private lemma prismHomotopy_zmod2_coboundary (S : SSet.{0}) (m : ℕ) (η : Mod2Cochain (S ⊗ Δ[1]) (m + 1)) :
    Mod2CapProduct.coboundary S m (prismHomotopy (ZMod 2) S m η) +
      prismHomotopy (ZMod 2) S (m + 1) (Mod2CapProduct.coboundary (S ⊗ Δ[1]) (m + 1) η) =
    Mod2CapProduct.cochainMap SSet.ι₁ (m + 1) η - Mod2CapProduct.cochainMap SSet.ι₀ (m + 1) η := by
  have h := prismHomotopy_identity (ZMod 2) S m η
  rw [coboundary_zmod2_eq S m, coboundary_zmod2_eq (S ⊗ Δ[1]) (m + 1)] at h
  exact h

/-- **Relative homotopy invariance on `NormRelCohomology`:** if `H : S ⊗ Δ[1] ⟶ T` is a homotopy
from `f` to `g` sending `A ⊗ Δ[1]` into `B`, then `f` and `g` induce the same map on
`NormRelCohomology`. -/
theorem normRelCohomologyMap_eq_of_homotopy {S T : SSet.{0}} {A : S.Subcomplex} {B : T.Subcomplex}
    {f g : S ⟶ T}
    (hf : ∀ k (σ : S _⦋k⦌), σ ∈ A.obj (op ⦋k⦌) → f.app (op ⦋k⦌) σ ∈ B.obj (op ⦋k⦌))
    (hg : ∀ k (σ : S _⦋k⦌), σ ∈ A.obj (op ⦋k⦌) → g.app (op ⦋k⦌) σ ∈ B.obj (op ⦋k⦌))
    (H : S ⊗ Δ[1] ⟶ T) (hH0 : SSet.ι₀ ≫ H = f) (hH1 : SSet.ι₁ ≫ H = g)
    (hHA : ∀ k (σ : (S ⊗ Δ[1]) _⦋k⦌), σ.1 ∈ A.obj (op ⦋k⦌) → H.app (op ⦋k⦌) σ ∈ B.obj (op ⦋k⦌))
    (n : ℕ) :
    normRelCohomologyMap f hf n = normRelCohomologyMap g hg n := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  cases n with
  | zero =>
    rw [normRelCoboundaries, Submodule.mem_bot]
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext σ
    change c.1.1.1 (f.app (op ⦋0⦌) σ) - c.1.1.1 (g.app (op ⦋0⦌) σ) = 0
    have hcoc : Mod2CapProduct.coboundary T 0 c.1.1.1 = 0 := congrArg (fun z => z.1.1) c.2
    let τ : (S ⊗ Δ[1]) _⦋1⦌ := (S.σ 0 σ, SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))
    have hd := congrFun (by rw [← Mod2CapProduct.cochainMap_coboundary, hcoc, map_zero] :
      Mod2CapProduct.coboundary (S ⊗ Δ[1]) 0 (Mod2CapProduct.cochainMap H 0 c.1.1.1) = 0) τ
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two] at hd
    have hδ0 : (S ⊗ Δ[1]).δ 0 τ = (SSet.ι₁ (X := S)).app (op ⦋0⦌) σ := by
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := (0 : Fin 1))) σ
      · apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
    have hδ1 : (S ⊗ Δ[1]).δ 1 τ = (SSet.ι₀ (X := S)).app (op ⦋0⦌) σ := by
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := (0 : Fin 1))) σ
      · apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
    have hf0 : H.app (op ⦋0⦌) ((SSet.ι₀ (X := S)).app (op ⦋0⦌) σ) = f.app (op ⦋0⦌) σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH0 (op ⦋0⦌)) σ
    have hg0 : H.app (op ⦋0⦌) ((SSet.ι₁ (X := S)).app (op ⦋0⦌) σ) = g.app (op ⦋0⦌) σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH1 (op ⦋0⦌)) σ
    change c.1.1.1 (H.app (op ⦋0⦌) ((S ⊗ Δ[1]).δ 0 τ)) + c.1.1.1 (H.app (op ⦋0⦌) ((S ⊗ Δ[1]).δ 1 τ)) = 0 at hd
    rw [hδ0, hδ1, hf0, hg0] at hd
    rw [zmod2_sub_eq_add, add_comm]; exact hd
  | succ m =>
    let η : Mod2Cochain (S ⊗ Δ[1]) (m + 1) := Mod2CapProduct.cochainMap H (m + 1) c.1.1.1
    let μRaw : Mod2Cochain S m := prismHomotopy (ZMod 2) S m η
    have hμ_van : ∀ σ ∈ A.obj (op ⦋m⦌), μRaw σ = 0 := fun σ hσ => by
      change ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • c.1.1.1 (H.app (op ⦋m + 1⦌) (S.σ k σ, _)) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [c.1.2 _ (hHA (m + 1) (S.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc)
        (show S.σ k σ ∈ A.obj (op ⦋m + 1⦌) from A.map (SimplexCategory.σ k).op hσ)), smul_zero]
    let μ : NormRelCochain S A m := ⟨normRetract S m μRaw, normRetract_mem_rel_sub A m hμ_van⟩
    refine ⟨μ, Subtype.ext <| Subtype.ext <| Subtype.ext ?_⟩
    have hid := prismHomotopy_zmod2_coboundary S m η
    have hdη : Mod2CapProduct.coboundary (S ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary T (m + 1) c.1.1.1 = 0 from
        congrArg (fun z => z.1.1) c.2, map_zero]
    rw [hdη, map_zero, add_zero] at hid
    have h1 : Mod2CapProduct.cochainMap SSet.ι₁ (m + 1) η = Mod2CapProduct.cochainMap g (m + 1) c.1.1.1 := by
      rw [← hH1]; rfl
    have h0 : Mod2CapProduct.cochainMap SSet.ι₀ (m + 1) η = Mod2CapProduct.cochainMap f (m + 1) c.1.1.1 := by
      rw [← hH0]; rfl
    rw [h1, h0] at hid
    have hret := congrArg Subtype.val (normRetract_coboundary S m μRaw)
    change (normCoboundary S m (normRetract S m μRaw)).1 = (normCochainMap f (m + 1) c.1.1 - normCochainMap g (m + 1) c.1.1).1
    rw [← hret, hid]
    have hswap : Mod2CapProduct.cochainMap g (m + 1) c.1.1.1 - Mod2CapProduct.cochainMap f (m + 1) c.1.1.1 =
        (normCochainMap f (m + 1) c.1.1 - normCochainMap g (m + 1) c.1.1).1 := funext fun σ => by
      show c.1.1.1 (g.app (op ⦋m + 1⦌) σ) - c.1.1.1 (f.app (op ⦋m + 1⦌) σ) =
        c.1.1.1 (f.app (op ⦋m + 1⦌) σ) - c.1.1.1 (g.app (op ⦋m + 1⦌) σ)
      rw [zmod2_sub_eq_add, zmod2_sub_eq_add, add_comm]
    rw [hswap]
    exact congrArg Subtype.val (normRetract_of_norm S (m + 1) (normCochainMap f (m + 1) c.1.1 - normCochainMap g (m + 1) c.1.1))

/-- Absolute homotopy invariance on `Mod2CapProduct.Cohomology`: homotopic maps induce equal
maps on mod-2 cohomology. -/
theorem cohomologyMap_eq_of_homotopy {S T : SSet.{0}} {f g : S ⟶ T} (H : SSet.Homotopy f g) (n : ℕ) :
    Mod2CapProduct.cohomologyMap f n = Mod2CapProduct.cohomologyMap g n := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  cases n with
  | zero =>
    rw [Mod2CapProduct.coboundaries, Submodule.mem_bot]
    apply Subtype.ext; funext σ
    change c.1 (f.app (op ⦋0⦌) σ) - c.1 (g.app (op ⦋0⦌) σ) = 0
    let τ : (S ⊗ Δ[1]) _⦋1⦌ := (S.σ 0 σ, SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))
    have hd := congrFun (by rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary T 0 c.1 = 0 from c.2, map_zero] :
      Mod2CapProduct.coboundary (S ⊗ Δ[1]) 0 (Mod2CapProduct.cochainMap H.h 0 c.1) = 0) τ
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two] at hd
    have hδ0 : (S ⊗ Δ[1]).δ 0 τ = (SSet.ι₁ (X := S)).app (op ⦋0⦌) σ := by
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := (0 : Fin 1))) σ
      · apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
    have hδ1 : (S ⊗ Δ[1]).δ 1 τ = (SSet.ι₀ (X := S)).app (op ⦋0⦌) σ := by
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := (0 : Fin 1))) σ
      · apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
    have hf0 : H.h.app (op ⦋0⦌) ((SSet.ι₀ (X := S)).app (op ⦋0⦌) σ) = f.app (op ⦋0⦌) σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋0⦌)) σ
    have hg0 : H.h.app (op ⦋0⦌) ((SSet.ι₁ (X := S)).app (op ⦋0⦌) σ) = g.app (op ⦋0⦌) σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋0⦌)) σ
    change c.1 (H.h.app (op ⦋0⦌) ((S ⊗ Δ[1]).δ 0 τ)) + c.1 (H.h.app (op ⦋0⦌) ((S ⊗ Δ[1]).δ 1 τ)) = 0 at hd
    rw [hδ0, hδ1, hf0, hg0] at hd
    rw [zmod2_sub_eq_add, add_comm]; exact hd
  | succ m =>
    let η : Mod2Cochain (S ⊗ Δ[1]) (m + 1) := Mod2CapProduct.cochainMap H.h (m + 1) c.1
    refine ⟨prismHomotopy (ZMod 2) S m η, Subtype.ext ?_⟩
    have hid := prismHomotopy_zmod2_coboundary S m η
    have hdη : Mod2CapProduct.coboundary (S ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary T (m + 1) c.1 = 0 from c.2, map_zero]
    rw [hdη, map_zero, add_zero] at hid
    have h1 : Mod2CapProduct.cochainMap SSet.ι₁ (m + 1) η = Mod2CapProduct.cochainMap g (m + 1) c.1 := by rw [← H.h₁]; rfl
    have h0 : Mod2CapProduct.cochainMap SSet.ι₀ (m + 1) η = Mod2CapProduct.cochainMap f (m + 1) c.1 := by rw [← H.h₀]; rfl
    rw [h1, h0] at hid
    change Mod2CapProduct.coboundary S m (prismHomotopy (ZMod 2) S m η) =
      Mod2CapProduct.cochainMap f (m + 1) c.1 - Mod2CapProduct.cochainMap g (m + 1) c.1
    rw [hid]; funext σ
    show c.1 (g.app (op ⦋m + 1⦌) σ) - c.1 (f.app (op ⦋m + 1⦌) σ) =
      c.1 (f.app (op ⦋m + 1⦌) σ) - c.1 (g.app (op ⦋m + 1⦌) σ)
    rw [zmod2_sub_eq_add, zmod2_sub_eq_add, add_comm]

/-! ### 2. Simplex-Trivial Fibration and Contractibility for `W K(G, n) ⟶ K(G, n + 1)` -/

section GeneralEMPath

variable (G : Type) [AddCommGroup G]

private lemma coboundary_hornCone_gen (n : ℕ) {r : ℕ} (σ : (simplicialEM G (n + 1)) _⦋r⦌) :
    SimplicialEM.coboundary G Δ[r] n (hornCone G r 0 n σ.1) = σ.1 := by
  have h := hornCone_homotopy G r 0 n σ.1
  rwa [show SimplicialEM.coboundary G Δ[r] (n + 1) σ.1 = 0 from σ.2, map_zero, add_zero] at h

/-- `emPathFibration G n : W K(G, n) ⟶ K(G, n + 1)` is a `SimplexTrivialFibration` with fiber
`K(G, n)` for every abelian group `G` and every `n : ℕ`. -/
def emPathTrivialFibration (n : ℕ) :
    SimplexTrivialFibration (emPathFibration G n) (simplicialEM G n) where
  triv {r} σ :=
    let β₀ : Cochain G Δ[r] n := hornCone G r 0 n σ.1
    { hom :=
        { app := fun q => TypeCat.ofHom fun x =>
            let a : Cochain G Δ[q.unop.len] n := x.1.1
            let b : Cochain G Δ[q.unop.len] n :=
              SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x.1.2)) n β₀
            (x.1.2, ⟨a - b, by
              change SimplicialEM.coboundary G Δ[q.unop.len] n (a - b) = 0
              rw [map_sub, ← SimplicialEM.cochainMap_coboundary, coboundary_hornCone_gen G n σ]
              have hx := congrArg Subtype.val x.2
              change SimplicialEM.coboundary G Δ[q.unop.len] n a =
                SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x.1.2)) (n + 1) σ.1 at hx
              rw [hx, sub_self]⟩)
          naturality := fun _ _ f => by
            ext x; apply Prod.ext rfl; apply Subtype.ext; funext τ
            change x.1.1 ((SSet.stdSimplex.map f.unop).app (op ⦋n⦌) τ) -
                SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} (Δ[r].map f x.1.2))) n β₀ τ =
              x.1.1 ((SSet.stdSimplex.map f.unop).app (op ⦋n⦌) τ) -
                SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x.1.2)) n β₀ ((SSet.stdSimplex.map f.unop).app (op ⦋n⦌) τ)
            congr 1 }
      inv :=
        { app := fun q => TypeCat.ofHom fun y =>
            ⟨(y.2.1 + SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} y.1)) n β₀, y.1), by
              apply Subtype.ext; change SimplicialEM.coboundary G Δ[q.unop.len] n _ = _
              rw [map_add, show SimplicialEM.coboundary G Δ[q.unop.len] n y.2.1 = 0 from y.2.2, zero_add,
                ← SimplicialEM.cochainMap_coboundary, coboundary_hornCone_gen G n σ]; rfl⟩
          naturality := fun _ _ f => by
            ext y; apply Subtype.ext; apply Prod.ext _ rfl; funext τ
            change y.2.1 ((SSet.stdSimplex.map f.unop).app (op ⦋n⦌) τ) +
                SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} (Δ[r].map f y.1))) n β₀ τ =
              (y.2.1 + SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} y.1)) n β₀) ((SSet.stdSimplex.map f.unop).app (op ⦋n⦌) τ)
            simp only [Pi.add_apply, SimplicialEM.cochainMap_apply]; congr 1 }
      hom_inv_id := by
        ext q x; rcases x with ⟨⟨x1, x2⟩, _⟩; apply Subtype.ext
        exact Prod.ext (funext fun τ => by
          change (x1 τ - SimplicialEM.cochainMap G _ n β₀ τ) + SimplicialEM.cochainMap G _ n β₀ τ = x1 τ
          exact sub_add_cancel _ _) rfl
      inv_hom_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by ext q y; rfl) ?_
        ext q y; apply Subtype.ext; funext τ
        change (y.2.1 τ + SimplicialEM.cochainMap G _ n β₀ τ) - SimplicialEM.cochainMap G _ n β₀ τ = y.2.1 τ
        exact add_sub_cancel_right _ _ }
  triv_fst _ := rfl

lemma fiberIncl_emPath_eq (n : ℕ) :
    fiberIncl (emPathTrivialFibration G n) (simplicialEMBase G (n + 1)) = emPathFiberIncl G n := by
  ext q γ; funext τ
  change γ.1 τ + SimplicialEM.cochainMap G _ n (hornCone G 0 0 n 0) τ = γ.1 τ
  rw [map_zero, map_zero, Pi.zero_apply, add_zero]

/-- **Contractibility of `W K(G, n)`:** `H^{m+1}(W K(G, n); 𝔽₂) = 0` for every `G`, `n`, `m`. -/
theorem emPath_contractible (n m : ℕ) :
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEMPath G n) (m + 1)) := by
  have heq := cohomologyMap_eq_of_homotopy (simplicialEMPath_contractible G n) (m + 1)
  have hconst : Mod2CapProduct.cohomologyMap (SSet.const (simplicialEMPathBase G n) :
      simplicialEMPath G n ⟶ simplicialEMPath G n) (m + 1) = 0 := by
    let p0 : simplicialEMPath G n ⟶ Δ[0] :=
      { app := fun _ => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const _ ⦋0⦌ 0)
        naturality := fun _ _ _ => rfl }
    let i0 : Δ[0] ⟶ simplicialEMPath G n := SSet.const (simplicialEMPathBase G n)
    have hfac : (SSet.const (simplicialEMPathBase G n) : simplicialEMPath G n ⟶ simplicialEMPath G n) = p0 ≫ i0 := by
      ext q σ; rfl
    have hcomp : ∀ z, Mod2CapProduct.cohomologyMap (p0 ≫ i0) (m + 1) z =
        Mod2CapProduct.cohomologyMap p0 (m + 1) (Mod2CapProduct.cohomologyMap i0 (m + 1) z) := fun z =>
      Quotient.inductionOn' z fun _ => rfl
    have hsub : Subsingleton (Mod2CapProduct.Cohomology Δ[0] (m + 1)) := by
      refine ⟨fun u v => ?_⟩
      have hz : ∀ w : Mod2CapProduct.Cohomology Δ[0] (m + 1), w = 0 := fun w =>
        Quotient.inductionOn' w fun α => (Submodule.Quotient.mk_eq_zero _).mpr
          ⟨hornCone (ZMod 2) 0 0 m α.1, Subtype.ext <| by
            have hh := hornCone_homotopy (ZMod 2) 0 0 m α.1
            rw [coboundary_zmod2_eq, coboundary_zmod2_eq, show Mod2CapProduct.coboundary Δ[0] (m + 1) α.1 = 0 from α.2,
              map_zero, add_zero] at hh; exact hh⟩
      rw [hz u, hz v]
    refine LinearMap.ext fun z => ?_
    rw [hfac, hcomp, Subsingleton.elim (Mod2CapProduct.cohomologyMap i0 (m + 1) z) 0, map_zero]; rfl
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Mod2CapProduct.Cohomology (simplicialEMPath G n) (m + 1), w = 0 := fun w => by
    have h1 := LinearMap.congr_fun heq w
    have hid : Mod2CapProduct.cohomologyMap (𝟙 (simplicialEMPath G n)) (m + 1) w = w :=
      Quotient.inductionOn' w fun _ => rfl
    rw [hid, hconst, LinearMap.zero_apply] at h1
    exact h1
  rw [h0 u, h0 v]

/-- `H^0(W K(G, n); 𝔽₂) ≃ₗ[ZMod 2] ZMod 2` via evaluation at the basepoint `0`. -/
def emPath_H0_equiv (n : ℕ) :
    Mod2CapProduct.Cohomology (simplicialEMPath G n) 0 ≃ₗ[ZMod 2] ZMod 2 :=
  LinearEquiv.ofBijective (evalAtBasepoint (simplicialEMPathBase G n))
    ⟨fun x y h => by
      have heq := cohomologyMap_eq_of_homotopy (simplicialEMPath_contractible G n) 0
      have hconst : ∀ z : Mod2CapProduct.Cohomology (simplicialEMPath G n) 0,
          z = evalAtBasepoint (simplicialEMPathBase G n) z • Mod2CapProduct.cohomologyOne (simplicialEMPath G n) := fun z =>
        Quotient.inductionOn' z fun α => by
          have h1 := LinearMap.congr_fun heq (Mod2CapProduct.cohomologyMk _ 0 α)
          have hid : Mod2CapProduct.cohomologyMap (𝟙 (simplicialEMPath G n)) 0 (Mod2CapProduct.cohomologyMk _ 0 α) =
              Mod2CapProduct.cohomologyMk _ 0 α := rfl
          rw [hid] at h1
          change Mod2CapProduct.cohomologyMk (simplicialEMPath G n) 0 α = _
          rw [h1]; change Mod2CapProduct.cohomologyMk _ 0 _ = α.1 (simplicialEMPathBase G n) • Mod2CapProduct.cohomologyMk _ 0 _
          rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
          change α.1 ((SSet.const (simplicialEMPathBase G n)).app (op ⦋0⦌) σ) = α.1 (simplicialEMPathBase G n) * 1
          rw [mul_one]; rfl
      rw [hconst x, hconst y, h],
     fun c => ⟨c • Mod2CapProduct.cohomologyOne (simplicialEMPath G n), by
       rw [map_smul]; change c * 1 = c; rw [mul_one]⟩⟩

/-! ### 3. Trivial Monodromy for `emPathTrivialFibration G n` (`n ≥ 1`) -/

/-- Every morphism `φ : Δ[r] ⟶ K(G, m + 1)` is simplicially null-homotopic to `const 0`,
constructed explicitly by `δ(if t 0 = 0 then hornCone G r 0 m φ else 0)`. -/
private def emSimplexNullHomotopy (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    Δ[r] ⊗ Δ[1] ⟶ simplicialEM G (m + 1) :=
  let α : Cocycles G Δ[r] (m + 1) := simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ
  let η : Cochain G Δ[r] m := hornCone G r 0 m α.1
  let β : Cochain G (Δ[r] ⊗ Δ[1]) m := fun p => if p.2 0 = 0 then η p.1 else 0
  (simplicialEMHomEquivCocycles G (Δ[r] ⊗ Δ[1]) (m + 1)).symm
    ⟨SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m β, coboundary_coboundary G _ m β⟩

private lemma emSimplexNullHomotopy_h0 (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    SSet.ι₀ ≫ emSimplexNullHomotopy G m r φ = φ := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (m + 1)).injective
  apply Subtype.ext
  rw [simplicialEMHomEquivCocycles_natural, emSimplexNullHomotopy, AddEquiv.apply_symm_apply]
  change SimplicialEM.cochainMap G SSet.ι₀ (m + 1) (SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m _) = _
  rw [SimplicialEM.cochainMap_coboundary]
  have hβ0 : SimplicialEM.cochainMap G SSet.ι₀ m
      (fun p : (Δ[r] ⊗ Δ[1]) _⦋m⦌ => if p.2 0 = 0 then hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 p.1 else 0) =
      hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 := by
    funext s
    have h0 : ((SSet.ι₀ (X := Δ[r])).app (op ⦋m⦌) s).2 0 = 0 := by
      change (SSet.stdSimplex.objMk₁.{0} (Fin.last (m + 1))) 0 = 0
      rw [SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (Fin.castSucc_lt_last (0 : Fin (m + 1)))]
    rw [SimplicialEM.cochainMap_apply, if_pos h0]; rfl
  rw [hβ0]
  have hh := hornCone_homotopy G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1
  rwa [show SimplicialEM.coboundary G Δ[r] (m + 1) (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 = 0 from
    (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).2, map_zero, add_zero] at hh

private lemma emSimplexNullHomotopy_h1 (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    SSet.ι₁ ≫ emSimplexNullHomotopy G m r φ = SSet.const (simplicialEMBase G (m + 1)) := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (m + 1)).injective
  apply Subtype.ext
  rw [simplicialEMHomEquivCocycles_natural, emSimplexNullHomotopy, AddEquiv.apply_symm_apply]
  change SimplicialEM.cochainMap G SSet.ι₁ (m + 1) (SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m _) = _
  rw [SimplicialEM.cochainMap_coboundary]
  have hβ1 : SimplicialEM.cochainMap G SSet.ι₁ m
      (fun p : (Δ[r] ⊗ Δ[1]) _⦋m⦌ => if p.2 0 = 0 then hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 p.1 else 0) = 0 := by
    funext s
    have h1 : ((SSet.ι₁ (X := Δ[r])).app (op ⦋m⦌) s).2 0 = 1 := by
      change (SSet.stdSimplex.objMk₁.{0} (0 : Fin (m + 2))) 0 = 1
      rw [SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (Fin.zero_le _)]
    rw [SimplicialEM.cochainMap_apply, if_neg (by rw [h1]; decide)]; rfl
  rw [hβ1, map_zero]; rfl

/-- **Trivial mod-2 monodromy of `emPathTrivialFibration G n` (`n ≥ 1`):** every simplex-transition
automorphism `ψIso = mapPullbackIso T b ι ≫ T.triv (B.map ι.op b)` on `Δ[r] ⊗ K(G, n)` induces
the identity on `NormRelCohomology (Δ[r] ⊗ K(G, n)) (∂Δ[r] ⊗ K(G, n)) k` for every `k : ℕ`. -/
theorem emPath_transition_relCohomology_id (n : ℕ) (hn : 1 ≤ n) {r m : ℕ}
    (b : (simplicialEM G (n + 1)) _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) (k : ℕ) :
    let T := emPathTrivialFibration G n
    let ψIso := (mapPullbackIso T b ι).trans (T.triv ((simplicialEM G (n + 1)).map ι.op b))
    normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) (simplicialEM G n))
      (A₂ := prodSubcomplex (SSet.boundary r) (simplicialEM G n)) ψIso.hom
      (fun _ σ hσ => by
        change ((T.triv ((simplicialEM G (n + 1)).map ι.op b)).hom.app _
          ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
        rw [triv_hom_fst]; exact hσ) k = LinearMap.id := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  intro T ψIso
  let β_b : Cochain G Δ[m] (n' + 1) := hornCone G m 0 (n' + 1) b.1
  let β_ιb : Cochain G Δ[r] (n' + 1) := hornCone G r 0 (n' + 1) ((simplicialEM G (n' + 2)).map ι.op b).1
  let δφ : Cocycles G Δ[r] (n' + 1) :=
    ⟨SimplicialEM.cochainMap G (SSet.stdSimplex.map ι) (n' + 1) β_b - β_ιb, by
      change SimplicialEM.coboundary G Δ[r] (n' + 1) _ = 0
      rw [map_sub, ← SimplicialEM.cochainMap_coboundary, coboundary_hornCone_gen G (n' + 1) b,
        coboundary_hornCone_gen G (n' + 1) ((simplicialEM G (n' + 2)).map ι.op b)]
      exact sub_self _⟩
  let φ : Δ[r] ⟶ simplicialEM G (n' + 1) := (simplicialEMHomEquivCocycles G Δ[r] (n' + 1)).symm δφ
  let Hφ : Δ[r] ⊗ Δ[1] ⟶ simplicialEM G (n' + 1) := emSimplexNullHomotopy G n' r φ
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
  have hH0 : SSet.ι₀ ≫ H = ψIso.hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext q z; rfl) (by
      ext q z; apply Subtype.ext; funext τ
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app (emSimplexNullHomotopy_h0 G n' r φ) q) z.1
      have h0' : (Hφ.app q ((z.1, ((SSet.ι₀ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ =
          (φ.app q z.1).1 τ := congrFun (congrArg Subtype.val h0) τ
      have hφ : (φ.app q z.1).1 τ =
          (SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map ι).app q z.1))) (n' + 1) β_b τ) -
            SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1) β_ιb τ := by
        change (SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1)
            (SimplicialEM.cochainMap G (SSet.stdSimplex.map ι) (n' + 1) β_b - β_ιb)) τ = _
        rw [map_sub, Pi.sub_apply]; rfl
      show z.2.1 τ + (Hφ.app q ((z.1, ((SSet.ι₀ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ =
        (z.2.1 τ + SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map ι).app q z.1))) (n' + 1) β_b τ) -
          SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1) β_ιb τ
      rw [h0', hφ, add_sub_assoc])
  have hH1 : SSet.ι₁ ≫ H = 𝟙 (Δ[r] ⊗ simplicialEM G (n' + 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext q z; rfl) (by
      ext q z; apply Subtype.ext; funext τ
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (emSimplexNullHomotopy_h1 G n' r φ) q) z.1
      have h1' : (Hφ.app q ((z.1, ((SSet.ι₁ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ = 0 :=
        congrFun (congrArg Subtype.val h1) τ
      show z.2.1 τ + (Hφ.app q ((z.1, ((SSet.ι₁ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app q z).2) : (Δ[r] ⊗ Δ[1]).obj q)).1 τ = z.2.1 τ
      rw [h1', add_zero])
  have hid := normRelCohomologyMap_eq_of_homotopy
    (A := prodSubcomplex (SSet.boundary r) (simplicialEM G (n' + 1)))
    (B := prodSubcomplex (SSet.boundary r) (simplicialEM G (n' + 1)))
    (hf := fun _ σ hσ => by
      change ((T.triv ((simplicialEM G (n' + 2)).map ι.op b)).hom.app _
        ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
      rw [triv_hom_fst]; exact hσ)
    (hg := fun _ _ hσ => hσ) H hH0 hH1 (fun _ _ hσ => hσ) k
  rw [hid]
  refine LinearMap.ext fun u => Quotient.inductionOn' u fun c => ?_
  rfl

end GeneralEMPath

/-! ### 4. Fundamental Class `ι_n ∈ H^n(K(ℤ/2, n); 𝔽₂)` and Universal Transgression -/

section KZ2Transgression

/-- Fundamental mod-2 `n`-cocycle on `K(ℤ/2, n)` (`σ ↦ σ(id_n)`). -/
def emFundCocycle (n : ℕ) : Mod2CapProduct.cocycles (simplicialEM (ZMod 2) n) n :=
  cocyclesZMod2Equiv (simplicialEM (ZMod 2) n) n
    (simplicialEMHomEquivCocycles (ZMod 2) (simplicialEM (ZMod 2) n) n (𝟙 (simplicialEM (ZMod 2) n)))

/-- Fundamental cohomology class `ι_n ∈ H^n(K(ℤ/2, n); 𝔽₂)`. -/
def emFundClass (n : ℕ) : Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) n) n :=
  Mod2CapProduct.cohomologyMk (simplicialEM (ZMod 2) n) n (emFundCocycle n)

/-- Canonical isomorphism identifying `K(G, n)` with `fiberSubcomplex (emPathFibration G n) 0`. -/
def emFiberSubcomplexIso (G : Type) [AddCommGroup G] (n : ℕ) :
    simplicialEM G n ≅ (fiberSubcomplex (emPathFibration G n) (simplicialEMBase G (n + 1)) : SSet.{0}) where
  hom :=
    { app := fun q => TypeCat.ofHom fun γ =>
        ⟨(emPathFiberIncl G n).app q γ, by
          change (emPathFibration G n).app q ((emPathFiberIncl G n).app q γ) ∈
            (basepointSubcomplex (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1))).obj q
          rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
          exact ⟨SimplexCategory.const q.unop ⦋0⦌ 0, by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app (emPathFiberIncl_comp_fibration G n) q) γ
            exact h.symm⟩⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun q => TypeCat.ofHom fun x =>
        ⟨x.1, by
          have hx := (SSet.Subcomplex.mem_ofSimplex_obj_iff (simplicialEMBase G (n + 1))
            ((emPathFibration G n).app q x.1)).mp x.2
          rcases hx with ⟨f, hf⟩
          exact congrArg Subtype.val hf.symm⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Universal `n`-cochain on `W K(ℤ/2, n)` (`β ↦ β(id_n)`). -/
def emPathUnivCochain (n : ℕ) : Mod2Cochain (simplicialEMPath (ZMod 2) n) n :=
  fun β => β (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n⦌))

lemma coboundary_emPathUnivCochain (n : ℕ) :
    Mod2CapProduct.coboundary (simplicialEMPath (ZMod 2) n) n (emPathUnivCochain n) =
      Mod2CapProduct.cochainMap (emPathFibration (ZMod 2) n) (n + 1) (emFundCocycle (n + 1)).1 := by
  funext β
  rw [Mod2CapProduct.coboundary_apply]
  change (∑ i : Fin (n + 2), ((simplicialEMPath (ZMod 2) n).δ i β) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n⦌))) =
    (SimplicialEM.coboundary (ZMod 2) (Δ[n + 1] : SSet.{0}) n β) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n + 1⦌))
  rw [coboundary_zmod2_eq (Δ[n + 1] : SSet.{0}) n β]
  change (∑ i : Fin (n + 2), ((simplicialEMPath (ZMod 2) n).δ i β) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n⦌))) =
    ∑ i : Fin (n + 2), β ((Δ[n + 1] : SSet.{0}).δ i (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n + 1⦌)))
  refine Finset.sum_congr rfl fun i _ => congrArg β ?_
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp]
  change SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i) =
    SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i ≫ 𝟙 ⦋n + 1⦌)
  rw [Category.comp_id]

/-- **Universal transgression of the fundamental class:** in `emPathFibration (ZMod 2) n`,
`ι_n ∈ H^n(K(ℤ/2, n); 𝔽₂)` transgresses to `ι_{n+1} ∈ H^{n+1}(K(ℤ/2, n + 1); 𝔽₂)`. -/
theorem emFundClass_transgressive (n : ℕ) :
    IsTransgression (emPathFibration (ZMod 2) n) (simplicialEMBase (ZMod 2) (n + 1)) n
      (Mod2CapProduct.cohomologyMap (emFiberSubcomplexIso (ZMod 2) n).inv n (emFundClass n))
      (emFundClass (n + 1)) := by
  let E := simplicialEMPath (ZMod 2) n
  let B := simplicialEM (ZMod 2) (n + 1)
  let b₀ := simplicialEMBase (ZMod 2) (n + 1)
  let p := emPathFibration (ZMod 2) n
  let F := fiberSubcomplex p b₀
  let B₀ := basepointSubcomplex B b₀
  have hB₀_van : (emFundCocycle (n + 1)).1 ∈ relCochains B B₀ (n + 1) := by
    funext ⟨σ, hσ⟩
    rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ σ).mp hσ with ⟨f, hf⟩
    change σ.1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n + 1⦌)) = 0
    rw [← hf]; rfl
  let yRel : relCocycles B B₀ (n + 1) := ⟨(emFundCocycle (n + 1)).1, hB₀_van, (emFundCocycle (n + 1)).2⟩
  have hy_eq : (relToAbsBasepointEquiv B b₀ n).symm (emFundClass (n + 1)) =
      relCohomologyMk B B₀ (n + 1) yRel :=
    (relToAbsBasepointEquiv B b₀ n).symm_apply_eq.mpr rfl
  unfold IsTransgression
  rw [hy_eq]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  refine ⟨⟨extendZero E F n (Mod2CapProduct.cochainMap F.ι n (emPathUnivCochain n)) - emPathUnivCochain n, by
      change Mod2CapProduct.cochainMap F.ι n _ = 0
      rw [map_sub, cochainMap_extendZero, sub_self]⟩,
    Subtype.ext ?_⟩
  change Mod2CapProduct.coboundary E n (extendZero E F n (Mod2CapProduct.cochainMap F.ι n (emPathUnivCochain n)) - emPathUnivCochain n) =
    Mod2CapProduct.coboundary E n (extendZero E F n (Mod2CapProduct.cochainMap F.ι n (emPathUnivCochain n))) -
      Mod2CapProduct.cochainMap p (n + 1) (emFundCocycle (n + 1)).1
  rw [map_sub, coboundary_emPathUnivCochain]

/-- Non-vacuous sanity check: `W K(ℤ/2, 2)` is acyclic, `emPathTrivialFibration (ZMod 2) 2` has
trivial monodromy, and `ι_2` transgresses to `ι_3`. -/
theorem simplicialEMPathSerre_sanity :
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEMPath (ZMod 2) 2) 3) ∧
    IsTransgression (emPathFibration (ZMod 2) 2) (simplicialEMBase (ZMod 2) 3) 2
      (Mod2CapProduct.cohomologyMap (emFiberSubcomplexIso (ZMod 2) 2).inv 2 (emFundClass 2))
      (emFundClass 3) :=
  ⟨emPath_contractible (ZMod 2) 2 2, emFundClass_transgressive 2⟩

end KZ2Transgression

end SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
