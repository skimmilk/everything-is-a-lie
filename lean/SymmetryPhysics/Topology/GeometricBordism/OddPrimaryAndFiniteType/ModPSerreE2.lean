/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPSerreMul
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMPathSerre

/-!
# Trivial Mod-`p` Monodromy Instances and Multiplicative `E_2` Page Identification

Combines the signed `E_1` differential (`modPE1FunEquiv_d1`) and signed `E_1` product
(`modPE1FunEquiv_mul`) to identify the `E_2` page of `modPSerreDGA p pMap` as a tensor product
over `ZMod p` together with its signed Koszul multiplication:

1. **Trivial mod-`p` monodromy instances:** product fibrations (`hasTrivialModPMonodromyAt_prod`),
   vanishing fiber degrees (`hasTrivialModPMonodromyAt_of_subsingleton`), connected fibers in
   degree `0` (`hasTrivialModPMonodromyAt_zero_of_connected`), and Eilenberg–MacLane path–loop
   fibrations `W K(G, n) ⟶ K(G, n + 1)` (`hasTrivialModPMonodromyAt_emPathFibration`).
2. **Mod-`p` acyclicity of `W K(G, n)` (`emPath_modP_contractible`, `emPath_modP_H0_equiv`).**
3. **Multiplicative `E_2` identification (`modPSerreE2EquivGen`, `modPSerreE2EquivGen_mul`):**
   for prime `p`, finite-dimensional fiber cohomology `H^q(F; 𝔽_p)`, and trivial monodromy at `q`,
   `E_2^{r, q} ≃ₗ[ZMod p] H^r(B; 𝔽_p) ⊗ H^q(F; 𝔽_p)` with pure-tensor product
   `(a₁ ⊗ b₁) · (a₂ ⊗ b₂) = (-1)^(r₁ * q₂) • ((a₁ ⌣ a₂) ⊗ (b₁ ⌣ b₂))`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (ModPNormRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module (ZMod p) (ModPNormRelCohomology p S A n) := Submodule.Quotient.module _

/-! ### 1. Trivial Mod-`p` Monodromy Instances and `W K(G, n)` Contractibility -/

/-- The trivial product fibration `fst : B ⊗ F ⟶ B` has trivial mod-`p` monodromy in every degree. -/
theorem hasTrivialModPMonodromyAt_prod (B F : SSet.{0}) (q : ℕ) :
    HasTrivialModPMonodromyAt p (prodTrivialFibration B F) q := fun _ _ _ _ =>
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

/-- Any degree `q` with vanishing fiber cohomology trivially has trivial mod-`p` monodromy. -/
theorem hasTrivialModPMonodromyAt_of_subsingleton {E B F : SSet.{0}} {pMap : E ⟶ B}
    (T : SimplexTrivialFibration pMap F) (q : ℕ) (hF : Subsingleton (ModPNormCohomology p F q)) :
    HasTrivialModPMonodromyAt p T q := fun r _ _ _ =>
  LinearMap.ext fun _ => ((modPCrossOmegaEquiv p r q F).symm.toEquiv.subsingleton).elim _ _

/-- Any connected fiber (where `H^0(F; ZMod p)` is spanned by `1`) has trivial mod-`p` monodromy at `q = 0`. -/
theorem hasTrivialModPMonodromyAt_zero_of_connected {E B F : SSet.{0}} {pMap : E ⟶ B}
    (T : SimplexTrivialFibration pMap F)
    (hconn : ∀ u : ModPCohomology p F 0, ∃ c : ZMod p, u = c • modPCohomologyOne p F) :
    HasTrivialModPMonodromyAt p T 0 := fun r m b ι => by
  let ψIso := (mapPullbackIso T b ι).trans (T.triv (B.map ι.op b))
  have hψ_fst : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), (ψIso.hom.app (op ⦋k⦌) σ).1 = σ.1 := fun _ σ => by
    change ((T.triv (B.map ι.op b)).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 = σ.1; rw [triv_hom_fst]; rfl
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := (modPCrossOmegaEquiv p r 0 F).surjective x
  obtain ⟨c, hc⟩ := hconn (modPNormCohomologyEquiv p F 0 v)
  let oneN : modPNormCocycles p F 0 := ⟨⟨modPCochainOne p F, fun _ h => by simp at h⟩, Subtype.ext <| funext fun _ => by
    change ∑ i : Fin 2, (-1 : ZMod p) ^ i.val * 1 = 0; rw [Fin.sum_univ_two]; simp⟩
  have hv : v = c • modPNormCohomologyMk p F 0 oneN := (modPNormCohomologyEquiv p F 0).injective (by rw [map_smul]; exact hc)
  rw [hv, map_smul, map_smul, LinearMap.id_apply]; congr 1
  refine congrArg (modPNormRelCohomologyMk p _ _ (0 + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  change (1 : ZMod p) * (modPOmegaCochain p r).1.1 (Δ[r].map (backFace 0 r).op (ψIso.hom.app (op ⦋0 + r⦌) σ).1) =
    1 * (modPOmegaCochain p r).1.1 (Δ[r].map (backFace 0 r).op σ.1)
  rw [hψ_fst]

private def pEMNullHom (G : Type) [AddCommGroup G] (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    Δ[r] ⊗ Δ[1] ⟶ simplicialEM G (m + 1) :=
  let η : Cochain G Δ[r] m := hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1
  (simplicialEMHomEquivCocycles G (Δ[r] ⊗ Δ[1]) (m + 1)).symm
    ⟨SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m (fun q => if q.2 0 = 0 then η q.1 else 0), coboundary_coboundary G _ m _⟩

private lemma pEMNullHom_h0 (G : Type) [AddCommGroup G] (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    SSet.ι₀ ≫ pEMNullHom G m r φ = φ := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (m + 1)).injective; apply Subtype.ext
  rw [simplicialEMHomEquivCocycles_natural, pEMNullHom, AddEquiv.apply_symm_apply]
  change SimplicialEM.cochainMap G SSet.ι₀ (m + 1) (SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m _) = _
  rw [SimplicialEM.cochainMap_coboundary, show SimplicialEM.cochainMap G SSet.ι₀ m _ =
      hornCone G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1 from funext fun s => by
    have h0 : ((SSet.ι₀ (X := Δ[r])).app (op ⦋m⦌) s).2 0 = 0 := by
      change (SSet.stdSimplex.objMk₁.{0} (Fin.last (m + 1))) 0 = 0
      rw [SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (Fin.castSucc_lt_last (0 : Fin (m + 1)))]
    rw [SimplicialEM.cochainMap_apply, if_pos h0]; rfl]
  have hh := hornCone_homotopy G r 0 m (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).1
  rwa [show SimplicialEM.coboundary G Δ[r] (m + 1) _ = 0 from (simplicialEMHomEquivCocycles G Δ[r] (m + 1) φ).2, map_zero, add_zero] at hh

private lemma pEMNullHom_h1 (G : Type) [AddCommGroup G] (m r : ℕ) (φ : Δ[r] ⟶ simplicialEM G (m + 1)) :
    SSet.ι₁ ≫ pEMNullHom G m r φ = SSet.const (simplicialEMBase G (m + 1)) := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (m + 1)).injective; apply Subtype.ext
  rw [simplicialEMHomEquivCocycles_natural, pEMNullHom, AddEquiv.apply_symm_apply]
  change SimplicialEM.cochainMap G SSet.ι₁ (m + 1) (SimplicialEM.coboundary G (Δ[r] ⊗ Δ[1]) m _) = _
  rw [SimplicialEM.cochainMap_coboundary, show SimplicialEM.cochainMap G SSet.ι₁ m _ = 0 from funext fun s => by
    have h1 : ((SSet.ι₁ (X := Δ[r])).app (op ⦋m⦌) s).2 0 = 1 := by
      change (SSet.stdSimplex.objMk₁.{0} (0 : Fin (m + 2))) 0 = 1
      rw [SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (Fin.zero_le _)]
    rw [SimplicialEM.cochainMap_apply, if_neg (by rw [h1]; decide)]; rfl, map_zero]; rfl

private lemma pCoboundary_hornCone (G : Type) [AddCommGroup G] (n : ℕ) {m : ℕ}
    (σ : (simplicialEM G (n + 1)) _⦋m⦌) :
    SimplicialEM.coboundary G Δ[m] n (hornCone G m 0 n σ.1) = σ.1 := by
  have hh := hornCone_homotopy G m 0 n σ.1
  rwa [show SimplicialEM.coboundary G Δ[m] (n + 1) σ.1 = 0 from σ.2, map_zero, add_zero] at hh

private lemma emPath_transition_homotopy (G : Type) [AddCommGroup G] (n' : ℕ)
    {r m : ℕ} (b : (simplicialEM G ((n' + 1) + 1)) _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) :
    let T := emPathTrivialFibration G (n' + 1)
    let ψIso := (mapPullbackIso T b ι).trans (T.triv ((simplicialEM G ((n' + 1) + 1)).map ι.op b))
    ∃ H : (Δ[r] ⊗ simplicialEM G (n' + 1)) ⊗ Δ[1] ⟶ Δ[r] ⊗ simplicialEM G (n' + 1),
      SSet.ι₀ ≫ H = ψIso.hom ∧ SSet.ι₁ ≫ H = 𝟙 _ ∧
      ∀ k (σ : ((Δ[r] ⊗ simplicialEM G (n' + 1)) ⊗ Δ[1]) _⦋k⦌),
        σ.1.1 ∈ (SSet.boundary r).obj (op ⦋k⦌) → (H.app (op ⦋k⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋k⦌) := by
  intro T ψIso
  let β_b : Cochain G Δ[m] (n' + 1) := hornCone G m 0 (n' + 1) b.1
  let β_ιb : Cochain G Δ[r] (n' + 1) := hornCone G r 0 (n' + 1) ((simplicialEM G ((n' + 1) + 1)).map ι.op b).1
  let δφ : Cocycles G Δ[r] (n' + 1) := ⟨SimplicialEM.cochainMap G (SSet.stdSimplex.map ι) (n' + 1) β_b - β_ιb, by
    change SimplicialEM.coboundary G Δ[r] (n' + 1) _ = 0
    rw [map_sub, ← SimplicialEM.cochainMap_coboundary, pCoboundary_hornCone G (n' + 1) b, pCoboundary_hornCone G (n' + 1) _]; exact sub_self _⟩
  let φ : Δ[r] ⟶ simplicialEM G (n' + 1) := (simplicialEMHomEquivCocycles G Δ[r] (n' + 1)).symm δφ
  let Hφ : Δ[r] ⊗ Δ[1] ⟶ simplicialEM G (n' + 1) := pEMNullHom G n' r φ
  let H : (Δ[r] ⊗ simplicialEM G (n' + 1)) ⊗ Δ[1] ⟶ Δ[r] ⊗ simplicialEM G (n' + 1) :=
    { app := fun k => TypeCat.ofHom fun z => (z.1.1, ⟨z.1.2.1 + (Hφ.app k (z.1.1, z.2)).1, by
        change SimplicialEM.coboundary G Δ[k.unop.len] (n' + 1) _ = 0
        rw [map_add, show SimplicialEM.coboundary G _ _ z.1.2.1 = 0 from z.1.2.2,
          show SimplicialEM.coboundary G _ _ (Hφ.app k (z.1.1, z.2)).1 = 0 from (Hφ.app k (z.1.1, z.2)).2, add_zero]⟩)
      naturality := fun q₁ _ f => by
        ext z; apply Prod.ext rfl; apply Subtype.ext; funext τ
        have hnat := ConcreteCategory.congr_hom (Hφ.naturality f) ((z.1.1, z.2) : (Δ[r] ⊗ Δ[1]).obj q₁)
        exact congrArg (fun v => z.1.2.1 ((SSet.stdSimplex.map f.unop).app (op ⦋n' + 1⦌) τ) + v) (congrFun (congrArg Subtype.val hnat) τ) }
  have hH0 : SSet.ι₀ ≫ H = ψIso.hom := CartesianMonoidalCategory.hom_ext _ _ (by ext _ _; rfl) (by
    ext k z; apply Subtype.ext; funext τ
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app (pEMNullHom_h0 G n' r φ) k) z.1
    have h0' : (Hφ.app k ((z.1, ((SSet.ι₀ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app k z).2) : (Δ[r] ⊗ Δ[1]).obj k)).1 τ = (φ.app k z.1).1 τ :=
      congrFun (congrArg Subtype.val h0) τ
    have hφ : (φ.app k z.1).1 τ =
        SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map ι).app k z.1))) (n' + 1) β_b τ -
          SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1) β_ιb τ := by
      change (SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1)
        (SimplicialEM.cochainMap G (SSet.stdSimplex.map ι) (n' + 1) β_b - β_ιb)) τ = _; rw [map_sub, Pi.sub_apply]; rfl
    show z.2.1 τ + (Hφ.app k ((z.1, ((SSet.ι₀ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app k z).2) : (Δ[r] ⊗ Δ[1]).obj k)).1 τ =
      (z.2.1 τ + SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map ι).app k z.1))) (n' + 1) β_b τ) -
        SimplicialEM.cochainMap G (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} z.1)) (n' + 1) β_ιb τ
    rw [h0', hφ, add_sub_assoc])
  have hH1 : SSet.ι₁ ≫ H = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by ext _ _; rfl) (by
    ext k z; apply Subtype.ext; funext τ
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pEMNullHom_h1 G n' r φ) k) z.1
    have h1' : (Hφ.app k ((z.1, ((SSet.ι₁ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app k z).2) : (Δ[r] ⊗ Δ[1]).obj k)).1 τ = 0 :=
      congrFun (congrArg Subtype.val h1) τ
    show z.2.1 τ + (Hφ.app k ((z.1, ((SSet.ι₁ (X := Δ[r] ⊗ simplicialEM G (n' + 1))).app k z).2) : (Δ[r] ⊗ Δ[1]).obj k)).1 τ = z.2.1 τ
    rw [h1', add_zero])
  exact ⟨H, hH0, hH1, fun _ _ h => h⟩

/-- Every Eilenberg–MacLane path–loop fibration `W K(G, n) ⟶ K(G, n + 1)` (`n ≥ 1`) has trivial
mod-`p` monodromy in every fiber degree `q : ℕ`. -/
theorem hasTrivialModPMonodromyAt_emPathFibration (G : Type) [AddCommGroup G] (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    HasTrivialModPMonodromyAt p (emPathTrivialFibration G n) q := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  intro r m b ι
  obtain ⟨H, hH0, hH1, hHb⟩ := emPath_transition_homotopy G n' b ι
  dsimp only
  have hid := modPNormRelCohomologyMap_eq_of_homotopy p
    (A₁ := modPProdSubcomplex (SSet.boundary r) (simplicialEM G (n' + 1)))
    (A₂ := modPProdSubcomplex (SSet.boundary r) (simplicialEM G (n' + 1)))
    (fun _ σ hσ => by change (((emPathTrivialFibration G (n' + 1)).triv _).hom.app _ ((mapPullbackIso _ b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _; rw [triv_hom_fst]; exact hσ)
    (fun _ _ h => h) H hH0 hH1 hHb (q + r)
  rw [hid]; exact LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

/-- **Mod-`p` contractibility of `W K(G, n)`:** `H^{m+1}(W K(G, n); ZMod p) = 0`. -/
theorem emPath_modP_contractible (G : Type) [AddCommGroup G] (n m : ℕ) :
    Subsingleton (ModPCohomology p (simplicialEMPath G n) (m + 1)) := by
  have heq := modPCohomologyMap_eq_of_homotopy p (simplicialEMPath_contractible G n) (m + 1)
  let p0 : simplicialEMPath G n ⟶ Δ[0] :=
    { app := fun _ => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const _ ⦋0⦌ 0), naturality := fun _ _ _ => rfl }
  let i0 : Δ[0] ⟶ simplicialEMPath G n := SSet.const (simplicialEMPathBase G n)
  have hsub : Subsingleton (ModPCohomology p Δ[0] (m + 1)) := ⟨fun u v => by
    have hz : ∀ w : ModPCohomology p Δ[0] (m + 1), w = 0 := fun w => Quotient.inductionOn' w fun α =>
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨hornCone (ZMod p) 0 0 m α.1, Subtype.ext <| by
        have hh := hornCone_homotopy (ZMod p) 0 0 m α.1
        rw [← modPCoboundary_eq_simp, ← modPCoboundary_eq_simp, show modPCoboundary p Δ[0] (m + 1) α.1 = 0 from α.2, map_zero, add_zero] at hh; exact hh⟩
    rw [hz u, hz v]⟩
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : ModPCohomology p (simplicialEMPath G n) (m + 1), w = 0 := fun w => by
    have h1 := LinearMap.congr_fun heq w
    have hid : modPCohomologyMap p (𝟙 (simplicialEMPath G n)) (m + 1) w = w := Quotient.inductionOn' w fun _ => rfl
    have hfac : modPCohomologyMap p (SSet.const (simplicialEMPathBase G n) : simplicialEMPath G n ⟶ simplicialEMPath G n) (m + 1) w =
        modPCohomologyMap p p0 (m + 1) (modPCohomologyMap p i0 (m + 1) w) := Quotient.inductionOn' w fun _ => rfl
    rw [hid, hfac, hsub.elim (modPCohomologyMap p i0 (m + 1) w) 0, map_zero] at h1; exact h1
  rw [h0 u, h0 v]

/-- `H^0(W K(G, n); ZMod p) ≃ₗ[ZMod p] ZMod p` via evaluation at the basepoint `0`. -/
def emPath_modP_H0_equiv (G : Type) [AddCommGroup G] (n : ℕ) :
    ModPCohomology p (simplicialEMPath G n) 0 ≃ₗ[ZMod p] ZMod p :=
  LinearEquiv.ofBijective (modPEvalAtBasepoint p (simplicialEMPathBase G n))
    ⟨fun x y h => by
      have heq := modPCohomologyMap_eq_of_homotopy p (simplicialEMPath_contractible G n) 0
      have hconst : ∀ z : ModPCohomology p (simplicialEMPath G n) 0,
          z = modPEvalAtBasepoint p (simplicialEMPathBase G n) z • modPCohomologyOne p (simplicialEMPath G n) := fun z =>
        Quotient.inductionOn' z fun α => by
          have h1 := LinearMap.congr_fun heq (modPCohomologyMk p _ 0 α)
          have hid : modPCohomologyMap p (𝟙 (simplicialEMPath G n)) 0 (modPCohomologyMk p _ 0 α) = modPCohomologyMk p _ 0 α := rfl
          rw [hid] at h1; change modPCohomologyMk p _ 0 α = _; rw [h1]
          change modPCohomologyMk p _ 0 _ = α.1 (simplicialEMPathBase G n) • modPCohomologyMk p _ 0 _
          rw [← map_smul]; congr 1; apply Subtype.ext; funext σ; change α.1 (simplicialEMPathBase G n) = α.1 (simplicialEMPathBase G n) * 1; rw [mul_one]
      rw [hconst x, hconst y, h],
     fun c => ⟨c • modPCohomologyOne p (simplicialEMPath G n), by rw [map_smul]; change c * 1 = c; rw [mul_one]⟩⟩

/-! ### 2. Multiplicative `E_2` Page Identification `E_2^{r, q} ≃ₗ H^r(B; 𝔽_p) ⊗ H^q(F; 𝔽_p)` -/

private lemma neg_one_pow_sq (q : ℕ) : (-1 : ZMod p) ^ q * (-1 : ZMod p) ^ q = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma dga_pageCast_diff (C : FilteredModPDGA p) {r p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (x : C.Page r p₁ n₁) :
    C.pageCast r (congrArg (· + r) hp) (congrArg (· + 1) hn) (C.diff r p₁ n₁ x) = C.diff r p₂ n₂ (C.pageCast r hp hn x) := by
  subst hp; subst hn; rfl

section E2Tensor

variable [Fact (Nat.Prime p)]

private def modPBasisCoordEquiv (B : SSet.{0}) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {d : ℕ} (bV : Module.Basis (Fin d) (ZMod p) V) (r : ℕ) :
    (B.nonDegenerate r → V) ≃ₗ[ZMod p] (Fin d → ModPNormCochain p B r) where
  toFun f i := ⟨fun σ => if h : σ ∈ B.nonDegenerate r then bV.repr (f ⟨σ, h⟩) i else 0,
    fun σ hdeg => dif_neg (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not])⟩
  invFun g b := ∑ i : Fin d, (g i).1 b.1 • bV i
  map_add' _ _ := funext fun _ => Subtype.ext <| funext fun σ => by
    by_cases h : σ ∈ B.nonDegenerate r <;> simp [h, map_add]
  map_smul' _ _ := funext fun _ => Subtype.ext <| funext fun σ => by
    by_cases h : σ ∈ B.nonDegenerate r <;> simp [h, map_smul]
  left_inv f := funext fun b => by
    change ∑ i : Fin d, (if h : b.1 ∈ B.nonDegenerate r then bV.repr (f ⟨b.1, h⟩) i else 0) • bV i = f b
    simp only [dif_pos b.2]; exact bV.sum_repr (f b)
  right_inv g := funext fun i => Subtype.ext <| funext fun σ => by
    dsimp only; split_ifs with h
    · simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bV.repr_self]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero])
        (fun hi => absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same, mul_one]
    · exact ((g i).2 σ (by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate])).symm

private lemma modPBasisCoordEquiv_d1 {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) (hT : HasTrivialModPMonodromyAt p T q) {d : ℕ}
    (bV : Module.Basis (Fin d) (ZMod p) (ModPNormCohomology p F q))
    (x : (modPSerreDGA p pMap).E 1 r q) (i : Fin d) :
    modPBasisCoordEquiv p B bV (r + 1) (modPE1FunEquiv p T (r + 1) q ((modPSerreDGA p pMap).dPage 1 r q (Nat.le_add_left 1 q) x)) i =
      (-1 : ZMod p) ^ q • modPNormCoboundary p B r (modPBasisCoordEquiv p B bV r (modPE1FunEquiv p T r q x) i) := by
  apply Subtype.ext; funext σ; by_cases hσ : σ ∈ B.nonDegenerate (r + 1)
  · change (if h : σ ∈ B.nonDegenerate (r + 1) then bV.repr (modPE1FunEquiv p T (r + 1) q _ ⟨σ, h⟩) i else 0) =
      (-1 : ZMod p) ^ q * ∑ j : Fin (r + 2), (-1 : ZMod p) ^ j.val *
        (if h : B.δ j σ ∈ B.nonDegenerate r then bV.repr (modPE1FunEquiv p T r q x ⟨B.δ j σ, h⟩) i else 0)
    rw [dif_pos hσ, modPE1FunEquiv_d1 p T r q hT x ⟨σ, hσ⟩, map_smul, map_sum, Finsupp.coe_smul, Finsupp.coe_finsetSum,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; congr 1
    split_ifs with hj <;> simp
  · have hdeg : σ ∈ B.degenerate (r + 1) := by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    rw [(modPBasisCoordEquiv p B bV (r + 1) _ i).2 σ hdeg]
    change 0 = (-1 : ZMod p) ^ q * (modPNormCoboundary p B r _).1 σ
    rw [(modPNormCoboundary p B r _).2 σ hdeg, mul_zero]

private def modPTensorBasisEquiv (U : Type) [AddCommGroup U] [Module (ZMod p) U]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {d : ℕ} (bV : Module.Basis (Fin d) (ZMod p) V) :
    (Fin d → U) ≃ₗ[ZMod p] U ⊗[ZMod p] V :=
  LinearEquiv.ofLinearMap
    { toFun := fun g => ∑ i : Fin d, g i ⊗ₜ[ZMod p] bV i
      map_add' := fun _ _ => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [TensorProduct.smul_tmul', Finset.smul_sum] }
    (TensorProduct.lift
      { toFun := fun u => { toFun := fun v => fun i => bV.repr v i • u
                            map_add' := fun _ _ => funext fun _ => by simp [map_add, add_smul]
                            map_smul' := fun _ _ => funext fun _ => by simp [map_smul, mul_smul] }
        map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [smul_add]
        map_smul' := fun c u => LinearMap.ext fun v => funext fun i => by change bV.repr v i • (c • u) = c • (bV.repr v i • u); rw [smul_comm] })
    (TensorProduct.ext' fun u v => by
      change ∑ i : Fin d, (bV.repr v i • u) ⊗ₜ[ZMod p] bV i = u ⊗ₜ[ZMod p] v
      simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, bV.sum_repr])
    (LinearMap.ext fun g => funext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, TensorProduct.lift.tmul]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [bV.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij), zero_smul])
        (fun hj => absurd (Finset.mem_univ j) hj), bV.repr_self, Finsupp.single_eq_same, one_smul])

private lemma dga_pageCast_comp (p : ℕ) (C : FilteredModPDGA p) {r s₁ s₂ s₃ n₁ n₂ n₃ : ℕ}
    (hs₁ : s₁ = s₂) (hs₂ : s₂ = s₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (x : C.Page r s₁ n₁) :
    C.pageCast r hs₂ hn₂ (C.pageCast r hs₁ hn₁ x) = C.pageCast r (hs₁.trans hs₂) (hn₁.trans hn₂) x := by
  subst hs₁; subst hs₂; subst hn₁; subst hn₂
  refine Quotient.inductionOn' x fun z => ?_
  change C.pageCast r rfl rfl (C.pageCast r rfl rfl (C.pageMk r _ _ z)) = C.pageCast r rfl rfl (C.pageMk r _ _ z)
  simp only [C.pageCast_mk, FilteredModPDGA.castA, LinearEquiv.refl_apply]

/-- Coordinate equivalence `E_2^{r, q} ≃ₗ (Fin d → ModPNormCohomology p B r)` for a finite basis `bV`. -/
private def modPE2CoordEquiv {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) (hT : HasTrivialModPMonodromyAt p T q) {d : ℕ}
    (bV : Module.Basis (Fin d) (ZMod p) (ModPNormCohomology p F q)) :
    (modPSerreDGA p pMap).E 2 r q ≃ₗ[ZMod p] (Fin d → ModPNormCohomology p B r) := by
  let C := modPSerreDGA p pMap
  let eC (k : ℕ) : C.E 1 k q ≃ₗ[ZMod p] (Fin d → ModPNormCochain p B k) :=
    (modPE1FunEquiv p T k q).trans (modPBasisCoordEquiv p B bV k)
  have hker : ∀ x : C.E 1 r q, x ∈ LinearMap.ker (C.diff 1 r (r + q)) ↔ ∀ i, modPNormCoboundary p B r (eC r x i) = 0 := fun x => by
    rw [LinearMap.mem_ker]; constructor
    · intro hx i
      have hd0 : C.dPage 1 r q (Nat.le_add_left 1 q) x = 0 := by
        change C.pageCast 1 rfl (by omega) (C.diff 1 r (r + q) x) = 0; rw [hx, map_zero]
      have h1 := modPBasisCoordEquiv_d1 p T r q hT bV x i
      rw [hd0, map_zero, map_zero, Pi.zero_apply] at h1
      have h2 := congrArg (fun z => (-1 : ZMod p) ^ q • z) h1.symm
      rw [smul_smul, neg_one_pow_sq p q, one_smul, smul_zero] at h2; exact h2
    · intro hx
      suffices hd0 : C.dPage 1 r q (Nat.le_add_left 1 q) x = 0 from
        (C.pageCast 1 rfl (by omega : r + q + 1 = (r + 1) + q)).injective (hd0.trans (map_zero _).symm)
      apply (eC (r + 1)).injective; funext i; rw [map_zero, Pi.zero_apply]
      change modPBasisCoordEquiv p B bV (r + 1) (modPE1FunEquiv p T (r + 1) q ((modPSerreDGA p pMap).dPage 1 r q (Nat.le_add_left 1 q) x)) i = 0
      rw [modPBasisCoordEquiv_d1 p T r q hT bV x i]
      change (-1 : ZMod p) ^ q • modPNormCoboundary p B r (eC r x i) = 0; rw [hx i, smul_zero]
  let φ : LinearMap.ker (C.diff 1 r (r + q)) →ₗ[ZMod p] (Fin d → ModPNormCohomology p B r) :=
    { toFun := fun x i => modPNormCohomologyMk p B r ⟨eC r x.1 i, (hker x.1).mp x.2 i⟩
      map_add' := fun x₁ x₂ => funext fun i => (congrArg (modPNormCohomologyMk p B r) (Subtype.ext (congrFun (map_add (eC r) x₁.1 x₂.1) i))).trans (map_add (modPNormCohomologyMk p B r) _ _)
      map_smul' := fun c x₁ => funext fun i => (congrArg (modPNormCohomologyMk p B r) (Subtype.ext (congrFun (map_smul (eC r) c x₁.1) i))).trans (map_smul (modPNormCohomologyMk p B r) c _) }
  have hφ_surj : Function.Surjective φ := fun g => by
    choose cf hcf using fun i => Quotient.exists_rep (g i)
    let x := (eC r).symm (fun i => (cf i).1)
    have hx : x ∈ LinearMap.ker (C.diff 1 r (r + q)) := (hker x).mpr fun i => by
      have : eC r x i = (cf i).1 := congrFun ((eC r).apply_symm_apply _) i
      rw [this]; exact (cf i).2
    refine ⟨⟨x, hx⟩, funext fun i => ?_⟩
    rw [← hcf i]; exact congrArg (modPNormCohomologyMk p B r) (Subtype.ext (congrFun ((eC r).apply_symm_apply _) i))
  have hφ_ker : LinearMap.ker φ = Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q)) := by
    ext ⟨x, hx⟩; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro h0; cases r with
      | zero =>
        unfold FilteredModPDGA.incomingRange; rw [dif_neg (by omega), Submodule.mem_bot]
        apply (eC 0).injective; funext i; rw [map_zero, Pi.zero_apply]
        have hi := (Submodule.Quotient.mk_eq_zero _).mp (congrFun h0 i)
        rw [modPNormCoboundaries, Submodule.mem_bot] at hi; exact congrArg Subtype.val hi
      | succ r' =>
        unfold FilteredModPDGA.incomingRange; rw [dif_pos (by omega)]
        have hbd : ∀ i, ∃ β : ModPNormCochain p B r', modPNormCoboundary p B r' β = eC (r' + 1) x i := fun i => by
          rcases (Submodule.Quotient.mk_eq_zero _).mp (congrFun h0 i) with ⟨β, hβ⟩; exact ⟨β, congrArg Subtype.val hβ⟩
        choose βf hβf using hbd
        let y : C.E 1 r' q := (eC r').symm (fun i => (-1 : ZMod p) ^ q • βf i)
        refine ⟨C.pageCast 1 (by omega : r' = r' + 1 - 1) (by omega : r' + q = r' + 1 + q - 1) y, ?_⟩
        apply (eC (r' + 1)).injective; funext i
        have hcast : C.pageCast 1 (by omega : r' + 1 - 1 + 1 = r' + 1) (by omega : r' + 1 + q - 1 + 1 = r' + 1 + q)
            (C.diff 1 (r' + 1 - 1) (r' + 1 + q - 1) (C.pageCast 1 (by omega) (by omega) y)) =
            C.dPage 1 r' q (Nat.le_add_left 1 q) y := by
          rw [← dga_pageCast_diff p C (by omega : r' = r' + 1 - 1) (by omega : r' + q = r' + 1 + q - 1) y]
          exact dga_pageCast_comp p C _ _ _ _ (C.diff 1 r' (r' + q) y)
        change (eC (r' + 1)) (C.pageCast 1 _ _ (C.diff 1 _ _ (C.pageCast 1 _ _ y))) i = eC (r' + 1) x i
        rw [hcast]
        change modPBasisCoordEquiv p B bV (r' + 1) (modPE1FunEquiv p T (r' + 1) q ((modPSerreDGA p pMap).dPage 1 r' q (Nat.le_add_left 1 q) y)) i = eC (r' + 1) x i
        rw [modPBasisCoordEquiv_d1 p T r' q hT bV y i]
        have hyi : eC r' y i = (-1 : ZMod p) ^ q • βf i := congrFun ((eC r').apply_symm_apply _) i
        change (-1 : ZMod p) ^ q • modPNormCoboundary p B r' (eC r' y i) = _
        rw [hyi, map_smul, smul_smul, neg_one_pow_sq p q, one_smul, hβf i]
    · intro hinc; cases r with
      | zero =>
        unfold FilteredModPDGA.incomingRange at hinc; rw [dif_neg (by omega), Submodule.mem_bot] at hinc
        subst hinc; funext i
        exact (congrArg (modPNormCohomologyMk p B 0) (Subtype.ext (congrFun (map_zero (eC 0)) i))).trans (map_zero _)
      | succ r' =>
        unfold FilteredModPDGA.incomingRange at hinc; rw [dif_pos (by omega)] at hinc; rcases hinc with ⟨w, hw⟩
        let y : C.E 1 r' q := C.pageCast 1 (by omega : r' + 1 - 1 = r') (by omega : r' + 1 + q - 1 = r' + q) w
        have hxd : x = C.dPage 1 r' q (Nat.le_add_left 1 q) y := by
          rw [← hw]; change C.pageCast 1 _ _ (C.diff 1 (r' + 1 - 1) (r' + 1 + q - 1) w) = C.pageCast 1 rfl (by omega) (C.diff 1 r' (r' + q) (C.pageCast 1 _ _ w))
          rw [← dga_pageCast_diff p C (by omega : r' + 1 - 1 = r') (by omega : r' + 1 + q - 1 = r' + q) w]
          exact (dga_pageCast_comp p C _ _ _ _ (C.diff 1 (r' + 1 - 1) (r' + 1 + q - 1) w)).symm
        funext i; apply (Submodule.Quotient.mk_eq_zero _).mpr
        refine ⟨(-1 : ZMod p) ^ q • eC r' y i, Subtype.ext ?_⟩
        change modPNormCoboundary p B r' ((-1 : ZMod p) ^ q • eC r' y i) = eC (r' + 1) x i
        rw [map_smul, hxd]
        have h1 := modPBasisCoordEquiv_d1 p T r' q hT bV y i
        change (-1 : ZMod p) ^ q • modPNormCoboundary p B r' (eC r' y i) = _
        exact h1.symm
  exact (C.pageSuccEquiv 1 r (r + q)).trans <| (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hφ_surj)

/-- **Mod-`p` Serre `E_2` Tensor Product Identification:** for prime `p`, finite-dimensional
`H^q(F; 𝔽_p)`, and trivial monodromy at `q`, `E_2^{r, q} ≃ₗ H^r(B; 𝔽_p) ⊗ H^q(F; 𝔽_p)`. -/
def modPSerreE2EquivGen {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) [Module.Finite (ZMod p) (ModPNormCohomology p F q)] (hT : HasTrivialModPMonodromyAt p T q) :
    (modPSerreDGA p pMap).E 2 r q ≃ₗ[ZMod p] ModPCohomology p B r ⊗[ZMod p] ModPCohomology p F q :=
  let bV := Module.finBasis (ZMod p) (ModPNormCohomology p F q)
  (modPE2CoordEquiv p T r q hT bV).trans <|
    (LinearEquiv.piCongrRight fun _ => modPNormCohomologyEquiv p B r).trans <|
      (modPTensorBasisEquiv p (ModPCohomology p B r) bV).trans
        (TensorProduct.congr (LinearEquiv.refl (ZMod p) _) (modPNormCohomologyEquiv p F q))

/-- Explicit description of `(modPSerreE2EquivGen).symm` on pure tensors: represented by the
`E_1`-cocycle `b ↦ α(b) • y`. -/
lemma modPSerreE2EquivGen_apply_of_e1 {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) [Module.Finite (ZMod p) (ModPNormCohomology p F q)] (hT : HasTrivialModPMonodromyAt p T q)
    (z : (modPSerreDGA p pMap).Z 2 r (r + q)) (α : modPNormCocycles p B r) (y : ModPNormCohomology p F q)
    (hrep : ∀ b : B.nonDegenerate r,
      modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) ⟨z.1, (modPSerreDGA p pMap).Z_antitone_r (by omega) _ _ z.2⟩) b =
        α.1.1 b.1 • y) :
    modPSerreE2EquivGen p T r q hT ((modPSerreDGA p pMap).pageMk 2 r (r + q) z) =
      modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r α) ⊗ₜ[ZMod p] modPNormCohomologyEquiv p F q y := by
  let bV := Module.finBasis (ZMod p) (ModPNormCohomology p F q)
  have hcoord : ∀ i, modPBasisCoordEquiv p B bV r
      (modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) ⟨z.1, (modPSerreDGA p pMap).Z_antitone_r (by omega) _ _ z.2⟩)) i =
      bV.repr y i • α.1 := fun i => Subtype.ext <| funext fun σ => by
    by_cases hσ : σ ∈ B.nonDegenerate r
    · change (if h : σ ∈ B.nonDegenerate r then bV.repr (modPE1FunEquiv p T r q _ ⟨σ, h⟩) i else 0) = bV.repr y i * α.1.1 σ
      rw [dif_pos hσ, hrep ⟨σ, hσ⟩, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · have hdeg : σ ∈ B.degenerate r := by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate]
      rw [(modPBasisCoordEquiv p B bV r _ i).2 σ hdeg]; change 0 = bV.repr y i * α.1.1 σ; rw [α.1.2 σ hdeg, mul_zero]
  have hterm : ∀ i, modPNormCohomologyEquiv p B r (modPE2CoordEquiv p T r q hT bV ((modPSerreDGA p pMap).pageMk 2 r (r + q) z) i) =
      bV.repr y i • modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r α) := fun i => by
    have h1 : modPE2CoordEquiv p T r q hT bV ((modPSerreDGA p pMap).pageMk 2 r (r + q) z) i =
        bV.repr y i • modPNormCohomologyMk p B r α :=
      (congrArg (modPNormCohomologyMk p B r) (Subtype.ext (hcoord i))).trans (map_smul (modPNormCohomologyMk p B r) (bV.repr y i) α)
    rw [h1, map_smul]
  have heval : modPSerreE2EquivGen p T r q hT ((modPSerreDGA p pMap).pageMk 2 r (r + q) z) =
      ∑ i, (modPNormCohomologyEquiv p B r (modPE2CoordEquiv p T r q hT bV ((modPSerreDGA p pMap).pageMk 2 r (r + q) z) i)) ⊗ₜ[ZMod p]
        modPNormCohomologyEquiv p F q (bV i) := by
    change (TensorProduct.congr (LinearEquiv.refl (ZMod p) _) (modPNormCohomologyEquiv p F q))
      (∑ i, modPNormCohomologyEquiv p B r (modPE2CoordEquiv p T r q hT bV ((modPSerreDGA p pMap).pageMk 2 r (r + q) z) i) ⊗ₜ[ZMod p] bV i) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => rfl
  rw [heval]; simp_rw [hterm, TensorProduct.smul_tmul, ← map_smul, ← TensorProduct.tmul_sum, ← map_sum, bV.sum_repr]

private lemma modPSerreE2_exists_rep {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) [Module.Finite (ZMod p) (ModPNormCohomology p F q)] (hT : HasTrivialModPMonodromyAt p T q)
    (α : modPNormCocycles p B r) (y : ModPNormCohomology p F q) :
    ∃ z : (modPSerreDGA p pMap).Z 2 r (r + q), (modPSerreDGA p pMap).pageMk 2 r (r + q) z =
      (modPSerreE2EquivGen p T r q hT).symm (modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r α) ⊗ₜ modPNormCohomologyEquiv p F q y) ∧
      ∀ b : B.nonDegenerate r, modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q)
        ⟨z.1, (modPSerreDGA p pMap).Z_antitone_r (by omega) _ _ z.2⟩) b = α.1.1 b.1 • y := by
  let C := modPSerreDGA p pMap
  let xE1 : C.E 1 r q := (modPE1FunEquiv p T r q).symm (fun b => α.1.1 b.1 • y)
  have hker : xE1 ∈ LinearMap.ker (C.diff 1 r (r + q)) := by
    rw [LinearMap.mem_ker]
    suffices hd0 : C.dPage 1 r q (Nat.le_add_left 1 q) xE1 = 0 from
      (C.pageCast 1 rfl (by omega : r + q + 1 = (r + 1) + q)).injective (hd0.trans (map_zero _).symm)
    apply (modPE1FunEquiv p T (r + 1) q).injective; funext b; rw [map_zero, Pi.zero_apply, modPE1FunEquiv_d1 p T r q hT]
    have hsum : ∑ i : Fin (r + 2), (-1 : ZMod p) ^ i.val •
        (if hi : B.δ i b.1 ∈ B.nonDegenerate r then modPE1FunEquiv p T r q xE1 ⟨B.δ i b.1, hi⟩ else 0) =
        (modPCoboundary p B r α.1.1 b.1) • y := by
      rw [modPCoboundary_apply, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
      · rw [dif_pos hi, show modPE1FunEquiv p T r q xE1 ⟨B.δ i b.1, hi⟩ = α.1.1 (B.δ i b.1) • y from
          congrFun ((modPE1FunEquiv p T r q).apply_symm_apply _) ⟨B.δ i b.1, hi⟩, smul_smul]
      · have hdeg : B.δ i b.1 ∈ B.degenerate r := by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate]
        rw [dif_neg hi, smul_zero, α.1.2 _ hdeg, mul_zero, zero_smul]
    rw [hsum, show modPCoboundary p B r α.1.1 = 0 from congrArg Subtype.val α.2, Pi.zero_apply, zero_smul, smul_zero]
  obtain ⟨z0, hz0⟩ := Quotient.exists_rep xE1
  have hdz0 : C.d (r + q) z0.1 ∈ C.denom 1 (r + 1) (r + q + 1) := by
    have hk' : C.diff 1 r (r + q) (C.pageMk 1 r (r + q) z0) = 0 := by
      change C.diff 1 r (r + q) ⟦z0⟧ = 0; rw [hz0]; exact hker
    rw [C.diff_mk, C.pageMk_eq_zero_iff] at hk'; exact hk'
  rcases Submodule.mem_sup.mp hdz0 with ⟨u, hu, b0, hb0, hub⟩
  have hlift : ∃ z' : C.Z 2 r (r + q), C.pageMk 1 r (r + q) ⟨z'.1, C.Z_antitone_r (by omega) _ _ z'.2⟩ = xE1 := by
    rcases hb0 with ⟨_, β, hβ, rfl⟩
    let z' : C.Z 2 r (r + q) := ⟨z0.1 - β, Submodule.sub_mem _ z0.2.1 (C.F_antitone r (r + q) (by simpa [C] using hβ)), by
      change C.d (r + q) (z0.1 - β) ∈ C.F (r + 2) (r + q + 1); rw [map_sub, ← hub, add_sub_cancel_right]; exact hu.1⟩
    refine ⟨z', (Submodule.Quotient.eq _).mpr ?_ |>.trans hz0⟩
    change z0.1 - β - z0.1 ∈ C.denom 1 r (r + q)
    rw [sub_sub_cancel_left]; exact Submodule.mem_sup_left ⟨(C.F (r + 1) (r + q)).neg_mem (by simpa [C] using hβ),
      C.F_d (r + 1) (r + q) _ ((C.F (r + 1) (r + q)).neg_mem (by simpa [C] using hβ))⟩
  obtain ⟨z', hz'⟩ := hlift
  have hrep' : ∀ b : B.nonDegenerate r, modPE1FunEquiv p T r q (C.pageMk 1 r (r + q) ⟨z'.1, C.Z_antitone_r (by omega) _ _ z'.2⟩) b = α.1.1 b.1 • y :=
    fun b => by rw [hz']; exact congrFun ((modPE1FunEquiv p T r q).apply_symm_apply _) b
  exact ⟨z', (modPSerreE2EquivGen p T r q hT).injective (by rw [LinearEquiv.apply_symm_apply]; exact modPSerreE2EquivGen_apply_of_e1 p T r q hT z' α y hrep'), hrep'⟩

private lemma modPSerreE2_mul_rep {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r₁ q₁ r₂ q₂ : ℕ) (hT₁ : HasTrivialModPMonodromyAt p T q₁) (hT₂ : HasTrivialModPMonodromyAt p T q₂)
    (α₁ : modPNormCocycles p B r₁) (α₂ : modPNormCocycles p B r₂)
    (y₁ : ModPNormCohomology p F q₁) (y₂ : ModPNormCohomology p F q₂)
    (z₁ : (modPSerreDGA p pMap).Z 2 r₁ (r₁ + q₁)) (z₂ : (modPSerreDGA p pMap).Z 2 r₂ (r₂ + q₂))
    (hrep₁ : ∀ b : B.nonDegenerate r₁, modPE1FunEquiv p T r₁ q₁ ((modPSerreDGA p pMap).pageMk 1 r₁ (r₁ + q₁)
      ⟨z₁.1, (modPSerreDGA p pMap).Z_antitone_r (by omega) _ _ z₁.2⟩) b = α₁.1.1 b.1 • y₁)
    (hrep₂ : ∀ b : B.nonDegenerate r₂, modPE1FunEquiv p T r₂ q₂ ((modPSerreDGA p pMap).pageMk 1 r₂ (r₂ + q₂)
      ⟨z₂.1, (modPSerreDGA p pMap).Z_antitone_r (by omega) _ _ z₂.2⟩) b = α₂.1.1 b.1 • y₂)
    (b : B.nonDegenerate (r₁ + r₂)) :
    let C := modPSerreDGA p pMap
    let z12 : C.Z 2 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)) :=
      ⟨C.castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1), C.castA_mem_Z (by omega) (C.mul_mem_Z z₁.2 z₂.2)⟩
    modPE1FunEquiv p T (r₁ + r₂) (q₁ + q₂) (C.pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)) ⟨z12.1, C.Z_antitone_r (by omega) _ _ z12.2⟩) b =
      (modPNormCup p B α₁.1 α₂.1).1 b.1 • ((-1 : ZMod p) ^ (r₁ * q₂) • modPNormCohomologyCup p F y₁ y₂) := by
  dsimp only
  let C := modPSerreDGA p pMap
  let e1₁ : C.E 1 r₁ q₁ := C.pageMk 1 r₁ (r₁ + q₁) ⟨z₁.1, C.Z_antitone_r (by omega) _ _ z₁.2⟩
  let e1₂ : C.E 1 r₂ q₂ := C.pageMk 1 r₂ (r₂ + q₂) ⟨z₂.1, C.Z_antitone_r (by omega) _ _ z₂.2⟩
  have he1_mk : C.pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
      ⟨C.castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1),
        C.Z_antitone_r (by omega) _ _ (C.castA_mem_Z (by omega) (C.mul_mem_Z z₁.2 z₂.2))⟩ =
      C.eMul 1 e1₁ e1₂ := by
    change _ = C.pageCast 1 rfl (by omega) (C.pageMul 1 e1₁ e1₂); rw [C.pageMul_mk, C.pageCast_mk]
  rw [he1_mk, modPE1FunEquiv_mul p T r₁ q₁ r₂ q₂ hT₁ hT₂ e1₁ e1₂]
  by_cases h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁
  · by_cases h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂
    · rw [dif_pos h₁, dif_pos h₂, hrep₁ ⟨_, h₁⟩, hrep₂ ⟨_, h₂⟩]
      change (-1 : ZMod p) ^ (r₁ * q₂) • modPNormCohomologyCup p F (α₁.1.1 _ • y₁) (α₂.1.1 _ • y₂) =
        (α₁.1.1 _ * α₂.1.1 _) • ((-1 : ZMod p) ^ (r₁ * q₂) • modPNormCohomologyCup p F y₁ y₂)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, smul_smul]; congr 1; ring
    · have hdeg : B.map (backFace r₁ r₂).op b.1 ∈ B.degenerate r₂ := by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate]
      have hα0 : (modPNormCup p B α₁.1 α₂.1).1 b.1 = 0 := by
        change α₁.1.1 (B.map (frontFace r₁ r₂).op b.1) * α₂.1.1 (B.map (backFace r₁ r₂).op b.1) = 0
        rw [α₂.1.2 _ hdeg, mul_zero]
      rw [dif_pos h₁, dif_neg h₂, hα0, smul_zero, zero_smul]
  · have hdeg : B.map (frontFace r₁ r₂).op b.1 ∈ B.degenerate r₁ := by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    have hα0 : (modPNormCup p B α₁.1 α₂.1).1 b.1 = 0 := by
      change α₁.1.1 (B.map (frontFace r₁ r₂).op b.1) * α₂.1.1 (B.map (backFace r₁ r₂).op b.1) = 0
      rw [α₁.1.2 _ hdeg, zero_mul]
    rw [dif_neg h₁, hα0, smul_zero, zero_smul]

/-- **Signed Multiplicativity on `E_2`:** on pure tensors `a₁ ⊗ b₁` and `a₂ ⊗ b₂`, the spectral
sequence product `eMul 2` equals `(-1)^(r₁ * q₂) • ((a₁ ⌣ a₂) ⊗ (b₁ ⌣ b₂))`. -/
theorem modPSerreE2EquivGen_mul {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r₁ q₁ r₂ q₂ : ℕ)
    [Module.Finite (ZMod p) (ModPNormCohomology p F q₁)]
    [Module.Finite (ZMod p) (ModPNormCohomology p F q₂)]
    [Module.Finite (ZMod p) (ModPNormCohomology p F (q₁ + q₂))]
    (hT₁ : HasTrivialModPMonodromyAt p T q₁) (hT₂ : HasTrivialModPMonodromyAt p T q₂)
    (hT₁₂ : HasTrivialModPMonodromyAt p T (q₁ + q₂))
    (a₁ : ModPCohomology p B r₁) (b₁ : ModPCohomology p F q₁)
    (a₂ : ModPCohomology p B r₂) (b₂ : ModPCohomology p F q₂) :
    modPSerreE2EquivGen p T (r₁ + r₂) (q₁ + q₂) hT₁₂
      ((modPSerreDGA p pMap).eMul 2 ((modPSerreE2EquivGen p T r₁ q₁ hT₁).symm (a₁ ⊗ₜ[ZMod p] b₁))
        ((modPSerreE2EquivGen p T r₂ q₂ hT₂).symm (a₂ ⊗ₜ[ZMod p] b₂))) =
      (-1 : ZMod p) ^ (r₁ * q₂) • (modPCup p B a₁ a₂ ⊗ₜ[ZMod p] modPCup p F b₁ b₂) := by
  let C := modPSerreDGA p pMap
  obtain ⟨u₁, rfl⟩ := (modPNormCohomologyEquiv p B r₁).surjective a₁
  obtain ⟨u₂, rfl⟩ := (modPNormCohomologyEquiv p B r₂).surjective a₂
  obtain ⟨y₁, rfl⟩ := (modPNormCohomologyEquiv p F q₁).surjective b₁
  obtain ⟨y₂, rfl⟩ := (modPNormCohomologyEquiv p F q₂).surjective b₂
  obtain ⟨α₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
  obtain ⟨α₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
  obtain ⟨z₁, hz₁, hrep₁⟩ := modPSerreE2_exists_rep p T r₁ q₁ hT₁ α₁ y₁
  obtain ⟨z₂, hz₂, hrep₂⟩ := modPSerreE2_exists_rep p T r₂ q₂ hT₂ α₂ y₂
  rw [show (Submodule.Quotient.mk α₁ : ModPNormCohomology p B r₁) = modPNormCohomologyMk p B r₁ α₁ from rfl,
    show (Submodule.Quotient.mk α₂ : ModPNormCohomology p B r₂) = modPNormCohomologyMk p B r₂ α₂ from rfl, ← hz₁, ← hz₂]
  let z12 : C.Z 2 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)) :=
    ⟨C.castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1), C.castA_mem_Z (by omega) (C.mul_mem_Z z₁.2 z₂.2)⟩
  have he2_mk : C.eMul 2 (C.pageMk 2 r₁ (r₁ + q₁) z₁) (C.pageMk 2 r₂ (r₂ + q₂) z₂) = C.pageMk 2 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)) z12 := by
    change C.pageCast 2 rfl (by omega) (C.pageMul 2 (C.pageMk 2 r₁ (r₁ + q₁) z₁) (C.pageMk 2 r₂ (r₂ + q₂) z₂)) = _
    rw [C.pageMul_mk, C.pageCast_mk]
  rw [he2_mk]
  let α12 : modPNormCocycles p B (r₁ + r₂) := ⟨modPNormCup p B α₁.1 α₂.1, Subtype.ext <| by
    change modPCoboundary p B (r₁ + r₂) (modPCochainCup p B α₁.1.1 α₂.1.1) = 0
    rw [modPCoboundary_modPCochainCup, show modPCoboundary p B r₁ α₁.1.1 = 0 from congrArg Subtype.val α₁.2,
      show modPCoboundary p B r₂ α₂.1.1 = 0 from congrArg Subtype.val α₂.2]
    funext σ; simp [modPCochainCup, modPCochainCast]⟩
  have hfinal := modPSerreE2EquivGen_apply_of_e1 p T (r₁ + r₂) (q₁ + q₂) hT₁₂ z12 α12
    ((-1 : ZMod p) ^ (r₁ * q₂) • modPNormCohomologyCup p F y₁ y₂)
    (fun b => modPSerreE2_mul_rep p T r₁ q₁ r₂ q₂ hT₁ hT₂ α₁ α₂ y₁ y₂ z₁ z₂ hrep₁ hrep₂ b)
  have hBcup : modPNormCohomologyEquiv p B (r₁ + r₂) (modPNormCohomologyMk p B (r₁ + r₂) α12) =
      modPCup p B (modPNormCohomologyEquiv p B r₁ (modPNormCohomologyMk p B r₁ α₁)) (modPNormCohomologyEquiv p B r₂ (modPNormCohomologyMk p B r₂ α₂)) := by
    rw [show modPNormCohomologyMk p B (r₁ + r₂) α12 = modPNormCohomologyCup p B (modPNormCohomologyMk p B r₁ α₁) (modPNormCohomologyMk p B r₂ α₂) from
      (modPNormCohomologyCup_mk p B α₁ α₂).symm]
    unfold modPNormCohomologyCup; simp only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]
  have hFcup : modPNormCohomologyEquiv p F (q₁ + q₂) (modPNormCohomologyCup p F y₁ y₂) =
      modPCup p F (modPNormCohomologyEquiv p F q₁ y₁) (modPNormCohomologyEquiv p F q₂ y₂) := by
    unfold modPNormCohomologyCup; simp only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]
  rw [hfinal, map_smul, TensorProduct.tmul_smul, hBcup, hFcup]

end E2Tensor

/-- Non-vacuous sanity check: `emPathTrivialFibration ℤ 2` has trivial mod-`3` monodromy in degree `2`. -/
theorem modPSerreE2_sanity :
    HasTrivialModPMonodromyAt 3 (emPathTrivialFibration ℤ 2) 2 ∧
    HasTrivialModPMonodromyAt 3 (prodTrivialFibration (simplicialEM ℤ 1) (simplicialEM ℤ 1)) 1 :=
  ⟨hasTrivialModPMonodromyAt_emPathFibration 3 ℤ 2 (by omega) 2, hasTrivialModPMonodromyAt_prod 3 _ _ 1⟩

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
