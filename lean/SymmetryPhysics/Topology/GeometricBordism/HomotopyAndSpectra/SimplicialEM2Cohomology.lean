/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreSpectralSequence

/-!
# The Contractible Path Fibration `W K(ℤ/2, 1) → K(ℤ/2, 2)` and Fundamental Serre Differentials

Constructs `pathEM1Proj : pathEM1 ⟶ simplicialEM (ZMod 2) 2` (`W K(ℤ/2, 1) → K(ℤ/2, 2)`) with
fiber `K(ℤ/2, 1)`, proves contractibility (`pathEM1_contractible`), simplex-trivial fibration
structure (`pathEM1TrivialFibration`), the universal classifying morphism `fibrationMorphOfCoboundary`,
and the fundamental Serre differentials `em2_d2_u`, `em2_d3_u2`, and `em2_d5_u4`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialEM2

/-! ### 1. The Contractible Path Space `pathEM1 = W K(ℤ/2, 1)` -/

/-- Shorthand for the simplicial Eilenberg–MacLane space `K(ℤ/2, 2)`. -/
abbrev K2 : SSet.{0} := simplicialEM (ZMod 2) 2

/-- Simplicial path space `W K(ℤ/2, 1)` whose `q`-simplices are `1`-cochains on `Δ[q]`. -/
def pathEM1 : SSet.{0} where
  obj q := Cochain (ZMod 2) Δ[q.unop.len] 1
  map f := TypeCat.ofHom fun β => SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map f.unop) 1 β
  map_id q := by
    ext β φ; change β ((SSet.stdSimplex.map (𝟙 q.unop)).app (op ⦋1⦌) φ) = β φ
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{0} q.unop]; rfl
  map_comp f g := by
    ext β φ; change β ((SSet.stdSimplex.map (g.unop ≫ f.unop)).app (op ⦋1⦌) φ) = _
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{0} g.unop f.unop]; rfl

/-- Universal fibration projection `pathEM1 ⟶ K(ℤ/2, 2)` sending `β` to `δ β`. -/
def pathEM1Proj : pathEM1 ⟶ K2 where
  app q := TypeCat.ofHom fun β =>
    ⟨SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 β, SimplicialEM.coboundary_coboundary (ZMod 2) Δ[q.unop.len] 1 β⟩
  naturality _ _ f := by
    ext β; apply Subtype.ext; funext φ
    exact congrFun (SimplicialEM.cochainMap_coboundary (ZMod 2) (SSet.stdSimplex.map f.unop) 1 β).symm φ

private def shiftPred1 {n : ℕ} (φ : (Δ[n + 1] : SSet.{0}) _⦋1⦌) (h : 0 < (φ 0).1) : (Δ[n] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objMk.{0}
    { toFun := fun k => ⟨(φ k).1 - 1, by
        have hlt : (φ k).1 < n + 2 := (φ k).2
        have hmon : (φ 0).1 ≤ (φ k).1 := SSet.stdSimplex.monotone_apply φ (Fin.zero_le k)
        change (φ k).1 - 1 < n + 1; omega⟩
      monotone' := fun a b hab => by
        have hmon : (φ a).1 ≤ (φ b).1 := SSet.stdSimplex.monotone_apply φ hab
        change (φ a).1 - 1 ≤ (φ b).1 - 1; omega }

/-- Cone extra degeneracy `s_{-1} : pathEM1_n → pathEM1_{n+1}` contracting `pathEM1` to `0`. -/
def pathEM1Cone (n : ℕ) (β : pathEM1 _⦋n⦌) : pathEM1 _⦋n + 1⦌ :=
  fun φ => if h : 0 < (φ 0).1 then β (shiftPred1 φ h) else 0

private lemma pathEM1Cone_δ_zero (n : ℕ) (β : pathEM1 _⦋n⦌) :
    pathEM1.δ 0 (pathEM1Cone n β) = β := by
  funext φ
  let ψ := (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2)))).app (op ⦋1⦌) φ
  have hpos : 0 < (ψ 0).1 := by change 0 < ((0 : Fin (n + 2)).succAbove (φ 0)).1; simp [Fin.succAbove]
  change (if h : 0 < (ψ 0).1 then β (shiftPred1 ψ h) else 0) = β φ
  rw [dif_pos hpos]; congr 1; apply SSet.stdSimplex.ext; intro k; apply Fin.ext
  change ((0 : Fin (n + 2)).succAbove (φ k)).1 - 1 = (φ k).1; simp [Fin.succAbove]

private lemma pathEM1Cone_δ_succ (m : ℕ) (i : Fin (m + 2)) (β : pathEM1 _⦋m + 1⦌) :
    pathEM1.δ i.succ (pathEM1Cone (m + 1) β) = pathEM1Cone m (pathEM1.δ i β) := by
  funext φ
  let ψ := (SSet.stdSimplex.map (SimplexCategory.δ i.succ)).app (op ⦋1⦌) φ
  have hval : ∀ a : Fin (m + 2), (i.succ.succAbove a).1 = if a.1 < i.1 + 1 then a.1 else a.1 + 1 := fun a => by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> rfl
  change (if h : 0 < (ψ 0).1 then β (shiftPred1 ψ h) else 0) =
    if h : 0 < (φ 0).1 then (pathEM1.δ i β) (shiftPred1 φ h) else 0
  have hiff : 0 < (ψ 0).1 ↔ 0 < (φ 0).1 := by
    change 0 < (i.succ.succAbove (φ 0)).1 ↔ 0 < (φ 0).1; rw [hval]; split_ifs <;> omega
  by_cases h0 : 0 < (φ 0).1
  · rw [dif_pos (hiff.mpr h0), dif_pos h0]; change β (shiftPred1 ψ _) = β _
    congr 1; apply SSet.stdSimplex.ext; intro k; apply Fin.ext
    have hk : 0 < (φ k).1 := lt_of_lt_of_le h0 (SSet.stdSimplex.monotone_apply φ (Fin.zero_le k))
    change (i.succ.succAbove (φ k)).1 - 1 = (i.succAbove ⟨(φ k).1 - 1, _⟩).1
    rw [hval]; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  · rw [dif_neg (mt hiff.mp h0), dif_neg h0]

private abbrev pathEM1Zero : pathEM1 _⦋0⦌ := (0 : Cochain (ZMod 2) Δ[0] 1)

private lemma pathEM1Cone_δ_one_zero (β : pathEM1 _⦋0⦌) : pathEM1.δ 1 (pathEM1Cone 0 β) = pathEM1Zero := by
  funext φ
  let ψ := (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋1⦌) φ
  have h0 : ¬ 0 < (ψ 0).1 := by
    change ¬ 0 < ((1 : Fin 2).succAbove (φ 0)).1
    rw [Fin.eq_zero (φ 0)]; decide
  change (if h : 0 < (ψ 0).1 then β (shiftPred1 ψ h) else 0) = (0 : ZMod 2); rw [dif_neg h0]

/-- Contracting cochain homotopy `H : C^{m+1}(pathEM1; 𝔽₂) → C^m(pathEM1; 𝔽₂)`. -/
def pathEM1Homotopy (m : ℕ) (α : Mod2Cochain pathEM1 (m + 1)) : Mod2Cochain pathEM1 m :=
  fun β => α (pathEM1Cone m β)

/-- Contracting homotopy identity `δ (H α) + H (δ α) = α` on `pathEM1`. -/
theorem pathEM1Homotopy_identity (m : ℕ) (α : Mod2Cochain pathEM1 (m + 1)) :
    Mod2CapProduct.coboundary pathEM1 m (pathEM1Homotopy m α) +
      pathEM1Homotopy (m + 1) (Mod2CapProduct.coboundary pathEM1 (m + 1) α) = α := by
  funext β
  rw [Pi.add_apply, Mod2CapProduct.coboundary_apply, pathEM1Homotopy, Mod2CapProduct.coboundary_apply]
  rw [Fin.sum_univ_succ (f := fun i => α (pathEM1.δ i (pathEM1Cone (m + 1) β))), pathEM1Cone_δ_zero]
  simp_rw [pathEM1Cone_δ_succ]
  change (∑ i : Fin (m + 2), α (pathEM1Cone m (pathEM1.δ i β))) +
    (α β + ∑ i : Fin (m + 2), α (pathEM1Cone m (pathEM1.δ i β))) = α β
  rw [add_left_comm, Mod2CapProduct.zmod2_add_self, add_zero]

/-- **Contractibility of `pathEM1`**: `H^{m+1}(pathEM1; 𝔽₂) = 0` for every `m : ℕ`. -/
theorem pathEM1_contractible (m : ℕ) : Subsingleton (Mod2CapProduct.Cohomology pathEM1 (m + 1)) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : Mod2CapProduct.Cohomology pathEM1 (m + 1), z = 0 := fun z =>
    Quotient.inductionOn' z fun α => (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨pathEM1Homotopy m α.1, Subtype.ext <| by
        change Mod2CapProduct.coboundary pathEM1 m (pathEM1Homotopy m α.1) = α.1
        have h := pathEM1Homotopy_identity m α.1
        rw [show Mod2CapProduct.coboundary pathEM1 (m + 1) α.1 = 0 from α.2,
          show pathEM1Homotopy (m + 1) 0 = 0 from rfl, add_zero] at h; exact h⟩
  rw [hz x, hz y]

/-- `H^0(pathEM1; 𝔽₂) ≃ₗ[ZMod 2] ZMod 2`, via evaluation at `0`. -/
def pathEM1_H0_equiv : Mod2CapProduct.Cohomology pathEM1 0 ≃ₗ[ZMod 2] ZMod 2 :=
  LinearEquiv.ofBijective (evalAtBasepoint pathEM1Zero)
    ⟨fun x y h => Quotient.inductionOn' x (fun α => Quotient.inductionOn' y fun β h =>
      congrArg (Mod2CapProduct.cohomologyMk pathEM1 0) <| Subtype.ext <| funext fun τ => by
        have hc : ∀ γ : Mod2CapProduct.cocycles pathEM1 0, γ.1 τ = γ.1 pathEM1Zero := fun γ => by
          have hd := congrFun γ.2 (pathEM1Cone 0 τ)
          rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two, pathEM1Cone_δ_zero, pathEM1Cone_δ_one_zero] at hd
          change γ.1 τ + γ.1 pathEM1Zero = 0 at hd
          rw [← add_zero (γ.1 τ), ← Mod2CapProduct.zmod2_add_self (γ.1 pathEM1Zero), ← add_assoc, hd, zero_add]
        rw [hc α, hc β]; exact h) h,
     fun c => ⟨Mod2CapProduct.cohomologyMk pathEM1 0 ⟨fun _ => c, funext fun _ => by
       rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two]; exact Mod2CapProduct.zmod2_add_self c⟩, rfl⟩⟩

/-! ### 2. Simplex-Trivial Fibration Structure and Universal Classifying Morphism -/

private lemma coboundary_hornCone_eq {n : ℕ} (σ : K2 _⦋n⦌) : SimplicialEM.coboundary (ZMod 2) Δ[n] 1 (hornCone (ZMod 2) n 0 1 σ.1) = σ.1 := by
  have h := hornCone_homotopy (ZMod 2) n 0 1 σ.1; rw [show SimplicialEM.coboundary (ZMod 2) Δ[n] 2 σ.1 = 0 from σ.2, map_zero, add_zero] at h; exact h

/-- `pathEM1Proj : pathEM1 ⟶ K(ℤ/2, 2)` is a `SimplexTrivialFibration` with fiber `K(ℤ/2, 1)`. -/
def pathEM1TrivialFibration : SimplexTrivialFibration pathEM1Proj K1 where
  triv {n} σ :=
    let β₀ : Cochain (ZMod 2) Δ[n] 1 := hornCone (ZMod 2) n 0 1 σ.1
    { hom :=
        { app := fun q => TypeCat.ofHom fun x =>
            let a : Cochain (ZMod 2) Δ[q.unop.len] 1 := x.1.1
            let b : Cochain (ZMod 2) Δ[q.unop.len] 1 := SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x.1.2)) 1 β₀
            (x.1.2, ⟨a + b, by
              change SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 (a + b) = 0
              rw [map_add, ← SimplicialEM.cochainMap_coboundary, coboundary_hornCone_eq σ]
              have hx := congrArg Subtype.val x.2
              change SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 a =
                SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x.1.2)) 2 σ.1 at hx
              rw [hx]; funext τ; exact Mod2CapProduct.zmod2_add_self _⟩)
          naturality := fun _ _ f => by
            ext x; apply Prod.ext rfl; apply Subtype.ext; funext τ
            change x.1.1 ((SSet.stdSimplex.map f.unop).app (op ⦋1⦌) τ) +
                SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} (Δ[n].map f x.1.2))) 1 β₀ τ =
              x.1.1 ((SSet.stdSimplex.map f.unop).app (op ⦋1⦌) τ) +
                SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x.1.2)) 1 β₀ ((SSet.stdSimplex.map f.unop).app (op ⦋1⦌) τ)
            congr 1 }
      inv :=
        { app := fun q => TypeCat.ofHom fun y =>
            ⟨(y.2.1 + SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} y.1)) 1 β₀, y.1), by
              apply Subtype.ext; change SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 _ = _
              rw [map_add, show SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 y.2.1 = 0 from y.2.2, zero_add,
                ← SimplicialEM.cochainMap_coboundary, coboundary_hornCone_eq σ]; rfl⟩
          naturality := fun _ _ f => by
            ext y; apply Subtype.ext; apply Prod.ext _ rfl; funext τ
            change y.2.1 ((SSet.stdSimplex.map f.unop).app (op ⦋1⦌) τ) +
                SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} (Δ[n].map f y.1))) 1 β₀ τ =
              (y.2.1 + SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} y.1)) 1 β₀) ((SSet.stdSimplex.map f.unop).app (op ⦋1⦌) τ)
            simp only [Pi.add_apply, SimplicialEM.cochainMap_apply]; congr 1 }
      hom_inv_id := by
        ext q x; rcases x with ⟨⟨x1, x2⟩, _⟩; apply Subtype.ext
        exact Prod.ext (funext fun τ => by
          change (x1 τ + SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x2)) 1 β₀ τ) + SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} x2)) 1 β₀ τ = x1 τ
          rw [add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]) rfl
      inv_hom_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by ext q y; rfl) ?_
        ext q y; apply Subtype.ext; funext τ
        change (y.2.1 τ + SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} y.1)) 1 β₀ τ) + SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} y.1)) 1 β₀ τ = y.2.1 τ
        rw [add_assoc, Mod2CapProduct.zmod2_add_self, add_zero] }
  triv_fst _ := rfl

/-- Over the basepoint `0`, `fiberIncl` is the canonical inclusion `K(ℤ/2, 1) ↪ pathEM1` sending `γ ↦ γ.1`. -/
lemma fiberIncl_pathEM1_app (q : SimplexCategoryᵒᵖ) (γ : K1.obj q) :
    (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)).app q γ = γ.1 := by
  funext τ; change γ.1 τ + SimplicialEM.cochainMap (ZMod 2) _ 1 (hornCone (ZMod 2) 0 0 1 0) τ = γ.1 τ
  rw [map_zero, map_zero, Pi.zero_apply, add_zero]

lemma fiberIncl_pathEM1_comp_proj :
    fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2) ≫ pathEM1Proj =
      SSet.const (simplicialEMBase (ZMod 2) 2) := by
  ext q γ; apply Subtype.ext
  change SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 ((fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)).app q γ) = 0
  rw [fiberIncl_pathEM1_app]; exact γ.2

/-- Fundamental `2`-cocycle and fundamental cohomology class `ι₂ ∈ H^2(K(ℤ/2, 2); 𝔽₂)`. -/
def em2FundCocycle : Mod2CapProduct.cocycles K2 2 := cocyclesZMod2Equiv K2 2 (simplicialEMHomEquivCocycles (ZMod 2) K2 2 (𝟙 K2))
def em2FundClass : Mod2CapProduct.Cohomology K2 2 := Mod2CapProduct.cohomologyMk K2 2 em2FundCocycle

/-- **Universal classifying morphism**: given any `SimplexTrivialFibration p : E ⟶ B`, a `2`-cocycle
`α₂` on `B`, and a `1`-cochain `β` on `E` with `δ β = p^*(α₂)`, builds the canonical morphism
`(p : E ⟶ B) ⟶ (pathEM1Proj : W K(ℤ/2, 1) ⟶ K(ℤ/2, 2))`. -/
def fibrationMorphOfCoboundary {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (α₂ : Mod2CapProduct.cocycles B 2) (β : Mod2Cochain E 1)
    (hβ : Mod2CapProduct.coboundary E 1 β = Mod2CapProduct.cochainMap p 2 α₂.1) :
    SimplexTrivialFibrationMorph T pathEM1TrivialFibration where
  fE :=
    { app := fun q => TypeCat.ofHom fun τ => fun φ => β (E.map (SSet.stdSimplex.objEquiv.{0} φ).op τ)
      naturality := fun _ _ f => by
        ext τ; funext φ; change β (E.map (SSet.stdSimplex.objEquiv.{0} φ).op (E.map f τ)) =
          β (E.map (SSet.stdSimplex.objEquiv.{0} ((SSet.stdSimplex.map f.unop).app (op ⦋1⦌) φ)).op τ)
        rw [← types_comp_apply (E.map f), ← E.map_comp, show f = f.unop.op from rfl, ← op_comp]; rfl }
  fB := (simplicialEMHomEquivCocycles (ZMod 2) B 2).symm ((cocyclesZMod2Equiv B 2).symm α₂)
  hcomm := by
    ext q τ; apply Subtype.ext; funext φ
    change SimplicialEM.coboundary (ZMod 2) Δ[q.unop.len] 1 (fun ψ => β (E.map (SSet.stdSimplex.objEquiv.{0} ψ).op τ)) φ =
      α₂.1 (B.map (SSet.stdSimplex.objEquiv.{0} φ).op (p.app q τ))
    rw [coboundary_zmod2_eq, Mod2CapProduct.coboundary_apply]
    have h1 : (∑ i : Fin 3, β (E.map (SSet.stdSimplex.objEquiv.{0} (Δ[q.unop.len].δ i φ)).op τ)) =
        Mod2CapProduct.coboundary E 1 β (E.map (SSet.stdSimplex.objEquiv.{0} φ).op τ) := by
      rw [Mod2CapProduct.coboundary_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      change β (E.map (SimplexCategory.δ i ≫ SSet.stdSimplex.objEquiv.{0} φ).op τ) =
        β (E.δ i (E.map (SSet.stdSimplex.objEquiv.{0} φ).op τ))
      rw [op_comp, E.map_comp]; rfl
    rw [h1, hβ]; change α₂.1 (p.app (op ⦋2⦌) (E.map (SSet.stdSimplex.objEquiv.{0} φ).op τ)) = _
    have hnat := ConcreteCategory.congr_hom (p.naturality (SSet.stdSimplex.objEquiv.{0} φ).op) τ
    exact congrArg α₂.1 hnat

/-- The classifying map `fB` of `fibrationMorphOfCoboundary` pulls `em2FundClass` back to `[α₂]`. -/
theorem fibrationMorphOfCoboundary_pullback_em2FundClass {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (α₂ : Mod2CapProduct.cocycles B 2) (β : Mod2Cochain E 1)
    (hβ : Mod2CapProduct.coboundary E 1 β = Mod2CapProduct.cochainMap p 2 α₂.1) :
    Mod2CapProduct.cohomologyMap (fibrationMorphOfCoboundary T α₂ β hβ).fB 2 em2FundClass =
      Mod2CapProduct.cohomologyMk B 2 α₂ := by
  rw [em2FundClass, Mod2CapProduct.cohomologyMap_mk]; congr 1; apply Subtype.ext; funext σ
  change α₂.1 (B.map (𝟙 ⦋2⦌).op σ) = α₂.1 σ; rw [op_id, B.map_id]; rfl

/-! ### 3. Universal Transgression Step and Fundamental Serre Differentials -/

/-- Universal `1`-cochain on `pathEM1` evaluating a `1`-simplex `β` on `id_1`. -/
def pathUnivCochain : Mod2Cochain pathEM1 1 :=
  fun β => β (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))

lemma coboundary_pathUnivCochain :
    Mod2CapProduct.coboundary pathEM1 1 pathUnivCochain =
      Mod2CapProduct.cochainMap pathEM1Proj 2 em2FundCocycle.1 := by
  funext β; rw [Mod2CapProduct.coboundary_apply]
  change (∑ i : Fin 3, (pathEM1.δ i β) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))) =
    (SimplicialEM.coboundary (ZMod 2) (Δ[2] : SSet.{0}) 1 β) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋2⦌))
  rw [coboundary_zmod2_eq (Δ[2] : SSet.{0}) 1 β]
  change (∑ i : Fin 3, (pathEM1.δ i β) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))) =
    ∑ i : Fin 3, β ((Δ[2] : SSet.{0}).δ i (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋2⦌)))
  refine Finset.sum_congr rfl fun i _ => congrArg β ?_
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp]
  change SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i) =
    SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i ≫ 𝟙 ⦋2⦌)
  rw [Category.comp_id]

lemma fiberIncl_pathUnivCochain :
    Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 1 pathUnivCochain =
      (em1BasisCochain 1).1 := by
  funext γ
  change (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)).app (op ⦋1⦌) γ (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) =
    if γ = em1NonDeg 1 then 1 else 0
  rw [fiberIncl_pathEM1_app]
  by_cases h : γ = em1NonDeg 1
  · rw [h, if_pos rfl]; change (if (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) 0 ≠ (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) 1 then (1 : ZMod 2) else 0) = 1
    rw [if_pos (by decide)]
  · rw [if_neg h]
    have hdeg : γ ∈ K1.degenerate 1 := by
      rw [K1.mem_degenerate_iff_notMem_nonDegenerate, em1_mem_nonDegenerate_iff]; exact h
    rcases hdeg with ⟨k, hk, φ, τ, hτ⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [← hτ]; change τ.1 _ = 0
    have h0 : ∀ a : (Δ[0] : SSet.{0}) _⦋1⦌, τ.1 a = 0 := fun a => by
      have h2 := congrFun τ.2 (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0))
      rw [coboundary_zmod2_eq, Mod2CapProduct.coboundary_apply, Fin.sum_univ_three] at h2
      have ha : ∀ j : Fin 3, Δ[0].δ j (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) = a := fun _ =>
        SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)
      simp_rw [ha] at h2
      rw [Mod2CapProduct.zmod2_add_self, zero_add] at h2; exact h2
    exact h0 _

/-- **Universal transgression step**: given `c : C^m(pathEM1)` with `δ c = p^*(γ)` and `γ(0) = 0`,
produces `cNext : C^{m+m}(pathEM1)` with `δ cNext = p^*(Sq^m γ)`, restricting on the fiber to
`(c|_K1) ⌣ (c|_K1)`. -/
private lemma transgression_step {m : ℕ} (c : Mod2Cochain pathEM1 m) (γ : Mod2CapProduct.cocycles K2 (m + 1))
    (hc : Mod2CapProduct.coboundary pathEM1 m c = Mod2CapProduct.cochainMap pathEM1Proj (m + 1) γ.1)
    (hγ0 : γ.1 (0 : K2 _⦋m + 1⦌) = 0) :
    ∃ (cNext : Mod2Cochain pathEM1 (m + m)) (γNext : Mod2CapProduct.cocycles K2 ((m + 1) + m)),
      Mod2CapProduct.cochainCast pathEM1 (by omega : m + m + 1 = (m + 1) + m) (Mod2CapProduct.coboundary pathEM1 (m + m) cNext) =
        Mod2CapProduct.cochainMap pathEM1Proj ((m + 1) + m) γNext.1 ∧
      Mod2CapProduct.cohomologyMk K2 ((m + 1) + m) γNext = ssetSq K2 (m + 1) m (Mod2CapProduct.cohomologyMk K2 (m + 1) γ) ∧
      Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) (m + m) cNext =
        cochainCup K1 (Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) m c)
          (Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) m c) ∧
      γNext.1 (0 : K2 _⦋(m + 1) + m⦌) = 0 := by
  let pγ := Mod2CapProduct.cochainMap pathEM1Proj (m + 1) γ.1
  let cNext : Mod2Cochain pathEM1 (m + m) := cochainCup pathEM1 c c + cupIAt (ssetToFaceComplex pathEM1) m (m + 1) 1 (m + m) c pγ
  let γNext : Mod2CapProduct.cocycles K2 ((m + 1) + m) :=
    ⟨cupIAt (ssetToFaceComplex K2) (m + 1) (m + 1) 1 ((m + 1) + m) γ.1 γ.1, by
      change Mod2CapProduct.coboundary K2 _ _ = 0; rw [← coboundary_sset_eq]
      exact SteenrodSquares.cupIAt_self_cocycle (ssetToFaceComplex K2) (m + 1) 1 ((m + 1) + m) γ.1
        (by rw [coboundary_sset_eq]; exact γ.2)⟩
  refine ⟨cNext, γNext, ?_, ?_, ?_, ?_⟩
  · have hpγd : Mod2CapProduct.coboundary pathEM1 (m + 1) pγ = 0 := by
      rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary K2 (m + 1) γ.1 = 0 from γ.2, map_zero]
    have hcup1 := coboundary_cupIAt_succ (ssetToFaceComplex pathEM1) m (m + 1) 0 (m + m) c pγ
    rw [coboundary_sset_eq, coboundary_sset_eq, coboundary_sset_eq, hc, hpγd, cupIAt_zero_right, add_zero] at hcup1
    have h1 : cupIAt (ssetToFaceComplex pathEM1) m (m + 1) 0 (m + m + 1) c pγ = cochainCup pathEM1 c pγ :=
      cupIAt_zero_eq_cochainCup pathEM1 c pγ
    have h2 : cupIAt (ssetToFaceComplex pathEM1) (m + 1) m 0 (m + m + 1) pγ c =
        cochainCast pathEM1 (Nat.add_right_comm m 1 m) (cochainCup pathEM1 pγ c) := by
      rw [← cupIAt_zero_eq_cochainCup pathEM1 pγ c, cochainCast_cupIAt]
    have hd_next : Mod2CapProduct.coboundary pathEM1 (m + m) cNext =
        cupIAt (ssetToFaceComplex pathEM1) (m + 1) (m + 1) 1 (m + m + 1) pγ pγ := by
      rw [map_add, coboundary_cochainCup, hc, hcup1, h1, h2]
      funext σ; simp only [Pi.add_apply]; generalize cochainCast pathEM1 (Nat.add_right_comm m 1 m) (cochainCup pathEM1 pγ c) σ = a
      generalize cochainCup pathEM1 c pγ σ = b; generalize cupIAt (ssetToFaceComplex pathEM1) (m + 1) (m + 1) 1 (m + m + 1) pγ pγ σ = d
      have hcancel : a + b + (d + b + a) = d := by
        rw [add_comm d b, add_assoc b d a, add_comm d a, ← add_assoc b a d, add_comm b a,
          ← add_assoc (a + b), Mod2CapProduct.zmod2_add_self, zero_add]
      exact hcancel
    rw [hd_next, cochainCast_cupIAt]; exact (cochainMap_cupIAt pathEM1Proj (m + 1) (m + 1) 1 ((m + 1) + m) γ.1 γ.1).symm
  · rw [ssetSq_mk_of_le K2 (Nat.le_succ m) γ]; congr 1; apply Subtype.ext
    rw [show (m + 1) - m = 1 by omega]
  · rw [map_add, Mod2CapProduct.cochainMap_cochainCup, cochainMap_cupIAt]
    have hp0 : Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) (m + 1) pγ = 0 := by
      funext σ; change γ.1 ((fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2) ≫ pathEM1Proj).app (op ⦋m + 1⦌) σ) = 0
      rw [fiberIncl_pathEM1_comp_proj]; exact hγ0
    rw [hp0, cupIAt_zero_right, add_zero]
  · let zMap : Δ[0] ⟶ K2 := SSet.const (simplicialEMBase (ZMod 2) 2)
    have hz : Mod2CapProduct.cochainMap zMap (m + 1) γ.1 = 0 := funext fun _ => hγ0
    have h0 := congrFun (cochainMap_cupIAt zMap (m + 1) (m + 1) 1 ((m + 1) + m) γ.1 γ.1)
      (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋(m + 1) + m⦌ ⦋0⦌ 0))
    rw [hz, cupIAt_zero_left] at h0; exact h0

private lemma fiber_vanish_of_F1 {m : ℕ} {x : NormCochain pathEM1 m}
    (hx : x ∈ (serreDGA pathEM1Proj).F 1 m) :
    normCochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) m x = 0 := by
  apply Subtype.ext; funext σ
  change x.1 ((fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)).app (op ⦋m⦌) σ) = 0
  refine hx _ ⟨0, by omega, SimplexCategory.const ⦋m⦌ ⦋0⦌ 0, simplicialEMBase (ZMod 2) 2, ?_⟩
  change (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2) ≫ pathEM1Proj).app (op ⦋m⦌) σ = _
  rw [fiberIncl_pathEM1_comp_proj]; rfl

/-- **Serre transgression theorem on `pathEM1Proj`**: any cochain `c : C^m(pathEM1)` (`m ≥ 1`) with
`δ c = p^*(γ)` represents an element of `E_{m+1}^{0, m}` whose differential `d_{m+1}` equals
`baseClassEr pathEM1Proj (m + 1) (m + 1) _ [γ]`; if `[c|_K1] ≠ 0` in `H^m(K1; 𝔽₂)`, then both
this differential and `[γ] ∈ H^{m+1}(K2; 𝔽₂)` are nonzero. -/
theorem serre_transgression_diff {m : ℕ} (hm : 1 ≤ m) (c : Mod2Cochain pathEM1 m)
    (γ : Mod2CapProduct.cocycles K2 (m + 1))
    (hc : Mod2CapProduct.coboundary pathEM1 m c = Mod2CapProduct.cochainMap pathEM1Proj (m + 1) γ.1) :
    let cBar : NormCochain pathEM1 m := normRetract pathEM1 m c
    ∃ hcZ : cBar ∈ (serreDGA pathEM1Proj).Z (m + 1) 0 m,
      (serreDGA pathEM1Proj).diff (m + 1) 0 m ((serreDGA pathEM1Proj).pageMk (m + 1) 0 m ⟨cBar, hcZ⟩) =
        (serreDGA pathEM1Proj).pageCast (m + 1) (Nat.zero_add (m + 1)).symm rfl
          (baseClassEr pathEM1Proj (m + 1) (m + 1) (by omega) (Mod2CapProduct.cohomologyMk K2 (m + 1) γ)) ∧
      (∀ hcK1 : Mod2CapProduct.coboundary K1 m (Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) m c) = 0,
        Mod2CapProduct.cohomologyMk K1 m ⟨_, hcK1⟩ ≠ 0 →
          (serreDGA pathEM1Proj).diff (m + 1) 0 m ((serreDGA pathEM1Proj).pageMk (m + 1) 0 m ⟨cBar, hcZ⟩) ≠ 0 ∧
          Mod2CapProduct.cohomologyMk K2 (m + 1) γ ≠ 0) := by
  intro cBar
  let γBar : normCocycles K2 (m + 1) := ⟨normRetract K2 (m + 1) γ.1, by
    change normCoboundary K2 (m + 1) (normRetract K2 (m + 1) γ.1) = 0
    rw [← normRetract_coboundary, show Mod2CapProduct.coboundary K2 (m + 1) γ.1 = 0 from γ.2, map_zero]⟩
  have hd_bar : normCoboundary pathEM1 m cBar = normCochainMap pathEM1Proj (m + 1) γBar.1 := by
    rw [← normRetract_coboundary, hc, normRetract_natural]
  have hcZ : cBar ∈ (serreDGA pathEM1Proj).Z (m + 1) 0 m :=
    ⟨(serreDGA pathEM1Proj).F_zero m ▸ Submodule.mem_top, by
      change normCoboundary pathEM1 m cBar ∈ (serreDGA pathEM1Proj).F (0 + (m + 1)) (m + 1)
      rw [Nat.zero_add, hd_bar]; exact (pullback_mem_Z (r := m + 1) γBar).1⟩
  have hdiff_eq : (serreDGA pathEM1Proj).diff (m + 1) 0 m ((serreDGA pathEM1Proj).pageMk (m + 1) 0 m ⟨cBar, hcZ⟩) =
      (serreDGA pathEM1Proj).pageCast (m + 1) (Nat.zero_add (m + 1)).symm rfl
        (baseClassEr pathEM1Proj (m + 1) (m + 1) (by omega) (Mod2CapProduct.cohomologyMk K2 (m + 1) γ)) := by
    rw [FilteredMod2DGA.diff_mk]
    have hγ_eq : (normCohomologyEquiv K2 (m + 1)).symm (Mod2CapProduct.cohomologyMk K2 (m + 1) γ) =
        normCohomologyMk K2 (m + 1) γBar := rfl
    simp only [baseClassEr, LinearMap.comp_apply, LinearEquiv.coe_coe, hγ_eq]
    change (serreDGA pathEM1Proj).pageMk (m + 1) (0 + (m + 1)) (m + 1) _ =
      (serreDGA pathEM1Proj).pageCast (m + 1) (Nat.zero_add (m + 1)).symm rfl ((serreDGA pathEM1Proj).pageMk (m + 1) (m + 1) (m + 1) _)
    rw [FilteredMod2DGA.pageCast_mk]; congr 1; exact Subtype.ext hd_bar
  refine ⟨hcZ, hdiff_eq, fun hcK1 hne => ?_⟩
  have hdiff_ne : (serreDGA pathEM1Proj).diff (m + 1) 0 m ((serreDGA pathEM1Proj).pageMk (m + 1) 0 m ⟨cBar, hcZ⟩) ≠ 0 := by
    intro h0; rcases ((serreDGA pathEM1Proj).mem_ker_diff_iff (m + 1) 0 m ⟨cBar, hcZ⟩).mp h0 with ⟨u, hu, w, hw, hcw⟩
    have hu_coc : normCoboundary pathEM1 m u = 0 :=
      (serreDGA pathEM1Proj).eq_zero_of_mem_F_of_lt (by omega : m + 1 < 0 + (m + 2)) hu.2
    have : Subsingleton (Mod2CapProduct.Cohomology pathEM1 m) := by
      cases m with | zero => omega | succ m' => exact pathEM1_contractible m'
    have hu_bd : normCohomologyMk pathEM1 m ⟨u, hu_coc⟩ = 0 := by
      apply (normCohomologyEquiv pathEM1 m).injective; exact Subsingleton.elim _ _
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp hu_bd with ⟨v, hv⟩
    rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, b, ⟨_, v2, _, rfl⟩, rfl⟩
    let u' : NormCochain pathEM1 (m' + 1) := u; let w1' : NormCochain pathEM1 (m' + 1) := w1; let v2' : NormCochain pathEM1 m' := v2
    change cBar = u' + (w1' + normCoboundary pathEM1 m' v2') at hcw
    let fI := fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)
    have hv' : normCoboundary pathEM1 m' v = u' := congrArg Subtype.val hv
    have hres : normCochainMap fI (m' + 1) cBar = normCoboundary K1 m' (normCochainMap fI m' (v + v2')) := by
      rw [hcw, map_add (normCochainMap fI (m' + 1)), map_add (normCochainMap fI (m' + 1)), fiber_vanish_of_F1 hw1.1, zero_add,
        ← hv', map_add (normCochainMap fI m'), map_add (normCoboundary K1 m'), normCochainMap_coboundary, normCochainMap_coboundary]
    apply hne; apply (normCohomologyEquiv K1 (m' + 1)).symm.injective; rw [map_zero]
    change normCohomologyMk K1 (m' + 1) ⟨normRetract K1 (m' + 1) (Mod2CapProduct.cochainMap fI (m' + 1) c), _⟩ = 0
    have hsub : (⟨normRetract K1 (m' + 1) (Mod2CapProduct.cochainMap fI (m' + 1) c),
        by change normCoboundary K1 (m' + 1) _ = 0; rw [← normRetract_coboundary, hcK1, map_zero]⟩ : normCocycles K1 (m' + 1)) =
      ⟨normCochainMap fI (m' + 1) cBar,
        by change normCoboundary K1 (m' + 1) _ = 0
           rw [show normCochainMap fI (m' + 1) cBar = normRetract K1 (m' + 1) (Mod2CapProduct.cochainMap fI (m' + 1) c) from
             normRetract_natural fI (m' + 1) c, ← normRetract_coboundary, hcK1, map_zero]⟩ :=
      Subtype.ext (normRetract_natural fI (m' + 1) c).symm
    rw [hsub]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, Subtype.ext hres.symm⟩
  exact ⟨hdiff_ne, fun hγ0 => hdiff_ne (by rw [hdiff_eq, hγ0, map_zero, map_zero])⟩

/-! ### 4. Explicit Differentials `d_2(u) = ι₂`, `d_3(u²) = Sq¹ ι₂`, and `d_5(u⁴) = [Sq² Sq¹ ι₂]` -/

private lemma em1_finrank_le_one (q : ℕ) : Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology K1 q) ≤ 1 := le_of_eq (em1Cohomology_finrank q)
private instance em1_finite (q : ℕ) : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology K1 q) := Module.Finite.equiv (em1CohomologyEquiv q).symm
private lemma pageCast_rfl_em2 {r p n : ℕ} (x : (serreDGA pathEM1Proj).Page r p n) : (serreDGA pathEM1Proj).pageCast r rfl rfl x = x :=
  Quotient.inductionOn' x fun _ => by change (serreDGA pathEM1Proj).pageCast r rfl rfl ((serreDGA pathEM1Proj).pageMk r p n _) = _; rw [FilteredMod2DGA.pageCast_mk]; rfl

/-- `H^1(K(ℤ/2, 2); 𝔽₂) = 0`. -/
theorem em2_H1_subsingleton : Subsingleton (Mod2CapProduct.Cohomology K2 1) := by
  have : Subsingleton (Mod2CapProduct.Cohomology pathEM1 1) := pathEM1_contractible 0
  have : Subsingleton ((serreDGA pathEM1Proj).Cohomology 1) := (serreDGACohomologyEquiv pathEM1Proj 1).toEquiv.subsingleton
  refine ⟨fun x y => ?_⟩
  have hbase : (serreDGA pathEM1Proj).baseEdge 1 ((serreE2Equiv pathEM1TrivialFibration 1 0 (em1_finrank_le_one 0)).symm (x ⊗ₜ SimplicialSerre.cohomologyOne K1)) =
      (serreDGA pathEM1Proj).baseEdge 1 ((serreE2Equiv pathEM1TrivialFibration 1 0 (em1_finrank_le_one 0)).symm (y ⊗ₜ SimplicialSerre.cohomologyOne K1)) :=
    Subsingleton.elim _ _
  have htmul : x ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne K1 = y ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne K1 :=
    (serreE2Equiv pathEM1TrivialFibration 1 0 (em1_finrank_le_one 0)).symm.injective ((serreDGA pathEM1Proj).baseEdge_one_injective hbase)
  let e0 : Mod2CapProduct.Cohomology K1 0 ≃ₗ[ZMod 2] ZMod 2 := em1CohomologyEquiv 0
  let eval1 : Mod2CapProduct.Cohomology K2 1 ⊗[ZMod 2] Mod2CapProduct.Cohomology K1 0 →ₗ[ZMod 2] Mod2CapProduct.Cohomology K2 1 :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => e0 b • a
            map_add' := fun _ _ => by rw [map_add, add_smul]
            map_smul' := fun _ _ => by simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul] }
        map_add' := fun _ _ => LinearMap.ext fun _ => smul_add _ _ _
        map_smul' := fun _ _ => LinearMap.ext fun _ => smul_comm _ _ _ }
  have h1_eq : normCochainOne K1 = em1BasisCochain 0 := Subtype.ext <| funext fun γ => by
    have hγ : γ = em1NonDeg 0 := by
      rw [← em1_mem_nonDegenerate_iff]; exact mem_nonDegenerate_zero K1 γ
    rw [hγ]; change (1 : ZMod 2) = if em1NonDeg 0 = em1NonDeg 0 then 1 else 0; rw [if_pos rfl]
  have h1_val : e0 (SimplicialSerre.cohomologyOne K1) = 1 := by
    have h1_gen : SimplicialSerre.cohomologyOne K1 = em1GenPow 0 := by
      unfold SimplicialSerre.cohomologyOne normUnitClass em1GenPow; congr 2; exact Subtype.ext h1_eq
    rw [h1_gen]; exact em1CohomologyEquiv_genPow 0
  have hev := congrArg eval1 htmul
  simpa [eval1, h1_val] using hev

/-- **`d_2(u) = ι₂`** in the Serre spectral sequence of `W K(ℤ/2, 1) → K(ℤ/2, 2)`, together with `em2FundClass ≠ 0`. -/
theorem em2_d2_u :
    (serreDGA pathEM1Proj).diff 2 0 1
      ((serreE2Equiv pathEM1TrivialFibration 0 1 (em1_finrank_le_one 1)).symm (SimplicialSerre.cohomologyOne K2 ⊗ₜ[ZMod 2] em1Gen)) =
      (serreE2Equiv pathEM1TrivialFibration 2 0 (em1_finrank_le_one 0)).symm (em2FundClass ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne K1) ∧
    em2FundClass ≠ 0 := by
  obtain ⟨hcZ, hdiff, hne⟩ := serre_transgression_diff (le_refl 1) pathUnivCochain em2FundCocycle coboundary_pathUnivCochain
  rw [pageCast_rfl_em2] at hdiff
  have hcK1 : Mod2CapProduct.coboundary K1 1 (Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 1 pathUnivCochain) = 0 := by
    rw [fiberIncl_pathUnivCochain]; exact congrArg Subtype.val (LinearMap.congr_fun (em1_normCoboundary_eq_zero 1) (em1BasisCochain 1))
  have hu_ne : Mod2CapProduct.cohomologyMk K1 1 ⟨_, hcK1⟩ ≠ 0 := by
    have heq : Mod2CapProduct.cohomologyMk K1 1 ⟨_, hcK1⟩ = em1Gen := by
      change Mod2CapProduct.cohomologyMk K1 1 _ = Mod2CapProduct.cohomologyMk K1 1 _; congr 1; exact Subtype.ext fiberIncl_pathUnivCochain
    rw [heq]; exact em1GenPow_ne_zero 1
  have hnz := hne hcK1 hu_ne
  have hclass : (serreDGA pathEM1Proj).pageMk 2 0 1 ⟨normRetract pathEM1 1 pathUnivCochain, hcZ⟩ =
      (serreE2Equiv pathEM1TrivialFibration 0 1 (em1_finrank_le_one 1)).symm (SimplicialSerre.cohomologyOne K2 ⊗ₜ[ZMod 2] em1Gen) := by
    apply ((serreDGA pathEM1Proj).pageSuccEquiv 1 0 (0 + 1)).injective
    have _ : Module.Finite (ZMod 2) (NormCohomology K1 1) := Module.Finite.equiv (normCohomologyEquiv K1 1).symm
    have hFn1 : Module.finrank (ZMod 2) (NormCohomology K1 1) ≤ 1 := by rw [(normCohomologyEquiv K1 1).finrank_eq]; exact em1_finrank_le_one 1
    simp only [serreE2Equiv, SimplicialSerre.cohomologyOne, LinearEquiv.symm_trans_apply, TensorProduct.congr_symm,
      TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply]
    change (serreDGA pathEM1Proj).pageSuccEquiv 1 0 (0 + 1) ((serreDGA pathEM1Proj).pageMk 2 0 (0 + 1) ⟨normRetract pathEM1 1 pathUnivCochain, hcZ⟩) =
      (serreDGA pathEM1Proj).pageSuccEquiv 1 0 (0 + 1) (e2FromNormTensor pathEM1TrivialFibration 0 1 hFn1 (normUnitClass K2 ⊗ₜ (normCohomologyEquiv K1 1).symm em1Gen))
    unfold normUnitClass; rw [FilteredMod2DGA.pageSuccEquiv_mk, pageSuccEquiv_e2FromNormTensor_tmul]
    congr 1; apply Subtype.ext; apply (e1FunEquiv pathEM1TrivialFibration 0 1).injective; funext b
    simp only [e1OfNormCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    change e1FunEquiv pathEM1TrivialFibration 0 1 ((serreDGA pathEM1Proj).pageMk 1 0 (0 + 1) ⟨normRetract pathEM1 1 pathUnivCochain, _⟩) b =
      (1 : ZMod 2) • (normCohomologyEquiv K1 1).symm em1Gen
    rw [one_smul]; apply (crossOmegaEquiv 0 1 K1).injective
    have hbd_empty : ∀ σ : (Δ[0] ⊗ K1) _⦋1 + 0⦌, σ ∉ (prodSubcomplex (SSet.boundary 0) K1).obj (op ⦋1 + 0⦌) := fun σ hσ => by
      have : σ.1 ∈ (SSet.boundary 0).obj (op ⦋1 + 0⦌) := hσ
      rw [SSet.mem_boundary_iff_notMem_range] at this; rcases this with ⟨j, hj⟩; exact hj ⟨0, Fin.ext (by omega)⟩
    let c0 : NormCochain (Δ[0] ⊗ K1) (1 + 0) :=
      ⟨cochainCast (Δ[0] ⊗ K1) (Nat.add_comm 0 1) (normCochainMap ((pathEM1TrivialFibration.triv b.1).inv ≫ simplexPullbackMap pathEM1Proj b.1) 1 (normRetract pathEM1 1 pathUnivCochain)).1,
        cochainCast_mem_norm _ _ (normCochainMap _ _ _).2⟩
    have hc0_fib : normCochainMap (fiberIncl pathEM1TrivialFibration b.1) 1 (normRetract pathEM1 1 pathUnivCochain) = em1BasisCochain 1 := by
      rw [normRetract_natural]
      let toPt : K1 ⟶ Δ[0] :=
        { app := fun q => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop ⦋0⦌ 0)
          naturality := fun _ _ _ => by ext _; exact SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega) }
      let c_b : ZMod 2 := hornCone (ZMod 2) 0 0 1 b.1.1 (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      have hsplit : Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration b.1) 1 pathUnivCochain =
          (em1BasisCochain 1).1 + Mod2CapProduct.cochainMap toPt 1 (fun _ => c_b) := by
        funext γ
        change γ.1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) +
            SimplicialEM.cochainMap (ZMod 2) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))) 1
              (hornCone (ZMod 2) 0 0 1 b.1.1) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) = (em1BasisCochain 1).1 γ + c_b
        have hγ1 := congrFun fiberIncl_pathUnivCochain γ
        change (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)).app (op ⦋1⦌) γ (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) = (em1BasisCochain 1).1 γ at hγ1
        rw [fiberIncl_pathEM1_app] at hγ1; rw [hγ1]; congr 1
      have hpt0 : normRetract Δ[0] 1 (fun _ => c_b) = 0 := Subtype.ext <| funext fun s =>
        (normRetract Δ[0] 1 (fun _ => c_b)).2 s ⟨0, Nat.zero_lt_one, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0,
          SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌), SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)⟩
      rw [hsplit, map_add, normRetract_of_norm, ← normRetract_natural, hpt0, map_zero, add_zero]
    have hc0_eq : c0.1 = (relCrossCochain (SSet.boundary 0) K1 (em1BasisCochain 1) (omegaCochain 0)).1.1 := by
      have h1 : c0.1 = Mod2CapProduct.cochainMap ((pathEM1TrivialFibration.triv b.1).inv ≫ simplexPullbackMap pathEM1Proj b.1) 1 (normRetract pathEM1 1 pathUnivCochain).1 := by
        change cochainCast _ (Nat.add_comm 0 1) _ = _; rw [show Nat.add_comm 0 1 = rfl from rfl, cochainCast_refl]; rfl
      rw [h1]; funext σ
      change (normRetract pathEM1 1 pathUnivCochain).1 (((pathEM1TrivialFibration.triv b.1).inv ≫ simplexPullbackMap pathEM1Proj b.1).app (op ⦋1⦌) σ) =
        Mod2CapProduct.cochainMap (snd Δ[0] K1) 1 (em1BasisCochain 1).1 ((Δ[0] ⊗ K1).map (frontFace 1 0).op σ) *
          (if ((Δ[0] ⊗ K1).map (backFace 1 0).op σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌) then 1 else 0)
      rw [if_pos (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)), mul_one,
        show (Δ[0] ⊗ K1).map (frontFace 1 0).op σ = σ by
          rw [show frontFace 1 0 = 𝟙 ⦋1⦌ from by ext k; rfl, op_id]
          exact ConcreteCategory.congr_hom ((Δ[0] ⊗ K1).map_id (op ⦋1⦌)) σ]
      have hprod : (prodZeroIso K1).inv.app (op ⦋1⦌) σ.2 = σ := Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
      change _ = (em1BasisCochain 1).1 σ.2; rw [← congrFun (congrArg Subtype.val hc0_fib) σ.2]
      change (normRetract pathEM1 1 pathUnivCochain).1 (((pathEM1TrivialFibration.triv b.1).inv ≫ simplexPullbackMap pathEM1Proj b.1).app (op ⦋1⦌) σ) =
        (normRetract pathEM1 1 pathUnivCochain).1 (((pathEM1TrivialFibration.triv b.1).inv ≫ simplexPullbackMap pathEM1Proj b.1).app (op ⦋1⦌) ((prodZeroIso K1).inv.app (op ⦋1⦌) σ.2))
      rw [hprod]
    have hcoc : normRelCoboundary (Δ[0] ⊗ K1) (prodSubcomplex (SSet.boundary 0) K1) (1 + 0) ⟨c0, fun σ h => absurd h (hbd_empty σ)⟩ = 0 :=
      Subtype.ext <| Subtype.ext <| by
        change Mod2CapProduct.coboundary (Δ[0] ⊗ K1) (1 + 0) c0.1 = 0; rw [hc0_eq]
        change Mod2CapProduct.coboundary (Δ[0] ⊗ K1) (1 + 0) (cochainCup (Δ[0] ⊗ K1) (Mod2CapProduct.cochainMap (snd Δ[0] K1) 1 (em1BasisCochain 1).1)
          (Mod2CapProduct.cochainMap (fst Δ[0] K1) 0 (omegaCochain 0).1.1)) = 0
        rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
          show Mod2CapProduct.coboundary K1 1 (em1BasisCochain 1).1 = 0 from congrArg Subtype.val (LinearMap.congr_fun (em1_normCoboundary_eq_zero 1) (em1BasisCochain 1)),
          show Mod2CapProduct.coboundary Δ[0] 0 (omegaCochain 0).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle 0)]
        simp
    rw [crossOmegaEquiv_e1FunEquiv, trivRel_cast_pullback_mk pathEM1TrivialFibration (Nat.add_comm 0 1) b _
      ⟨⟨c0, fun σ h => absurd h (hbd_empty σ)⟩, hcoc⟩ rfl]
    unfold em1Gen em1GenPow; rw [LinearEquiv.symm_apply_apply, crossOmegaEquiv_mk]
    congr 1; exact Subtype.ext (Subtype.ext (Subtype.ext hc0_eq))
  rw [← hclass, hdiff, serreE2Equiv_symm_base]; exact ⟨rfl, hnz.2⟩

/-- **`d_3(u²) = [Sq¹ ι₂] ≠ 0`** in `E_3^{3, 0}` and `Sq¹ ι₂ ≠ 0` in `H^3(K(ℤ/2, 2); 𝔽₂)`. -/
theorem em2_d3_u2 :
    ∃ (u2 : (serreDGA pathEM1Proj).Page 3 0 2),
      (serreDGA pathEM1Proj).diff 3 0 2 u2 =
        baseClassEr pathEM1Proj 3 3 (by omega) (ssetSq K2 2 1 em2FundClass) ∧
      (serreDGA pathEM1Proj).diff 3 0 2 u2 ≠ 0 ∧
      ssetSq K2 2 1 em2FundClass ≠ 0 := by
  obtain ⟨c2, γ3, hd2, hγ3, hfib2, _⟩ :=
    transgression_step pathUnivCochain em2FundCocycle coboundary_pathUnivCochain rfl
  rw [cochainCast_refl] at hd2
  obtain ⟨hcZ, hdiff, hne⟩ := serre_transgression_diff (by omega : 1 ≤ 2) c2 γ3 hd2
  rw [pageCast_rfl_em2] at hdiff
  have hfib_eq : Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 2 c2 = (em1BasisCochain 2).1 := by
    rw [hfib2, fiberIncl_pathUnivCochain]; exact congrArg Subtype.val (normCup_em1BasisCochain 1 1)
  have hcK1 : Mod2CapProduct.coboundary K1 2 (Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 2 c2) = 0 := by
    rw [hfib_eq]; exact congrArg Subtype.val (LinearMap.congr_fun (em1_normCoboundary_eq_zero 2) (em1BasisCochain 2))
  have hu2_ne : Mod2CapProduct.cohomologyMk K1 2 ⟨_, hcK1⟩ ≠ 0 := by
    have : Mod2CapProduct.cohomologyMk K1 2 ⟨_, hcK1⟩ = em1GenPow 2 := by change Mod2CapProduct.cohomologyMk K1 2 _ = Mod2CapProduct.cohomologyMk K1 2 _; congr 1; exact Subtype.ext hfib_eq
    rw [this]; exact em1GenPow_ne_zero 2
  obtain ⟨hd_ne, hγ_ne⟩ := hne hcK1 hu2_ne
  exact ⟨(serreDGA pathEM1Proj).pageMk 3 0 2 ⟨normRetract pathEM1 2 c2, hcZ⟩, hdiff.trans (congrArg _ hγ3), hd_ne, hγ3 ▸ hγ_ne⟩

/-- **`d_5(u⁴) = [Sq² Sq¹ ι₂] ≠ 0`** in `E_5^{5, 0}` and `Sq² Sq¹ ι₂ ≠ 0` in `H^5(K(ℤ/2, 2); 𝔽₂)`. -/
theorem em2_d5_u4 :
    ∃ (u4 : (serreDGA pathEM1Proj).Page 5 0 4),
      (serreDGA pathEM1Proj).diff 5 0 4 u4 = baseClassEr pathEM1Proj 5 5 (by omega) (ssetSq K2 3 2 (ssetSq K2 2 1 em2FundClass)) ∧
      (serreDGA pathEM1Proj).diff 5 0 4 u4 ≠ 0 ∧ ssetSq K2 3 2 (ssetSq K2 2 1 em2FundClass) ≠ 0 := by
  obtain ⟨c2, γ3, hd2, hγ3, hfib2, hγ30⟩ := transgression_step pathUnivCochain em2FundCocycle coboundary_pathUnivCochain rfl
  rw [cochainCast_refl] at hd2
  obtain ⟨c4, γ5, hd4, hγ5, hfib4, _⟩ := transgression_step c2 γ3 hd2 hγ30
  rw [cochainCast_refl] at hd4
  obtain ⟨hcZ, hdiff, hne⟩ := serre_transgression_diff (by omega : 1 ≤ 4) c4 γ5 hd4
  rw [pageCast_rfl_em2] at hdiff
  have hfib2_eq : Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 2 c2 = (em1BasisCochain 2).1 := by
    rw [hfib2, fiberIncl_pathUnivCochain]; exact congrArg Subtype.val (normCup_em1BasisCochain 1 1)
  have hfib4_eq : Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 4 c4 = (em1BasisCochain 4).1 := by
    rw [hfib4, hfib2_eq]; exact congrArg Subtype.val (normCup_em1BasisCochain 2 2)
  have hcK1 : Mod2CapProduct.coboundary K1 4 (Mod2CapProduct.cochainMap (fiberIncl pathEM1TrivialFibration (simplicialEMBase (ZMod 2) 2)) 4 c4) = 0 := by
    rw [hfib4_eq]; exact congrArg Subtype.val (LinearMap.congr_fun (em1_normCoboundary_eq_zero 4) (em1BasisCochain 4))
  have hu4_ne : Mod2CapProduct.cohomologyMk K1 4 ⟨_, hcK1⟩ ≠ 0 := by
    have : Mod2CapProduct.cohomologyMk K1 4 ⟨_, hcK1⟩ = em1GenPow 4 := by change Mod2CapProduct.cohomologyMk K1 4 _ = Mod2CapProduct.cohomologyMk K1 4 _; congr 1; exact Subtype.ext hfib4_eq
    rw [this]; exact em1GenPow_ne_zero 4
  obtain ⟨hd_ne, hγ_ne⟩ := hne hcK1 hu4_ne
  rw [hγ3] at hγ5
  exact ⟨(serreDGA pathEM1Proj).pageMk 5 0 4 ⟨normRetract pathEM1 4 c4, hcZ⟩, hdiff.trans (congrArg _ hγ5), hd_ne, hγ5 ▸ hγ_ne⟩

end SymmetryPhysics.Topology.GeometricBordism.SimplicialEM2
