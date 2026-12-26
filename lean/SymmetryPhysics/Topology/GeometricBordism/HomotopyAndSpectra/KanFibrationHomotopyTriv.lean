/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialHurewiczMap
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMPathSerre
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreE1

/-!
# Fiberwise Homotopy Triviality of Kan Fibrations Over Simplices and Eilenberg Pullbacks

Develops the simplicial lifting and homotopy-triviality tools underlying the Serre exact sequence
for arbitrary Kan fibrations `p : E ⟶ B`:

1. **Anodyne lifting for Kan fibrations (`anodyne_lift`, `fibration_rel_homotopy_lift₀`,
   `fibration_homotopy_lift₁`, `fibration_horn22_lift`):** homotopy lifting rel a subcomplex at
   `t = 0`, homotopy lifting at `t = 1`, and horn `Λ[2, 2]` lifting against any
   `HomotopicalAlgebra.Fibration`.
2. **Fiberwise homotopy triviality over `Δ[r]` (`kanFibration_over_simplex_homotopyEquiv`,
   `kanFibration_over_simplex_relCohomologyEquiv`, `kanFibration_over_simplex_relCohomologyEquiv_proj`,
   `fibration_simplexPullbackProj`, `simplexPullback_relCohomologyEquiv`):** every Kan fibration
   `q : X ⟶ Δ[r]` is fiberwise homotopy equivalent over `Δ[r]` to `Δ[r] ⊗ F` where
   `F = kanFiber q (lastVertex r)`, inducing `H^k(X, q⁻¹(∂Δ[r]); 𝔽₂) ≃ₗ H^k(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; 𝔽₂)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS

namespace SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv

/-! ### 1. Anodyne Lifting Lemmas for Kan Fibrations -/

section AnodyneLifting

/-- Any anodyne extension has the left lifting property against every Kan fibration. -/
lemma anodyne_lift {A X E B : SSet.{0}} {i : A ⟶ X} (hi : anodyneExtensions i)
    {p : E ⟶ B} [HomotopicalAlgebra.Fibration p] (f : A ⟶ E) (g : X ⟶ B)
    (hsq : f ≫ p = i ≫ g) : ∃ l : X ⟶ E, i ≫ l = f ∧ l ≫ p = g := by
  have : HasLiftingProperty i p := hi _ ((modelCategoryQuillen.fibration_iff _).mp inferInstance)
  exact ⟨(CommSq.mk hsq).lift, (CommSq.mk hsq).fac_left, (CommSq.mk hsq).fac_right⟩

private lemma mem_unionProd' {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex} {q : SimplexCategoryᵒᵖ}
    {x : X.obj q} {y : Y.obj q} :
    ((x, y) : (X ⊗ Y).obj q) ∈ (A.unionProd B).obj q ↔ y ∈ B.obj q ∨ x ∈ A.obj q :=
  Subcomplex.mem_unionProd_iff (S := A) (T := B) (x := (x, y))

private lemma ι₀_app' {X : SSet.{0}} {q : ℕ} (σ : X _⦋q⦌) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋q⦌) σ =
      (σ, (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) := by
  apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext a
  change (0 : ℕ) = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1; decide

private lemma ι₁_app' {X : SSet.{0}} {q : ℕ} (σ : X _⦋q⦌) :
    (ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋q⦌) σ =
      (σ, (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) := by
  apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext a
  change (1 : ℕ) = ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0).1; decide

private lemma horn10_eq {q : ℕ} (τ : Δ[1] _⦋q⦌) (hτ : τ ∈ Λ[1, 0].obj (op ⦋q⦌)) :
    τ = (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) := by
  apply stdSimplex.objEquiv.injective; ext a
  have hmem : ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0 := by
    by_contra ha
    have hlt : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 2 := ((stdSimplex.objEquiv τ).toOrderHom a).2
    have h1 : stdSimplex.asOrderHom τ a = 1 := Fin.ext (by change ((stdSimplex.objEquiv τ).toOrderHom a).1 = 1; omega)
    exact hτ (by ext x; fin_cases x <;> simp; exact ⟨a, h1⟩)
  change ((stdSimplex.objEquiv τ).toOrderHom a).1 = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1
  rw [hmem]; decide

private lemma horn11_eq {q : ℕ} (τ : Δ[1] _⦋q⦌) (hτ : τ ∈ Λ[1, 1].obj (op ⦋q⦌)) :
    τ = (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) := by
  apply stdSimplex.objEquiv.injective; ext a
  have hmem : ((stdSimplex.objEquiv τ).toOrderHom a).1 = 1 := by
    by_contra ha
    have hlt : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 2 := ((stdSimplex.objEquiv τ).toOrderHom a).2
    have h0 : stdSimplex.asOrderHom τ a = 0 := Fin.ext (by change ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0; omega)
    exact hτ (by ext x; fin_cases x <;> simp; exact ⟨a, h0⟩)
  change ((stdSimplex.objEquiv τ).toOrderHom a).1 = ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0).1
  rw [hmem]; decide

/-- Relative homotopy lifting at `t = 0` for any Kan fibration `p : E ⟶ B` and subcomplex `A ≤ X`. -/
lemma fibration_rel_homotopy_lift₀ {X E B : SSet.{0}} {p : E ⟶ B} [HomotopicalAlgebra.Fibration p]
    (A : X.Subcomplex) (u : X ⟶ E) (h : (A : SSet.{0}) ⊗ Δ[1] ⟶ E) (g : X ⊗ Δ[1] ⟶ B)
    (hcomm : A.ι ≫ u = ι₀ ≫ h) (hup : u ≫ p = ι₀ ≫ g) (hhp : h ≫ p = (A.ι ▷ Δ[1]) ≫ g) :
    ∃ K : X ⊗ Δ[1] ⟶ E, ι₀ ≫ K = u ∧ (A.ι ▷ Δ[1]) ≫ K = h ∧ K ≫ p = g := by
  let U : (X ⊗ Δ[1]).Subcomplex := A.unionProd Λ[1, 0]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι A Λ[1, 0] (anodyneExtensions.horn_ι 0)
  let f : (U : SSet.{0}) ⟶ E :=
    { app := fun q => TypeCat.ofHom fun x =>
        if hx : x.1.1 ∈ A.obj q then h.app q (⟨x.1.1, hx⟩, x.1.2) else u.app q x.1.1
      naturality := fun ⟨⟨q₁⟩⟩ ⟨⟨q₂⟩⟩ ψ => by
        ext ⟨⟨σ, τ⟩, hστ⟩
        change (if hx : X.map ψ σ ∈ A.obj (op ⦋q₂⦌) then h.app (op ⦋q₂⦌) (⟨X.map ψ σ, hx⟩, (Δ[1]).map ψ τ)
          else u.app (op ⦋q₂⦌) (X.map ψ σ)) = E.map ψ (if hx : σ ∈ A.obj (op ⦋q₁⦌) then h.app (op ⦋q₁⦌) (⟨σ, hx⟩, τ) else u.app (op ⦋q₁⦌) σ)
        by_cases hσ : σ ∈ A.obj (op ⦋q₁⦌)
        · have hσ' : X.map ψ σ ∈ A.obj (op ⦋q₂⦌) := A.map ψ hσ
          rw [dif_pos hσ, dif_pos hσ']
          exact ConcreteCategory.congr_hom (h.naturality ψ) ((⟨σ, hσ⟩, τ) : ((A : SSet.{0}) ⊗ Δ[1]) _⦋q₁⦌)
        · have hτ' : (Δ[1]).map ψ τ ∈ Λ[1, 0].obj (op ⦋q₂⦌) := Λ[1, 0].map ψ ((mem_unionProd'.mp hστ).resolve_right hσ)
          rw [dif_neg hσ]; by_cases hσ' : X.map ψ σ ∈ A.obj (op ⦋q₂⦌)
          · rw [dif_pos hσ']
            have happ : u.app (op ⦋q₂⦌) (X.map ψ σ) = h.app (op ⦋q₂⦌) (ι₀.app (op ⦋q₂⦌) ⟨X.map ψ σ, hσ'⟩) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋q₂⦌)) ⟨X.map ψ σ, hσ'⟩
            have hu : u.app (op ⦋q₂⦌) (X.map ψ σ) = E.map ψ (u.app (op ⦋q₁⦌) σ) :=
              ConcreteCategory.congr_hom (u.naturality ψ) σ
            rw [← hu, happ, ι₀_app' (X := (A : SSet.{0})) ⟨X.map ψ σ, hσ'⟩]
            exact congrArg (h.app (op ⦋q₂⦌)) (Prod.ext rfl (horn10_eq _ hτ'))
          · rw [dif_neg hσ']; exact ConcreteCategory.congr_hom (u.naturality ψ) σ }
  have hsq : f ≫ p = U.ι ≫ g := by
    ext ⟨⟨q⟩⟩ ⟨⟨σ, τ⟩, hστ⟩
    change p.app (op ⦋q⦌) (if hx : σ ∈ A.obj (op ⦋q⦌) then h.app (op ⦋q⦌) (⟨σ, hx⟩, τ) else u.app (op ⦋q⦌) σ) = g.app (op ⦋q⦌) (σ, τ)
    split_ifs with hσ
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hhp (op ⦋q⦌)) ((⟨σ, hσ⟩, τ) : ((A : SSet.{0}) ⊗ Δ[1]) _⦋q⦌)
    · have h1 : p.app (op ⦋q⦌) (u.app (op ⦋q⦌) σ) = g.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hup (op ⦋q⦌)) σ
      rw [h1, ι₀_app', ← horn10_eq τ ((mem_unionProd'.mp hστ).resolve_right hσ)]
  obtain ⟨K, hKf, hKp⟩ := anodyne_lift hU f g hsq
  refine ⟨K, ?_, ?_, hKp⟩
  · ext ⟨⟨q⟩⟩ σ
    let t0 : Δ[1] _⦋q⦌ := (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
    have hmem : ((σ, t0) : (X ⊗ Δ[1]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) := mem_unionProd'.mpr (Or.inl (fun hall => by
      rcases (hall ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ Set.range _ ∪ {0}) with ⟨a, ha⟩ | h0
      · have : (0 : ℕ) = 1 := congrArg Fin.val ha; omega
      · simp at h0))
    have hK' : K.app (op ⦋q⦌) (σ, t0) = f.app (op ⦋q⦌) ⟨(σ, t0), hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hKf (op ⦋q⦌)) ⟨(σ, t0), hmem⟩
    change K.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ) = u.app (op ⦋q⦌) σ
    rw [ι₀_app', hK']; change (if hx : σ ∈ A.obj (op ⦋q⦌) then h.app (op ⦋q⦌) (⟨σ, hx⟩, t0) else u.app (op ⦋q⦌) σ) = _
    split_ifs with hσ
    · have happ : u.app (op ⦋q⦌) σ = h.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) ⟨σ, hσ⟩) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋q⦌)) ⟨σ, hσ⟩
      rw [happ, ι₀_app' (X := (A : SSet.{0})) ⟨σ, hσ⟩]
    · rfl
  · ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
    have hK' : K.app (op ⦋q⦌) (σ, τ) = f.app (op ⦋q⦌) ⟨(σ, τ), mem_unionProd'.mpr (Or.inr hσ)⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hKf (op ⦋q⦌)) ⟨(σ, τ), mem_unionProd'.mpr (Or.inr hσ)⟩
    change K.app (op ⦋q⦌) (σ, τ) = h.app (op ⦋q⦌) (⟨σ, hσ⟩, τ)
    rw [hK']; change (if hx : σ ∈ A.obj (op ⦋q⦌) then _ else _) = _; rw [dif_pos hσ]

/-- Homotopy lifting at `t = 1` for any Kan fibration `p : E ⟶ B`. -/
lemma fibration_homotopy_lift₁ {X E B : SSet.{0}} {p : E ⟶ B} [HomotopicalAlgebra.Fibration p]
    (u : X ⟶ E) (g : X ⊗ Δ[1] ⟶ B) (hup : u ≫ p = ι₁ ≫ g) :
    ∃ K : X ⊗ Δ[1] ⟶ E, ι₁ ≫ K = u ∧ K ≫ p = g := by
  let U : (X ⊗ Δ[1]).Subcomplex := (⊥ : X.Subcomplex).unionProd Λ[1, 1]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι ⊥ Λ[1, 1] (anodyneExtensions.horn_ι 1)
  let f : (U : SSet.{0}) ⟶ E :=
    { app := fun q => TypeCat.ofHom fun x => u.app q x.1.1
      naturality := fun _ _ ψ => by ext x; exact ConcreteCategory.congr_hom (u.naturality ψ) x.1.1 }
  have hsq : f ≫ p = U.ι ≫ g := by
    ext ⟨⟨q⟩⟩ ⟨⟨σ, τ⟩, hστ⟩
    have h1 : p.app (op ⦋q⦌) (u.app (op ⦋q⦌) σ) = g.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hup (op ⦋q⦌)) σ
    change p.app (op ⦋q⦌) (u.app (op ⦋q⦌) σ) = g.app (op ⦋q⦌) (σ, τ)
    rw [h1, ι₁_app', ← horn11_eq τ ((mem_unionProd'.mp hστ).resolve_right (Set.notMem_empty σ))]
  obtain ⟨K, hKf, hKp⟩ := anodyne_lift hU f g hsq
  refine ⟨K, ?_, hKp⟩; ext ⟨⟨q⟩⟩ σ
  let t1 : Δ[1] _⦋q⦌ := (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
  have hmem : ((σ, t1) : (X ⊗ Δ[1]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) := mem_unionProd'.mpr (Or.inl (fun hall => by
    rcases (hall ▸ Set.mem_univ (0 : Fin 2) : (0 : Fin 2) ∈ Set.range _ ∪ {1}) with ⟨a, ha⟩ | h1
    · have : (1 : ℕ) = 0 := congrArg Fin.val ha; omega
    · simp at h1))
  have hK' : K.app (op ⦋q⦌) (σ, t1) = u.app (op ⦋q⦌) σ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hKf (op ⦋q⦌)) ⟨(σ, t1), hmem⟩
  change K.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) = u.app (op ⦋q⦌) σ; rw [ι₁_app', hK']

private def toF0 {q : SimplexCategoryᵒᵖ} (τ : (Δ[2] : SSet.{0}).obj q)
    (_ : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) : (Δ[1] : SSet.{0}).obj q :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a => ⟨((stdSimplex.objEquiv τ).toOrderHom a).1 - 1, by
        have hlt : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
        change _ < 2; omega⟩,
     fun _ _ hab => Nat.sub_le_sub_right ((stdSimplex.objEquiv τ).toOrderHom.monotone hab) 1⟩)

private def toF1 {q : SimplexCategoryᵒᵖ} (τ : (Δ[2] : SSet.{0}).obj q)
    (_ : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1) : (Δ[1] : SSet.{0}).obj q :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a => ⟨if ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0 then 0 else 1, by change (if _ then 0 else 1) < 2; split_ifs <;> omega⟩,
     fun a b hab => by
       have hm := (stdSimplex.objEquiv τ).toOrderHom.monotone hab
       change (if ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0 then 0 else 1) ≤ (if ((stdSimplex.objEquiv τ).toOrderHom b).1 = 0 then 0 else 1)
       split_ifs with h1 h2; exact le_rfl; omega; exact absurd (Nat.eq_zero_of_le_zero (by omega)) h1; exact le_rfl⟩)

private lemma horn22_cases {q : SimplexCategoryᵒᵖ} (τ : (Δ[2] : SSet.{0}).obj q) (hτ : τ ∈ Λ[2, 2].obj q) :
    (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) ∨ (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1) := by
  by_contra h; push Not at h; obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩⟩ := h
  exact hτ (by
    ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x
    · exact Or.inl ⟨a0, ha0⟩
    · exact Or.inl ⟨a1, ha1⟩
    · exact Or.inr rfl)

/-- Horn `Λ[2, 2]` lifting for any Kan fibration `p : E ⟶ B`. -/
lemma fibration_horn22_lift {X E B : SSet.{0}} {p : E ⟶ B} [HomotopicalAlgebra.Fibration p]
    (H₀ H₁ : X ⊗ Δ[1] ⟶ E) (g : X ⊗ Δ[2] ⟶ B) (hagree : ι₁ ≫ H₁ = ι₁ ≫ H₀)
    (h0p : H₀ ≫ p = (X ◁ stdSimplex.δ (0 : Fin 3)) ≫ g)
    (h1p : H₁ ≫ p = (X ◁ stdSimplex.δ (1 : Fin 3)) ≫ g) :
    ∃ W : X ⊗ Δ[2] ⟶ E, (X ◁ stdSimplex.δ (0 : Fin 3)) ≫ W = H₀ ∧
      (X ◁ stdSimplex.δ (1 : Fin 3)) ≫ W = H₁ ∧ W ≫ p = g := by
  let U : (X ⊗ Δ[2]).Subcomplex := (⊥ : X.Subcomplex).unionProd Λ[2, 2]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι ⊥ Λ[2, 2] (anodyneExtensions.horn_ι 2)
  have hf0 : ∀ {q : SimplexCategoryᵒᵖ} (τ : (Δ[2] : SSet.{0}).obj q) (hτ),
      (stdSimplex.δ (0 : Fin 3)).app q (toF0 τ hτ) = τ := fun τ hτ => by
    apply stdSimplex.objEquiv.injective; ext a
    have hpos : 0 < ((stdSimplex.objEquiv τ).toOrderHom a).1 := Nat.pos_of_ne_zero (fun h => hτ a (Fin.ext h))
    change ((0 : Fin 3).succAbove ((stdSimplex.objEquiv (toF0 τ hτ)).toOrderHom a)).1 = _
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _), Fin.val_succ]; change ((stdSimplex.objEquiv τ).toOrderHom a).1 - 1 + 1 = _; omega
  have hf1 : ∀ {q : SimplexCategoryᵒᵖ} (τ : (Δ[2] : SSet.{0}).obj q) (hτ),
      (stdSimplex.δ (1 : Fin 3)).app q (toF1 τ hτ) = τ := fun τ hτ => by
    apply stdSimplex.objEquiv.injective; ext a
    have hne : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 1 := fun h => hτ a (Fin.ext h)
    have hlt : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
    change ((1 : Fin 3).succAbove ((stdSimplex.objEquiv (toF1 τ hτ)).toOrderHom a)).1 = _
    by_cases h0 : ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0
    · rw [show (stdSimplex.objEquiv (toF1 τ hτ)).toOrderHom a = 0 from Fin.ext (by change (if _ = 0 then 0 else 1) = 0; rw [if_pos h0]), h0]; decide
    · rw [show (stdSimplex.objEquiv (toF1 τ hτ)).toOrderHom a = 1 from Fin.ext (by change (if _ = 0 then 0 else 1) = 1; rw [if_neg h0]),
        show ((1 : Fin 3).succAbove 1).1 = 2 by decide]; omega
  have hboth : ∀ {q : SimplexCategoryᵒᵖ} (σ : X.obj q) (τ : (Δ[2] : SSet.{0}).obj q)
      (h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) (h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1),
      H₀.app q (σ, toF0 τ h0) = H₁.app q (σ, toF1 τ h1) := fun {q} σ τ h0 h1 => by
    rcases q with ⟨⟨q⟩⟩
    have h2 : ∀ a, ((stdSimplex.objEquiv τ).toOrderHom a).1 = 2 := fun a => by
      have hlt : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h)
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 1 := fun h => h1 a (Fin.ext h); omega
    have ha0 : toF0 τ h0 = (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) :=
      stdSimplex.objEquiv.injective (by ext a; change ((stdSimplex.objEquiv τ).toOrderHom a).1 - 1 = 1; rw [h2 a])
    have ha1 : toF1 τ h1 = (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) :=
      stdSimplex.objEquiv.injective (by ext a; change (if ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0 then 0 else 1) = 1; rw [h2 a]; decide)
    rw [ha0, ha1]
    have h : H₁.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) = H₀.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) := ConcreteCategory.congr_hom (NatTrans.congr_app hagree (op ⦋q⦌)) σ
    rw [ι₁_app'] at h; exact h.symm
  let f : (U : SSet.{0}) ⟶ E :=
    { app := fun q => TypeCat.ofHom fun x =>
        if h0 : ∀ a, (stdSimplex.objEquiv x.1.2).toOrderHom a ≠ 0 then H₀.app q (x.1.1, toF0 x.1.2 h0)
        else H₁.app q (x.1.1, toF1 x.1.2 ((horn22_cases x.1.2 ((mem_unionProd'.mp x.2).resolve_right (Set.notMem_empty _))).resolve_left h0))
      naturality := fun q₁ q₂ ψ => by
        ext ⟨⟨σ, τ⟩, hστ⟩
        change (if h0 : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 0 then H₀.app q₂ (X.map ψ σ, toF0 _ h0)
          else H₁.app q₂ (X.map ψ σ, toF1 _ _)) = E.map ψ (if h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0 then H₀.app q₁ (σ, toF0 τ h0) else H₁.app q₁ (σ, toF1 τ _))
        by_cases h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0
        · have h0' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 0 := fun a => h0 (ψ.unop.toOrderHom a)
          rw [dif_pos h0, dif_pos h0']
          have hnat : H₀.app q₂ (X.map ψ σ, (Δ[1]).map ψ (toF0 τ h0)) = E.map ψ (H₀.app q₁ (σ, toF0 τ h0)) :=
            ConcreteCategory.congr_hom (H₀.naturality ψ) ((σ, toF0 τ h0) : (X ⊗ Δ[1]).obj q₁)
          rw [show (Δ[1]).map ψ (toF0 τ h0) = toF0 ((Δ[2]).map ψ τ) h0' from stdSimplex.objEquiv.injective (by ext a; rfl)] at hnat; exact hnat
        · have h1 := (horn22_cases τ ((mem_unionProd'.mp hστ).resolve_right (Set.notMem_empty _))).resolve_left h0
          have h1' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 1 := fun a => h1 (ψ.unop.toOrderHom a)
          rw [dif_neg h0]
          have hnat : H₁.app q₂ (X.map ψ σ, (Δ[1]).map ψ (toF1 τ h1)) = E.map ψ (H₁.app q₁ (σ, toF1 τ h1)) :=
            ConcreteCategory.congr_hom (H₁.naturality ψ) ((σ, toF1 τ h1) : (X ⊗ Δ[1]).obj q₁)
          rw [show (Δ[1]).map ψ (toF1 τ h1) = toF1 ((Δ[2]).map ψ τ) h1' from stdSimplex.objEquiv.injective (by ext a; rfl)] at hnat
          split_ifs with h0'
          · exact (hboth _ _ h0' h1').trans hnat
          · exact hnat }
  have hsq : f ≫ p = U.ι ≫ g := by
    ext q ⟨⟨σ, τ⟩, hστ⟩; change p.app q (if h0 : _ then _ else _) = g.app q (σ, τ)
    split_ifs with h0
    · have h : p.app q (H₀.app q (σ, toF0 τ h0)) = g.app q (σ, (stdSimplex.δ (0 : Fin 3)).app q (toF0 τ h0)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h0p q) ((σ, toF0 τ h0) : (X ⊗ Δ[1]).obj q)
      rwa [hf0 τ h0] at h
    · have h1a := (horn22_cases τ ((mem_unionProd'.mp hστ).resolve_right (Set.notMem_empty _))).resolve_left h0
      have h : p.app q (H₁.app q (σ, toF1 τ h1a)) = g.app q (σ, (stdSimplex.δ (1 : Fin 3)).app q (toF1 τ h1a)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h1p q) ((σ, toF1 τ h1a) : (X ⊗ Δ[1]).obj q)
      rwa [hf1 τ h1a] at h
  obtain ⟨W, hWf, hWp⟩ := anodyne_lift hU f g hsq
  refine ⟨W, ?_, ?_, hWp⟩
  · ext q ⟨σ, τ⟩
    have h0 : ∀ a, (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 3)).app q τ)).toOrderHom a ≠ 0 := fun _ => Fin.succ_ne_zero _
    have hmem : ((σ, (stdSimplex.δ (0 : Fin 3)).app q τ) : (X ⊗ Δ[2]).obj q) ∈ U.obj q :=
      mem_unionProd'.mpr (Or.inl (fun hall => by rcases (hall ▸ Set.mem_univ (0 : Fin 3) : (0 : Fin 3) ∈ Set.range _ ∪ {2}) with ⟨a, ha⟩ | h2; exact h0 a ha; simp at h2))
    have hW' : W.app q (σ, (stdSimplex.δ (0 : Fin 3)).app q τ) = f.app q ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hWf q) ⟨_, hmem⟩
    change W.app q (σ, (stdSimplex.δ (0 : Fin 3)).app q τ) = H₀.app q (σ, τ)
    rw [hW']; change (if h0' : _ then _ else _) = _; rw [dif_pos h0]
    congr 2; apply stdSimplex.objEquiv.injective; ext a
    change ((0 : Fin 3).succAbove ((stdSimplex.objEquiv τ).toOrderHom a)).1 - 1 = _; rw [Fin.succAbove_zero]; simp
  · ext q ⟨σ, τ⟩
    have h1 : ∀ a, (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 3)).app q τ)).toOrderHom a ≠ 1 := fun _ => Fin.succAbove_ne 1 _
    have hmem : ((σ, (stdSimplex.δ (1 : Fin 3)).app q τ) : (X ⊗ Δ[2]).obj q) ∈ U.obj q :=
      mem_unionProd'.mpr (Or.inl (fun hall => by rcases (hall ▸ Set.mem_univ (1 : Fin 3) : (1 : Fin 3) ∈ Set.range _ ∪ {2}) with ⟨a, ha⟩ | h2; exact h1 a ha; simp at h2))
    have hW' : W.app q (σ, (stdSimplex.δ (1 : Fin 3)).app q τ) = f.app q ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hWf q) ⟨_, hmem⟩
    change W.app q (σ, (stdSimplex.δ (1 : Fin 3)).app q τ) = H₁.app q (σ, τ)
    rw [hW']; change (if h0' : _ then _ else _) = _
    have htf1 : toF1 ((stdSimplex.δ (1 : Fin 3)).app q τ) h1 = τ := stdSimplex.objEquiv.injective (by
      ext a; change (if ((1 : Fin 3).succAbove ((stdSimplex.objEquiv τ).toOrderHom a)).1 = 0 then 0 else 1) = ((stdSimplex.objEquiv τ).toOrderHom a).1
      generalize (stdSimplex.objEquiv τ).toOrderHom a = v; fin_cases v <;> decide)
    split_ifs with h0'
    · exact (hboth σ _ h0' h1).trans (congrArg (fun t => H₁.app q (σ, t)) htf1)
    · exact congrArg (fun t => H₁.app q (σ, t)) htf1

end AnodyneLifting

/-! ### 2. Fiberwise Homotopy Triviality Over `Δ[r]` -/

section SimplexFiberwiseTriv

/-- Last vertex `r : Δ[r] _⦋0⦌`. -/
def lastVertex (r : ℕ) : (Δ[r] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (⦋0⦌.const ⦋r⦌ (Fin.last r))

/-- Linear deformation retraction `c_last : Δ[r] ⊗ Δ[1] ⟶ Δ[r]` from `𝟙 Δ[r]` at `t = 0` to
`const (lastVertex r)` at `t = 1`. -/
def simplexContractLast (r : ℕ) : (Δ[r] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[r] where
  app q := TypeCat.ofHom fun x =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => if (stdSimplex.objEquiv x.2).toOrderHom a = 0 then (stdSimplex.objEquiv x.1).toOrderHom a else Fin.last r,
       fun a b hab => by
         dsimp only
         have h1 := (stdSimplex.objEquiv x.1).toOrderHom.monotone hab
         have h2 := (stdSimplex.objEquiv x.2).toOrderHom.monotone hab
         split_ifs with ha hb hb
         · exact h1
         · exact Fin.le_last _
         · exact absurd (Fin.ext (Nat.eq_zero_of_le_zero (by simpa [hb] using Fin.le_def.mp h2))) ha
         · exact le_rfl⟩)
  naturality _ _ _ := by ext x; rfl

lemma simplexContractLast_ι₀ (r : ℕ) : (ι₀ : (Δ[r] : SSet.{0}) ⟶ Δ[r] ⊗ Δ[1]) ≫ simplexContractLast r = 𝟙 Δ[r] := by
  ext ⟨⟨q⟩⟩ σ a
  have h0 : (stdSimplex.objEquiv ((ι₀ : (Δ[r] : SSet.{0}) ⟶ Δ[r] ⊗ Δ[1]).app (op ⦋q⦌) σ).2).toOrderHom a = 0 := by
    rw [congrArg Prod.snd (ι₀_app' (X := (Δ[r] : SSet.{0})) σ)]; apply Fin.ext; change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1 = 0; decide
  change (if (stdSimplex.objEquiv ((ι₀ : (Δ[r] : SSet.{0}) ⟶ Δ[r] ⊗ Δ[1]).app (op ⦋q⦌) σ).2).toOrderHom a = 0 then
    (stdSimplex.objEquiv σ).toOrderHom a else Fin.last r).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1
  rw [if_pos h0]

lemma simplexContractLast_ι₁ (r : ℕ) : (ι₁ : (Δ[r] : SSet.{0}) ⟶ Δ[r] ⊗ Δ[1]) ≫ simplexContractLast r = SSet.const (lastVertex r) := by
  ext ⟨⟨q⟩⟩ σ a
  have h1 : (stdSimplex.objEquiv ((ι₁ : (Δ[r] : SSet.{0}) ⟶ Δ[r] ⊗ Δ[1]).app (op ⦋q⦌) σ).2).toOrderHom a = 1 := by
    rw [congrArg Prod.snd (ι₁_app' (X := (Δ[r] : SSet.{0})) σ)]; apply Fin.ext; change ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0).1 = 1; decide
  change (if (stdSimplex.objEquiv ((ι₁ : (Δ[r] : SSet.{0}) ⟶ Δ[r] ⊗ Δ[1]).app (op ⦋q⦌) σ).2).toOrderHom a = 0 then
    (stdSimplex.objEquiv σ).toOrderHom a else Fin.last r).1 = r
  rw [if_neg (by rw [h1]; decide)]; rfl

/-- **Fiberwise Homotopy Triviality over `Δ[r]`:** every Kan fibration `q : X ⟶ Δ[r]` is
fiberwise homotopy equivalent over `Δ[r]` to `Δ[r] ⊗ kanFiber q (lastVertex r)`. -/
theorem kanFibration_over_simplex_homotopyEquiv {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] :
    let F := kanFiber q (lastVertex r)
    ∃ (φ : Δ[r] ⊗ (F : SSet.{0}) ⟶ X) (ψ : X ⟶ Δ[r] ⊗ (F : SSet.{0}))
      (H₁ : (Δ[r] ⊗ (F : SSet.{0})) ⊗ Δ[1] ⟶ Δ[r] ⊗ (F : SSet.{0}))
      (H₂ : X ⊗ Δ[1] ⟶ X),
      φ ≫ q = fst Δ[r] (F : SSet.{0}) ∧ ψ ≫ fst Δ[r] (F : SSet.{0}) = q ∧
      ι₀ ≫ H₁ = φ ≫ ψ ∧ ι₁ ≫ H₁ = 𝟙 (Δ[r] ⊗ (F : SSet.{0})) ∧
      H₁ ≫ fst Δ[r] (F : SSet.{0}) = fst _ _ ≫ fst Δ[r] (F : SSet.{0}) ∧
      ι₀ ≫ H₂ = 𝟙 X ∧ ι₁ ≫ H₂ = ψ ≫ φ ∧ H₂ ≫ q = fst _ _ ≫ q := by
  let F := kanFiber q (lastVertex r)
  have hFp : F.ι ≫ q = SSet.const (lastVertex r) := by
    ext ⟨⟨d⟩⟩ x a; exact congrArg (fun t => (t a).1) ((kanFiber_mem_iff q (lastVertex r) _).mp x.2)
  obtain ⟨H, hH0, hHF, hHp⟩ := fibration_rel_homotopy_lift₀ (p := q) F (𝟙 X) (fst (F : SSet.{0}) Δ[1] ≫ F.ι)
    ((q ▷ Δ[1]) ≫ simplexContractLast r) (by rw [Category.comp_id]; ext ⟨⟨d⟩⟩ _; rfl)
    (by rw [Category.id_comp, ι₀_comp_assoc, simplexContractLast_ι₀, Category.comp_id])
    (by rw [Category.assoc, hFp, ← comp_whiskerRight_assoc, hFp]; ext ⟨⟨d⟩⟩ ⟨_, τ⟩ a
        change r = (if (stdSimplex.objEquiv τ).toOrderHom a = 0 then Fin.last r else Fin.last r).1; split_ifs <;> rfl)
  let rX : X ⟶ (F : SSet.{0}) := Subcomplex.lift (ι₁ ≫ H) (by
    rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩; rw [kanFiber_mem_iff]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by rw [Category.assoc, hHp, ι₁_comp_assoc, simplexContractLast_ι₁] : (ι₁ ≫ H) ≫ q = q ≫ SSet.const (lastVertex r)) (op ⦋d⦌)) σ)
  have hrX_F : F.ι ≫ rX = 𝟙 (F : SSet.{0}) := by
    rw [← cancel_mono F.ι, Category.assoc, Category.id_comp, Subcomplex.lift_ι, ← ι₁_comp_assoc, hHF]; ext ⟨⟨d⟩⟩ _; rfl
  let ψ : X ⟶ Δ[r] ⊗ (F : SSet.{0}) := CartesianMonoidalCategory.lift q rX
  obtain ⟨K, hK1, hKp⟩ := fibration_homotopy_lift₁ (p := q) (snd Δ[r] (F : SSet.{0}) ≫ F.ι)
    ((fst Δ[r] (F : SSet.{0}) ▷ Δ[1]) ≫ simplexContractLast r)
    (by rw [Category.assoc, hFp, ι₁_comp_assoc, simplexContractLast_ι₁]; ext ⟨⟨d⟩⟩ _ _; rfl)
  let φ : Δ[r] ⊗ (F : SSet.{0}) ⟶ X := ι₀ ≫ K
  have hφ_q : φ ≫ q = fst Δ[r] (F : SSet.{0}) := by
    dsimp only [φ]; rw [Category.assoc, hKp, ι₀_comp_assoc, simplexContractLast_ι₀, Category.comp_id]
  let H₁ := CartesianMonoidalCategory.lift (fst ((Δ[r] ⊗ (F : SSet.{0}))) Δ[1] ≫ fst Δ[r] (F : SSet.{0})) (K ≫ rX)
  let σ0 : Δ[2] ⟶ Δ[1] := stdSimplex.σ (0 : Fin 2)
  have hδ0_σ0 : stdSimplex.δ (0 : Fin 3) ≫ σ0 = 𝟙 Δ[1] :=
    (stdSimplex.{0}.map_comp _ _).symm.trans ((congrArg stdSimplex.{0}.map (by ext a; fin_cases a <;> rfl)).trans (stdSimplex.{0}.map_id ⦋1⦌))
  have hδ1_σ0 : stdSimplex.δ (1 : Fin 3) ≫ σ0 = 𝟙 Δ[1] :=
    (stdSimplex.{0}.map_comp _ _).symm.trans ((congrArg stdSimplex.{0}.map (by ext a; fin_cases a <;> rfl)).trans (stdSimplex.{0}.map_id ⦋1⦌))
  let g2 : X ⊗ Δ[2] ⟶ Δ[r] := (q ▷ Δ[2]) ≫ (Δ[r] ◁ σ0) ≫ simplexContractLast r
  obtain ⟨W, hW0, hW1, hWp⟩ := fibration_horn22_lift (p := q) ((ψ ▷ Δ[1]) ≫ K) H g2
    (by rw [ι₁_comp_assoc, hK1, ← Category.assoc, lift_snd]; exact (Subcomplex.lift_ι _ _).symm)
    (by rw [Category.assoc, hKp, ← comp_whiskerRight_assoc, lift_fst]; dsimp only [g2]
        rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hδ0_σ0, whiskerLeft_id, Category.id_comp])
    (by rw [hHp]; dsimp only [g2]; rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hδ1_σ0, whiskerLeft_id, Category.id_comp])
  let H₂ : X ⊗ Δ[1] ⟶ X := (X ◁ stdSimplex.δ (2 : Fin 3)) ≫ W
  refine ⟨φ, ψ, H₁, H₂, hφ_q, lift_fst q rX,
    CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, Category.assoc, lift_fst, hφ_q]; ext ⟨⟨d⟩⟩ _ _; rfl)
      (by rw [Category.assoc, lift_snd, Category.assoc, lift_snd]; rfl),
    CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, Category.id_comp]; ext ⟨⟨d⟩⟩ _ _; rfl)
      (by rw [Category.assoc, lift_snd, Category.id_comp, ← Category.assoc, hK1, Category.assoc, hrX_F, Category.comp_id]),
    lift_fst _ _, ?_, ?_, ?_⟩
  · have h : ι₀ ≫ (X ◁ stdSimplex.δ (2 : Fin 3)) = ι₀ ≫ (X ◁ stdSimplex.δ (1 : Fin 3)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by ext ⟨⟨d⟩⟩ _; rfl) (by
        ext ⟨⟨d⟩⟩ σ a
        change ((stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) ((ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) σ).2 a).1 =
          ((stdSimplex.δ (1 : Fin 3)).app (op ⦋d⦌) ((ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) σ).2 a).1
        rw [congrArg Prod.snd (ι₀_app' σ)]
        change ((2 : Fin 3).succAbove ((1 : Fin 2).succAbove 0)).1 = ((1 : Fin 3).succAbove ((1 : Fin 2).succAbove 0)).1; decide)
    dsimp only [H₂]; rw [← Category.assoc, h, Category.assoc, hW1, hH0]
  · have h : ι₁ ≫ (X ◁ stdSimplex.δ (2 : Fin 3)) = ι₀ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by ext ⟨⟨d⟩⟩ _; rfl) (by
        ext ⟨⟨d⟩⟩ σ a
        change ((stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) ((ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) σ).2 a).1 =
          ((stdSimplex.δ (0 : Fin 3)).app (op ⦋d⦌) ((ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) σ).2 a).1
        rw [congrArg Prod.snd (ι₁_app' σ), congrArg Prod.snd (ι₀_app' σ)]
        change ((2 : Fin 3).succAbove ((0 : Fin 2).succAbove 0)).1 = ((0 : Fin 3).succAbove ((1 : Fin 2).succAbove 0)).1; decide)
    dsimp only [H₂, φ]; rw [← Category.assoc, h, Category.assoc, hW0, ι₀_comp_assoc]
  · dsimp only [H₂, g2]; rw [Category.assoc, hWp]; ext ⟨⟨d⟩⟩ ⟨σ, τ⟩ a
    have h0 : (stdSimplex.objEquiv (σ0.app (op ⦋d⦌) ((stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) τ))).toOrderHom a = 0 := by
      change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((stdSimplex.objEquiv τ).toOrderHom a)) = 0
      generalize (stdSimplex.objEquiv τ).toOrderHom a = v; fin_cases v <;> decide
    change (if (stdSimplex.objEquiv (σ0.app (op ⦋d⦌) ((stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) τ))).toOrderHom a = 0 then
      (stdSimplex.objEquiv (q.app (op ⦋d⦌) σ)).toOrderHom a else Fin.last r).1 = _; rw [if_pos h0]; rfl

/-- Relative mod-2 cohomology isomorphism induced by fiberwise homotopy triviality of any Kan
fibration `q : X ⟶ Δ[r]`. -/
def kanFibration_over_simplex_relCohomologyEquiv {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] (k : ℕ) :
    let F := kanFiber q (lastVertex r)
    NormRelCohomology X ((SSet.boundary r).preimage q) k ≃ₗ[ZMod 2]
      NormRelCohomology (Δ[r] ⊗ (F : SSet.{0})) (prodSubcomplex (SSet.boundary r) (F : SSet.{0})) k :=
  let F := kanFiber q (lastVertex r)
  let hex := kanFibration_over_simplex_homotopyEquiv q
  let φ := hex.choose
  let ψ := hex.choose_spec.choose
  let H₁ := hex.choose_spec.choose_spec.choose
  let H₂ := hex.choose_spec.choose_spec.choose_spec.choose
  have hφq := hex.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hψfst := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hH₁0 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hH₁1 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hH₁fst := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hH₂0 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hH₂1 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hH₂q := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
  have hφ_bd : ∀ m (σ : (Δ[r] ⊗ (F : SSet.{0})) _⦋m⦌),
      σ ∈ (prodSubcomplex (SSet.boundary r) (F : SSet.{0})).obj (op ⦋m⦌) →
      φ.app (op ⦋m⦌) σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋m⦌) := fun m σ hσ => by
    change q.app (op ⦋m⦌) (φ.app (op ⦋m⦌) σ) ∈ (SSet.boundary r).obj (op ⦋m⦌)
    have h1 : q.app (op ⦋m⦌) (φ.app (op ⦋m⦌) σ) = σ.1 := ConcreteCategory.congr_hom (NatTrans.congr_app hφq (op ⦋m⦌)) σ
    rw [h1]; exact hσ
  have hψ_bd : ∀ m (σ : X _⦋m⦌), σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋m⦌) →
      ψ.app (op ⦋m⦌) σ ∈ (prodSubcomplex (SSet.boundary r) (F : SSet.{0})).obj (op ⦋m⦌) := fun m σ hσ => by
    change (ψ.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌)
    have h1 : (ψ.app (op ⦋m⦌) σ).1 = q.app (op ⦋m⦌) σ := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψfst (op ⦋m⦌)) σ; exact h
    rw [h1]; exact hσ
  LinearEquiv.ofLinearMap (normRelCohomologyMap φ hφ_bd k) (normRelCohomologyMap ψ hψ_bd k)
    (by
      have hcomp : (normRelCohomologyMap φ hφ_bd k).comp (normRelCohomologyMap ψ hψ_bd k) =
          normRelCohomologyMap (φ ≫ ψ) (fun m σ hσ => hψ_bd m _ (hφ_bd m σ hσ)) k :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      rw [hcomp]
      refine (normRelCohomologyMap_eq_of_homotopy _ (fun _ _ h => h) H₁ hH₁0 hH₁1 (fun m σ hσ => ?_) k).trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl)
      change (H₁.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌)
      have h1 : (H₁.app (op ⦋m⦌) σ).1 = σ.1.1 := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hH₁fst (op ⦋m⦌)) σ; exact h
      rw [h1]; exact hσ)
    (by
      have hcomp : (normRelCohomologyMap ψ hψ_bd k).comp (normRelCohomologyMap φ hφ_bd k) =
          normRelCohomologyMap (ψ ≫ φ) (fun m σ hσ => hφ_bd m _ (hψ_bd m σ hσ)) k :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      rw [hcomp]
      refine (normRelCohomologyMap_eq_of_homotopy (fun _ _ h => h) _ H₂ hH₂0 hH₂1 (fun m σ hσ => ?_) k).symm.trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl)
      change q.app (op ⦋m⦌) (H₂.app (op ⦋m⦌) σ) ∈ (SSet.boundary r).obj (op ⦋m⦌)
      have h1 : q.app (op ⦋m⦌) (H₂.app (op ⦋m⦌) σ) = q.app (op ⦋m⦌) σ.1 := ConcreteCategory.congr_hom (NatTrans.congr_app hH₂q (op ⦋m⦌)) σ
      rw [h1]; exact hσ)

lemma kanFibration_over_simplex_relCohomologyEquiv_proj {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] (k : ℕ) (x : NormRelCohomology Δ[r] (SSet.boundary r) k) :
    kanFibration_over_simplex_relCohomologyEquiv q k
      (normRelCohomologyMap (A₁ := (SSet.boundary r).preimage q) (A₂ := SSet.boundary r) q (fun _ _ h => h) k x) =
      normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) (kanFiber q (lastVertex r) : SSet.{0}))
        (A₂ := SSet.boundary r) (fst Δ[r] (kanFiber q (lastVertex r) : SSet.{0})) (fun _ _ h => h) k x := by
  have hφq := (kanFibration_over_simplex_homotopyEquiv q).choose_spec.choose_spec.choose_spec.choose_spec.1
  refine Quotient.inductionOn' x fun c => congrArg (normRelCohomologyMk _ _ k)
    (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  change c.1.1.1 (q.app (op ⦋k⦌) ((kanFibration_over_simplex_homotopyEquiv q).choose.app (op ⦋k⦌) σ)) = c.1.1.1 σ.1
  have h1 : q.app (op ⦋k⦌) ((kanFibration_over_simplex_homotopyEquiv q).choose.app (op ⦋k⦌) σ) = σ.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hφq (op ⦋k⦌)) σ
  rw [h1]

/-- For any Kan fibration `p : E ⟶ B` and simplex `b : B _⦋r⦌`, `simplexPullbackProj p b` is a Kan fibration. -/
instance fibration_simplexPullbackProj {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    {r : ℕ} (b : B _⦋r⦌) : HomotopicalAlgebra.Fibration (simplexPullbackProj p b) := by
  rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨k, ⟨i⟩⟩ := h
  refine ⟨fun {u v} huv => ?_⟩
  have : HasLiftingProperty Λ[k + 1, i].ι p := (anodyneExtensions.horn_ι i) _ ((modelCategoryQuillen.fibration_iff _).mp inferInstance)
  have sq : CommSq (u ≫ simplexPullbackMap p b) Λ[k + 1, i].ι p (v ≫ SSet.yonedaEquiv.symm b) := ⟨by
    ext ⟨⟨d⟩⟩ x
    have h2 : (u.app (op ⦋d⦌) x).1.2 = v.app (op ⦋d⦌) x.1 := by
      simpa [simplexPullbackProj] using ConcreteCategory.congr_hom (NatTrans.congr_app huv.w (op ⦋d⦌)) x
    exact (u.app (op ⦋d⦌) x).2.trans (congrArg (fun t => B.map (stdSimplex.objEquiv t).op b) h2)⟩
  let l : Δ[k + 1] ⟶ simplexPullback p b :=
    { app := fun q => TypeCat.ofHom fun σ => ⟨(sq.lift.app q σ, v.app q σ), ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right q) σ⟩
      naturality := fun _ _ ψ => by
        ext σ; apply Subtype.ext; exact Prod.ext
          (show sq.lift.app _ (Δ[k + 1].map ψ σ) = E.map ψ (sq.lift.app _ σ) from ConcreteCategory.congr_hom (sq.lift.naturality ψ) σ)
          (show v.app _ (Δ[k + 1].map ψ σ) = Δ[r].map ψ (v.app _ σ) from ConcreteCategory.congr_hom (v.naturality ψ) σ) }
  refine ⟨⟨⟨l, ?_, by ext q σ; rfl⟩⟩⟩
  ext q x; apply Subtype.ext; exact Prod.ext
    (show sq.lift.app q x.1 = (u.app q x).1.1 from ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left q) x)
    (show v.app q x.1 = (u.app q x).1.2 from by simpa [simplexPullbackProj] using (ConcreteCategory.congr_hom (NatTrans.congr_app huv.w q) x).symm)

/-- Over a base `B` with a unique `0`-simplex `b₀`, the fiber of `simplexPullbackProj p b` over
`lastVertex r` is canonically isomorphic to `kanFiber p b₀`. -/
def simplexPullback_fiber_iso {E B : SSet.{0}} (p : E ⟶ B) {b₀ : B _⦋0⦌}
    (hB0 : ∀ v : B _⦋0⦌, v = b₀) {r : ℕ} (b : B _⦋r⦌) :
    (kanFiber (simplexPullbackProj p b) (lastVertex r) : SSet.{0}) ≅ (kanFiber p b₀ : SSet.{0}) where
  hom :=
    { app := fun q => TypeCat.ofHom fun x => ⟨x.1.1.1, by
        rcases (Subcomplex.mem_ofSimplex_obj_iff (lastVertex r) _).mp x.2 with ⟨φ, hφ⟩
        refine (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨φ, ?_⟩
        change Δ[r].map φ.op (lastVertex r) = x.1.1.2 at hφ
        have hlast : B.map (⦋0⦌.const ⦋r⦌ (Fin.last r)).op b = b₀ := hB0 _
        have hfac : stdSimplex.objEquiv (Δ[r].map φ.op (lastVertex r)) = φ ≫ ⦋0⦌.const ⦋r⦌ (Fin.last r) := by ext a; rfl
        rw [x.1.2, ← hφ, hfac, op_comp, B.map_comp]; exact congrArg (B.map φ.op) hlast.symm⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun q => TypeCat.ofHom fun y =>
        ⟨⟨(y.1, Δ[r].map (q.unop.const ⦋0⦌ 0).op (lastVertex r)), by
          rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp y.2 with ⟨φ, hφ⟩
          have hφeq : φ = q.unop.const ⦋0⦌ 0 := by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)
          have hfac : stdSimplex.objEquiv (Δ[r].map (q.unop.const ⦋0⦌ 0).op (lastVertex r)) =
              q.unop.const ⦋0⦌ 0 ≫ ⦋0⦌.const ⦋r⦌ (Fin.last r) := by ext a; rfl
          rw [← hφ, hφeq, hfac, op_comp, B.map_comp]; exact congrArg (B.map (q.unop.const ⦋0⦌ 0).op) (hB0 _).symm⟩,
         (Subcomplex.mem_ofSimplex_obj_iff (lastVertex r) _).mpr ⟨q.unop.const ⦋0⦌ 0, rfl⟩⟩
      naturality := fun _ _ _ => by
        ext y; apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl (stdSimplex.objEquiv.injective (by ext a; rfl)) }
  hom_inv_id := by
    ext q x; apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl ?_
    rcases (Subcomplex.mem_ofSimplex_obj_iff (lastVertex r) _).mp x.2 with ⟨φ, hφ⟩
    change Δ[r].map φ.op (lastVertex r) = x.1.1.2 at hφ
    change Δ[r].map (q.unop.const ⦋0⦌ 0).op (lastVertex r) = x.1.1.2
    rw [← hφ, show φ = q.unop.const ⦋0⦌ 0 from by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)]
  inv_hom_id := by ext _ _; rfl

/-- Relative cohomology of `simplexPullback p b` equals `NormCohomology (kanFiber p b₀) q` over a
`0`-reduced base `B`. -/
def simplexPullback_relCohomologyEquiv {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    {b₀ : B _⦋0⦌} (hB0 : ∀ v : B _⦋0⦌, v = b₀) {r : ℕ} (b : B _⦋r⦌) (q : ℕ) :
    NormRelCohomology (simplexPullback p b) (pullbackBoundary p b) (r + q) ≃ₗ[ZMod 2]
      NormCohomology (kanFiber p b₀ : SSet.{0}) q :=
  let isoF := simplexPullback_fiber_iso p hB0 b
  let e1 := (normRelCohomologyCast (simplexPullback p b) (pullbackBoundary p b) (Nat.add_comm r q)).trans
    (kanFibration_over_simplex_relCohomologyEquiv (simplexPullbackProj p b) (q + r))
  let eAbs : Mod2CapProduct.Cohomology (kanFiber (simplexPullbackProj p b) (lastVertex r) : SSet.{0}) q ≃ₗ[ZMod 2]
      Mod2CapProduct.Cohomology (kanFiber p b₀ : SSet.{0}) q :=
    LinearEquiv.ofLinearMap (Mod2CapProduct.cohomologyMap isoF.inv q) (Mod2CapProduct.cohomologyMap isoF.hom q)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (cohomologyMk _ q) <| Subtype.ext <| funext fun σ => by
        change c.1 ((isoF.inv ≫ isoF.hom).app (op ⦋q⦌) σ) = c.1 σ; rw [isoF.inv_hom_id]; rfl)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (cohomologyMk _ q) <| Subtype.ext <| funext fun σ => by
        change c.1 ((isoF.hom ≫ isoF.inv).app (op ⦋q⦌) σ) = c.1 σ; rw [isoF.hom_inv_id]; rfl)
  e1.trans ((crossOmegaEquiv r q _).symm.trans ((normCohomologyEquiv _ q).trans (eAbs.trans (normCohomologyEquiv _ q).symm)))

/-- Concrete non-vacuous sanity check: `fst : Δ[0] ⊗ K(𝔽₂, 1) ⟶ Δ[0]` is a Kan fibration whose
fiberwise homotopy triviality identifies its degree-`0` relative cohomology with `𝔽₂`. -/
theorem kanFibrationTriv_sanity :
    let K1 := SimplicialEM.simplicialEM (ZMod 2) 1
    let p : Δ[0] ⊗ K1 ⟶ Δ[0] := fst Δ[0] K1
    HomotopicalAlgebra.Fibration p ∧
    Nontrivial (NormRelCohomology (Δ[0] ⊗ K1) ((SSet.boundary 0).preimage p) 0) := by
  let K1 := SimplicialEM.simplicialEM (ZMod 2) 1
  let p : Δ[0] ⊗ K1 ⟶ Δ[0] := fst Δ[0] K1
  have hp : HomotopicalAlgebra.Fibration p := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨k, ⟨i⟩⟩ := h
    refine ⟨fun {u v} huv => ?_⟩
    obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (u ≫ snd Δ[0] K1)
    refine ⟨⟨⟨CartesianMonoidalCategory.lift v σ, ?_, lift_fst v σ⟩⟩⟩
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst]; exact huv.w.symm)
      (by rw [Category.assoc, lift_snd]; exact hσ.symm)
  refine ⟨hp, ?_⟩
  let F := kanFiber p (lastVertex 0)
  have h1 : (normCohomologyEquiv (F : SSet.{0}) 0).symm (Mod2CapProduct.cohomologyOne (F : SSet.{0})) ≠ 0 := fun h0 => by
    have h1 := (normCohomologyEquiv (F : SSet.{0}) 0).symm.injective (h0.trans (map_zero _).symm)
    have h2 : evalAtBasepoint (⟨(lastVertex 0, SimplicialEM.simplicialEMBase (ZMod 2) 1),
        (kanFiber_mem_iff p (lastVertex 0) _).mpr rfl⟩ : (F : SSet.{0}) _⦋0⦌) (Mod2CapProduct.cohomologyOne (F : SSet.{0})) = 1 := rfl
    rw [h1, map_zero] at h2; exact zero_ne_one h2
  let e := (kanFibration_over_simplex_relCohomologyEquiv p 0).trans (crossOmegaEquiv 0 0 _).symm
  exact ⟨0, e.symm ((normCohomologyEquiv (F : SSet.{0}) 0).symm (Mod2CapProduct.cohomologyOne (F : SSet.{0}))),
    fun h => h1 (e.symm.injective (h.symm.trans (map_zero e.symm).symm))⟩

end SimplexFiberwiseTriv

end SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv
