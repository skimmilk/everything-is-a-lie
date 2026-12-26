/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialHurewicz

/-!
# Relative Boundary Homotopy and Boundary Extension for Kan Complexes

This module proves the simplex-boundary extension primitives used to construct homotopy inverses
and skeletal homotopies for single-group Kan complexes:

1. **Boundary factorization (`factor_through_δ_of_miss`, `factor_through_δ_of_boundary`):** any
   simplex in `Δ[d + 1]` missing a vertex `j` factors through `stdSimplex.δ j`.
2. **Cylinder gluing (`exists_cylinder_rel_of_same_end`):** two cylinders `Δ[d] ⊗ Δ[1] ⟶ E` with
   identical boundaries and common constant endpoint `const e₀` induce a homotopy rel `∂Δ[d]`
   between their `t = 0` faces (via `∂Δ[d].unionProd Λ[2, 2]`).
3. **Relative boundary homotopy (`exists_relHomotopy_of_eq_boundary`):** in any `0`-reduced Kan
   complex `E` with `Subsingleton (kanPi E e₀ d)`, any two `d`-simplices agreeing on `∂Δ[d]` are
   homotopic rel `∂Δ[d]`.
4. **Boundary extension (`exists_boundary_extend_of_relHomotopy`):** if a `Λ[d + 1, 0]`-fill of
   `g : ∂Δ[d + 1] ⟶ E` has `0`-th face homotopic rel `∂Δ[d]` to `boundary.ι 0 ≫ g`, then `g`
   extends to `Δ[d + 1] ⟶ E`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan

open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz

private lemma mem_unionProd' {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex} {q : ℕ}
    {x : X _⦋q⦌} {y : Y _⦋q⦌} :
    ((x, y) : (X ⊗ Y) _⦋q⦌) ∈ (A.unionProd B).obj (op ⦋q⦌) ↔ y ∈ B.obj (op ⦋q⦌) ∨ x ∈ A.obj (op ⦋q⦌) :=
  Subcomplex.mem_unionProd_iff (S := A) (T := B) (x := (x, y))

private lemma ι₀_app' {X : SSet.{0}} {q : ℕ} (σ : X _⦋q⦌) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋q⦌) σ =
      (σ, (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) := by
  apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext a
  change (0 : ℕ) = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1; simp [SimplexCategory.δ, Fin.succAbove]

private lemma ι₁_app' {X : SSet.{0}} {q : ℕ} (σ : X _⦋q⦌) :
    (ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋q⦌) σ =
      (σ, (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) := by
  apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext a
  change (1 : ℕ) = ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0).1; simp [SimplexCategory.δ, Fin.succAbove]

/-- Any simplex `σ : Δ[d + 1] _⦋q⦌` missing vertex `j : Fin (d + 2)` factors through `stdSimplex.δ j`. -/
lemma factor_through_δ_of_miss {d q : ℕ} (σ : Δ[d + 1] _⦋q⦌) (j : Fin (d + 2))
    (hj : ∀ a : Fin (q + 1), (stdSimplex.objEquiv σ).toOrderHom a ≠ j) :
    ∃ σ' : Δ[d] _⦋q⦌, (stdSimplex.δ j).app (op ⦋q⦌) σ' = σ := by
  let ψ : ⦋q⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk
    ⟨fun a => if h : ((stdSimplex.objEquiv σ).toOrderHom a).1 < j.1 then
        ⟨((stdSimplex.objEquiv σ).toOrderHom a).1, by have := j.2; change _ < d + 1; omega⟩
      else ⟨((stdSimplex.objEquiv σ).toOrderHom a).1 - 1, by
        have hlt : ((stdSimplex.objEquiv σ).toOrderHom a).1 < d + 2 := ((stdSimplex.objEquiv σ).toOrderHom a).2
        change _ < d + 1; omega⟩,
     fun a b hab => by
       have hm := (stdSimplex.objEquiv σ).toOrderHom.monotone hab
       have ha : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ j.1 := fun h => hj a (Fin.ext h)
       have hb : ((stdSimplex.objEquiv σ).toOrderHom b).1 ≠ j.1 := fun h => hj b (Fin.ext h)
       change (if h : _ then _ else _ : Fin (d + 1)).1 ≤ (if h : _ then _ else _ : Fin (d + 1)).1
       split_ifs <;> dsimp only <;> omega⟩
  refine ⟨stdSimplex.objEquiv.symm ψ, ?_⟩
  apply stdSimplex.objEquiv.injective; ext a
  have ha : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ j.1 := fun h => hj a (Fin.ext h)
  have hlt2 : ((stdSimplex.objEquiv σ).toOrderHom a).1 < d + 2 := ((stdSimplex.objEquiv σ).toOrderHom a).2
  change (j.succAbove (ψ.toOrderHom a)).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1
  by_cases hlt : ((stdSimplex.objEquiv σ).toOrderHom a).1 < j.1
  · have hv : (ψ.toOrderHom a).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1 := by
      change (if h : _ then _ else _ : Fin (d + 1)).1 = _; rw [dif_pos hlt]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change (ψ.toOrderHom a).1 < j.1; omega)]; exact hv
  · have hv : (ψ.toOrderHom a).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1 - 1 := by
      change (if h : _ then _ else _ : Fin (d + 1)).1 = _; rw [dif_neg hlt]
    rw [Fin.succAbove_of_le_castSucc _ _ (by change j.1 ≤ (ψ.toOrderHom a).1; omega)]
    change (ψ.toOrderHom a).1 + 1 = _; omega

/-- Every simplex of `∂Δ[d + 1]` factors through some face `stdSimplex.δ j : Δ[d] ⟶ Δ[d + 1]`. -/
lemma factor_through_δ_of_boundary {d q : ℕ} (σ : Δ[d + 1] _⦋q⦌) (hσ : σ ∈ ∂Δ[d + 1].obj (op ⦋q⦌)) :
    ∃ (j : Fin (d + 2)) (σ' : Δ[d] _⦋q⦌), (stdSimplex.δ j).app (op ⦋q⦌) σ' = σ := by
  have hns : ¬∀ x : Fin (d + 2), ∃ a : Fin (q + 1), (stdSimplex.objEquiv σ).toOrderHom a = x := hσ
  push Not at hns; obtain ⟨j, hj⟩ := hns
  obtain ⟨σ', hσ'⟩ := factor_through_δ_of_miss σ j hj
  exact ⟨j, σ', hσ'⟩

/-- Standard simplicial contraction of `Δ[d]` onto its last vertex `Fin.last d`. -/
private def simplexContract (d : ℕ) : (Δ[d] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[d] where
  app q := TypeCat.ofHom fun ⟨σ, τ⟩ =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => if (stdSimplex.objEquiv τ).toOrderHom a = 0 then (stdSimplex.objEquiv σ).toOrderHom a else Fin.last d,
       fun a b hab => by
         have hτ := (stdSimplex.objEquiv τ).toOrderHom.monotone hab
         have hσ := (stdSimplex.objEquiv σ).toOrderHom.monotone hab
         dsimp only; split_ifs with ha hb hb
         · exact hσ
         · exact Fin.le_last _
         · exfalso
           have h1 : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≤ ((stdSimplex.objEquiv τ).toOrderHom b).1 := hτ
           have h2 : ((stdSimplex.objEquiv τ).toOrderHom b).1 = 0 := congrArg Fin.val hb
           exact ha (Fin.ext (by omega))
         · exact le_rfl⟩)
  naturality _ _ _ := by ext ⟨σ, τ⟩; rfl

private lemma ι₀_simplexContract (d : ℕ) : ι₀ ≫ simplexContract d = 𝟙 Δ[d] := by
  ext ⟨⟨q⟩⟩ σ a
  change (if ((stdSimplex.objEquiv (ι₀.app (op ⦋q⦌) σ).2).toOrderHom a) = 0 then
    (stdSimplex.objEquiv σ).toOrderHom a else Fin.last d).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1
  rw [ι₀_app']
  have h0 : (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌)
      (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)))).toOrderHom a = 0 := by
    apply Fin.ext; change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1 = 0
    simp [SimplexCategory.δ, Fin.succAbove]
  rw [h0, if_pos rfl]

private lemma ι₁_simplexContract (d : ℕ) :
    ι₁ ≫ simplexContract d = SSet.const (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋d⦌ (Fin.last d))) := by
  ext ⟨⟨q⟩⟩ σ a
  change (if ((stdSimplex.objEquiv (ι₁.app (op ⦋q⦌) σ).2).toOrderHom a) = 0 then
    (stdSimplex.objEquiv σ).toOrderHom a else Fin.last d).1 = d
  rw [ι₁_app']
  have h1 : (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌)
      (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)))).toOrderHom a ≠ 0 := by
    intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  rw [if_neg h1]; rfl

/-- Two cylinders `P, Q : Δ[d] ⊗ Δ[1] ⟶ E` with the same boundary and common constant endpoint
`ι₁ ≫ P = ι₁ ≫ Q = SSet.const e₀` yield a homotopy `H : Δ[d] ⊗ Δ[1] ⟶ E` rel `∂Δ[d]` from
`ι₀ ≫ P` to `ι₀ ≫ Q`, by filling `∂Δ[d].unionProd Λ[2, 2] ⊆ Δ[d] ⊗ Δ[2]`. -/
private lemma exists_cylinder_rel_of_same_end {E : SSet.{0}} [KanComplex E] {e₀ : E _⦋0⦌} {d : ℕ}
    (P Q : Δ[d] ⊗ Δ[1] ⟶ E)
    (hP1 : ι₁ ≫ P = SSet.const e₀) (hQ1 : ι₁ ≫ Q = SSet.const e₀)
    (hb : (∂Δ[d].ι ▷ Δ[1]) ≫ P = (∂Δ[d].ι ▷ Δ[1]) ≫ Q) :
    ∃ H : Δ[d] ⊗ Δ[1] ⟶ E,
      ι₀ ≫ H = ι₀ ≫ P ∧ ι₁ ≫ H = ι₀ ≫ Q ∧
      (∂Δ[d].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ ∂Δ[d].ι ≫ ι₀ ≫ P := by
  let U : (Δ[d] ⊗ Δ[2]).Subcomplex := ∂Δ[d].unionProd Λ[2, 2]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι ∂Δ[d] Λ[2, 2] (anodyneExtensions.horn_ι 2)
  let σ0 : Δ[2] ⟶ Δ[1] := stdSimplex.σ (0 : Fin 2)
  let toF1 {q : ℕ} (τ : Δ[2] _⦋q⦌) (h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1) : Δ[1] _⦋q⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => if (stdSimplex.objEquiv τ).toOrderHom a = 0 then 0 else 1,
       fun a b hab => by
         have hm : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≤ ((stdSimplex.objEquiv τ).toOrderHom b).1 :=
           (stdSimplex.objEquiv τ).toOrderHom.monotone hab
         dsimp only; split_ifs with ha hb hb
         · exact le_rfl
         · exact Fin.zero_le _
         · exfalso; have h2 : ((stdSimplex.objEquiv τ).toOrderHom b).1 = 0 := congrArg Fin.val hb
           exact ha (Fin.ext (by omega))
         · exact le_rfl⟩)
  let toF0 {q : ℕ} (τ : Δ[2] _⦋q⦌) (h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) : Δ[1] _⦋q⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => if (stdSimplex.objEquiv τ).toOrderHom a = 1 then 0 else 1,
       fun a b hab => by
         have hm : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≤ ((stdSimplex.objEquiv τ).toOrderHom b).1 :=
           (stdSimplex.objEquiv τ).toOrderHom.monotone hab
         dsimp only; split_ifs with ha hb hb
         · exact le_rfl
         · exact Fin.zero_le _
         · exfalso
           have ha0 : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h)
           have hb1 : ((stdSimplex.objEquiv τ).toOrderHom b).1 = 1 := congrArg Fin.val hb
           exact ha (Fin.ext (by omega))
         · exact le_rfl⟩)
  have hσ0_f1 : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌) (h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1),
      σ0.app (op ⦋q⦌) τ = toF1 τ h1 := fun τ h1 => by
    apply stdSimplex.objEquiv.injective; ext a
    have hv : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
    have hne : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 1 := fun h => h1 a (Fin.ext h)
    change (Fin.predAbove 0 ((stdSimplex.objEquiv τ).toOrderHom a)).1 = (if _ then (0 : Fin 2) else 1).1
    by_cases h0 : (stdSimplex.objEquiv τ).toOrderHom a = 0
    · simp [h0, Fin.predAbove]
    · have h0' : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 0 := fun h => h0 (Fin.ext h)
      have h2 : (stdSimplex.objEquiv τ).toOrderHom a = 2 := Fin.ext (by change _ = 2; omega)
      simp [h2, Fin.predAbove]
  have hσ0_f0 : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌) (h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0),
      σ0.app (op ⦋q⦌) τ = toF0 τ h0 := fun τ h0 => by
    apply stdSimplex.objEquiv.injective; ext a
    have hv : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
    have h0' : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h)
    change (Fin.predAbove 0 ((stdSimplex.objEquiv τ).toOrderHom a)).1 = (if _ then (0 : Fin 2) else 1).1
    by_cases h1 : (stdSimplex.objEquiv τ).toOrderHom a = 1
    · simp [h1, Fin.predAbove]
    · have h1' : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 1 := fun h => h1 (Fin.ext h)
      have h2 : (stdSimplex.objEquiv τ).toOrderHom a = 2 := Fin.ext (by change _ = 2; omega)
      simp [h2, Fin.predAbove]
  have hboth : ∀ {q : ℕ} (σ : Δ[d] _⦋q⦌) (τ : Δ[2] _⦋q⦌)
      (h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1) (h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0),
      P.app (op ⦋q⦌) (σ, toF1 τ h1) = Q.app (op ⦋q⦌) (σ, toF0 τ h0) := by
    intro q σ τ h1 h0
    have htf1 : ((σ, toF1 τ h1) : (Δ[d] ⊗ Δ[1]) _⦋q⦌) = ι₁.app (op ⦋q⦌) σ := by
      rw [ι₁_app']; exact Prod.ext rfl (by
        apply stdSimplex.objEquiv.injective; ext a
        change (if (stdSimplex.objEquiv τ).toOrderHom a = 0 then (0 : Fin 2) else 1).1 = 1
        rw [if_neg (h0 a)]; rfl)
    have htf0 : ((σ, toF0 τ h0) : (Δ[d] ⊗ Δ[1]) _⦋q⦌) = ι₁.app (op ⦋q⦌) σ := by
      rw [ι₁_app']; exact Prod.ext rfl (by
        apply stdSimplex.objEquiv.injective; ext a
        change (if (stdSimplex.objEquiv τ).toOrderHom a = 1 then (0 : Fin 2) else 1).1 = 1
        rw [if_neg (h1 a)]; rfl)
    rw [htf1, htf0]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hP1 (op ⦋q⦌)) σ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hQ1 (op ⦋q⦌)) σ).symm
  have hhorn2 : ∀ {q : ℕ} {τ : Δ[2] _⦋q⦌}, τ ∈ Λ[2, 2].obj (op ⦋q⦌) →
      (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1) ∨ (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) := by
    intro q τ hτ
    have hns : ¬∀ x : Fin 3, x ∈ Set.range (stdSimplex.objEquiv τ).toOrderHom ∪ {2} :=
      fun h => hτ (Set.eq_univ_of_forall h)
    push Not at hns; obtain ⟨x, hx⟩ := hns
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hx
    have hxv : x.1 < 3 := x.2; have hx2 : x.1 ≠ 2 := fun h => hx.2 (Fin.ext h)
    rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
    · exact Or.inr fun a ha => hx.1 a (ha.trans (Fin.ext h0.symm))
    · have hx1 : x = 1 := Fin.ext (by change x.1 = 1; omega)
      exact Or.inl fun a ha => hx.1 a (ha.trans hx1.symm)
  let g : (U : SSet.{0}) ⟶ E :=
    { app := fun q => TypeCat.ofHom fun ⟨⟨σ, τ⟩, hmem⟩ =>
        if hσ : σ ∈ ∂Δ[d].obj q then P.app q (σ, σ0.app q τ)
        else if h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1 then P.app q (σ, toF1 τ h1)
        else Q.app q (σ, toF0 τ ((hhorn2 ((mem_unionProd'.mp hmem).resolve_right hσ)).resolve_left h1))
      naturality := fun p q ψ => by
        rcases p with ⟨⟨p⟩⟩; rcases q with ⟨⟨q⟩⟩; ext ⟨⟨σ, τ⟩, hmem⟩
        have hbP : ∀ (x : Δ[d] _⦋q⦌) (hx : x ∈ ∂Δ[d].obj (op ⦋q⦌)) (t : Δ[1] _⦋q⦌),
            P.app (op ⦋q⦌) (x, t) = Q.app (op ⦋q⦌) (x, t) := fun x hx t =>
          ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋q⦌))
            ((⟨x, hx⟩, t) : ((∂Δ[d] : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
        change (if hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌) then P.app (op ⦋q⦌) ((Δ[d]).map ψ σ, σ0.app (op ⦋q⦌) ((Δ[2]).map ψ τ))
          else if h1' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 1 then
            P.app (op ⦋q⦌) ((Δ[d]).map ψ σ, toF1 ((Δ[2]).map ψ τ) h1')
          else Q.app (op ⦋q⦌) ((Δ[d]).map ψ σ, toF0 ((Δ[2]).map ψ τ)
            ((hhorn2 ((mem_unionProd'.mp (U.map ψ hmem)).resolve_right hσ')).resolve_left h1'))) =
          E.map ψ (if hσ : σ ∈ ∂Δ[d].obj (op ⦋p⦌) then P.app (op ⦋p⦌) (σ, σ0.app (op ⦋p⦌) τ)
          else if h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1 then P.app (op ⦋p⦌) (σ, toF1 τ h1)
          else Q.app (op ⦋p⦌) (σ, toF0 τ ((hhorn2 ((mem_unionProd'.mp hmem).resolve_right hσ)).resolve_left h1)))
        by_cases hσ : σ ∈ ∂Δ[d].obj (op ⦋p⦌)
        · have hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌) := ∂Δ[d].map ψ hσ
          rw [dif_pos hσ', dif_pos hσ]
          have hσ0n : σ0.app (op ⦋q⦌) ((Δ[2]).map ψ τ) = (Δ[1]).map ψ (σ0.app (op ⦋p⦌) τ) :=
            ConcreteCategory.congr_hom (σ0.naturality ψ) τ
          have hPn : P.app (op ⦋q⦌) ((Δ[d]).map ψ σ, (Δ[1]).map ψ (σ0.app (op ⦋p⦌) τ)) =
              E.map ψ (P.app (op ⦋p⦌) (σ, σ0.app (op ⦋p⦌) τ)) :=
            ConcreteCategory.congr_hom (P.naturality ψ) ((σ, σ0.app (op ⦋p⦌) τ) : (Δ[d] ⊗ Δ[1]).obj (op ⦋p⦌))
          rw [hσ0n]; exact hPn
        · rw [dif_neg hσ]
          by_cases h1 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 1
          · rw [dif_pos h1]
            have h1' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 1 := fun a => h1 _
            have hPn : P.app (op ⦋q⦌) ((Δ[d]).map ψ σ, toF1 ((Δ[2]).map ψ τ) h1') =
                E.map ψ (P.app (op ⦋p⦌) (σ, toF1 τ h1)) := by
              have hP0 : P.app (op ⦋q⦌) ((Δ[d]).map ψ σ, (Δ[1]).map ψ (toF1 τ h1)) =
                  E.map ψ (P.app (op ⦋p⦌) (σ, toF1 τ h1)) :=
                ConcreteCategory.congr_hom (P.naturality ψ) ((σ, toF1 τ h1) : (Δ[d] ⊗ Δ[1]).obj (op ⦋p⦌))
              rw [show (Δ[1]).map ψ (toF1 τ h1) = toF1 ((Δ[2]).map ψ τ) h1' from by
                apply stdSimplex.objEquiv.injective; ext a; rfl] at hP0
              exact hP0
            by_cases hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌)
            · rw [dif_pos hσ', hσ0_f1 _ h1']; exact hPn
            · rw [dif_neg hσ', dif_pos h1']; exact hPn
          · rw [dif_neg h1]
            have h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0 :=
              (hhorn2 ((mem_unionProd'.mp hmem).resolve_right hσ)).resolve_left h1
            have h0' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 0 := fun a => h0 _
            have hQn : Q.app (op ⦋q⦌) ((Δ[d]).map ψ σ, toF0 ((Δ[2]).map ψ τ) h0') =
                E.map ψ (Q.app (op ⦋p⦌) (σ, toF0 τ h0)) := by
              have hQ0 : Q.app (op ⦋q⦌) ((Δ[d]).map ψ σ, (Δ[1]).map ψ (toF0 τ h0)) =
                  E.map ψ (Q.app (op ⦋p⦌) (σ, toF0 τ h0)) :=
                ConcreteCategory.congr_hom (Q.naturality ψ) ((σ, toF0 τ h0) : (Δ[d] ⊗ Δ[1]).obj (op ⦋p⦌))
              rw [show (Δ[1]).map ψ (toF0 τ h0) = toF0 ((Δ[2]).map ψ τ) h0' from by
                apply stdSimplex.objEquiv.injective; ext a; rfl] at hQ0
              exact hQ0
            by_cases hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌)
            · rw [dif_pos hσ', hσ0_f0 _ h0', hbP _ hσ']; exact hQn
            · rw [dif_neg hσ']; split_ifs with h1'
              · rw [hboth _ _ h1' h0']; exact hQn
              · exact hQn }
  obtain ⟨W, hW⟩ := anodyne_extend hU g
  refine ⟨(Δ[d] ◁ stdSimplex.δ (2 : Fin 3)) ≫ W, ?_, ?_, ?_⟩
  · ext ⟨⟨q⟩⟩ σ
    let t0 : Δ[1] _⦋q⦌ := (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
    have h1 : ∀ a, (stdSimplex.objEquiv ((stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t0)).toOrderHom a ≠ 1 := by
      intro a h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hmem : ((σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t0) : (Δ[d] ⊗ Δ[2]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd'.mpr (Or.inl fun hall => by
        rcases (hall ▸ Set.mem_univ (1 : Fin 3) : (1 : Fin 3) ∈ Set.range _ ∪ {2}) with ⟨a, ha⟩ | h2
        · exact h1 a ha
        · simp at h2)
    have hW' : W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t0) = g.app (op ⦋q⦌) ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hW (op ⦋q⦌)) ⟨_, hmem⟩
    have htf : toF1 _ h1 = t0 := by apply stdSimplex.objEquiv.injective; ext a; rfl
    change W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ).2) = P.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ)
    rw [ι₀_app']; change W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t0) = P.app (op ⦋q⦌) (σ, t0)
    rw [hW']; change (if hσ : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = _
    split_ifs with hσ
    · rw [hσ0_f1 _ h1, htf]
    · exact congrArg (fun t => P.app (op ⦋q⦌) (σ, t)) htf
  · ext ⟨⟨q⟩⟩ σ
    let t1 : Δ[1] _⦋q⦌ := (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
    let t0 : Δ[1] _⦋q⦌ := (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
    have h0 : ∀ a, (stdSimplex.objEquiv ((stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t1)).toOrderHom a ≠ 0 := by
      intro a h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
    have hmem : ((σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t1) : (Δ[d] ⊗ Δ[2]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd'.mpr (Or.inl fun hall => by
        rcases (hall ▸ Set.mem_univ (0 : Fin 3) : (0 : Fin 3) ∈ Set.range _ ∪ {2}) with ⟨a, ha⟩ | h2
        · exact h0 a ha
        · simp at h2)
    have hW' : W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t1) = g.app (op ⦋q⦌) ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hW (op ⦋q⦌)) ⟨_, hmem⟩
    have htf : toF0 _ h0 = t0 := by apply stdSimplex.objEquiv.injective; ext a; rfl
    change W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ).2) = Q.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ)
    rw [ι₁_app', ι₀_app']; change W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) t1) = Q.app (op ⦋q⦌) (σ, t0)
    rw [hW']; change (if hσ : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = _
    split_ifs with hσ h1
    · rw [hσ0_f0 _ h0, htf]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋q⦌))
        ((⟨σ, hσ⟩, t0) : ((∂Δ[d] : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
    · rw [hboth _ _ h1 h0, htf]
    · exact congrArg (fun t => Q.app (op ⦋q⦌) (σ, t)) htf
  · ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
    have hmem : ((σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) τ) : (Δ[d] ⊗ Δ[2]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd'.mpr (Or.inr hσ)
    have hW' : W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) τ) = g.app (op ⦋q⦌) ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hW (op ⦋q⦌)) ⟨_, hmem⟩
    change W.app (op ⦋q⦌) (σ, (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) τ) = P.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ)
    rw [hW']; change (if h : _ then _ else _) = _; rw [dif_pos hσ, ι₀_app']
    congr 2; apply stdSimplex.objEquiv.injective; ext a
    have hv : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 2 := ((stdSimplex.objEquiv τ).toOrderHom a).2
    change (Fin.predAbove 0 ((2 : Fin 3).succAbove ((stdSimplex.objEquiv τ).toOrderHom a))).1 = 0
    rcases Nat.eq_zero_or_pos ((stdSimplex.objEquiv τ).toOrderHom a).1 with h | h
    · have h0 : (stdSimplex.objEquiv τ).toOrderHom a = 0 := Fin.ext h; rw [h0]; rfl
    · have h1 : (stdSimplex.objEquiv τ).toOrderHom a = 1 := Fin.ext (by change _ = 1; omega); rw [h1]; rfl

/-- In a `0`-reduced Kan complex `E` with `Subsingleton (kanPi E e₀ d)`, any two `d`-simplices
agreeing on `∂Δ[d]` are simplicially homotopic rel `∂Δ[d]`. -/
lemma exists_relHomotopy_of_eq_boundary {E : SSet.{0}} [KanComplex E] {e₀ : E _⦋0⦌} {d : ℕ}
    (h0 : ∀ x : E _⦋0⦌, x = e₀) (htriv : Subsingleton (kanPi E e₀ d))
    (u v : Δ[d] ⟶ E) (hb : ∂Δ[d].ι ≫ u = ∂Δ[d].ι ≫ v) :
    ∃ H : Δ[d] ⊗ Δ[1] ⟶ E,
      ι₀ ≫ H = u ∧ ι₁ ≫ H = v ∧ (∂Δ[d].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ ∂Δ[d].ι ≫ u := by
  let P : Δ[d] ⊗ Δ[1] ⟶ E := simplexContract d ≫ u
  have hP0 : ι₀ ≫ P = u := by rw [← Category.assoc, ι₀_simplexContract, Category.id_comp]
  have hP1 : ι₁ ≫ P = SSet.const e₀ := by
    rw [← Category.assoc, ι₁_simplexContract]
    ext ⟨⟨q⟩⟩ σ
    have h0' : u.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋d⦌ (Fin.last d))) = e₀ := h0 _
    have hnat : u.app (op ⦋q⦌) ((Δ[d]).map (⦋q⦌.const ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋d⦌ (Fin.last d)))) =
        E.map (⦋q⦌.const ⦋0⦌ 0).op (u.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋d⦌ (Fin.last d)))) :=
      ConcreteCategory.congr_hom (u.naturality (⦋q⦌.const ⦋0⦌ 0).op)
        (stdSimplex.objEquiv.symm (⦋0⦌.const ⦋d⦌ (Fin.last d)))
    change u.app (op ⦋q⦌) ((Δ[d]).map (⦋q⦌.const ⦋0⦌ 0).op _) = constSimplex e₀ q
    rw [hnat, h0']
  obtain ⟨Q, hQ0, hQb⟩ := exists_cylinder_fill v ((∂Δ[d].ι ▷ Δ[1]) ≫ P) (by
    rw [ι₀_comp_assoc, hP0]; exact hb.symm)
  have hQ1b : ∂Δ[d].ι ≫ (ι₁ ≫ Q) = SSet.const e₀ := by
    rw [← ι₁_comp_assoc, hQb, ι₁_comp_assoc, hP1]; ext ⟨⟨q⟩⟩ _; rfl
  let v' : E.PtSimplex d e₀ := { map := ι₁ ≫ Q, comm := by rw [hQ1b]; ext ⟨⟨q⟩⟩ _; rfl }
  obtain ⟨R⟩ := kanPiMk_eq_iff.mp (htriv.elim (kanPiMk RelativeMorphism.const) (kanPiMk v'))
  let HL := relStruct_last_to_homotopy_symm R
  obtain ⟨Q', hQ'0, hQ'1, hQ'b⟩ := exists_cylinder_comp Q HL.h HL.h₀.symm (by
    rw [HL.rel]; ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hQ1b (op ⦋q⦌)) ⟨σ, hσ⟩).symm)
  obtain ⟨H, hH0, hH1, hHb⟩ := exists_cylinder_rel_of_same_end P Q' hP1 (hQ'1.trans HL.h₁)
    (hQ'b.trans hQb).symm
  exact ⟨H, hH0.trans hP0, hH1.trans (hQ'0.trans hQ0), by rw [hHb, hP0]⟩

/-- If `g : ∂Δ[d + 1] ⟶ E` is a boundary map and `K : Δ[d + 1] ⟶ E` fills `Λ[d + 1, 0]` so that
`stdSimplex.δ 0 ≫ K` is homotopic rel `∂Δ[d]` to `boundary.ι 0 ≫ g`, then `g` extends to `Δ[d + 1]`. -/
lemma exists_boundary_extend_of_relHomotopy {E : SSet.{0}} [KanComplex E] {d : ℕ}
    (g : (∂Δ[d + 1] : SSet.{0}) ⟶ E) (K : Δ[d + 1] ⟶ E)
    (hK : ∀ j : Fin (d + 2), j ≠ 0 → stdSimplex.δ j ≫ K = boundary.ι j ≫ g)
    (H : Δ[d] ⊗ Δ[1] ⟶ E) (hH0 : ι₀ ≫ H = stdSimplex.δ 0 ≫ K) (hH1 : ι₁ ≫ H = boundary.ι 0 ≫ g)
    (hHb : (∂Δ[d].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ ∂Δ[d].ι ≫ stdSimplex.δ 0 ≫ K) :
    ∃ K' : Δ[d + 1] ⟶ E, ∂Δ[d + 1].ι ≫ K' = g := by
  let toF0 {q : ℕ} (σ : Δ[d + 1] _⦋q⦌) (h0 : ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ 0) : Δ[d] _⦋q⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => ⟨((stdSimplex.objEquiv σ).toOrderHom a).1 - 1, by
         have hlt : ((stdSimplex.objEquiv σ).toOrderHom a).1 < d + 2 := ((stdSimplex.objEquiv σ).toOrderHom a).2
         have hne : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h)
         change _ < d + 1; omega⟩,
       fun a b hab => by
         have hm := (stdSimplex.objEquiv σ).toOrderHom.monotone hab
         change ((stdSimplex.objEquiv σ).toOrderHom a).1 - 1 ≤ ((stdSimplex.objEquiv σ).toOrderHom b).1 - 1
         omega⟩)
  have hδ0_toF0 : ∀ {q : ℕ} (σ : Δ[d + 1] _⦋q⦌) (h0 : ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ 0),
      (stdSimplex.δ (0 : Fin (d + 2))).app (op ⦋q⦌) (toF0 σ h0) = σ := fun σ h0 => by
    apply stdSimplex.objEquiv.injective; ext a
    have hne : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h)
    change (((stdSimplex.objEquiv σ).toOrderHom a).1 - 1) + 1 = ((stdSimplex.objEquiv σ).toOrderHom a).1
    omega
  have hmem_bdy : ∀ {q : ℕ} (σ : Δ[d + 1] _⦋q⦌)
      (h0 : ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ 0)
      (hmiss : ∃ j : Fin (d + 2), j ≠ 0 ∧ ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ j),
      toF0 σ h0 ∈ ∂Δ[d].obj (op ⦋q⦌) := by
    intro q σ h0 ⟨j, hj0, hj⟩ hsurj
    have hjv : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    have hjl : j.1 < d + 2 := j.2
    obtain ⟨a, ha⟩ := hsurj ⟨j.1 - 1, by omega⟩
    have ha' : ((stdSimplex.objEquiv σ).toOrderHom a).1 - 1 = j.1 - 1 := congrArg Fin.val ha
    have ha0 : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h)
    exact hj a (Fin.ext (by omega))
  let hb : (∂Δ[d + 1] : SSet.{0}) ⊗ Δ[1] ⟶ E :=
    { app := fun q => TypeCat.ofHom fun ⟨⟨σ, _⟩, τ⟩ =>
        if h0 : ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ 0 then H.app q (toF0 σ h0, τ)
        else K.app q σ
      naturality := fun p q ψ => by
        rcases p with ⟨⟨p⟩⟩; rcases q with ⟨⟨q⟩⟩; ext ⟨⟨σ, hσ⟩, τ⟩
        change (if h0' : ∀ a, (stdSimplex.objEquiv ((Δ[d + 1]).map ψ σ)).toOrderHom a ≠ 0 then
            H.app (op ⦋q⦌) (toF0 ((Δ[d + 1]).map ψ σ) h0', (Δ[1]).map ψ τ)
          else K.app (op ⦋q⦌) ((Δ[d + 1]).map ψ σ)) =
          E.map ψ (if h0 : ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ 0 then H.app (op ⦋p⦌) (toF0 σ h0, τ)
          else K.app (op ⦋p⦌) σ)
        by_cases h0 : ∀ a, (stdSimplex.objEquiv σ).toOrderHom a ≠ 0
        · have h0' : ∀ a, (stdSimplex.objEquiv ((Δ[d + 1]).map ψ σ)).toOrderHom a ≠ 0 := fun a => h0 _
          rw [dif_pos h0', dif_pos h0]
          have hHn : H.app (op ⦋q⦌) ((Δ[d]).map ψ (toF0 σ h0), (Δ[1]).map ψ τ) = E.map ψ (H.app (op ⦋p⦌) (toF0 σ h0, τ)) :=
            ConcreteCategory.congr_hom (H.naturality ψ) ((toF0 σ h0, τ) : (Δ[d] ⊗ Δ[1]).obj (op ⦋p⦌))
          rw [show (Δ[d]).map ψ (toF0 σ h0) = toF0 ((Δ[d + 1]).map ψ σ) h0' from by
            apply stdSimplex.objEquiv.injective; ext a; rfl] at hHn
          exact hHn
        · rw [dif_neg h0]
          have hKn := ConcreteCategory.congr_hom (K.naturality ψ) σ
          by_cases h0' : ∀ a, (stdSimplex.objEquiv ((Δ[d + 1]).map ψ σ)).toOrderHom a ≠ 0
          · rw [dif_pos h0']
            have hns : ¬∀ x : Fin (d + 2), ∃ a, (stdSimplex.objEquiv σ).toOrderHom a = x := hσ
            push Not at hns; obtain ⟨j, hj⟩ := hns
            have hj0 : j ≠ 0 := fun e => by subst e; exact h0 hj
            have htb : toF0 ((Δ[d + 1]).map ψ σ) h0' ∈ ∂Δ[d].obj (op ⦋q⦌) :=
              hmem_bdy _ h0' ⟨j, hj0, fun a => hj _⟩
            have hHrel : H.app (op ⦋q⦌) (toF0 _ h0', (Δ[1]).map ψ τ) =
                K.app (op ⦋q⦌) ((stdSimplex.δ 0).app (op ⦋q⦌) (toF0 _ h0')) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app hHb (op ⦋q⦌))
                ((⟨toF0 _ h0', htb⟩, (Δ[1]).map ψ τ) : ((∂Δ[d] : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
            rw [hHrel, hδ0_toF0 _ h0']; exact hKn
          · rw [dif_neg h0']; exact hKn }
  obtain ⟨W, hW0, hWb⟩ := exists_cylinder_fill K hb (by
    ext ⟨⟨q⟩⟩ ⟨σ, hσ⟩
    change K.app (op ⦋q⦌) σ = if h0 : _ then H.app (op ⦋q⦌) (toF0 σ h0, (ι₀.app (op ⦋q⦌) (toF0 σ h0)).2) else K.app (op ⦋q⦌) σ
    split_ifs with h0
    · have h0' : H.app (op ⦋q⦌) (toF0 σ h0, (ι₀.app (op ⦋q⦌) (toF0 σ h0)).2) =
          K.app (op ⦋q⦌) ((stdSimplex.δ 0).app (op ⦋q⦌) (toF0 σ h0)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hH0 (op ⦋q⦌)) (toF0 σ h0)
      rw [h0', hδ0_toF0 _ h0]
    · rfl)
  refine ⟨ι₁ ≫ W, ?_⟩
  ext ⟨⟨q⟩⟩ ⟨σ, hσ⟩
  have h1 : (∂Δ[d + 1].ι ≫ ι₁ ≫ W).app (op ⦋q⦌) ⟨σ, hσ⟩ = (ι₁ ≫ hb).app (op ⦋q⦌) ⟨σ, hσ⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (by rw [← ι₁_comp_assoc, hWb] :
      ∂Δ[d + 1].ι ≫ ι₁ ≫ W = ι₁ ≫ hb) (op ⦋q⦌)) ⟨σ, hσ⟩
  change (∂Δ[d + 1].ι ≫ ι₁ ≫ W).app (op ⦋q⦌) ⟨σ, hσ⟩ = g.app (op ⦋q⦌) ⟨σ, hσ⟩
  rw [h1]; change (if h0 : _ then H.app (op ⦋q⦌) (toF0 σ h0, (ι₁.app (op ⦋q⦌) (toF0 σ h0)).2) else K.app (op ⦋q⦌) σ) =
    g.app (op ⦋q⦌) ⟨σ, hσ⟩
  split_ifs with h0
  · have h1' : H.app (op ⦋q⦌) (toF0 σ h0, (ι₁.app (op ⦋q⦌) (toF0 σ h0)).2) =
        g.app (op ⦋q⦌) ((boundary.ι 0).app (op ⦋q⦌) (toF0 σ h0)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH1 (op ⦋q⦌)) (toF0 σ h0)
    rw [h1']; congr 1; apply Subtype.ext; exact hδ0_toF0 σ h0
  · have hns : ¬∀ x : Fin (d + 2), ∃ a, (stdSimplex.objEquiv σ).toOrderHom a = x := hσ
    push Not at hns; obtain ⟨j, hj⟩ := hns
    have hj0 : j ≠ 0 := fun e => by subst e; exact h0 hj
    obtain ⟨σ', hδj⟩ := factor_through_δ_of_miss σ j hj
    have hKj : K.app (op ⦋q⦌) ((stdSimplex.δ j).app (op ⦋q⦌) σ') = g.app (op ⦋q⦌) ((boundary.ι j).app (op ⦋q⦌) σ') :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hK j hj0) (op ⦋q⦌)) σ'
    have hbg : (⟨σ, hσ⟩ : (∂Δ[d + 1] : SSet.{0}) _⦋q⦌) = (boundary.ι j).app (op ⦋q⦌) σ' := Subtype.ext hδj.symm
    rw [hbg]; exact (congrArg (K.app (op ⦋q⦌)) hδj.symm).trans hKj

end SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan
