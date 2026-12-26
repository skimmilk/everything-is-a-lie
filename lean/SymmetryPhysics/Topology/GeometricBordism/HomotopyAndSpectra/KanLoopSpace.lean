/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMLoopFibration

/-!
# Simplicial Décalage Path Space, Loop Space, and Homotopy Fiber

Constructs the canonical Kan path–loop fibration and homotopy fibers for arbitrary pointed
simplicial sets `(X, x₀)` via right décalage (`⦋q⦌ ↦ ⦋q + 1⦌`):

1. `kanPathSpace X x₀` (`q`-simplices `{σ : X_{q+1} // vertexZero σ = x₀}`) with explicit
   contraction `kanPathSpace_contractible` and path projection `kanPathProj X x₀ : P X ⟶ X`,
   proved to be a Mathlib `HomotopicalAlgebra.Fibration` whenever `SSet.KanComplex X`.
2. `kanLoopSpace X x₀` (fiber of `kanPathProj` over `x₀`), proved to be a `KanComplex` when
   `X` is Kan, with the exact bijection
   `kanLoopPtSimplexEquiv : (kanLoopSpace X x₀).PtSimplex m * ≃ X.PtSimplex (m + 1) x₀`
   and functoriality `kanLoopMap`.
3. `kanHofib f y₀ := ssetPullback f (kanPathProj Y y₀)` with `Fibration (kanHofibProj f y₀)`,
   `KanComplex (kanHofib f y₀)`, and fiber inclusion `kanLoopSpace Y y₀ ⟶ kanHofib f y₀`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.KanLoop

/-! ### 1. Décalage Shift on `SimplexCategory` -/

section ShiftSimplex

/-- Shift simplex object `⦋q⦌ ↦ ⦋q + 1⦌`. -/
abbrev shiftObj (q : SimplexCategory) : SimplexCategory := ⦋q.len + 1⦌

/-- Functorial shift on morphisms fixing vertex `0` and shifting `a.succ ↦ (φ a).succ`. -/
def shiftMap {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) : shiftObj q₁ ⟶ shiftObj q₂ :=
  SimplexCategory.mkHom
    ⟨Fin.cases 0 (fun a => (φ.toOrderHom a).succ), fun x y hxy => by
      refine Fin.cases (fun _ => Fin.zero_le _) (fun a => ?_) x hxy
      refine Fin.cases (fun h => absurd h (not_le_of_gt (Fin.succ_pos a))) (fun b hab => ?_) y
      exact Fin.succ_le_succ_iff.mpr (φ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab))⟩

lemma shiftMap_zero {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) : (shiftMap φ).toOrderHom 0 = 0 := rfl
lemma shiftMap_succ {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) (a : Fin (q₁.len + 1)) :
    (shiftMap φ).toOrderHom a.succ = (φ.toOrderHom a).succ := rfl
lemma shiftMap_id (q : SimplexCategory) : shiftMap (𝟙 q) = 𝟙 (shiftObj q) := by
  ext x; refine Fin.cases rfl (fun _ => rfl) x
lemma shiftMap_comp {q₁ q₂ q₃ : SimplexCategory} (φ : q₁ ⟶ q₂) (ψ : q₂ ⟶ q₃) :
    shiftMap (φ ≫ ψ) = shiftMap φ ≫ shiftMap ψ := by
  ext x; refine Fin.cases rfl (fun _ => rfl) x
lemma shiftMap_δ {n : ℕ} (i : Fin (n + 2)) : shiftMap (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  ext x; refine Fin.cases ?_ (fun a => ?_) x
  · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)).symm
  · change (i.succAbove a).1 + 1 = (i.succ.succAbove a.succ).1
    simp only [Fin.succAbove, Fin.lt_def]; split_ifs <;> simp_all
    omega

/-- Constant map `q ⟶ ⦋0⦌`. -/
def toZero (q : SimplexCategory) : q ⟶ ⦋0⦌ := SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
/-- Inclusion of vertex `0` into `⦋q + 1⦌`. -/
def fromZero (q : SimplexCategory) : ⦋0⦌ ⟶ shiftObj q := SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
lemma fromZero_comp_shiftMap {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) :
    fromZero q₁ ≫ shiftMap φ = fromZero q₂ := by ext x; rfl
lemma δ_zero_comp_shiftMap {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) :
    SimplexCategory.δ (0 : Fin (q₁.len + 2)) ≫ shiftMap φ =
      φ ≫ SimplexCategory.δ (0 : Fin (q₂.len + 2)) := by
  ext x; exact congrArg Fin.val (by
    change (shiftMap φ).toOrderHom (Fin.succAbove 0 x) = Fin.succAbove 0 (φ.toOrderHom x); simp [shiftMap_succ])
lemma toZero_comp {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) : φ ≫ toZero q₂ = toZero q₁ := by
  ext x; exact congrArg Fin.val (Fin.eq_zero _).symm
lemma toZero_zero : toZero ⦋0⦌ = 𝟙 ⦋0⦌ := by ext x; exact congrArg Fin.val (Fin.eq_zero _).symm
/-- Constant `q`-simplex at `x₀ : X _⦋0⦌`. -/
def constSimplex (X : SSet.{0}) (x₀ : X _⦋0⦌) (q : SimplexCategory) : X.obj (op q) := X.map (toZero q).op x₀
lemma constSimplex_zero (X : SSet.{0}) (x₀ : X _⦋0⦌) : constSimplex X x₀ ⦋0⦌ = x₀ := by
  rw [constSimplex, toZero_zero, op_id, X.map_id]; rfl
lemma constSimplex_map (X : SSet.{0}) (x₀ : X _⦋0⦌) {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) :
    X.map φ.op (constSimplex X x₀ q₂) = constSimplex X x₀ q₁ := by
  rw [constSimplex, constSimplex, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp, toZero_comp]
lemma const_app_eq (S X : SSet.{0}) (x₀ : X _⦋0⦌) (q : SimplexCategory) (σ : S.obj (op q)) :
    (SSet.const x₀ : S ⟶ X).app (op q) σ = constSimplex X x₀ q := by
  have heq : SimplexCategory.const q ⦋0⦌ 0 = toZero q := by ext a; exact congrArg Fin.val (Fin.eq_zero _)
  change X.map (SimplexCategory.const q ⦋0⦌ 0).op x₀ = X.map (toZero q).op x₀; rw [heq]
lemma yonedaEquiv_const (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    SSet.yonedaEquiv (SSet.const x₀ : Δ[m] ⟶ X) = constSimplex X x₀ ⦋m⦌ :=
  const_app_eq Δ[m] X x₀ ⦋m⦌ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
/-- Vertex `0` of a `(q + 1)`-simplex `σ`. -/
def vertexZero {X : SSet.{0}} {q : SimplexCategory} (σ : X.obj (op (shiftObj q))) : X _⦋0⦌ :=
  X.map (fromZero q).op σ
/-- Face `0` of a `(q + 1)`-simplex `σ`. -/
def faceZero {X : SSet.{0}} {q : SimplexCategory} (σ : X.obj (op (shiftObj q))) : X.obj (op q) :=
  X.map (SimplexCategory.δ (0 : Fin (q.len + 2))).op σ
lemma vertexZero_shiftMap {X : SSet.{0}} {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂)
    (σ : X.obj (op (shiftObj q₂))) : vertexZero (X.map (shiftMap φ).op σ) = vertexZero σ := by
  rw [vertexZero, vertexZero, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp, fromZero_comp_shiftMap]
lemma faceZero_shiftMap {X : SSet.{0}} {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂)
    (σ : X.obj (op (shiftObj q₂))) : faceZero (X.map (shiftMap φ).op σ) = X.map φ.op (faceZero σ) := by
  rw [faceZero, faceZero, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp,
    δ_zero_comp_shiftMap, op_comp, X.map_comp]; rfl
private lemma yonedaEquiv_apply_symm {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) = x := Equiv.apply_symm_apply SSet.yonedaEquiv x

end ShiftSimplex

/-! ### 2. Décalage Kan Path Space `P(X, x₀)` and Path Fibration -/

section PathSpace

/-- Décalage path space `P(X, x₀)`: `q`-simplices are `(q + 1)`-simplices of `X` starting at `x₀`. -/
def kanPathSpace (X : SSet.{0}) (x₀ : X _⦋0⦌) : SSet.{0} where
  obj q := { σ : X.obj (op (shiftObj q.unop)) // vertexZero σ = x₀ }
  map φ := TypeCat.ofHom fun σ => ⟨X.map (shiftMap φ.unop).op σ.1,
    (vertexZero_shiftMap φ.unop σ.1).trans σ.2⟩
  map_id q := by
    ext σ; change X.map (shiftMap (𝟙 q.unop)).op σ.1 = σ.1
    rw [shiftMap_id, op_id, X.map_id]; rfl
  map_comp φ ψ := by
    ext σ; change X.map (shiftMap (ψ.unop ≫ φ.unop)).op σ.1 =
      X.map (shiftMap ψ.unop).op (X.map (shiftMap φ.unop).op σ.1)
    rw [shiftMap_comp, op_comp, X.map_comp]; rfl

/-- Basepoint `0`-simplex of `kanPathSpace X x₀`. -/
def kanPathBase (X : SSet.{0}) (x₀ : X _⦋0⦌) : (kanPathSpace X x₀) _⦋0⦌ :=
  ⟨constSimplex X x₀ (shiftObj ⦋0⦌), by rw [vertexZero, constSimplex_map, constSimplex_zero]⟩

/-- Path projection `kanPathProj X x₀ : P(X, x₀) ⟶ X` (`σ ↦ d₀ σ`). -/
def kanPathProj (X : SSet.{0}) (x₀ : X _⦋0⦌) : kanPathSpace X x₀ ⟶ X where
  app _ := TypeCat.ofHom fun σ => faceZero σ.1
  naturality _ _ φ := by ext σ; exact faceZero_shiftMap φ.unop σ.1

lemma kanPathProj_base (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    (kanPathProj X x₀).app (op ⦋0⦌) (kanPathBase X x₀) = x₀ := by
  change faceZero (constSimplex X x₀ (shiftObj ⦋0⦌)) = x₀
  rw [faceZero, constSimplex_map, constSimplex_zero]

private def pathContractMap {q : SimplexCategory} (τ : (Δ[1] : SSet.{0}).obj (op q)) :
    shiftObj q ⟶ shiftObj q :=
  let t : q ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv τ
  SimplexCategory.mkHom
    ⟨Fin.cases 0 (fun a => if t.toOrderHom a = 1 then a.succ else 0), fun x y hxy => by
      refine Fin.cases (fun _ => Fin.zero_le _) (fun a => ?_) x hxy
      refine Fin.cases (fun h => absurd h (not_le_of_gt (Fin.succ_pos a))) (fun b hab => ?_) y
      simp only [Fin.cases_succ]
      by_cases ha : t.toOrderHom a = 1
      · have hb : t.toOrderHom b = 1 := by
          have hmon : t.toOrderHom a ≤ t.toOrderHom b := t.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)
          rw [ha] at hmon; exact le_antisymm (Fin.le_last _) hmon
        rw [if_pos ha, if_pos hb]; exact hab
      · rw [if_neg ha]; exact Fin.zero_le _⟩

/-- Explicit simplicial contraction of `kanPathSpace X x₀` from `const (kanPathBase X x₀)` to `𝟙`. -/
def kanPathSpace_contractible (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    SSet.Homotopy (SSet.const (kanPathBase X x₀)) (𝟙 (kanPathSpace X x₀)) where
  h :=
    { app := fun q => TypeCat.ofHom fun p =>
        ⟨X.map (pathContractMap p.2).op p.1.1, by
          rw [vertexZero, ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp]
          have h0 : fromZero q.unop ≫ pathContractMap p.2 = fromZero q.unop := by ext i; rfl
          rw [h0]; exact p.1.2⟩
      naturality := fun q₁ q₂ φ => by
        ext ⟨σ, τ⟩; apply Subtype.ext
        change X.map (pathContractMap (Δ[1].map φ τ)).op (X.map (shiftMap φ.unop).op σ.1) =
          X.map (shiftMap φ.unop).op (X.map (pathContractMap τ).op σ.1)
        rw [← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp,
            ← types_comp_apply (X.map _) (X.map _), ← X.map_comp, ← op_comp]
        have heq : pathContractMap (Δ[1].map φ τ) ≫ shiftMap φ.unop =
            shiftMap φ.unop ≫ pathContractMap τ := by
          ext x; refine Fin.cases rfl (fun a => ?_) x
          change ((shiftMap φ.unop).toOrderHom (if (SSet.stdSimplex.objEquiv (Δ[1].map φ τ)).toOrderHom a = 1
              then a.succ else 0)).1 =
            (if (SSet.stdSimplex.objEquiv τ).toOrderHom (φ.unop.toOrderHom a) = 1
              then (φ.unop.toOrderHom a).succ else 0).1
          have hτ : (SSet.stdSimplex.objEquiv (Δ[1].map φ τ)).toOrderHom a =
              (SSet.stdSimplex.objEquiv τ).toOrderHom (φ.unop.toOrderHom a) := rfl
          rw [hτ]; split_ifs <;> rfl
        rw [heq] }
  h₀ := by
    ext q σ; apply Subtype.ext
    let τ0 : (Δ[1] : SSet.{0}).obj q := ((SSet.ι₀ (X := kanPathSpace X x₀)).app q σ).2
    have h0 : pathContractMap τ0 = toZero (shiftObj q.unop) ≫ fromZero q.unop := by
      ext x; refine Fin.cases rfl (fun a => ?_) x
      have hτ0 : (SSet.stdSimplex.objEquiv τ0).toOrderHom a = 0 := rfl
      change (if (SSet.stdSimplex.objEquiv τ0).toOrderHom a = 1 then a.succ else (0 : Fin (q.unop.len + 2))).1 = 0
      rw [hτ0]; simp
    change X.map (pathContractMap τ0).op σ.1 =
      ((SSet.const (kanPathBase X x₀) : kanPathSpace X x₀ ⟶ _).app q σ).1
    rw [const_app_eq, h0, op_comp, X.map_comp]
    change X.map (toZero (shiftObj q.unop)).op (vertexZero σ.1) =
      X.map (shiftMap (toZero q.unop)).op (constSimplex X x₀ (shiftObj ⦋0⦌))
    rw [σ.2, constSimplex_map]; rfl
  h₁ := by
    ext q σ; apply Subtype.ext
    let τ1 : (Δ[1] : SSet.{0}).obj q := ((SSet.ι₁ (X := kanPathSpace X x₀)).app q σ).2
    have h1 : pathContractMap τ1 = 𝟙 (shiftObj q.unop) := by
      ext x; refine Fin.cases rfl (fun a => ?_) x
      have hτ1 : (SSet.stdSimplex.objEquiv τ1).toOrderHom a = 1 := rfl
      change (if (SSet.stdSimplex.objEquiv τ1).toOrderHom a = 1 then a.succ else (0 : Fin (q.unop.len + 2))).1 = a.succ.1
      rw [hτ1, if_pos rfl]
    change X.map (pathContractMap τ1).op σ.1 = σ.1
    rw [h1, op_id, X.map_id]; rfl
  rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim

private lemma δ_comp_δ_horn_compat {k' : ℕ} {i j₁ j₂ : Fin (k' + 3)}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hlt : j₁ < j₂) :
    SSet.stdSimplex.δ (j₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hlt))) ≫
      SSet.horn.ι i j₁ hj₁ =
    SSet.stdSimplex.δ (j₁.castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j₂)))) ≫
      SSet.horn.ι i j₂ hj₂ := by
  apply (cancel_mono Λ[k' + 2, i].ι).mp
  simp only [Category.assoc, SSet.horn.ι_ι]
  have hle : j₁.castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j₂))) ≤
      j₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hlt)) := by
    change j₁.1 ≤ j₂.1 - 1; omega
  have hδ := SSet.stdSimplex.δ_comp_δ (n := k') hle
  rw [Fin.succ_pred, Fin.castSucc_castPred] at hδ; exact hδ.symm

/-- For any Kan complex `X`, `kanPathProj X x₀ : P(X, x₀) ⟶ X` is a Mathlib Kan fibration. -/
instance fibration_kanPathProj (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) :
    Fibration (kanPathProj X x₀) := by
  rw [fibration_iff_hornLift]
  intro k i u v huv
  let uFace : ∀ (j : Fin (k + 2)), j ≠ i → (Δ[k + 1] ⟶ X) := fun j hj =>
    SSet.yonedaEquiv.symm (((SSet.horn.ι i j hj ≫ u).app (op ⦋k⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).1)
  let g : ∀ (r : Fin (k + 3)), r ≠ i.succ → (Δ[k + 1] ⟶ X) := fun r hr =>
    Fin.cases (motive := fun r => r ≠ i.succ → (Δ[k + 1] ⟶ X))
      (fun _ => v) (fun j hj => uFace j (fun heq => hj (congrArg Fin.succ heq))) r hr
  have hcomp : SSet.horn.IsCompatible g := by
    intro r₁ r₂ h₁ h₂ hlt
    refine Fin.cases ?_ (fun j₁ => ?_) r₁ h₁ hlt
    · intro _ hlt'
      obtain ⟨j₂, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt hlt')
      have hj₂ : j₂ ≠ i := fun heq => h₂ (congrArg Fin.succ heq)
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.stdSimplex.δ j₂ ≫ v) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ uFace j₂ hj₂)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_apply_symm]
      have hcomm := ConcreteCategory.congr_hom
        (NatTrans.congr_app (SSet.horn.ι i j₂ hj₂ ≫= huv) (op ⦋k⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))
      have hδ : SSet.horn.ι i j₂ hj₂ ≫ Λ[k + 1, i].ι ≫ v = SSet.stdSimplex.δ j₂ ≫ v := by
        rw [← Category.assoc, SSet.horn.ι_ι i j₂ hj₂]
      rw [hδ] at hcomm
      have hv_face : (X.δ j₂) (SSet.yonedaEquiv v) =
          (SSet.stdSimplex.δ j₂ ≫ v).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; rfl
      rw [hv_face]; exact hcomm.symm
    · intro h₁' hlt'
      obtain ⟨j₂, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (lt_trans (Fin.succ_pos j₁) hlt'))
      have hj₁ : j₁ ≠ i := fun heq => h₁' (congrArg Fin.succ heq)
      have hj₂ : j₂ ≠ i := fun heq => h₂ (congrArg Fin.succ heq)
      have hjlt : j₁ < j₂ := Fin.succ_lt_succ_iff.mp hlt'
      cases k with
      | zero =>
        have : j₁.1 < j₂.1 := hjlt; have : j₁.1 < 2 := j₁.2; have : j₂.1 < 2 := j₂.2
        exfalso; fin_cases i
        · exact hj₁ (Fin.ext (by omega))
        · exact hj₂ (Fin.ext (by omega))
      | succ k' =>
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv (SSet.stdSimplex.δ (j₂.succ.pred _) ≫ uFace j₁ hj₁) =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (j₁.succ.castPred _) ≫ uFace j₂ hj₂)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
          yonedaEquiv_apply_symm, yonedaEquiv_apply_symm]
        have hnat := congrArg Subtype.val (ConcreteCategory.congr_hom
          (NatTrans.congr_app (δ_comp_δ_horn_compat hj₁ hj₂ hjlt =≫ u) (op ⦋k'⦌))
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k'⦌)))
        have hpull : ∀ (j : Fin (k' + 3)) (hj : j ≠ i) (m : Fin (k' + 2)),
            ((SSet.stdSimplex.δ m ≫ SSet.horn.ι i j hj ≫ u).app (op ⦋k'⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k'⦌))).1 =
            X.δ m.succ (((SSet.horn.ι i j hj ≫ u).app (op ⦋k' + 1⦌))
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k' + 1⦌))).1 := fun j hj m => by
          have h := congrArg Subtype.val (ConcreteCategory.congr_hom
            ((SSet.horn.ι i j hj ≫ u).naturality (SimplexCategory.δ m).op)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k' + 1⦌)))
          have hid : (SSet.stdSimplex.δ m).app (op ⦋k'⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k'⦌)) =
              Δ[k' + 1].map (SimplexCategory.δ m).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k' + 1⦌)) := by
            apply SSet.stdSimplex.ext; intro a; rfl
          exact (congrArg (fun z => ((SSet.horn.ι i j hj ≫ u).app (op ⦋k'⦌) z).1) hid).trans
            (h.trans (by change X.map (shiftMap (SimplexCategory.δ m)).op _ = _; rw [shiftMap_δ]; rfl))
        rw [Category.assoc, Category.assoc, hpull, hpull] at hnat
        have hp1 : (j₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hjlt))).succ =
            j₂.succ.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁.succ) hlt')) := by
          apply Fin.ext; simp only [Fin.val_succ, Fin.val_pred]; have : 0 < j₂.1 := lt_of_le_of_lt (Fin.zero_le j₁) hjlt; omega
        have hp2 : (j₁.castPred (Fin.ne_of_lt (lt_of_lt_of_le hjlt (Fin.le_last j₂)))).succ =
            j₁.succ.castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt' (Fin.le_last j₂.succ))) := by
          apply Fin.ext; simp
        rwa [hp1, hp2] at hnat
  obtain ⟨φ, hφ⟩ := hcomp.exists_lift_of_kanComplex
  let σφ : X.obj (op (shiftObj ⦋k + 1⦌)) := SSet.yonedaEquiv φ
  have hj₀ : ∃ j₀ : Fin (k + 2), j₀ ≠ i :=
    if h0 : (0 : Fin (k + 2)) = i then ⟨1, fun h => Fin.zero_ne_one (h0.trans h.symm)⟩ else ⟨0, h0⟩
  rcases hj₀ with ⟨j₀, hj₀⟩
  have hσφ_v0 : vertexZero σφ = x₀ := by
    have hf0 : X.map (shiftMap (SimplexCategory.δ j₀)).op σφ =
        ((SSet.horn.ι i j₀ hj₀ ≫ u).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).1 := by
      rw [shiftMap_δ]; change X.δ j₀.succ (SSet.yonedaEquiv φ) = _
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ j₀.succ (fun h => hj₀ (Fin.succ_injective _ h))]
      exact yonedaEquiv_apply_symm _
    rw [← vertexZero_shiftMap (SimplexCategory.δ j₀) σφ, hf0]
    exact ((SSet.horn.ι i j₀ hj₀ ≫ u).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).2
  let w : Δ[k + 1] ⟶ kanPathSpace X x₀ := SSet.yonedaEquiv.symm ⟨σφ, hσφ_v0⟩
  have hw : SSet.yonedaEquiv w = ⟨σφ, hσφ_v0⟩ := yonedaEquiv_apply_symm _
  refine ⟨w, ?_, ?_⟩
  · refine SSet.horn.hom_ext _ _ fun j hj => ?_
    have hface : SSet.horn.ι i j hj ≫ Λ[k + 1, i].ι ≫ w = SSet.horn.ι i j hj ≫ u := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext
      rw [← Category.assoc, SSet.horn.ι_ι i j hj, SSet.stdSimplex.yonedaEquiv_δ_comp, hw]
      change X.map (shiftMap (SimplexCategory.δ j)).op σφ = _
      rw [shiftMap_δ]; change X.δ j.succ (SSet.yonedaEquiv φ) = _
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ j.succ (fun h => hj (Fin.succ_injective _ h))]
      exact yonedaEquiv_apply_symm _
    have hye := congrArg SSet.yonedaEquiv hface
    change (Λ[k + 1, i].ι ≫ w).app (op ⦋k⦌) (SSet.yonedaEquiv (SSet.horn.ι i j hj)) =
      u.app (op ⦋k⦌) (SSet.yonedaEquiv (SSet.horn.ι i j hj)) at hye
    simpa [SSet.horn.ι] using hye
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv (hφ 0 (Fin.succ_ne_zero i).symm)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h0
    change faceZero (SSet.yonedaEquiv w).1 = SSet.yonedaEquiv v
    rw [hw]; exact h0

instance kanPathSpace_kanComplex (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) :
    SSet.KanComplex (kanPathSpace X x₀) :=
  kanComplex_of_fibration (p := kanPathProj X x₀)

end PathSpace

/-! ### 3. Kan Loop Space `Ω(X, x₀)`, Homotopy Fiber, and Pointed-Simplex Equivalence -/

section LoopAndHofib

/-- Simplicial loop space `Ω(X, x₀)`: fiber of `kanPathProj X x₀` over `x₀`. -/
def kanLoopSpace (X : SSet.{0}) (x₀ : X _⦋0⦌) : SSet.{0} where
  obj q := { σ : X.obj (op (shiftObj q.unop)) // vertexZero σ = x₀ ∧ faceZero σ = constSimplex X x₀ q.unop }
  map φ := TypeCat.ofHom fun σ =>
    ⟨X.map (shiftMap φ.unop).op σ.1,
     (vertexZero_shiftMap φ.unop σ.1).trans σ.2.1,
     (faceZero_shiftMap φ.unop σ.1).trans (by rw [σ.2.2, constSimplex_map])⟩
  map_id q := by
    ext σ; change X.map (shiftMap (𝟙 q.unop)).op σ.1 = σ.1
    rw [shiftMap_id, op_id, X.map_id]; rfl
  map_comp φ ψ := by
    ext σ; change X.map (shiftMap (ψ.unop ≫ φ.unop)).op σ.1 =
      X.map (shiftMap ψ.unop).op (X.map (shiftMap φ.unop).op σ.1)
    rw [shiftMap_comp, op_comp, X.map_comp]; rfl

/-- Basepoint `0`-simplex of `kanLoopSpace X x₀`. -/
def kanLoopBase (X : SSet.{0}) (x₀ : X _⦋0⦌) : (kanLoopSpace X x₀) _⦋0⦌ :=
  ⟨(kanPathBase X x₀).1, (kanPathBase X x₀).2, by
    change faceZero (constSimplex X x₀ (shiftObj ⦋0⦌)) = constSimplex X x₀ ⦋0⦌
    rw [faceZero, constSimplex_map]⟩

/-- Functorial loop-space map induced by a pointed simplicial morphism. -/
def kanLoopMap {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : kanLoopSpace X x₀ ⟶ kanLoopSpace Y y₀ where
  app q := TypeCat.ofHom fun σ =>
    ⟨f.app (op (shiftObj q.unop)) σ.1,
     (ConcreteCategory.congr_hom (f.naturality (fromZero q.unop).op) σ.1).symm.trans
       ((congrArg (f.app (op ⦋0⦌)) σ.2.1).trans hf),
     (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 0).op) σ.1).symm.trans
       ((congrArg (f.app q) σ.2.2).trans
         ((ConcreteCategory.congr_hom (f.naturality (toZero q.unop).op) x₀).trans
           (congrArg (Y.map (toZero q.unop).op) hf)))⟩
  naturality _ _ φ := by
    ext σ; apply Subtype.ext; exact ConcreteCategory.congr_hom (f.naturality (shiftMap φ.unop).op) σ.1

/-- `kanLoopSpace X x₀` is isomorphic to the pullback of `kanPathProj X x₀` along `const x₀ : Δ[0] ⟶ X`. -/
def kanLoopIsoPullback (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    kanLoopSpace X x₀ ≅ ssetPullback (SSet.const x₀ : Δ[0] ⟶ X) (kanPathProj X x₀) where
  hom :=
    { app := fun q => TypeCat.ofHom fun σ =>
        ⟨(SSet.stdSimplex.objEquiv.symm (toZero q.unop), ⟨σ.1, σ.2.1⟩),
          (const_app_eq Δ[0] X x₀ q.unop _).trans σ.2.2.symm⟩
      naturality := fun _ _ _ => by
        ext σ; apply Subtype.ext
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm) rfl }
  inv :=
    { app := fun q => TypeCat.ofHom fun z =>
        ⟨z.1.2.1, z.1.2.2, z.2.symm.trans (const_app_eq Δ[0] X x₀ q.unop _)⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext q σ; rfl
  inv_hom_id := by
    ext q z; apply Subtype.ext
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm) rfl

instance kanLoopSpace_kanComplex (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) :
    SSet.KanComplex (kanLoopSpace X x₀) := by
  have : Fibration (ssetPullbackFst (SSet.const x₀ : Δ[0] ⟶ X) (kanPathProj X x₀)) :=
    fibration_pullback (SSet.const x₀ : Δ[0] ⟶ X)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := by
    rw [SSet.KanComplex.iff]; intro k i f _
    refine ⟨{ app := fun q => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.symm (toZero q.unop)
              naturality := fun _ _ _ => by
                ext _; exact SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm },
      fun j hj => by ext⟩
  have hpb : SSet.KanComplex (ssetPullback (SSet.const x₀ : Δ[0] ⟶ X) (kanPathProj X x₀)) :=
    kanComplex_of_fibration (p := ssetPullbackFst (SSet.const x₀ : Δ[0] ⟶ X) (kanPathProj X x₀))
  rw [SSet.KanComplex.iff]; intro k i f hf
  obtain ⟨v, hv⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ (kanLoopIsoPullback X x₀).hom)
  refine ⟨v ≫ (kanLoopIsoPullback X x₀).inv, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, ← Category.assoc Λ[k + 1, i].ι v, ← hv,
    Category.assoc, (kanLoopIsoPullback X x₀).hom_inv_id, Category.comp_id, hf.ι_desc j hj]

/-- **Exact Pointed-Simplex Shift Bijection:**
`(kanLoopSpace X x₀).PtSimplex m (kanLoopBase X x₀) ≃ X.PtSimplex (m + 1) x₀`. -/
def kanLoopPtSimplexEquiv (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    (kanLoopSpace X x₀).PtSimplex m (kanLoopBase X x₀) ≃ X.PtSimplex (m + 1) x₀ where
  toFun s :=
    { map := SSet.yonedaEquiv.symm (SSet.yonedaEquiv s.map).1
      comm := SSet.boundary.hom_ext fun r => by
        have hconst : SSet.boundary.ι r ≫
            SSet.const (⟨x₀, SSet.Subcomplex.mem_ofSimplex_obj x₀⟩ : (SSet.Subcomplex.ofSimplex x₀ : SSet.{0}) _⦋0⦌) ≫
            (SSet.Subcomplex.ofSimplex x₀).ι = SSet.const x₀ := by ext q _; exact const_app_eq _ X x₀ q.unop _
        rw [← Category.assoc, SSet.boundary.ι_ι, hconst]
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_apply_symm, yonedaEquiv_const]
        refine Fin.cases (SSet.yonedaEquiv s.map).2.2 (fun j => ?_) r
        cases m with
        | zero =>
          fin_cases j
          have h1 : fromZero ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by ext a; fin_cases a; rfl
          have h0 := (SSet.yonedaEquiv s.map).2.1
          rw [vertexZero, h1] at h0; exact h0.trans (constSimplex_zero X x₀).symm
        | succ m' =>
          have hδ := congrArg (fun u : (Δ[m'] ⟶ kanLoopSpace X x₀) => (SSet.yonedaEquiv u).1) (s.δ_map j)
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at hδ
          have hleft : ((kanLoopSpace X x₀).δ j (SSet.yonedaEquiv s.map)).1 =
              X.δ j.succ (SSet.yonedaEquiv s.map).1 := by
            change X.map (shiftMap (SimplexCategory.δ j)).op _ = _; rw [shiftMap_δ]; rfl
          rw [hleft] at hδ
          exact hδ.trans (by
            change X.map (shiftMap (toZero ⦋m'⦌)).op (constSimplex X x₀ (shiftObj ⦋0⦌)) = _
            rw [constSimplex_map]) }
  invFun t :=
    let y : (kanLoopSpace X x₀) _⦋m⦌ :=
      ⟨SSet.yonedaEquiv t.map,
       by
        let z0 : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
        have hfac : fromZero ⦋m⦌ = z0 ≫ SimplexCategory.δ (Fin.last (m + 1)) := by
          ext a; fin_cases a
          exact congrArg Fin.val
            (Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) 0 (Fin.pos_of_ne_zero Fin.last_pos.ne')).symm
        have h1 := congrArg SSet.yonedaEquiv (t.δ_map (Fin.last (m + 1)))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h1
        rw [vertexZero, hfac, op_comp, X.map_comp]
        change X.map z0.op (X.δ (Fin.last (m + 1)) (SSet.yonedaEquiv t.map)) = x₀
        rw [h1, constSimplex_map, constSimplex_zero],
       by
        have h0 := congrArg SSet.yonedaEquiv (t.δ_map 0)
        rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h0⟩
    { map := SSet.yonedaEquiv.symm y
      comm := by
        cases m with
        | zero => ext
        | succ m' =>
          refine SSet.boundary.hom_ext fun j => ?_
          have hconst : SSet.boundary.ι j ≫
              SSet.const (⟨kanLoopBase X x₀, SSet.Subcomplex.mem_ofSimplex_obj _⟩ :
                (SSet.Subcomplex.ofSimplex (kanLoopBase X x₀) : SSet.{0}) _⦋0⦌) ≫
              (SSet.Subcomplex.ofSimplex (kanLoopBase X x₀)).ι = SSet.const (kanLoopBase X x₀) := by
            ext q _; exact const_app_eq _ (kanLoopSpace X x₀) (kanLoopBase X x₀) q.unop _
          rw [← Category.assoc, SSet.boundary.ι_ι, hconst]
          apply SSet.yonedaEquiv.injective; apply Subtype.ext
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_apply_symm y]
          conv_rhs => rw [yonedaEquiv_const]
          change X.map (shiftMap (SimplexCategory.δ j)).op (SSet.yonedaEquiv t.map) =
            X.map (shiftMap (toZero ⦋m'⦌)).op (constSimplex X x₀ (shiftObj ⦋0⦌))
          rw [shiftMap_δ, constSimplex_map]
          have h1 := congrArg SSet.yonedaEquiv (t.δ_map j.succ)
          rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h1 }
  left_inv s := SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective (Subtype.ext (by
    dsimp only
    exact (congrArg Subtype.val (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv _))))
  right_inv t := SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective (by
    dsimp only
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
      (congrArg Subtype.val (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpace X x₀)) _))))

/-- Simplicial homotopy fiber `hofib(f : X ⟶ Y)` as the pullback of `kanPathProj Y y₀` along `f`. -/
def kanHofib {X Y : SSet.{0}} (f : X ⟶ Y) (y₀ : Y _⦋0⦌) : SSet.{0} :=
  ssetPullback f (kanPathProj Y y₀)

/-- Canonical Kan fibration `kanHofib f y₀ ⟶ X`. -/
def kanHofibProj {X Y : SSet.{0}} (f : X ⟶ Y) (y₀ : Y _⦋0⦌) : kanHofib f y₀ ⟶ X :=
  ssetPullbackFst f (kanPathProj Y y₀)

instance fibration_kanHofibProj {X Y : SSet.{0}} [SSet.KanComplex Y] (f : X ⟶ Y) (y₀ : Y _⦋0⦌) :
    Fibration (kanHofibProj f y₀) :=
  fibration_pullback f

instance kanHofib_kanComplex {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (y₀ : Y _⦋0⦌) : SSet.KanComplex (kanHofib f y₀) :=
  kanComplex_of_fibration (p := kanHofibProj f y₀)

/-- Basepoint `0`-simplex of `kanHofib f y₀` when `f x₀ = y₀`. -/
def kanHofibBase {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : (kanHofib f y₀) _⦋0⦌ :=
  ⟨(x₀, kanPathBase Y y₀), hf.trans (kanPathProj_base Y y₀).symm⟩

/-- Inclusion of the loop space `Ω(Y, y₀)` as the fiber of `kanHofibProj f y₀` over `x₀`. -/
def kanHofibFiberIncl {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : kanLoopSpace Y y₀ ⟶ kanHofib f y₀ where
  app q := TypeCat.ofHom fun σ =>
    ⟨(constSimplex X x₀ q.unop, ⟨σ.1, σ.2.1⟩),
     (ConcreteCategory.congr_hom (f.naturality (toZero q.unop).op) x₀).trans
       ((congrArg (Y.map (toZero q.unop).op) hf).trans σ.2.2.symm)⟩
  naturality _ _ φ := by
    ext σ; apply Subtype.ext; exact Prod.ext (constSimplex_map X x₀ φ.unop).symm rfl

/-- Non-vacuous sanity check: `kanPathProj` and `kanHofibProj` on `K(𝔽₂, 1)` are Mathlib
`HomotopicalAlgebra.Fibration`s, and `kanLoopPtSimplexEquiv` exhibits a nontrivial `0`-simplex
of `Ω K(𝔽₂, 1)` corresponding to the generator of `π₁(K(𝔽₂, 1))`. -/
theorem kanLoopSpace_sanity :
    Fibration (kanPathProj (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1)) ∧
    Fibration (kanHofibProj (𝟙 (simplicialEM (ZMod 2) 1)) (simplicialEMBase (ZMod 2) 1)) ∧
    Nontrivial ((kanLoopSpace (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1)).PtSimplex 0
      (kanLoopBase (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1))) := by
  refine ⟨fibration_kanPathProj _ _, fibration_kanHofibProj _ _, ?_⟩
  let e := kanLoopPtSimplexEquiv (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1) 0
  let c0 : (simplicialEM (ZMod 2) 1).PtSimplex 1 (simplicialEMBase (ZMod 2) 1) := SSet.RelativeMorphism.const
  let α1 : Cocycles (ZMod 2) Δ[1] 1 :=
    ⟨fun φ => if φ 0 = 0 ∧ φ 1 = 1 then 1 else 0, by
      funext σ
      have hmon : (σ 0).1 ≤ (σ 1).1 ∧ (σ 1).1 ≤ (σ 2).1 :=
        ⟨SSet.stdSimplex.monotone_apply σ (by decide), SSet.stdSimplex.monotone_apply σ (by decide)⟩
      change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        (if (Δ[1].δ i σ) 0 = 0 ∧ (Δ[1].δ i σ) 1 = 1 then (1 : ZMod 2) else 0)) = 0
      rw [Fin.sum_univ_three]
      have h0 : (Δ[1].δ 0 σ) 0 = σ 1 ∧ (Δ[1].δ 0 σ) 1 = σ 2 := ⟨rfl, rfl⟩
      have h1 : (Δ[1].δ 1 σ) 0 = σ 0 ∧ (Δ[1].δ 1 σ) 1 = σ 2 := ⟨rfl, rfl⟩
      have h2 : (Δ[1].δ 2 σ) 0 = σ 0 ∧ (Δ[1].δ 2 σ) 1 = σ 1 := ⟨rfl, rfl⟩
      rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
      generalize σ 0 = a, σ 1 = b, σ 2 = c at hmon ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide⟩
  let c1 : (simplicialEM (ZMod 2) 1).PtSimplex 1 (simplicialEMBase (ZMod 2) 1) :=
    { map := (simplicialEMHomEquivCocycles (ZMod 2) Δ[1] 1).symm α1
      comm := by
        have hconst : SSet.const (⟨simplicialEMBase (ZMod 2) 1, SSet.Subcomplex.mem_ofSimplex_obj _⟩ :
              (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) 1) : SSet.{0}) _⦋0⦌) ≫
            (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) 1)).ι =
            (SSet.const (simplicialEMBase (ZMod 2) 1) : (∂Δ[1] : SSet.{0}) ⟶ _) := by
          ext q _; exact const_app_eq _ _ _ q.unop _
        rw [hconst, simplicialEMHomEquivCocycles_comp_eq_zero_iff]
        funext ⟨φ, hφ⟩
        change (if φ 0 = 0 ∧ φ 1 = 1 then (1 : ZMod 2) else 0) = 0
        rw [SSet.mem_boundary_iff_notMem_range] at hφ
        rcases hφ with ⟨j, hj⟩
        refine if_neg fun ⟨h0, h1⟩ => ?_
        fin_cases j
        · exact hj ⟨0, h0⟩
        · exact hj ⟨1, h1⟩ }
  refine ⟨e.symm c0, e.symm c1, fun h => ?_⟩
  have h01 : c0 = c1 := e.symm.injective h
  have hval := congrFun (congrArg Subtype.val (congrArg (simplicialEMHomEquivCocycles (ZMod 2) Δ[1] 1)
    (congrArg SSet.RelativeMorphism.map h01))) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hL : (simplicialEMHomEquivCocycles (ZMod 2) Δ[1] 1 c0.map).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 0 := rfl
  have hR : (simplicialEMHomEquivCocycles (ZMod 2) Δ[1] 1 c1.map).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 1 := by
    change α1.1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 1; decide
  rw [hL, hR] at hval; exact zero_ne_one hval

end LoopAndHofib

end SymmetryPhysics.Topology.GeometricBordism.KanLoop
