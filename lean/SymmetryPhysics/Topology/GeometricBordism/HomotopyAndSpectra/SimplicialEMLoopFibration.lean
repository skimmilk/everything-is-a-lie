/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane

/-!
# Simplicial Path–Loop Fibration of `K(G, n)` and Generalized EM Spaces

Constructs the contractible simplicial path space `simplicialEMPath G n` (`W K(G, n)`) whose
`q`-simplices are `G`-valued `n`-cochains on `Δ[q]`, together with the coboundary fibration
`emPathFibration G n : W K(G, n) ⟶ K(G, n + 1)`:

1. `fibration_iff_hornLift`, concrete simplicial pullback `ssetPullback f p`, stability under
   pullback (`fibration_pullback`), and `kanComplex_of_fibration` (all using Mathlib's
   `HomotopicalAlgebra.Fibration`).
2. `simplicialEMPathHomEquivCochain`: `(S ⟶ W K(G, n)) ≃+ Cochain G S n`, explicit simplicial
   contraction `simplicialEMPath_contractible`, Kan fibration instance
   `fibration_emPathFibration`, and simplex sections `emPathSection`.
3. Generalized mod-2 Eilenberg–MacLane spaces `genEMSpace g n = ∏_{d, i} K(𝔽₂, n + d)` with
   `KanComplex`, Kan path fibration `genEMPathFibration g n`, and exact cohomology
   representability `genEMSpace_representability`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop

/-! ### 1. General Kan Fibrations and Concrete Simplicial Pullbacks -/

section KanFibrations

/-- Explicit horn-lifting characterization of Mathlib's Kan fibration predicate
`HomotopicalAlgebra.Fibration` (`SSet.modelCategoryQuillen.fibration_iff`). -/
theorem fibration_iff_hornLift {E B : SSet.{0}} (p : E ⟶ B) :
    Fibration p ↔
      ∀ (k : ℕ) (i : Fin (k + 2)) (u : (Λ[k + 1, i] : SSet.{0}) ⟶ E) (v : Δ[k + 1] ⟶ B),
        u ≫ p = Λ[k + 1, i].ι ≫ v →
        ∃ w : Δ[k + 1] ⟶ E, Λ[k + 1, i].ι ≫ w = u ∧ w ≫ p = v := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  constructor
  · intro hp k i u v huv
    have : HasLiftingProperty Λ[k + 1, i].ι p := hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J (k + 1) i)
    have sq : CommSq u Λ[k + 1, i].ι p v := ⟨huv⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro h _ _ f hf
    rw [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
    rcases hf with ⟨k, ⟨i⟩⟩
    exact ⟨fun {u v} sq => ⟨⟨by
      have hex := h k i u v sq.w
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩⟩⟩⟩

/-- Concrete pullback `X ×_B E` of `f : X ⟶ B` and `p : E ⟶ B` in `SSet.{0}`. -/
def ssetPullback {X E B : SSet.{0}} (f : X ⟶ B) (p : E ⟶ B) : SSet.{0} where
  obj q := { z : (X.obj q) × (E.obj q) // f.app q z.1 = p.app q z.2 }
  map {q₁ q₂} φ := TypeCat.ofHom fun z => ⟨(X.map φ z.1.1, E.map φ z.1.2), by
    have h1 := ConcreteCategory.congr_hom (f.naturality φ) z.1.1
    have h2 := ConcreteCategory.congr_hom (p.naturality φ) z.1.2
    exact h1.trans ((congrArg (B.map φ) z.2).trans h2.symm)⟩
  map_id q := by ext ⟨⟨_, _⟩, _⟩ <;> simp
  map_comp φ ψ := by ext ⟨⟨_, _⟩, _⟩ <;> simp

/-- First projection `X ×_B E ⟶ X`. -/
def ssetPullbackFst {X E B : SSet.{0}} (f : X ⟶ B) (p : E ⟶ B) : ssetPullback f p ⟶ X where
  app _ := TypeCat.ofHom fun z => z.1.1
  naturality _ _ _ := rfl

/-- Second projection `X ×_B E ⟶ E`. -/
def ssetPullbackSnd {X E B : SSet.{0}} (f : X ⟶ B) (p : E ⟶ B) : ssetPullback f p ⟶ E where
  app _ := TypeCat.ofHom fun z => z.1.2
  naturality _ _ _ := rfl

lemma ssetPullback_comm {X E B : SSet.{0}} (f : X ⟶ B) (p : E ⟶ B) :
    ssetPullbackFst f p ≫ f = ssetPullbackSnd f p ≫ p := by
  ext q z; exact z.2

/-- Universal lift into `ssetPullback f p`. -/
def ssetPullbackLift {T X E B : SSet.{0}} {f : X ⟶ B} {p : E ⟶ B}
    (a : T ⟶ X) (b : T ⟶ E) (h : a ≫ f = b ≫ p) : T ⟶ ssetPullback f p where
  app q := TypeCat.ofHom fun t => ⟨(a.app q t, b.app q t),
    ConcreteCategory.congr_hom (NatTrans.congr_app h q) t⟩
  naturality q₁ q₂ φ := by
    ext t; apply Subtype.ext
    have ha : a.app q₂ (T.map φ t) = X.map φ (a.app q₁ t) := ConcreteCategory.congr_hom (a.naturality φ) t
    have hb : b.app q₂ (T.map φ t) = E.map φ (b.app q₁ t) := ConcreteCategory.congr_hom (b.naturality φ) t
    exact Prod.ext ha hb

lemma ssetPullbackLift_fst {T X E B : SSet.{0}} {f : X ⟶ B} {p : E ⟶ B}
    (a : T ⟶ X) (b : T ⟶ E) (h : a ≫ f = b ≫ p) :
    ssetPullbackLift a b h ≫ ssetPullbackFst f p = a := rfl

lemma ssetPullbackLift_snd {T X E B : SSet.{0}} {f : X ⟶ B} {p : E ⟶ B}
    (a : T ⟶ X) (b : T ⟶ E) (h : a ≫ f = b ≫ p) :
    ssetPullbackLift a b h ≫ ssetPullbackSnd f p = b := rfl

/-- Pullback of a Kan fibration is a Kan fibration. -/
theorem fibration_pullback {X E B : SSet.{0}} (f : X ⟶ B) {p : E ⟶ B}
    [hp : Fibration p] : Fibration (ssetPullbackFst f p) := by
  rw [fibration_iff_hornLift]
  have hp' := (fibration_iff_hornLift p).mp hp
  intro k i u v huv
  have hcomm : (u ≫ ssetPullbackSnd f p) ≫ p = Λ[k + 1, i].ι ≫ (v ≫ f) := by
    rw [Category.assoc, ← ssetPullback_comm, ← Category.assoc, huv, Category.assoc]
  obtain ⟨wE, hwE₁, hwE₂⟩ := hp' k i (u ≫ ssetPullbackSnd f p) (v ≫ f) hcomm
  refine ⟨ssetPullbackLift v wE hwE₂.symm, ?_, rfl⟩
  ext q x; apply Subtype.ext
  have h1 : v.app q (Λ[k + 1, i].ι.app q x) = (u.app q x).1.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app huv q) x).symm
  have h2 : wE.app q (Λ[k + 1, i].ι.app q x) = (u.app q x).1.2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hwE₁ q) x
  exact Prod.ext h1 h2

/-- Total space of a Kan fibration over a Kan complex is a Kan complex. -/
theorem kanComplex_of_fibration {E B : SSet.{0}} {p : E ⟶ B}
    [hp : Fibration p] [SSet.KanComplex B] : SSet.KanComplex E := by
  rw [SSet.KanComplex.iff]
  have hp' := (fibration_iff_hornLift p).mp hp
  intro k i f hf
  obtain ⟨v, hv⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ p)
  obtain ⟨w, hw, _⟩ := hp' k i hf.desc v hv
  refine ⟨w, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hw, hf.ι_desc j hj]

end KanFibrations

/-! ### 2. Contractible Path Space `W K(G, n)` and Path–Loop Fibration -/

section EMPathLoop

variable (G : Type) [AddCommGroup G]

/-- Contractible simplicial path space `W K(G, n)` whose `q`-simplices are `n`-cochains on `Δ[q]`. -/
def simplicialEMPath (n : ℕ) : SSet.{0} where
  obj q := Cochain G (Δ[q.unop.len]) n
  map {p q} f := TypeCat.ofHom (cochainMap G (SSet.stdSimplex.map f.unop) n)
  map_id q := by
    ext α σ; change α ((SSet.stdSimplex.map (𝟙 q.unop)).app (op ⦋n⦌) σ) = α σ
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{0} q.unop]; rfl
  map_comp {p q r} f g := by
    ext α σ; change α ((SSet.stdSimplex.map (g.unop ≫ f.unop)).app (op ⦋n⦌) σ) = _
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{0} g.unop f.unop]; rfl

instance instAddCommGroupSimplicialEMPathObj (n : ℕ) (q : SimplexCategoryᵒᵖ) :
    AddCommGroup ((simplicialEMPath G n).obj q) :=
  inferInstanceAs (AddCommGroup (Cochain G (Δ[q.unop.len]) n))

/-- Basepoint `0`-simplex of `W K(G, n)`. -/
def simplicialEMPathBase (n : ℕ) : (simplicialEMPath G n) _⦋0⦌ := 0

/-- Universal bijection `(S ⟶ W K(G, n)) ≃ Cochain G S n`. -/
def simplicialEMPathHomEquivCochainEquiv (S : SSet.{0}) (n : ℕ) :
    (S ⟶ simplicialEMPath G n) ≃ Cochain G S n where
  toFun f σ := (f.app (op ⦋n⦌) σ) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  invFun α :=
    { app := fun _ => TypeCat.ofHom fun σ φ => α (S.map (SSet.stdSimplex.objEquiv φ).op σ)
      naturality := fun _ _ ψ => by
        ext σ; funext φ
        change α (S.map (SSet.stdSimplex.objEquiv φ).op (S.map ψ σ)) =
          α (S.map (SSet.stdSimplex.objEquiv φ ≫ ψ.unop).op σ)
        rw [op_comp, S.map_comp]; rfl }
  left_inv f := by
    ext q σ; funext φ
    have h := ConcreteCategory.congr_hom (f.naturality (SSet.stdSimplex.objEquiv φ).op) σ
    have h' := congrFun h (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    exact h'.trans (congrArg (f.app q σ) (by
      change (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv φ)).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = φ
      rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]))
  right_inv α := by
    funext σ; change α (S.map (𝟙 ⦋n⦌).op σ) = α σ; rw [op_id, S.map_id]; rfl

instance instAddCommGroupHomSimplicialEMPath (S : SSet.{0}) (n : ℕ) :
    AddCommGroup (S ⟶ simplicialEMPath G n) :=
  (simplicialEMPathHomEquivCochainEquiv G S n).addCommGroup

/-- Universal additive equivalence `(S ⟶ W K(G, n)) ≃+ Cochain G S n`. -/
def simplicialEMPathHomEquivCochain (S : SSet.{0}) (n : ℕ) :
    (S ⟶ simplicialEMPath G n) ≃+ Cochain G S n :=
  { simplicialEMPathHomEquivCochainEquiv G S n with
    map_add' := fun _ _ => (simplicialEMPathHomEquivCochainEquiv G S n).apply_symm_apply _ }

lemma simplicialEMPathHomEquivCochain_natural {S₁ S₂ : SSet.{0}} (n : ℕ)
    (u : S₁ ⟶ S₂) (f : S₂ ⟶ simplicialEMPath G n) :
    simplicialEMPathHomEquivCochain G S₁ n (u ≫ f) =
      cochainMap G u n (simplicialEMPathHomEquivCochain G S₂ n f) := rfl

/-- Explicit simplicial contraction of `W K(G, n)` onto its basepoint `0`. -/
def simplicialEMPath_contractible (n : ℕ) :
    SSet.Homotopy (𝟙 (simplicialEMPath G n)) (SSet.const (simplicialEMPathBase G n)) := by
  let W := simplicialEMPath G n
  let αid : Cochain G W n := simplicialEMPathHomEquivCochain G W n (𝟙 W)
  let η : Cochain G (W ⊗ Δ[1]) n := fun p => if p.2 0 = 0 then αid p.1 else 0
  let h : W ⊗ Δ[1] ⟶ W := (simplicialEMPathHomEquivCochain G (W ⊗ Δ[1]) n).symm η
  have hη : simplicialEMPathHomEquivCochain G (W ⊗ Δ[1]) n h = η :=
    (simplicialEMPathHomEquivCochain G (W ⊗ Δ[1]) n).apply_symm_apply η
  refine { h := h, h₀ := ?_, h₁ := ?_, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }
  · apply (simplicialEMPathHomEquivCochain G W n).injective
    rw [simplicialEMPathHomEquivCochain_natural, hη]
    funext σ
    have h0 : ((SSet.ι₀ (X := W)).app (op ⦋n⦌) σ).2 0 = 0 := by
      change (SSet.stdSimplex.objMk₁.{0} (Fin.last (n + 1))) 0 = 0
      rw [SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (Fin.castSucc_lt_last (0 : Fin (n + 1)))]
    change (if ((SSet.ι₀ (X := W)).app (op ⦋n⦌) σ).2 0 = 0 then αid σ else 0) = αid σ
    rw [h0, if_pos rfl]
  · apply (simplicialEMPathHomEquivCochain G W n).injective
    rw [simplicialEMPathHomEquivCochain_natural, hη]
    funext σ
    have h1 : ((SSet.ι₁ (X := W)).app (op ⦋n⦌) σ).2 0 = 1 := by
      change (SSet.stdSimplex.objMk₁.{0} (0 : Fin (n + 2))) 0 = 1
      rw [SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (Fin.zero_le _)]
    change (if ((SSet.ι₁ (X := W)).app (op ⦋n⦌) σ).2 0 = 0 then αid σ else 0) = 0
    rw [h1]; exact if_neg (by decide : (1 : Fin 2) ≠ 0)

/-- The simplicial path–loop fibration `coboundary : W K(G, n) ⟶ K(G, n + 1)`. -/
def emPathFibration (n : ℕ) : simplicialEMPath G n ⟶ simplicialEM G (n + 1) where
  app q := TypeCat.ofHom fun α => ⟨coboundary G Δ[q.unop.len] n α, coboundary_coboundary G _ n α⟩
  naturality _ _ φ := by
    ext α; apply Subtype.ext; exact (cochainMap_coboundary G (SSet.stdSimplex.map φ.unop) n α).symm

/-- Canonical fiber inclusion `K(G, n) ⟶ W K(G, n)`. -/
def emPathFiberIncl (n : ℕ) : simplicialEM G n ⟶ simplicialEMPath G n where
  app _ := TypeCat.ofHom fun α => α.1
  naturality _ _ _ := rfl

lemma emPathFiberIncl_comp_fibration (n : ℕ) :
    emPathFiberIncl G n ≫ emPathFibration G n = SSet.const (simplicialEMBase G (n + 1)) := by
  ext q α; apply Subtype.ext; exact α.2

lemma emPathFibration_natural_cochain (S : SSet.{0}) (n : ℕ) (f : S ⟶ simplicialEMPath G n) :
    (simplicialEMHomEquivCocycles G S (n + 1) (f ≫ emPathFibration G n)).1 =
      coboundary G S n (simplicialEMPathHomEquivCochain G S n f) := by
  funext σ
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (f.app (op ⦋n + 1⦌) σ) (Δ[n + 1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (f.app (op ⦋n⦌) (S.δ i σ)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
  have h := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) σ
  have h' := congrFun h (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  exact (h'.trans (congrArg (f.app (op ⦋n + 1⦌) σ) (by
    change (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = Δ[n + 1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
    rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp]; rfl))).symm

/-- `emPathFibration G n : W K(G, n) ⟶ K(G, n + 1)` is a Kan fibration. -/
instance fibration_emPathFibration (n : ℕ) : Fibration (emPathFibration G n) := by
  rw [fibration_iff_hornLift]
  intro k i u v huv
  let β₀ : Cochain G (Λ[k + 1, i] : SSet.{0}) n := simplicialEMPathHomEquivCochain G _ n u
  let α : Cocycles G Δ[k + 1] (n + 1) := simplicialEMHomEquivCocycles G Δ[k + 1] (n + 1) v
  let β₁ : Cochain G Δ[k + 1] n := hornCone G (k + 1) i n α.1
  have hdβ₁ : coboundary G Δ[k + 1] n β₁ = α.1 := by
    have h := hornCone_homotopy G (k + 1) i n α.1
    rw [show coboundary G Δ[k + 1] (n + 1) α.1 = 0 from α.2, map_zero, add_zero] at h
    exact h
  have hdβ₀ : coboundary G (Λ[k + 1, i] : SSet.{0}) n β₀ = cochainMap G Λ[k + 1, i].ι (n + 1) α.1 := by
    rw [← emPathFibration_natural_cochain, huv, simplicialEMHomEquivCocycles_natural]
  let δ : Cocycles G (Λ[k + 1, i] : SSet.{0}) n :=
    ⟨β₀ - cochainMap G Λ[k + 1, i].ι n β₁, by
      change coboundary G _ n _ = 0
      rw [map_sub, ← cochainMap_coboundary, hdβ₀, hdβ₁, sub_self]⟩
  obtain ⟨δ', hδ'⟩ := exists_cocycle_extension_horn G k n i δ
  let β : Cochain G Δ[k + 1] n := β₁ + δ'.1
  let w : Δ[k + 1] ⟶ simplicialEMPath G n := (simplicialEMPathHomEquivCochain G Δ[k + 1] n).symm β
  have hwβ : simplicialEMPathHomEquivCochain G Δ[k + 1] n w = β :=
    (simplicialEMPathHomEquivCochain G Δ[k + 1] n).apply_symm_apply β
  refine ⟨w, ?_, ?_⟩
  · apply (simplicialEMPathHomEquivCochain G (Λ[k + 1, i] : SSet.{0}) n).injective
    rw [simplicialEMPathHomEquivCochain_natural, hwβ]
    change cochainMap G Λ[k + 1, i].ι n (β₁ + δ'.1) = β₀
    rw [map_add, hδ']; change _ + (β₀ - _) = β₀; abel
  · apply (simplicialEMHomEquivCocycles G Δ[k + 1] (n + 1)).injective
    apply Subtype.ext
    rw [emPathFibration_natural_cochain, hwβ]
    change coboundary G Δ[k + 1] n (β₁ + δ'.1) = α.1
    rw [map_add, hdβ₁, show coboundary G Δ[k + 1] n δ'.1 = 0 from δ'.2, add_zero]

instance simplicialEMPath_kanComplex (n : ℕ) : SSet.KanComplex (simplicialEMPath G n) :=
  kanComplex_of_fibration (p := emPathFibration G n)

/-- Canonical section `Δ[r] ⟶ W K(G, n)` of `emPathFibration G n` over any `r`-simplex
`b : K(G, n + 1)_r`, constructed via `hornCone G r 0 n`. -/
def emPathSection (n : ℕ) {r : ℕ} (b : (simplicialEM G (n + 1)) _⦋r⦌) :
    Δ[r] ⟶ simplicialEMPath G n :=
  (simplicialEMPathHomEquivCochain G Δ[r] n).symm (hornCone G r 0 n b.1)

theorem emPathSection_comp (n : ℕ) {r : ℕ} (b : (simplicialEM G (n + 1)) _⦋r⦌) :
    emPathSection G n b ≫ emPathFibration G n =
      (simplicialEMHomEquivCocycles G Δ[r] (n + 1)).symm b := by
  apply (simplicialEMHomEquivCocycles G Δ[r] (n + 1)).injective
  apply Subtype.ext
  rw [emPathFibration_natural_cochain, emPathSection, AddEquiv.apply_symm_apply]
  have hrhs : ((simplicialEMHomEquivCocycles G Δ[r] (n + 1))
      ((simplicialEMHomEquivCocycles G Δ[r] (n + 1)).symm b)).1 = b.1 :=
    congrArg Subtype.val ((simplicialEMHomEquivCocycles G Δ[r] (n + 1)).apply_symm_apply b)
  rw [hrhs]
  have h := hornCone_homotopy G r 0 n b.1
  rwa [show coboundary G Δ[r] (n + 1) b.1 = 0 from b.2, map_zero, add_zero] at h

end EMPathLoop

/-! ### 3. Generalized Mod-2 Eilenberg–MacLane Spaces `∏_{d, i} K(𝔽₂, n + d)` -/

section GenEMSpace

/-- Generalized mod-2 Eilenberg–MacLane space `∏_{d : ℕ} ∏_{i : Fin (g d)} K(𝔽₂, n + d)`. -/
def genEMSpace (g : ℕ → ℕ) (n : ℕ) : SSet.{0} where
  obj q := ∀ d : ℕ, Fin (g d) → (simplicialEM (ZMod 2) (n + d)).obj q
  map f := TypeCat.ofHom fun x d i => (simplicialEM (ZMod 2) (n + d)).map f (x d i)
  map_id q := by
    ext x d i
    exact ConcreteCategory.congr_hom ((simplicialEM (ZMod 2) (n + d)).map_id q) (x d i)
  map_comp f g' := by
    ext x d i
    exact ConcreteCategory.congr_hom ((simplicialEM (ZMod 2) (n + d)).map_comp f g') (x d i)

/-- Basepoint `0`-simplex of `genEMSpace g n`. -/
def genEMSpaceBase (g : ℕ → ℕ) (n : ℕ) : (genEMSpace g n) _⦋0⦌ :=
  fun d _ => simplicialEMBase (ZMod 2) (n + d)

/-- Component projection `genEMSpace g n ⟶ K(𝔽₂, n + d)`. -/
def genEMSpaceProj (g : ℕ → ℕ) (n d : ℕ) (i : Fin (g d)) :
    genEMSpace g n ⟶ simplicialEM (ZMod 2) (n + d) where
  app _ := TypeCat.ofHom fun x => x d i
  naturality _ _ _ := rfl

/-- Universal bijection `(S ⟶ genEMSpace g n) ≃ ∀ d, Fin (g d) → (S ⟶ K(𝔽₂, n + d))`. -/
def genEMSpaceHomEquiv (S : SSet.{0}) (g : ℕ → ℕ) (n : ℕ) :
    (S ⟶ genEMSpace g n) ≃ (∀ d : ℕ, Fin (g d) → (S ⟶ simplicialEM (ZMod 2) (n + d))) where
  toFun f d i := f ≫ genEMSpaceProj g n d i
  invFun fs :=
    { app := fun q => TypeCat.ofHom fun σ d i => (fs d i).app q σ
      naturality := fun _ _ φ => by
        ext σ; funext d i; exact ConcreteCategory.congr_hom ((fs d i).naturality φ) σ }
  left_inv _ := rfl
  right_inv _ := rfl

instance genEMSpace_kanComplex (g : ℕ → ℕ) (n : ℕ) : SSet.KanComplex (genEMSpace g n) := by
  rw [SSet.KanComplex.iff]
  intro k i f hf
  have hcomp : ∀ d (j : Fin (g d)),
      ∃ w : Δ[k + 1] ⟶ simplicialEM (ZMod 2) (n + d),
        Λ[k + 1, i].ι ≫ w = hf.desc ≫ genEMSpaceProj g n d j := fun d j => by
    obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ genEMSpaceProj g n d j)
    exact ⟨w, hw.symm⟩
  choose w hw using hcomp
  refine ⟨(genEMSpaceHomEquiv Δ[k + 1] g n).symm w, fun r hr => ?_⟩
  ext q σ; funext d j
  have h1 : SSet.stdSimplex.δ r ≫ w d j = f r hr ≫ genEMSpaceProj g n d j := by
    rw [← SSet.horn.ι_ι i r hr, Category.assoc, hw d j, ← Category.assoc, hf.ι_desc r hr]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 q) σ

/-- Path space `∏_{d, i} W K(𝔽₂, n + d)` for `genEMSpace g (n + 1)`. -/
def genEMPathSpace (g : ℕ → ℕ) (n : ℕ) : SSet.{0} where
  obj q := ∀ d : ℕ, Fin (g d) → (simplicialEMPath (ZMod 2) (n + d)).obj q
  map f := TypeCat.ofHom fun x d i => (simplicialEMPath (ZMod 2) (n + d)).map f (x d i)
  map_id q := by
    ext x d i
    exact ConcreteCategory.congr_hom ((simplicialEMPath (ZMod 2) (n + d)).map_id q) (x d i)
  map_comp f g' := by
    ext x d i
    exact ConcreteCategory.congr_hom ((simplicialEMPath (ZMod 2) (n + d)).map_comp f g') (x d i)

private def castEMObj {a b : ℕ} (h : a = b) (q : SimplexCategoryᵒᵖ) :
    (simplicialEM (ZMod 2) a).obj q → (simplicialEM (ZMod 2) b).obj q :=
  fun x => h ▸ x

private lemma castEMObj_map {a b : ℕ} (h : a = b) {q₁ q₂ : SimplexCategoryᵒᵖ} (φ : q₁ ⟶ q₂)
    (x : (simplicialEM (ZMod 2) a).obj q₁) :
    (simplicialEM (ZMod 2) b).map φ (castEMObj h q₁ x) =
      castEMObj h q₂ ((simplicialEM (ZMod 2) a).map φ x) := by
  subst h; rfl

private lemma castEMObj_eq_iff {a b : ℕ} (h1 : a = b) (h2 : b = a) (q : SimplexCategoryᵒᵖ)
    (x : (simplicialEM (ZMod 2) a).obj q) (y : (simplicialEM (ZMod 2) b).obj q) :
    castEMObj h1 q x = y ↔ x = castEMObj h2 q y := by
  subst h1; rfl

/-- Componentwise path–loop fibration `genEMPathSpace g n ⟶ genEMSpace g (n + 1)`. -/
def genEMPathFibration (g : ℕ → ℕ) (n : ℕ) : genEMPathSpace g n ⟶ genEMSpace g (n + 1) where
  app q := TypeCat.ofHom fun x d i =>
    castEMObj (by omega) q ((emPathFibration (ZMod 2) (n + d)).app q (x d i))
  naturality _ _ φ := by
    ext x; funext d i
    have hnat := ConcreteCategory.congr_hom ((emPathFibration (ZMod 2) (n + d)).naturality φ) (x d i)
    exact (congrArg (castEMObj (by omega) _) hnat).trans (castEMObj_map (by omega) φ _).symm

/-- `genEMPathFibration g n` is a Kan fibration. -/
instance fibration_genEMPathFibration (g : ℕ → ℕ) (n : ℕ) :
    Fibration (genEMPathFibration g n) := by
  rw [fibration_iff_hornLift]
  intro k i u v huv
  have hcomp : ∀ d (j : Fin (g d)),
      ∃ w : Δ[k + 1] ⟶ simplicialEMPath (ZMod 2) (n + d),
        Λ[k + 1, i].ι ≫ w = (u ≫
          { app := fun _ => TypeCat.ofHom fun x => x d j, naturality := fun _ _ _ => rfl }) ∧
        w ≫ emPathFibration (ZMod 2) (n + d) =
          { app := fun q => TypeCat.ofHom fun σ => castEMObj (by omega) q ((v.app q σ) d j)
            naturality := fun _ _ φ => by
              ext σ
              have hd := congrFun (congrFun (ConcreteCategory.congr_hom (v.naturality φ) σ) d) j
              exact (congrArg (castEMObj (by omega) _) hd).trans (castEMObj_map (by omega) φ _).symm } := by
    intro d j
    refine ((fibration_iff_hornLift (emPathFibration (ZMod 2) (n + d))).mp inferInstance) k i _ _ ?_
    ext q σ
    have h := congrFun (congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app huv q) σ) d) j
    exact (castEMObj_eq_iff (by omega) (by omega) q _ _).mp h
  choose w hw₁ hw₂ using hcomp
  refine ⟨{ app := fun q => TypeCat.ofHom fun σ d j => (w d j).app q σ
            naturality := fun _ _ φ => by
              ext σ; funext d j
              exact ConcreteCategory.congr_hom ((w d j).naturality φ) σ }, ?_, ?_⟩
  · ext q σ; funext d j; exact ConcreteCategory.congr_hom (NatTrans.congr_app (hw₁ d j) q) σ
  · ext q σ; funext d j
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hw₂ d j) q) σ
    exact (castEMObj_eq_iff (by omega) (by omega) q _ _).mpr h

/-- Exact representability of mod-2 cohomology tuples by `genEMSpace g n`:
`[S, ∏_{d, i} K(𝔽₂, n + d)] ≃ ∀ d, Fin (g d) → H^{n + d}(S; 𝔽₂)`. -/
def genEMSpace_representability (S : SSet.{0}) (g : ℕ → ℕ) (n : ℕ) :
    SimplicialHomotopyClasses S (genEMSpace g n) ≃
      (∀ d : ℕ, Fin (g d) → Mod2CapProduct.Cohomology S (n + d)) where
  toFun := Quot.lift
    (fun f d i => simplicialK_representability S (n + d) (Quot.mk _ (f ≫ genEMSpaceProj g n d i)))
    fun f₁ f₂ ⟨H⟩ => funext fun d => funext fun i =>
      congrArg (simplicialK_representability S (n + d))
        (Quot.sound ⟨{ h := H.h ≫ genEMSpaceProj g n d i
                       h₀ := by rw [← Category.assoc, H.h₀]; rfl
                       h₁ := by rw [← Category.assoc, H.h₁]; rfl
                       rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩)
  invFun cs :=
    Quot.mk _ ((genEMSpaceHomEquiv S g n).symm fun d i =>
      Classical.choose (Quot.exists_rep ((simplicialK_representability S (n + d)).symm (cs d i))))
  left_inv c := Quot.inductionOn c fun f => by
    have hhtpy : ∀ d (i : Fin (g d)),
        Nonempty (SSet.Homotopy
          (Classical.choose (Quot.exists_rep
            ((simplicialK_representability S (n + d)).symm
              (simplicialK_representability S (n + d) (Quot.mk _ (f ≫ genEMSpaceProj g n d i))))))
          (f ≫ genEMSpaceProj g n d i)) := fun d i => by
      let cls : SimplicialHomotopyClasses S (simplicialEM (ZMod 2) (n + d)) :=
        Quot.mk _ (f ≫ genEMSpaceProj g n d i)
      let rep := Classical.choose (Quot.exists_rep
        ((simplicialK_representability S (n + d)).symm (simplicialK_representability S (n + d) cls)))
      have hrep : (Quot.mk _ rep : SimplicialHomotopyClasses S (simplicialEM (ZMod 2) (n + d))) =
          (simplicialK_representability S (n + d)).symm (simplicialK_representability S (n + d) cls) :=
        Classical.choose_spec (Quot.exists_rep _)
      have heq : (Quot.mk _ rep : SimplicialHomotopyClasses S (simplicialEM (ZMod 2) (n + d))) = cls :=
        hrep.trans (Equiv.symm_apply_apply _ _)
      have hrep' := congrArg (simplicialEM_representability (ZMod 2) S (n + d)) heq
      exact (simplicialHomotopic_simplicialEM_iff (ZMod 2) (n + d) _ _).mpr (by
        have h' := QuotientAddGroup.eq.mp hrep'
        rwa [neg_add_eq_sub] at h')
    exact Quot.sound ⟨{
      h := (genEMSpaceHomEquiv (S ⊗ Δ[1]) g n).symm fun d i => (Nonempty.some (hhtpy d i)).h
      h₀ := by
        ext q σ; funext d i
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hhtpy d i)).h₀ q) σ
      h₁ := by
        ext q σ; funext d i
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hhtpy d i)).h₁ q) σ
      rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩
  right_inv cs := funext fun d => funext fun i => by
    let rep := Classical.choose (Quot.exists_rep ((simplicialK_representability S (n + d)).symm (cs d i)))
    have hrep : (Quot.mk _ rep : SimplicialHomotopyClasses S (simplicialEM (ZMod 2) (n + d))) =
        (simplicialK_representability S (n + d)).symm (cs d i) :=
      Classical.choose_spec (Quot.exists_rep _)
    change simplicialK_representability S (n + d) (Quot.mk _ rep) = cs d i
    rw [hrep, Equiv.apply_symm_apply]

/-- Non-vacuous sanity check: `emPathFibration (ZMod 2) 1` and `genEMPathFibration` are
Mathlib `HomotopicalAlgebra.Fibration`s, and `genEMSpace` represents nontrivial mod-2 cohomology. -/
theorem simplicialEMLoop_sanity :
    Fibration (emPathFibration (ZMod 2) 1) ∧
    Fibration (genEMPathFibration (fun d => if d = 0 then 1 else 0) 0) ∧
    Nontrivial (SimplicialHomotopyClasses Δ[0] (genEMSpace (fun d => if d = 0 then 1 else 0) 0)) := by
  refine ⟨fibration_emPathFibration (ZMod 2) 1,
    fibration_genEMPathFibration (fun d => if d = 0 then 1 else 0) 0, ?_⟩
  let g : ℕ → ℕ := fun d => if d = 0 then 1 else 0
  let e := genEMSpace_representability Δ[0] g 0
  let c0 : ∀ d : ℕ, Fin (g d) → Mod2CapProduct.Cohomology Δ[0] (0 + d) := fun _ _ => 0
  let c1 : ∀ d : ℕ, Fin (g d) → Mod2CapProduct.Cohomology Δ[0] (0 + d) := fun d _ =>
    match d with
    | 0 => Mod2CapProduct.cohomologyMk Δ[0] 0
        ⟨Mod2CapProduct.cochainOne Δ[0], Mod2CapProduct.coboundary_cochainOne Δ[0]⟩
    | _ + 1 => 0
  refine ⟨e.symm c0, e.symm c1, fun h => ?_⟩
  have h01 : c0 0 ⟨0, by decide⟩ = c1 0 ⟨0, by decide⟩ :=
    congrFun (congrFun (e.symm.injective h) 0) ⟨0, by decide⟩
  have hne := representingMap_cohomologyOne_ne_zero
  rw [simplicialK_representability_representingMap] at hne
  exact hne h01.symm

end GenEMSpace

end SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
