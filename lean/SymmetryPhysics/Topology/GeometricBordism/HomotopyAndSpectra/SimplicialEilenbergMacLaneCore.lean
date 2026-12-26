/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.BigOperators
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Simplicial Eilenberg–MacLane Spaces `K(G, n)`: Core Construction and Kan Complex Property

This module builds the core algebraic-topological infrastructure for simplicial Eilenberg–MacLane
spaces `K(G, n)` with coefficients in an arbitrary additive commutative group `G`:

1. `G`-valued simplicial cochains `Cochain G S m`, alternating coboundary `coboundary G S m`,
   `coboundary_coboundary` (`d ∘ d = 0`), cocycles `Cocycles`, coboundaries `Coboundaries`,
   absolute and relative simplicial cohomology `SimpCohomology` and `RelSimpCohomology`.
2. The simplicial Eilenberg–MacLane space `simplicialEM G n : SSet.{0}` whose `q`-simplices are
   `Cocycles G Δ[q] n`, together with the canonical additive bijection
   `simplicialEMHomEquivCocycles : (S ⟶ simplicialEM G n) ≃+ Cocycles G S n`.
3. The explicit horn contraction `hornCone G k i m` satisfying `d ∘ h_i + h_i ∘ d = id` and
   preserving `Λ[k, i]`, proving `SSet.KanComplex (simplicialEM G n)` for all `G` and `n`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. General `G`-Valued Simplicial Cochains, Cocycles, and Cohomology -/

section Cochains

variable (G : Type) [AddCommGroup G]

/-- `G`-valued `m`-cochains on a simplicial set `S : SSet.{0}`. -/
abbrev Cochain (S : SSet.{0}) (m : ℕ) : Type := (S _⦋m⦌) → G

/-- Alternating-sign simplicial coboundary `δ : C^m(S; G) →+ C^{m+1}(S; G)`. -/
def coboundary (S : SSet.{0}) (m : ℕ) : Cochain G S m →+ Cochain G S (m + 1) where
  toFun α σ := ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • α (S.δ i σ)
  map_zero' := by funext σ; simp
  map_add' α β := by funext σ; simp [zsmul_add, Finset.sum_add_distrib]

@[simp] lemma coboundary_apply (S : SSet.{0}) (m : ℕ) (α : Cochain G S m) (σ : S _⦋m + 1⦌) :
    coboundary G S m α σ = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • α (S.δ i σ) := rfl

/-- Pullback of `G`-valued cochains along a simplicial map `f : S₁ ⟶ S₂`. -/
def cochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (m : ℕ) : Cochain G S₂ m →+ Cochain G S₁ m where
  toFun α σ := α (f.app (op ⦋m⦌) σ)
  map_zero' := rfl; map_add' _ _ := rfl

@[simp] lemma cochainMap_apply {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (m : ℕ)
    (α : Cochain G S₂ m) (σ : S₁ _⦋m⦌) : cochainMap G f m α σ = α (f.app (op ⦋m⦌) σ) := rfl
lemma cochainMap_id (S : SSet.{0}) (m : ℕ) (α : Cochain G S m) : cochainMap G (𝟙 S) m α = α := rfl
lemma cochainMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (m : ℕ) (α : Cochain G S₃ m) :
    cochainMap G (f ≫ g) m α = cochainMap G f m (cochainMap G g m α) := rfl
lemma cochainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (m : ℕ) (α : Cochain G S₂ m) :
    cochainMap G f (m + 1) (coboundary G S₂ m α) = coboundary G S₁ m (cochainMap G f m α) := by
  funext σ; simp [SSet.δ_naturality_apply]
lemma neg_one_zsmul_add_succ (k : ℕ) (x : G) : (-1 : ℤ) ^ (k + 1) • x + (-1 : ℤ) ^ k • x = 0 := by
  rw [pow_succ, mul_neg_one, neg_zsmul, neg_add_cancel]
private lemma sset_δ_comp_δ (S : SSet.{0}) {m : ℕ} {a b : Fin (m + 2)} (hab : a ≤ b) (σ : S _⦋m + 2⦌) :
    S.δ a (S.δ b.succ σ) = S.δ b (S.δ a.castSucc σ) := ConcreteCategory.congr_hom (S.δ_comp_δ (n := m) hab) σ

/-- Fundamental identity `d ∘ d = 0` for `G`-valued simplicial cochains. -/
theorem coboundary_coboundary (S : SSet.{0}) (m : ℕ) (α : Cochain G S m) :
    coboundary G S (m + 1) (coboundary G S m α) = 0 := by
  funext σ
  simp only [coboundary_apply, Pi.zero_apply, Finset.smul_sum, smul_smul, ← pow_add]
  have hsplit : ∀ i : Fin (m + 3),
      (∑ j : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • α (S.δ j (S.δ i σ))) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.castSucc < i),
        (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • α (S.δ j (S.δ i σ))) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => ¬ j.castSucc < i),
        (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • α (S.δ j (S.δ i σ))) :=
    fun i => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (n := m + 2), Fin.sum_univ_castSucc (n := m + 2)]
  have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.castSucc < (0 : Fin (m + 3))),
      (-1 : ℤ) ^ ((0 : Fin (m + 3)).val + j.val) • α (S.δ j (S.δ 0 σ))) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp at hj
  have hlast : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => ¬ j.castSucc < Fin.last (m + 2)),
      (-1 : ℤ) ^ ((Fin.last (m + 2)).val + j.val) • α (S.δ j (S.δ (Fin.last (m + 2)) σ))) = 0 :=
    Finset.sum_eq_zero fun j hj =>
      absurd j.castSucc_lt_last (Finset.mem_filter.mp hj).2
  rw [h0, zero_add, hlast, add_zero, Finset.sum_sigma', Finset.sum_sigma']
  let s₁ := Finset.univ.sigma (fun b : Fin (m + 2) => Finset.univ.filter (fun a : Fin (m + 2) => a ≤ b))
  have h1 : (∑ x ∈ Finset.univ.sigma (fun b : Fin (m + 2) =>
      Finset.univ.filter (fun a : Fin (m + 2) => a.castSucc < b.succ)),
      (-1 : ℤ) ^ (x.1.succ.val + x.2.val) • α (S.δ x.2 (S.δ x.1.succ σ))) =
      ∑ x ∈ s₁, (-1 : ℤ) ^ (x.1.val + x.2.val + 1) • α (S.δ x.1 (S.δ x.2.castSucc σ)) := by
    refine Finset.sum_congr (by ext ⟨b, a⟩; simp [s₁, Fin.castSucc_lt_succ_iff]) fun ⟨b, a⟩ hx => ?_
    rw [sset_δ_comp_δ S (by simpa [s₁] using hx) σ,
      show b.succ.val + a.val = b.val + a.val + 1 by simp [Fin.val_succ]; omega]
  have h2 : (∑ x ∈ Finset.univ.sigma (fun a : Fin (m + 2) =>
      Finset.univ.filter (fun b : Fin (m + 2) => ¬ b.castSucc < a.castSucc)),
      (-1 : ℤ) ^ (x.1.castSucc.val + x.2.val) • α (S.δ x.2 (S.δ x.1.castSucc σ))) =
      ∑ x ∈ s₁, (-1 : ℤ) ^ (x.1.val + x.2.val) • α (S.δ x.1 (S.δ x.2.castSucc σ)) :=
    Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun ⟨a, b⟩ hx => by simpa [s₁, Fin.castSucc_lt_castSucc_iff] using hx)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by cases h; rfl)
      (fun ⟨b, a⟩ hx => ⟨⟨a, b⟩, by simpa [s₁, Fin.castSucc_lt_castSucc_iff] using hx, rfl⟩)
      (fun ⟨a, b⟩ _ => by simp [add_comm])
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x _ => neg_one_zsmul_add_succ G (x.1.val + x.2.val) _

/-- `G`-valued `n`-cocycles on `S`. -/
def Cocycles (S : SSet.{0}) (n : ℕ) : AddSubgroup (Cochain G S n) := (coboundary G S n).ker
/-- `G`-valued `n`-coboundaries inside `Cocycles G S n`. -/
def Coboundaries (S : SSet.{0}) (n : ℕ) : AddSubgroup (Cocycles G S n) :=
  match n with
  | 0 => ⊥
  | n + 1 => ((coboundary G S n).codRestrict (Cocycles G S (n + 1)) (coboundary_coboundary G S n)).range
/-- `G`-valued simplicial cohomology `H^n(S; G)`. -/
abbrev SimpCohomology (S : SSet.{0}) (n : ℕ) : Type := Cocycles G S n ⧸ Coboundaries G S n
/-- Quotient projection `Z^n(S; G) →+ H^n(S; G)`. -/
def simpCohomologyMk (S : SSet.{0}) (n : ℕ) : Cocycles G S n →+ SimpCohomology G S n :=
  QuotientAddGroup.mk' (Coboundaries G S n)
/-- Relative cochains `C^n(S, A; G)` vanishing on a subcomplex `A : S.Subcomplex`. -/
def RelCochains (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddSubgroup (Cochain G S n) :=
  (cochainMap G A.ι n).ker
/-- Relative cocycles `Z^n(S, A; G)` vanishing on `A`. -/
def RelCocycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddSubgroup (Cochain G S n) :=
  RelCochains G S A n ⊓ Cocycles G S n
/-- Relative coboundaries `B^n(S, A; G)` inside `RelCocycles G S A n`. -/
def RelCoboundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddSubgroup (RelCocycles G S A n) :=
  match n with
  | 0 => ⊥
  | n + 1 =>
    (((coboundary G S n).comp (RelCochains G S A n).subtype).codRestrict
      (RelCocycles G S A (n + 1)) fun β => AddSubgroup.mem_inf.mpr
        ⟨by change cochainMap G A.ι (n + 1) (coboundary G S n β.1) = 0
            rw [cochainMap_coboundary, show cochainMap G A.ι n β.1 = 0 from β.2, map_zero],
         coboundary_coboundary G S n β.1⟩).range
/-- Relative `G`-valued simplicial cohomology `H^n(S, A; G)`. -/
abbrev RelSimpCohomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type :=
  RelCocycles G S A n ⧸ RelCoboundaries G S A n
/-- Quotient projection `Z^n(S, A; G) →+ H^n(S, A; G)`. -/
def relSimpCohomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    RelCocycles G S A n →+ RelSimpCohomology G S A n :=
  QuotientAddGroup.mk' (RelCoboundaries G S A n)

end Cochains

/-! ### 2. The Simplicial Eilenberg–MacLane Space `K(G, n)` and Universal Property -/

section SimplicialEMDef

variable (G : Type) [AddCommGroup G]

/-- The simplicial Eilenberg–MacLane space `K(G, n)` whose `q`-simplices are `n`-cocycles
`Cocycles G Δ[q] n`. -/
def simplicialEM (n : ℕ) : SSet.{0} where
  obj q := Cocycles G (Δ[q.unop.len]) n
  map {p q} f := TypeCat.ofHom fun α =>
    ⟨cochainMap G (SSet.stdSimplex.map f.unop) n α.1, by
      change coboundary G _ n _ = 0
      rw [← cochainMap_coboundary, show coboundary G _ n α.1 = 0 from α.2, map_zero]⟩
  map_id q := by
    ext α σ; change α.1 ((SSet.stdSimplex.map (𝟙 q.unop)).app (op ⦋n⦌) σ) = α.1 σ
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{0} q.unop]; rfl
  map_comp {p q r} f g := by
    ext α σ; change α.1 ((SSet.stdSimplex.map (g.unop ≫ f.unop)).app (op ⦋n⦌) σ) = _
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{0} g.unop f.unop]; rfl

instance instAddCommGroupSimplicialEMObj (n : ℕ) (q : SimplexCategoryᵒᵖ) :
    AddCommGroup ((simplicialEM G n).obj q) :=
  inferInstanceAs (AddCommGroup (Cocycles G (Δ[q.unop.len]) n))
/-- Zero `0`-simplex serving as the canonical basepoint of `simplicialEM G n`. -/
def simplicialEMBase (n : ℕ) : (simplicialEM G n) _⦋0⦌ := 0

/-- Universal bijection `(S ⟶ simplicialEM G n) ≃ Cocycles G S n`. -/
def simplicialEMHomEquivCocyclesEquiv (S : SSet.{0}) (n : ℕ) :
    (S ⟶ simplicialEM G n) ≃ Cocycles G S n where
  toFun f :=
    ⟨fun σ => (f.app (op ⦋n⦌) σ).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)), by
      funext σ
      change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (f.app (op ⦋n⦌) (S.δ i σ)).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = 0
      have hnat : ∀ i : Fin (n + 2),
          (f.app (op ⦋n⦌) (S.δ i σ)).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
          (f.app (op ⦋n + 1⦌) σ).1 (Δ[n + 1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) := by
        intro i
        have h := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) σ
        have h' := congrFun (congrArg Subtype.val h) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
        exact h'.trans (congrArg (f.app (op ⦋n + 1⦌) σ).1 (by
          rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp]
          change SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i ≫ 𝟙 ⦋n + 1⦌)
          rw [Category.comp_id]))
      simp_rw [hnat]
      exact congrFun (f.app (op ⦋n + 1⦌) σ).2 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))⟩
  invFun α :=
    { app := fun q => TypeCat.ofHom fun σ =>
        ⟨fun φ => α.1 (S.map (SSet.stdSimplex.objEquiv φ).op σ), by
          funext τ
          change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            α.1 (S.map (SimplexCategory.δ i ≫ SSet.stdSimplex.objEquiv τ).op σ)) = 0
          have hterm : ∀ i : Fin (n + 2),
              S.map (SimplexCategory.δ i ≫ SSet.stdSimplex.objEquiv τ).op σ =
              S.δ i (S.map (SSet.stdSimplex.objEquiv τ).op σ) := fun i => by
            rw [op_comp, S.map_comp]; rfl
          simp_rw [hterm]
          exact congrFun α.2 (S.map (SSet.stdSimplex.objEquiv τ).op σ)⟩
      naturality := fun p q ψ => by
        ext σ; apply Subtype.ext; funext φ
        change α.1 (S.map (SSet.stdSimplex.objEquiv φ).op (S.map ψ σ)) =
          α.1 (S.map (SSet.stdSimplex.objEquiv φ ≫ ψ.unop).op σ)
        rw [op_comp, S.map_comp]; rfl }
  left_inv f := by
    ext q σ; apply Subtype.ext; funext φ
    have h := ConcreteCategory.congr_hom (f.naturality (SSet.stdSimplex.objEquiv φ).op) σ
    have h' := congrFun (congrArg Subtype.val h) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    exact h'.trans (congrArg (f.app q σ).1 (by
      change (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv φ)).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = φ
      rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]))
  right_inv α := by
    apply Subtype.ext; funext σ
    change α.1 (S.map (𝟙 ⦋n⦌).op σ) = α.1 σ
    rw [op_id, S.map_id]; rfl

/-- `AddCommGroup` structure on `S ⟶ simplicialEM G n` transported from `Cocycles G S n`. -/
instance instAddCommGroupHomSimplicialEM (S : SSet.{0}) (n : ℕ) :
    AddCommGroup (S ⟶ simplicialEM G n) := (simplicialEMHomEquivCocyclesEquiv G S n).addCommGroup
/-- Universal additive equivalence `(S ⟶ simplicialEM G n) ≃+ Cocycles G S n`. -/
def simplicialEMHomEquivCocycles (S : SSet.{0}) (n : ℕ) :
    (S ⟶ simplicialEM G n) ≃+ Cocycles G S n :=
  { simplicialEMHomEquivCocyclesEquiv G S n with
    map_add' := fun _ _ => (simplicialEMHomEquivCocyclesEquiv G S n).apply_symm_apply _ }
lemma simplicialEMHomEquivCocycles_natural {S₁ S₂ : SSet.{0}} (n : ℕ)
    (u : S₁ ⟶ S₂) (f : S₂ ⟶ simplicialEM G n) :
    (simplicialEMHomEquivCocycles G S₁ n (u ≫ f)).1 =
      cochainMap G u n (simplicialEMHomEquivCocycles G S₂ n f).1 := rfl
lemma simplicialEMHomEquivCocycles_comp_eq_zero_iff {S : SSet.{0}} (A : S.Subcomplex) (n : ℕ)
    (f : S ⟶ simplicialEM G n) :
    A.ι ≫ f = SSet.const (simplicialEMBase G n) ↔
      (simplicialEMHomEquivCocycles G S n f).1 ∈ RelCochains G S A n := by
  have hconst : (simplicialEMHomEquivCocycles G (A : SSet.{0}) n
      (SSet.const (simplicialEMBase G n))).1 = 0 := funext fun _ => rfl
  refine ⟨fun h => ?_, fun h => (simplicialEMHomEquivCocycles G (A : SSet.{0}) n).injective <|
    Subtype.ext (by rw [simplicialEMHomEquivCocycles_natural, hconst]; exact h)⟩
  change cochainMap G A.ι n (simplicialEMHomEquivCocycles G S n f).1 = 0
  rw [← simplicialEMHomEquivCocycles_natural, h, hconst]

end SimplicialEMDef

/-! ### 3. Horn Contraction `hornCone` and Kan Complex Property of `K(G, n)` -/

section HornConeAndKan

variable (G : Type) [AddCommGroup G]

/-- Number of indices where `φ : (Δ[k] : SSet.{0}) _⦋m⦌` takes values strictly less than `i`. -/
def hornCutoff {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m⦌) : Fin (m + 2) :=
  ⟨(Finset.univ.filter fun a : Fin (m + 1) => φ a < i).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private lemma hornCutoff_lt_iff {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m⦌)
    (a : Fin (m + 1)) : a.castSucc < hornCutoff i φ ↔ φ a < i := by
  have hmono := SSet.stdSimplex.monotone_apply φ
  have hset : (Finset.univ.filter fun b : Fin (m + 1) => φ b < i) =
      Finset.univ.filter (fun b : Fin (m + 1) => b.val < (hornCutoff i φ).val) := by
    by_cases hex : ∃ b : Fin (m + 1), ¬ φ b < i
    · have hfin : (Finset.univ.filter fun b : Fin (m + 1) => ¬ φ b < i).Nonempty := by
        rcases hex with ⟨b, hb⟩; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      let b₀ := (Finset.univ.filter fun b : Fin (m + 1) => ¬ φ b < i).min' hfin
      have hb₀_ge : ¬ φ b₀ < i := (Finset.mem_filter.mp (Finset.min'_mem _ hfin)).2
      have hiff : ∀ b : Fin (m + 1), φ b < i ↔ b < b₀ := fun b =>
        ⟨fun hb => lt_of_not_ge fun hge => hb₀_ge (lt_of_le_of_lt (hmono hge) hb),
         fun hb => by
           by_contra hnot
           exact not_le_of_gt hb
             (Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnot⟩))⟩
      have hcard : (hornCutoff i φ).val = b₀.val := by
        simp only [hornCutoff, hiff]
        rw [show (Finset.univ.filter fun b : Fin (m + 1) => b < b₀) = Finset.Iio b₀ by ext b; simp,
          Fin.card_Iio]
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, hcard]; rfl
    · push Not at hex
      have hcard : (hornCutoff i φ).val = m + 1 := by
        simp [hornCutoff, Finset.filter_true_of_mem fun b _ => hex b]
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hex, hcard, b.isLt]
  have hmem : a ∈ Finset.univ.filter (fun b : Fin (m + 1) => φ b < i) ↔
      a ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < (hornCutoff i φ).val) := by rw [hset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.symm

/-- Insert vertex `i` into a monotone `m`-simplex `φ` of `Δ[k]` at `hornCutoff i φ`. -/
def hornConeSimplex {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m⦌) :
    (Δ[k] : SSet.{0}) _⦋m + 1⦌ :=
  SSet.stdSimplex.objMk.{0} (n := ⦋k⦌) (m := op ⦋m + 1⦌)
    { toFun := fun (j : Fin (m + 2)) =>
        if h1 : j < hornCutoff i φ then φ ⟨j.1, lt_of_lt_of_le h1 (Nat.le_of_lt_succ (hornCutoff i φ).2)⟩
        else if h2 : j = hornCutoff i φ then i
        else φ ⟨j.1 - 1, by
          have : (hornCutoff i φ).1 < j.1 :=
            lt_of_le_of_ne (not_lt.mp h1) (fun heq => h2 (Fin.ext heq.symm))
          omega⟩
      monotone' := fun (j₁ j₂ : Fin (m + 2)) hj => by
        have hmono := SSet.stdSimplex.monotone_apply φ
        dsimp only
        by_cases h1 : j₁ < hornCutoff i φ
        · rw [dif_pos h1]
          by_cases h2 : j₂ < hornCutoff i φ
          · rw [dif_pos h2]; exact hmono (show (⟨j₁.1, _⟩ : Fin (m + 1)) ≤ ⟨j₂.1, _⟩ from hj)
          · rw [dif_neg h2]
            by_cases h3 : j₂ = hornCutoff i φ
            · rw [dif_pos h3]; exact le_of_lt ((hornCutoff_lt_iff i φ ⟨j₁.1, _⟩).mp h1)
            · rw [dif_neg h3]
              have : (hornCutoff i φ).1 < j₂.1 :=
                lt_of_le_of_ne (not_lt.mp h2) (fun heq => h3 (Fin.ext heq.symm))
              exact hmono (show (⟨j₁.1, _⟩ : Fin (m + 1)) ≤ ⟨j₂.1 - 1, _⟩ by
                change j₁.1 ≤ j₂.1 - 1; have : j₁.1 < (hornCutoff i φ).1 := h1; omega)
        · rw [dif_neg h1, dif_neg (fun h2 => h1 (lt_of_le_of_lt hj h2))]
          by_cases h1e : j₁ = hornCutoff i φ
          · rw [dif_pos h1e]
            by_cases h2e : j₂ = hornCutoff i φ
            · rw [dif_pos h2e]
            · rw [dif_neg h2e]
              have hlt : (hornCutoff i φ).1 < j₂.1 :=
                lt_of_le_of_ne (not_lt.mp (fun h2 => h1 (lt_of_le_of_lt hj h2)))
                  (fun heq => h2e (Fin.ext heq.symm))
              have hj₂ : j₂.1 < m + 2 := j₂.2
              have hge : ¬ (⟨j₂.1 - 1, by omega⟩ : Fin (m + 1)).castSucc < hornCutoff i φ := by
                change ¬ j₂.1 - 1 < (hornCutoff i φ).1; omega
              exact not_lt.mp (mt (hornCutoff_lt_iff i φ _).mpr hge)
          · have h1gt : hornCutoff i φ < j₁ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
            rw [dif_neg h1e, dif_neg (ne_of_gt (lt_of_lt_of_le h1gt hj))]
            exact hmono (show (⟨j₁.1 - 1, _⟩ : Fin (m + 1)) ≤ ⟨j₂.1 - 1, _⟩ from
              Nat.sub_le_sub_right hj 1) }

private lemma val_succAbove {n : ℕ} (r : Fin (n + 2)) (a : Fin (n + 1)) :
    (r.succAbove a : ℕ) = if a.1 < r.1 then a.1 else a.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

lemma hornConeSimplex_δ_cutoff {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m⦌) :
    (Δ[k] : SSet.{0}).δ (hornCutoff i φ) (hornConeSimplex i φ) = φ := by
  apply SSet.stdSimplex.ext; intro a
  change (hornConeSimplex i φ) ((hornCutoff i φ).succAbove a) = φ a
  simp only [hornConeSimplex, SSet.stdSimplex.objMk_apply, OrderHom.coe_mk]
  by_cases ha : a.castSucc < hornCutoff i φ
  · rw [Fin.succAbove_of_castSucc_lt _ _ ha, dif_pos ha]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp ha)]
    have hgt : hornCutoff i φ < a.succ := by
      have : (hornCutoff i φ).1 ≤ a.1 := not_lt.mp ha
      change (hornCutoff i φ).1 < a.1 + 1; omega
    rw [dif_neg (not_lt.mpr hgt.le), dif_neg (ne_of_gt hgt)]; rfl

private lemma hornCutoff_δ_of_lt {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m + 1⦌)
    {r : Fin (m + 2)} (hr : r.castSucc < hornCutoff i φ) :
    (hornCutoff i ((Δ[k] : SSet.{0}).δ r φ)).val + 1 = (hornCutoff i φ).val := by
  dsimp only [hornCutoff]
  have hrmem : r ∈ Finset.univ.filter (fun a : Fin (m + 2) => φ a < i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hornCutoff_lt_iff i φ r).mp hr⟩
  rw [← Finset.card_erase_add_one hrmem]; congr 1
  refine Finset.card_bij (fun a _ => r.succAbove a)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and] at ha ⊢
      exact ⟨Fin.succAbove_ne r a, ha⟩)
    (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    (fun b hb => by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb.1
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hb.2⟩, rfl⟩)

private lemma hornCutoff_δ_of_ge {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m + 1⦌)
    {r : Fin (m + 2)} (hr : ¬ r.castSucc < hornCutoff i φ) :
    (hornCutoff i ((Δ[k] : SSet.{0}).δ r φ)).val = (hornCutoff i φ).val := by
  dsimp only [hornCutoff]
  have hrnot : r ∉ Finset.univ.filter (fun a : Fin (m + 2) => φ a < i) :=
    fun h => hr ((hornCutoff_lt_iff i φ r).mpr (Finset.mem_filter.mp h).2)
  refine Finset.card_bij (fun a _ => r.succAbove a)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha)
    (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    (fun b hb => by
      have hne : b ≠ r := fun h => hrnot (h ▸ hb)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp hb).2⟩, rfl⟩)

private lemma hornConeSimplex_δ_of_lt {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m + 1⦌)
    {r : Fin (m + 2)} (hr : r.castSucc < hornCutoff i φ) :
    (Δ[k] : SSet.{0}).δ r.castSucc (hornConeSimplex i φ) = hornConeSimplex i ((Δ[k] : SSet.{0}).δ r φ) := by
  have hc := hornCutoff_δ_of_lt i φ hr
  have hrc : r.1 < (hornCutoff i φ).1 := hr
  apply SSet.stdSimplex.ext; intro j
  change hornConeSimplex i φ (r.castSucc.succAbove j) = hornConeSimplex i (Δ[k].δ r φ) j
  simp only [hornConeSimplex, SSet.stdSimplex.objMk_apply, OrderHom.coe_mk]
  have hva : (r.castSucc.succAbove j : ℕ) = if j.1 < r.1 then j.1 else j.1 + 1 :=
    val_succAbove r.castSucc j
  by_cases hj1 : j < hornCutoff i (Δ[k].δ r φ)
  · have hj1' : j.1 < (hornCutoff i (Δ[k].δ r φ)).1 := hj1
    have h1 : r.castSucc.succAbove j < hornCutoff i φ := by
      change (r.castSucc.succAbove j : ℕ) < _; rw [hva]; split_ifs <;> omega
    rw [dif_pos h1, dif_pos hj1]; change φ ⟨(r.castSucc.succAbove j).1, _⟩ = φ (r.succAbove ⟨j.1, _⟩)
    congr 1; apply Fin.ext; change (r.castSucc.succAbove j : ℕ) = (r.succAbove ⟨j.1, _⟩ : ℕ)
    rw [hva, val_succAbove]
  · by_cases hj2 : j = hornCutoff i (Δ[k].δ r φ)
    · have h2 : r.castSucc.succAbove j = hornCutoff i φ := by
        apply Fin.ext; rw [hva]; subst hj2; split_ifs <;> omega
      rw [dif_neg (by rw [h2]; exact lt_irrefl _), dif_pos h2, dif_neg hj1, dif_pos hj2]
    · have hjgt : (hornCutoff i (Δ[k].δ r φ)).1 < j.1 :=
        lt_of_le_of_ne (not_lt.mp hj1) (fun heq => hj2 (Fin.ext heq.symm))
      have hgt : hornCutoff i φ < r.castSucc.succAbove j := by
        change _ < (r.castSucc.succAbove j : ℕ); rw [hva]; split_ifs <;> omega
      rw [dif_neg (not_lt.mpr hgt.le), dif_neg (ne_of_gt hgt), dif_neg hj1, dif_neg hj2]
      change φ ⟨(r.castSucc.succAbove j).1 - 1, _⟩ = φ (r.succAbove ⟨j.1 - 1, _⟩)
      congr 1; apply Fin.ext; change (r.castSucc.succAbove j : ℕ) - 1 = (r.succAbove ⟨j.1 - 1, _⟩ : ℕ)
      rw [hva, val_succAbove]; dsimp only; split_ifs <;> omega

private lemma hornConeSimplex_δ_of_ge {k m : ℕ} (i : Fin (k + 1)) (φ : (Δ[k] : SSet.{0}) _⦋m + 1⦌)
    {r : Fin (m + 2)} (hr : ¬ r.castSucc < hornCutoff i φ) :
    (Δ[k] : SSet.{0}).δ r.succ (hornConeSimplex i φ) = hornConeSimplex i ((Δ[k] : SSet.{0}).δ r φ) := by
  have hc := hornCutoff_δ_of_ge i φ hr
  have hrc : (hornCutoff i φ).1 ≤ r.1 := not_lt.mp hr
  apply SSet.stdSimplex.ext; intro j
  change hornConeSimplex i φ (r.succ.succAbove j) = hornConeSimplex i (Δ[k].δ r φ) j
  simp only [hornConeSimplex, SSet.stdSimplex.objMk_apply, OrderHom.coe_mk]
  have hva : (r.succ.succAbove j : ℕ) = if j.1 < r.1 + 1 then j.1 else j.1 + 1 :=
    val_succAbove r.succ j
  by_cases hj1 : j < hornCutoff i (Δ[k].δ r φ)
  · have hj1' : j.1 < (hornCutoff i (Δ[k].δ r φ)).1 := hj1
    have h1 : r.succ.succAbove j < hornCutoff i φ := by
      change (r.succ.succAbove j : ℕ) < _; rw [hva]; split_ifs <;> omega
    rw [dif_pos h1, dif_pos hj1]
    change φ ⟨(r.succ.succAbove j).1, _⟩ = φ (r.succAbove ⟨j.1, _⟩)
    congr 1; apply Fin.ext; change (r.succ.succAbove j : ℕ) = (r.succAbove ⟨j.1, _⟩ : ℕ)
    rw [hva, val_succAbove]; dsimp only; split_ifs <;> omega
  · by_cases hj2 : j = hornCutoff i (Δ[k].δ r φ)
    · have h2 : r.succ.succAbove j = hornCutoff i φ := by
        apply Fin.ext; rw [hva]; subst hj2; split_ifs <;> omega
      rw [dif_neg (by rw [h2]; exact lt_irrefl _), dif_pos h2, dif_neg hj1, dif_pos hj2]
    · have hjgt : (hornCutoff i (Δ[k].δ r φ)).1 < j.1 :=
        lt_of_le_of_ne (not_lt.mp hj1) (fun heq => hj2 (Fin.ext heq.symm))
      have hgt : hornCutoff i φ < r.succ.succAbove j := by
        change _ < (r.succ.succAbove j : ℕ); rw [hva]; split_ifs <;> omega
      rw [dif_neg (not_lt.mpr hgt.le), dif_neg (ne_of_gt hgt), dif_neg hj1, dif_neg hj2]
      change φ ⟨(r.succ.succAbove j).1 - 1, _⟩ = φ (r.succAbove ⟨j.1 - 1, _⟩)
      congr 1; apply Fin.ext; change (r.succ.succAbove j : ℕ) - 1 = (r.succAbove ⟨j.1 - 1, _⟩ : ℕ)
      rw [hva, val_succAbove]; dsimp only; split_ifs <;> omega

lemma hornConeSimplex_mem_horn {k m : ℕ} (i : Fin (k + 1)) {φ : (Δ[k] : SSet.{0}) _⦋m⦌}
    (hφ : φ ∈ (Λ[k, i] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋m⦌)) :
    hornConeSimplex i φ ∈ (Λ[k, i] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋m + 1⦌) := by
  rw [SSet.mem_horn_iff_notMem_range] at hφ ⊢; rcases hφ with ⟨j, hji, hj⟩
  refine ⟨j, hji, fun ⟨a, ha⟩ => ?_⟩
  simp only [hornConeSimplex, SSet.stdSimplex.objMk_apply, OrderHom.coe_mk] at ha
  split_ifs at ha
  · exact hj ⟨_, ha⟩
  · exact hji ha.symm
  · exact hj ⟨_, ha⟩

/-- Cochain contracting homotopy `h_i : C^{m+1}(Δ[k]; G) →+ C^m(Δ[k]; G)` dual to `hornConeSimplex`. -/
def hornCone (k : ℕ) (i : Fin (k + 1)) (m : ℕ) : Cochain G Δ[k] (m + 1) →+ Cochain G Δ[k] m where
  toFun α φ := (-1 : ℤ) ^ (hornCutoff i φ).val • α (hornConeSimplex i φ)
  map_zero' := by funext φ; simp
  map_add' _ _ := by funext φ; simp [zsmul_add]

/-- Contracting homotopy identity `d (h_i α) + h_i (d α) = α` in degree `m + 1`. -/
theorem hornCone_homotopy (k : ℕ) (i : Fin (k + 1)) (m : ℕ) (α : Cochain G Δ[k] (m + 1)) :
    coboundary G Δ[k] m (hornCone G k i m α) +
      hornCone G k i (m + 1) (coboundary G Δ[k] (m + 1) α) = α := by
  funext φ
  simp only [Pi.add_apply, coboundary_apply, hornCone, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finset.smul_sum, smul_smul, ← pow_add]
  let c := hornCutoff i φ
  have hsplit := Fin.sum_univ_succAbove (fun j : Fin (m + 3) =>
    (-1 : ℤ) ^ (c.val + j.val) • α (Δ[k].δ j (hornConeSimplex i φ))) c
  change (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r.val + (hornCutoff i (Δ[k].δ r φ)).val) •
      α (hornConeSimplex i (Δ[k].δ r φ))) +
    (∑ j : Fin (m + 3), (-1 : ℤ) ^ (c.val + j.val) • α (Δ[k].δ j (hornConeSimplex i φ))) = α φ
  rw [hsplit, hornConeSimplex_δ_cutoff i φ]
  have hself : (-1 : ℤ) ^ (c.val + c.val) • α φ = α φ := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
  rw [hself]
  have hcancel : (∑ r : Fin (m + 2),
      (-1 : ℤ) ^ (r.val + (hornCutoff i (Δ[k].δ r φ)).val) • α (hornConeSimplex i (Δ[k].δ r φ))) +
    (∑ r : Fin (m + 2),
      (-1 : ℤ) ^ (c.val + (c.succAbove r).val) • α (Δ[k].δ (c.succAbove r) (hornConeSimplex i φ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r.castSucc < c
    · rw [Fin.succAbove_of_castSucc_lt _ _ hr, hornConeSimplex_δ_of_lt i φ hr]
      have hc := hornCutoff_δ_of_lt i φ hr
      rw [show c.val + r.castSucc.val = (r.val + (hornCutoff i (Δ[k].δ r φ)).val) + 1 by
        change c.val + r.val = _; omega, add_comm]
      exact neg_one_zsmul_add_succ G _ _
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr), hornConeSimplex_δ_of_ge i φ hr]
      have hc := hornCutoff_δ_of_ge i φ hr
      rw [show c.val + r.succ.val = (r.val + (hornCutoff i (Δ[k].δ r φ)).val) + 1 by
        change c.val + (r.val + 1) = _; omega, add_comm]
      exact neg_one_zsmul_add_succ G _ _
  rw [add_left_comm, hcancel, add_zero]

/-- Every `n`-cocycle on a horn `Λ[k + 1, i]` extends to an `n`-cocycle on `Δ[k + 1]`. -/
theorem exists_cocycle_extension_horn (k n : ℕ) (i : Fin (k + 2))
    (α : Cocycles G (Λ[k + 1, i] : SSet.{0}) n) :
    ∃ α' : Cocycles G Δ[k + 1] n, cochainMap G Λ[k + 1, i].ι n α'.1 = α.1 := by
  classical
  let α₀ : Cochain G Δ[k + 1] n := fun φ =>
    if h : φ ∈ (Λ[k + 1, i] : Δ[k + 1].Subcomplex).obj (op ⦋n⦌) then α.1 ⟨φ, h⟩ else 0
  have hα₀_res : cochainMap G Λ[k + 1, i].ι n α₀ = α.1 := by
    funext ⟨φ, hφ⟩; change α₀ φ = α.1 ⟨φ, hφ⟩; exact dif_pos hφ
  have hd_horn : ∀ φ ∈ (Λ[k + 1, i] : Δ[k + 1].Subcomplex).obj (op ⦋n + 1⦌),
      coboundary G Δ[k + 1] n α₀ φ = 0 := fun φ hφ => by
    have h1 := congrFun (cochainMap_coboundary G Λ[k + 1, i].ι n α₀) ⟨φ, hφ⟩
    rw [hα₀_res, show coboundary G _ n α.1 = 0 from α.2] at h1; exact h1
  let β : Cochain G Δ[k + 1] n := hornCone G (k + 1) i n (coboundary G Δ[k + 1] n α₀)
  have hβ_horn : cochainMap G Λ[k + 1, i].ι n β = 0 := by
    funext ⟨φ, hφ⟩
    change (-1 : ℤ) ^ (hornCutoff i φ).val •
      coboundary G Δ[k + 1] n α₀ (hornConeSimplex i φ) = 0
    rw [hd_horn _ (hornConeSimplex_mem_horn i hφ), smul_zero]
  have hdβ : coboundary G Δ[k + 1] n β = coboundary G Δ[k + 1] n α₀ := by
    have h := hornCone_homotopy G (k + 1) i n (coboundary G Δ[k + 1] n α₀)
    rw [coboundary_coboundary, map_zero, add_zero] at h; exact h
  refine ⟨⟨α₀ - β, ?_⟩, ?_⟩
  · change coboundary G Δ[k + 1] n (α₀ - β) = 0; rw [map_sub, hdβ, sub_self]
  · rw [map_sub, hα₀_res, hβ_horn, sub_zero]

/-- **Kan complex theorem:** for every abelian group `G` and `n : ℕ`, `simplicialEM G n` is a
Kan complex. -/
instance simplicialEM_kanComplex (n : ℕ) : SSet.KanComplex (simplicialEM G n) := by
  rw [SSet.KanComplex.iff]
  intro k i f hf
  let α := simplicialEMHomEquivCocycles G (Λ[k + 1, i] : SSet.{0}) n hf.desc
  obtain ⟨α', hα'⟩ := exists_cocycle_extension_horn G k n i α
  let φ := (simplicialEMHomEquivCocycles G Δ[k + 1] n).symm α'
  have hlift : Λ[k + 1, i].ι ≫ φ = hf.desc := by
    apply (simplicialEMHomEquivCocycles G (Λ[k + 1, i] : SSet.{0}) n).injective
    apply Subtype.ext; rw [simplicialEMHomEquivCocycles_natural]; simpa [φ] using hα'
  refine ⟨φ, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hlift, hf.ι_desc j hj]

end HornConeAndKan

end SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
