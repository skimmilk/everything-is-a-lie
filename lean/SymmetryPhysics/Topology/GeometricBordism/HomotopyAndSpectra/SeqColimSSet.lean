/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ReducedSSetCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanHomotopyGroups

/-!
# Sequential Directed Colimits of Simplicial Sets and Kan Complexes

Constructs sequential directed colimits `seqColimSSet τ` in `SSet.{0}` along morphisms
`τ : ∀ k, Y k ⟶ Y (k + 1)` and proves their core homotopy-theoretic properties:

1. **Universal property and monomorphisms (`iterTrans`, `seqColimSSet`, `seqColimIncl`,
   `seqColimDesc`, `seqColimMap`, `seqColimIncl_injective`).**
2. **Kan complex preservation (`seqColimSSet_kanComplex`):** every horn `Λ[n + 1, i] ⟶ seqColimSSet τ`
   factors through a finite stage, so a sequential colimit of Kan complexes is a Kan complex.
3. **Homotopy-group finite-stage lifting (`seqColimSSet_pi_lift`, `seqColimSSet_pi_eq_of_eq`):**
   every element of `π_m(seqColimSSet τ)` lifts to a finite stage, and two classes that agree in the
   colimit already agree at some finite stage.
4. **Mod-2 cohomology vanishing (`seqColimSSet_reducedCohomology_zero_of_stages`):** when every
   transition `τ k` is levelwise injective, any reduced mod-2 cohomology class on `seqColimSSet τ`
   that vanishes on every finite stage `Y k` is zero (via `Finsupp` finite support and vector-space
   extension over `𝔽₂`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialOrderFaces SimplicialEM KanLoop KanHomotopy ReducedSSetCohomology
open scoped SSet.modelCategoryQuillen BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SeqColimSSet

/-! ### 1. Sequential Colimit `seqColimSSet` and Universal Property -/

section Core

variable {Y Z : ℕ → SSet.{0}}

/-- Iterated transition morphism `Y m ⟶ Y n` for `m ≤ n`. -/
def iterTrans (τ : ∀ k, Y k ⟶ Y (k + 1)) {m n : ℕ} (h : m ≤ n) : Y m ⟶ Y n :=
  match n, h with
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ 𝟙 (Y m)
  | n + 1, h =>
      if hmn : m ≤ n then iterTrans τ hmn ≫ τ n
      else (le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))) ▸ 𝟙 (Y m)

lemma iterTrans_refl (τ : ∀ k, Y k ⟶ Y (k + 1)) (m : ℕ) : iterTrans τ (le_refl m) = 𝟙 (Y m) := by
  cases m with
  | zero => rfl
  | succ m => unfold iterTrans; rw [dif_neg (Nat.not_succ_le_self m)]

lemma iterTrans_succ (τ : ∀ k, Y k ⟶ Y (k + 1)) {m n : ℕ} (h : m ≤ n) :
    iterTrans τ (Nat.le_succ_of_le h) = iterTrans τ h ≫ τ n := by
  conv_lhs => unfold iterTrans
  rw [dif_pos h]

lemma iterTrans_trans (τ : ∀ k, Y k ⟶ Y (k + 1)) {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) :
    iterTrans τ h1 ≫ iterTrans τ h2 = iterTrans τ (le_trans h1 h2) := by
  refine Nat.le_induction (by rw [iterTrans_refl, Category.comp_id]) (fun r hr ih => ?_) k h2
  rw [iterTrans_succ τ hr, ← Category.assoc, ih, ← iterTrans_succ τ (le_trans h1 hr)]

lemma iterTrans_natural (τY : ∀ k, Y k ⟶ Y (k + 1)) (τZ : ∀ k, Z k ⟶ Z (k + 1))
    (g : ∀ k, Y k ⟶ Z k) (hg : ∀ k, τY k ≫ g (k + 1) = g k ≫ τZ k) {m n : ℕ} (h : m ≤ n) :
    iterTrans τY h ≫ g n = g m ≫ iterTrans τZ h := by
  refine Nat.le_induction (by simp [iterTrans_refl]) (fun r hr ih => ?_) n h
  rw [iterTrans_succ τY hr, iterTrans_succ τZ hr, Category.assoc, hg r, ← Category.assoc, ih, Category.assoc]

lemma iterTrans_injective (τ : ∀ k, Y k ⟶ Y (k + 1)) (hτ : ∀ k q, Function.Injective ((τ k).app q))
    {m n : ℕ} (h : m ≤ n) (q : SimplexCategoryᵒᵖ) : Function.Injective ((iterTrans τ h).app q) := by
  refine Nat.le_induction (by rw [iterTrans_refl]; exact Function.injective_id) (fun r hr ih => ?_) n h
  rw [iterTrans_succ τ hr]; exact (hτ r q).comp ih

lemma iterTrans_base (τ : ∀ k, Y k ⟶ Y (k + 1)) (y₀ : ∀ k, (Y k) _⦋0⦌)
    (hy₀ : ∀ k, (τ k).app (op ⦋0⦌) (y₀ k) = y₀ (k + 1)) {m n : ℕ} (h : m ≤ n) :
    (iterTrans τ h).app (op ⦋0⦌) (y₀ m) = y₀ n := by
  refine Nat.le_induction (by rw [iterTrans_refl]; rfl) (fun r hr ih => ?_) n h
  rw [iterTrans_succ τ hr]; exact (congrArg ((τ r).app (op ⦋0⦌)) ih).trans (hy₀ r)

/-- Setoid identifying simplices that become equal at a common finite stage. -/
def seqColimSetoid (τ : ∀ k, Y k ⟶ Y (k + 1)) (q : SimplexCategoryᵒᵖ) :
    Setoid (Σ k : ℕ, (Y k).obj q) where
  r p₁ p₂ := ∃ (k : ℕ) (h1 : p₁.1 ≤ k) (h2 : p₂.1 ≤ k),
    (iterTrans τ h1).app q p₁.2 = (iterTrans τ h2).app q p₂.2
  iseqv :=
    ⟨fun ⟨k, _⟩ => ⟨k, le_refl k, le_refl k, rfl⟩,
     fun ⟨k, h1, h2, e⟩ => ⟨k, h2, h1, e.symm⟩,
     fun ⟨k₁, h1, h2, e1⟩ ⟨k₂, h3, h4, e2⟩ =>
       ⟨max k₁ k₂, le_trans h1 (le_max_left _ _), le_trans h4 (le_max_right _ _), by
         have hL := congrArg ((iterTrans τ (le_max_left k₁ k₂)).app q) e1
         have hR := congrArg ((iterTrans τ (le_max_right k₁ k₂)).app q) e2
         simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans] at hL hR
         exact hL.trans hR⟩⟩

/-- Sequential directed colimit `colim_k Y k` in `SSet.{0}`. -/
def seqColimSSet (τ : ∀ k, Y k ⟶ Y (k + 1)) : SSet.{0} where
  obj q := Quotient (seqColimSetoid τ q)
  map {p q} φ := TypeCat.ofHom <| Quotient.lift (fun a => Quotient.mk (seqColimSetoid τ q) ⟨a.1, (Y a.1).map φ a.2⟩)
    fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ⟨k, h1, h2, e⟩ => Quotient.sound ⟨k, h1, h2, by
      have hn1 := ConcreteCategory.congr_hom ((iterTrans τ h1).naturality φ) x₁
      have hn2 := ConcreteCategory.congr_hom ((iterTrans τ h2).naturality φ) x₂
      exact hn1.trans ((congrArg ((Y k).map φ) e).trans hn2.symm)⟩
  map_id q := by
    ext u; refine Quotient.inductionOn u fun ⟨k, x⟩ => ?_
    change Quotient.mk (seqColimSetoid τ q) ⟨k, (Y k).map (𝟙 q) x⟩ = Quotient.mk (seqColimSetoid τ q) ⟨k, x⟩
    rw [(Y k).map_id]; rfl
  map_comp φ ψ := by
    ext u; refine Quotient.inductionOn u fun ⟨k, x⟩ => ?_
    change Quotient.mk (seqColimSetoid τ _) ⟨k, (Y k).map (φ ≫ ψ) x⟩ =
      Quotient.mk (seqColimSetoid τ _) ⟨k, (Y k).map ψ ((Y k).map φ x)⟩
    rw [(Y k).map_comp]; rfl

/-- Stage inclusion `Y k ⟶ seqColimSSet τ`. -/
def seqColimIncl (τ : ∀ k, Y k ⟶ Y (k + 1)) (k : ℕ) : Y k ⟶ seqColimSSet τ where
  app q := TypeCat.ofHom fun x => Quotient.mk (seqColimSetoid τ q) ⟨k, x⟩
  naturality _ _ _ := rfl

lemma seqColimIncl_step (τ : ∀ k, Y k ⟶ Y (k + 1)) (k : ℕ) :
    τ k ≫ seqColimIncl τ (k + 1) = seqColimIncl τ k := by
  ext q x; refine Quotient.sound ⟨k + 1, le_refl _, Nat.le_succ k, ?_⟩
  rw [iterTrans_refl, iterTrans_succ τ (le_refl k), iterTrans_refl]; rfl

lemma seqColimIncl_iterTrans (τ : ∀ k, Y k ⟶ Y (k + 1)) {m n : ℕ} (h : m ≤ n) :
    iterTrans τ h ≫ seqColimIncl τ n = seqColimIncl τ m := by
  refine Nat.le_induction (by rw [iterTrans_refl, Category.id_comp]) (fun r hr ih => ?_) n h
  rw [iterTrans_succ τ hr, Category.assoc, seqColimIncl_step, ih]

lemma seqColimIncl_base (τ : ∀ k, Y k ⟶ Y (k + 1)) (y₀ : ∀ k, (Y k) _⦋0⦌)
    (hy₀ : ∀ k, (τ k).app (op ⦋0⦌) (y₀ k) = y₀ (k + 1)) (k : ℕ) :
    (seqColimIncl τ k).app (op ⦋0⦌) (y₀ k) = (seqColimIncl τ 0).app (op ⦋0⦌) (y₀ 0) :=
  (congrArg ((seqColimIncl τ k).app (op ⦋0⦌)) (iterTrans_base τ y₀ hy₀ (Nat.zero_le k)).symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_iterTrans τ (Nat.zero_le k)) (op ⦋0⦌)) (y₀ 0))

lemma seqColimIncl_eq_iff (τ : ∀ k, Y k ⟶ Y (k + 1)) {q : SimplexCategoryᵒᵖ} {m n : ℕ}
    {x : (Y m).obj q} {y : (Y n).obj q} :
    (seqColimIncl τ m).app q x = (seqColimIncl τ n).app q y ↔
      ∃ (k : ℕ) (h1 : m ≤ k) (h2 : n ≤ k), (iterTrans τ h1).app q x = (iterTrans τ h2).app q y :=
  Quotient.eq (r := seqColimSetoid τ q)

lemma seqColimIncl_injective (τ : ∀ k, Y k ⟶ Y (k + 1))
    (hτ : ∀ k q, Function.Injective ((τ k).app q)) (k : ℕ) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((seqColimIncl τ k).app q) := fun x y h => by
  obtain ⟨m, h1, _, e⟩ := (seqColimIncl_eq_iff τ).mp h; exact iterTrans_injective τ hτ h1 q e

/-- Universal cocone map out of `seqColimSSet τ`. -/
def seqColimDesc (τ : ∀ k, Y k ⟶ Y (k + 1)) {W : SSet.{0}} (f : ∀ k, Y k ⟶ W)
    (hf : ∀ k, τ k ≫ f (k + 1) = f k) : seqColimSSet τ ⟶ W where
  app q := TypeCat.ofHom <| Quotient.lift (fun a => (f a.1).app q a.2) fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ⟨k, h1, h2, e⟩ => by
    have hiter : ∀ {m n : ℕ} (h : m ≤ n), iterTrans τ h ≫ f n = f m := fun {m n} h =>
      Nat.le_induction (by rw [iterTrans_refl, Category.id_comp])
        (fun r hr ih => by rw [iterTrans_succ τ hr, Category.assoc, hf r, ih]) n h
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app (hiter h1) q) x₁
    have hR := ConcreteCategory.congr_hom (NatTrans.congr_app (hiter h2) q) x₂
    exact hL.symm.trans ((congrArg ((f k).app q) e).trans hR)
  naturality _ _ φ := by
    ext u; refine Quotient.inductionOn u fun ⟨k, x⟩ => ConcreteCategory.congr_hom ((f k).naturality φ) x

lemma seqColimIncl_desc (τ : ∀ k, Y k ⟶ Y (k + 1)) {W : SSet.{0}} (f : ∀ k, Y k ⟶ W)
    (hf : ∀ k, τ k ≫ f (k + 1) = f k) (k : ℕ) : seqColimIncl τ k ≫ seqColimDesc τ f hf = f k := rfl

/-- Functorial map between sequential colimits of simplicial sets. -/
def seqColimMap (τY : ∀ k, Y k ⟶ Y (k + 1)) (τZ : ∀ k, Z k ⟶ Z (k + 1))
    (g : ∀ k, Y k ⟶ Z k) (hg : ∀ k, τY k ≫ g (k + 1) = g k ≫ τZ k) :
    seqColimSSet τY ⟶ seqColimSSet τZ :=
  seqColimDesc τY (fun k => g k ≫ seqColimIncl τZ k) fun k => by
    rw [← Category.assoc, hg k, Category.assoc, seqColimIncl_step]

private lemma fin_sup_le {α : Type*} [Fintype α] (f : α → ℕ) (a : α) :
    f a ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ a)

end Core

/-! ### 2. Kan Complex Preservation and Finite-Stage Homotopy Lifting -/

section KanAndHomotopy

variable {Y : ℕ → SSet.{0}}

/-- Any sequential colimit of Kan complexes in `SSet.{0}` is a Kan complex. -/
instance seqColimSSet_kanComplex (τ : ∀ k, Y k ⟶ Y (k + 1)) [∀ k, SSet.KanComplex (Y k)] :
    SSet.KanComplex (seqColimSSet τ) := by
  rw [SSet.KanComplex.iff]; intro n i u hu
  let j₀ : Fin (n + 2) := if (0 : Fin (n + 2)) = i then 1 else 0
  have hj₀ : j₀ ≠ i := by
    dsimp only [j₀]; split_ifs with h0
    · exact fun h => Fin.zero_ne_one (h0.trans h.symm)
    · exact h0
  let rep : ∀ j : Fin (n + 2), Σ k : ℕ, (Y k) _⦋n⦌ := fun j =>
    if hj : j ≠ i then Classical.choose (Quotient.exists_rep (SSet.yonedaEquiv (u j hj)))
    else Classical.choose (Quotient.exists_rep (SSet.yonedaEquiv (u j₀ hj₀)))
  let K₀ : ℕ := Finset.univ.sup fun j => (rep j).1
  let face₀ : ∀ j : Fin (n + 2), (Y K₀) _⦋n⦌ := fun j =>
    (iterTrans τ (fin_sup_le (fun j => (rep j).1) j)).app (op ⦋n⦌) (rep j).2
  have hface₀ : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      (seqColimIncl τ K₀).app (op ⦋n⦌) (face₀ j) = SSet.yonedaEquiv (u j hj) := fun j hj => by
    change (iterTrans τ _ ≫ seqColimIncl τ K₀).app (op ⦋n⦌) (rep j).2 = _
    rw [seqColimIncl_iterTrans]
    have hrep : (rep j) = Classical.choose (Quotient.exists_rep (SSet.yonedaEquiv (u j hj))) := dif_pos hj
    change Quotient.mk (seqColimSetoid τ (op ⦋n⦌)) (rep j) = SSet.yonedaEquiv (u j hj)
    rw [hrep]
    exact Classical.choose_spec (Quotient.exists_rep (SSet.yonedaEquiv (u j hj)))
  cases n with
  | zero =>
    have hcomp : SSet.horn.IsCompatible (X := Y K₀) (i := i) (fun j _ => SSet.yonedaEquiv.symm (face₀ j)) := trivial
    obtain ⟨φ, hφ⟩ := hcomp.exists_lift_of_kanComplex
    refine ⟨φ ≫ seqColimIncl τ K₀, fun j hj => SSet.yonedaEquiv.injective ?_⟩
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hφ j hj, Equiv.apply_symm_apply]; exact hface₀ j hj
  | succ n' =>
    have hpair : ∀ p : Fin (n' + 3) × Fin (n' + 3), ∃ k : ℕ, ∃ h : K₀ ≤ k,
        ∀ (hj₁ : p.1 ≠ i) (hj₂ : p.2 ≠ i) (hlt : p.1 < p.2),
          (Y k).δ (p.2.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le p.1) hlt))) ((iterTrans τ h).app (op ⦋n' + 1⦌) (face₀ p.1)) =
          (Y k).δ (p.1.castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last p.2)))) ((iterTrans τ h).app (op ⦋n' + 1⦌) (face₀ p.2)) := by
      rintro ⟨j₁, j₂⟩
      by_cases hcond : j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ < j₂
      · rcases hcond with ⟨hj₁, hj₂, hlt⟩
        let jp := j₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hlt))
        let jc := j₁.castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j₂)))
        have heq_colim : (seqColimSSet τ).δ jp ((seqColimIncl τ K₀).app (op ⦋n' + 1⦌) (face₀ j₁)) =
            (seqColimSSet τ).δ jc ((seqColimIncl τ K₀).app (op ⦋n' + 1⦌) (face₀ j₂)) := by
          rw [hface₀ j₁ hj₁, hface₀ j₂ hj₂, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
          exact congrArg SSet.yonedaEquiv (hu j₁ j₂ hj₁ hj₂ hlt)
        have hn1 := ConcreteCategory.congr_hom ((seqColimIncl τ K₀).naturality (SimplexCategory.δ jp).op) (face₀ j₁)
        have hn2 := ConcreteCategory.congr_hom ((seqColimIncl τ K₀).naturality (SimplexCategory.δ jc).op) (face₀ j₂)
        obtain ⟨k, h1, _, e⟩ := (seqColimIncl_eq_iff τ).mp (hn1.trans (heq_colim.trans hn2.symm))
        refine ⟨k, h1, fun _ _ _ => ?_⟩
        have ha := ConcreteCategory.congr_hom ((iterTrans τ h1).naturality (SimplexCategory.δ jp).op) (face₀ j₁)
        have hb := ConcreteCategory.congr_hom ((iterTrans τ h1).naturality (SimplexCategory.δ jc).op) (face₀ j₂)
        exact ha.symm.trans (e.trans hb)
      · exact ⟨K₀, le_refl _, fun hj₁ hj₂ hlt => absurd ⟨hj₁, hj₂, hlt⟩ hcond⟩
    let M : ℕ := max K₀ (Finset.univ.sup fun p => Classical.choose (hpair p))
    have hK₀M : K₀ ≤ M := le_max_left _ _
    let faceM : ∀ j : Fin (n' + 3), (Y M) _⦋n' + 1⦌ := fun j => (iterTrans τ hK₀M).app (op ⦋n' + 1⦌) (face₀ j)
    have hcomp : SSet.horn.IsCompatible (X := Y M) (i := i) (fun j _ => SSet.yonedaEquiv.symm (faceM j)) := by
      intro j₁ j₂ hj₁ hj₂ hlt
      let jp := j₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hlt))
      let jc := j₁.castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j₂)))
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      let k := Classical.choose (hpair (j₁, j₂))
      obtain ⟨hk, heq⟩ := Classical.choose_spec (hpair (j₁, j₂))
      have hkM : k ≤ M := le_trans (fin_sup_le (fun p => Classical.choose (hpair p)) (j₁, j₂)) (le_max_right _ _)
      have h1 := congrArg ((iterTrans τ hkM).app (op ⦋n'⦌)) (heq hj₁ hj₂ hlt)
      have hn1 := ConcreteCategory.congr_hom ((iterTrans τ hkM).naturality (SimplexCategory.δ jp).op)
        ((iterTrans τ hk).app (op ⦋n' + 1⦌) (face₀ j₁))
      have hn2 := ConcreteCategory.congr_hom ((iterTrans τ hkM).naturality (SimplexCategory.δ jc).op)
        ((iterTrans τ hk).app (op ⦋n' + 1⦌) (face₀ j₂))
      have hL1 : (Y M).δ jp (faceM j₁) = (Y M).δ jp ((iterTrans τ hkM).app _ ((iterTrans τ hk).app _ (face₀ j₁))) := by
        congr 1; simp only [faceM, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans]
      have hR1 : (Y M).δ jc (faceM j₂) = (Y M).δ jc ((iterTrans τ hkM).app _ ((iterTrans τ hk).app _ (face₀ j₂))) := by
        congr 1; simp only [faceM, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans]
      rw [hL1, hR1]; exact hn1.symm.trans (h1.trans hn2)
    obtain ⟨φ, hφ⟩ := hcomp.exists_lift_of_kanComplex
    refine ⟨φ ≫ seqColimIncl τ M, fun j hj => SSet.yonedaEquiv.injective ?_⟩
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hφ j hj, Equiv.apply_symm_apply]
    change (iterTrans τ hK₀M ≫ seqColimIncl τ M).app (op ⦋n' + 1⦌) (face₀ j) = _
    rw [seqColimIncl_iterTrans]; exact hface₀ j hj

/-- Every element of `π_m(seqColimSSet τ)` lifts to a finite stage `Y k`. -/
theorem seqColimSSet_pi_lift (τ : ∀ k, Y k ⟶ Y (k + 1)) [∀ k, SSet.KanComplex (Y k)]
    (y₀ : ∀ k, (Y k) _⦋0⦌) (hy₀ : ∀ k, (τ k).app (op ⦋0⦌) (y₀ k) = y₀ (k + 1))
    (m : ℕ) (a : kanPi (seqColimSSet τ) ((seqColimIncl τ 0).app (op ⦋0⦌) (y₀ 0)) m) :
    ∃ (k : ℕ) (b : kanPi (Y k) (y₀ k) m),
      kanPiMap (seqColimIncl τ k) (seqColimIncl_base τ y₀ hy₀ k) m b = a := by
  refine Quot.inductionOn a fun s => ?_
  obtain ⟨⟨k₀, σ₀⟩, hσ₀⟩ := Quotient.exists_rep (SSet.yonedaEquiv s.map)
  cases m with
  | zero =>
    refine ⟨k₀, kanPiMk ⟨SSet.yonedaEquiv.symm σ₀, by ext⟩, congrArg kanPiMk ?_⟩
    apply SSet.RelativeMorphism.ext; apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ₀ ≫ seqColimIncl τ k₀) = SSet.yonedaEquiv s.map
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hσ₀
  | succ m' =>
    have hface : ∀ j : Fin (m' + 2), ∃ k : ℕ, ∃ h : k₀ ≤ k,
        (Y k).δ j ((iterTrans τ h).app (op ⦋m' + 1⦌) σ₀) = constSimplex (Y k) (y₀ k) ⦋m'⦌ := fun j => by
      have heq : (seqColimIncl τ k₀).app (op ⦋m'⦌) ((Y k₀).δ j σ₀) =
          (seqColimIncl τ k₀).app (op ⦋m'⦌) (constSimplex (Y k₀) (y₀ k₀) ⦋m'⦌) := by
        have h1 : (seqColimIncl τ k₀).app (op ⦋m'⦌) ((Y k₀).δ j σ₀) =
            (seqColimSSet τ).δ j ((seqColimIncl τ k₀).app (op ⦋m' + 1⦌) σ₀) :=
          ConcreteCategory.congr_hom ((seqColimIncl τ k₀).naturality (SimplexCategory.δ j).op) σ₀
        have h2 := congrArg SSet.yonedaEquiv (SSet.PtSimplex.δ_map s j)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← hσ₀, yonedaEquiv_const] at h2
        have h3 : (seqColimIncl τ k₀).app (op ⦋m'⦌) (constSimplex (Y k₀) (y₀ k₀) ⦋m'⦌) =
            constSimplex (seqColimSSet τ) ((seqColimIncl τ 0).app (op ⦋0⦌) (y₀ 0)) ⦋m'⦌ := by
          rw [← seqColimIncl_base τ y₀ hy₀ k₀]
          exact ConcreteCategory.congr_hom ((seqColimIncl τ k₀).naturality (toZero ⦋m'⦌).op) (y₀ k₀)
        exact h1.trans (h2.trans h3.symm)
      obtain ⟨k, h1, h2, e⟩ := (seqColimIncl_eq_iff τ).mp heq
      refine ⟨k, h1, ?_⟩
      have hn1 := ConcreteCategory.congr_hom ((iterTrans τ h1).naturality (SimplexCategory.δ j).op) σ₀
      have hn2 := ConcreteCategory.congr_hom ((iterTrans τ h2).naturality (toZero ⦋m'⦌).op) (y₀ k₀)
      exact hn1.symm.trans (e.trans (hn2.trans (congrArg _ (iterTrans_base τ y₀ hy₀ h2))))
    let M := max k₀ (Finset.univ.sup fun j => Classical.choose (hface j))
    let σM := (iterTrans τ (le_max_left _ _ : k₀ ≤ M)).app (op ⦋m' + 1⦌) σ₀
    have hσM : ∀ j : Fin (m' + 2), (Y M).δ j σM = constSimplex (Y M) (y₀ M) ⦋m'⦌ := fun j => by
      let k := Classical.choose (hface j)
      obtain ⟨hk, heq⟩ := Classical.choose_spec (hface j)
      have hkM : k ≤ M := le_trans (fin_sup_le (fun j => Classical.choose (hface j)) j) (le_max_right _ _)
      have hn := ConcreteCategory.congr_hom ((iterTrans τ hkM).naturality (SimplexCategory.δ j).op)
        ((iterTrans τ hk).app (op ⦋m' + 1⦌) σ₀)
      have hc := ConcreteCategory.congr_hom ((iterTrans τ hkM).naturality (toZero ⦋m'⦌).op) (y₀ k)
      have h1 := congrArg ((iterTrans τ hkM).app (op ⦋m'⦌)) heq
      have hL : (Y M).δ j σM = (Y M).δ j ((iterTrans τ hkM).app (op ⦋m' + 1⦌) ((iterTrans τ hk).app (op ⦋m' + 1⦌) σ₀)) := by
        congr 1; simp only [σM, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans]
      rw [hL]
      exact hn.symm.trans (h1.trans (hc.trans (congrArg _ (iterTrans_base τ y₀ hy₀ hkM))))
    let sM : (Y M).PtSimplex (m' + 1) (y₀ M) :=
      { map := SSet.yonedaEquiv.symm σM
        comm := SSet.boundary.hom_ext fun j => by
          have hconst : SSet.boundary.ι j ≫
              SSet.const (⟨y₀ M, SSet.Subcomplex.mem_ofSimplex_obj (y₀ M)⟩ : (SSet.Subcomplex.ofSimplex (y₀ M) : SSet.{0}) _⦋0⦌) ≫
              (SSet.Subcomplex.ofSimplex (y₀ M)).ι = SSet.const (y₀ M) := by ext q x; rfl
          rw [hconst, ← Category.assoc, SSet.boundary.ι_ι]
          exact SSet.yonedaEquiv.injective (by rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const]; exact hσM j) }
    refine ⟨M, kanPiMk sM, congrArg kanPiMk (SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_))⟩
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm σM ≫ seqColimIncl τ M) = SSet.yonedaEquiv s.map
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (iterTrans τ _ ≫ seqColimIncl τ M).app (op ⦋m' + 1⦌) σ₀ = SSet.yonedaEquiv s.map
    rw [seqColimIncl_iterTrans]; exact hσ₀

/-- Two classes at stage `k` that agree in `π_m(seqColimSSet τ)` already agree at some finite `M ≥ k`. -/
theorem seqColimSSet_pi_eq_of_eq (τ : ∀ k, Y k ⟶ Y (k + 1)) [∀ k, SSet.KanComplex (Y k)]
    (y₀ : ∀ k, (Y k) _⦋0⦌) (hy₀ : ∀ k, (τ k).app (op ⦋0⦌) (y₀ k) = y₀ (k + 1))
    (m k : ℕ) (a b : kanPi (Y k) (y₀ k) m)
    (heq : kanPiMap (seqColimIncl τ k) (seqColimIncl_base τ y₀ hy₀ k) m a =
      kanPiMap (seqColimIncl τ k) (seqColimIncl_base τ y₀ hy₀ k) m b) :
    ∃ (M : ℕ) (h : k ≤ M),
      kanPiMap (iterTrans τ h) (iterTrans_base τ y₀ hy₀ h) m a =
      kanPiMap (iterTrans τ h) (iterTrans_base τ y₀ hy₀ h) m b := by
  revert heq; refine Quot.inductionOn a fun s₁ => Quot.inductionOn b fun s₂ heq => ?_
  obtain ⟨R⟩ := kanPiMk_eq_iff.mp heq
  obtain ⟨⟨k₀, ρ₀⟩, hρ₀⟩ := Quotient.exists_rep (SSet.yonedaEquiv R.map)
  let K₁ := max k k₀
  let ρ₁ := (iterTrans τ (le_max_right k k₀ : k₀ ≤ K₁)).app (op ⦋m + 1⦌) ρ₀
  let t₁ := (iterTrans τ (le_max_left k k₀ : k ≤ K₁)).app (op ⦋m⦌) (SSet.yonedaEquiv s₁.map)
  let t₂ := (iterTrans τ (le_max_left k k₀ : k ≤ K₁)).app (op ⦋m⦌) (SSet.yonedaEquiv s₂.map)
  have hface : ∀ j : Fin (m + 2), ∃ n : ℕ, ∃ h : K₁ ≤ n,
      (Y n).δ j ((iterTrans τ h).app (op ⦋m + 1⦌) ρ₁) =
        if j = (Fin.last m).castSucc then (iterTrans τ h).app (op ⦋m⦌) t₁
        else if j = (Fin.last m).succ then (iterTrans τ h).app (op ⦋m⦌) t₂
        else constSimplex (Y n) (y₀ n) ⦋m⦌ := fun j => by
    have hL : (seqColimIncl τ K₁).app (op ⦋m⦌) ((Y K₁).δ j ρ₁) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ R.map) := by
      have hn : (seqColimIncl τ K₁).app (op ⦋m⦌) ((Y K₁).δ j ρ₁) =
          (seqColimSSet τ).δ j ((seqColimIncl τ K₁).app (op ⦋m + 1⦌) ρ₁) :=
        ConcreteCategory.congr_hom ((seqColimIncl τ K₁).naturality (SimplexCategory.δ j).op) ρ₁
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← hρ₀]
      refine hn.trans (congrArg ((seqColimSSet τ).δ j) ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_iterTrans τ (le_max_right k k₀)) _) ρ₀
    have htarget : (seqColimIncl τ K₁).app (op ⦋m⦌) ((Y K₁).δ j ρ₁) =
        (seqColimIncl τ K₁).app (op ⦋m⦌)
          (if j = (Fin.last m).castSucc then t₁ else if j = (Fin.last m).succ then t₂ else constSimplex (Y K₁) (y₀ K₁) ⦋m⦌) := by
      rw [hL]; split_ifs with h1 h2
      · subst h1; rw [R.δ_castSucc_map]
        change SSet.yonedaEquiv (s₁.map ≫ seqColimIncl τ k) = _
        rw [SSet.yonedaEquiv_comp]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_iterTrans τ (le_max_left k k₀)) _) _).symm
      · subst h2; rw [R.δ_succ_map]
        change SSet.yonedaEquiv (s₂.map ≫ seqColimIncl τ k) = _
        rw [SSet.yonedaEquiv_comp]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_iterTrans τ (le_max_left k k₀)) _) _).symm
      · have hlt : j < (Fin.last m).castSucc := by have := j.2; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h1 h2 ⊢; omega
        rw [R.δ_map_of_lt j hlt, yonedaEquiv_const, ← seqColimIncl_base τ y₀ hy₀ K₁]
        exact (ConcreteCategory.congr_hom ((seqColimIncl τ K₁).naturality (toZero ⦋m⦌).op) (y₀ K₁)).symm
    obtain ⟨n, h1, h2, e⟩ := (seqColimIncl_eq_iff τ).mp htarget
    refine ⟨n, h1, ?_⟩
    have hn1 := ConcreteCategory.congr_hom ((iterTrans τ h1).naturality (SimplexCategory.δ j).op) ρ₁
    refine hn1.symm.trans (e.trans ?_)
    split_ifs with c1 c2
    · rfl
    · rfl
    · exact (ConcreteCategory.congr_hom ((iterTrans τ h2).naturality (toZero ⦋m⦌).op) (y₀ K₁)).trans
        (congrArg ((Y n).map (toZero ⦋m⦌).op) (iterTrans_base τ y₀ hy₀ h2))
  let M := max K₁ (Finset.univ.sup fun j => Classical.choose (hface j))
  have hK₁M : K₁ ≤ M := le_max_left _ _
  let ρM := (iterTrans τ hK₁M).app (op ⦋m + 1⦌) ρ₁
  have hfaceM : ∀ j : Fin (m + 2), (Y M).δ j ρM =
      if j = (Fin.last m).castSucc then (iterTrans τ hK₁M).app (op ⦋m⦌) t₁
      else if j = (Fin.last m).succ then (iterTrans τ hK₁M).app (op ⦋m⦌) t₂
      else constSimplex (Y M) (y₀ M) ⦋m⦌ := fun j => by
    let n := Classical.choose (hface j)
    obtain ⟨hn, heq_n⟩ := Classical.choose_spec (hface j)
    have hnM : n ≤ M := le_trans (fin_sup_le (fun j => Classical.choose (hface j)) j) (le_max_right _ _)
    have h1 := congrArg ((iterTrans τ hnM).app (op ⦋m⦌)) heq_n
    have hnat := ConcreteCategory.congr_hom ((iterTrans τ hnM).naturality (SimplexCategory.δ j).op)
      ((iterTrans τ hn).app (op ⦋m + 1⦌) ρ₁)
    have hL : (Y M).δ j ρM = (Y M).δ j ((iterTrans τ hnM).app (op ⦋m + 1⦌) ((iterTrans τ hn).app (op ⦋m + 1⦌) ρ₁)) := by
      congr 1; simp only [ρM, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans]
    rw [hL]; refine hnat.symm.trans (h1.trans ?_)
    split_ifs with c1 c2
    · simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans]
    · simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans]
    · exact (ConcreteCategory.congr_hom ((iterTrans τ hnM).naturality (toZero ⦋m⦌).op) (y₀ n)).trans
        (congrArg ((Y M).map (toZero ⦋m⦌).op) (iterTrans_base τ y₀ hy₀ hnM))
  refine ⟨M, le_trans (le_max_left k k₀) hK₁M, kanPiMk_eq_of_relStruct_last
    { map := SSet.yonedaEquiv.symm ρM
      δ_castSucc_map := SSet.yonedaEquiv.injective (by
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hfaceM, if_pos rfl]
        change (iterTrans τ hK₁M).app (op ⦋m⦌) t₁ = SSet.yonedaEquiv (s₁.map ≫ iterTrans τ _)
        rw [SSet.yonedaEquiv_comp]; simp only [t₁, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans])
      δ_succ_map := SSet.yonedaEquiv.injective (by
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hfaceM,
          if_neg (by simp [Fin.ext_iff, Fin.last]), if_pos rfl]
        change (iterTrans τ hK₁M).app (op ⦋m⦌) t₂ = SSet.yonedaEquiv (s₂.map ≫ iterTrans τ _)
        rw [SSet.yonedaEquiv_comp]; simp only [t₂, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iterTrans_trans])
      δ_map_of_lt := fun j hj => SSet.yonedaEquiv.injective (by
        have hne1 : j ≠ (Fin.last m).castSucc := Fin.ne_of_lt hj
        have hne2 : j ≠ (Fin.last m).succ := fun h => by
          have : j.1 < m := hj; have : j.1 = m + 1 := congrArg Fin.val h; omega
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hfaceM, if_neg hne1, if_neg hne2, yonedaEquiv_const])
      δ_map_of_gt := fun j hj => by
        exfalso; have := j.2; simp only [Fin.lt_def, Fin.val_succ, Fin.val_last] at hj; omega }⟩

end KanAndHomotopy

/-! ### 3. Mod-2 Cohomology Vanishing and Concrete Sanity Check -/

section CohomologyVanishing

variable {Y : ℕ → SSet.{0}}

/-- Any reduced mod-2 cohomology class on `seqColimSSet τ` (with levelwise injective `τ`) that
vanishes on every finite stage `Y k` is zero. -/
theorem seqColimSSet_reducedCohomology_zero_of_stages (τ : ∀ k, Y k ⟶ Y (k + 1))
    (hτ : ∀ k q, Function.Injective ((τ k).app q))
    (y₀ : ∀ k, (Y k) _⦋0⦌) (hy₀ : ∀ k, (τ k).app (op ⦋0⦌) (y₀ k) = y₀ (k + 1))
    (m : ℕ) (u : ReducedCohomology (seqColimSSet τ) ((seqColimIncl τ 0).app (op ⦋0⦌) (y₀ 0)) m)
    (hstage : ∀ k, reducedCohomologyMap (seqColimIncl τ k) (seqColimIncl_base τ y₀ hy₀ k) m u = 0) :
    u = 0 := by
  cases m with
  | zero =>
    apply reducedToAbs_injective (seqColimSSet τ) ((seqColimIncl τ 0).app (op ⦋0⦌) (y₀ 0)) 0
    rw [map_zero]
    revert hstage; refine Submodule.Quotient.induction_on _ u fun α hstage => ?_
    change Submodule.Quotient.mk (⟨α.1, α.2.2⟩ : SimplicialOrderFaces.Cocycle (ofSSet (seqColimSSet τ)) 0) = 0
    have hα : α.1 = 0 := funext fun x => Quotient.inductionOn x fun ⟨k, σ⟩ => by
      have hk := congrArg (reducedToAbs (Y k) (y₀ k) 0) (hstage k)
      rw [map_zero, reducedToAbs_natural] at hk
      change Submodule.Quotient.mk (⟨fun t => α.1 ((seqColimIncl τ k).app (op ⦋0⦌) t), _⟩ :
        SimplicialOrderFaces.Cocycle (ofSSet (Y k)) 0) = 0 at hk
      rw [Submodule.Quotient.mk_eq_zero] at hk
      change (fun t => α.1 ((seqColimIncl τ k).app (op ⦋0⦌) t)) = 0 at hk
      exact congrFun hk σ
    have hcoc : (⟨α.1, α.2.2⟩ : SimplicialOrderFaces.Cocycle (ofSSet (seqColimSSet τ)) 0) = 0 := Subtype.ext hα
    rw [hcoc]; rfl
  | succ m' =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply reducedToAbs_injective (seqColimSSet τ) ((seqColimIncl τ 0).app (op ⦋0⦌) (y₀ 0)) (m' + 1)
    rw [map_zero]
    revert hstage; refine Submodule.Quotient.induction_on _ u fun α hstage => ?_
    let S := seqColimSSet τ
    let bdry : (S _⦋m' + 1⦌ →₀ ZMod 2) →ₗ[ZMod 2] (S _⦋m'⦌ →₀ ZMod 2) :=
      Finsupp.lsum (ZMod 2) fun σ => ∑ i : Fin (m' + 2), Finsupp.lsingle (S.δ i σ)
    let φ : (S _⦋m' + 1⦌ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      Finsupp.lsum (ZMod 2) fun σ => (α.1 σ) • LinearMap.id
    have hker : LinearMap.ker bdry ≤ LinearMap.ker φ := fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      let K : ℕ := z.support.sup fun σ => (Quotient.out σ).1
      have hlift : ∀ σ ∈ z.support, ∃ s : (Y K) _⦋m' + 1⦌, (seqColimIncl τ K).app (op ⦋m' + 1⦌) s = σ := fun σ hσ => by
        refine ⟨(iterTrans τ (Finset.le_sup (f := fun σ => (Quotient.out σ).1) hσ)).app (op ⦋m' + 1⦌) (Quotient.out σ).2, ?_⟩
        change (iterTrans τ _ ≫ seqColimIncl τ K).app (op ⦋m' + 1⦌) (Quotient.out σ).2 = σ
        rw [seqColimIncl_iterTrans]; exact Quotient.out_eq σ
      let zK : (Y K) _⦋m' + 1⦌ →₀ ZMod 2 :=
        ∑ σ ∈ z.support, Finsupp.single (if hσ : σ ∈ z.support then Classical.choose (hlift σ hσ) else
          (Y K).map (toZero ⦋m' + 1⦌).op (y₀ K)) (z σ)
      have hzK_map : Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((seqColimIncl τ K).app (op ⦋m' + 1⦌)) zK = z := by
        simp only [zK, map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        trans ∑ σ ∈ z.support, Finsupp.single σ (z σ)
        · exact Finset.sum_congr rfl fun σ hσ => by rw [dif_pos hσ, Classical.choose_spec (hlift σ hσ)]
        · exact Finsupp.sum_single z
      have hbdryK : ∑ s ∈ zK.support, ∑ i : Fin (m' + 2), Finsupp.single ((Y K).δ i s) (zK s) = 0 := by
        apply Finsupp.mapDomain_injective (seqColimIncl_injective τ hτ K (op ⦋m'⦌))
        change Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((seqColimIncl τ K).app (op ⦋m'⦌)) _ =
          Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((seqColimIncl τ K).app (op ⦋m'⦌)) 0
        rw [map_zero, map_sum]; simp_rw [map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        have hcomp : ∀ s i, (seqColimIncl τ K).app (op ⦋m'⦌) ((Y K).δ i s) =
            S.δ i ((seqColimIncl τ K).app (op ⦋m' + 1⦌) s) := fun s i =>
          ConcreteCategory.congr_hom ((seqColimIncl τ K).naturality (SimplexCategory.δ i).op) s
        simp_rw [hcomp]
        have hsum : (∑ s ∈ zK.support, ∑ i : Fin (m' + 2), Finsupp.single (S.δ i ((seqColimIncl τ K).app (op ⦋m' + 1⦌) s)) (zK s)) =
            bdry (Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((seqColimIncl τ K).app (op ⦋m' + 1⦌)) zK) := by
          rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum, map_sum]
          exact Finset.sum_congr rfl fun s _ => by simp only [bdry, Finsupp.lsum_single, LinearMap.sum_apply, Finsupp.lsingle_apply]
        rw [hsum, hzK_map, hz]
      have hk := congrArg (reducedToAbs (Y K) (y₀ K) (m' + 1)) (hstage K)
      rw [map_zero, reducedToAbs_natural] at hk
      change Submodule.Quotient.mk (⟨fun s => α.1 ((seqColimIncl τ K).app (op ⦋m' + 1⦌) s), _⟩ :
        SimplicialOrderFaces.Cocycle (ofSSet (Y K)) (m' + 1)) = 0 at hk
      rw [Submodule.Quotient.mk_eq_zero] at hk
      rcases hk with ⟨β, hβ⟩
      have hαK : ∀ s, α.1 ((seqColimIncl τ K).app (op ⦋m' + 1⦌) s) = ∑ i : Fin (m' + 2), β ((Y K).δ i s) := fun s =>
        (congrFun hβ s).symm
      rw [← hzK_map, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum, map_sum]
      have hφs : ∀ s ∈ zK.support, φ (Finsupp.single ((seqColimIncl τ K).app (op ⦋m' + 1⦌) s) (zK s)) =
          ∑ i : Fin (m' + 2), β ((Y K).δ i s) * zK s := fun s _ => by
        simp only [φ, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, hαK, Finset.sum_mul]
      rw [Finset.sum_congr rfl hφs]
      let evalβ : ((Y K) _⦋m'⦌ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        Finsupp.lsum (ZMod 2) fun t => (β t) • LinearMap.id
      have hev := congrArg evalβ hbdryK
      rw [map_zero, map_sum] at hev; simp_rw [map_sum] at hev
      simpa only [evalβ, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using hev
    let g : LinearMap.range bdry →ₗ[ZMod 2] ZMod 2 :=
      (Submodule.liftQ (LinearMap.ker bdry) φ hker).comp (LinearMap.quotKerEquivRange bdry).symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend g
    let β : S _⦋m'⦌ → ZMod 2 := fun t => ψ (Finsupp.single t 1)
    change Submodule.Quotient.mk (⟨α.1, α.2.2⟩ : SimplicialOrderFaces.Cocycle (ofSSet S) (m' + 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨β, funext fun σ => ?_⟩
    change ∑ i : Fin (m' + 2), β (S.δ i σ) = α.1 σ
    have hψσ : ψ (bdry (Finsupp.single σ 1)) = φ (Finsupp.single σ 1) := by
      have h1 := LinearMap.congr_fun hψ ⟨bdry (Finsupp.single σ 1), ⟨Finsupp.single σ 1, rfl⟩⟩
      refine h1.trans ?_
      change Submodule.liftQ (LinearMap.ker bdry) φ hker ((LinearMap.quotKerEquivRange bdry).symm
        (LinearMap.quotKerEquivRange bdry (Submodule.Quotient.mk (Finsupp.single σ 1)))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    have hL : ψ (bdry (Finsupp.single σ 1)) = ∑ i : Fin (m' + 2), β (S.δ i σ) := by
      simp only [bdry, Finsupp.lsum_single, LinearMap.sum_apply, Finsupp.lsingle_apply, map_sum, β]
    have hR : φ (Finsupp.single σ 1) = α.1 σ := by simp [φ]
    exact hL.symm.trans (hψσ.trans hR)

/-- Concrete sanity check: constant sequential colimit of `K(ℤ/2, 1)` along `𝟙` preserves `K(ℤ/2, 1)`'s
nontrivial `1`-simplices. -/
theorem seqColimSSet_sanity :
    let τ : ∀ _ : ℕ, simplicialEM (ZMod 2) 1 ⟶ simplicialEM (ZMod 2) 1 := fun _ => 𝟙 _
    Function.Injective ((seqColimIncl τ 0).app (op ⦋1⦌)) :=
  seqColimIncl_injective (fun _ => 𝟙 (simplicialEM (ZMod 2) 1)) (fun _ _ => Function.injective_id) 0 (op ⦋1⦌)

end CohomologyVanishing

end SymmetryPhysics.Topology.GeometricBordism.SeqColimSSet
