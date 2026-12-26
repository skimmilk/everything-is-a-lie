/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralEuclideanThom

/-!
# Multiplicativity and `GL`-Sign Action on Integral Euclidean Thom Classes

1. `intStdThomClass_prod`: external cup product of standard integral Euclidean Thom classes.
2. `gl_action_intStdThomClass` & `reflection_intStdThomClass`: every `M ∈ GL_r(ℝ)` pulls back
   `intStdThomClass r` by `sign(det M)` (via `Matrix.diagonal_transvection_induction_of_det_ne_zero`).
3. `glComplex_action_intComplexStdThomClass`, `glComplex_realMatrix_det_pos`, and
   `intComplexStdThomClass_conj`: every `M ∈ GL_r(ℂ)` acts as `+1` (so `0 < det_ℝ(M)`), while
   conjugation acts as `(-1)^r`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open scoped BigOperators

private lemma intTopRelCohomologyMap_comp_eq' {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))
private lemma intTopRelCohomologyMap_id' {X : Type} [TopologicalSpace X] {A : Set X} {f : C(X, X)} {hf : Set.MapsTo f A A}
    (hid : ∀ x, f x = x) (k : ℕ) (x : IntTopRelCohomology X A k) : intTopRelCohomologyMap f hf k x = x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; exact hid _))))
private lemma intTopRelCohomologyMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    {f g : C(X, Y)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g A B} (hfg : ∀ x, f x = g x) (k : ℕ) (x : IntTopRelCohomology Y B k) :
    intTopRelCohomologyMap f hf k x = intTopRelCohomologyMap g hg k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

/-! ### 1. Product Formula for `intStdThomClass` -/

/-- Homeomorphism `ℝ^{r₁ + r₂} ≃ₜ ℝ^{r₁} × ℝ^{r₂}`. -/
def finAddHomeo (r₁ r₂ : ℕ) : (Fin (r₁ + r₂) → ℝ) ≃ₜ (Fin r₁ → ℝ) × (Fin r₂ → ℝ) where
  toFun v := (fun i => v (Fin.castAdd r₂ i), fun j => v (Fin.natAdd r₁ j))
  invFun p := Fin.addCases p.1 p.2
  left_inv v := funext fun k => by
    refine Fin.addCases (motive := fun k => Fin.addCases (fun i => v (Fin.castAdd r₂ i)) (fun j => v (Fin.natAdd r₁ j)) k = v k)
      (fun i => by simp) (fun j => by simp) k
  right_inv p := Prod.ext (funext fun i => by simp) (funext fun j => by simp)
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := continuous_pi fun k => Fin.addCases
    (motive := fun k => Continuous (fun p : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) => Fin.addCases (motive := fun _ => ℝ) p.1 p.2 k))
    (fun i => by simp only [Fin.addCases_left]; exact (continuous_apply i).comp continuous_fst)
    (fun j => by simp only [Fin.addCases_right]; exact (continuous_apply j).comp continuous_snd) k

lemma finAddHomeo_nz (r₁ r₂ : ℕ) (v : Fin (r₁ + r₂) → ℝ) :
    v ∈ finNonzero (r₁ + r₂) ↔ finAddHomeo r₁ r₂ v ∈ (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂) := by
  simp only [finNonzero, finAddHomeo, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, ne_eq, funext_iff, not_forall]
  exact ⟨fun ⟨k, hk⟩ => Fin.addCases (motive := fun k => v k ≠ 0 → _) (fun i hi => Or.inl ⟨i, hi⟩) (fun j hj => Or.inr ⟨j, hj⟩) k hk,
    fun h => h.elim (fun ⟨i, hi⟩ => ⟨Fin.castAdd r₂ i, hi⟩) (fun ⟨j, hj⟩ => ⟨Fin.natAdd r₁ j, hj⟩)⟩

/-- External cup product of standard integral Euclidean Thom classes equals `intStdThomClass (r₁ + r₂)`. -/
theorem intStdThomClass_prod (r₁ r₂ : ℕ) :
    intTopRelCohomologyMap ⟨finAddHomeo r₁ r₂, (finAddHomeo r₁ r₂).continuous⟩ (fun v hv => (finAddHomeo_nz r₁ r₂ v).mp hv) (r₁ + r₂)
      (intOpenRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂))
        (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁))
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (intStdThomClass r₂))) =
      intStdThomClass (r₁ + r₂) := by
  induction r₂ with
  | zero =>
    have hP : IsOpen (finNonzero r₁ ×ˢ (Set.univ : Set (Fin 0 → ℝ))) := (isOpen_finNonzero r₁).prod isOpen_univ
    have hQ : IsOpen ((Set.univ : Set (Fin r₁ → ℝ)) ×ˢ finNonzero 0) := isOpen_univ.prod (isOpen_finNonzero 0)
    have hEqU : (finNonzero r₁ ×ˢ (Set.univ : Set (Fin 0 → ℝ))) ∪ (Set.univ ×ˢ finNonzero 0) = finNonzero r₁ ×ˢ Set.univ := by ext ⟨_, w⟩; simp [finNonzero, Subsingleton.elim w 0]
    have hcup0 : intOpenRelCup hP hQ (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁))
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 0 (intStdThomClass 0)) =
        intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (A := (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero 0)) (B := finNonzero r₁)
          (fun p hp => by rw [hEqU] at hp; exact hp.1) r₁ (intStdThomClass r₁) := by
      apply (intOpenUnionRelEquiv hP hQ (r₁ + 0)).injective; rw [intOpenUnionRelEquiv_openRelCup]
      generalize intStdThomClass r₁ = u; refine Quotient.inductionOn' u fun α => ?_
      change intCupRelSup _ _ _ (intRelCohomologyMk _ _ r₁ _) (intRelCohomologyMk _ _ 0 _) = intRelCohomologyMk _ _ r₁ _
      rw [intCupRelSup_mk]; exact congrArg (intRelCohomologyMk _ _ r₁) (Subtype.ext (intCochainCup_one_right _ _))
    rw [hcup0]
    exact (intTopRelCohomologyMap_comp_eq' (h := ContinuousMap.id _) (hh := fun _ h => h) (fun v => funext fun i => by simp [finAddHomeo]) r₁ (intStdThomClass r₁)).trans (intTopRelCohomologyMap_id' (fun _ => rfl) r₁ _)
  | succ r₂ ih =>
    let e3 : (Fin (r₁ + (r₂ + 1)) → ℝ) ≃ₜ ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ :=
      { toFun := fun v => ((fun i => v (Fin.castAdd (r₂ + 1) i), fun j => v (Fin.natAdd r₁ j.castSucc)), v (Fin.last (r₁ + r₂)))
        invFun := fun p => Fin.snoc (α := fun _ => ℝ) (Fin.addCases p.1.1 p.1.2) p.2
        left_inv := fun v => funext fun k => Fin.lastCases (motive := fun k => _ = v k) (by simp)
          (fun k' => by
            simp only [Fin.snoc_castSucc]
            refine Fin.addCases (motive := fun k' => Fin.addCases (motive := fun _ => ℝ) _ _ k' = v k'.castSucc)
              (fun i => by simp only [Fin.addCases_left]; exact congrArg v (Fin.ext rfl))
              (fun j => by simp only [Fin.addCases_right]; exact congrArg v (Fin.ext rfl)) k') k
        right_inv := fun ⟨⟨a, b⟩, t⟩ => Prod.ext
          (Prod.ext (funext fun i => by
            dsimp only; have h1 : Fin.castAdd (r₂ + 1) i = (Fin.castAdd r₂ i).castSucc := Fin.ext rfl
            rw [h1, Fin.snoc_castSucc, Fin.addCases_left])
          (funext fun j => by
            dsimp only; have h2 : Fin.natAdd r₁ j.castSucc = (Fin.natAdd r₁ j).castSucc := Fin.ext rfl
            rw [h2, Fin.snoc_castSucc, Fin.addCases_right])) (by dsimp only; exact Fin.snoc_last _ _)
        continuous_toFun := ((continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)).prodMk (continuous_apply _)
        continuous_invFun := continuous_pi fun k => Fin.lastCases (motive := fun k => Continuous (fun p : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) (Fin.addCases p.1.1 p.1.2) p.2 k))
          (by simp only [Fin.snoc_last]; exact continuous_snd)
          (fun k' => by
            simp only [Fin.snoc_castSucc]
            exact (continuous_apply k').comp ((finAddHomeo r₁ r₂).symm.continuous.comp continuous_fst)) k }
    let P1 : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ) := (finNonzero r₁ ×ˢ Set.univ) ×ˢ Set.univ
    let P2 : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ) := (Set.univ ×ˢ finNonzero r₂) ×ˢ Set.univ
    let P3 : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ) := Set.univ ×ˢ realNonzero
    have hP1 : IsOpen P1 := ((isOpen_finNonzero r₁).prod isOpen_univ).prod isOpen_univ
    have hP2 : IsOpen P2 := (isOpen_univ.prod (isOpen_finNonzero r₂)).prod isOpen_univ
    have hP3 : IsOpen P3 := isOpen_univ.prod isOpen_realNonzero
    let a1 := intTopRelCohomologyMap (⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩ : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, Fin r₁ → ℝ))
      (A := P1) (B := finNonzero r₁) (fun _ h => h.1.1) r₁ (intStdThomClass r₁)
    let a2 := intTopRelCohomologyMap (⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, Fin r₂ → ℝ))
      (A := P2) (B := finNonzero r₂) (fun _ h => h.1.2) r₂ (intStdThomClass r₂)
    let a3 := intTopRelCohomologyMap (⟨Prod.snd, continuous_snd⟩ : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, ℝ))
      (A := P3) (B := realNonzero) (fun _ h => h.2) 1 intRealThomClass
    have hLHS : intTopRelCohomologyMap ⟨finAddHomeo r₁ (r₂ + 1), (finAddHomeo r₁ (r₂ + 1)).continuous⟩ (fun v hv => (finAddHomeo_nz r₁ (r₂ + 1) v).mp hv) (r₁ + (r₂ + 1))
        (intOpenRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero (r₂ + 1)))
          (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁))
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (r₂ + 1) (intStdThomClass (r₂ + 1)))) =
        intTopRelCohomologyMap ⟨e3, e3.continuous⟩ (A := finNonzero (r₁ + (r₂ + 1))) (B := P1 ∪ (P2 ∪ P3))
          (fun v hv => by
            rcases (finAddHomeo_nz r₁ (r₂ + 1) v).mp hv with h1 | h2
            · exact Or.inl ⟨⟨h1.1, trivial⟩, trivial⟩
            · rcases (finSuccHomeo_nz r₂ (finAddHomeo r₁ (r₂ + 1) v).2).mp h2.2 with h2a | h2b
              · exact Or.inr (Or.inl ⟨⟨trivial, h2a.1⟩, trivial⟩)
              · exact Or.inr (Or.inr ⟨trivial, h2b.2⟩)) (r₁ + (r₂ + 1))
          (intOpenRelCup hP1 (hP2.union hP3) a1 (intOpenRelCup hP2 hP3 a2 a3)) := by
      let g : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, (Fin r₁ → ℝ) × (Fin (r₂ + 1) → ℝ)) :=
        ⟨fun p => (p.1.1, Fin.snoc (α := fun _ => ℝ) p.1.2 p.2), (continuous_fst.comp continuous_fst).prodMk
          (continuous_pi fun i => Fin.lastCases (motive := fun i => Continuous (fun p : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1.2 p.2 i))
            (by simp only [Fin.snoc_last]; exact continuous_snd)
            (fun j => by simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp (continuous_snd.comp continuous_fst)) i)⟩
      have hg2 : Set.MapsTo g (P2 ∪ P3) (Set.univ ×ˢ finNonzero (r₂ + 1)) := fun p hp => ⟨trivial, (finSuccHomeo_nz r₂ _).mpr (hp.elim
        (fun h2 => Or.inl ⟨by change Fin.init (Fin.snoc (α := fun _ => ℝ) p.1.2 p.2) ∈ finNonzero r₂; simpa using h2.1.2, trivial⟩)
        (fun h3 => Or.inr ⟨trivial, by change Fin.snoc (α := fun _ => ℝ) p.1.2 p.2 (Fin.last r₂) ∈ realNonzero; simpa using h3.2⟩))⟩
      have hnat := intOpenRelCup_natural hP1 (hP2.union hP3) ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero (r₂ + 1))) g
        (fun _ h => ⟨h.1.1, trivial⟩) hg2 (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁))
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (r₂ + 1) (intStdThomClass (r₂ + 1)))
      have ha1 : intTopRelCohomologyMap g (A := P1) (B := finNonzero r₁ ×ˢ Set.univ) (fun _ h => ⟨h.1.1, trivial⟩) r₁
          (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁)) = a1 :=
        intTopRelCohomologyMap_comp_eq' (A := P1) (B := finNonzero r₁ ×ˢ Set.univ) (C := finNonzero r₁) (fun _ => rfl) r₁ _
      have ha23 : intTopRelCohomologyMap g hg2 (r₂ + 1) (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (r₂ + 1) (intStdThomClass (r₂ + 1))) = intOpenRelCup hP2 hP3 a2 a3 := by
        let q : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, (Fin r₂ → ℝ) × ℝ) := ⟨fun p => (p.1.2, p.2), (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩
        have hq := intOpenRelCup_natural hP2 hP3 ((isOpen_finNonzero r₂).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) q
          (fun _ h => ⟨h.1.2, trivial⟩) (fun _ h => ⟨trivial, h.2⟩)
          (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₂ (intStdThomClass r₂))
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass)
        have hq1 : intTopRelCohomologyMap q (A := P2) (B := finNonzero r₂ ×ˢ Set.univ) (fun _ h => ⟨h.1.2, trivial⟩) r₂
            (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₂ (intStdThomClass r₂)) = a2 :=
          intTopRelCohomologyMap_comp_eq' (A := P2) (B := finNonzero r₂ ×ˢ Set.univ) (C := finNonzero r₂) (fun _ => rfl) r₂ _
        have hq2 : intTopRelCohomologyMap q (A := P3) (B := Set.univ ×ˢ realNonzero) (fun _ h => ⟨trivial, h.2⟩) 1
            (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass) = a3 :=
          intTopRelCohomologyMap_comp_eq' (A := P3) (B := Set.univ ×ˢ realNonzero) (C := realNonzero) (fun _ => rfl) 1 _
        rw [hq1, hq2] at hq; rw [← hq]; change _ = intTopRelCohomologyMap q _ (r₂ + 1) (intProdRealThomIso (Fin r₂ → ℝ) (finNonzero r₂) (isOpen_finNonzero r₂) r₂ (intStdThomClass r₂))
        have h1 := intTopRelCohomologyMap_comp_eq' (f := g) (g := ⟨Prod.snd, continuous_snd⟩) (h := ⟨fun p => Fin.snoc (α := fun _ => ℝ) p.1.2 p.2, continuous_snd.comp g.continuous⟩)
          (hf := hg2) (hg := fun _ h => h.2) (hh := fun p hp => (hg2 hp).2) (fun _ => rfl) (r₂ + 1) (intStdThomClass (r₂ + 1))
        rw [h1]; change intTopRelCohomologyMap _ _ (r₂ + 1) (intTopRelCohomologyMap _ _ (r₂ + 1) (intProdRealThomIso (Fin r₂ → ℝ) (finNonzero r₂) (isOpen_finNonzero r₂) r₂ (intStdThomClass r₂))) = _
        exact intTopRelCohomologyMap_comp_eq' (h := q) (hh := fun p hp => hp.elim (fun h2 => Or.inl ⟨h2.1.2, trivial⟩) (fun h3 => Or.inr ⟨trivial, h3.2⟩))
          (fun ⟨⟨_, b⟩, t⟩ => Prod.ext (funext fun j => by change Fin.init (Fin.snoc (α := fun _ => ℝ) b t) j = b j; simp) (by change Fin.snoc (α := fun _ => ℝ) b t (Fin.last r₂) = t; simp)) (r₂ + 1) _
      rw [ha1, ha23] at hnat; rw [← hnat]
      exact (intTopRelCohomologyMap_comp_eq' (h := ⟨finAddHomeo r₁ (r₂ + 1), (finAddHomeo r₁ (r₂ + 1)).continuous⟩)
        (hh := fun v hv => (finAddHomeo_nz r₁ (r₂ + 1) v).mp hv) (fun v => Prod.ext rfl (funext fun k => Fin.lastCases
          (motive := fun k => Fin.snoc (α := fun _ => ℝ) (fun j => v (Fin.natAdd r₁ j.castSucc)) (v (Fin.last (r₁ + r₂))) k = v (Fin.natAdd r₁ k))
          (by simp [Fin.natAdd_last]) (fun j => by simp [Fin.snoc_castSucc]) k)) (r₁ + (r₂ + 1)) _).symm
    have hRHS : intStdThomClass (r₁ + (r₂ + 1)) =
        intRelCohomologyCast _ _ (Nat.add_assoc r₁ r₂ 1)
          (intTopRelCohomologyMap ⟨e3, e3.continuous⟩ (A := finNonzero (r₁ + (r₂ + 1))) (B := (P1 ∪ P2) ∪ P3)
            (fun v hv => by
              rcases (finAddHomeo_nz r₁ (r₂ + 1) v).mp hv with h1 | h2
              · exact Or.inl (Or.inl ⟨⟨h1.1, trivial⟩, trivial⟩)
              · rcases (finSuccHomeo_nz r₂ (finAddHomeo r₁ (r₂ + 1) v).2).mp h2.2 with h2a | h2b
                · exact Or.inl (Or.inr ⟨⟨trivial, h2a.1⟩, trivial⟩)
                · exact Or.inr ⟨trivial, h2b.2⟩) ((r₁ + r₂) + 1)
            (intOpenRelCup (hP1.union hP2) hP3 (intOpenRelCup hP1 hP2 a1 a2) a3)) := by
      have hcast_std : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂), intStdThomClass n₂ =
          intRelCohomologyCast _ _ hn (intTopRelCohomologyMap (A := finNonzero n₂) (B := finNonzero n₁)
            ⟨fun v i => v (i.cast hn), continuous_pi fun _ => continuous_apply _⟩
            (fun v hv h0 => hv (funext fun j => by simpa using congrFun h0 (j.cast hn.symm))) n₁ (intStdThomClass n₁)) := by
        rintro _ _ rfl; exact (intTopRelCohomologyMap_id' (hf := fun _ h => h) (fun _ => rfl) _ _).symm
      let qL : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, (Fin (r₁ + r₂) → ℝ) × ℝ) :=
        ⟨fun p => ((finAddHomeo r₁ r₂).symm p.1, p.2), ((finAddHomeo r₁ r₂).symm.continuous.comp continuous_fst).prodMk continuous_snd⟩
      have hqL1 : Set.MapsTo qL (P1 ∪ P2) (finNonzero (r₁ + r₂) ×ˢ Set.univ) := fun p hp => by
        have hmem : p.1 ∈ (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂) := hp.elim (fun h1 => Or.inl ⟨h1.1.1, trivial⟩) (fun h2 => Or.inr ⟨trivial, h2.1.2⟩)
        exact ⟨(finAddHomeo_nz r₁ r₂ _).mpr (by simpa [qL] using hmem), trivial⟩
      have hnatL := intOpenRelCup_natural (hP1.union hP2) hP3 ((isOpen_finNonzero (r₁ + r₂)).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) qL
        hqL1 (fun _ h => ⟨trivial, h.2⟩) (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) (r₁ + r₂) (intStdThomClass (r₁ + r₂)))
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass)
      have ha12 : intTopRelCohomologyMap qL hqL1 (r₁ + r₂) (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) (r₁ + r₂) (intStdThomClass (r₁ + r₂))) =
          intOpenRelCup hP1 hP2 a1 a2 := by
        rw [← ih]
        refine (intTopRelCohomologyMap_comp_eq' (A := P1 ∪ P2) (B := finNonzero (r₁ + r₂) ×ˢ Set.univ) (C := finNonzero (r₁ + r₂))
          (f := qL) (g := ⟨Prod.fst, continuous_fst⟩) (h := ⟨fun p => (finAddHomeo r₁ r₂).symm p.1, (finAddHomeo r₁ r₂).symm.continuous.comp continuous_fst⟩)
          (hf := hqL1) (hg := fun _ h => h.1) (hh := fun p hp => (hqL1 hp).1) (fun _ => rfl) (r₁ + r₂) _).trans ?_
        refine (intTopRelCohomologyMap_comp_eq' (A := P1 ∪ P2) (B := finNonzero (r₁ + r₂)) (C := (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂))
          (f := ⟨fun p => (finAddHomeo r₁ r₂).symm p.1, (finAddHomeo r₁ r₂).symm.continuous.comp continuous_fst⟩)
          (g := ⟨finAddHomeo r₁ r₂, (finAddHomeo r₁ r₂).continuous⟩) (h := ⟨Prod.fst, continuous_fst⟩)
          (hf := fun p hp => (hqL1 hp).1) (hg := fun v hv => (finAddHomeo_nz r₁ r₂ v).mp hv)
          (hh := fun p hp => hp.elim (fun h1 => Or.inl ⟨h1.1.1, trivial⟩) (fun h2 => Or.inr ⟨trivial, h2.1.2⟩))
          (fun p => (finAddHomeo r₁ r₂).apply_symm_apply p.1) (r₁ + r₂) _).trans ?_
        rw [intOpenRelCup_natural hP1 hP2 ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂)) ⟨Prod.fst, continuous_fst⟩
          (fun _ h => ⟨h.1.1, trivial⟩) (fun _ h => ⟨trivial, h.1.2⟩)]
        exact congrArg₂ (fun x y => intOpenRelCup hP1 hP2 x y)
          (intTopRelCohomologyMap_comp_eq' (A := P1) (B := finNonzero r₁ ×ˢ Set.univ) (C := finNonzero r₁) (fun _ => rfl) r₁ _)
          (intTopRelCohomologyMap_comp_eq' (A := P2) (B := Set.univ ×ˢ finNonzero r₂) (C := finNonzero r₂) (fun _ => rfl) r₂ _)
      have ha3' : intTopRelCohomologyMap qL (A := P3) (B := Set.univ ×ˢ realNonzero) (fun _ h => ⟨trivial, h.2⟩) 1
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass) = a3 :=
        intTopRelCohomologyMap_comp_eq' (A := P3) (B := Set.univ ×ˢ realNonzero) (C := realNonzero) (fun _ => rfl) 1 _
      rw [ha12, ha3'] at hnatL; rw [← hnatL]
      have he3L : Set.MapsTo (⟨e3, e3.continuous⟩ : C(Fin (r₁ + (r₂ + 1)) → ℝ, ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ))
          (finNonzero (r₁ + (r₂ + 1))) ((P1 ∪ P2) ∪ P3) := fun v hv => by
        rcases (finAddHomeo_nz r₁ (r₂ + 1) v).mp hv with h1 | h2
        · exact Or.inl (Or.inl ⟨⟨h1.1, trivial⟩, trivial⟩)
        · rcases (finSuccHomeo_nz r₂ (finAddHomeo r₁ (r₂ + 1) v).2).mp h2.2 with h2a | h2b
          · exact Or.inl (Or.inr ⟨⟨trivial, h2a.1⟩, trivial⟩)
          · exact Or.inr ⟨trivial, h2b.2⟩
      have hqL3 : Set.MapsTo qL P3 (Set.univ ×ˢ realNonzero) := fun _ h => ⟨trivial, h.2⟩
      let hmap : C(Fin (r₁ + (r₂ + 1)) → ℝ, (Fin (r₁ + r₂) → ℝ) × ℝ) :=
        ⟨fun v => (Fin.init (fun i => v (i.cast (Nat.add_assoc r₁ r₂ 1))), v (Fin.last (r₁ + r₂))),
          (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)⟩
      have hhmap : Set.MapsTo hmap (finNonzero (r₁ + (r₂ + 1))) ((finNonzero (r₁ + r₂) ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) := fun v hv =>
        (finSuccHomeo_nz (r₁ + r₂) (fun i => v (i.cast (Nat.add_assoc r₁ r₂ 1)))).mp (fun h0 => hv (funext fun j => by simpa using congrFun h0 (j.cast (Nat.add_assoc r₁ r₂ 1).symm)))
      have hcomp_std : intTopRelCohomologyMap ⟨e3, e3.continuous⟩ he3L ((r₁ + r₂) + 1)
          (intTopRelCohomologyMap qL (hqL1.union_union hqL3) ((r₁ + r₂) + 1)
            (intProdRealThomIso (Fin (r₁ + r₂) → ℝ) (finNonzero (r₁ + r₂)) (isOpen_finNonzero (r₁ + r₂)) (r₁ + r₂) (intStdThomClass (r₁ + r₂)))) =
          intTopRelCohomologyMap (A := finNonzero (r₁ + (r₂ + 1))) (B := finNonzero ((r₁ + r₂) + 1))
            ⟨fun v i => v (i.cast (Nat.add_assoc r₁ r₂ 1)), continuous_pi fun _ => continuous_apply _⟩
            (fun v hv h0 => hv (funext fun j => by simpa using congrFun h0 (j.cast (Nat.add_assoc r₁ r₂ 1).symm))) ((r₁ + r₂) + 1) (intStdThomClass ((r₁ + r₂) + 1)) := by
        refine (intTopRelCohomologyMap_comp_eq' (f := ⟨e3, e3.continuous⟩) (g := qL) (h := hmap) (hf := he3L) (hg := hqL1.union_union hqL3) (hh := hhmap)
          (fun v => Prod.ext (funext fun k => Fin.addCases (motive := fun k => Fin.addCases (motive := fun _ => ℝ) _ _ k = _)
            (fun i => by simp only [Fin.addCases_left]; exact congrArg v (Fin.ext rfl))
            (fun j => by simp only [Fin.addCases_right]; exact congrArg v (Fin.ext rfl)) k) rfl) ((r₁ + r₂) + 1) _).trans ?_
        exact (intTopRelCohomologyMap_comp_eq' (A := finNonzero (r₁ + (r₂ + 1))) (B := finNonzero ((r₁ + r₂) + 1))
          (C := (finNonzero (r₁ + r₂) ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) (h := hmap) (hh := hhmap)
          (fun v => Prod.ext rfl (congrArg v (Fin.ext rfl))) ((r₁ + r₂) + 1) _).symm
      rw [hcast_std (Nat.add_assoc r₁ r₂ 1)]; congr 1
      simpa only [intProdRealThomIso_apply] using hcomp_std.symm
    rw [hLHS, hRHS, intOpenRelCup_assoc hP1 hP2 hP3 a1 a2 a3]
    have hnat_cast : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B₁ B₂ : Set Y} (hB : B₁ = B₂)
        (f : C(X, Y)) (hf₁ : Set.MapsTo f A B₁) (hf₂ : Set.MapsTo f A B₂) {k l : ℕ} (hk : k = l) (z : IntTopRelCohomology Y B₁ k),
        intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) hk (intTopRelCohomologyMap f hf₁ k z) =
          intTopRelCohomologyMap f hf₂ l (intRelCohomologyCast (topSSet Y) (subspaceSubcomplex Y B₂) hk
            (intRelCohomologySubCast (congrArg (subspaceSubcomplex Y) hB) k z)) := by
      rintro _ _ _ _ _ _ _ rfl _ _ _ _ _ rfl _; rfl
    exact (hnat_cast (Set.union_assoc P1 P2 P3) ⟨e3, e3.continuous⟩ _ _ (Nat.add_assoc r₁ r₂ 1) _).symm

/-! ### 2. `GL_r(ℝ)` Sign Action and Reflection Sign Flip -/

/-- Orientation sign `+1` or `-1` of a real matrix `M` according to `0 < det M`. -/
def intMatSign {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : ℤ := if 0 < M.det then 1 else -1

lemma intMatSign_mul {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    intMatSign (A * B) = intMatSign A * intMatSign B := by
  simp only [intMatSign, Matrix.det_mul]
  rcases lt_or_gt_of_ne hA with hAn | hAp <;> rcases lt_or_gt_of_ne hB with hBn | hBp
  · rw [if_pos (mul_pos_of_neg_of_neg hAn hBn), if_neg (not_lt.mpr hAn.le), if_neg (not_lt.mpr hBn.le)]; ring
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hAn hBp).le), if_neg (not_lt.mpr hAn.le), if_pos hBp]; ring
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hAp hBn).le), if_pos hAp, if_neg (not_lt.mpr hBn.le)]; ring
  · rw [if_pos (mul_pos hAp hBp), if_pos hAp, if_pos hBp]; ring
/-- Continuous map `v ↦ M *ᵥ v` on `Fin r → ℝ`. -/
def matMulVecCont {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : C(Fin r → ℝ, Fin r → ℝ) :=
  ⟨M.mulVec, continuous_pi fun i => by change Continuous fun v : Fin r → ℝ => ∑ j : Fin r, M i j * v j; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)⟩
lemma matMulVec_mapsTo_finNonzero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.det ≠ 0) :
    Set.MapsTo (matMulVecCont M) (finNonzero r) (finNonzero r) := fun v hv h0 => hv <| by
  have h1 : M⁻¹.mulVec (M.mulVec v) = M⁻¹.mulVec 0 := congrArg M⁻¹.mulVec h0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1

private lemma gl_diagonal_action_intStdThomClass : ∀ {r : ℕ} (d : Fin r → ℝ) (hd : (Matrix.diagonal d).det ≠ 0),
    intTopRelCohomologyMap (matMulVecCont (Matrix.diagonal d)) (matMulVec_mapsTo_finNonzero hd) r (intStdThomClass r) =
      intMatSign (Matrix.diagonal d) • intStdThomClass r := by
  intro r; induction r with
  | zero =>
    intro d hd
    have hpos : (0 : ℝ) < (Matrix.diagonal d).det := by simp
    simp only [intMatSign, if_pos hpos, one_smul]
    exact intTopRelCohomologyMap_id' (fun _ => Subsingleton.elim _ _) 0 _
  | succ r ih =>
    intro d hd
    have hd_all : ∀ i, d i ≠ 0 := fun i hi => hd (by rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hd_init : (Matrix.diagonal (Fin.init d)).det ≠ 0 := by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hd_all j.castSucc
    let fPair : C((Fin r → ℝ) × ℝ, (Fin r → ℝ) × ℝ) := ⟨fun p => ((Matrix.diagonal (Fin.init d)).mulVec p.1, d (Fin.last r) * p.2),
      ((matMulVecCont (Matrix.diagonal (Fin.init d))).continuous.comp continuous_fst).prodMk (continuous_const.mul continuous_snd)⟩
    have hfPair1 : Set.MapsTo fPair (finNonzero r ×ˢ Set.univ) (finNonzero r ×ˢ Set.univ) := fun p hp => ⟨matMulVec_mapsTo_finNonzero hd_init hp.1, trivial⟩
    have hfPair2 : Set.MapsTo fPair (Set.univ ×ˢ realNonzero) (Set.univ ×ˢ realNonzero) := fun p hp => ⟨trivial, mul_ne_zero (hd_all (Fin.last r)) hp.2⟩
    have hcomm : ∀ v, fPair (finSuccHomeo r v) = finSuccHomeo r (matMulVecCont (Matrix.diagonal d) v) := fun v =>
      Prod.ext (funext fun j => by change (Matrix.diagonal (Fin.init d)).mulVec (Fin.init v) j = (Matrix.diagonal d).mulVec v j.castSucc; simp [Matrix.mulVec_diagonal, Fin.init])
        (by change d (Fin.last r) * v (Fin.last r) = (Matrix.diagonal d).mulVec v (Fin.last r); simp [Matrix.mulVec_diagonal])
    have hnat := intOpenRelCup_natural ((isOpen_finNonzero r).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)
      ((isOpen_finNonzero r).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) fPair hfPair1 hfPair2
      (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r (intStdThomClass r)) (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass)
    have hleft : intTopRelCohomologyMap fPair hfPair1 r (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r (intStdThomClass r)) =
        intMatSign (Matrix.diagonal (Fin.init d)) • intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r (intStdThomClass r) := by
      refine (intTopRelCohomologyMap_comp_eq' (A := finNonzero r ×ˢ Set.univ) (B := finNonzero r ×ˢ Set.univ) (C := finNonzero r) (f := fPair) (g := ⟨Prod.fst, continuous_fst⟩)
        (h := (matMulVecCont (Matrix.diagonal (Fin.init d))).comp ⟨Prod.fst, continuous_fst⟩) (hf := hfPair1) (hg := fun _ h => h.1) (hh := fun p hp => matMulVec_mapsTo_finNonzero hd_init hp.1) (fun _ => rfl) r (intStdThomClass r)).trans ?_
      refine (intTopRelCohomologyMap_comp_eq' (A := finNonzero r ×ˢ Set.univ) (B := finNonzero r) (C := finNonzero r) (f := ⟨Prod.fst, continuous_fst⟩) (g := matMulVecCont (Matrix.diagonal (Fin.init d)))
        (h := (matMulVecCont (Matrix.diagonal (Fin.init d))).comp ⟨Prod.fst, continuous_fst⟩) (hf := fun _ h => h.1) (hg := matMulVec_mapsTo_finNonzero hd_init) (hh := fun p hp => matMulVec_mapsTo_finNonzero hd_init hp.1) (fun _ => rfl) r (intStdThomClass r)).symm.trans ?_
      rw [ih (Fin.init d) hd_init, map_zsmul]
    have hright : intTopRelCohomologyMap fPair hfPair2 1 (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass) =
        (if 0 < d (Fin.last r) then (1 : ℤ) else -1) • intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass := by
      refine (intTopRelCohomologyMap_comp_eq' (A := Set.univ ×ˢ realNonzero) (B := Set.univ ×ˢ realNonzero) (C := realNonzero) (f := fPair) (g := ⟨Prod.snd, continuous_snd⟩)
        (h := (⟨fun t => d (Fin.last r) * t, continuous_const.mul continuous_id⟩ : C(ℝ, ℝ)).comp ⟨Prod.snd, continuous_snd⟩) (hf := hfPair2) (hg := fun _ h => h.2) (hh := fun p hp => mul_ne_zero (hd_all (Fin.last r)) hp.2) (fun _ => rfl) 1 intRealThomClass).trans ?_
      refine (intTopRelCohomologyMap_comp_eq' (A := Set.univ ×ˢ realNonzero) (B := realNonzero) (C := realNonzero) (f := ⟨Prod.snd, continuous_snd⟩) (g := ⟨fun t => d (Fin.last r) * t, continuous_const.mul continuous_id⟩)
        (h := (⟨fun t => d (Fin.last r) * t, continuous_const.mul continuous_id⟩ : C(ℝ, ℝ)).comp ⟨Prod.snd, continuous_snd⟩) (hf := fun _ h => h.2) (hg := fun _ ht => mul_ne_zero (hd_all (Fin.last r)) ht) (hh := fun p hp => mul_ne_zero (hd_all (Fin.last r)) hp.2) (fun _ => rfl) 1 intRealThomClass).symm.trans ?_
      rw [intRealThomClass_scale (hd_all (Fin.last r)), map_zsmul]
    have hsmulL : ∀ (c : ℤ) (a : IntTopRelCohomology ((Fin r → ℝ) × ℝ) (finNonzero r ×ˢ Set.univ) r) (b : IntTopRelCohomology ((Fin r → ℝ) × ℝ) (Set.univ ×ˢ realNonzero) 1),
        intOpenRelCup ((isOpen_finNonzero r).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) (c • a) b = c • intOpenRelCup ((isOpen_finNonzero r).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) a b :=
      fun c a b => congrArg (fun f => f b) (map_zsmul (intOpenRelCup ((isOpen_finNonzero r).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)) c a)
    rw [hleft, hright, map_zsmul, hsmulL, ← mul_smul, mul_comm] at hnat
    have hsign : intMatSign (Matrix.diagonal d) = intMatSign (Matrix.diagonal (Fin.init d)) * (if 0 < d (Fin.last r) then 1 else -1) := by
      have hdet : (Matrix.diagonal d).det = (Matrix.diagonal (Fin.init d)).det * d (Fin.last r) := by simp only [Matrix.det_diagonal, Fin.prod_univ_castSucc, Fin.init]
      simp only [intMatSign, hdet]
      rcases lt_or_gt_of_ne hd_init with hn1 | hp1 <;> rcases lt_or_gt_of_ne (hd_all (Fin.last r)) with hn2 | hp2
      · rw [if_pos (mul_pos_of_neg_of_neg hn1 hn2), if_neg (not_lt.mpr hn1.le), if_neg (not_lt.mpr hn2.le)]; ring
      · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hn1 hp2).le), if_neg (not_lt.mpr hn1.le), if_pos hp2]; ring
      · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hp1 hn2).le), if_pos hp1, if_neg (not_lt.mpr hn2.le)]; ring
      · rw [if_pos (mul_pos hp1 hp2), if_pos hp1, if_pos hp2]; ring
    change intTopRelCohomologyMap _ _ (r + 1) (intTopRelCohomologyMap ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩ _ (r + 1) (intProdRealThomIso _ _ _ r (intStdThomClass r))) = _
    refine (intTopRelCohomologyMap_comp_eq' (A := finNonzero (r + 1)) (B := finNonzero (r + 1)) (C := (finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero))
      (f := matMulVecCont (Matrix.diagonal d)) (g := ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩) (h := fPair.comp ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩)
      (hf := matMulVec_mapsTo_finNonzero hd) (hg := fun v hv => (finSuccHomeo_nz r v).mp hv) (hh := fun v hv => (hfPair1.union_union hfPair2) ((finSuccHomeo_nz r v).mp hv))
      (fun v => (hcomm v).symm) (r + 1) _).trans ?_
    refine (intTopRelCohomologyMap_comp_eq' (A := finNonzero (r + 1)) (B := (finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero))
      (C := (finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) (f := ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩) (g := fPair)
      (h := fPair.comp ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩) (hf := fun v hv => (finSuccHomeo_nz r v).mp hv)
      (hg := hfPair1.union_union hfPair2) (hh := fun v hv => (hfPair1.union_union hfPair2) ((finSuccHomeo_nz r v).mp hv)) (fun _ => rfl) (r + 1) _).symm.trans ?_
    rw [intProdRealThomIso_apply, hnat, map_zsmul, ← hsign]; rfl

/-- Every `M ∈ GL_r(ℝ)` multiplies `intStdThomClass r` by `sign(det M)`. -/
theorem gl_action_intStdThomClass {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.det ≠ 0) :
    intTopRelCohomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hM) r (intStdThomClass r) =
      intMatSign M • intStdThomClass r := by
  let P : Matrix (Fin r) (Fin r) ℝ → Prop := fun N => ∀ hN : N.det ≠ 0,
    intTopRelCohomologyMap (matMulVecCont N) (matMulVec_mapsTo_finNonzero hN) r (intStdThomClass r) =
      intMatSign N • intStdThomClass r
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hM (fun d _ => gl_diagonal_action_intStdThomClass d)
    (fun t hdet => ?_) (fun A B hA hB ihA ihB hAB => ?_) hM
  · have hpos : (0 : ℝ) < t.toMatrix.det := by simp [Matrix.TransvectionStruct.toMatrix, Matrix.det_transvection_of_ne t.i t.j t.hij]
    simp only [intMatSign, if_pos hpos, one_smul]
    let H : ContinuousMap.Homotopy (matMulVecCont t.toMatrix) (ContinuousMap.id (Fin r → ℝ)) :=
      { toFun := fun p => (Matrix.transvection t.i t.j ((1 - (p.1 : ℝ)) * t.c)).mulVec p.2
        continuous_toFun := continuous_pi fun i => by
          change Continuous fun p : unitInterval × (Fin r → ℝ) => ∑ j : Fin r, Matrix.transvection t.i t.j ((1 - (p.1 : ℝ)) * t.c) i j * p.2 j
          refine continuous_finsetSum _ fun j _ => ?_
          by_cases hij : i = t.i ∧ j = t.j
          · rcases hij with ⟨rfl, rfl⟩
            have hval : (fun p : unitInterval × (Fin r → ℝ) => Matrix.transvection t.i t.j ((1 - (p.1 : ℝ)) * t.c) t.i t.j * p.2 t.j) =
                fun p => ((1 - (p.1 : ℝ)) * t.c) * p.2 t.j := funext fun p => by simp [Matrix.transvection, Matrix.single, t.hij]
            rw [hval]; exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul ((continuous_apply t.j).comp continuous_snd)
          · have hval : (fun p : unitInterval × (Fin r → ℝ) => Matrix.transvection t.i t.j ((1 - (p.1 : ℝ)) * t.c) i j * p.2 j) =
                fun p => (1 : Matrix (Fin r) (Fin r) ℝ) i j * p.2 j := funext fun p => by
              have hne : ¬(t.i = i ∧ t.j = j) := fun ⟨h1, h2⟩ => hij ⟨h1.symm, h2.symm⟩
              simp [Matrix.transvection, Matrix.single, hne]
            rw [hval]; exact continuous_const.mul ((continuous_apply j).comp continuous_snd)
        map_zero_left := fun v => by simp [matMulVecCont, Matrix.TransvectionStruct.toMatrix]
        map_one_left := fun v => by simp [Matrix.transvection_zero] }
    have hH : ∀ (s : unitInterval) (v : Fin r → ℝ), v ∈ finNonzero r → H (s, v) ∈ finNonzero r := fun s v hv =>
      matMulVec_mapsTo_finNonzero (M := Matrix.transvection t.i t.j ((1 - (s : ℝ)) * t.c))
        (by rw [Matrix.det_transvection_of_ne t.i t.j t.hij]; exact one_ne_zero) hv
    exact (congrArg (fun φ => φ (intStdThomClass r)) (intTopRelCohomologyMap_eq_of_pairHomotopy (A := finNonzero r) (B := finNonzero r)
      (f := matMulVecCont t.toMatrix) (g := ContinuousMap.id (Fin r → ℝ))
      (hf := matMulVec_mapsTo_finNonzero hdet) (hg := fun _ h => h) ⟨H, hH⟩ r)).trans
      (intTopRelCohomologyMap_id' (fun _ => rfl) r _)
  · rw [← intTopRelCohomologyMap_comp_eq' (f := matMulVecCont B) (g := matMulVecCont A) (h := matMulVecCont (A * B))
      (hf := matMulVec_mapsTo_finNonzero hB) (hg := matMulVec_mapsTo_finNonzero hA) (hh := matMulVec_mapsTo_finNonzero hAB)
      (fun v => Matrix.mulVec_mulVec v A B), ihA hA, map_zsmul, ihB hB, smul_smul, intMatSign_mul hA hB]

/-- Every matrix with `det M = -1` multiplies `intStdThomClass r` by `-1`. -/
theorem reflection_intStdThomClass {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hdet : M.det = -1) :
    intTopRelCohomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero (by rw [hdet]; norm_num)) r (intStdThomClass r) =
      -intStdThomClass r := by
  rw [gl_action_intStdThomClass M (by rw [hdet]; norm_num), intMatSign, hdet, if_neg (by norm_num), neg_one_smul]

/-- Reflection witness in `GL_r(ℝ)` (`r > 0`) negating `intStdThomClass r` nontrivially. -/
theorem reflection_intStdThomClass_witness {r : ℕ} (hr : 0 < r) :
    let M : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (Function.update 1 ⟨0, hr⟩ (-1))
    M.det = -1 ∧ intTopRelCohomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero (by
      rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hr⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp)) r (intStdThomClass r) ≠ intStdThomClass r := by
  intro M
  have hdet : M.det = -1 := by rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hr⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  refine ⟨hdet, fun heq => ?_⟩; rw [reflection_intStdThomClass M hdet] at heq
  have h1 := congrArg (intStdThomEquivInt r) heq; rw [map_neg, intStdThomEquivInt_apply_std] at h1; omega

/-- Action of any `ℝ`-linear equivalence `e : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)` on `intStdThomClass r`. -/
theorem linearEquiv_action_intStdThomClass {r : ℕ} (e : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) :
    let M := LinearMap.toMatrix' (e : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    intTopRelCohomologyMap (A := finNonzero r) (B := finNonzero r)
      ⟨e, (matMulVecCont M).continuous.congr fun v => congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' (e : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)))) v⟩
      (fun v hv h0 => hv (e.injective (by simpa using h0))) r (intStdThomClass r) =
      intMatSign M • intStdThomClass r := by
  intro M
  have hM : M.det ≠ 0 := by
    have hinv : M * LinearMap.toMatrix' (e.symm : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) = 1 := by
      rw [← LinearMap.toMatrix'_comp, show (e : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)).comp (e.symm : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) = LinearMap.id by ext v; simp]
      exact LinearMap.toMatrix'_id
    intro h0; have := congrArg Matrix.det hinv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  exact (intTopRelCohomologyMap_congr (fun v => (congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' (e : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)))) v).symm) r _).trans
    (gl_action_intStdThomClass M hM)

/-! ### 3. Complex `GL_r(ℂ)` Positive Orientation and Complex Conjugation -/

/-- Nonzero vectors in `ℂ^r`. -/
def complexNonzero (r : ℕ) : Set (Fin r → ℂ) := {z | z ≠ 0}
lemma isOpen_complexNonzero (r : ℕ) : IsOpen (complexNonzero r) := isOpen_ne
/-- Canonical `ℝ`-linear equivalence `ℂ^r ≃ₗ[ℝ] ℝ^{2r}` (`z_j ↦ (Re z_j, Im z_j)`). -/
def complexEquivReal2 (r : ℕ) : (Fin r → ℂ) ≃ₗ[ℝ] (Fin (2 * r) → ℝ) where
  toFun z k := if k.1 % 2 = 0 then (z ⟨k.1 / 2, by omega⟩).re else (z ⟨k.1 / 2, by omega⟩).im
  invFun v i := ⟨v ⟨2 * i.1, by omega⟩, v ⟨2 * i.1 + 1, by omega⟩⟩
  left_inv z := funext fun i => Complex.ext (by simp [show (2 * i.1) % 2 = 0 by omega, show (2 * i.1) / 2 = i.1 by omega]) (by simp [show (2 * i.1 + 1) / 2 = i.1 by omega])
  right_inv v := funext fun k => by
    by_cases hk : k.1 % 2 = 0
    · simp only [hk, ↓reduceIte]; exact congrArg v (Fin.ext (show 2 * (k.1 / 2) = k.1 by omega))
    · simp only [hk, ↓reduceIte]; exact congrArg v (Fin.ext (show 2 * (k.1 / 2) + 1 = k.1 by omega))
  map_add' _ _ := funext fun k => by by_cases hk : k.1 % 2 = 0 <;> simp [hk]
  map_smul' _ _ := funext fun k => by by_cases hk : k.1 % 2 = 0 <;> simp [hk]
/-- Underlying homeomorphism `ℂ^r ≃ₜ ℝ^{2r}`. -/
def complexHomeoReal2 (r : ℕ) : (Fin r → ℂ) ≃ₜ (Fin (2 * r) → ℝ) where
  toEquiv := (complexEquivReal2 r).toEquiv
  continuous_toFun := continuous_pi fun k => by
    dsimp [complexEquivReal2]; split_ifs
    · exact Complex.continuous_re.comp (continuous_apply _)
    · exact Complex.continuous_im.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun i =>
    ((Complex.continuous_ofReal.comp (continuous_apply (⟨2 * i.1, by omega⟩ : Fin (2 * r)))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * r)))).mul (continuous_const (y := Complex.I)))).congr fun v => by apply Complex.ext <;> simp [complexEquivReal2]
lemma complexHomeoReal2_nz (r : ℕ) (z : Fin r → ℂ) : z ∈ complexNonzero r ↔ complexHomeoReal2 r z ∈ finNonzero (2 * r) :=
  ⟨fun hz h0 => hz ((complexEquivReal2 r).injective (by simpa [complexHomeoReal2] using h0)), fun hv h0 => hv (by simp [complexHomeoReal2, h0])⟩
/-- Canonical integral Thom class `u_r^ℂ ∈ H^{2r}(ℂ^r, ℂ^r \ {0}; ℤ)`. -/
def intComplexStdThomClass (r : ℕ) : IntTopRelCohomology (Fin r → ℂ) (complexNonzero r) (2 * r) :=
  intTopRelCohomologyMap ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩ (fun z hz => (complexHomeoReal2_nz r z).mp hz) (2 * r) (intStdThomClass (2 * r))
/-- Continuous map `z ↦ M *ᵥ z` on `Fin r → ℂ`. -/
def complexMatMulVecCont {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : C(Fin r → ℂ, Fin r → ℂ) :=
  ⟨M.mulVec, continuous_pi fun i => by change Continuous fun z : Fin r → ℂ => ∑ j : Fin r, M i j * z j; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)⟩
lemma complexMatMulVec_mapsTo {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.det ≠ 0) :
    Set.MapsTo (complexMatMulVecCont M) (complexNonzero r) (complexNonzero r) := fun z hz h0 => hz <| by
  have h1 : M⁻¹.mulVec (M.mulVec z) = M⁻¹.mulVec 0 := congrArg M⁻¹.mulVec h0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1

/-- Every `M ∈ GL_r(ℂ)` acts as `+1` on `intComplexStdThomClass r`. -/
theorem glComplex_action_intComplexStdThomClass {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (hM : M.det ≠ 0) :
    intTopRelCohomologyMap (complexMatMulVecCont M) (complexMatMulVec_mapsTo hM) (2 * r) (intComplexStdThomClass r) =
      intComplexStdThomClass r := by
  let P : Matrix (Fin r) (Fin r) ℂ → Prop := fun N => ∀ hN : N.det ≠ 0,
    intTopRelCohomologyMap (complexMatMulVecCont N) (complexMatMulVec_mapsTo hN) (2 * r) (intComplexStdThomClass r) =
      intComplexStdThomClass r
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hM (fun d hd hdet => ?_) (fun t hdet => ?_) (fun A B hA hB ihA ihB hAB => ?_) hM
  · have hd_all : ∀ i, d i ≠ 0 := fun i hi => hd (by rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let γ : Fin r → unitInterval → ℂ := fun i s =>
      (((1 - (s : ℝ)) * ‖d i‖ + (s : ℝ) : ℝ) : ℂ) * Complex.exp ((((1 - (s : ℝ)) * Complex.arg (d i) : ℝ) : ℂ) * Complex.I)
    have hγ_cont : ∀ i, Continuous (γ i) := fun i =>
      (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul continuous_const))
    have hγ_ne : ∀ i s, γ i s ≠ 0 := fun i s => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (by
      by_cases hs : (s : ℝ) = 0
      · simpa [hs] using norm_pos_iff.mpr (hd_all i)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) (norm_nonneg _)) (lt_of_le_of_ne s.2.1 (Ne.symm hs)))))
      (Complex.exp_ne_zero _)
    let H : ContinuousMap.Homotopy (complexMatMulVecCont (Matrix.diagonal d)) (ContinuousMap.id (Fin r → ℂ)) :=
      { toFun := fun ⟨s, z⟩ i => γ i s * z i
        continuous_toFun := continuous_pi fun i => ((hγ_cont i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
        map_zero_left := fun z => funext fun i => by
          simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, complexMatMulVecCont, ContinuousMap.coe_mk, Matrix.mulVec_diagonal]
          rw [Complex.norm_mul_exp_arg_mul_I]
        map_one_left := fun z => funext fun i => by simp [γ] }
    have hH : ∀ (s : unitInterval) (z : Fin r → ℂ), z ∈ complexNonzero r → H (s, z) ∈ complexNonzero r := fun s z hz h0 =>
      hz (funext fun i => (mul_eq_zero.mp (congrFun h0 i)).resolve_left (hγ_ne i s))
    exact (congrArg (fun φ => φ (intComplexStdThomClass r)) (intTopRelCohomologyMap_eq_of_pairHomotopy (A := complexNonzero r) (B := complexNonzero r)
      (f := complexMatMulVecCont (Matrix.diagonal d)) (g := ContinuousMap.id (Fin r → ℂ))
      (hf := complexMatMulVec_mapsTo hdet) (hg := fun _ h => h) ⟨H, hH⟩ (2 * r))).trans
      (intTopRelCohomologyMap_id' (fun _ => rfl) (2 * r) _)
  · let H : ContinuousMap.Homotopy (complexMatMulVecCont t.toMatrix) (ContinuousMap.id (Fin r → ℂ)) :=
      { toFun := fun p => (Matrix.transvection t.i t.j ((((1 - (p.1 : ℝ)) : ℝ) : ℂ) * t.c)).mulVec p.2
        continuous_toFun := continuous_pi fun i => by
          change Continuous fun p : unitInterval × (Fin r → ℂ) => ∑ j : Fin r, Matrix.transvection t.i t.j ((((1 - (p.1 : ℝ)) : ℝ) : ℂ) * t.c) i j * p.2 j
          refine continuous_finsetSum _ fun j _ => ?_
          by_cases hij : i = t.i ∧ j = t.j
          · rcases hij with ⟨rfl, rfl⟩
            have hval : (fun p : unitInterval × (Fin r → ℂ) => Matrix.transvection t.i t.j ((((1 - (p.1 : ℝ)) : ℝ) : ℂ) * t.c) t.i t.j * p.2 t.j) =
                fun p => ((((1 - (p.1 : ℝ)) : ℝ) : ℂ) * t.c) * p.2 t.j := funext fun p => by simp [Matrix.transvection, Matrix.single, t.hij]
            rw [hval]
            exact ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul continuous_const).mul
              ((continuous_apply t.j).comp continuous_snd)
          · have hval : (fun p : unitInterval × (Fin r → ℂ) => Matrix.transvection t.i t.j ((((1 - (p.1 : ℝ)) : ℝ) : ℂ) * t.c) i j * p.2 j) =
                fun p => (1 : Matrix (Fin r) (Fin r) ℂ) i j * p.2 j := funext fun p => by
              have hne : ¬(t.i = i ∧ t.j = j) := fun ⟨h1, h2⟩ => hij ⟨h1.symm, h2.symm⟩
              simp [Matrix.transvection, Matrix.single, hne]
            rw [hval]; exact continuous_const.mul ((continuous_apply j).comp continuous_snd)
        map_zero_left := fun z => by simp [complexMatMulVecCont, Matrix.TransvectionStruct.toMatrix]
        map_one_left := fun z => by simp [Matrix.transvection_zero] }
    have hH : ∀ (s : unitInterval) (z : Fin r → ℂ), z ∈ complexNonzero r → H (s, z) ∈ complexNonzero r := fun s z hz =>
      complexMatMulVec_mapsTo (M := Matrix.transvection t.i t.j ((((1 - (s : ℝ)) : ℝ) : ℂ) * t.c))
        (by rw [Matrix.det_transvection_of_ne t.i t.j t.hij]; exact one_ne_zero) hz
    exact (congrArg (fun φ => φ (intComplexStdThomClass r)) (intTopRelCohomologyMap_eq_of_pairHomotopy (A := complexNonzero r) (B := complexNonzero r)
      (f := complexMatMulVecCont t.toMatrix) (g := ContinuousMap.id (Fin r → ℂ))
      (hf := complexMatMulVec_mapsTo hdet) (hg := fun _ h => h) ⟨H, hH⟩ (2 * r))).trans
      (intTopRelCohomologyMap_id' (fun _ => rfl) (2 * r) _)
  · rw [← intTopRelCohomologyMap_comp_eq' (f := complexMatMulVecCont B) (g := complexMatMulVecCont A) (h := complexMatMulVecCont (A * B))
      (hf := complexMatMulVec_mapsTo hB) (hg := complexMatMulVec_mapsTo hA) (hh := complexMatMulVec_mapsTo hAB)
      (fun z => Matrix.mulVec_mulVec z A B), ihA hA, ihB hB]

/-- Real `(2r × 2r)` matrix representation of `M : Matrix (Fin r) (Fin r) ℂ` under `complexEquivReal2 r`. -/
def realMatrixOfComplex {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  LinearMap.toMatrix' ((complexEquivReal2 r).toLinearMap.comp ((M.mulVecLin.restrictScalars ℝ).comp (complexEquivReal2 r).symm.toLinearMap))

/-- Every invertible complex matrix has strictly positive real determinant. -/
theorem glComplex_realMatrix_det_pos {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (hM : M.det ≠ 0) :
    0 < (realMatrixOfComplex M).det := by
  have hreal_det : (realMatrixOfComplex M).det ≠ 0 := by
    have hinv : realMatrixOfComplex M * realMatrixOfComplex M⁻¹ = 1 := by
      simp only [realMatrixOfComplex, ← LinearMap.toMatrix'_comp]
      have hid : ((complexEquivReal2 r).toLinearMap.comp ((M.mulVecLin.restrictScalars ℝ).comp (complexEquivReal2 r).symm.toLinearMap)).comp
          ((complexEquivReal2 r).toLinearMap.comp ((M⁻¹.mulVecLin.restrictScalars ℝ).comp (complexEquivReal2 r).symm.toLinearMap)) = LinearMap.id := by
        ext v; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]
      rw [hid, LinearMap.toMatrix'_id]
    intro h0; have := congrArg Matrix.det hinv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have hconj : ∀ z, matMulVecCont (realMatrixOfComplex M) (complexHomeoReal2 r z) = complexHomeoReal2 r (complexMatMulVecCont M z) := fun z => by
    change (realMatrixOfComplex M).mulVec (complexEquivReal2 r z) = complexEquivReal2 r (M.mulVec z)
    have hlin := congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix'
      ((complexEquivReal2 r).toLinearMap.comp ((M.mulVecLin.restrictScalars ℝ).comp (complexEquivReal2 r).symm.toLinearMap)))) (complexEquivReal2 r z)
    exact hlin.trans (by simp)
  have hact := glComplex_action_intComplexStdThomClass M hM
  have h1 : intTopRelCohomologyMap (complexMatMulVecCont M) (complexMatMulVec_mapsTo hM) (2 * r) (intComplexStdThomClass r) =
      intMatSign (realMatrixOfComplex M) • intComplexStdThomClass r := by
    refine (intTopRelCohomologyMap_comp_eq' (A := complexNonzero r) (B := complexNonzero r) (C := finNonzero (2 * r))
      (f := complexMatMulVecCont M) (g := ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
      (h := (matMulVecCont (realMatrixOfComplex M)).comp ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
      (hf := complexMatMulVec_mapsTo hM) (hg := fun z hz => (complexHomeoReal2_nz r z).mp hz)
      (hh := fun z hz => matMulVec_mapsTo_finNonzero hreal_det ((complexHomeoReal2_nz r z).mp hz)) (fun z => (hconj z).symm) (2 * r) (intStdThomClass (2 * r))).trans ?_
    refine (intTopRelCohomologyMap_comp_eq' (A := complexNonzero r) (B := finNonzero (2 * r)) (C := finNonzero (2 * r))
      (f := ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩) (g := matMulVecCont (realMatrixOfComplex M))
      (h := (matMulVecCont (realMatrixOfComplex M)).comp ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
      (hf := fun z hz => (complexHomeoReal2_nz r z).mp hz) (hg := matMulVec_mapsTo_finNonzero hreal_det)
      (hh := fun z hz => matMulVec_mapsTo_finNonzero hreal_det ((complexHomeoReal2_nz r z).mp hz)) (fun _ => rfl) (2 * r) (intStdThomClass (2 * r))).symm.trans ?_
    rw [gl_action_intStdThomClass _ hreal_det, map_zsmul]; rfl
  rw [h1] at hact
  have h2 := congrArg (fun u => intStdThomEquivInt (2 * r) (intTopRelCohomologyMap ⟨(complexHomeoReal2 r).symm, (complexHomeoReal2 r).symm.continuous⟩
    (fun v hv => (complexHomeoReal2_nz r _).mpr (by simpa using hv)) (2 * r) u)) hact
  have hcancel : intTopRelCohomologyMap ⟨(complexHomeoReal2 r).symm, (complexHomeoReal2 r).symm.continuous⟩
      (fun v hv => (complexHomeoReal2_nz r _).mpr (by simpa using hv)) (2 * r) (intComplexStdThomClass r) = intStdThomClass (2 * r) :=
    (intTopRelCohomologyMap_comp_eq' (h := ContinuousMap.id _) (hh := fun _ h => h) (fun v => (complexHomeoReal2 r).apply_symm_apply v) (2 * r) _).trans
      (intTopRelCohomologyMap_id' (fun _ => rfl) (2 * r) _)
  rw [map_zsmul, hcancel, map_zsmul, intStdThomEquivInt_apply_std, smul_eq_mul, mul_one] at h2
  by_contra hnp; simp only [intMatSign, if_neg hnp] at h2; omega

/-- Coordinatewise complex conjugation multiplies `intComplexStdThomClass r` by `(-1)^r`. -/
theorem intComplexStdThomClass_conj (r : ℕ) :
    intTopRelCohomologyMap (A := complexNonzero r) (B := complexNonzero r)
      ⟨fun z i => star (z i), continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)⟩
      (fun _ hz h0 => hz (funext fun i => star_eq_zero.mp (congrFun h0 i))) (2 * r) (intComplexStdThomClass r) =
      (-1 : ℤ) ^ r • intComplexStdThomClass r := by
  let d : Fin (2 * r) → ℝ := fun k => if k.1 % 2 = 0 then 1 else -1
  have hdet : (Matrix.diagonal d).det = (-1 : ℝ) ^ r := by
    rw [Matrix.det_diagonal]
    have hgen : ∀ n : ℕ, (∏ k : Fin (2 * n), (if k.1 % 2 = 0 then (1 : ℝ) else -1)) = (-1 : ℝ) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (∏ k : Fin (2 * (n + 1)), (if k.1 % 2 = 0 then (1 : ℝ) else -1)) =
            (∏ k : Fin ((2 * n + 1) + 1), (if k.1 % 2 = 0 then (1 : ℝ) else -1)) from
            Fintype.prod_equiv (finCongr (by omega)) _ _ (fun _ => rfl),
          Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, if_pos (by omega : (2 * n) % 2 = 0), if_neg (by omega : ¬(2 * n + 1) % 2 = 0), mul_one, pow_succ]
    exact hgen r
  have hd_ne : (Matrix.diagonal d).det ≠ 0 := by rw [hdet]; exact pow_ne_zero r (by norm_num)
  have hconj : ∀ z, matMulVecCont (Matrix.diagonal d) (complexHomeoReal2 r z) = complexHomeoReal2 r (fun i => star (z i)) := fun z =>
    funext fun k => by
      change (Matrix.diagonal d).mulVec (complexEquivReal2 r z) k = complexEquivReal2 r (fun i => star (z i)) k
      rw [Matrix.mulVec_diagonal]; dsimp [complexEquivReal2, d]; split_ifs <;> simp
  refine (intTopRelCohomologyMap_comp_eq' (A := complexNonzero r) (B := complexNonzero r) (C := finNonzero (2 * r))
    (f := ⟨fun z i => star (z i), continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)⟩)
    (g := ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
    (h := (matMulVecCont (Matrix.diagonal d)).comp ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
    (hf := fun z hz h0 => hz (funext fun i => star_eq_zero.mp (congrFun h0 i)))
    (hg := fun z hz => (complexHomeoReal2_nz r z).mp hz)
    (hh := fun z hz => matMulVec_mapsTo_finNonzero hd_ne ((complexHomeoReal2_nz r z).mp hz)) (fun z => (hconj z).symm) (2 * r) (intStdThomClass (2 * r))).trans ?_
  refine (intTopRelCohomologyMap_comp_eq' (A := complexNonzero r) (B := finNonzero (2 * r)) (C := finNonzero (2 * r))
    (f := ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩) (g := matMulVecCont (Matrix.diagonal d))
    (h := (matMulVecCont (Matrix.diagonal d)).comp ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩)
    (hf := fun z hz => (complexHomeoReal2_nz r z).mp hz) (hg := matMulVec_mapsTo_finNonzero hd_ne)
    (hh := fun z hz => matMulVec_mapsTo_finNonzero hd_ne ((complexHomeoReal2_nz r z).mp hz)) (fun _ => rfl) (2 * r) (intStdThomClass (2 * r))).symm.trans ?_
  rw [gl_action_intStdThomClass _ hd_ne, map_zsmul]
  have hsign : intMatSign (Matrix.diagonal d) = (-1 : ℤ) ^ r := by
    simp only [intMatSign, hdet]
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, if_pos zero_lt_one, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
    · rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, if_neg (by norm_num), pow_succ, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rw [hsign]; rfl

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
