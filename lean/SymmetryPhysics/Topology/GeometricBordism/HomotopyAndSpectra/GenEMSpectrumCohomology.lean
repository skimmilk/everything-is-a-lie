/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.StableProductCohomology
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodComparisonTheorem

/-!
# Mod-2 Cohomology of Generalized EM Kan Spectra: `H^*(genEMKanSpectrum g; 𝔽₂) ≅ freeAFType g`

Constructs the canonical `𝒜`-module isomorphism between the finite-type free graded left
`𝒜`-module `freeAFType g` and `kanSpectrumMod2Cohomology (genEMKanSpectrum g)` for every
multiplicity function `g : ℕ → ℕ`:

1. `genEMFundClass g d i`: coherent degree-`d` fundamental class `ι_{d, i} ∈ H^d(genEMKanSpectrum g; 𝔽₂)`.
2. `genEMFreeAFTypeEval g : AHom (freeAFType g) (kanSpectrumMod2Cohomology (genEMKanSpectrum g))`.
3. `genEMFreeAFTypeEval_bijective`, `genEMFreeAFTypeEvalInv`, and `genEMCohomologyEquivFreeAFType`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism Mod2CapProduct NormalizedCochains SimplicialEM
  SimplicialEMLoop SimplicialEMPathSerre SimplicialHurewicz KanLoop KanHomotopy KanLoopPi
  KanSpectra KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology
  SteenrodCupI TransgressionSS SerreKZ2 HF2Cohomology StableProductCohomology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.GenEMCohomology

/-! ### 1. Cast Helpers, Fundamental Classes, and `genEMFreeAFTypeEval` -/

private def castEMSimp' {a b : ℕ} (h : a = b) : simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b := h ▸ 𝟙 _
private lemma genEMSpaceProj_base (g : ℕ → ℕ) (n d : ℕ) (i : Fin (g d)) : (genEMSpaceProj g n d i).app (op ⦋0⦌) (genEMSpaceBase g n) = simplicialEMBase (ZMod 2) (n + d) := rfl
private lemma castDeg_spec_val (E : KanSpectrum) (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ = d₂) (y : (kanSpectrumMod2Cohomology E).carrier d₁) :
    ((kanSpectrumMod2Cohomology E).castDeg h y).1 n = gradCast (M := ReducedCohomology (E.space n) (E.base n)) (congrArg (· + n) h) (y.1 n) := by subst h; rfl
private lemma castDeg_red_eq (X : SSet.{0}) (x₀ : X _⦋0⦌) {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : (reducedSSetMod2Cohomology X x₀).carrier m₁) :
    (reducedSSetMod2Cohomology X x₀).castDeg h y = gradCast (M := ReducedCohomology X x₀) h y := by subst h; rfl
private lemma reducedSq_gradCast (X : SSet.{0}) (x₀ : X _⦋0⦌) (k : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : ReducedCohomology X x₀ m₁) :
    reducedSq X x₀ m₂ k (gradCast (M := ReducedCohomology X x₀) h y) = gradCast (M := ReducedCohomology X x₀) (congrArg (· + k) h) (reducedSq X x₀ m₁ k y) := by subst h; rfl
private lemma reducedCohomologyMap_gradCast {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : ReducedCohomology Y y₀ m₁) :
    reducedCohomologyMap f hf m₂ (gradCast (M := ReducedCohomology Y y₀) h y) = gradCast (M := ReducedCohomology X x₀) h (reducedCohomologyMap f hf m₁ y) := by subst h; rfl
private lemma reducedActA_gradCast (X : SSet.{0}) (x₀ : X _⦋0⦌) {p m₁ m₂ : ℕ} (h : m₁ = m₂) (a : steenrodDeg p) (y : ReducedCohomology X x₀ m₁) :
    (reducedSSetMod2Cohomology X x₀).actA p m₂ a (gradCast (M := ReducedCohomology X x₀) h y) =
      gradCast (M := ReducedCohomology X x₀) (congrArg (· + p) h) ((reducedSSetMod2Cohomology X x₀).actA p m₁ a y) := by subst h; rfl

/-- Degree-`d` fundamental cohomology class `ι_{d, i} ∈ H^d(genEMKanSpectrum g; 𝔽₂)`. -/
def genEMFundClass (g : ℕ → ℕ) (d : ℕ) (i : Fin (g d)) :
    (kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier d :=
  ⟨fun n => gradCast (M := ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n)) (add_comm n d)
      (reducedCohomologyMap (genEMSpaceProj g n d i) (genEMSpaceProj_base g n d i) (n + d) (emFundClassReduced (n + d))),
   fun n => by
    have hstep_cast : ∀ {a b : ℕ} (h : a = b) (u : ReducedCohomology (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) (a + 1)),
        reducedCohomologyMap (genEMLoopMap g n) (genEMLoopMap_base g n) b
          (loopCohomologyMap (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) b (gradCast (congrArg (· + 1) h) u)) =
        gradCast h (reducedCohomologyMap (genEMLoopMap g n) (genEMLoopMap_base g n) a
          (loopCohomologyMap (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) a u)) := by rintro _ _ rfl _; rfl
    let u1 : ReducedCohomology (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) (n + 1 + d) :=
      reducedCohomologyMap (genEMSpaceProj g (n + 1) d i) (genEMSpaceProj_base g (n + 1) d i) (n + 1 + d) (emFundClassReduced (n + 1 + d))
    change reducedCohomologyMap (genEMLoopMap g n) (genEMLoopMap_base g n) (d + n)
        (loopCohomologyMap (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) (d + n)
          (gradCast (M := ReducedCohomology (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)))
            (show d + (n + 1) = d + n + 1 by omega) (gradCast (add_comm (n + 1) d) u1))) =
      gradCast (add_comm n d) (reducedCohomologyMap (genEMSpaceProj g n d i) (genEMSpaceProj_base g n d i) (n + d) (emFundClassReduced (n + d)))
    rw [gradCast_trans,
      show gradCast (M := ReducedCohomology (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)))
        ((add_comm (n + 1) d).trans (show d + (n + 1) = d + n + 1 by omega)) u1 =
        gradCast (congrArg (· + 1) (add_comm n d)) (gradCast (show n + 1 + d = n + d + 1 by omega) u1) from (gradCast_trans _ _ u1).symm,
      hstep_cast (add_comm n d)]; congr 1
    have hloop_proj : ∀ {a : ℕ} (ha : a = n + d + 1) (p : genEMSpace g (n + 1) ⟶ simplicialEM (ZMod 2) a)
        (hp : p.app (op ⦋0⦌) (genEMSpaceBase g (n + 1)) = simplicialEMBase (ZMod 2) a)
        (hval : ∀ σ : (genEMSpace g n) _⦋n + d⦌, p.app (op ⦋n + d + 1⦌) ((genEMLoopMap g n).app (op ⦋n + d⦌) σ).1 =
            (castEMSimp' ha.symm).app (op ⦋n + d + 1⦌) (((emLoopMap (ZMod 2) (n + d)).app (op ⦋n + d⦌) (σ d i)).1)),
        reducedCohomologyMap (genEMLoopMap g n) (genEMLoopMap_base g n) (n + d)
          (loopCohomologyMap (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) (n + d) (gradCast ha (reducedCohomologyMap p hp a (emFundClassReduced a)))) =
        reducedCohomologyMap (genEMSpaceProj g n d i) (genEMSpaceProj_base g n d i) (n + d)
          (reducedCohomologyMap (emLoopMap (ZMod 2) (n + d)) (emLoopMap_base (ZMod 2) (n + d)) (n + d)
            (loopCohomologyMap (simplicialEM (ZMod 2) (n + d + 1)) (simplicialEMBase (ZMod 2) (n + d + 1)) (n + d) (emFundClassReduced (n + d + 1)))) := by
      rintro _ rfl p hp hval; change reducedCohomologyMk _ _ (n + d) _ = reducedCohomologyMk _ _ (n + d) _
      congr 1; apply Subtype.ext; funext σ
      exact congrArg (fun α : (simplicialEM (ZMod 2) (n + d + 1)) _⦋n + d + 1⦌ => (emFundCocycleReduced (n + d + 1)).1 α) (hval σ)
    rw [hloop_proj (show n + 1 + d = n + d + 1 by omega) (genEMSpaceProj g (n + 1) d i) (genEMSpaceProj_base g (n + 1) d i) (fun _ => rfl),
      emLoopMap_fundClass (n + d)]⟩

/-- Canonical `𝒜`-module homomorphism `freeAFType g ⟶ H^*(genEMKanSpectrum g; 𝔽₂)`. -/
def genEMFreeAFTypeEval (g : ℕ → ℕ) :
    AHom (freeAFType g) (kanSpectrumMod2Cohomology (genEMKanSpectrum g)) :=
  (freeAFTypeHomEquiv g (kanSpectrumMod2Cohomology (genEMKanSpectrum g))).symm (genEMFundClass g)

/-! ### 2. High-Tail Vanishing and Levelwise `𝒜`-Action Compatibility -/

private lemma em_isEdgeConnected (m : ℕ) (hm : 1 ≤ m) :
    IsEdgeConnected (simplicialEM (ZMod 2) m) (simplicialEMBase (ZMod 2) m) :=
  isEdgeConnected_of_kanPi_zero (kanPi_simplicialEM_ne (ZMod 2) (by omega))
private lemma em_cohomology_vanish (m q : ℕ) (hq0 : 0 < q) (hqm : q < m) :
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) m) q) :=
  (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
    (hurewicz_cohomology_vanish (ZMod 2) (simplicialEMBase (ZMod 2) m) hq0 hqm
      fun k hk => kanPi_simplicialEM_ne (ZMod 2) (by omega))
private lemma em_cohomology_finite_stable (m q : ℕ) (hm : 1 ≤ m) (hq : q < 2 * m) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) m) q) := by
  by_cases hq0 : q = 0
  · subst hq0; exact Module.Finite.equiv (cohomologyZeroEquivOfConnected (em_isEdgeConnected m hm)).symm
  · by_cases hqm : q < m
    · have := em_cohomology_vanish m q (by omega) hqm
      exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩
    · have hcast : Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) m) (m + (q - m)) ≃ₗ[ZMod 2]
          Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) m) q := by
        have h : m + (q - m) = q := by omega
        revert h; generalize q - m = r; rintro rfl; exact LinearEquiv.refl (ZMod 2) _
      have : Module.Finite (ZMod 2) (steenrodDeg (q - m)) := Module.Finite.of_basis (admissibleBasis (q - m))
      exact Module.Finite.equiv ((serre_KZ2_stable_equiv m (q - m) (by omega)).trans hcast)

private def genEMHigh (g : ℕ → ℕ) (n t : ℕ) : SSet.{0} where
  obj q := ∀ d : ℕ, Fin (g (t + 1 + d)) → (simplicialEM (ZMod 2) (n + (t + 1 + d))).obj q
  map f := TypeCat.ofHom fun x d i => (simplicialEM (ZMod 2) (n + (t + 1 + d))).map f (x d i)
  map_id q := by ext x d i; exact ConcreteCategory.congr_hom ((simplicialEM (ZMod 2) (n + (t + 1 + d))).map_id q) (x d i)
  map_comp f g' := by ext x d i; exact ConcreteCategory.congr_hom ((simplicialEM (ZMod 2) (n + (t + 1 + d))).map_comp f g') (x d i)
private def genEMHighBase (g : ℕ → ℕ) (n t : ℕ) : (genEMHigh g n t) _⦋0⦌ := fun d _ => simplicialEMBase (ZMod 2) (n + (t + 1 + d))
private def genEMHighProj (g : ℕ → ℕ) (n t d : ℕ) (j : Fin (g (t + 1 + d))) :
    genEMHigh g n t ⟶ simplicialEM (ZMod 2) (n + (t + 1 + d)) where
  app _ := TypeCat.ofHom fun x => x d j
  naturality _ _ _ := rfl
private instance genEMHigh_kanComplex (g : ℕ → ℕ) (n t : ℕ) : SSet.KanComplex (genEMHigh g n t) := by
  rw [SSet.KanComplex.iff]; intro k i f hf
  have hcomp : ∀ d (j : Fin (g (t + 1 + d))), ∃ w : Δ[k + 1] ⟶ simplicialEM (ZMod 2) (n + (t + 1 + d)),
      Λ[k + 1, i].ι ≫ w = hf.desc ≫ genEMHighProj g n t d j := fun d j => by
    obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ genEMHighProj g n t d j); exact ⟨w, hw.symm⟩
  choose w hw using hcomp
  refine ⟨{ app := fun q => TypeCat.ofHom fun σ d j => (w d j).app q σ
            naturality := fun _ _ φ => by ext σ; funext d j; exact ConcreteCategory.congr_hom ((w d j).naturality φ) σ },
    fun r hr => ?_⟩
  ext q σ; funext d j
  have h1 : SSet.stdSimplex.δ r ≫ w d j = f r hr ≫ genEMHighProj g n t d j := by
    rw [← SSet.horn.ι_ι i r hr, Category.assoc, hw d j, ← Category.assoc, hf.ι_desc r hr]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 q) σ
private lemma genEMHigh_kanPi_subsingleton (g : ℕ → ℕ) (n t k : ℕ) (hk : k ≤ t + n) :
    Subsingleton (kanPi (genEMHigh g n t) (genEMHighBase g n t) k) := by
  refine ⟨fun a b => ?_⟩; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨s', rfl⟩ := Quot.exists_rep b
  have hcomp : ∀ d (j : Fin (g (t + 1 + d))), Nonempty (SSet.RelativeMorphism.Homotopy
      (ptSimplexMap (genEMHighProj g n t d j) (y₀ := simplicialEMBase (ZMod 2) (n + (t + 1 + d))) rfl s)
      (ptSimplexMap (genEMHighProj g n t d j) (y₀ := simplicialEMBase (ZMod 2) (n + (t + 1 + d))) rfl s')) := fun d j => by
    have hsub := kanPi_simplicialEM_ne (ZMod 2) (k := k) (m := n + (t + 1 + d)) (by omega)
    have hcoh := congrArg (simplicialEM_relRepresentability (ZMod 2) Δ[k] ∂Δ[k] (n + (t + 1 + d)))
      (hsub.elim (kanPiMk (ptSimplexMap (genEMHighProj g n t d j) (y₀ := simplicialEMBase (ZMod 2) (n + (t + 1 + d))) rfl s))
        (kanPiMk (ptSimplexMap (genEMHighProj g n t d j) (y₀ := simplicialEMBase (ZMod 2) (n + (t + 1 + d))) rfl s')))
    exact (relSimplicialHomotopic_simplicialEM_iff (ZMod 2) ∂Δ[k] (n + (t + 1 + d)) _ _).mpr (by
      have h' := QuotientAddGroup.eq.mp hcoh; rwa [neg_add_eq_sub] at h')
  exact Quot.sound ⟨{
    h := { app := fun q => TypeCat.ofHom fun σ d j => (Nonempty.some (hcomp d j)).h.app q σ
           naturality := fun _ _ φ => by ext σ; funext d j; exact ConcreteCategory.congr_hom ((Nonempty.some (hcomp d j)).h.naturality φ) σ }
    h₀ := by ext q σ; funext d j; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d j)).h₀ q) σ
    h₁ := by ext q σ; funext d j; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d j)).h₁ q) σ
    rel := by ext q σ; funext d j; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d j)).rel q) σ }⟩

private lemma seqLoopActA_level_monomial (E : KanSpectrum) (n : ℕ) (I : List ℕ) (q : ℕ)
    (u : (kanSpectrumMod2Cohomology E).carrier q) :
    ((kanSpectrumMod2Cohomology E).actA I.sum q ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ u).1 n =
      gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + I.sum = (q + I.sum) + n by omega)
        ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA I.sum (q + n)
          ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ (u.1 n)) := by
  induction I generalizing q with
  | nil =>
    exact (congrArg (fun z => z.1 n) ((kanSpectrumMod2Cohomology E).actA_one q u)).trans
      ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA_one (q + n) (u.1 n)).symm
  | cons k L ih =>
    let un : (reducedSSetMod2Cohomology (E.space n) (E.base n)).carrier (q + n) := u.1 n
    let w : ReducedCohomology (E.space n) (E.base n) ((q + n) + L.sum) :=
      (reducedSSetMod2Cohomology (E.space n) (E.base n)).actA L.sum (q + n) ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ un
    have hseq := congrArg (fun z => z.1 n) ((kanSpectrumMod2Cohomology E).actA_mul_cast k L.sum q
      ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ u)
    have hred := (reducedSSetMod2Cohomology (E.space n) (E.base n)).actA_mul_cast k L.sum (q + n)
      ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ un
    have hsq_seq : ∀ y : (kanSpectrumMod2Cohomology E).carrier (q + L.sum),
        ((kanSpectrumMod2Cohomology E).actA k (q + L.sum) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ y).1 n =
          gradCast (M := ReducedCohomology (E.space n) (E.base n)) (by omega)
            (reducedSq (E.space n) (E.base n) ((q + L.sum) + n) k (y.1 n)) :=
      fun y => congrArg (fun z => z.1 n) (gradedAModuleOfSq_actSq _ _ _ _ k (q + L.sum) y)
    have hsq_red : ∀ y : (reducedSSetMod2Cohomology (E.space n) (E.base n)).carrier ((q + n) + L.sum),
        (reducedSSetMod2Cohomology (E.space n) (E.base n)).actA k ((q + n) + L.sum) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ y =
          reducedSq (E.space n) (E.base n) ((q + n) + L.sum) k y :=
      fun y => gradedAModuleOfSq_actSq _ _ _ _ k ((q + n) + L.sum) y
    have hstep1 : (((kanSpectrumMod2Cohomology E).actA (k + L.sum) q
        ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ u).1 n) =
        gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + L.sum + k = (q + (k + L.sum)) + n by omega)
          (reducedSq (E.space n) (E.base n) ((q + n) + L.sum) k w) := by
      refine hseq.trans ((castDeg_spec_val E n _ _).trans ?_)
      rw [hsq_seq, ih q u]
      change gradCast (M := ReducedCohomology (E.space n) (E.base n)) _
          (gradCast (M := ReducedCohomology (E.space n) (E.base n)) _
            (reducedSq (E.space n) (E.base n) ((q + L.sum) + n) k
              (gradCast (M := ReducedCohomology (E.space n) (E.base n)) _ w))) = _
      rw [reducedSq_gradCast (E.space n) (E.base n) k, gradCast_trans, gradCast_trans]
    have hstep2 : gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + (k + L.sum) = (q + (k + L.sum)) + n by omega)
        ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA (k + L.sum) (q + n)
          ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ un) =
        gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + L.sum + k = (q + (k + L.sum)) + n by omega)
          (reducedSq (E.space n) (E.base n) ((q + n) + L.sum) k w) := by
      rw [hred, castDeg_red_eq (E.space n) (E.base n), hsq_red, gradCast_trans]
    exact hstep1.trans hstep2.symm

private lemma seqLoopActA_level (E : KanSpectrum) (n p q : ℕ) (a : steenrodDeg p)
    (u : (kanSpectrumMod2Cohomology E).carrier q) :
    ((kanSpectrumMod2Cohomology E).actA p q a u).1 n =
      gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + p = (q + p) + n by omega)
        ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA p (q + n) a (u.1 n)) := by
  let un : (reducedSSetMod2Cohomology (E.space n) (E.base n)).carrier (q + n) := u.1 n
  let L₁ : steenrodDeg p →ₗ[ZMod 2] ReducedCohomology (E.space n) (E.base n) ((q + p) + n) :=
    { toFun := fun b => ((kanSpectrumMod2Cohomology E).actA p q b u).1 n
      map_add' := fun b₁ b₂ => congrArg (fun (z : (kanSpectrumMod2Cohomology E).carrier (q + p)) => z.1 n)
        (show _ = (kanSpectrumMod2Cohomology E).actA p q b₁ u + (kanSpectrumMod2Cohomology E).actA p q b₂ u by rw [map_add, LinearMap.add_apply])
      map_smul' := fun r b => congrArg (fun (z : (kanSpectrumMod2Cohomology E).carrier (q + p)) => z.1 n)
        (show _ = r • (kanSpectrumMod2Cohomology E).actA p q b u by rw [map_smul, LinearMap.smul_apply]) }
  let L₂ : steenrodDeg p →ₗ[ZMod 2] ReducedCohomology (E.space n) (E.base n) ((q + p) + n) :=
    (gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + p = (q + p) + n by omega)).toLinearMap.comp
      ((LinearMap.applyₗ un).comp ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA p (q + n)))
  change L₁ a = L₂ a; refine LinearMap.congr_fun ((admissibleBasis p).ext fun I => ?_) a
  have hI : (admissibleBasis p I).1 = sqMonomial I.1 := by unfold admissibleBasis; rw [Module.Basis.mk_apply]
  have haux : ∀ {p₁ p₂ : ℕ} (hp : p₁ = p₂) (b₁ : steenrodDeg p₁) (b₂ : steenrodDeg p₂), b₁.1 = b₂.1 →
      (((kanSpectrumMod2Cohomology E).actA p₁ q b₁ u).1 n =
        gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + p₁ = (q + p₁) + n by omega)
          ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA p₁ (q + n) b₁ (u.1 n))) →
      (((kanSpectrumMod2Cohomology E).actA p₂ q b₂ u).1 n =
        gradCast (M := ReducedCohomology (E.space n) (E.base n)) (show (q + n) + p₂ = (q + p₂) + n by omega)
          ((reducedSSetMod2Cohomology (E.space n) (E.base n)).actA p₂ (q + n) b₂ (u.1 n))) := by
    rintro _ _ rfl b₁ b₂ hb h1; rw [← Subtype.ext hb]; exact h1
  exact haux I.2.2 ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ (admissibleBasis p I) hI.symm
    (seqLoopActA_level_monomial E n I.1 q u)
private lemma reducedCohomologyMap_actA {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (p q : ℕ) (a : steenrodDeg p) (y : ReducedCohomology Y y₀ q) :
    reducedCohomologyMap f hf (q + p) ((reducedSSetMod2Cohomology Y y₀).actA p q a y) =
      (reducedSSetMod2Cohomology X x₀).actA p q a (reducedCohomologyMap f hf q y) :=
  (gradedAModuleHomOfSq (reducedCohomologyMap f hf) (fun m k u => reducedCohomologyMap_sq f hf m k u) :
    AHom (reducedSSetMod2Cohomology Y y₀) (reducedSSetMod2Cohomology X x₀)).map_actA p q a y
private def emLevelEvalLin (k m : ℕ) :
    steenrodDeg k →ₗ[ZMod 2] ReducedCohomology (simplicialEM (ZMod 2) m) (simplicialEMBase (ZMod 2) m) (m + k) where
  toFun a := gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) m) (simplicialEMBase (ZMod 2) m))
    (add_comm k m) ((emSteenrodEval.toFun k a).1 m)
  map_add' a b := (congrArg (fun c : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier k =>
    gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) m) (simplicialEMBase (ZMod 2) m))
      (add_comm k m) (c.1 m)) (map_add (emSteenrodEval.toFun k) a b)).trans (map_add _ _ _)
  map_smul' r a := (congrArg (fun c : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier k =>
    gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) m) (simplicialEMBase (ZMod 2) m))
      (add_comm k m) (c.1 m)) (map_smul (emSteenrodEval.toFun k) r a)).trans (map_smul _ r _)

private lemma emLevelEvalLin_bijective (k m : ℕ) (hkm : k < m) : Function.Bijective (emLevelEvalLin k m) := by
  let K := simplicialEM (ZMod 2) m; let k0 := simplicialEMBase (ZMod 2) m
  let ιm : (reducedSSetMod2Cohomology K k0).carrier m := emFundClassReduced m
  let e1 : ReducedCohomology K k0 (m + k) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology K (m + k) :=
    (LinearEquiv.ofBijective (reducedToAbs K k0 (m + k)) (reducedToAbs_bijective_of_pos K k0 (by omega))).trans
      (ssetCohomologyEquiv K (m + k)).symm
  have hcomp : ∀ a : steenrodDeg k, e1 (emLevelEvalLin k m a) = serre_KZ2_stable_equiv m k hkm a := by
    intro a; change (e1.toLinearMap.comp (emLevelEvalLin k m)) a = (serre_KZ2_stable_equiv m k hkm).toLinearMap a
    refine LinearMap.congr_fun ((admissibleBasis k).ext fun I => ?_) a
    rw [LinearEquiv.coe_toLinearMap, serre_KZ2_stable_equiv_basis m k hkm I]
    have hI : (admissibleBasis k I).1 = sqMonomial I.1 := by unfold admissibleBasis; rw [Module.Basis.mk_apply]
    have hsq_list : ∀ (L : List ℕ),
        (ssetCohomologyEquiv K (m + L.sum)).symm (reducedToAbs K k0 (m + L.sum)
          ((reducedSSetMod2Cohomology K k0).actA L.sum m ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ ιm)) =
        ssetSqList K L m (emFundClass m) := by
      intro L; induction L with
      | nil => exact (congrArg (fun z => (ssetCohomologyEquiv K m).symm (reducedToAbs K k0 m z))
          ((reducedSSetMod2Cohomology K k0).actA_one m ιm))
      | cons r L ih =>
        have hmul := (reducedSSetMod2Cohomology K k0).actA_mul_cast r L.sum m ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ ιm
        have hsq : ∀ y : (reducedSSetMod2Cohomology K k0).carrier (m + L.sum),
            (reducedSSetMod2Cohomology K k0).actA r (m + L.sum) ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ y = reducedSq K k0 (m + L.sum) r y :=
          fun y => gradedAModuleOfSq_actSq _ _ _ _ r (m + L.sum) y
        have hcast_mod2 : ∀ {a b : ℕ} (h : a = b) (y : ReducedCohomology K k0 a),
            (ssetCohomologyEquiv K b).symm (reducedToAbs K k0 b (gradCast (M := ReducedCohomology K k0) h y)) =
              Mod2CapProduct.cohomologyCast K h ((ssetCohomologyEquiv K a).symm (reducedToAbs K k0 a y)) := by rintro _ _ rfl _; rfl
        change (ssetCohomologyEquiv K (m + (r + L.sum))).symm (reducedToAbs K k0 (m + (r + L.sum))
          ((reducedSSetMod2Cohomology K k0).actA (r + L.sum) m ⟨sqGen r * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg r) (sqMonomial_mem_steenrodDeg L)⟩ ιm)) =
          Mod2CapProduct.cohomologyCast K (by omega) (ssetSq K (m + L.sum) r (ssetSqList K L m (emFundClass m)))
        rw [hmul, castDeg_red_eq K k0, hsq, hcast_mod2]; congr 1
        let v : ReducedCohomology K k0 (m + L.sum) := (reducedSSetMod2Cohomology K k0).actA L.sum m ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ ιm
        change (ssetCohomologyEquiv K (m + L.sum + r)).symm (reducedToAbs K k0 (m + L.sum + r) (reducedSq K k0 (m + L.sum) r v)) =
          (ssetCohomologyEquiv K (m + L.sum + r)).symm (SteenrodSquares.sq (ssetToFaceComplex K) (m + L.sum) r ((ssetCohomologyEquiv K (m + L.sum)) (ssetSqList K L m (emFundClass m))))
        rw [reducedToAbs_reducedSq K k0 (m + L.sum) r v, ← ih, LinearEquiv.apply_symm_apply]
    have hact_eq : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (a₁ : steenrodDeg d₁) (a₂ : steenrodDeg d₂), a₁.1 = a₂.1 →
        (ssetCohomologyEquiv K (m + d₂)).symm (reducedToAbs K k0 (m + d₂) (emLevelEvalLin d₂ m a₂)) =
        Mod2CapProduct.cohomologyCast K (congrArg (m + ·) h) ((ssetCohomologyEquiv K (m + d₁)).symm (reducedToAbs K k0 (m + d₁) (emLevelEvalLin d₁ m a₁))) := by
      rintro _ _ rfl a₁ a₂ ha; rw [Subtype.ext ha]; rfl
    refine (hact_eq I.2.2 ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ (admissibleBasis k I) hI.symm).trans
      (congrArg (Mod2CapProduct.cohomologyCast K (congrArg (m + ·) I.2.2)) ?_)
    let u0 : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier 0 := emSpectrumFundClass
    change (ssetCohomologyEquiv K (m + I.1.sum)).symm (reducedToAbs K k0 (m + I.1.sum) (gradCast (M := ReducedCohomology K k0) (add_comm I.1.sum m)
        (((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).castDeg (zero_add I.1.sum)
          ((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).actA I.1.sum 0 ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ u0)).1 m))) = _
    rw [castDeg_spec_val (emKanSpectrum (ZMod 2)) m, seqLoopActA_level_monomial (emKanSpectrum (ZMod 2)) m I.1 0 u0]
    let w : ReducedCohomology K k0 (m + I.1.sum) := (reducedSSetMod2Cohomology K k0).actA I.1.sum m ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ ιm
    have hw : gradCast (M := ReducedCohomology K k0) (add_comm I.1.sum m) (gradCast (M := ReducedCohomology K k0) (congrArg (· + m) (zero_add I.1.sum))
        (gradCast (M := ReducedCohomology K k0) (show (0 + m) + I.1.sum = (0 + I.1.sum) + m by omega)
          ((reducedSSetMod2Cohomology K k0).actA I.1.sum (0 + m) ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩
            (gradCast (M := ReducedCohomology K k0) (zero_add m).symm ιm)))) = w := by
      rw [reducedActA_gradCast K k0]; exact (gradCast_trans _ _ _).trans ((gradCast_trans _ _ _).trans (gradCast_trans _ _ _))
    exact (congrArg (fun z => (ssetCohomologyEquiv K (m + I.1.sum)).symm (reducedToAbs K k0 (m + I.1.sum) z)) hw).trans (hsq_list I.1)
  exact (Function.Bijective.of_comp_iff' e1.bijective _).mp
    (by have : (⇑e1 ∘ ⇑(emLevelEvalLin k m)) = ⇑(serre_KZ2_stable_equiv m k hkm) := funext hcomp
        rw [this]; exact (serre_KZ2_stable_equiv m k hkm).bijective)

/-! ### 3. Levelwise Splitting, Bijectivity, and Main Theorem -/

private def castEMObj {a b : ℕ} (h : a = b) (q : SimplexCategoryᵒᵖ)
    (x : (simplicialEM (ZMod 2) a).obj q) : (simplicialEM (ZMod 2) b).obj q := h ▸ x
private lemma castEMObj_map {a b : ℕ} (h : a = b) {q₁ q₂ : SimplexCategoryᵒᵖ} (φ : q₁ ⟶ q₂)
    (x : (simplicialEM (ZMod 2) a).obj q₁) :
    (simplicialEM (ZMod 2) b).map φ (castEMObj h q₁ x) = castEMObj h q₂ ((simplicialEM (ZMod 2) a).map φ x) := by subst h; rfl
private lemma castEMObj_base {a b : ℕ} (h : a = b) :
    castEMObj h (op ⦋0⦌) (simplicialEMBase (ZMod 2) a) = simplicialEMBase (ZMod 2) b := by subst h; rfl

private lemma genEMLowSum_bijective (g : ℕ → ℕ) (t n N : ℕ) (htn : t < n)
    (eIdx : (Σ d : Fin (t + 1), Fin (g d.1)) ≃ Fin N) :
    Function.Bijective (fun v : ∀ r : Fin N,
        ReducedCohomology (simplicialEM (ZMod 2) (n + (eIdx.symm r).1.1))
          (simplicialEMBase (ZMod 2) (n + (eIdx.symm r).1.1)) (t + n) =>
      ∑ r : Fin N, reducedCohomologyMap (genEMSpaceProj g n (eIdx.symm r).1.1 (eIdx.symm r).2)
        (genEMSpaceProj_base g n _ _) (t + n) (v r)) := by
  let F : Fin N → SSet.{0} := fun r => simplicialEM (ZMod 2) (n + (eIdx.symm r).1.1)
  let f₀ : ∀ r, (F r) _⦋0⦌ := fun r => simplicialEMBase (ZMod 2) (n + (eIdx.symm r).1.1)
  let Low := finProdSSet N F; let low₀ := finProdBase N f₀
  let High := genEMHigh g n t; let high₀ := genEMHighBase g n t
  let p₀ : (Low ⊗ High) _⦋0⦌ := (low₀, high₀)
  let fromFn (q : SimplexCategoryᵒᵖ) (p : Low.obj q × High.obj q) (d : ℕ) (i : Fin (g d)) :
      (simplicialEM (ZMod 2) (n + d)).obj q :=
    if hd : d ≤ t then
      castEMObj (congrArg (n + ·) (congrArg (fun u => u.1.1) (eIdx.symm_apply_apply ⟨⟨d, Nat.lt_succ_of_le hd⟩, i⟩))) q
        ((finProdProj N (eIdx ⟨⟨d, Nat.lt_succ_of_le hd⟩, i⟩)).app q p.1)
    else
      have hdt : t + 1 + (d - (t + 1)) = d := by omega
      castEMObj (congrArg (n + ·) hdt) q (p.2 (d - (t + 1)) (hdt.symm ▸ i))
  let toProd : genEMSpace g n ⟶ Low ⊗ High :=
    { app := fun q => TypeCat.ofHom fun x =>
        (finProdMk N q (fun r => x (eIdx.symm r).1.1 (eIdx.symm r).2), fun d i => x (t + 1 + d) i)
      naturality := fun _ _ φ => by ext x; exact Prod.ext (finProdMk_nat N φ _) rfl }
  let fromProd : Low ⊗ High ⟶ genEMSpace g n :=
    { app := fun q => TypeCat.ofHom fun p => fromFn q p
      naturality := fun q₁ q₂ φ => by
        ext ⟨p₁, p₂⟩; funext d i
        change fromFn q₂ (Low.map φ p₁, High.map φ p₂) d i = (simplicialEM (ZMod 2) (n + d)).map φ (fromFn q₁ (p₁, p₂) d i)
        dsimp only [fromFn]; split_ifs with hd
        · rw [castEMObj_map]; congr 1
          exact ConcreteCategory.congr_hom ((finProdProj N (eIdx ⟨⟨d, Nat.lt_succ_of_le hd⟩, i⟩)).naturality φ) p₁
        · rw [castEMObj_map]; rfl }
  have hto_base : toProd.app (op ⦋0⦌) (genEMSpaceBase g n) = p₀ := by
    refine Prod.ext ?_ rfl
    change finProdMk N (op ⦋0⦌) (fun r => genEMSpaceBase g n (eIdx.symm r).1.1 (eIdx.symm r).2) = low₀
    conv_rhs => rw [← finProdProj_mk N (op ⦋0⦌) low₀]
    congr 1; funext r; exact (finProdProj_base N f₀ r).symm
  have hfrom_base : fromProd.app (op ⦋0⦌) p₀ = genEMSpaceBase g n := by
    funext d i; change fromFn (op ⦋0⦌) (low₀, high₀) d i = _; dsimp only [fromFn]
    split_ifs with hd
    · rw [finProdProj_base N f₀]; exact castEMObj_base _
    · exact castEMObj_base _
  have htf : toProd ≫ fromProd = 𝟙 (genEMSpace g n) := by
    ext q x; funext d i
    change fromFn q (finProdMk N q (fun r => x (eIdx.symm r).1.1 (eIdx.symm r).2), fun d' j => x (t + 1 + d') j) d i = x d i
    dsimp only [fromFn]; split_ifs with hd
    · rw [finProdMk_proj]
      have h1 : ∀ (u v : Σ d : Fin (t + 1), Fin (g d.1)) (h : u = v),
          castEMObj (congrArg (n + ·) (congrArg (fun w => w.1.1) h)) q (x u.1.1 u.2) = x v.1.1 v.2 := by
        rintro u _ rfl; rfl
      exact h1 _ ⟨⟨d, Nat.lt_succ_of_le hd⟩, i⟩ (eIdx.symm_apply_apply _)
    · have h1 : ∀ {a b : ℕ} (h : a = b) (j : Fin (g b)),
          castEMObj (congrArg (n + ·) h) q (x a (h.symm ▸ j)) = x b j := by rintro _ _ rfl _; rfl
      exact h1 (show t + 1 + (d - (t + 1)) = d by omega) i
  have hft : fromProd ≫ toProd = 𝟙 (Low ⊗ High) := by
    refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun ⟨p₁, p₂⟩ => Prod.ext ?_ ?_)
    · change finProdMk N q (fun r => fromFn q (p₁, p₂) (eIdx.symm r).1.1 (eIdx.symm r).2) = p₁
      conv_rhs => rw [← finProdProj_mk N q p₁]
      congr 1; funext r
      dsimp only [fromFn]; rw [dif_pos (Nat.le_of_lt_succ (eIdx.symm r).1.2)]
      have h1 : ∀ (r' : Fin N) (h : eIdx.symm r' = eIdx.symm r),
          castEMObj (congrArg (n + ·) (congrArg (fun w => w.1.1) h)) q ((finProdProj N r').app q p₁) =
            (finProdProj N r).app q p₁ := fun r' h => by cases eIdx.symm.injective h; rfl
      exact h1 (eIdx ⟨(eIdx.symm r).1, (eIdx.symm r).2⟩) (eIdx.symm_apply_apply _)
    · funext d i; change fromFn q (p₁, p₂) (t + 1 + d) i = p₂ d i
      dsimp only [fromFn]; rw [dif_neg (by omega)]
      have h1 : ∀ {a : ℕ} (h : a = d) (j : Fin (g (t + 1 + d))),
          castEMObj (congrArg (n + ·) (congrArg (t + 1 + ·) h)) q
            (p₂ a ((congrArg (t + 1 + ·) h).symm ▸ j)) = p₂ d j := by rintro _ rfl _; rfl
      exact h1 (show t + 1 + d - (t + 1) = d by omega) i
  have hlow_res := finProd_reducedCohomology_bijective (m := t + n) (n := n) f₀ (by omega)
    (fun r => em_isEdgeConnected _ (by omega)) (fun r q hq0 hqn => em_cohomology_vanish _ q hq0 (by omega))
    (fun r q hq => em_cohomology_finite_stable _ q (by omega) (by omega))
  have hhigh_conn : IsEdgeConnected High high₀ := isEdgeConnected_of_kanPi_zero (genEMHigh_kanPi_subsingleton g n t 0 (by omega))
  have hhigh_van : ∀ q, 0 < q → q ≤ t + n → Subsingleton (Mod2CapProduct.Cohomology High q) := fun q hq0 hqle =>
    (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) high₀ hq0 (by omega : q < t + n + 1) fun k hk => genEMHigh_kanPi_subsingleton g n t k (by omega))
  have hhigh_fin : ∀ q ≤ t + n, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology High q) := fun q hq => by
    cases q with
    | zero => exact Module.Finite.equiv (cohomologyZeroEquivOfConnected hhigh_conn).symm
    | succ q' => have := hhigh_van (q' + 1) (Nat.succ_pos q') hq; exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩
  have hsplit := prod_reducedCohomology_add_bijective (m := t + n) (n := n) (by omega) (by omega)
    hlow_res.1 hhigh_conn hlow_res.2.1 (fun q hq0 hqn => hhigh_van q hq0 (by omega)) (hlow_res.2.2.1 (t + n) le_rfl) hhigh_fin
  have hhigh_red0 : Subsingleton (ReducedCohomology High high₀ (t + n)) :=
    letI := hhigh_van (t + n) (by omega) le_rfl
    ((LinearEquiv.ofBijective (reducedToAbs High high₀ (t + n)) (reducedToAbs_bijective_of_pos High high₀ (by omega))).trans
      (ssetCohomologyEquiv High (t + n)).symm).toEquiv.subsingleton
  let eIso : ReducedCohomology (Low ⊗ High) p₀ (t + n) ≃ₗ[ZMod 2] ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n) (t + n) :=
    LinearEquiv.ofLinearMap (reducedCohomologyMap toProd hto_base (t + n)) (reducedCohomologyMap fromProd hfrom_base (t + n))
      (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun α => congrArg (reducedCohomologyMk _ _ (t + n))
        (Subtype.ext (funext fun σ => congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app htf (op ⦋t + n⦌)) σ))))
      (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun α => congrArg (reducedCohomologyMk _ _ (t + n))
        (Subtype.ext (funext fun σ => congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app hft (op ⦋t + n⦌)) σ))))
  let eFst : ReducedCohomology Low low₀ (t + n) ≃ₗ[ZMod 2] ReducedCohomology (Low ⊗ High) p₀ (t + n) :=
    ({ toFun := fun u => (u, 0), invFun := Prod.fst, left_inv := fun _ => rfl,
       right_inv := fun ⟨_, v⟩ => Prod.ext rfl (hhigh_red0.elim 0 v),
       map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm, map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm } :
      ReducedCohomology Low low₀ (t + n) ≃ₗ[ZMod 2] ReducedCohomology Low low₀ (t + n) × ReducedCohomology High high₀ (t + n)).trans
      (LinearEquiv.ofBijective _ hsplit)
  have heq : (fun v : ∀ r : Fin N, ReducedCohomology (F r) (f₀ r) (t + n) =>
        ∑ r : Fin N, reducedCohomologyMap (genEMSpaceProj g n (eIdx.symm r).1.1 (eIdx.symm r).2)
          (genEMSpaceProj_base g n _ _) (t + n) (v r)) =
      fun v => eIso (eFst (∑ r : Fin N,
        reducedCohomologyMap (finProdProj N r) (finProdProj_base N f₀ r) (t + n) (v r))) := by
    funext v
    change _ = reducedCohomologyMap toProd hto_base (t + n)
      (reducedCohomologyMap (x₀ := p₀) (y₀ := low₀) (fst Low High) rfl (t + n)
          (∑ r : Fin N, reducedCohomologyMap (finProdProj N r) (finProdProj_base N f₀ r) (t + n) (v r)) +
        reducedCohomologyMap (x₀ := p₀) (y₀ := high₀) (snd Low High) rfl (t + n) 0)
    rw [map_zero, add_zero, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hproj : toProd ≫ fst Low High ≫ finProdProj N r = genEMSpaceProj g n (eIdx.symm r).1.1 (eIdx.symm r).2 := by
      ext q σ; exact finProdMk_proj N q _ r
    refine Submodule.Quotient.induction_on _ (v r) fun α =>
      congrArg (reducedCohomologyMk _ _ (t + n)) (Subtype.ext (funext fun σ =>
        congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op ⦋t + n⦌)) σ).symm))
  rw [heq]; exact (eIso.bijective.comp eFst.bijective).comp (hlow_res.2.2.2 (by omega))

private def genEMLevelEval (g : ℕ → ℕ) (t n : ℕ) :
    (freeAFType g).carrier t →ₗ[ZMod 2] ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n) (t + n) where
  toFun x := ((genEMFreeAFTypeEval g).toFun t x).1 n
  map_add' x y := congrArg (fun c => c.1 n) (map_add ((genEMFreeAFTypeEval g).toFun t) x y)
  map_smul' r x := congrArg (fun c => c.1 n) (map_smul ((genEMFreeAFTypeEval g).toFun t) r x)

private lemma genEMLevelEval_bijective_aux (g : ℕ → ℕ) (t n N : ℕ) (htn : t < n)
    (eIdx : (Σ d : Fin (t + 1), Fin (g d.1)) ≃ Fin N) :
    Function.Bijective (genEMLevelEval g t n) := by
  let eFactor : ∀ r : Fin N, steenrodDeg (t - (eIdx.symm r).1.1) ≃ₗ[ZMod 2]
        ReducedCohomology (simplicialEM (ZMod 2) (n + (eIdx.symm r).1.1))
          (simplicialEMBase (ZMod 2) (n + (eIdx.symm r).1.1)) (t + n) := fun r =>
    (LinearEquiv.ofBijective _ (emLevelEvalLin_bijective (t - (eIdx.symm r).1.1) (n + (eIdx.symm r).1.1) (by omega))).trans
      (gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) (n + (eIdx.symm r).1.1))
        (simplicialEMBase (ZMod 2) (n + (eIdx.symm r).1.1))) (by have := (eIdx.symm r).1.2; omega))
  let toVec : (freeAFType g).carrier t → ∀ r : Fin N,
      ReducedCohomology (simplicialEM (ZMod 2) (n + (eIdx.symm r).1.1))
        (simplicialEMBase (ZMod 2) (n + (eIdx.symm r).1.1)) (t + n) :=
    fun x r => eFactor r (x (eIdx.symm r).1 (eIdx.symm r).2)
  have htoVec_bij : Function.Bijective toVec := by
    refine ⟨fun x₁ x₂ h => funext fun d => funext fun i => ?_, fun v => ?_⟩
    · have h1 := (eFactor (eIdx ⟨d, i⟩)).injective (congrFun h (eIdx ⟨d, i⟩))
      have h2 : ∀ (p q : Σ d : Fin (t + 1), Fin (g d.1)) (hpq : p = q),
          x₁ p.1 p.2 = x₂ p.1 p.2 → x₁ q.1 q.2 = x₂ q.1 q.2 := by rintro p _ rfl; exact id
      exact h2 (eIdx.symm (eIdx ⟨d, i⟩)) ⟨d, i⟩ (eIdx.symm_apply_apply _) h1
    · let u : ∀ r : Fin N, steenrodDeg (t - (eIdx.symm r).1.1) := fun r => (eFactor r).symm (v r)
      refine ⟨fun d i => (congrArg (fun p : Σ d : Fin (t + 1), Fin (g d.1) => (steenrodDeg (t - p.1.1) : Type))
          (eIdx.symm_apply_apply ⟨d, i⟩)) ▸ (u (eIdx ⟨d, i⟩)), funext fun r => ?_⟩
      change eFactor r ((congrArg (fun p : Σ d : Fin (t + 1), Fin (g d.1) => (steenrodDeg (t - p.1.1) : Type))
        (eIdx.symm_apply_apply ⟨(eIdx.symm r).1, (eIdx.symm r).2⟩)) ▸ u (eIdx ⟨(eIdx.symm r).1, (eIdx.symm r).2⟩)) = v r
      have h1 : ∀ (r' : Fin N) (h : eIdx.symm r' = eIdx.symm r),
          (congrArg (fun p : Σ d : Fin (t + 1), Fin (g d.1) => (steenrodDeg (t - p.1.1) : Type)) h) ▸ u r' = u r :=
        fun r' h => by cases eIdx.symm.injective h; rfl
      rw [h1 (eIdx ⟨(eIdx.symm r).1, (eIdx.symm r).2⟩) (eIdx.symm_apply_apply _)]
      exact (eFactor r).apply_symm_apply (v r)
  have hdecomp : ⇑(genEMLevelEval g t n) = (fun v => ∑ r : Fin N,
      reducedCohomologyMap (genEMSpaceProj g n (eIdx.symm r).1.1 (eIdx.symm r).2)
        (genEMSpaceProj_base g n _ _) (t + n) (v r)) ∘ toVec := by
    funext x; change genEMLevelEval g t n x = ∑ r : Fin N, _
    conv_lhs => rw [freeAFType_decomp g t x]
    rw [map_sum]; simp_rw [map_sum]; rw [← eIdx.sum_comp, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun ⟨d, i⟩ _ => ?_
    have hterm : ∀ (p : Σ d : Fin (t + 1), Fin (g d.1)) (r : Fin N) (hr : eIdx.symm r = p),
        genEMLevelEval g t n ((freeAFType g).castDeg (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.2))
            ((freeAFType g).actA (t - p.1.1) p.1.1 (x p.1 p.2) (freeAFTypeGen g p.1.1 p.2))) =
        reducedCohomologyMap (genEMSpaceProj g n (eIdx.symm r).1.1 (eIdx.symm r).2) (genEMSpaceProj_base g n _ _) (t + n) (toVec x r) := by
      rintro _ r rfl; let d := (eIdx.symm r).1; let i := (eIdx.symm r).2; let a : steenrodDeg (t - d.1) := x d i
      have hgen_eval : (genEMFreeAFTypeEval g).toFun d.1 (freeAFTypeGen g d.1 i) = genEMFundClass g d.1 i :=
        congrFun (congrFun ((freeAFTypeHomEquiv g (kanSpectrumMod2Cohomology (genEMKanSpectrum g))).apply_symm_apply (genEMFundClass g)) d.1) i
      change ((genEMFreeAFTypeEval g).toFun t ((freeAFType g).castDeg (Nat.add_sub_of_le (Nat.le_of_lt_succ d.2))
          ((freeAFType g).actA (t - d.1) d.1 a (freeAFTypeGen g d.1 i)))).1 n = _
      rw [AHom.map_castDeg, (genEMFreeAFTypeEval g).map_actA, hgen_eval, castDeg_spec_val (genEMKanSpectrum g) n,
        seqLoopActA_level (genEMKanSpectrum g) n (t - d.1) d.1 a (genEMFundClass g d.1 i)]
      let K := simplicialEM (ZMod 2) (n + d.1); let k0 := simplicialEMBase (ZMod 2) (n + d.1)
      let u0 : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier 0 := emSpectrumFundClass
      let ιnd : ReducedCohomology K k0 (n + d.1) := emFundClassReduced (n + d.1)
      have hL : gradCast (M := ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n)) (congrArg (· + n) (Nat.add_sub_of_le (Nat.le_of_lt_succ d.2)))
          (gradCast (M := ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n)) (show (d.1 + n) + (t - d.1) = (d.1 + (t - d.1)) + n by omega)
            ((reducedSSetMod2Cohomology (genEMSpace g n) (genEMSpaceBase g n)).actA (t - d.1) (d.1 + n) a
              (gradCast (M := ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n)) (add_comm n d.1)
                (reducedCohomologyMap (genEMSpaceProj g n d.1 i) (genEMSpaceProj_base g n d.1 i) (n + d.1) ιnd)))) =
          gradCast (M := ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n)) (show n + d.1 + (t - d.1) = t + n by have := d.2; omega)
            (reducedCohomologyMap (genEMSpaceProj g n d.1 i) (genEMSpaceProj_base g n d.1 i) (n + d.1 + (t - d.1))
              ((reducedSSetMod2Cohomology K k0).actA (t - d.1) (n + d.1) a ιnd)) := by
        rw [reducedActA_gradCast _ _ (add_comm n d.1), ← reducedCohomologyMap_actA]
        exact (congrArg (gradCast _) (gradCast_trans _ _ _)).trans (gradCast_trans _ _ _)
      have hR : gradCast (M := ReducedCohomology K k0) (show n + d.1 + (t - d.1) = t + n by have := d.2; omega)
          (gradCast (M := ReducedCohomology K k0) (add_comm (t - d.1) (n + d.1))
            (((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).castDeg (zero_add (t - d.1))
              ((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).actA (t - d.1) 0 a u0)).1 (n + d.1))) =
          gradCast (M := ReducedCohomology K k0) (show n + d.1 + (t - d.1) = t + n by have := d.2; omega)
            ((reducedSSetMod2Cohomology K k0).actA (t - d.1) (n + d.1) a ιnd) := by
        rw [castDeg_spec_val (emKanSpectrum (ZMod 2)) (n + d.1), seqLoopActA_level (emKanSpectrum (ZMod 2)) (n + d.1) (t - d.1) 0 a u0]
        change gradCast (M := ReducedCohomology K k0) _ (gradCast (M := ReducedCohomology K k0) _ (gradCast (M := ReducedCohomology K k0) _
          (gradCast (M := ReducedCohomology K k0) _ ((reducedSSetMod2Cohomology K k0).actA (t - d.1) (0 + (n + d.1)) a
            (gradCast (M := ReducedCohomology K k0) (zero_add (n + d.1)).symm ιnd))))) = _
        rw [reducedActA_gradCast K k0]
        exact (congrArg (gradCast _) (congrArg (gradCast _) (congrArg (gradCast _) (gradCast_trans _ _ _)))).trans
          ((congrArg (gradCast _) (congrArg (gradCast _) (gradCast_trans _ _ _))).trans
            ((congrArg (gradCast _) (gradCast_trans _ _ _)).trans (gradCast_trans _ _ _)))
      exact hL.trans ((reducedCohomologyMap_gradCast (genEMSpaceProj g n d.1 i) (genEMSpaceProj_base g n d.1 i) _ _).symm.trans
        (congrArg (reducedCohomologyMap (genEMSpaceProj g n d.1 i) (genEMSpaceProj_base g n d.1 i) (t + n)) hR.symm))
    exact hterm ⟨d, i⟩ (eIdx ⟨d, i⟩) (eIdx.symm_apply_apply ⟨d, i⟩)
  rw [hdecomp]; exact (genEMLowSum_bijective g t n N htn eIdx).comp htoVec_bij

/-- **Cohomology of `genEMKanSpectrum g` (`H^*(genEMKanSpectrum g; 𝔽₂) ≅ freeAFType g`):**
the canonical `𝒜`-module map `genEMFreeAFTypeEval g` is bijective in every degree `t : ℕ`. -/
theorem genEMFreeAFTypeEval_bijective (g : ℕ → ℕ) (t : ℕ) :
    Function.Bijective ((genEMFreeAFTypeEval g).toFun t) := by
  have hbij : ∀ n, t < n → Function.Bijective (genEMLevelEval g t n) := fun n hn =>
    genEMLevelEval_bijective_aux g t n _ hn (Fintype.equivFin _)
  refine ⟨fun a₁ a₂ h => (hbij (t + 1) (Nat.lt_succ_self t)).1 (congrArg (fun c => c.1 (t + 1)) h), fun c => ?_⟩
  let eLvl : ∀ k : ℕ, (freeAFType g).carrier t ≃ₗ[ZMod 2]
      ReducedCohomology (genEMSpace g (t + 1 + k)) (genEMSpaceBase g (t + 1 + k)) (t + (t + 1 + k)) :=
    fun k => LinearEquiv.ofBijective (genEMLevelEval g t (t + 1 + k)) (hbij (t + 1 + k) (by omega))
  let a : (freeAFType g).carrier t := (eLvl 0).symm (c.1 (t + 1))
  have hge : ∀ k : ℕ, ((genEMFreeAFTypeEval g).toFun t a).1 (t + 1 + k) = c.1 (t + 1 + k) := fun k => by
    induction k with
    | zero => exact (eLvl 0).apply_symm_apply (c.1 (t + 1))
    | succ k ih =>
      let b : (freeAFType g).carrier t := (eLvl (k + 1)).symm (c.1 (t + 1 + (k + 1)))
      have hb : ((genEMFreeAFTypeEval g).toFun t b).1 (t + 1 + k + 1) = c.1 (t + 1 + k + 1) :=
        (eLvl (k + 1)).apply_symm_apply (c.1 (t + 1 + (k + 1)))
      have hba : b = a := (eLvl k).injective (by
        change ((genEMFreeAFTypeEval g).toFun t b).1 (t + 1 + k) = ((genEMFreeAFTypeEval g).toFun t a).1 (t + 1 + k)
        rw [← ((genEMFreeAFTypeEval g).toFun t b).2 (t + 1 + k), hb, c.2 (t + 1 + k), ih])
      rw [← hba]; exact hb
  have hle : ∀ k : ℕ, k ≤ t + 1 → ((genEMFreeAFTypeEval g).toFun t a).1 (t + 1 - k) = c.1 (t + 1 - k) := fun k => by
    induction k with
    | zero => intro _; simpa using hge 0
    | succ k ih =>
      intro hk; rw [← ((genEMFreeAFTypeEval g).toFun t a).2 (t + 1 - (k + 1)), ← c.2 (t + 1 - (k + 1))]
      have h1 : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u v : (kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier t),
          u.1 r₂ = v.1 r₂ → u.1 r₁ = v.1 r₁ := by rintro _ _ rfl _ _ h; exact h
      exact congrArg _ (h1 (by omega) _ _ (ih (by omega)))
  refine ⟨a, Subtype.ext (funext fun n => ?_)⟩
  by_cases hn : t + 1 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hge k
  · have h1 : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u v : (kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier t),
        u.1 r₁ = v.1 r₁ → u.1 r₂ = v.1 r₂ := by rintro _ _ rfl _ _ h; exact h
    exact h1 (by omega) _ _ (hle (t + 1 - n) (by omega))

/-- Two-sided inverse `𝒜`-module isomorphism `H^*(genEMKanSpectrum g; 𝔽₂) ⟶ freeAFType g`. -/
def genEMFreeAFTypeEvalInv (g : ℕ → ℕ) : AHom (kanSpectrumMod2Cohomology (genEMKanSpectrum g)) (freeAFType g) :=
  aHomInvOfBijective (genEMFreeAFTypeEval g) (genEMFreeAFTypeEval_bijective g)
lemma genEMFreeAFTypeEvalInv_comp (g : ℕ → ℕ) : (genEMFreeAFTypeEvalInv g).comp (genEMFreeAFTypeEval g) = AHom.id (freeAFType g) :=
  aHomInvOfBijective_comp (genEMFreeAFTypeEval g) (genEMFreeAFTypeEval_bijective g)
lemma genEMFreeAFTypeEval_comp_inv (g : ℕ → ℕ) :
    (genEMFreeAFTypeEval g).comp (genEMFreeAFTypeEvalInv g) = AHom.id (kanSpectrumMod2Cohomology (genEMKanSpectrum g)) :=
  comp_aHomInvOfBijective (genEMFreeAFTypeEval g) (genEMFreeAFTypeEval_bijective g)
/-- Degree-`t` `𝔽₂`-linear isomorphism `freeAFType g t ≃ₗ H^t(genEMKanSpectrum g; 𝔽₂)`. -/
def genEMCohomologyEquivFreeAFType (g : ℕ → ℕ) (t : ℕ) :
    (freeAFType g).carrier t ≃ₗ[ZMod 2] (kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier t :=
  LinearEquiv.ofBijective ((genEMFreeAFTypeEval g).toFun t) (genEMFreeAFTypeEval_bijective g t)

/-- Concrete sanity check: for `g = (1 in deg 0, 1 in deg 1, 0 elsewhere)`, `dim H^0 = 1` and `dim H^1 = 2`. -/
theorem genEMSpectrumCohomology_sanity :
    let g : ℕ → ℕ := fun d => if d = 0 then 1 else if d = 1 then 1 else 0
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier 0) = 1 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier 1) = 2 := by
  intro g; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 : Module.finrank (ZMod 2) ((freeAFType g).carrier 0) = 1 := by
    let e : (freeAFType g).carrier 0 ≃ₗ[ZMod 2] steenrodDeg 0 :=
      { toFun := fun x => x 0 ⟨0, by decide⟩, invFun := fun a d _ => match d with | ⟨0, _⟩ => a
        left_inv := fun x => funext fun ⟨d, hd⟩ => funext fun i => by have hd0 : d = 0 := (by omega); subst hd0; fin_cases i; rfl
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq]; exact finrank_steenrodDeg_zero
  have h1 : Module.finrank (ZMod 2) ((freeAFType g).carrier 1) = 2 := by
    let e : (freeAFType g).carrier 1 ≃ₗ[ZMod 2] steenrodDeg 1 × steenrodDeg 0 :=
      { toFun := fun x => (x 0 ⟨0, by decide⟩, x 1 ⟨0, by decide⟩)
        invFun := fun p d _ =>
          match d with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2
        left_inv := fun x => funext fun ⟨d, hd⟩ => funext fun i => by interval_cases d <;> fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : Module.Finite (ZMod 2) (steenrodDeg 1) := Module.Finite.of_basis (admissibleBasis 1)
    have : Module.Finite (ZMod 2) (steenrodDeg 0) := Module.Finite.of_basis (admissibleBasis 0)
    rw [e.finrank_eq, Module.finrank_prod, finrank_steenrodDeg_one, finrank_steenrodDeg_zero]
  exact ⟨(genEMCohomologyEquivFreeAFType g 0).symm.finrank_eq.trans h0,
    (genEMCohomologyEquivFreeAFType g 1).symm.finrank_eq.trans h1⟩

end SymmetryPhysics.Topology.GeometricBordism.GenEMCohomology
