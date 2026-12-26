/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialIntHomologyBase
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SimplicialRelKunneth

/-!
# Relative Simplex Suspension and Fiberwise Naturality in Integral Homology

Establishes the relative simplex suspension isomorphism for simplicial integral homology without
Eilenberg–Zilber shuffles:

1. **Horn acyclicity (`intRelHomology_horn_subsingleton`):**
   `H_n(Δ[r+1] ⊗ F, Λ[r+1, 0] ⊗ F; ℤ) = 0` for all `r, n` and `F : SSet.{0}`.
2. **Face excision (`faceToBoundaryProd`, `faceToBoundaryRelEquiv`):**
   `H_n(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; ℤ) ≃ₗ[ℤ] H_n(∂Δ[r+1] ⊗ F, Λ[r+1, i] ⊗ F; ℤ)`.
3. **Relative simplex suspension (`simplexFaceProj`, `simplexRelSuspEquiv`,
   `simplexRelHomology_lt_subsingleton`, `fiberwiseLastMap`, `simplexRelSuspEquiv_fiberwiseMap`):**
   `H_{q+r}(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; ℤ) ≃ₗ[ℤ] H_q(F; ℤ)`, vanishing below degree `r`, and natural
   for fiberwise maps over `Δ[r]` via restriction to `lastVertex r`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. Horn Acyclicity and Face Excision -/

private def simplexConeHomotopy (r : ℕ) : (Δ[r + 1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[r + 1] where
  app := fun ⟨⟨_⟩⟩ => TypeCat.ofHom fun x =>
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun i => if x.2 i = 0 then (0 : Fin (r + 2)) else x.1 i, fun a b hab => by
        dsimp only
        have ht := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hab
        have hv := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab
        split_ifs with h1 _ h3
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (le_trans ht (le_of_eq h3)) (Fin.zero_le _)) h1
        · exact hv⟩)
  naturality _ _ _ := by ext ⟨_, _⟩; apply SSet.stdSimplex.objEquiv.injective; ext _; rfl

private def coneHomotopyProd (r : ℕ) (F : SSet.{0}) : (Δ[r + 1] ⊗ F) ⊗ Δ[1] ⟶ Δ[r + 1] ⊗ F where
  app q := TypeCat.ofHom fun x => ((simplexConeHomotopy r).app q (x.1.1, x.2), x.1.2)
  naturality _ _ _ := rfl

private lemma coneHomotopyProd_horn (r : ℕ) (F : SSet.{0}) :
    ∀ m (x : ((Δ[r + 1] ⊗ F) ⊗ Δ[1]).obj m),
      x.1 ∈ (prodSubcomplex (SSet.horn (r + 1) 0) F).obj m →
        (coneHomotopyProd r F).app m x ∈ (prodSubcomplex (SSet.horn (r + 1) 0) F).obj m := by
  rintro ⟨⟨m⟩⟩ x hx
  change x.1.1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋m⦌) at hx
  change ((coneHomotopyProd r F).app (op ⦋m⦌) x).1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋m⦌)
  rw [SSet.mem_horn_iff_notMem_range] at hx ⊢; rcases hx with ⟨j, hj0, hj⟩
  refine ⟨j, hj0, fun ⟨i, hi⟩ => ?_⟩
  change (if x.2 i = 0 then (0 : Fin (r + 2)) else x.1.1 i) = j at hi
  split_ifs at hi; exact hj0 hi.symm; exact hj ⟨i, hi⟩

private lemma coneHomotopyProd_ι₀_mem (r : ℕ) (F : SSet.{0}) :
    ∀ m (x : (Δ[r + 1] ⊗ F).obj m),
      (SSet.ι₀ ≫ coneHomotopyProd r F).app m x ∈ (prodSubcomplex (SSet.horn (r + 1) 0) F).obj m := by
  have h10 : (1 : Fin (r + 2)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  rintro ⟨⟨m⟩⟩ x; change ((SSet.ι₀ ≫ coneHomotopyProd r F).app (op ⦋m⦌) x).1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋m⦌)
  exact (SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨1, h10, fun ⟨i, hi⟩ => by
    have h0 : ((SSet.ι₀ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) x).2 i = 0 := rfl
    have hval : ((SSet.ι₀ ≫ coneHomotopyProd r F).app (op ⦋m⦌) x).1 i = 0 := by
      change (if ((SSet.ι₀ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) x).2 i = 0 then (0 : Fin (r + 2)) else x.1 i) = 0
      rw [if_pos h0]
    exact h10 (hi.symm.trans hval)⟩

private lemma coneHomotopyProd_ι₁ (r : ℕ) (F : SSet.{0}) :
    SSet.ι₁ ≫ coneHomotopyProd r F = 𝟙 (Δ[r + 1] ⊗ F) := by
  apply NatTrans.ext; funext q; obtain ⟨⟨m⟩⟩ := q; ext ⟨a, b⟩; apply Prod.ext
  · exact SSet.stdSimplex.ext _ _ fun i => by
      have h1 : ((SSet.ι₁ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 1 := rfl
      change (if ((SSet.ι₁ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 0 then (0 : Fin (r + 2)) else a i) = a i
      rw [h1, if_neg one_ne_zero]
  · rfl

private lemma intRelHomology_subsingleton_of_pairHomotopy_into {X : SSet.{0}} {A : X.Subcomplex}
    (H : X ⊗ Δ[1] ⟶ X) (hH1 : SSet.ι₁ ≫ H = 𝟙 X)
    (hH0A : ∀ m (x : X.obj m), (SSet.ι₀ ≫ H).app m x ∈ A.obj m)
    (hHA : ∀ m (x : (X ⊗ Δ[1]).obj m), x.1 ∈ A.obj m → H.app m x ∈ A.obj m) (n : ℕ) :
    Subsingleton (IntRelHomology X A n) := by
  let f0 : X ⟶ (A : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun u => ⟨(SSet.ι₀ ≫ H).app m u, hH0A m u⟩
      naturality := fun q₁ q₂ ψ => by
        ext u; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((SSet.ι₀ ≫ H).naturality ψ) u }
  have hf0 : f0 ≫ A.ι = SSet.ι₀ ≫ H := by ext _ _; rfl
  have heq := intRelHomologyMap_eq_of_ssetPairHomotopy (A := A) (B := A)
    (f := SSet.ι₀ ≫ H) (g := 𝟙 X) (fun m x _ => hH0A m x) (fun _ _ h => h)
    { h := H, h₀ := rfl, h₁ := hH1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } hHA n
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : IntRelHomology X A n, z = 0 from (this x).trans (this y).symm
  intro z
  have hz : intRelHomologyMap (A₁ := A) (A₂ := A) (𝟙 X) (fun _ _ h => h) n z = z :=
    Quotient.inductionOn' z fun _ => congrArg (intRelHomologyMk X A n) (Subtype.ext (intChainMap_id X n _))
  rw [← hz, ← LinearMap.congr_fun heq z]; refine Quotient.inductionOn' z fun c => (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine Submodule.mem_sup_right ⟨intChainMap f0 n c.1, Subtype.ext ?_⟩
  change intChainMap A.ι n (intChainMap f0 n c.1) = intChainMap (SSet.ι₀ ≫ H) n c.1
  rw [← intChainMap_comp, hf0]

/-- Acyclicity of `(Δ[r+1] ⊗ F, Λ[r+1, 0] ⊗ F)` in integral relative homology. -/
theorem intRelHomology_horn_subsingleton (r n : ℕ) (F : SSet.{0}) :
    Subsingleton (IntRelHomology (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.horn (r + 1) 0) F) n) :=
  intRelHomology_subsingleton_of_pairHomotopy_into (coneHomotopyProd r F)
    (coneHomotopyProd_ι₁ r F) (coneHomotopyProd_ι₀_mem r F) (coneHomotopyProd_horn r F) n

lemma horn_le_boundary (r : ℕ) (i : Fin (r + 2)) : SSet.horn (r + 1) i ≤ SSet.boundary (r + 1) := by
  rintro ⟨⟨m⟩⟩ s hs; rw [SSet.mem_horn_iff_notMem_range] at hs; rw [SSet.mem_boundary_iff_notMem_range]
  rcases hs with ⟨j, _, hj⟩; exact ⟨j, hj⟩

/-- Inclusion of `Δ[r] ⊗ F` into `∂Δ[r+1] ⊗ F` as the `i`-th face. -/
def faceToBoundaryProd (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) :
    Δ[r] ⊗ F ⟶ (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) where
  app q := TypeCat.ofHom fun x => ⟨(faceProd r i F).app q x, by
    obtain ⟨⟨m⟩⟩ := q; change ((faceProd r i F).app (op ⦋m⦌) x).1 ∈ (SSet.boundary (r + 1)).obj (op ⦋m⦌)
    rw [SSet.mem_boundary_iff_notMem_range]; exact ⟨i, fun ⟨k, hk⟩ => Fin.succAbove_ne i (x.1 k) hk⟩⟩
  naturality _ _ _ := rfl

lemma faceToBoundaryProd_bd (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) :
    ∀ m (σ : (Δ[r] ⊗ F).obj m), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m →
      (faceToBoundaryProd r i F).app m σ ∈
        ((prodSubcomplex (SSet.horn (r + 1) i) F).preimage (prodSubcomplex (SSet.boundary (r + 1)) F).ι).obj m := by
  rintro ⟨⟨m⟩⟩ x hx; change x.1 ∈ (SSet.boundary r).obj (op ⦋m⦌) at hx
  change ((faceProd r i F).app (op ⦋m⦌) x).1 ∈ (SSet.horn (r + 1) i).obj (op ⦋m⦌)
  rw [SSet.mem_boundary_iff_notMem_range] at hx; rw [SSet.mem_horn_iff_notMem_range]
  rcases hx with ⟨j, hj⟩; exact ⟨i.succAbove j, Fin.succAbove_ne i j, fun ⟨k, hk⟩ => hj ⟨k, Fin.succAbove_right_injective hk⟩⟩

/-- Excision isomorphism `H_n(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; ℤ) ≃ₗ[ℤ] H_n(∂Δ[r+1] ⊗ F, Λ[r+1, i] ⊗ F; ℤ)`. -/
def faceToBoundaryRelEquiv (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (n : ℕ) :
    IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n ≃ₗ[ℤ]
      IntRelHomology (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0})
        ((prodSubcomplex (SSet.horn (r + 1) i) F).preimage (prodSubcomplex (SSet.boundary (r + 1)) F).ι) n :=
  intRelHomologyEquivOfComplBij (faceToBoundaryProd r i F) (faceToBoundaryProd_bd r i F)
    (fun k σ hσ hmem => hσ <| by
      change σ.1 ∈ (SSet.boundary r).obj (op ⦋k⦌); rw [SSet.mem_boundary_iff_notMem_range]
      change ((faceProd r i F).app (op ⦋k⦌) σ).1 ∈ (SSet.horn (r + 1) i).obj (op ⦋k⦌) at hmem
      rw [SSet.mem_horn_iff_notMem_range] at hmem; rcases hmem with ⟨j, hji, hj⟩
      rcases Fin.exists_succAbove_eq hji with ⟨j', rfl⟩
      exact ⟨j', fun ⟨a, ha⟩ => hj ⟨a, congrArg i.succAbove ha⟩⟩)
    (fun k σ₁ σ₂ _ _ h => faceProd_inj r i F k (congrArg Subtype.val h))
    (fun k τ hτ => by
      have hmiss : ∀ j : Fin (r + 2), j ≠ i → ∃ a : Fin (k + 1), τ.1.1 a = j := fun j hji => by
        by_contra h; push Not at h
        exact hτ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hji, fun ⟨a, ha⟩ => h a ha⟩)
      have hne : ∀ a : Fin (k + 1), τ.1.1 a ≠ i := fun a ha => by
        rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji; exact hj ⟨a, ha⟩
        · exact hj (hmiss j hji)
      let σ : (Δ[r] ⊗ F) _⦋k⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        ⟨fun a => (Fin.exists_succAbove_eq (hne a)).choose, fun a b hab =>
          Fin.succAbove_le_succAbove_iff.mp (by
            rw [(Fin.exists_succAbove_eq (hne a)).choose_spec, (Fin.exists_succAbove_eq (hne b)).choose_spec]
            exact SSet.stdSimplex.monotone_apply τ.1.1 hab)⟩), τ.1.2)
      have hσeq : (faceToBoundaryProd r i F).app (op ⦋k⦌) σ = τ :=
        Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun a => (Fin.exists_succAbove_eq (hne a)).choose_spec) rfl)
      refine ⟨σ, fun hσ => hτ (hσeq ▸ faceToBoundaryProd_bd r i F (op ⦋k⦌) σ hσ), hσeq⟩) n

/-! ### 2. Relative Simplex Suspension and Fiberwise Naturality -/

/-- Face-boundary projection `π_i : H_{q+r+1}(Δ[r+1] ⊗ F, ∂Δ[r+1] ⊗ F; ℤ) →ₗ[ℤ] H_{q+r}(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; ℤ)`. -/
def simplexFaceProj (r : ℕ) (i : Fin (r + 2)) (q : ℕ) (F : SSet.{0}) :
    IntRelHomology (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)) →ₗ[ℤ]
      IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
  (faceToBoundaryRelEquiv r i F (q + r)).symm.toLinearMap.comp
    (intTripleConnect (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F)
      (prodSubcomplex (SSet.horn (r + 1) i) F) (fun _ _ h => horn_le_boundary r i _ h) (q + r))

private lemma boundary0_empty {m : ℕ} (x : Δ[0] _⦋m⦌) (hx : x ∈ (SSet.boundary 0).obj (op ⦋m⦌)) : False := by
  rw [SSet.mem_boundary_iff_notMem_range] at hx; rcases hx with ⟨j, hj⟩; exact hj ⟨0, Fin.ext (by omega)⟩

private def simplexZeroRelEquiv (q : ℕ) (F : SSet.{0}) :
    IntRelHomology (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) q ≃ₗ[ℤ] IntHomology F q := by
  have hsub0 : ∀ k, intSubcomplexChains (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) k = ⊥ := fun k => by
    rw [eq_bot_iff]; rintro _ ⟨a, rfl⟩
    rw [show a = 0 from Finsupp.ext fun σ => (boundary0_empty σ.1.1 σ.2).elim, map_zero]; exact Submodule.zero_mem _
  have hcycEq : intRelCycles (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) q = intCycles (Δ[0] ⊗ F) q := by
    cases q with
    | zero => rfl
    | succ k =>
      ext z; change intBoundary (Δ[0] ⊗ F) k z ∈ intSubcomplexChains _ _ k ↔ intBoundary (Δ[0] ⊗ F) k z = 0
      rw [hsub0 k, Submodule.mem_bot]
  let e1 : IntRelHomology (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) q ≃ₗ[ℤ] IntHomology (Δ[0] ⊗ F) q :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hcycEq) (by
      ext ⟨z, hz⟩; simp only [Submodule.mem_map]; constructor
      · rintro ⟨⟨y, hy⟩, hyB, hyEq⟩; obtain rfl : y = z := congrArg Subtype.val hyEq
        rcases Submodule.mem_sup.mp hyB with ⟨_, ⟨w, rfl⟩, _, ⟨a, rfl⟩, hsum⟩
        have h1 : intBoundary (Δ[0] ⊗ F) q w + intChainMap (prodSubcomplex (SSet.boundary 0) F).ι q a = y := congrArg Subtype.val hsum
        rw [show a = 0 from Finsupp.ext fun σ => (boundary0_empty σ.1.1 σ.2).elim, map_zero, add_zero] at h1
        exact ⟨w, Subtype.ext h1⟩
      · rintro ⟨w, hw⟩
        exact ⟨⟨z, hcycEq.symm ▸ hz⟩, Submodule.mem_sup_left ⟨w, Subtype.ext (show intBoundary (Δ[0] ⊗ F) q w = z from congrArg Subtype.val hw)⟩, rfl⟩)
  let iso0 : Δ[0] ⊗ F ≅ F :=
    { hom := snd Δ[0] F
      inv := { app := fun m => TypeCat.ofHom fun x => (SSet.stdSimplex.objEquiv.symm (m.unop.const ⦋0⦌ 0), x)
               naturality := fun _ _ _ => by ext _; exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl }
      hom_inv_id := by apply NatTrans.ext; funext _; ext ⟨_, _⟩; exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
      inv_hom_id := by ext _ _; rfl }
  let e2 : IntHomology (Δ[0] ⊗ F) q ≃ₗ[ℤ] IntHomology F q :=
    LinearEquiv.ofLinearMap (intHomologyMap iso0.hom q) (intHomologyMap iso0.inv q)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk F q)
        (Subtype.ext <| (intChainMap_comp iso0.inv iso0.hom q _).symm.trans (by rw [iso0.inv_hom_id]; exact intChainMap_id F q _)))
      (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk (Δ[0] ⊗ F) q)
        (Subtype.ext <| (intChainMap_comp iso0.hom iso0.inv q _).symm.trans (by rw [iso0.hom_inv_id]; exact intChainMap_id _ q _)))
  exact e1.trans e2

/-- **Relative Simplex Suspension Equivalence:**
`H_{q+r}(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; ℤ) ≃ₗ[ℤ] H_q(F; ℤ)`. -/
def simplexRelSuspEquiv (r q : ℕ) (F : SSet.{0}) :
    IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) ≃ₗ[ℤ] IntHomology F q :=
  match r with
  | 0 => simplexZeroRelEquiv q F
  | r' + 1 =>
    let eStep : IntRelHomology (Δ[r' + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r' + 1)) F) (q + (r' + 1)) ≃ₗ[ℤ]
        IntRelHomology (Δ[r'] ⊗ F) (prodSubcomplex (SSet.boundary r') F) (q + r') :=
      LinearEquiv.ofBijective (simplexFaceProj r' 0 q F)
        ((faceToBoundaryRelEquiv r' 0 F (q + r')).symm.bijective.comp
          (intTripleConnect_bijective_of_subsingleton (Δ[r' + 1] ⊗ F)
            (prodSubcomplex (SSet.boundary (r' + 1)) F) (prodSubcomplex (SSet.horn (r' + 1) 0) F)
            (fun _ _ h => horn_le_boundary r' 0 _ h) (q + r')
            (intRelHomology_horn_subsingleton r' ((q + r') + 1) F)
            (intRelHomology_horn_subsingleton r' (q + r') F)))
    eStep.trans (simplexRelSuspEquiv r' q F)

lemma simplexRelSuspEquiv_succ (r q : ℕ) (F : SSet.{0})
    (x : IntRelHomology (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1))) :
    simplexRelSuspEquiv (r + 1) q F x = simplexRelSuspEquiv r q F (simplexFaceProj r 0 q F x) := rfl

/-- Relative homology of `(Δ[r] ⊗ F, ∂Δ[r] ⊗ F)` vanishes below degree `r`. -/
theorem simplexRelHomology_lt_subsingleton (r n : ℕ) (hn : n < r) (F : SSet.{0}) :
    Subsingleton (IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n) := by
  induction r generalizing n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ r ih =>
    cases n with
    | zero =>
      refine ⟨fun x y => ?_⟩
      suffices ∀ z : IntRelHomology (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) 0, z = 0 from
        (this x).trans (this y).symm
      intro z; refine Quotient.inductionOn' z fun c => (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have hmem : ∀ σ : (Δ[r + 1] ⊗ F) _⦋0⦌, σ ∈ (prodSubcomplex (SSet.boundary (r + 1)) F).obj (op ⦋0⦌) := fun σ => by
        change σ.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋0⦌); rw [SSet.mem_boundary_iff_notMem_range]
        by_cases h0 : σ.1 0 = 0
        · exact ⟨⟨1, by omega⟩, fun ⟨a, ha⟩ => by fin_cases a; have h := congrArg Fin.val (h0.symm.trans ha); simp at h⟩
        · exact ⟨0, fun ⟨a, ha⟩ => by fin_cases a; exact h0 ha⟩
      refine Submodule.mem_sup_right ⟨c.1.mapDomain fun σ => ⟨σ, hmem σ⟩, Subtype.ext ?_⟩
      change (c.1.mapDomain fun σ => ⟨σ, hmem σ⟩).mapDomain Subtype.val = c.1
      rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
    | succ n =>
      have : Subsingleton (IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n) := ih n (by omega)
      have hbij := (faceToBoundaryRelEquiv r 0 F n).symm.bijective.comp
        (intTripleConnect_bijective_of_subsingleton (Δ[r + 1] ⊗ F)
          (prodSubcomplex (SSet.boundary (r + 1)) F) (prodSubcomplex (SSet.horn (r + 1) 0) F)
          (fun _ _ h => horn_le_boundary r 0 _ h) n
          (intRelHomology_horn_subsingleton r (n + 1) F) (intRelHomology_horn_subsingleton r n F))
      exact ⟨fun x y => hbij.1 (Subsingleton.elim _ _)⟩

/-- Restriction of a fiberwise map `f : Δ[r] ⊗ F ⟶ Δ[r] ⊗ G` over `Δ[r]` to `lastVertex r`. -/
def fiberwiseLastMap {r : ℕ} {F G : SSet.{0}} (f : Δ[r] ⊗ F ⟶ Δ[r] ⊗ G) : F ⟶ G where
  app q := TypeCat.ofHom fun x => (f.app q (SSet.stdSimplex.objEquiv.symm (q.unop.const ⦋r⦌ (Fin.last r)), x)).2
  naturality q₁ _ ψ := by
    ext x; exact congrArg Prod.snd (ConcreteCategory.congr_hom (f.naturality ψ)
      ((SSet.stdSimplex.objEquiv.symm (q₁.unop.const ⦋r⦌ (Fin.last r)), x) : (Δ[r] ⊗ F).obj q₁))

/-- **Fiberwise Naturality of `simplexRelSuspEquiv`:** a map `f : Δ[r] ⊗ F ⟶ Δ[r] ⊗ G` over
`Δ[r]` acts on `H_{q+r}(Δ[r] ⊗ -, ∂Δ[r] ⊗ -)` as `H_q(fiberwiseLastMap f)`. -/
theorem simplexRelSuspEquiv_fiberwiseMap (r q : ℕ) {F G : SSet.{0}} (f : Δ[r] ⊗ F ⟶ Δ[r] ⊗ G)
    (hf : f ≫ fst Δ[r] G = fst Δ[r] F)
    (x : IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r)) :
    simplexRelSuspEquiv r q G
      (intRelHomologyMap f (fun m σ hσ => by
        change (f.app m σ).1 ∈ (SSet.boundary r).obj m
        have h1 : (f.app m σ).1 = σ.1 := by have := ConcreteCategory.congr_hom (NatTrans.congr_app hf m) σ; exact this
        rw [h1]; exact hσ) (q + r) x) =
      intHomologyMap (fiberwiseLastMap f) q (simplexRelSuspEquiv r q F x) := by
  induction r with
  | zero =>
    refine Quotient.inductionOn' x fun z => ?_
    change intHomologyMk G q ⟨intChainMap (snd Δ[0] G) q (intChainMap f q z.1), _⟩ =
      intHomologyMk G q ⟨intChainMap (fiberwiseLastMap f) q (intChainMap (snd Δ[0] F) q z.1), _⟩
    have hcomp : f ≫ snd Δ[0] G = snd Δ[0] F ≫ fiberwiseLastMap f := by
      apply NatTrans.ext; funext q'; obtain ⟨⟨m⟩⟩ := q'; ext ⟨a, b⟩
      change (f.app (op ⦋m⦌) (a, b)).2 = (f.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (⦋m⦌.const ⦋0⦌ (Fin.last 0)), b)).2
      exact congrArg (fun u => (f.app (op ⦋m⦌) (u, b)).2)
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    exact congrArg (intHomologyMk G q) (Subtype.ext (by dsimp only; rw [← intChainMap_comp, ← intChainMap_comp, hcomp]))
  | succ r ih =>
    have hf1 : ∀ m (σ : (Δ[r + 1] ⊗ F).obj m), (f.app m σ).1 = σ.1 := fun m σ => by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hf m) σ; exact this
    let f₀ : Δ[r] ⊗ F ⟶ Δ[r] ⊗ G :=
      { app := fun m => TypeCat.ofHom fun u => (u.1, (f.app m ((faceProd r 0 F).app m u)).2)
        naturality := fun q₁ q₂ ψ => by
          ext u; refine Prod.ext rfl ?_
          change (f.app q₂ ((faceProd r 0 F).app q₂ ((Δ[r] ⊗ F).map ψ u))).2 =
            G.map ψ (f.app q₁ ((faceProd r 0 F).app q₁ u)).2
          exact congrArg Prod.snd (ConcreteCategory.congr_hom (f.naturality ψ) ((faceProd r 0 F).app q₁ u)) }
    have hf₀ : f₀ ≫ fst Δ[r] G = fst Δ[r] F := by ext _ _; rfl
    have hlast : fiberwiseLastMap f₀ = fiberwiseLastMap f := by
      apply NatTrans.ext; funext q'; obtain ⟨⟨m⟩⟩ := q'; ext u; rfl
    have hcomm : faceToBoundaryProd r 0 F ≫ intSubRestrictHom f (fun m σ hσ => by
        change (f.app m σ).1 ∈ (SSet.boundary (r + 1)).obj m; rw [hf1]; exact hσ) =
        f₀ ≫ faceToBoundaryProd r 0 G := by
      apply NatTrans.ext; funext m; ext u; apply Subtype.ext
      exact Prod.ext (by change (f.app m ((faceProd r 0 F).app m u)).1 = ((faceProd r 0 G).app m (f₀.app m u)).1; exact hf1 m _) rfl
    have hproj : simplexFaceProj r 0 q G (intRelHomologyMap f (fun m σ hσ => by
        change (f.app m σ).1 ∈ (SSet.boundary (r + 1)).obj m; rw [hf1]; exact hσ) (q + (r + 1)) x) =
        intRelHomologyMap f₀ (fun m σ hσ => hσ) (q + r) (simplexFaceProj r 0 q F x) := by
      apply (faceToBoundaryRelEquiv r 0 G (q + r)).injective
      change (faceToBoundaryRelEquiv r 0 G (q + r)) ((faceToBoundaryRelEquiv r 0 G (q + r)).symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      have hnat := intTripleConnect_natural (A₁ := prodSubcomplex (SSet.boundary (r + 1)) F)
        (B₁ := prodSubcomplex (SSet.horn (r + 1) 0) F) (A₂ := prodSubcomplex (SSet.boundary (r + 1)) G)
        (B₂ := prodSubcomplex (SSet.horn (r + 1) 0) G) f
        (fun _ _ h => horn_le_boundary r 0 _ h) (fun _ _ h => horn_le_boundary r 0 _ h)
        (fun m σ hσ => by change (f.app m σ).1 ∈ (SSet.boundary (r + 1)).obj m; rw [hf1]; exact hσ)
        (fun m σ hσ => by change (f.app m σ).1 ∈ (SSet.horn (r + 1) 0).obj m; rw [hf1]; exact hσ) (q + r) x
      have h2 : ∀ y : IntRelHomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r),
          intRelHomologyMap (intSubRestrictHom f (fun m σ hσ => by
            change (f.app m σ).1 ∈ (SSet.boundary (r + 1)).obj m; rw [hf1]; exact hσ))
            (fun m σ hσ => by change (f.app m σ.1).1 ∈ (SSet.horn (r + 1) 0).obj m; rw [hf1]; exact hσ)
            (q + r) (faceToBoundaryRelEquiv r 0 F (q + r) y) =
          faceToBoundaryRelEquiv r 0 G (q + r) (intRelHomologyMap f₀ (fun _ _ hσ => hσ) (q + r) y) := fun y =>
        Quotient.inductionOn' y fun c => congrArg (intRelHomologyMk _ _ (q + r)) (Subtype.ext <| by
          change intChainMap (intSubRestrictHom f _) (q + r) (intChainMap (faceToBoundaryProd r 0 F) (q + r) c.1) =
            intChainMap (faceToBoundaryProd r 0 G) (q + r) (intChainMap f₀ (q + r) c.1)
          rw [← intChainMap_comp, ← intChainMap_comp, hcomm])
      exact hnat.symm.trans (by
        have hstep : faceToBoundaryRelEquiv r 0 F (q + r) (simplexFaceProj r 0 q F x) =
            intTripleConnect (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F)
              (prodSubcomplex (SSet.horn (r + 1) 0) F) (fun _ _ h => horn_le_boundary r 0 _ h) (q + r) x :=
          LinearEquiv.apply_symm_apply _ _
        rw [← hstep]; exact h2 (simplexFaceProj r 0 q F x))
    rw [simplexRelSuspEquiv_succ, simplexRelSuspEquiv_succ, hproj, ih f₀ hf₀, hlast]

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
