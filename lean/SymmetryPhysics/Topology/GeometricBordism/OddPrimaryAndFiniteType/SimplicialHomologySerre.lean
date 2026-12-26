/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerreE2

/-!
# Integral Simplicial Serre Spectral Sequence for Kan Fibrations

Proves the integral homology finite-generation transfer theorems for Kan fibrations over simply
connected Kan complexes:

1. **`1`-reduced Kan fibration trivialization & trivial monodromy (`reducedKanFibration_triv`):**
   for a Kan fibration `p : E ⟶ B` over a `1`-reduced base `B`, constructs a canonical retraction
   trivialization of each `simplexPullback p b`, shows it induces a relative homology isomorphism,
   and proves trivial monodromy along every face via simplex-contraction homotopy lifting.
2. **Simply connected Kan fibration FG transfer (`serre_intHomology_fg_total`,
   `serre_intHomology_fg_base`):** reduces any Kan fibration `p : E ⟶ B` over a simply connected
   Kan complex `B` to `eilenbergPullbackProj p b₀ 2` and transfers finite generation of integral
   homology in both directions (`B, F → E` and `E, F → B` when `F` is path-connected).
3. **Non-vacuous sanity check (`simplicialHomologySerre_sanity`):** verifies `H_0(Δ[0] ⊗ Δ[0]; ℤ)`
   is finitely generated (via `prod_intHomology_fg`) and nontrivial.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv
open SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. `1`-Reduced Kan Fibration Trivialization and Trivial Monodromy -/

private lemma kanFibration_strong_retract {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] :
    let F := kanFiber q (lastVertex r)
    ∃ (H : X ⊗ Δ[1] ⟶ X) (rX : X ⟶ (F : SSet.{0})),
      ι₀ ≫ H = 𝟙 X ∧ (F.ι ▷ Δ[1]) ≫ H = fst (F : SSet.{0}) Δ[1] ≫ F.ι ∧
      H ≫ q = (q ▷ Δ[1]) ≫ simplexContractLast r ∧
      rX ≫ F.ι = ι₁ ≫ H ∧ F.ι ≫ rX = 𝟙 (F : SSet.{0}) := by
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
  refine ⟨H, rX, hH0, hHF, hHp, Subcomplex.lift_ι _ _, ?_⟩
  rw [← cancel_mono F.ι, Category.assoc, Category.id_comp, Subcomplex.lift_ι, ← ι₁_comp_assoc, hHF]; ext ⟨⟨d⟩⟩ _; rfl

private lemma simplexPullback_homotopyEquiv_fiber {E B : SSet.{0}} (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] {b₀ : B _⦋0⦌} (hB0 : ∀ v : B _⦋0⦌, v = b₀)
    {r : ℕ} (b : B _⦋r⦌) (n : ℕ) :
    let F : SSet.{0} := (kanFiber p b₀ : SSet.{0})
    ∃ (Φ₀ : Δ[r] ⊗ F ⟶ simplexPullback p b) (Ψ₀ : simplexPullback p b ⟶ Δ[r] ⊗ F)
      (H₁' : (Δ[r] ⊗ F) ⊗ Δ[1] ⟶ Δ[r] ⊗ F) (H₂₀ : simplexPullback p b ⊗ Δ[1] ⟶ simplexPullback p b)
      (hΦ₀_bd : ∀ m (σ : (Δ[r] ⊗ F).obj m), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m →
        Φ₀.app m σ ∈ (pullbackBoundary p b).obj m),
      Φ₀ ≫ simplexPullbackProj p b = fst Δ[r] F ∧
      Ψ₀ ≫ fst Δ[r] F = simplexPullbackProj p b ∧
      ι₀ ≫ H₁' = Φ₀ ≫ Ψ₀ ∧ ι₁ ≫ H₁' = 𝟙 (Δ[r] ⊗ F) ∧
      ι₀ ≫ H₂₀ = 𝟙 (simplexPullback p b) ∧ ι₁ ≫ H₂₀ = Ψ₀ ≫ Φ₀ ∧
      Function.Bijective (intRelHomologyMap Φ₀ hΦ₀_bd n) := by
  let F : SSet.{0} := (kanFiber p b₀ : SSet.{0})
  obtain ⟨φ₀, ψ₀, H₁₀, H₂₀, hφq, hψfst, hH₁0, hH₁1, hH₁fst, hH₂0, hH₂1, hH₂q⟩ :=
    kanFibration_over_simplex_homotopyEquiv (simplexPullbackProj p b)
  let isoF := simplexPullback_fiber_iso p hB0 b
  let Φ₀ : Δ[r] ⊗ F ⟶ simplexPullback p b := (Δ[r] ◁ isoF.inv) ≫ φ₀
  let Ψ₀ : simplexPullback p b ⟶ Δ[r] ⊗ F := ψ₀ ≫ (Δ[r] ◁ isoF.hom)
  have hΦ₀q : Φ₀ ≫ simplexPullbackProj p b = fst Δ[r] F := by dsimp only [Φ₀]; rw [Category.assoc, hφq]; ext _ _; rfl
  have hΨ₀fst : Ψ₀ ≫ fst Δ[r] F = simplexPullbackProj p b := by
    have h1 : (Δ[r] ◁ isoF.hom) ≫ fst Δ[r] F = fst Δ[r] _ := by ext _ _; rfl
    dsimp only [Ψ₀]; rw [Category.assoc, h1, hψfst]
  have hΦ₀_bd : ∀ m (σ : (Δ[r] ⊗ F).obj m), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m →
      Φ₀.app m σ ∈ (pullbackBoundary p b).obj m := fun m σ hσ => by
    change (Φ₀.app m σ).1.2 ∈ (SSet.boundary r).obj m
    have h1 : (Φ₀.app m σ).1.2 = σ.1 := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀q m) σ; exact h
    rw [h1]; exact hσ
  have hΨ₀_bd : ∀ m (σ : (simplexPullback p b).obj m), σ ∈ (pullbackBoundary p b).obj m →
      Ψ₀.app m σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m := fun m σ hσ => by
    change (Ψ₀.app m σ).1 ∈ (SSet.boundary r).obj m
    have h1 : (Ψ₀.app m σ).1 = σ.1.2 := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₀fst m) σ; exact h
    rw [h1]; exact hσ
  let H₁' : (Δ[r] ⊗ F) ⊗ Δ[1] ⟶ Δ[r] ⊗ F := ((Δ[r] ◁ isoF.inv) ▷ Δ[1]) ≫ H₁₀ ≫ (Δ[r] ◁ isoF.hom)
  have hH₁'0 : ι₀ ≫ H₁' = Φ₀ ≫ Ψ₀ := by
    dsimp only [H₁', Φ₀, Ψ₀]
    rw [ι₀_comp_assoc, ← Category.assoc ι₀ H₁₀, hH₁0, Category.assoc, Category.assoc]
  have hH₁'1 : ι₁ ≫ H₁' = 𝟙 (Δ[r] ⊗ F) := by
    dsimp only [H₁']
    rw [ι₁_comp_assoc, ← Category.assoc ι₁ H₁₀, hH₁1, Category.id_comp, ← whiskerLeft_comp, isoF.inv_hom_id, whiskerLeft_id]
  have hH₁'_fst : H₁' ≫ fst Δ[r] F = fst (Δ[r] ⊗ F) Δ[1] ≫ fst Δ[r] F := by
    have h1 : (Δ[r] ◁ isoF.hom) ≫ fst Δ[r] F = fst Δ[r] _ := by ext _ _; rfl
    have h2 : ((Δ[r] ◁ isoF.inv) ▷ Δ[1]) ≫ fst _ Δ[1] ≫ fst Δ[r] _ = fst (Δ[r] ⊗ F) Δ[1] ≫ fst Δ[r] F := by
      ext _ _; rfl
    dsimp only [H₁']; rw [Category.assoc, Category.assoc, h1, hH₁fst, h2]
  have hH₂1' : ι₁ ≫ H₂₀ = Ψ₀ ≫ Φ₀ := by
    dsimp only [Ψ₀, Φ₀]; rw [hH₂1, Category.assoc, ← Category.assoc (Δ[r] ◁ isoF.hom), ← whiskerLeft_comp, isoF.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have hΦ₀_bij : Function.Bijective (intRelHomologyMap Φ₀ hΦ₀_bd n) :=
    (intRelHomologyEquivOfPairHomotopyEquiv Φ₀ Ψ₀ hΦ₀_bd hΨ₀_bd H₁' hH₁'0 hH₁'1
      (fun m σ hσ => by
        change (H₁'.app m σ).1 ∈ (SSet.boundary r).obj m
        have h1 : (H₁'.app m σ).1 = σ.1.1 := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app hH₁'_fst m) σ; exact h
        rw [h1]; exact hσ)
      H₂₀ hH₂0 hH₂1'
      (fun m σ hσ => by
        change (H₂₀.app m σ).1.2 ∈ (SSet.boundary r).obj m
        have h1 : (H₂₀.app m σ).1.2 = σ.1.1.2 := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hH₂q m) σ; exact h
        rw [h1]; exact hσ) n).bijective
  exact ⟨Φ₀, Ψ₀, H₁', H₂₀, hΦ₀_bd, hΦ₀q, hΨ₀fst, hH₁'0, hH₁'1, hH₂0, hH₂1', hΦ₀_bij⟩

private lemma intHomologyMap_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ) :
    (intHomologyMap g q).comp (intHomologyMap f q) = intHomologyMap (f ≫ g) q :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ =>
    congrArg (intHomologyMk Z q) (Subtype.ext (intChainMap_comp f g q _).symm)

private lemma reducedKanFibration_triv {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    {b₀ : B _⦋0⦌} (hB0 : ∀ v : B _⦋0⦌, v = b₀) (hB1 : ∀ e : B _⦋1⦌, e = constSimplex b₀ 1) (q : ℕ) :
    let F := (kanFiber p b₀ : SSet.{0})
    ∃ (triv : ∀ {r : ℕ} (b : B _⦋r⦌),
      IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + r) ≃ₗ[ℤ] IntHomology F q),
      (∀ {r : ℕ} {b₁ b₂ : B _⦋r⦌} (h : b₁ = b₂) (x), triv b₂ (intRelHomologyCongr p h (q + r) x) = triv b₁ x) ∧
      (∀ {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) (x),
        triv (B.δ i b) (facePullbackRelProj p b i (q + r) x) = ((-1 : ℤ) ^ (i : ℕ)) • triv b x) := by
  let F : SSet.{0} := (kanFiber p b₀ : SSet.{0})
  let H_b {r : ℕ} (b : B _⦋r⦌) := (kanFibration_strong_retract (simplexPullbackProj p b)).choose
  let rX_b {r : ℕ} (b : B _⦋r⦌) := (kanFibration_strong_retract (simplexPullbackProj p b)).choose_spec.choose
  have hH_spec : ∀ {r : ℕ} (b : B _⦋r⦌),
      ι₀ ≫ H_b b = 𝟙 _ ∧
      ((kanFiber (simplexPullbackProj p b) (lastVertex r)).ι ▷ Δ[1]) ≫ H_b b =
        fst _ Δ[1] ≫ (kanFiber (simplexPullbackProj p b) (lastVertex r)).ι ∧
      H_b b ≫ simplexPullbackProj p b = (simplexPullbackProj p b ▷ Δ[1]) ≫ simplexContractLast r ∧
      rX_b b ≫ (kanFiber (simplexPullbackProj p b) (lastVertex r)).ι = ι₁ ≫ H_b b ∧
      (kanFiber (simplexPullbackProj p b) (lastVertex r)).ι ≫ rX_b b = 𝟙 _ :=
    fun b => (kanFibration_strong_retract (simplexPullbackProj p b)).choose_spec.choose_spec
  let Ψ {r : ℕ} (b : B _⦋r⦌) : simplexPullback p b ⟶ Δ[r] ⊗ F :=
    CartesianMonoidalCategory.lift (simplexPullbackProj p b) (rX_b b ≫ (simplexPullback_fiber_iso p hB0 b).hom)
  have hΨ_fst : ∀ {r : ℕ} (b : B _⦋r⦌), Ψ b ≫ fst Δ[r] F = simplexPullbackProj p b := fun b => lift_fst _ _
  have hΨ_bd : ∀ {r : ℕ} (b : B _⦋r⦌) m (σ : (simplexPullback p b).obj m),
      σ ∈ (pullbackBoundary p b).obj m → (Ψ b).app m σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m :=
    fun _ _ _ hσ => hσ
  have hΨ_bij : ∀ {r : ℕ} (b : B _⦋r⦌),
      Function.Bijective (intRelHomologyMap (Ψ b) (hΨ_bd b) (q + r)) := by
    intro r b
    obtain ⟨Φ₀, Ψ₀, H₁', H₂₀, hΦ₀_bd, hΦ₀q, hΨ₀fst, hH₁'0, hH₁'1, hH₂0, hH₂1', hΦ₀_bij⟩ :=
      simplexPullback_homotopyEquiv_fiber p hB0 b (q + r)
    let isoF := simplexPullback_fiber_iso p hB0 b
    have hcomp_bij : Function.Bijective ((intRelHomologyMap (Ψ b) (hΨ_bd b) (q + r)).comp (intRelHomologyMap Φ₀ hΦ₀_bd (q + r))) := by
      have hcomp_eq : (intRelHomologyMap (Ψ b) (hΨ_bd b) (q + r)).comp (intRelHomologyMap Φ₀ hΦ₀_bd (q + r)) =
          intRelHomologyMap (Φ₀ ≫ Ψ b) (fun m σ hσ => hΨ_bd b m _ (hΦ₀_bd m σ hσ)) (q + r) :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ =>
          congrArg (intRelHomologyMk _ _ _) (Subtype.ext (intChainMap_comp Φ₀ (Ψ b) (q + r) _).symm)
      rw [hcomp_eq]
      suffices Function.Bijective (intHomologyMap (fiberwiseLastMap (Φ₀ ≫ Ψ b)) q) by
        have hnat := simplexRelSuspEquiv_fiberwiseMap r q (Φ₀ ≫ Ψ b) (by rw [Category.assoc, hΨ_fst, hΦ₀q])
        exact ⟨fun x₁ x₂ hx => (simplexRelSuspEquiv r q F).injective (this.1 (by rw [← hnat, ← hnat, hx])),
          fun y => by
            obtain ⟨z, hz⟩ := this.2 (simplexRelSuspEquiv r q F y)
            exact ⟨(simplexRelSuspEquiv r q F).symm z, (simplexRelSuspEquiv r q F).injective
              (by rw [hnat, LinearEquiv.apply_symm_apply, hz])⟩⟩
      let iLast : F ⟶ Δ[r] ⊗ F :=
        { app := fun m => TypeCat.ofHom fun u => (stdSimplex.objEquiv.symm (m.unop.const ⦋r⦌ (Fin.last r)), u)
          naturality := fun _ _ _ => by ext _; exact Prod.ext (stdSimplex.objEquiv.injective (by ext _; rfl)) rfl }
      let Fb := kanFiber (simplexPullbackProj p b) (lastVertex r)
      let jLast : F ⟶ (Fb : SSet.{0}) := Subcomplex.lift (iLast ≫ Φ₀) (by
        rintro ⟨⟨m⟩⟩ _ ⟨u, rfl⟩; rw [kanFiber_mem_iff]
        have h1 : (simplexPullbackProj p b).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)) = (iLast.app (op ⦋m⦌) u).1 :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀q (op ⦋m⦌)) (iLast.app (op ⦋m⦌) u)
        exact h1.trans (stdSimplex.objEquiv.injective (by ext _; rfl)))
      have hjLast_ι : jLast ≫ Fb.ι = iLast ≫ Φ₀ := Subcomplex.lift_ι _ _
      let gLast : F ⟶ F := fiberwiseLastMap (Φ₀ ≫ Ψ b)
      have hgLast_eq : gLast = jLast ≫ isoF.hom := by
        have h1 : gLast = iLast ≫ Φ₀ ≫ Ψ b ≫ snd Δ[r] F := by ext _ _; rfl
        have h2 : Fb.ι ≫ Ψ b ≫ snd Δ[r] F = isoF.hom := by
          dsimp only [Ψ]; rw [lift_snd, ← Category.assoc, (hH_spec b).2.2.2.2, Category.id_comp]
        rw [h1, ← Category.assoc iLast Φ₀, ← hjLast_ι, Category.assoc jLast, h2]
      let gInv : F ⟶ F := isoF.inv ≫ Fb.ι ≫ Ψ₀ ≫ snd Δ[r] F
      have h_gLast_gInv : intHomologyMap (gLast ≫ gInv) q = LinearMap.id := by
        have hcomp : gLast ≫ gInv = iLast ≫ (Φ₀ ≫ Ψ₀) ≫ snd Δ[r] F := by
          rw [hgLast_eq]; dsimp only [gInv]
          rw [Category.assoc, ← Category.assoc isoF.hom isoF.inv, isoF.hom_inv_id, Category.id_comp,
            ← Category.assoc jLast Fb.ι, hjLast_ι, Category.assoc, Category.assoc]
        have hH : SSet.Homotopy (gLast ≫ gInv) (𝟙 F) :=
          { h := (iLast ▷ Δ[1]) ≫ H₁' ≫ snd Δ[r] F
            h₀ := by
              change ι₀ ≫ ((iLast ▷ Δ[1]) ≫ H₁' ≫ snd Δ[r] F) = gLast ≫ gInv
              rw [ι₀_comp_assoc, ← Category.assoc ι₀ H₁', hH₁'0, Category.assoc, hcomp, Category.assoc]
            h₁ := by
              change ι₁ ≫ ((iLast ▷ Δ[1]) ≫ H₁' ≫ snd Δ[r] F) = 𝟙 F
              rw [ι₁_comp_assoc, ← Category.assoc ι₁ H₁', hH₁'1, Category.id_comp]; ext _ _; rfl
            rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
        exact (intHomologyMap_eq_of_ssetHomotopy hH q).trans
          (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk F q) (Subtype.ext (intChainMap_id F q _)))
      have h_gInv_gLast : intHomologyMap (gInv ≫ gLast) q = LinearMap.id := by
        have hFb_Ψ₀ : Fb.ι ≫ Ψ₀ = (Fb.ι ≫ Ψ₀ ≫ snd Δ[r] F) ≫ iLast := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, hΨ₀fst, Category.assoc]; ext ⟨⟨m⟩⟩ x a
            exact congrArg (fun t => (t a).1) ((kanFiber_mem_iff (simplexPullbackProj p b) (lastVertex r) _).mp x.2)
          · rw [Category.assoc]; ext _ _; rfl
        have hcomp : gInv ≫ gLast = isoF.inv ≫ Fb.ι ≫ (Ψ₀ ≫ Φ₀) ≫ rX_b b ≫ isoF.hom := by
          have hj2 : jLast ≫ isoF.hom = (iLast ≫ Φ₀) ≫ rX_b b ≫ isoF.hom := by
            rw [← hjLast_ι, Category.assoc, ← Category.assoc Fb.ι (rX_b b), (hH_spec b).2.2.2.2, Category.id_comp]
          have hsub : (Fb.ι ≫ Ψ₀ ≫ snd Δ[r] F) ≫ (jLast ≫ isoF.hom) = Fb.ι ≫ (Ψ₀ ≫ Φ₀) ≫ rX_b b ≫ isoF.hom := by
            rw [hj2, ← Category.assoc (Fb.ι ≫ Ψ₀ ≫ snd Δ[r] F), ← Category.assoc (Fb.ι ≫ Ψ₀ ≫ snd Δ[r] F) iLast, ← hFb_Ψ₀]
            simp only [Category.assoc]
          calc gInv ≫ gLast = isoF.inv ≫ (Fb.ι ≫ Ψ₀ ≫ snd Δ[r] F) ≫ (jLast ≫ isoF.hom) := by
                dsimp only [gInv]; rw [hgLast_eq]; simp only [Category.assoc]
            _ = isoF.inv ≫ Fb.ι ≫ (Ψ₀ ≫ Φ₀) ≫ rX_b b ≫ isoF.hom := by rw [hsub]
        have hH : SSet.Homotopy (𝟙 F) (gInv ≫ gLast) :=
          { h := ((isoF.inv ≫ Fb.ι) ▷ Δ[1]) ≫ H₂₀ ≫ rX_b b ≫ isoF.hom
            h₀ := by
              change ι₀ ≫ (((isoF.inv ≫ Fb.ι) ▷ Δ[1]) ≫ H₂₀ ≫ rX_b b ≫ isoF.hom) = 𝟙 F
              rw [ι₀_comp_assoc, ← Category.assoc ι₀ H₂₀, hH₂0, Category.id_comp, Category.assoc,
                ← Category.assoc Fb.ι (rX_b b), (hH_spec b).2.2.2.2, Category.id_comp, isoF.inv_hom_id]
            h₁ := by
              change ι₁ ≫ (((isoF.inv ≫ Fb.ι) ▷ Δ[1]) ≫ H₂₀ ≫ rX_b b ≫ isoF.hom) = gInv ≫ gLast
              rw [ι₁_comp_assoc, ← Category.assoc ι₁ H₂₀, hH₂1', hcomp]; simp only [Category.assoc]
            rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
        exact (intHomologyMap_eq_of_ssetHomotopy hH q).symm.trans
          (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk F q) (Subtype.ext (intChainMap_id F q _)))
      have hcompL : (intHomologyMap gInv q).comp (intHomologyMap gLast q) = LinearMap.id :=
        (intHomologyMap_comp gLast gInv q).trans h_gLast_gInv
      have hcompR : (intHomologyMap gLast q).comp (intHomologyMap gInv q) = LinearMap.id :=
        (intHomologyMap_comp gInv gLast q).trans h_gInv_gLast
      exact ⟨fun x₁ x₂ h =>
          (LinearMap.ext_iff.mp hcompL x₁).symm.trans
            ((congrArg (intHomologyMap gInv q) h).trans (LinearMap.ext_iff.mp hcompL x₂)),
        fun y => ⟨intHomologyMap gInv q y, LinearMap.ext_iff.mp hcompR y⟩⟩
    exact ⟨fun x₁ x₂ hx => by
        obtain ⟨y₁, rfl⟩ := hΦ₀_bij.2 x₁; obtain ⟨y₂, rfl⟩ := hΦ₀_bij.2 x₂
        exact congrArg _ (hcomp_bij.1 hx),
      fun z => by obtain ⟨y, hy⟩ := hcomp_bij.2 z; exact ⟨intRelHomologyMap Φ₀ hΦ₀_bd (q + r) y, hy⟩⟩
  let triv {r : ℕ} (b : B _⦋r⦌) :
      IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + r) ≃ₗ[ℤ] IntHomology F q :=
    (LinearEquiv.ofBijective (intRelHomologyMap (Ψ b) (hΨ_bd b) (q + r)) (hΨ_bij b)).trans (simplexRelSuspEquiv r q F)
  refine ⟨triv, fun {r} {b₁ b₂} h x => by subst h; rfl, fun {r} b i x => ?_⟩
  let c := B.δ i b
  let Ψ_i : simplexPullback p c ⟶ Δ[r] ⊗ F :=
    CartesianMonoidalCategory.lift (simplexPullbackProj p c) (facePullbackIncl p b i ≫ rX_b b ≫ (simplexPullback_fiber_iso p hB0 b).hom)
  have hΨi_fst : Ψ_i ≫ fst Δ[r] F = simplexPullbackProj p c := lift_fst _ _
  have hcomm : facePullbackIncl p b i ≫ Ψ b = Ψ_i ≫ faceProd r i F :=
    CartesianMonoidalCategory.hom_ext _ _ (by ext _ _; rfl) (by ext _ _; rfl)
  have hface := facePullbackRelProj_fiberwise_comm p b i q (Ψ b) (hΨ_fst b) Ψ_i hΨi_fst hcomm x
  have hsign := simplexFaceProj_eq_sign r i q F (intRelHomologyMap (Ψ b) (hΨ_bd b) (q + (r + 1)) x)
  rw [hface] at hsign
  change simplexRelSuspEquiv r q F (intRelHomologyMap (Ψ c) (hΨ_bd c) (q + r) (facePullbackRelProj p b i (q + r) x)) =
    ((-1 : ℤ) ^ (i : ℕ)) • simplexRelSuspEquiv (r + 1) q F (intRelHomologyMap (Ψ b) (hΨ_bd b) (q + (r + 1)) x)
  rw [← hsign]
  obtain ⟨Φ₀, _, _, _, hΦ₀_bd, hΦ₀q, _, _, _, _, _, hΦ₀_bij⟩ := simplexPullback_homotopyEquiv_fiber p hB0 c (q + r)
  obtain ⟨z, hz⟩ := hΦ₀_bij.2 (facePullbackRelProj p b i (q + r) x)
  rw [← hz]
  have hcomp_c : intRelHomologyMap (Ψ c) (hΨ_bd c) (q + r) (intRelHomologyMap Φ₀ hΦ₀_bd (q + r) z) =
      intRelHomologyMap (Φ₀ ≫ Ψ c) (fun m σ hσ => hΨ_bd c m _ (hΦ₀_bd m σ hσ)) (q + r) z :=
    Quotient.inductionOn' z fun _ => congrArg (intRelHomologyMk _ _ _) (Subtype.ext (intChainMap_comp Φ₀ (Ψ c) (q + r) _).symm)
  have hΨi_bd : ∀ m (σ : (simplexPullback p c).obj m),
      σ ∈ (pullbackBoundary p c).obj m → Ψ_i.app m σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m :=
    fun _ _ hσ => hσ
  have hcomp_i : intRelHomologyMap Ψ_i hΨi_bd (q + r) (intRelHomologyMap Φ₀ hΦ₀_bd (q + r) z) =
      intRelHomologyMap (Φ₀ ≫ Ψ_i) (fun m σ hσ => hΨi_bd m _ (hΦ₀_bd m σ hσ)) (q + r) z :=
    Quotient.inductionOn' z fun _ => congrArg (intRelHomologyMk _ _ _) (Subtype.ext (intChainMap_comp Φ₀ Ψ_i (q + r) _).symm)
  rw [hcomp_c, hcomp_i,
    simplexRelSuspEquiv_fiberwiseMap r q (Φ₀ ≫ Ψ c) (by rw [Category.assoc, hΨ_fst, hΦ₀q]),
    simplexRelSuspEquiv_fiberwiseMap r q (Φ₀ ≫ Ψ_i) (by rw [Category.assoc, hΨi_fst, hΦ₀q])]
  let iLast : F ⟶ Δ[r] ⊗ F :=
    { app := fun m => TypeCat.ofHom fun u => (stdSimplex.objEquiv.symm (m.unop.const ⦋r⦌ (Fin.last r)), u)
      naturality := fun _ _ _ => by ext _; exact Prod.ext (stdSimplex.objEquiv.injective (by ext _; rfl)) rfl }
  let G_E : F ⊗ Δ[1] ⟶ E := ((iLast ≫ Φ₀ ≫ facePullbackIncl p b i) ▷ Δ[1]) ≫ H_b b ≫ simplexPullbackMap p b
  let G_F : F ⊗ Δ[1] ⟶ F := Subcomplex.lift G_E (by
    rintro ⟨⟨m⟩⟩ _ ⟨⟨u, t⟩, rfl⟩; rw [kanFiber_mem_iff]
    let x0 := (H_b b).app (op ⦋m⦌) ((facePullbackIncl p b i).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)), t)
    change p.app (op ⦋m⦌) x0.1.1 = constSimplex b₀ m
    rw [x0.2]
    have hx0_proj : x0.1.2 = (simplexContractLast (r + 1)).app (op ⦋m⦌)
        (((facePullbackIncl p b i).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u))).1.2, t) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hH_spec b).2.2.1 (op ⦋m⦌)) _
    have hΦ_proj : (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)).1.2 = stdSimplex.objEquiv.symm (⦋m⦌.const ⦋r⦌ (Fin.last r)) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀q (op ⦋m⦌)) (iLast.app (op ⦋m⦌) u); exact h
    let e_v : ⦋1⦌ ⟶ ⦋r + 1⦌ := SimplexCategory.mkHom
      ⟨fun a => if a = 0 then i.succAbove (Fin.last r) else Fin.last (r + 1), fun a b hab => by
        dsimp only; split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.le_last _
        · fin_cases a; exact (ha rfl).elim; fin_cases b; simp at hab; exact absurd hb (by decide)
        · exact le_rfl⟩
    have hfac : stdSimplex.objEquiv x0.1.2 = stdSimplex.objEquiv t ≫ e_v := by
      ext a; rw [hx0_proj]; change (if (stdSimplex.objEquiv t).toOrderHom a = 0 then
        ((facePullbackIncl p b i).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u))).1.2 a else Fin.last (r + 1)).1 =
        (if (stdSimplex.objEquiv t).toOrderHom a = 0 then i.succAbove (Fin.last r) else Fin.last (r + 1)).1
      split_ifs
      · change (i.succAbove ((Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)).1.2 a)).1 = (i.succAbove (Fin.last r)).1
        rw [hΦ_proj]; rfl
      · rfl
    rw [hfac, op_comp, B.map_comp]; change B.map (stdSimplex.objEquiv t).op (B.map e_v.op b) = constSimplex b₀ m
    rw [hB1 (B.map e_v.op b)]
    change B.map (stdSimplex.objEquiv t).op (B.map (⦋1⦌.const ⦋0⦌ 0).op b₀) = B.map (⦋m⦌.const ⦋0⦌ 0).op b₀
    rw [← types_comp_apply (B.map _) (B.map _), ← B.map_comp, ← op_comp]; congr 2)
  have hGF_ι : G_F ≫ (kanFiber p b₀).ι = G_E := Subcomplex.lift_ι _ _
  have hHom : SSet.Homotopy (fiberwiseLastMap (Φ₀ ≫ Ψ c)) (fiberwiseLastMap (Φ₀ ≫ Ψ_i)) :=
    { h := G_F
      h₀ := by
        rw [← cancel_mono (kanFiber p b₀).ι, Category.assoc, hGF_ι]
        dsimp only [G_E]; rw [ι₀_comp_assoc, ← Category.assoc ι₀ (H_b b), (hH_spec b).1, Category.id_comp]
        ext ⟨⟨m⟩⟩ u
        have h1 : (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)) ∈ (kanFiber (simplexPullbackProj p c) (lastVertex r)).obj (op ⦋m⦌) := by
          rw [kanFiber_mem_iff]
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀q (op ⦋m⦌)) (iLast.app (op ⦋m⦌) u)).trans
            (stdSimplex.objEquiv.injective (by ext _; rfl))
        have hrx : (rX_b c).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)) = ⟨Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u), h1⟩ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (hH_spec c).2.2.2.2 (op ⦋m⦌)) ⟨_, h1⟩
        change ((facePullbackIncl p b i).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u))).1.1 =
          (((simplexPullback_fiber_iso p hB0 c).hom).app (op ⦋m⦌)
            ((rX_b c).app (op ⦋m⦌) (Φ₀.app (op ⦋m⦌) (iLast.app (op ⦋m⦌) u)))).1
        rw [hrx]; rfl
      h₁ := by
        rw [← cancel_mono (kanFiber p b₀).ι, Category.assoc, hGF_ι]
        dsimp only [G_E]; rw [ι₁_comp_assoc, ← Category.assoc ι₁ (H_b b), ← (hH_spec b).2.2.2.1]; ext _ _; rfl
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
  exact LinearMap.congr_fun (intHomologyMap_eq_of_ssetHomotopy hHom q) _

/-! ### 2. Simply Connected Kan Fibration FG Transfer Theorems -/

private def isoIntHomologyEquiv {X Y : SSet.{0}} (e : X ≅ Y) (n : ℕ) : IntHomology X n ≃ₗ[ℤ] IntHomology Y n :=
  LinearEquiv.ofLinearMap (intHomologyMap e.hom n) (intHomologyMap e.inv n)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk Y n)
      (Subtype.ext <| (intChainMap_comp e.inv e.hom n _).symm.trans (by rw [e.inv_hom_id]; exact intChainMap_id Y n _)))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk X n)
      (Subtype.ext <| (intChainMap_comp e.hom e.inv n _).symm.trans (by rw [e.hom_inv_id]; exact intChainMap_id X n _)))

private def eilenbergPullbackKanFiberIso {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (m : ℕ) :
    (kanFiber (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) ≅
      (kanFiber p b₀ : SSet.{0}) where
  hom :=
    { app := fun ⟨⟨d⟩⟩ => TypeCat.ofHom fun x => ⟨x.1.1, by
        have hx := (kanFiber_mem_iff _ _ _).mp x.2
        rw [kanFiber_mem_iff]; exact congrArg Subtype.val hx⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun ⟨⟨d⟩⟩ => TypeCat.ofHom fun y => ⟨⟨y.1, by
        have hy := (kanFiber_mem_iff _ _ _).mp y.2
        change p.app (op ⦋d⦌) y.1 ∈ (eilenbergSub B b₀ m).obj (op ⦋d⦌)
        rw [hy]; exact (eilenbergSub B b₀ m).map (⦋d⦌.const ⦋0⦌ 0).op (eilenbergSubBase B b₀ m).2⟩, by
        have hy := (kanFiber_mem_iff _ _ _).mp y.2
        exact (kanFiber_mem_iff _ _ _).mpr (Subtype.ext hy)⟩
      naturality := fun _ _ _ => rfl }

private lemma constSimplex_zero_eq {X : SSet.{0}} (x₀ : X _⦋0⦌) : constSimplex x₀ 0 = x₀ := by
  change X.map (⦋0⦌.const ⦋0⦌ 0).op x₀ = x₀
  rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _), op_id, X.map_id]; rfl

/-- **Serre FG Transfer (Total Space):** for a Kan fibration `p : E ⟶ B` over a simply connected
Kan complex `B` with fiber `F = kanFiber p b₀`, if `H_p(B; ℤ)` and `H_q(F; ℤ)` are finitely
generated for `p, q ≤ d`, then `H_n(E; ℤ)` is finitely generated for all `n ≤ d`. -/
theorem serre_intHomology_fg_total {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌)
    (hB0 : Subsingleton (kanPi B b₀ 0)) (hB1 : Subsingleton (kanPi B b₀ 1)) (d : ℕ)
    (hB : ∀ r ≤ d, Module.Finite ℤ (IntHomology B r))
    (hF : ∀ q ≤ d, Module.Finite ℤ (IntHomology (kanFiber p b₀ : SSet.{0}) q)) :
    ∀ n ≤ d, Module.Finite ℤ (IntHomology E n) := by
  obtain ⟨rE, HE, rB, HB, hrE, hHE0, hHE1, hrB, hHB0, hHB1, _⟩ :=
    eilenbergPullbackRetract p b₀ 2 fun k hk => by
      match k with
      | 0 => exact hB0
      | 1 => exact hB1
      | k + 2 => omega
  let B' : SSet.{0} := eilenbergSub B b₀ 2
  let E' : SSet.{0} := eilenbergPullback p b₀ 2
  let p' : E' ⟶ B' := eilenbergPullbackProj p b₀ 2
  let b₀' : B' _⦋0⦌ := eilenbergSubBase B b₀ 2
  have hB'0 : ∀ v : B' _⦋0⦌, v = b₀' := fun v =>
    Subtype.ext ((eilenbergSub_eq_const_of_lt (by omega) v.2).trans (constSimplex_zero_eq b₀))
  have hB'1 : ∀ e : B' _⦋1⦌, e = constSimplex b₀' 1 := fun e => Subtype.ext (eilenbergSub_eq_const_of_lt (by omega) e.2)
  have hB'_fg : ∀ r ≤ d, Module.Finite ℤ (IntHomology B' r) := fun r hr => by
    have := hB r hr
    exact Module.Finite.equiv (intHomologyEquivOfRetract (eilenbergSub B b₀ 2).ι rB HB hrB hHB0 hHB1 r).symm
  have hF'_fg : ∀ q ≤ d, Module.Finite ℤ (IntHomology (kanFiber p' b₀' : SSet.{0}) q) := fun q hq => by
    have := hF q hq
    exact Module.Finite.equiv (isoIntHomologyEquiv (eilenbergPullbackKanFiberIso p b₀ 2) q).symm
  have hE'_fg := fg_total_of_triv p' d (fun q _ => reducedKanFibration_triv p' hB'0 hB'1 q) hB'_fg hF'_fg
  intro n hn; have := hE'_fg n hn
  exact Module.Finite.equiv (intHomologyEquivOfRetract (eilenbergPullback p b₀ 2).ι rE HE hrE hHE0 hHE1 n)

/-- **Serre FG Transfer (Base Space):** for a Kan fibration `p : E ⟶ B` over a simply connected
Kan complex `B` with path-connected fiber `F = kanFiber p b₀`, if `H_n(E; ℤ)` and `H_q(F; ℤ)` are
finitely generated for `n, q ≤ d`, then `H_r(B; ℤ)` is finitely generated for all `r ≤ d`. -/
theorem serre_intHomology_fg_base {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌)
    (hB0 : Subsingleton (kanPi B b₀ 0)) (hB1 : Subsingleton (kanPi B b₀ 1))
    [KanComplex (kanFiber p b₀ : SSet.{0})] (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌)
    (hF0 : Subsingleton (kanPi (kanFiber p b₀ : SSet.{0}) f₀ 0)) (d : ℕ)
    (hE : ∀ n ≤ d, Module.Finite ℤ (IntHomology E n))
    (hF : ∀ q ≤ d, Module.Finite ℤ (IntHomology (kanFiber p b₀ : SSet.{0}) q)) :
    ∀ r ≤ d, Module.Finite ℤ (IntHomology B r) := by
  obtain ⟨rE, HE, rB, HB, hrE, hHE0, hHE1, hrB, hHB0, hHB1, _⟩ :=
    eilenbergPullbackRetract p b₀ 2 fun k hk => by
      match k with
      | 0 => exact hB0
      | 1 => exact hB1
      | k + 2 => omega
  let B' : SSet.{0} := eilenbergSub B b₀ 2
  let E' : SSet.{0} := eilenbergPullback p b₀ 2
  let p' : E' ⟶ B' := eilenbergPullbackProj p b₀ 2
  let b₀' : B' _⦋0⦌ := eilenbergSubBase B b₀ 2
  have hB'0 : ∀ v : B' _⦋0⦌, v = b₀' := fun v =>
    Subtype.ext ((eilenbergSub_eq_const_of_lt (by omega) v.2).trans (constSimplex_zero_eq b₀))
  have hB'1 : ∀ e : B' _⦋1⦌, e = constSimplex b₀' 1 := fun e => Subtype.ext (eilenbergSub_eq_const_of_lt (by omega) e.2)
  have hE'_fg : ∀ n ≤ d, Module.Finite ℤ (IntHomology E' n) := fun n hn => by
    have := hE n hn
    exact Module.Finite.equiv (intHomologyEquivOfRetract (eilenbergPullback p b₀ 2).ι rE HE hrE hHE0 hHE1 n).symm
  have hF'_fg : ∀ q ≤ d, Module.Finite ℤ (IntHomology (kanFiber p' b₀' : SSet.{0}) q) := fun q hq => by
    have := hF q hq
    exact Module.Finite.equiv (isoIntHomologyEquiv (eilenbergPullbackKanFiberIso p b₀ 2) q).symm
  have eF'0 : IntHomology (kanFiber p' b₀' : SSet.{0}) 0 ≃ₗ[ℤ] ℤ :=
    (isoIntHomologyEquiv (eilenbergPullbackKanFiberIso p b₀ 2) 0).trans
      (intHomology_zero_equiv_int_of_connected f₀ hF0)
  have hB'_fg := fg_base_of_triv p' d eF'0 (fun q _ => reducedKanFibration_triv p' hB'0 hB'1 q) hE'_fg hF'_fg
  intro r hr; have := hB'_fg r hr
  exact Module.Finite.equiv (intHomologyEquivOfRetract (eilenbergSub B b₀ 2).ι rB HB hrB hHB0 hHB1 r)

/-! ### 3. Concrete Non-Vacuous Sanity Check -/

/-- Sanity check: `H_0(Δ[0] ⊗ Δ[0]; ℤ)` is finitely generated (via `prod_intHomology_fg`) and
nontrivial. -/
theorem simplicialHomologySerre_sanity :
    Module.Finite ℤ (IntHomology ((Δ[0] : SSet.{0}) ⊗ Δ[0]) 0) ∧
    Nontrivial (IntHomology ((Δ[0] : SSet.{0}) ⊗ Δ[0]) 0) := by
  have h0 : ∀ n ≤ 0, Module.Finite ℤ (IntHomology (Δ[0] : SSet.{0}) n) := fun n hn => by
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    have hfg : Module.Finite ℤ (IntChain (Δ[0] : SSet.{0}) 0) :=
      Module.finite_def.mpr ⟨{Finsupp.single (lastVertex 0) (1 : ℤ)}, eq_top_iff.mpr fun c _ => by
        have hc : c = c (lastVertex 0) • Finsupp.single (lastVertex 0) (1 : ℤ) := by
          ext x
          have hx : x = lastVertex 0 := stdSimplex.objEquiv.injective (by ext a; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _))
          subst hx; simp
        rw [hc]; exact Submodule.smul_mem (Submodule.span ℤ _) _ (Submodule.subset_span (Finset.mem_singleton_self _))⟩
    exact Module.Finite.of_surjective ((intBoundaries (Δ[0] : SSet.{0}) 0).mkQ) (Submodule.mkQ_surjective _)
  refine ⟨prod_intHomology_fg Δ[0] Δ[0] 0 h0 h0 0 le_rfl, ?_⟩
  let pt : ((Δ[0] : SSet.{0}) ⊗ Δ[0]) _⦋0⦌ := (lastVertex 0, lastVertex 0)
  let aug : IntChain ((Δ[0] : SSet.{0}) ⊗ Δ[0]) 0 →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun _ => LinearMap.id
  have haug_single : ∀ x a, aug (Finsupp.single x a) = a := fun x a => by
    simp only [aug, Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero]; rfl
  have haug_bd : ∀ c : IntChain ((Δ[0] : SSet.{0}) ⊗ Δ[0]) 1, aug (intBoundary _ 0 c) = 0 := fun c =>
    Finsupp.induction_linear c (by simp) (fun _ _ hx hy => by rw [map_add, map_add, hx, hy, add_zero]) fun e a => by
      rw [intBoundary_single, map_sum, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, haug_single]; ring
  let toInt : IntHomology ((Δ[0] : SSet.{0}) ⊗ Δ[0]) 0 →ₗ[ℤ] ℤ :=
    Submodule.liftQ (intBoundaries _ 0) (aug.comp (intCycles _ 0).subtype) (by rintro _ ⟨w, rfl⟩; exact haug_bd w)
  refine ⟨0, intHomologyMk _ 0 ⟨Finsupp.single pt 1, trivial⟩, fun h => ?_⟩
  have h1 := congrArg toInt h
  change (0 : ℤ) = aug (Finsupp.single pt 1) at h1
  rw [haug_single] at h1; exact zero_ne_one h1

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
