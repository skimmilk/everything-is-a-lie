/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanFibrationHomotopyTriv
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialHurewicz

/-!
# Eilenberg Pullback Retraction and Serre `E_2` Edge Isomorphisms

Reduces any Kan fibration `p : E ⟶ B` over an `(m - 1)`-connected Kan complex `B` (`m ≥ 2`) to
its pullback `eilenbergPullbackProj p b₀ m` over the `(m - 1)`-reduced Eilenberg subcomplex
`eilenbergSub B b₀ m`, and proves:

1. **Eilenberg pullback retraction (`eilenbergPullback`, `eilenbergPullbackProj`,
   `fibration_eilenbergPullbackProj`, `eilenbergPullbackRetract`, `eilenbergPullback_cohomologyEquiv`,
   `eilenbergBase_cohomologyEquiv`, `eilenbergPullback_fiberIso`, `isTransgression_natural`).**
2. **`E_1` vanishing (`h0_eq_smul_one_of_connected`, `e1_vanish_of_lt_m`, `e1_vanish_of_fiber_vanish`).**
3. **`E_2` edge isomorphisms (`serreBaseEdgeMap_bijective`, `serreFiberEdgeMap_bijective`):**
   identifies `E_2^{r, 0} ≃ₗ H^r(B'; 𝔽₂)` and `E_2^{0, q} ≃ₗ H^q(F; 𝔽₂)` without requiring
   finite-dimensional fiber cohomology.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv

namespace SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    AddCommGroup (NormRelCohomology S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Module (ZMod 2) (NormRelCohomology S A n) := Submodule.Quotient.module _

/-! ### 1. Eilenberg Pullback Retraction and Transgression Naturality -/

section EilenbergPullback

/-- Preimage of `eilenbergSub B b₀ m` under `p : E ⟶ B`. -/
abbrev eilenbergPullback {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (m : ℕ) : E.Subcomplex :=
  (eilenbergSub B b₀ m).preimage p

/-- Restricted fibration `eilenbergPullback p b₀ m ⟶ eilenbergSub B b₀ m`. -/
def eilenbergPullbackProj {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (m : ℕ) :
    (eilenbergPullback p b₀ m : SSet.{0}) ⟶ (eilenbergSub B b₀ m : SSet.{0}) where
  app q := TypeCat.ofHom fun x => ⟨p.app q x.1, x.2⟩
  naturality _ _ ψ := by ext x; apply Subtype.ext; exact ConcreteCategory.congr_hom (p.naturality ψ) x.1

lemma eilenbergPullbackProj_comm {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (m : ℕ) :
    eilenbergPullbackProj p b₀ m ≫ (eilenbergSub B b₀ m).ι = (eilenbergPullback p b₀ m).ι ≫ p := rfl

instance fibration_eilenbergPullbackProj {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (b₀ : B _⦋0⦌) (m : ℕ) : HomotopicalAlgebra.Fibration (eilenbergPullbackProj p b₀ m) := by
  rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨k, ⟨i⟩⟩ := h
  refine ⟨fun {u v} huv => ?_⟩
  have : HasLiftingProperty Λ[k + 1, i].ι p :=
    (anodyneExtensions.horn_ι i) _ ((modelCategoryQuillen.fibration_iff _).mp inferInstance)
  have sq : CommSq (u ≫ (eilenbergPullback p b₀ m).ι) Λ[k + 1, i].ι p (v ≫ (eilenbergSub B b₀ m).ι) :=
    ⟨by rw [Category.assoc, ← eilenbergPullbackProj_comm, ← Category.assoc, huv.w, Category.assoc]⟩
  let l : Δ[k + 1] ⟶ (eilenbergPullback p b₀ m : SSet.{0}) := Subcomplex.lift sq.lift (by
    rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩
    have h1 : p.app (op ⦋d⦌) (sq.lift.app (op ⦋d⦌) σ) = (v.app (op ⦋d⦌) σ).1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋d⦌)) σ
    change p.app (op ⦋d⦌) (sq.lift.app (op ⦋d⦌) σ) ∈ (eilenbergSub B b₀ m).obj (op ⦋d⦌)
    rw [h1]; exact (v.app (op ⦋d⦌) σ).2)
  refine ⟨⟨⟨l, by rw [← cancel_mono (eilenbergPullback p b₀ m).ι, Category.assoc, Subcomplex.lift_ι]; exact sq.fac_left,
    by rw [← cancel_mono (eilenbergSub B b₀ m).ι, Category.assoc, eilenbergPullbackProj_comm,
        ← Category.assoc, Subcomplex.lift_ι]; exact sq.fac_right⟩⟩⟩

/-- Canonical isomorphism between fibers of `eilenbergPullbackProj p b₀ m` and `p` over `b₀`. -/
def eilenbergPullback_fiberIso {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (m : ℕ) :
    (fiberSubcomplex (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) ≅
      (fiberSubcomplex p b₀ : SSet.{0}) where
  hom :=
    { app := fun q => TypeCat.ofHom fun x => ⟨x.1.1, by
        rcases (Subcomplex.mem_ofSimplex_obj_iff _ _).mp x.2 with ⟨φ, hφ⟩
        exact (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨φ, congrArg Subtype.val hφ⟩⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun q => TypeCat.ofHom fun y => ⟨⟨y.1, by
        rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp y.2 with ⟨φ, hφ⟩
        change p.app q y.1 ∈ (eilenbergSub B b₀ m).obj q
        rw [← hφ]; exact (eilenbergSub B b₀ m).map φ.op (eilenbergSubBase B b₀ m).2⟩, by
        rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp y.2 with ⟨φ, hφ⟩
        exact (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨φ, Subtype.ext hφ⟩⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext _ _; rfl
  inv_hom_id := by ext _ _; rfl

/-- Pulling back a Kan fibration `p : E ⟶ B` to `eilenbergSub B b₀ m` yields a fiberwise strong
deformation retraction `(rE, HE)` covering the base retraction `(rB, HB)`. -/
theorem eilenbergPullbackRetract {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) :
    ∃ (rE : E ⟶ eilenbergPullback p b₀ m) (HE : E ⊗ Δ[1] ⟶ E)
      (rB : B ⟶ eilenbergSub B b₀ m) (HB : B ⊗ Δ[1] ⟶ B),
      (eilenbergPullback p b₀ m).ι ≫ rE = 𝟙 _ ∧
      ι₀ ≫ HE = 𝟙 E ∧ ι₁ ≫ HE = rE ≫ (eilenbergPullback p b₀ m).ι ∧
      (eilenbergSub B b₀ m).ι ≫ rB = 𝟙 _ ∧
      ι₀ ≫ HB = 𝟙 B ∧ ι₁ ≫ HB = rB ≫ (eilenbergSub B b₀ m).ι ∧
      rE ≫ eilenbergPullbackProj p b₀ m = p ≫ rB := by
  obtain ⟨rB, HB, hrB, hHB0, hHB1, hHBE⟩ := eilenbergRetract b₀ m hconn
  let E' := eilenbergPullback p b₀ m
  obtain ⟨HE, hHE0, hHE', hHEp⟩ := fibration_rel_homotopy_lift₀ (p := p) E' (𝟙 E) (fst (E' : SSet.{0}) Δ[1] ≫ E'.ι)
    ((p ▷ Δ[1]) ≫ HB) (by rw [Category.comp_id]; ext ⟨⟨d⟩⟩ _; rfl)
    (by rw [Category.id_comp, ι₀_comp_assoc, hHB0, Category.comp_id])
    (by rw [← comp_whiskerRight_assoc, ← eilenbergPullbackProj_comm, comp_whiskerRight_assoc, hHBE, Category.assoc]
        ext ⟨⟨d⟩⟩ ⟨_, _⟩; rfl)
  have h1p : (ι₁ ≫ HE) ≫ p = p ≫ rB ≫ (eilenbergSub B b₀ m).ι := by
    rw [Category.assoc, hHEp, ι₁_comp_assoc, hHB1]
  let rE : E ⟶ (E' : SSet.{0}) := Subcomplex.lift (ι₁ ≫ HE) (by
    rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩
    have h1 : p.app (op ⦋d⦌) ((ι₁ ≫ HE).app (op ⦋d⦌) σ) = (rB.app (op ⦋d⦌) (p.app (op ⦋d⦌) σ)).1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h1p (op ⦋d⦌)) σ
    change p.app (op ⦋d⦌) ((ι₁ ≫ HE).app (op ⦋d⦌) σ) ∈ (eilenbergSub B b₀ m).obj (op ⦋d⦌)
    rw [h1]; exact (rB.app (op ⦋d⦌) (p.app (op ⦋d⦌) σ)).2)
  refine ⟨rE, HE, rB, HB, ?_, hHE0, (Subcomplex.lift_ι _ _).symm, hrB, hHB0, hHB1, ?_⟩
  · rw [← cancel_mono E'.ι, Category.assoc, Category.id_comp, Subcomplex.lift_ι, ← ι₁_comp_assoc, hHE']
    ext ⟨⟨d⟩⟩ _; rfl
  · rw [← cancel_mono (eilenbergSub B b₀ m).ι, Category.assoc, eilenbergPullbackProj_comm,
      ← Category.assoc, Subcomplex.lift_ι, Category.assoc]; exact h1p

private def cohomologyEquivOfRetract {A X : SSet.{0}} (i : A ⟶ X) (r : X ⟶ A)
    (H : X ⊗ Δ[1] ⟶ X) (hir : i ≫ r = 𝟙 A) (hH0 : ι₀ ≫ H = 𝟙 X) (hH1 : ι₁ ≫ H = r ≫ i) (k : ℕ) :
    Mod2CapProduct.Cohomology X k ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology A k :=
  LinearEquiv.ofLinearMap (Mod2CapProduct.cohomologyMap i k) (Mod2CapProduct.cohomologyMap r k)
    (by
      have hc : (Mod2CapProduct.cohomologyMap i k).comp (Mod2CapProduct.cohomologyMap r k) = Mod2CapProduct.cohomologyMap (i ≫ r) k :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      rw [hc, hir]; exact LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl)
    (by
      have hc : (Mod2CapProduct.cohomologyMap r k).comp (Mod2CapProduct.cohomologyMap i k) = Mod2CapProduct.cohomologyMap (r ≫ i) k :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      rw [hc]
      exact (cohomologyMap_eq_of_homotopy { h := H, h₀ := hH0, h₁ := hH1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } k).symm.trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl))

/-- Cohomology isomorphism `H^k(E; 𝔽₂) ≃ₗ H^k(eilenbergPullback p b₀ m; 𝔽₂)`. -/
def eilenbergPullback_cohomologyEquiv {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) (k : ℕ) :
    Mod2CapProduct.Cohomology E k ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology (eilenbergPullback p b₀ m : SSet.{0}) k :=
  let hex := eilenbergPullbackRetract p b₀ m hconn
  cohomologyEquivOfRetract (eilenbergPullback p b₀ m).ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 k

/-- Cohomology isomorphism `H^k(B; 𝔽₂) ≃ₗ H^k(eilenbergSub B b₀ m; 𝔽₂)`. -/
def eilenbergBase_cohomologyEquiv {B : SSet.{0}} [KanComplex B] (b₀ : B _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) (k : ℕ) :
    Mod2CapProduct.Cohomology B k ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology (eilenbergSub B b₀ m : SSet.{0}) k :=
  let hex := eilenbergRetract b₀ m hconn
  cohomologyEquivOfRetract (eilenbergSub B b₀ m).ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1 hex.choose_spec.choose_spec.2.2.1 k

/-- Naturality of `IsTransgression` along any commuting square of simplicial sets. -/
lemma isTransgression_natural {E₁ B₁ E₂ B₂ : SSet.{0}} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (fE : E₁ ⟶ E₂) (fB : B₁ ⟶ B₂) (hcomm : fE ≫ p₂ = p₁ ≫ fB)
    {b₁ : B₁ _⦋0⦌} {b₂ : B₂ _⦋0⦌} (hb : fB.app (op ⦋0⦌) b₁ = b₂)
    (fF : (fiberSubcomplex p₁ b₁ : SSet.{0}) ⟶ (fiberSubcomplex p₂ b₂ : SSet.{0}))
    (hfF : fF ≫ (fiberSubcomplex p₂ b₂).ι = (fiberSubcomplex p₁ b₁).ι ≫ fE)
    {q : ℕ} {x : Mod2CapProduct.Cohomology (fiberSubcomplex p₂ b₂ : SSet.{0}) q}
    {y : Mod2CapProduct.Cohomology B₂ (q + 1)} (h : IsTransgression p₂ b₂ q x y) :
    IsTransgression p₁ b₁ q (Mod2CapProduct.cohomologyMap fF q x) (Mod2CapProduct.cohomologyMap fB (q + 1) y) := by
  unfold IsTransgression at h ⊢
  have hfE_F : ∀ (m : SimplexCategoryᵒᵖ) (σ : E₁.obj m), σ ∈ (fiberSubcomplex p₁ b₁).obj m →
      fE.app m σ ∈ (fiberSubcomplex p₂ b₂).obj m := fun m σ hσ => by
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₁ _).mp hσ with ⟨φ, hφ⟩
    have h1 : p₂.app m (fE.app m σ) = fB.app m (p₁.app m σ) := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm m) σ
    have h2 : fB.app m (B₁.map φ.op b₁) = B₂.map φ.op (fB.app (op ⦋0⦌) b₁) := ConcreteCategory.congr_hom (fB.naturality φ.op) b₁
    exact (Subcomplex.mem_ofSimplex_obj_iff b₂ _).mpr ⟨φ, by rw [← hb, ← h2, hφ, ← h1]⟩
  have hfB_b : ∀ (m : SimplexCategoryᵒᵖ) (σ : B₁.obj m), σ ∈ (basepointSubcomplex B₁ b₁).obj m →
      fB.app m σ ∈ (basepointSubcomplex B₂ b₂).obj m := fun m σ hσ => by
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₁ _).mp hσ with ⟨φ, hφ⟩
    have h2 : fB.app m (B₁.map φ.op b₁) = B₂.map φ.op (fB.app (op ⦋0⦌) b₁) := ConcreteCategory.congr_hom (fB.naturality φ.op) b₁
    exact (Subcomplex.mem_ofSimplex_obj_iff b₂ _).mpr ⟨φ, by rw [← hb, ← h2, hφ]⟩
  have hδ : coboundaryConnect E₁ (fiberSubcomplex p₁ b₁) q (Mod2CapProduct.cohomologyMap fF q x) =
      pairRelMap fE hfE_F (q + 1) (coboundaryConnect E₂ (fiberSubcomplex p₂ b₂) q x) := by
    refine Quotient.inductionOn' x fun α => ?_
    change relCohomologyMk E₁ (fiberSubcomplex p₁ b₁) (q + 1) _ = relCohomologyMk E₁ (fiberSubcomplex p₁ b₁) (q + 1) _
    rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let β : Mod2Cochain E₁ q := extendZero E₁ (fiberSubcomplex p₁ b₁) q (Mod2CapProduct.cochainMap fF q α.1) +
      Mod2CapProduct.cochainMap fE q (extendZero E₂ (fiberSubcomplex p₂ b₂) q α.1)
    refine ⟨⟨β, funext fun ⟨σ, hσ⟩ => ?_⟩, Subtype.ext (funext fun σ => ?_)⟩
    · change extendZero E₁ (fiberSubcomplex p₁ b₁) q (Mod2CapProduct.cochainMap fF q α.1) σ +
        extendZero E₂ (fiberSubcomplex p₂ b₂) q α.1 (fE.app (op ⦋q⦌) σ) = 0
      have hfFσ : (fF.app (op ⦋q⦌) (⟨σ, hσ⟩ : (fiberSubcomplex p₁ b₁ : SSet.{0}) _⦋q⦌)).1 = fE.app (op ⦋q⦌) σ := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hfF (op ⦋q⦌)) (⟨σ, hσ⟩ : (fiberSubcomplex p₁ b₁ : SSet.{0}) _⦋q⦌)
        exact h
      simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hσ, dif_pos (hfE_F (op ⦋q⦌) σ hσ)]
      have heq : (⟨fE.app (op ⦋q⦌) σ, hfE_F (op ⦋q⦌) σ hσ⟩ : (fiberSubcomplex p₂ b₂ : SSet.{0}) _⦋q⦌) =
          fF.app (op ⦋q⦌) ⟨σ, hσ⟩ := Subtype.ext hfFσ.symm
      rw [heq]; exact zmod2_add_self _
    · change Mod2CapProduct.coboundary E₁ q β σ =
        Mod2CapProduct.coboundary E₁ q (extendZero E₁ (fiberSubcomplex p₁ b₁) q (Mod2CapProduct.cochainMap fF q α.1)) σ -
        Mod2CapProduct.cochainMap fE (q + 1) (Mod2CapProduct.coboundary E₂ q (extendZero E₂ (fiberSubcomplex p₂ b₂) q α.1)) σ
      rw [map_add, Pi.add_apply, ← Mod2CapProduct.cochainMap_coboundary, zmod2_sub_eq_add]
  have hB : pairRelMap fB hfB_b (q + 1) ((relToAbsBasepointEquiv B₂ b₂ q).symm y) =
      (relToAbsBasepointEquiv B₁ b₁ q).symm (Mod2CapProduct.cohomologyMap fB (q + 1) y) := by
    apply (relToAbsBasepointEquiv B₁ b₁ q).injective; rw [LinearEquiv.apply_symm_apply]
    obtain ⟨z, rfl⟩ := (relToAbsBasepointEquiv B₂ b₂ q).surjective y
    rw [LinearEquiv.symm_apply_apply]; exact Quotient.inductionOn' z fun _ => rfl
  rw [hδ, h, ← hB]
  refine Quotient.inductionOn' ((relToAbsBasepointEquiv B₂ b₂ q).symm y) fun c =>
    congrArg (relCohomologyMk E₁ (fiberSubcomplex p₁ b₁) (q + 1)) <| Subtype.ext <| funext fun σ => ?_
  have h1 : p₂.app (op ⦋q + 1⦌) (fE.app (op ⦋q + 1⦌) σ) = fB.app (op ⦋q + 1⦌) (p₁.app (op ⦋q + 1⦌) σ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋q + 1⦌)) σ
  change c.1 (p₂.app (op ⦋q + 1⦌) (fE.app (op ⦋q + 1⦌) σ)) = c.1 (fB.app (op ⦋q + 1⦌) (p₁.app (op ⦋q + 1⦌) σ))
  rw [h1]

end EilenbergPullback

/-! ### 2. `E_1` Vanishing and `E_2` Edge Isomorphisms Over Reduced Bases -/

section SerreE1E2

/-- On a connected Kan complex `F` (`Subsingleton (kanPi F f₀ 0)`), every `0`-cohomology class is
a scalar multiple of `cohomologyOne F`. -/
lemma h0_eq_smul_one_of_connected {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌)
    (h0 : Subsingleton (kanPi F f₀ 0)) (u : Mod2CapProduct.Cohomology F 0) :
    u = evalAtBasepoint f₀ u • Mod2CapProduct.cohomologyOne F := by
  refine Quotient.inductionOn' u fun c => congrArg (cohomologyMk F 0) <| Subtype.ext <| funext fun v => ?_
  let s : F.PtSimplex 0 f₀ := { map := SSet.yonedaEquiv.symm v, comm := boundary.hom_ext₀ }
  obtain ⟨R⟩ := kanPiMk_eq_iff.mp (h0.elim (kanPiMk RelativeMorphism.const) (kanPiMk s))
  have hd := congrFun c.2 (SSet.yonedaEquiv R.map)
  rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two] at hd
  have hd0 : F.δ 0 (SSet.yonedaEquiv R.map) = f₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, R.δ_castSucc_map]
    exact SSet.yonedaEquiv_const f₀
  have hd1 : F.δ 1 (SSet.yonedaEquiv R.map) = v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 2) = (Fin.last 0).succ from rfl, R.δ_succ_map]
    exact SSet.yonedaEquiv.apply_symm_apply v
  rw [hd0, hd1] at hd
  change c.1 v = c.1 f₀ * 1; rw [mul_one]
  exact eq_of_sub_eq_zero (by rw [zmod2_sub_eq_add, add_comm]; exact hd)

/-- If `B'` is `(m - 1)`-reduced, then `E_1^{r, q}` vanishes for all `0 < r < m`. -/
lemma e1_vanish_of_lt_m {E' B' : SSet.{0}} (p' : E' ⟶ B') {b₀' : B' _⦋0⦌} {m r : ℕ}
    (hred : ∀ k < m, ∀ σ : B' _⦋k⦌, σ = constSimplex b₀' k) (hr0 : 0 < r) (hrm : r < m) (q : ℕ) :
    Subsingleton ((serreDGA p').E 1 r q) := by
  have hempty : IsEmpty (B'.nonDegenerate r) := ⟨fun ⟨σ, hσ⟩ => hσ <| by
    rw [hred r hrm σ]; exact ⟨0, hr0, ⦋r⦌.const ⦋0⦌ 0, b₀', rfl⟩⟩
  exact (e1PullbackEquiv p' r (r + q)).toEquiv.subsingleton

/-- If `H^q(F; 𝔽₂) = 0` for a Kan fibration `p' : E' ⟶ B'` over a `0`-reduced base `B'`, then
`E_1^{r, q}` vanishes for all `r : ℕ`. -/
lemma e1_vanish_of_fiber_vanish {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀') {q : ℕ}
    (hFq : Subsingleton (Mod2CapProduct.Cohomology (kanFiber p' b₀' : SSet.{0}) q)) (r : ℕ) :
    Subsingleton ((serreDGA p').E 1 r q) := by
  have hN : Subsingleton (NormCohomology (kanFiber p' b₀' : SSet.{0}) q) :=
    (normCohomologyEquiv _ q).toEquiv.subsingleton
  have hpi : ∀ b : B'.nonDegenerate r,
      Subsingleton (NormRelCohomology (simplexPullback p' b.1) (pullbackBoundary p' b.1) (r + q)) := fun b =>
    (simplexPullback_relCohomologyEquiv p' hB0 b.1 q).toEquiv.subsingleton
  exact (e1PullbackEquiv p' r (r + q)).toEquiv.subsingleton

/-- Chain map `NormCochain B' r →ₗ (serreDGA p').E 1 r 0`. -/
private def e1BaseMap {E' B' : SSet.{0}} (p' : E' ⟶ B') (r : ℕ) :
    NormCochain B' r →ₗ[ZMod 2] (serreDGA p').E 1 r 0 where
  toFun α := (serreDGA p').pageMk 1 r (r + 0)
    ⟨normCochainMap p' r α, normCochainMap_mem_baseFilt p' r α, by
      change normCoboundary E' r (normCochainMap p' r α) ∈ baseFilt p' (r + 1) (r + 1)
      rw [← normCochainMap_coboundary]; exact normCochainMap_mem_baseFilt p' (r + 1) _⟩
  map_add' _ _ := by rw [← map_add]; congr 1
  map_smul' c _ := by change (serreDGA p').pageMk 1 r (r + 0) _ = c • (serreDGA p').pageMk 1 r (r + 0) _; rw [← map_smul]; congr 1

private lemma e1BaseMap_d {E' B' : SSet.{0}} (p' : E' ⟶ B') (r : ℕ) (α : NormCochain B' r) :
    (serreDGA p').dPage 1 r 0 (by omega) (e1BaseMap p' r α) = e1BaseMap p' (r + 1) (normCoboundary B' r α) := by
  change (serreDGA p').pageCast 1 rfl (by omega : (r + 0) + 1 = (r + 1) + 0)
    ((serreDGA p').diff 1 r (r + 0) ((serreDGA p').pageMk 1 r (r + 0) _)) =
    (serreDGA p').pageMk 1 (r + 1) ((r + 1) + 0) _
  rw [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk]
  congr 1; apply Subtype.ext; exact (normCochainMap_coboundary p' r α).symm

private def normCochainND (B' : SSet.{0}) (r : ℕ) :
    NormCochain B' r ≃ₗ[ZMod 2] (B'.nonDegenerate r → ZMod 2) :=
  LinearEquiv.ofBijective
    { toFun := fun α b => α.1 b.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ⟨fun α β h => Subtype.ext <| funext fun σ => by
        by_cases hnd : σ ∈ B'.nonDegenerate r
        · exact congrFun h ⟨σ, hnd⟩
        · have hdeg : σ ∈ B'.degenerate r := by simpa [SSet.nonDegenerate] using hnd
          rw [α.2 σ hdeg, β.2 σ hdeg],
     fun f => ⟨⟨fun σ => if h : σ ∈ B'.nonDegenerate r then f ⟨σ, h⟩ else 0,
        fun σ hdeg => by dsimp only; rw [dif_neg (fun hnd => hnd hdeg)]⟩,
      funext fun b => dif_pos b.2⟩⟩

private def evalBaseSimplex {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0))
    (r : ℕ) (b : B'.nonDegenerate r) :
    NormRelCohomology (simplexPullback p' b.1) (pullbackBoundary p' b.1) (r + 0) ≃ₗ[ZMod 2] ZMod 2 :=
  let isoF := simplexPullback_fiber_iso p' hB0 b.1
  let e0 := (kanFibration_over_simplex_relCohomologyEquiv (simplexPullbackProj p' b.1) r).trans
    ((normRelCohomologyCast _ _ (Nat.zero_add r).symm).trans (crossOmegaEquiv r 0 _).symm)
  let f₀b : (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0}) _⦋0⦌ := isoF.inv.app (op ⦋0⦌) f₀
  have hFb0 : ∀ u : Mod2CapProduct.Cohomology (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0}) 0,
      u = evalAtBasepoint f₀b u • Mod2CapProduct.cohomologyOne _ := fun u => by
    let u' := Mod2CapProduct.cohomologyMap isoF.inv 0 u
    have hu' := h0_eq_smul_one_of_connected f₀ hF0 u'
    have hback : Mod2CapProduct.cohomologyMap isoF.hom 0 u' = u := by
      dsimp only [u']
      refine Quotient.inductionOn' u fun c => ?_
      change cohomologyMk _ 0 _ = cohomologyMk _ 0 c
      congr 1; apply Subtype.ext; funext σ
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app isoF.hom_inv_id (op ⦋0⦌)) σ
      exact congrArg c.1 h
    have h1 : Mod2CapProduct.cohomologyMap isoF.hom 0 (Mod2CapProduct.cohomologyOne _) = Mod2CapProduct.cohomologyOne _ := rfl
    have hev : evalAtBasepoint f₀ u' = evalAtBasepoint f₀b u := by
      dsimp only [u']; exact Quotient.inductionOn' u fun _ => rfl
    calc u = Mod2CapProduct.cohomologyMap isoF.hom 0 u' := hback.symm
      _ = Mod2CapProduct.cohomologyMap isoF.hom 0 (evalAtBasepoint f₀ u' • Mod2CapProduct.cohomologyOne _) := by rw [← hu']
      _ = evalAtBasepoint f₀b u • Mod2CapProduct.cohomologyOne _ := by rw [map_smul, h1, hev]
  let eZ : NormCohomology (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0}) 0 ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofBijective ((evalAtBasepoint f₀b).comp (normCohomologyEquiv _ 0).toLinearMap)
      ⟨(LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => by
          apply (normCohomologyEquiv _ 0).injective; rw [map_zero]
          rw [hFb0 (normCohomologyEquiv _ 0 x), show evalAtBasepoint f₀b (normCohomologyEquiv _ 0 x) = 0 from hx, zero_smul])),
       fun c => ⟨c • (normCohomologyEquiv _ 0).symm (Mod2CapProduct.cohomologyOne _), by
         change evalAtBasepoint f₀b (normCohomologyEquiv _ 0 (c • (normCohomologyEquiv _ 0).symm (Mod2CapProduct.cohomologyOne _))) = c
         rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]; change c * 1 = c; rw [mul_one]⟩⟩
  e0.trans eZ

private lemma strictMono_bijective_fin_eq_id {n : ℕ} (f : Fin n → Fin n)
    (hmono : Monotone f) (hsurj : Function.Surjective f) (i : Fin n) : f i = i := by
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hsm : StrictMono f := hmono.strictMono_of_injective hbij.1
  have hle : ∀ j : Fin n, j.1 ≤ (f j).1 := fun ⟨k, hk⟩ => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : k ≤ (f ⟨k, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (f ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (f ⟨k + 1, hk⟩).1 :=
        hsm (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).1; omega
  have hsum : ∑ j : Fin n, j.1 = ∑ j : Fin n, (f j).1 :=
    (Fintype.sum_equiv (Equiv.ofBijective f hbij) (fun j => (f j).1) (fun j => j.1) (fun _ => rfl)).symm
  exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)).symm

private lemma evalBaseSimplex_omega {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0))
    (r : ℕ) (b : B'.nonDegenerate r) :
    evalBaseSimplex p' hB0 f₀ hF0 r b (normRelCohomologyMap (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary r)
      (simplexPullbackProj p' b.1) (fun _ _ h => h) r
      (normRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨omegaCochain r, omegaCochain_cocycle r⟩)) = 1 := by
  let Fb : SSet.{0} := (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0})
  change evalAtBasepoint _ (normCohomologyEquiv Fb 0 ((crossOmegaEquiv r 0 Fb).symm
    (normRelCohomologyCast (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) (Nat.zero_add r).symm
      (kanFibration_over_simplex_relCohomologyEquiv (simplexPullbackProj p' b.1) r
        (normRelCohomologyMap (simplexPullbackProj p' b.1) (fun _ _ h => h) r
          (normRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨omegaCochain r, omegaCochain_cocycle r⟩)))))) = 1
  rw [kanFibration_over_simplex_relCohomologyEquiv_proj]
  have hcross : normRelCohomologyCast (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) (Nat.zero_add r).symm
      (normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) Fb) (A₂ := SSet.boundary r)
        (fst Δ[r] Fb) (fun _ _ h => h) r (normRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨omegaCochain r, omegaCochain_cocycle r⟩)) =
      crossOmegaEquiv r 0 Fb ((normCohomologyEquiv Fb 0).symm (Mod2CapProduct.cohomologyOne Fb)) := by
    have hone : (normCohomologyEquiv Fb 0).symm (Mod2CapProduct.cohomologyOne Fb) =
        normCohomologyMk Fb 0 ⟨⟨fun _ => 1, fun _ ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim⟩,
          Subtype.ext (funext fun σ => by change (1 : ZMod 2) + 1 = 0; decide)⟩ := by
      apply (normCohomologyEquiv Fb 0).injective; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hone, crossOmegaEquiv_mk]
    have hcastMk : ∀ {m n : ℕ} (h : m = n) (c : normRelCocycles (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) m),
        normRelCohomologyCast (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) h (normRelCohomologyMk _ _ m c) =
          normRelCohomologyMk _ _ n ⟨⟨⟨cochainCast _ h c.1.1.1, cochainCast_mem_norm _ h c.1.1.2⟩,
            by subst h; intro σ hσ; change cochainCast (Δ[r] ⊗ Fb) rfl c.1.1.1 σ = 0; rw [cochainCast_refl]; exact c.1.2 σ hσ⟩,
            by subst h; apply Subtype.ext; apply Subtype.ext; change Mod2CapProduct.coboundary _ _ (cochainCast _ rfl c.1.1.1) = 0; rw [cochainCast_refl]; exact congrArg (fun z => z.1.1) c.2⟩ := by
      rintro _ _ rfl c
      change normRelCohomologyMk _ _ _ c = _
      congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact (cochainCast_refl _ _ _).symm
    refine (hcastMk (Nat.zero_add r).symm _).trans ?_
    refine congrArg (normRelCohomologyMk (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) (0 + r))
      (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
    change cochainCast (Δ[r] ⊗ Fb) (Nat.zero_add r).symm (fun y => (omegaCochain r).1.1 y.1) σ =
      1 * (omegaCochain r).1.1 (((Δ[r] ⊗ Fb).map (backFace 0 r).op σ).1)
    rw [one_mul]
    have hc2 : ∀ {m : ℕ} (h : r = m) (w : (Δ[r] ⊗ Fb) _⦋m⦌)
        (f : ⦋r⦌ ⟶ ⦋m⦌) (_ : ∀ i : Fin (r + 1), (f.toOrderHom i).1 = i.1),
        cochainCast (Δ[r] ⊗ Fb) h (fun y => (omegaCochain r).1.1 y.1) w = (omegaCochain r).1.1 (((Δ[r] ⊗ Fb).map f.op w).1) := by
      rintro _ rfl w f hf; rw [cochainCast_refl, show f = 𝟙 ⦋r⦌ from by ext i; exact hf i, show (𝟙 ⦋r⦌).op = 𝟙 (op ⦋r⦌) from rfl]
      exact congrArg (fun z => (omegaCochain r).1.1 z.1) (ConcreteCategory.congr_hom ((Δ[r] ⊗ Fb).map_id (op ⦋r⦌)) w).symm
    exact hc2 (Nat.zero_add r).symm σ (backFace 0 r) (fun _ => Nat.zero_add _)
  rw [hcross, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]; rfl

private lemma e1BaseMap_bijective {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0)) (r : ℕ) :
    Function.Bijective (e1BaseMap p' r) := by
  let Φ : (serreDGA p').E 1 r 0 ≃ₗ[ZMod 2] (B'.nonDegenerate r → ZMod 2) :=
    (e1PullbackEquiv p' r (r + 0)).trans (LinearEquiv.piCongrRight (evalBaseSimplex p' hB0 f₀ hF0 r))
  suffices hcomp : (Φ : _ → _) ∘ (e1BaseMap p' r) = normCochainND B' r by
    exact (Function.Bijective.of_comp_iff' Φ.bijective _).mp (hcomp ▸ (normCochainND B' r).bijective)
  funext α; funext b
  have hpb : e1PullbackEquiv p' r (r + 0) (e1BaseMap p' r α) b =
      (α.1 b.1) • normRelCohomologyMap (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary r)
        (simplexPullbackProj p' b.1) (fun _ _ h => h) r
        (normRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨omegaCochain r, omegaCochain_cocycle r⟩) := by
    change e1PullbackEquiv p' r (r + 0) ((serreDGA p').pageMk 1 r (r + 0) _) b = _
    rw [e1PullbackEquiv_mk, ← map_smul, ← map_smul]
    refine congrArg (normRelCohomologyMk _ _ r) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_)
    have hx2 : p'.app (op ⦋r⦌) x.1.1 = B'.map (stdSimplex.objEquiv x.1.2).op b.1 := x.2
    change α.1 (p'.app (op ⦋r⦌) x.1.1) = α.1 b.1 * (if x.1.2 = stdSimplex.objEquiv.symm (𝟙 ⦋r⦌) then 1 else 0)
    rw [hx2]; split_ifs with hx
    · rw [hx, Equiv.apply_symm_apply, show (𝟙 ⦋r⦌).op = 𝟙 (op ⦋r⦌) from rfl, B'.map_id, mul_one]; rfl
    · rw [mul_zero]; refine α.2 _ ?_
      have hns : ¬Function.Surjective (stdSimplex.objEquiv x.1.2).toOrderHom := fun hsurj => hx <|
        stdSimplex.objEquiv.injective (by
          rw [Equiv.apply_symm_apply]; ext i
          exact congrArg Fin.val (strictMono_bijective_fin_eq_id _ (stdSimplex.objEquiv x.1.2).toOrderHom.monotone hsurj i))
      have hbd : x.1.2 ∈ (SSet.boundary r).obj (op ⦋r⦌) := by
        rw [SSet.mem_boundary_iff_notMem_range]
        simp only [Function.Surjective, not_forall, not_exists] at hns
        rcases hns with ⟨j, hj⟩; exact ⟨j, fun ⟨i, hi⟩ => hj i hi⟩
      rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
      rw [← hfac, op_comp, B'.map_comp]; exact ⟨m, hm, φ, B'.map ι.op b.1, rfl⟩
  change evalBaseSimplex p' hB0 f₀ hF0 r b (e1PullbackEquiv p' r (r + 0) (e1BaseMap p' r α) b) = α.1 b.1
  rw [hpb, map_smul, evalBaseSimplex_omega p' hB0 f₀ hF0 r b, smul_eq_mul, mul_one]

/-- `serreBaseEdgeMap p' 2 r le_rfl : H^r(B'; 𝔽₂) →ₗ (serreDGA p').E 2 r 0` is bijective for every `r : ℕ`. -/
theorem serreBaseEdgeMap_bijective {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0)) (r : ℕ) :
    Function.Bijective (serreBaseEdgeMap p' 2 r le_rfl) := by
  have hbij := e1BaseMap_bijective p' hB0 f₀ hF0
  have hker : ∀ y : (serreDGA p').E 1 r 0,
      y ∈ LinearMap.ker ((serreDGA p').diff 1 r (r + 0)) ↔ (serreDGA p').dPage 1 r 0 (by omega) y = 0 := fun y => by
    simp only [LinearMap.mem_ker, FilteredMod2DGA.dPage, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  have hinc0 : ∀ y : (serreDGA p').E 1 0 0, y ∈ (serreDGA p').incomingRange 1 0 (0 + 0) → y = 0 := fun y hy => by
    unfold FilteredMod2DGA.incomingRange at hy; rw [dif_neg (by omega), Submodule.mem_bot] at hy; exact hy
  have hincS : ∀ (r' : ℕ) (y : (serreDGA p').E 1 (r' + 1) 0),
      y ∈ (serreDGA p').incomingRange 1 (r' + 1) ((r' + 1) + 0) →
      ∃ w : (serreDGA p').E 1 r' 0, (serreDGA p').dPage 1 r' 0 (by omega) w = y := fun r' y hy => by
    unfold FilteredMod2DGA.incomingRange at hy; rw [dif_pos (by omega)] at hy
    rcases hy with ⟨w, hw⟩
    refine ⟨(serreDGA p').pageCast 1 (by omega) (by omega) w, ?_⟩
    change (serreDGA p').pageCast 1 rfl (by omega) ((serreDGA p').diff 1 r' (r' + 0) ((serreDGA p').pageCast 1 (by omega) (by omega) w)) = y
    rw [pageCast_diff_eq, pageCast_trans_eq]; exact hw
  have hserre_mk : ∀ (α : normCocycles B' r),
      serreBaseEdgeMap p' 2 r le_rfl (normCohomologyEquiv B' r (normCohomologyMk B' r α)) =
        (serreDGA p').pageMk 2 r (r + 0) ⟨normCochainMap p' r α.1, normCochainMap_mem_baseFilt p' r α.1, by
          change normCoboundary E' r (normCochainMap p' r α.1) ∈ baseFilt p' (r + 2) (r + 1)
          rw [← normCochainMap_coboundary, show normCoboundary B' r α.1 = 0 from α.2, map_zero]
          exact (baseFilt p' _ _).zero_mem⟩ := fun α => by
    unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  refine ⟨(LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_)), fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (normCohomologyEquiv B' r).surjective x
    refine Quotient.inductionOn' w (fun α hα => ?_) hx
    change serreBaseEdgeMap p' 2 r le_rfl (normCohomologyEquiv B' r (normCohomologyMk B' r α)) = 0 at hα
    rw [hserre_mk] at hα
    have hps := (congrArg ((serreDGA p').pageSuccEquiv 1 r (r + 0)) hα).trans (map_zero _)
    rw [FilteredMod2DGA.pageSuccEquiv_mk] at hps
    have hmem : e1BaseMap p' r α.1 ∈ (serreDGA p').incomingRange 1 r (r + 0) := by
      have hps' := (Submodule.Quotient.mk_eq_zero _).mp hps
      exact hps'
    change normCohomologyEquiv B' r (normCohomologyMk B' r α) = 0
    rw [map_eq_zero_iff _ (normCohomologyEquiv B' r).injective, normCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases r with
    | zero =>
      rw [normCoboundaries, Submodule.mem_bot]
      exact Subtype.ext ((hbij 0).1 ((hinc0 _ hmem).trans (map_zero _).symm))
    | succ r' =>
      rcases hincS r' _ hmem with ⟨u, hu⟩; obtain ⟨β, rfl⟩ := (hbij r').2 u
      rw [e1BaseMap_d] at hu; exact ⟨β, Subtype.ext ((hbij (r' + 1)).1 hu)⟩
  · obtain ⟨⟨y, hy⟩, hzy⟩ := Quotient.exists_rep ((serreDGA p').pageSuccEquiv 1 r (r + 0) z)
    obtain ⟨α, rfl⟩ := (hbij r).2 y
    have hα : normCoboundary B' r α = 0 := (hbij (r + 1)).1 (by rw [← e1BaseMap_d, (hker _).mp hy, map_zero])
    refine ⟨normCohomologyEquiv B' r (normCohomologyMk B' r ⟨α, hα⟩), ((serreDGA p').pageSuccEquiv 1 r (r + 0)).injective ?_⟩
    rw [hserre_mk, FilteredMod2DGA.pageSuccEquiv_mk]; exact hzy

/-- `serreFiberEdgeMap p' b₀' q : (serreDGA p').Page 2 0 q →ₗ H^q(F; 𝔽₂)` is bijective for all `q : ℕ`
when `B'` is `1`-reduced (`m ≥ 2`). -/
theorem serreFiberEdgeMap_bijective {E' B' : SSet.{0}} (p' : E' ⟶ B') {b₀' : B' _⦋0⦌} {m : ℕ}
    (hm : 2 ≤ m) (hred : ∀ k < m, ∀ σ : B' _⦋k⦌, σ = constSimplex b₀' k) (q : ℕ) :
    Function.Bijective (serreFiberEdgeMap p' b₀' q) := by
  have hE11 : Subsingleton ((serreDGA p').E 1 1 q) := e1_vanish_of_lt_m p' hred (by omega) (by omega) q
  have hB0 : ∀ v : B' _⦋0⦌, v = b₀' := fun v => (hred 0 (by omega) v).trans (by
    change B'.map (⦋0⦌.const ⦋0⦌ 0).op b₀' = b₀'
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm, op_id]
    exact ConcreteCategory.congr_hom (B'.map_id (op ⦋0⦌)) b₀')
  let b0nd : B'.nonDegenerate 0 := ⟨b₀', mem_nonDegenerate_zero B' b₀'⟩
  have huniq : ∀ b : B'.nonDegenerate 0, b = b0nd := fun b => Subtype.ext (hB0 b.1)
  let isoFib : simplexPullback p' b₀' ≅ (fiberSubcomplex p' b₀' : SSet.{0}) :=
    { hom := { app := fun r => TypeCat.ofHom fun x => ⟨x.1.1, (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mpr ⟨stdSimplex.objEquiv x.1.2, x.2.symm⟩⟩
               naturality := fun _ _ _ => rfl }
      inv := { app := fun r => TypeCat.ofHom fun y => ⟨(y.1, stdSimplex.objEquiv.symm (r.unop.const ⦋0⦌ 0)), by
                 rcases (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mp y.2 with ⟨φ, hφ⟩
                 rw [← hφ, show φ = r.unop.const ⦋0⦌ 0 from by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)]; rfl⟩
               naturality := fun _ _ _ => by ext y; apply Subtype.ext; exact Prod.ext rfl (stdSimplex.objEquiv.injective (by ext a; rfl)) }
      hom_inv_id := by
        ext r x; apply Subtype.ext; refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
        ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x.1.2).toOrderHom a).2)).symm
      inv_hom_id := by ext _ _; rfl }
  have hbd_empty : ∀ (k : ℕ) (x : (simplexPullback p' b₀') _⦋k⦌), x ∉ (pullbackBoundary p' b₀').obj (op ⦋k⦌) :=
    fun k x hx => by
      have hx' : x.1.2 ∈ (SSet.boundary 0).obj (op ⦋k⦌) := hx
      rw [SSet.mem_boundary_iff_notMem_range] at hx'; rcases hx' with ⟨j, hj⟩
      exact hj ⟨0, Fin.ext (by omega)⟩
  let fCoc : normRelCocycles (simplexPullback p' b₀') (pullbackBoundary p' b₀') q →ₗ[ZMod 2]
      normCocycles (fiberSubcomplex p' b₀' : SSet.{0}) q :=
    { toFun := fun c => ⟨normCochainMap isoFib.inv q c.1.1, by
        change normCoboundary _ q (normCochainMap isoFib.inv q c.1.1) = 0
        rw [← normCochainMap_coboundary, show normCoboundary _ q c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let gCoc : normCocycles (fiberSubcomplex p' b₀' : SSet.{0}) q →ₗ[ZMod 2]
      normRelCocycles (simplexPullback p' b₀') (pullbackBoundary p' b₀') q :=
    { toFun := fun c => ⟨⟨normCochainMap isoFib.hom q c.1, fun σ h => absurd h (hbd_empty q σ)⟩,
        Subtype.ext (by change normCoboundary _ q (normCochainMap isoFib.hom q c.1) = 0
                        rw [← normCochainMap_coboundary, show normCoboundary _ q c.1 = 0 from c.2, map_zero])⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  let eRel : NormRelCohomology (simplexPullback p' b₀') (pullbackBoundary p' b₀') q ≃ₗ[ZMod 2]
      NormCohomology (fiberSubcomplex p' b₀' : SSet.{0}) q :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ (normRelCoboundaries _ _ q) (normCoboundaries _ q) fCoc (by
        cases q with
        | zero => simp [normRelCoboundaries, normCoboundaries]
        | succ k => rintro _ ⟨β, rfl⟩; exact ⟨normCochainMap isoFib.inv k β.1, Subtype.ext (normCochainMap_coboundary isoFib.inv k β.1).symm⟩))
      (Submodule.mapQ (normCoboundaries _ q) (normRelCoboundaries _ _ q) gCoc (by
        cases q with
        | zero => simp [normRelCoboundaries, normCoboundaries]
        | succ k => rintro _ ⟨β, rfl⟩; exact ⟨⟨normCochainMap isoFib.hom k β, fun σ h => absurd h (hbd_empty k σ)⟩,
                      Subtype.ext (Subtype.ext (normCochainMap_coboundary isoFib.hom k β).symm)⟩))
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (normCohomologyMk _ q) <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change c.1.1 ((isoFib.inv ≫ isoFib.hom).app (op ⦋q⦌) σ) = c.1.1 σ; rw [isoFib.inv_hom_id]; rfl)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (normRelCohomologyMk _ _ q) <| Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change c.1.1.1 ((isoFib.hom ≫ isoFib.inv).app (op ⦋q⦌) σ) = c.1.1.1 σ
        exact congrArg c.1.1.1 (ConcreteCategory.congr_hom (NatTrans.congr_app isoFib.hom_inv_id (op ⦋q⦌)) σ))
  let eE2E1 : (serreDGA p').Page 2 0 q ≃ₗ[ZMod 2] (serreDGA p').Page 1 0 q :=
    ((serreDGA p').pageSuccEquiv 1 0 q).trans <|
      LinearEquiv.ofBijective
        ((LinearMap.ker ((serreDGA p').diff 1 0 q)).subtype.comp <|
          Submodule.liftQ _ LinearMap.id (fun ⟨x, _⟩ hx => Subtype.ext <| by
            change x ∈ (serreDGA p').incomingRange 1 0 q at hx; unfold FilteredMod2DGA.incomingRange at hx
            rw [dif_neg (by omega), Submodule.mem_bot] at hx; exact hx))
        ⟨(LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun ⟨y, _⟩ hy => by
            have hy0 : y = 0 := hy; subst hy0; exact Submodule.zero_mem _) hx)),
         fun y => ⟨Submodule.Quotient.mk ⟨y, by
           rw [LinearMap.mem_ker]
           exact ((serreDGA p').pageCast 1 (Nat.zero_add 1) (by omega : q + 1 = 1 + q)).injective
             (hE11.elim _ ((serreDGA p').pageCast 1 (Nat.zero_add 1) (by omega : q + 1 = 1 + q) 0))⟩, rfl⟩⟩
  let eAll := eE2E1.trans ((e1PullbackEquiv p' 0 q).trans
    ((LinearEquiv.ofBijective (LinearMap.proj b0nd) ⟨fun f g h => funext fun b => by rw [huniq b]; exact h,
      fun v => ⟨fun b => (huniq b).symm ▸ v, by simp⟩⟩).trans (eRel.trans (normCohomologyEquiv _ q))))
  have heq : (serreFiberEdgeMap p' b₀' q : _ → _) = eAll := funext fun x => Quotient.inductionOn' x fun _ => rfl
  rw [heq]; exact eAll.bijective

end SerreE1E2

/-! ### 3. Sanity Check -/

/-- Non-vacuous witness: `serreBaseEdgeMap_bijective` and `serreFiberEdgeMap_bijective` apply
to the trivial fibration `fst : Δ[0] ⊗ Δ[0] ⟶ Δ[0]`. -/
theorem serreE2Edge_sanity (r q : ℕ) :
    Function.Bijective (serreBaseEdgeMap (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 2 r le_rfl) ∧
    Function.Bijective (serreFiberEdgeMap (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) q) := by
  let b₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hsub0 : ∀ (k : ℕ) (x y : (Δ[0] : SSet.{0}) _⦋k⦌), x = y := fun _ x y =>
    stdSimplex.objEquiv.injective (by
      ext a
      have hx0 : ((stdSimplex.objEquiv x).toOrderHom a).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x).toOrderHom a).2)
      have hy0 : ((stdSimplex.objEquiv y).toOrderHom a).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv y).toOrderHom a).2)
      exact hx0.trans hy0.symm)
  have : HomotopicalAlgebra.Fibration (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨k, ⟨i⟩⟩ := h
    refine ⟨fun {u v} _ => ⟨⟨⟨lift v (SSet.const b₀), by ext, by ext⟩⟩⟩⟩
  have hred : ∀ k < 2, ∀ σ : (Δ[0] : SSet.{0}) _⦋k⦌, σ = constSimplex b₀ k := fun k _ σ => hsub0 k σ _
  have hB0 : ∀ v : (Δ[0] : SSet.{0}) _⦋0⦌, v = b₀ := fun v => hsub0 0 v b₀
  let f₀ : (kanFiber (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) b₀ : SSet.{0}) _⦋0⦌ :=
    ⟨(b₀, b₀), (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩
  have hF0 : Subsingleton (kanPi (kanFiber (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) b₀) f₀ 0) :=
    ⟨fun a b => by
      dsimp only [kanPi] at a b
      obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
      congr 1; apply RelativeMorphism.ext; ext q x; apply Subtype.ext
      exact Prod.ext (hsub0 _ _ _) (hsub0 _ _ _)⟩
  exact ⟨serreBaseEdgeMap_bijective _ hB0 f₀ hF0 r, serreFiberEdgeMap_bijective _ le_rfl hred q⟩

end SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge
