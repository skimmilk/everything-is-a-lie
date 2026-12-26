/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCupComm
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCupProduct

/-!
# Bridge Between `IntTopCohomology` and Mathlib's Integral Singular Cohomology

Constructs a natural `ℤ`-linear equivalence
`intTopCohomologyEquivSingular X n : IntTopCohomology X n ≃ₗ[ℤ]
  (SingularCohomology.singularCohomologyFunctor ℤ n).obj (op (TopCat.of X))`
intertwining the unit `intCohomologyOne`, pullback `intTopCohomologyMap`, and cup product
`intCup` with `SingularCohomology.cohomologyOne`, functorial pullback, and
`SingularCohomology.cup`, and transfers graded commutativity to `SingularCohomology.cup` over `ℤ`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

private def cocycleEquivSingular (X : Type) [TopologicalSpace X] (n : ℕ) :
    intCocycles (topSSet X) n ≃ₗ[ℤ] cocycleKer (TopCat.of X) ℤ n where
  toFun α := ⟨(cochainEquiv (TopCat.of X) ℤ n).symm α.1, by
    rw [LinearMap.mem_ker]
    apply (cochainEquiv (TopCat.of X) ℤ (n + 1)).injective
    rw [map_zero]; funext σ
    rw [cochainEquiv_d]
    have h1 : ∀ τ, cochainEquiv (TopCat.of X) ℤ n ((cochainEquiv (TopCat.of X) ℤ n).symm α.1) τ = α.1 τ :=
      fun τ => congrFun ((cochainEquiv (TopCat.of X) ℤ n).apply_symm_apply α.1) τ
    simp_rw [h1]
    exact congrFun α.2 σ⟩
  invFun z := ⟨cochainEquiv (TopCat.of X) ℤ n z.1, by
    funext σ
    change ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * cochainEquiv (TopCat.of X) ℤ n z.1 ((topSSet X).δ i σ) = 0
    rw [← cochainEquiv_d (TopCat.of X) ℤ n z.1 σ, LinearMap.mem_ker.mp z.2, map_zero]; rfl⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv α := Subtype.ext ((cochainEquiv (TopCat.of X) ℤ n).apply_symm_apply α.1)
  right_inv z := Subtype.ext ((cochainEquiv (TopCat.of X) ℤ n).symm_apply_apply z.1)

private lemma cocycleEquivSingular_coboundaries_iff (X : Type) [TopologicalSpace X] (n : ℕ)
    (α : intCocycles (topSSet X) n) :
    α ∈ intCoboundaries (topSSet X) n ↔
      cocycleEquivSingular X n α ∈ LinearMap.range (cochainSc (TopCat.of X) ℤ n).moduleCatToCycles := by
  constructor
  · intro hα
    cases n with
    | zero =>
      have hα0 : α = 0 := hα
      refine ⟨0, ?_⟩; rw [map_zero, hα0, map_zero]
    | succ k =>
      rcases hα with ⟨β, hβ⟩
      refine ⟨(cochainEquiv (TopCat.of X) ℤ k).symm β, Subtype.ext ?_⟩
      apply (cochainEquiv (TopCat.of X) ℤ (k + 1)).injective
      change cochainEquiv (TopCat.of X) ℤ (k + 1)
          (((singularCochainComplexFunctor ℤ).obj (op (TopCat.of X))).d k (k + 1)
            ((cochainEquiv (TopCat.of X) ℤ k).symm β)) =
        cochainEquiv (TopCat.of X) ℤ (k + 1) ((cochainEquiv (TopCat.of X) ℤ (k + 1)).symm α.1)
      rw [(cochainEquiv (TopCat.of X) ℤ (k + 1)).apply_symm_apply]
      funext σ; rw [cochainEquiv_d]
      simp_rw [congrFun ((cochainEquiv (TopCat.of X) ℤ k).apply_symm_apply β)]
      exact congrFun (congrArg Subtype.val hβ) σ
  · rintro ⟨c, hc⟩
    cases n with
    | zero =>
      have hf0 : ((singularCochainComplexFunctor ℤ).obj (op (TopCat.of X))).d 0 0 = 0 :=
        ((singularCochainComplexFunctor ℤ).obj (op (TopCat.of X))).shape 0 0 (by simp)
      have hz0 : (cocycleEquivSingular X 0 α).1 = 0 := by
        rw [← congrArg Subtype.val hc]
        change (((singularCochainComplexFunctor ℤ).obj (op (TopCat.of X))).d 0 0) c = 0
        rw [hf0]; rfl
      exact Subtype.ext (by
        have := congrArg (cochainEquiv (TopCat.of X) ℤ 0) hz0
        rw [map_zero] at this
        simpa [cocycleEquivSingular] using this)
    | succ k =>
      refine ⟨cochainEquiv (TopCat.of X) ℤ k c, Subtype.ext (funext fun σ => ?_)⟩
      have hc' : (((singularCochainComplexFunctor ℤ).obj (op (TopCat.of X))).d k (k + 1)) c =
          (cocycleEquivSingular X (k + 1) α).1 := congrArg Subtype.val hc
      change ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val * cochainEquiv (TopCat.of X) ℤ k c ((topSSet X).δ i σ) = α.1 σ
      rw [← cochainEquiv_d (TopCat.of X) ℤ k c σ, hc']
      exact congrFun ((cochainEquiv (TopCat.of X) ℤ (k + 1)).apply_symm_apply α.1) σ

/-- Natural `ℤ`-linear equivalence between `IntTopCohomology X n` and Mathlib's integral
singular cohomology `(SingularCohomology.singularCohomologyFunctor ℤ n).obj (op (TopCat.of X))`. -/
def intTopCohomologyEquivSingular (X : Type) [TopologicalSpace X] (n : ℕ) :
    IntTopCohomology X n ≃ₗ[ℤ] (singularCohomologyFunctor ℤ n).obj (op (TopCat.of X)) := by
  let Q := cocycleKer (TopCat.of X) ℤ n ⧸ LinearMap.range (cochainSc (TopCat.of X) ℤ n).moduleCatToCycles
  let fwdAdd : IntTopCohomology X n →+ Q :=
    QuotientAddGroup.lift (intCoboundaries (topSSet X) n).toAddSubgroup
      ((Submodule.mkQ _).toAddMonoidHom.comp (cocycleEquivSingular X n).toLinearMap.toAddMonoidHom)
      (fun x hx => by
        change Submodule.Quotient.mk (cocycleEquivSingular X n x) = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((cocycleEquivSingular_coboundaries_iff X n x).mp hx))
  let bwdAdd : Q →+ IntTopCohomology X n :=
    QuotientAddGroup.lift (LinearMap.range (cochainSc (TopCat.of X) ℤ n).moduleCatToCycles).toAddSubgroup
      ((intCohomologyMk (topSSet X) n).toAddMonoidHom.comp (cocycleEquivSingular X n).symm.toLinearMap.toAddMonoidHom)
      (fun y hy => by
        change intCohomologyMk (topSSet X) n ((cocycleEquivSingular X n).symm y) = 0
        have hy' : cocycleEquivSingular X n ((cocycleEquivSingular X n).symm y) ∈
            LinearMap.range (cochainSc (TopCat.of X) ℤ n).moduleCatToCycles := by
          rw [(cocycleEquivSingular X n).apply_symm_apply]; exact hy
        exact (Submodule.Quotient.mk_eq_zero (intCoboundaries (topSSet X) n)).mpr
          ((cocycleEquivSingular_coboundaries_iff X n _).mpr hy'))
  let eQuot : IntTopCohomology X n ≃ₗ[ℤ] Q :=
    { toFun := fwdAdd
      invFun := bwdAdd
      map_add' := fwdAdd.map_add
      map_smul' := fun r x => fwdAdd.map_zsmul r x
      left_inv := fun x => Quotient.inductionOn' x fun α =>
        congrArg (intCohomologyMk (topSSet X) n) ((cocycleEquivSingular X n).symm_apply_apply α)
      right_inv := fun y => Submodule.Quotient.induction_on _ y fun z =>
        congrArg Submodule.Quotient.mk ((cocycleEquivSingular X n).apply_symm_apply z) }
  exact eQuot.trans (cohomologyQuotEquiv (TopCat.of X) ℤ n).symm

lemma intTopCohomologyEquivSingular_mk (X : Type) [TopologicalSpace X] (n : ℕ)
    (α : intCocycles (topSSet X) n) :
    intTopCohomologyEquivSingular X n (intCohomologyMk (topSSet X) n α) =
      SingularCohomology.cohomologyMk (TopCat.of X) ℤ n (cocycleEquivSingular X n α) := rfl

private lemma prev_up_nat' (n : ℕ) : (ComplexShape.up ℕ).prev n = n - 1 := by
  cases n with
  | zero => exact (ComplexShape.up ℕ).prev_eq_self 0 (by simp)
  | succ m => exact (ComplexShape.up ℕ).prev_eq' rfl

private lemma next_up_nat' (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl

/-- Naturality of `intTopCohomologyEquivSingular` under continuous maps `f : C(X, Y)`. -/
theorem intTopCohomologyEquivSingular_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : IntTopCohomology Y n) :
    intTopCohomologyEquivSingular X n (intTopCohomologyMap f n x) =
      ((singularCohomologyFunctor ℤ n).map (TopCat.ofHom f).op)
        (intTopCohomologyEquivSingular Y n x) := by
  refine Quotient.inductionOn' x fun α => ?_
  change intTopCohomologyEquivSingular X n (intTopCohomologyMap f n (intCohomologyMk _ n α)) =
    ((singularCohomologyFunctor ℤ n).map (TopCat.ofHom f).op)
      (intTopCohomologyEquivSingular Y n (intCohomologyMk _ n α))
  rw [intTopCohomologyEquivSingular_mk]
  let z := cocycleEquivSingular Y n α
  let ψ := (singularCochainComplexFunctor ℤ).map (TopCat.ofHom f).op
  have hz' : ψ.f n z.1 ∈ cocycleKer (TopCat.of X) ℤ n := by
    rw [LinearMap.mem_ker]
    have hcomm := congrArg (fun g => g z.1) (ψ.comm n (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    change ((singularCochainComplexFunctor ℤ).obj (op (TopCat.of X))).d n (n + 1) (ψ.f n z.1) = 0
    rw [hcomm]
    change ψ.f (n + 1) (((singularCochainComplexFunctor ℤ).obj (op (TopCat.of Y))).d n (n + 1) z.1) = 0
    rw [LinearMap.mem_ker.mp z.2, map_zero]
  have hmap : ((singularCohomologyFunctor ℤ n).map (TopCat.ofHom f).op)
      (SingularCohomology.cohomologyMk (TopCat.of Y) ℤ n z) =
      SingularCohomology.cohomologyMk (TopCat.of X) ℤ n ⟨ψ.f n z.1, hz'⟩ := by
    let S₁ := cochainSc (TopCat.of Y) ℤ n
    let S₂ := cochainSc (TopCat.of X) ℤ n
    let φ : S₁ ⟶ S₂ :=
      (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)
        (n - 1) n (n + 1)).map ψ
    have hnatIso : (singularCohomologyFunctor ℤ n).map (TopCat.ofHom f).op ≫ (cohomologyQuotIso (TopCat.of X) ℤ n).hom =
        (cohomologyQuotIso (TopCat.of Y) ℤ n).hom ≫
          (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom) := by
      have hnat := congrArg (ShortComplex.homologyFunctor (ModuleCat.{0} ℤ)).map
        ((HomologicalComplex.natIsoSc' (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) (n - 1) n (n + 1)
          (prev_up_nat' n) (next_up_nat' n)).hom.naturality ψ)
      simp only [CategoryTheory.Functor.map_comp] at hnat
      change (singularCohomologyFunctor ℤ n).map (TopCat.ofHom f).op ≫
        (ShortComplex.homologyMapIso _).hom ≫ S₂.moduleCatHomologyIso.hom =
        ((ShortComplex.homologyMapIso _).hom ≫ S₁.moduleCatHomologyIso.hom) ≫
          (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom)
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
      exact congrArg (· ≫ S₂.moduleCatHomologyIso.hom) hnat
    apply (cohomologyQuotEquiv (TopCat.of X) ℤ n).injective
    have hstep := congrArg (fun g => g (SingularCohomology.cohomologyMk (TopCat.of Y) ℤ n z)) hnatIso
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hstep
    change cohomologyQuotEquiv (TopCat.of X) ℤ n
        (((singularCohomologyFunctor ℤ n).map (TopCat.ofHom f).op) (SingularCohomology.cohomologyMk (TopCat.of Y) ℤ n z)) =
      S₂.moduleCatHomologyIso.hom (ShortComplex.homologyMap φ
        (S₁.moduleCatHomologyIso.inv (cohomologyQuotEquiv (TopCat.of Y) ℤ n (SingularCohomology.cohomologyMk (TopCat.of Y) ℤ n z)))) at hstep
    rw [hstep, SingularCohomology.cohomologyMk, SingularCohomology.cohomologyMk,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    let zK : S₁.moduleCatLeftHomologyData.K := z
    have h1 := S₁.moduleCatCyclesIso_inv_π_apply zK
    have hnat := congrArg (fun g => g (S₁.moduleCatCyclesIso.inv zK)) (ShortComplex.homologyπ_naturality φ)
    have h2 := S₂.π_moduleCatCyclesIso_hom_apply (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK))
    have hcyc : S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK)) =
        (⟨ψ.f n z.1, hz'⟩ : S₂.moduleCatLeftHomologyData.K) := by
      apply Subtype.ext
      have hi := S₂.moduleCatCyclesIso_hom_i_apply (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK))
      have hci := congrArg (fun g => g (S₁.moduleCatCyclesIso.inv zK)) (ShortComplex.cyclesMap_i φ)
      have hi1 := S₁.moduleCatCyclesIso_inv_iCycles_apply zK
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci
      change (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK))).1 =
        S₂.iCycles (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK)) at hi
      rw [hi, hci, hi1]; rfl
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change S₂.moduleCatHomologyIso.hom (ShortComplex.homologyMap φ
      (S₁.moduleCatHomologyIso.inv (S₁.moduleCatLeftHomologyData.π zK))) = _
    rw [← h1, hnat, h2, hcyc]; rfl
  rw [hmap]
  change SingularCohomology.cohomologyMk (TopCat.of X) ℤ n _ = SingularCohomology.cohomologyMk (TopCat.of X) ℤ n _
  congr 1; apply Subtype.ext; apply (cochainEquiv (TopCat.of X) ℤ n).injective
  change cochainEquiv (TopCat.of X) ℤ n ((cochainEquiv (TopCat.of X) ℤ n).symm (intCochainMap (topSSetMap f) n α.1)) =
    cochainEquiv (TopCat.of X) ℤ n (ψ.f n z.1)
  rw [(cochainEquiv (TopCat.of X) ℤ n).apply_symm_apply]; funext σ
  rw [cochainEquiv_map]
  exact (congrFun ((cochainEquiv (TopCat.of Y) ℤ n).apply_symm_apply α.1) _).symm

/-- `intTopCohomologyEquivSingular` sends the unit `1` to `SingularCohomology.cohomologyOne`. -/
theorem intTopCohomologyEquivSingular_one (X : Type) [TopologicalSpace X] :
    intTopCohomologyEquivSingular X 0 (intCohomologyOne (topSSet X)) =
      SingularCohomology.cohomologyOne (TopCat.of X) ℤ := by
  change SingularCohomology.cohomologyMk (TopCat.of X) ℤ 0 _ = SingularCohomology.cohomologyMk (TopCat.of X) ℤ 0 _
  rfl

/-- `intTopCohomologyEquivSingular` intertwines `intCup` with `SingularCohomology.cup`. -/
theorem intTopCohomologyEquivSingular_cup (X : Type) [TopologicalSpace X] {p q : ℕ}
    (x : IntTopCohomology X p) (y : IntTopCohomology X q) :
    intTopCohomologyEquivSingular X (p + q) (intCup (topSSet X) x y) =
      SingularCohomology.cup (intTopCohomologyEquivSingular X p x) (intTopCohomologyEquivSingular X q y) := by
  refine Quotient.inductionOn₂' x y fun α β => ?_
  change intTopCohomologyEquivSingular X (p + q) (intCup (topSSet X) (intCohomologyMk _ p α) (intCohomologyMk _ q β)) =
    SingularCohomology.cup (intTopCohomologyEquivSingular X p (intCohomologyMk _ p α))
      (intTopCohomologyEquivSingular X q (intCohomologyMk _ q β))
  rw [intCup_mk, intTopCohomologyEquivSingular_mk, intTopCohomologyEquivSingular_mk,
    intTopCohomologyEquivSingular_mk, cup_cohomologyMk]
  congr 1; apply Subtype.ext; apply (cochainEquiv (TopCat.of X) ℤ (p + q)).injective
  change cochainEquiv (TopCat.of X) ℤ (p + q) ((cochainEquiv (TopCat.of X) ℤ (p + q)).symm (intCochainCup (topSSet X) α.1 β.1)) =
    cochainEquiv (TopCat.of X) ℤ (p + q) (SingularCohomology.cochainCup ((cochainEquiv (TopCat.of X) ℤ p).symm α.1) ((cochainEquiv (TopCat.of X) ℤ q).symm β.1))
  rw [(cochainEquiv (TopCat.of X) ℤ (p + q)).apply_symm_apply]; funext σ
  rw [cochainEquiv_cochainCup]
  have hα : ∀ τ, cochainEquiv (TopCat.of X) ℤ p ((cochainEquiv (TopCat.of X) ℤ p).symm α.1) τ = α.1 τ :=
    fun τ => congrFun ((cochainEquiv (TopCat.of X) ℤ p).apply_symm_apply α.1) τ
  have hβ : ∀ τ, cochainEquiv (TopCat.of X) ℤ q ((cochainEquiv (TopCat.of X) ℤ q).symm β.1) τ = β.1 τ :=
    fun τ => congrFun ((cochainEquiv (TopCat.of X) ℤ q).apply_symm_apply β.1) τ
  change α.1 _ * β.1 _ = _ * _
  rw [hα, hβ]
  rfl

/-- **Graded Commutativity of Mathlib's Integral Singular Cup Product:**
`a ⌣ b = (-1)^(p * q) • (b ⌣ a)` on `H^*(X; ℤ)`. -/
theorem singularCohomology_cup_comm (X : Type) [TopologicalSpace X] {p q : ℕ}
    (a : (singularCohomologyFunctor ℤ p).obj (op (TopCat.of X)))
    (b : (singularCohomologyFunctor ℤ q).obj (op (TopCat.of X))) :
    SingularCohomology.cup a b =
      (-1 : ℤ) ^ (p * q) •
        SingularCohomology.cohomologyCast (TopCat.of X) ℤ (Nat.add_comm q p)
          (SingularCohomology.cup b a) := by
  let x := (intTopCohomologyEquivSingular X p).symm a
  let y := (intTopCohomologyEquivSingular X q).symm b
  have ha : intTopCohomologyEquivSingular X p x = a := (intTopCohomologyEquivSingular X p).apply_symm_apply a
  have hb : intTopCohomologyEquivSingular X q y = b := (intTopCohomologyEquivSingular X q).apply_symm_apply b
  have hcast : ∀ {m n : ℕ} (h : m = n) (z : IntTopCohomology X m),
      intTopCohomologyEquivSingular X n (intCohomologyCast (topSSet X) h z) =
        SingularCohomology.cohomologyCast (TopCat.of X) ℤ h (intTopCohomologyEquivSingular X m z) := by
    rintro _ _ rfl _; rfl
  rw [← ha, ← hb, ← intTopCohomologyEquivSingular_cup, intCup_comm (topSSet X) x y,
    map_zsmul, hcast, intTopCohomologyEquivSingular_cup]

/-- Sanity check: `intTopCohomologyEquivSingular` sends `1 ⌣ 1` on `PUnit` to `1 ⌣ 1` in
Mathlib's integral singular cohomology. -/
theorem intTopCohomologyEquivSingular_punit_sanity :
    intTopCohomologyEquivSingular PUnit.{1} 0
      (intCup (topSSet PUnit.{1}) (intCohomologyOne (topSSet PUnit.{1})) (intCohomologyOne (topSSet PUnit.{1}))) =
    SingularCohomology.cup (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) ℤ)
      (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) ℤ) :=
  (intTopCohomologyEquivSingular_cup PUnit.{1} (p := 0) (q := 0)
    (intCohomologyOne (topSSet PUnit.{1})) (intCohomologyOne (topSSet PUnit.{1}))).trans
    (by rw [intTopCohomologyEquivSingular_one])

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
