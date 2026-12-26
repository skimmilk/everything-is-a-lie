/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCochainCup

/-!
# The Cup Product on Mathlib's Singular Cohomology

This module descends the Alexander–Whitney cochain cup product (`SingularCochainCup.lean`)
onto Mathlib's singular cohomology functor `singularCohomologyFunctor R n` using
`ShortComplex.moduleCatHomologyIso` and `HomologicalComplex.isoSc'`.

## Main Definitions and Theorems

1. **Concrete cohomology quotient model:** `cochainSc`, `cocycleKer`, `cohomologyQuotIso`,
   `cohomologyQuotEquiv`, `cohomologyMk`, and `cohomologyMk_surjective`.
2. **Cohomology cup product:** `cupBilin`, `cup`, unit `cohomologyOne`, associativity
   `cup_assoc`, unit laws `cup_one_left` / `cup_one_right`, and naturality `pullback_cup`.
3. **Mod-2 ring functoriality & homotopy invariance:**
   `mod2SingularCohomology_ring_functorial_homotopy_invariant`.
4. **Non-vacuity sanity check on `Bool`:** `mod2CohomologyBoolZeroEvalEquiv` identifies
   `H^0(Bool; ZMod 2)` with `ZMod 2 × ZMod 2` sending `cup` to componentwise
   multiplication, with nontrivial orthogonal idempotents `boolIdemFalse`, `boolIdemTrue`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

universe w

/-! ### 1. Concrete Quotient Model for `singularCohomologyFunctor` -/

private lemma prev_up_nat (n : ℕ) : (ComplexShape.up ℕ).prev n = n - 1 := by
  cases n with
  | zero => exact (ComplexShape.up ℕ).prev_eq_self 0 (by simp)
  | succ m => exact (ComplexShape.up ℕ).prev_eq' rfl

private lemma next_up_nat (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl

/-- Explicit short complex `C^{n-1}(X; R) → C^n(X; R) → C^{n+1}(X; R)`. -/
noncomputable abbrev cochainSc (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    ShortComplex (ModuleCat.{w} R) :=
  ShortComplex.mk
    (((singularCochainComplexFunctor R).obj (op X)).d (n - 1) n)
    (((singularCochainComplexFunctor R).obj (op X)).d n (n + 1))
    (((singularCochainComplexFunctor R).obj (op X)).d_comp_d (n - 1) n (n + 1))

/-- Concrete cocycle submodule `ker(d^n)` in `C^n(X; R)`. -/
noncomputable abbrev cocycleKer (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    Submodule R (((singularCochainComplexFunctor R).obj (op X)).X n) :=
  LinearMap.ker (((singularCochainComplexFunctor R).obj (op X)).d n (n + 1)).hom

/-- Canonical isomorphism `H^n(X; R) ≅ ker(d^n) / im(d^{n-1})`. -/
noncomputable def cohomologyQuotIso (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    ((singularCohomologyFunctor R n).obj (op X)) ≅
      (cochainSc X R n).moduleCatLeftHomologyData.H :=
  ShortComplex.homologyMapIso
    (((singularCochainComplexFunctor R).obj (op X)).isoSc' (n - 1) n (n + 1)
      (prev_up_nat n) (next_up_nat n)) ≪≫
    (cochainSc X R n).moduleCatHomologyIso

/-- `R`-linear equivalence `H^n(X; R) ≃ₗ[R] ker(d^n) ⧸ im(d^{n-1})`. -/
noncomputable def cohomologyQuotEquiv (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    ((singularCohomologyFunctor R n).obj (op X)) ≃ₗ[R]
      (cocycleKer X R n ⧸ LinearMap.range (cochainSc X R n).moduleCatToCycles) :=
  (cohomologyQuotIso X R n).toLinearEquiv

/-- Canonical equivalence `H^m(X; R) ≃ₗ[R] H^n(X; R)` from `m = n`. -/
noncomputable def cohomologyCast (X : TopCat.{w}) (R : Type w) [CommRing R] {m n : ℕ} (h : m = n) :
    ((singularCohomologyFunctor R m).obj (op X)) ≃ₗ[R]
    ((singularCohomologyFunctor R n).obj (op X)) := by
  subst h; exact LinearEquiv.refl R _

/-- Project a cocycle `z ∈ ker(d^n)` to its cohomology class in `H^n(X; R)`. -/
noncomputable def cohomologyMk (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ)
    (z : cocycleKer X R n) : (singularCohomologyFunctor R n).obj (op X) :=
  (cohomologyQuotEquiv X R n).symm (Submodule.Quotient.mk z)

lemma cohomologyMk_surjective (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    Function.Surjective (cohomologyMk X R n) := by
  intro x
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (cohomologyQuotEquiv X R n x)
  exact ⟨z, by rw [cohomologyMk, hz, LinearEquiv.symm_apply_apply]⟩

private lemma cohomologyMk_eq_zero_of_d {X : TopCat.{w}} {R : Type w} [CommRing R]
    {m n : ℕ} (h : m + 1 = n) (z : cocycleKer X R n)
    (b : ((singularCochainComplexFunctor R).obj (op X)).X m)
    (hb : cochainCast h (((singularCochainComplexFunctor R).obj (op X)).d m (m + 1) b) = z.1) :
    cohomologyMk X R n z = 0 := by
  subst h
  rw [cohomologyMk, ← map_zero (cohomologyQuotEquiv X R (m + 1)).symm]
  congr 1; rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨b, Subtype.ext hb⟩

private lemma mem_cocycleKer_cochainCup {X : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (a : cocycleKer X R p) (b : cocycleKer X R q) :
    cochainCup a.1 b.1 ∈ cocycleKer X R (p + q) := by
  rw [LinearMap.mem_ker]
  change ((singularCochainComplexFunctor R).obj (op X)).d (p + q) (p + q + 1)
    (cochainCup a.1 b.1) = 0
  rw [d_cochainCup, show ((singularCochainComplexFunctor R).obj (op X)).d p (p + 1) a.1 = 0 from a.2,
    show ((singularCochainComplexFunctor R).obj (op X)).d q (q + 1) b.1 = 0 from b.2]
  simp

private lemma cohomologyCast_cohomologyMk {X : TopCat.{w}} {R : Type w} [CommRing R]
    {m n : ℕ} (h : m = n) (z : cocycleKer X R m) :
    cohomologyCast X R h (cohomologyMk X R m z) =
      cohomologyMk X R n ⟨cochainCast h z.1, by subst h; exact z.2⟩ := by
  subst h; rfl

private lemma map_cohomologyMk {X Y : TopCat.{w}} {R : Type w} [CommRing R] {n : ℕ}
    (f : X ⟶ Y) (z : cocycleKer Y R n) :
    ((singularCohomologyFunctor R n).map f.op) (cohomologyMk Y R n z) =
      cohomologyMk X R n ⟨((singularCochainComplexFunctor R).map f.op).f n z.1, by
        rw [LinearMap.mem_ker]
        have hcomm := congrArg (fun g => g z.1)
          (((singularCochainComplexFunctor R).map f.op).comm n (n + 1))
        dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
        change ((singularCochainComplexFunctor R).obj (op X)).d n (n + 1)
          (((singularCochainComplexFunctor R).map f.op).f n z.1) = 0
        rw [hcomm]
        change ((singularCochainComplexFunctor R).map f.op).f (n + 1)
          (((singularCochainComplexFunctor R).obj (op Y)).d n (n + 1) z.1) = 0
        rw [show ((singularCochainComplexFunctor R).obj (op Y)).d n (n + 1) z.1 = 0 from z.2,
          map_zero]⟩ := by
  let ψ := (singularCochainComplexFunctor R).map f.op
  let hz' : ψ.f n z.1 ∈ cocycleKer X R n := by
    rw [LinearMap.mem_ker]
    have hcomm := congrArg (fun g => g z.1) (ψ.comm n (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    change ((singularCochainComplexFunctor R).obj (op X)).d n (n + 1) (ψ.f n z.1) = 0
    rw [hcomm]
    change ψ.f (n + 1) (((singularCochainComplexFunctor R).obj (op Y)).d n (n + 1) z.1) = 0
    rw [show ((singularCochainComplexFunctor R).obj (op Y)).d n (n + 1) z.1 = 0 from z.2, map_zero]
  let S₁ := cochainSc Y R n
  let S₂ := cochainSc X R n
  let φ : S₁ ⟶ S₂ :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{w} R) (ComplexShape.up ℕ)
      (n - 1) n (n + 1)).map ψ
  have hnatIso : (singularCohomologyFunctor R n).map f.op ≫ (cohomologyQuotIso X R n).hom =
      (cohomologyQuotIso Y R n).hom ≫
        (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom) := by
    have hnat := congrArg (ShortComplex.homologyFunctor (ModuleCat.{w} R)).map
      ((HomologicalComplex.natIsoSc' (ModuleCat.{w} R) (ComplexShape.up ℕ) (n - 1) n (n + 1)
        (prev_up_nat n) (next_up_nat n)).hom.naturality ψ)
    simp only [CategoryTheory.Functor.map_comp] at hnat
    change (singularCohomologyFunctor R n).map f.op ≫
      (ShortComplex.homologyMapIso _).hom ≫ S₂.moduleCatHomologyIso.hom =
      ((ShortComplex.homologyMapIso _).hom ≫ S₁.moduleCatHomologyIso.hom) ≫
        (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
    exact congrArg (· ≫ S₂.moduleCatHomologyIso.hom) hnat
  apply (cohomologyQuotEquiv X R n).injective
  have hstep := congrArg (fun g => g (cohomologyMk Y R n z)) hnatIso
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hstep
  change cohomologyQuotEquiv X R n
      (((singularCohomologyFunctor R n).map f.op) (cohomologyMk Y R n z)) =
    S₂.moduleCatHomologyIso.hom (ShortComplex.homologyMap φ
      (S₁.moduleCatHomologyIso.inv (cohomologyQuotEquiv Y R n (cohomologyMk Y R n z)))) at hstep
  rw [hstep, cohomologyMk, cohomologyMk, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let zK : S₁.moduleCatLeftHomologyData.K := z
  have h1 := S₁.moduleCatCyclesIso_inv_π_apply zK
  have hnat := congrArg (fun g => g (S₁.moduleCatCyclesIso.inv zK))
    (ShortComplex.homologyπ_naturality φ)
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
    rw [hi, hci, hi1]
    rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  change S₂.moduleCatHomologyIso.hom (ShortComplex.homologyMap φ
    (S₁.moduleCatHomologyIso.inv (S₁.moduleCatLeftHomologyData.π zK))) = _
  rw [← h1, hnat, h2, hcyc]; rfl

/-! ### 2. Induced Cup Product on Singular Cohomology -/

private noncomputable def cocycleCup (X : TopCat.{w}) (R : Type w) [CommRing R] {p q : ℕ} :
    cocycleKer X R p →ₗ[R] cocycleKer X R q →ₗ[R]
      ((singularCohomologyFunctor R (p + q)).obj (op X)) :=
  LinearMap.mk₂ R
    (fun a b => cohomologyMk X R (p + q) ⟨cochainCup a.1 b.1, mem_cocycleKer_cochainCup a b⟩)
    (fun a₁ a₂ b => by
      simp only [cohomologyMk, ← map_add, ← Submodule.Quotient.mk_add]
      congr 2; apply Subtype.ext; exact congrArg (fun f => f b.1) (map_add cochainCup a₁.1 a₂.1))
    (fun r a b => by
      simp only [cohomologyMk, ← map_smul, ← Submodule.Quotient.mk_smul]
      congr 2; apply Subtype.ext; exact congrArg (fun f => f b.1) (map_smul cochainCup r a.1))
    (fun a b₁ b₂ => by
      simp only [cohomologyMk, ← map_add, ← Submodule.Quotient.mk_add]
      congr 2; apply Subtype.ext; exact map_add (cochainCup a.1) b₁.1 b₂.1)
    (fun r a b => by
      simp only [cohomologyMk, ← map_smul, ← Submodule.Quotient.mk_smul]
      congr 2; apply Subtype.ext; exact map_smul (cochainCup a.1) r b.1)

private lemma cocycleCup_ker_right (X : TopCat.{w}) (R : Type w) [CommRing R] {p q : ℕ}
    (a : cocycleKer X R p) :
    LinearMap.range (cochainSc X R q).moduleCatToCycles ≤ LinearMap.ker (cocycleCup X R a) := by
  intro b hb; rw [LinearMap.mem_ker]; rcases hb with ⟨d, hd⟩
  have hd' : ((singularCochainComplexFunctor R).obj (op X)).d (q - 1) q d = b.1 :=
    congrArg Subtype.val hd
  cases q with
  | zero =>
    have hf0 : ((singularCochainComplexFunctor R).obj (op X)).d 0 0 = 0 :=
      ((singularCochainComplexFunctor R).obj (op X)).shape 0 0 (by simp)
    have hb0 : b.1 = 0 := by rw [← hd', hf0]; rfl
    change cohomologyMk X R (p + 0) ⟨cochainCup a.1 b.1, _⟩ = 0
    have h0 : (⟨cochainCup a.1 b.1, mem_cocycleKer_cochainCup a b⟩ :
        cocycleKer X R (p + 0)) = 0 := by
      apply Subtype.ext; change cochainCup a.1 b.1 = 0; rw [hb0, map_zero]
    rw [h0]; simp [cohomologyMk]
  | succ q' =>
    let d' : ((singularCochainComplexFunctor R).obj (op X)).X q' := d
    have hd'' : ((singularCochainComplexFunctor R).obj (op X)).d q' (q' + 1) d' = b.1 := hd'
    change cohomologyMk X R (p + (q' + 1)) ⟨cochainCup a.1 b.1, _⟩ = 0
    refine cohomologyMk_eq_zero_of_d (Nat.add_succ p q').symm _
      ((-1 : R) ^ p • cochainCup a.1 d') ?_
    have hleib := d_cochainCup a.1 d'
    rw [show ((singularCochainComplexFunctor R).obj (op X)).d p (p + 1) a.1 = 0 from a.2,
      hd''] at hleib
    simp only [map_zero, LinearMap.zero_apply, zero_add] at hleib
    rw [map_smul, map_smul, hleib, map_smul, smul_smul, ← mul_pow,
      show ((-1 : R) * -1) ^ p = 1 by simp, one_smul, cochainCast_trans, cochainCast_refl]

private noncomputable def cupRightQuot (X : TopCat.{w}) (R : Type w) [CommRing R] {p q : ℕ} :
    cocycleKer X R p →ₗ[R]
      (cocycleKer X R q ⧸ LinearMap.range (cochainSc X R q).moduleCatToCycles) →ₗ[R]
      ((singularCohomologyFunctor R (p + q)).obj (op X)) where
  toFun a := Submodule.liftQ (LinearMap.range (cochainSc X R q).moduleCatToCycles)
    (cocycleCup X R a) (cocycleCup_ker_right X R a)
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro y
    refine Submodule.Quotient.induction_on _ y fun b => ?_
    change cocycleCup X R (a₁ + a₂) b = cocycleCup X R a₁ b + cocycleCup X R a₂ b
    rw [map_add]; rfl
  map_smul' r a := by
    apply LinearMap.ext; intro y
    refine Submodule.Quotient.induction_on _ y fun b => ?_
    change cocycleCup X R (r • a) b = r • cocycleCup X R a b
    rw [map_smul]; rfl

private lemma cupRightQuot_ker_left (X : TopCat.{w}) (R : Type w) [CommRing R] {p q : ℕ} :
    LinearMap.range (cochainSc X R p).moduleCatToCycles ≤
      LinearMap.ker (cupRightQuot X R (p := p) (q := q)) := by
  intro a ha; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y
  refine Submodule.Quotient.induction_on _ y fun b => ?_
  rcases ha with ⟨c, hc⟩
  have hc' : ((singularCochainComplexFunctor R).obj (op X)).d (p - 1) p c = a.1 :=
    congrArg Subtype.val hc
  cases p with
  | zero =>
    have hf0 : ((singularCochainComplexFunctor R).obj (op X)).d 0 0 = 0 :=
      ((singularCochainComplexFunctor R).obj (op X)).shape 0 0 (by simp)
    have ha0 : a.1 = 0 := by rw [← hc', hf0]; rfl
    change cohomologyMk X R (0 + q) ⟨cochainCup a.1 b.1, _⟩ = 0
    have h0 : (⟨cochainCup a.1 b.1, mem_cocycleKer_cochainCup a b⟩ :
        cocycleKer X R (0 + q)) = 0 := by
      apply Subtype.ext; change cochainCup a.1 b.1 = 0
      rw [ha0, map_zero, LinearMap.zero_apply]
    rw [h0]; simp [cohomologyMk]
  | succ p' =>
    let c' : ((singularCochainComplexFunctor R).obj (op X)).X p' := c
    have hc'' : ((singularCochainComplexFunctor R).obj (op X)).d p' (p' + 1) c' = a.1 := hc'
    change cohomologyMk X R (p' + 1 + q) ⟨cochainCup a.1 b.1, _⟩ = 0
    refine cohomologyMk_eq_zero_of_d (Nat.add_right_comm p' 1 q).symm _
      (cochainCup c' b.1) ?_
    have hleib := d_cochainCup c' b.1
    rw [hc'', show ((singularCochainComplexFunctor R).obj (op X)).d q (q + 1) b.1 = 0
      from b.2] at hleib
    simp only [map_zero, smul_zero, add_zero] at hleib
    have hback := congrArg (cochainCast (Nat.add_right_comm p' 1 q).symm) hleib
    rw [cochainCast_trans, cochainCast_refl] at hback; exact hback

/-- Bilinear cup product `H^p(X; R) →ₗ[R] H^q(X; R) →ₗ[R] H^{p+q}(X; R)`. -/
noncomputable def cupBilin (X : TopCat.{w}) (R : Type w) [CommRing R] {p q : ℕ} :
    ((singularCohomologyFunctor R p).obj (op X)) →ₗ[R]
    ((singularCohomologyFunctor R q).obj (op X)) →ₗ[R]
    ((singularCohomologyFunctor R (p + q)).obj (op X)) :=
  let onQuot := Submodule.liftQ (LinearMap.range (cochainSc X R p).moduleCatToCycles)
    (cupRightQuot X R (p := p) (q := q)) (cupRightQuot_ker_left X R)
  LinearMap.mk₂ R
    (fun a b => onQuot (cohomologyQuotEquiv X R p a) (cohomologyQuotEquiv X R q b))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ => by simp only [map_add])
    (fun _ _ _ => by simp only [map_smul])

/-- Cup product `a ⌣ b ∈ H^{p+q}(X; R)` of singular cohomology classes. -/
noncomputable def cup {X : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (a : (singularCohomologyFunctor R p).obj (op X))
    (b : (singularCohomologyFunctor R q).obj (op X)) :
    (singularCohomologyFunctor R (p + q)).obj (op X) :=
  cupBilin X R a b

/-- Unit element `1 ∈ H^0(X; R)` for the cup product. -/
noncomputable def cohomologyOne (X : TopCat.{w}) (R : Type w) [CommRing R] :
    (singularCohomologyFunctor R 0).obj (op X) :=
  cohomologyMk X R 0 ⟨cochainOne X R, d_cochainOne X R⟩

@[simp]
theorem cup_cohomologyMk {X : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (a : cocycleKer X R p) (b : cocycleKer X R q) :
    cup (cohomologyMk X R p a) (cohomologyMk X R q b) =
      cohomologyMk X R (p + q) ⟨cochainCup a.1 b.1, mem_cocycleKer_cochainCup a b⟩ := by
  simp only [cup, cupBilin, cohomologyMk, LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply,
    Submodule.liftQ_apply, cupRightQuot, cocycleCup, LinearMap.coe_mk, AddHom.coe_mk]

/-- Associativity of the cup product on singular cohomology. -/
theorem cup_assoc {X : TopCat.{w}} {R : Type w} [CommRing R] {p q r : ℕ}
    (a : (singularCohomologyFunctor R p).obj (op X))
    (b : (singularCohomologyFunctor R q).obj (op X))
    (c : (singularCohomologyFunctor R r).obj (op X)) :
    cohomologyCast X R (Nat.add_assoc p q r) (cup (cup a b) c) = cup a (cup b c) := by
  obtain ⟨a, rfl⟩ := cohomologyMk_surjective X R p a
  obtain ⟨b, rfl⟩ := cohomologyMk_surjective X R q b
  obtain ⟨c, rfl⟩ := cohomologyMk_surjective X R r c
  rw [cup_cohomologyMk, cup_cohomologyMk, cohomologyCast_cohomologyMk,
    cup_cohomologyMk, cup_cohomologyMk]
  congr 1; apply Subtype.ext; exact cochainCup_assoc a.1 b.1 c.1

/-- Left unit law `1 ⌣ b = b` in singular cohomology. -/
theorem cup_one_left {X : TopCat.{w}} {R : Type w} [CommRing R] {q : ℕ}
    (b : (singularCohomologyFunctor R q).obj (op X)) :
    cohomologyCast X R (Nat.zero_add q) (cup (cohomologyOne X R) b) = b := by
  obtain ⟨b, rfl⟩ := cohomologyMk_surjective X R q b
  rw [cohomologyOne, cup_cohomologyMk, cohomologyCast_cohomologyMk]
  congr 1; apply Subtype.ext; exact cochainCup_one_left b.1

/-- Right unit law `a ⌣ 1 = a` in singular cohomology. -/
theorem cup_one_right {X : TopCat.{w}} {R : Type w} [CommRing R] {p : ℕ}
    (a : (singularCohomologyFunctor R p).obj (op X)) :
    cohomologyCast X R (Nat.add_zero p) (cup a (cohomologyOne X R)) = a := by
  obtain ⟨a, rfl⟩ := cohomologyMk_surjective X R p a
  rw [cohomologyOne, cup_cohomologyMk, cohomologyCast_cohomologyMk]
  congr 1; apply Subtype.ext; exact cochainCup_one_right a.1

/-- Naturality of the cup product: `f^*(a ⌣ b) = f^* a ⌣ f^* b`. -/
theorem pullback_cup {X Y : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (f : X ⟶ Y)
    (a : (singularCohomologyFunctor R p).obj (op Y))
    (b : (singularCohomologyFunctor R q).obj (op Y)) :
    ((singularCohomologyFunctor R (p + q)).map f.op) (cup a b) =
      cup (((singularCohomologyFunctor R p).map f.op) a)
        (((singularCohomologyFunctor R q).map f.op) b) := by
  obtain ⟨a, rfl⟩ := cohomologyMk_surjective Y R p a
  obtain ⟨b, rfl⟩ := cohomologyMk_surjective Y R q b
  rw [cup_cohomologyMk, map_cohomologyMk, map_cohomologyMk, map_cohomologyMk, cup_cohomologyMk]
  congr 1; apply Subtype.ext; exact cochainCup_natural f a.1 b.1

/-- Mod-2 singular cohomology is a contravariant functor to graded rings and is
homotopy invariant. -/
theorem mod2SingularCohomology_ring_functorial_homotopy_invariant
    (X Y : TopCat.{0}) (f g : X ⟶ Y) (H : TopCat.Homotopy f g) :
    (∀ (p q : ℕ) (x : (mod2SingularCohomology p).obj (op Y))
      (y : (mod2SingularCohomology q).obj (op Y)),
      (mod2SingularCohomology (p + q)).map f.op (cup x y) =
        cup ((mod2SingularCohomology p).map f.op x)
            ((mod2SingularCohomology q).map f.op y)) ∧
    (∀ n : ℕ, (mod2SingularCohomology n).map f.op = (mod2SingularCohomology n).map g.op) :=
  ⟨fun _ _ x y => pullback_cup f x y, fun n => singularCohomology_map_eq_of_homotopy (ZMod 2) n H⟩

/-! ### 3. Non-Vacuity Check: Cup Product and Orthogonal Idempotents on `H^0(Bool; ZMod 2)` -/

private noncomputable def boolZeroSimplex (b : Bool) :
    (TopCat.toSSet.obj (TopCat.of Bool)) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).symm
    (ContinuousMap.const (stdSimplex ℝ (Fin 1)) b)

private lemma bool_zero_simplex_eq (σ : (TopCat.toSSet.obj (TopCat.of Bool)) _⦋0⦌) :
    σ = boolZeroSimplex ((TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌) σ)
      (stdSimplex.vertex 0)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).injective
  simp only [boolZeroSimplex, Equiv.apply_symm_apply]
  ext x; rw [Subsingleton.elim x (stdSimplex.vertex (0 : Fin 1))]; rfl

private lemma bool_d0_eq_zero (c : (mod2SingularCochainComplex.obj (op (TopCat.of Bool))).X 0) :
    (mod2SingularCochainComplex.obj (op (TopCat.of Bool))).d 0 1 c = 0 := by
  apply (cochainEquiv (TopCat.of Bool) (ZMod 2) 1).injective; funext τ
  rw [cochainEquiv_d_mod2, map_zero, Pi.zero_apply, Fin.sum_univ_two]
  have hface : (TopCat.toSSet.obj (TopCat.of Bool)).δ 0 τ =
      (TopCat.toSSet.obj (TopCat.of Bool)).δ 1 τ := by
    apply (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).injective
    let f := TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋1⦌) τ
    have hconst : ∀ s t : stdSimplex ℝ (Fin 2), f s = f t := fun s t => by
      have hs : IsClopen (f ⁻¹' {f s}) := (isClopen_discrete _).preimage f.continuous
      have huniv : f ⁻¹' {f s} = Set.univ :=
        (isClopen_iff.mp hs).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨s, rfl⟩)
      exact (Set.eq_univ_iff_forall.mp huniv t).symm
    ext x
    exact hconst _ _
  rw [hface]; exact CharTwo.add_self_eq_zero _

/-- Direct evaluation equivalence `H^0(Bool; ZMod 2) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2` compatible
with the cup product. -/
noncomputable def mod2CohomologyBoolZeroEvalEquiv :
    ((mod2SingularCohomology 0).obj (op (TopCat.of Bool))) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  let toPair : (cocycleKer (TopCat.of Bool) (ZMod 2) 0 ⧸
        LinearMap.range (cochainSc (TopCat.of Bool) (ZMod 2) 0).moduleCatToCycles) →ₗ[ZMod 2]
      ZMod 2 × ZMod 2 :=
    Submodule.liftQ _
      { toFun := fun z =>
          (cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 (boolZeroSimplex false),
           cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 (boolZeroSimplex true))
        map_add' := fun _ _ => by simp only [Submodule.coe_add, map_add, Pi.add_apply]; rfl
        map_smul' := fun _ _ => by simp only [SetLike.val_smul, map_smul, Pi.smul_apply]; rfl }
      (by
        intro z hz; rw [LinearMap.mem_ker]; rcases hz with ⟨c0, hc0⟩
        have hf0 : (mod2SingularCochainComplex.obj (op (TopCat.of Bool))).d 0 0 = 0 :=
          (mod2SingularCochainComplex.obj (op (TopCat.of Bool))).shape 0 0 (by simp)
        have hz0 : z.1 = 0 := by
          have := congrArg Subtype.val hc0
          change (mod2SingularCochainComplex.obj (op (TopCat.of Bool))).d 0 0 c0 = z.1 at this
          rw [hf0] at this; exact this.symm
        simp only [LinearMap.coe_mk, AddHom.coe_mk, hz0, map_zero, Pi.zero_apply]; rfl)
  let ofPair : ZMod 2 × ZMod 2 →ₗ[ZMod 2]
      (cocycleKer (TopCat.of Bool) (ZMod 2) 0 ⧸
        LinearMap.range (cochainSc (TopCat.of Bool) (ZMod 2) 0).moduleCatToCycles) :=
    { toFun := fun p => Submodule.Quotient.mk
        ⟨(cochainEquiv (TopCat.of Bool) (ZMod 2) 0).symm (fun σ =>
          if (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌) σ) (stdSimplex.vertex 0)
          then p.2 else p.1), bool_d0_eq_zero _⟩
      map_add' := fun p₁ p₂ => by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        apply (cochainEquiv (TopCat.of Bool) (ZMod 2) 0).injective; funext σ
        simp only [Submodule.coe_add, map_add, Pi.add_apply, LinearEquiv.apply_symm_apply]
        cases (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌) σ) (stdSimplex.vertex 0) <;> rfl
      map_smul' := fun r p => by
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        apply (cochainEquiv (TopCat.of Bool) (ZMod 2) 0).injective; funext σ
        simp only [SetLike.val_smul, map_smul, Pi.smul_apply, LinearEquiv.apply_symm_apply]
        cases (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌) σ) (stdSimplex.vertex 0) <;> rfl }
  let ePair : (cocycleKer (TopCat.of Bool) (ZMod 2) 0 ⧸
        LinearMap.range (cochainSc (TopCat.of Bool) (ZMod 2) 0).moduleCatToCycles) ≃ₗ[ZMod 2]
      ZMod 2 × ZMod 2 :=
    { toFun := toPair
      invFun := ofPair
      map_add' := toPair.map_add
      map_smul' := toPair.map_smul
      left_inv := fun x => by
        refine Submodule.Quotient.induction_on _ x fun z => ?_
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        congr 1; apply Subtype.ext
        apply (cochainEquiv (TopCat.of Bool) (ZMod 2) 0).injective; funext σ
        rw [LinearEquiv.apply_symm_apply]
        have hσ := bool_zero_simplex_eq σ
        cases hb : (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌) σ) (stdSimplex.vertex 0)
        · rw [if_neg Bool.false_ne_true]
          change cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 (boolZeroSimplex false) =
            cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 σ
          rw [← hb, ← hσ]
        · rw [if_pos rfl]
          change cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 (boolZeroSimplex true) =
            cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 σ
          rw [← hb, ← hσ]
      right_inv := fun ⟨r₁, r₂⟩ => by
        change (cochainEquiv (TopCat.of Bool) (ZMod 2) 0
            ((cochainEquiv (TopCat.of Bool) (ZMod 2) 0).symm _) (boolZeroSimplex false),
          cochainEquiv (TopCat.of Bool) (ZMod 2) 0
            ((cochainEquiv (TopCat.of Bool) (ZMod 2) 0).symm _) (boolZeroSimplex true)) = (r₁, r₂)
        simp only [LinearEquiv.apply_symm_apply, boolZeroSimplex, Equiv.apply_symm_apply]; rfl }
  (cohomologyQuotEquiv (TopCat.of Bool) (ZMod 2) 0).trans ePair

lemma mod2CohomologyBoolZeroEvalEquiv_mk (z : cocycleKer (TopCat.of Bool) (ZMod 2) 0) :
    mod2CohomologyBoolZeroEvalEquiv (cohomologyMk (TopCat.of Bool) (ZMod 2) 0 z) =
      (cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 (boolZeroSimplex false),
       cochainEquiv (TopCat.of Bool) (ZMod 2) 0 z.1 (boolZeroSimplex true)) := by
  dsimp only [mod2CohomologyBoolZeroEvalEquiv, cohomologyMk, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The cup product on `H^0(Bool; ZMod 2)` corresponds to componentwise multiplication. -/
theorem mod2CohomologyBoolZeroEvalEquiv_cup
    (a b : (mod2SingularCohomology 0).obj (op (TopCat.of Bool))) :
    mod2CohomologyBoolZeroEvalEquiv
        (cohomologyCast (TopCat.of Bool) (ZMod 2) (Nat.add_zero 0) (cup a b)) =
      ((mod2CohomologyBoolZeroEvalEquiv a).1 * (mod2CohomologyBoolZeroEvalEquiv b).1,
       (mod2CohomologyBoolZeroEvalEquiv a).2 * (mod2CohomologyBoolZeroEvalEquiv b).2) := by
  obtain ⟨a, rfl⟩ := cohomologyMk_surjective (TopCat.of Bool) (ZMod 2) 0 a
  obtain ⟨b, rfl⟩ := cohomologyMk_surjective (TopCat.of Bool) (ZMod 2) 0 b
  rw [cup_cohomologyMk, cohomologyCast_cohomologyMk, mod2CohomologyBoolZeroEvalEquiv_mk,
    mod2CohomologyBoolZeroEvalEquiv_mk, mod2CohomologyBoolZeroEvalEquiv_mk]
  have hf : frontHom 0 0 ≫ simplexEqHom (Nat.add_zero 0) = 𝟙 ⦋0⦌ := by ext i; rfl
  have hb : backHom 0 0 ≫ simplexEqHom (Nat.add_zero 0) = 𝟙 ⦋0⦌ := by
    ext i; change 0 + i.1 = i.1; omega
  have hcomp : ∀ (u : ⦋0⦌ ⟶ ⦋0 + 0⦌) (σ : (TopCat.toSSet.obj (TopCat.of Bool)) _⦋0⦌),
      (TopCat.toSSet.obj (TopCat.of Bool)).map u.op
        ((TopCat.toSSet.obj (TopCat.of Bool)).map (simplexEqHom (Nat.add_zero 0)).op σ) =
      (TopCat.toSSet.obj (TopCat.of Bool)).map (u ≫ simplexEqHom (Nat.add_zero 0)).op σ :=
    fun u σ => by rw [op_comp, Functor.map_comp]; rfl
  simp only [cochainEquiv_cochainCast, cochainEquiv_cochainCup, hcomp, hf, hb, op_id,
    CategoryTheory.Functor.map_id]; rfl

/-- Orthogonal cup-product idempotent supported on `false ∈ Bool`. -/
noncomputable def boolIdemFalse : (mod2SingularCohomology 0).obj (op (TopCat.of Bool)) :=
  mod2CohomologyBoolZeroEvalEquiv.symm (1, 0)

/-- Orthogonal cup-product idempotent supported on `true ∈ Bool`. -/
noncomputable def boolIdemTrue : (mod2SingularCohomology 0).obj (op (TopCat.of Bool)) :=
  mod2CohomologyBoolZeroEvalEquiv.symm (0, 1)

theorem boolIdem_relations :
    cohomologyCast (TopCat.of Bool) (ZMod 2) (Nat.add_zero 0)
      (cup boolIdemFalse boolIdemFalse) = boolIdemFalse ∧
    cohomologyCast (TopCat.of Bool) (ZMod 2) (Nat.add_zero 0)
      (cup boolIdemTrue boolIdemTrue) = boolIdemTrue ∧
    cohomologyCast (TopCat.of Bool) (ZMod 2) (Nat.add_zero 0)
      (cup boolIdemFalse boolIdemTrue) = 0 ∧
    boolIdemFalse + boolIdemTrue = cohomologyOne (TopCat.of Bool) (ZMod 2) := by
  have inj := mod2CohomologyBoolZeroEvalEquiv.injective
  have hone : mod2CohomologyBoolZeroEvalEquiv (cohomologyOne (TopCat.of Bool) (ZMod 2)) = (1, 1) := by
    rw [cohomologyOne, mod2CohomologyBoolZeroEvalEquiv_mk, cochainEquiv_cochainOne,
      cochainEquiv_cochainOne]
  refine ⟨inj ?_, inj ?_, inj ?_, inj ?_⟩
  · simp [boolIdemFalse, mod2CohomologyBoolZeroEvalEquiv_cup]
  · simp [boolIdemTrue, mod2CohomologyBoolZeroEvalEquiv_cup]
  · simp [boolIdemFalse, boolIdemTrue, mod2CohomologyBoolZeroEvalEquiv_cup]
  · rw [map_add, hone]; simp [boolIdemFalse, boolIdemTrue]

theorem boolIdem_nontrivial :
    cohomologyOne (TopCat.of Bool) (ZMod 2) ≠ 0 ∧
    boolIdemFalse ≠ 0 ∧ boolIdemTrue ≠ 0 ∧ boolIdemFalse ≠ boolIdemTrue := by
  have hone : mod2CohomologyBoolZeroEvalEquiv (cohomologyOne (TopCat.of Bool) (ZMod 2)) = (1, 1) := by
    rw [cohomologyOne, mod2CohomologyBoolZeroEvalEquiv_mk, cochainEquiv_cochainOne,
      cochainEquiv_cochainOne]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun x => (mod2CohomologyBoolZeroEvalEquiv x).1) h
    rw [hone, map_zero] at h1; exact one_ne_zero h1
  · have h1 := congrArg (fun x => (mod2CohomologyBoolZeroEvalEquiv x).1) h
    simp [boolIdemFalse] at h1
  · have h1 := congrArg (fun x => (mod2CohomologyBoolZeroEvalEquiv x).2) h
    simp [boolIdemTrue] at h1
  · have h1 := congrArg (fun x => (mod2CohomologyBoolZeroEvalEquiv x).1) h
    simp [boolIdemFalse, boolIdemTrue] at h1

end SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
