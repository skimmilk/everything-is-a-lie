/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerre

/-!
# Integral Simplicial Hurewicz Theorem

Proves `simplicial_intHurewicz_equiv`: for every `(n + 1)`-connected Kan complex `(F, f₀)`,
there is an additive isomorphism `IntHomology F (n + 2) ≃+ Additive (kanPi F f₀ (n + 2))`,
constructed via Yoneda in `AddCommGrp` from the natural Kronecker equivalence on the
`(n + 1)`-reduced Eilenberg subcomplex `eilenbergSub F f₀ (n + 2)` and the naturality of
`SimplicialHurewicz.hurewicz_cohomology_equiv`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralHurewicz

section IntegralHurewicz

private lemma sum_neg_one_pow (k : ℕ) :
    (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.1) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    by_cases hk : Even k
    · rw [if_pos hk, if_neg (by rwa [Nat.even_add_one, not_not]),
        show (-1 : ℤ) ^ (k + 1) = -1 from Odd.neg_one_pow (Nat.even_iff.mp hk |> fun h => ⟨k / 2, by omega⟩)]
      ring
    · rw [if_neg hk, if_pos (by rwa [Nat.even_add_one]),
        show (-1 : ℤ) ^ (k + 1) = 1 from Even.neg_one_pow (by rwa [Nat.even_add_one])]
      ring

private lemma δ_constSimplex {X : SSet.{0}} (x₀ : X _⦋0⦌) (k : ℕ) (i : Fin (k + 2)) :
    X.δ i (constSimplex x₀ (k + 1)) = constSimplex x₀ k := by
  change X.map (SimplexCategory.δ i).op (X.map (⦋k + 1⦌.const ⦋0⦌ 0).op x₀) = X.map (⦋k⦌.const ⦋0⦌ 0).op x₀
  rw [← Functor.map_comp_apply, ← op_comp]
  have h : SimplexCategory.δ i ≫ ⦋k + 1⦌.const ⦋0⦌ 0 = ⦋k⦌.const ⦋0⦌ 0 := by
    ext a; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [h]

private def cohomPush {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂)
    (X : SSet.{0}) (k : ℕ) : SimpCohomology G₁ X k →+ SimpCohomology G₂ X k :=
  QuotientAddGroup.lift (Coboundaries G₁ X k)
    ((simpCohomologyMk G₂ X k).comp
      { toFun := fun α => ⟨fun σ => f (α.1 σ), funext fun τ => by
          have h := congrFun α.2 τ
          simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h ⊢
          rw [← map_zero f, ← h, map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_zsmul f _ _).symm⟩
        map_zero' := Subtype.ext (funext fun _ => map_zero f)
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _) })
    (by
      intro α hα; rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk _ = (0 : SimpCohomology G₂ X k)
      rw [QuotientAddGroup.eq_zero_iff]
      cases k with
      | zero =>
        change α ∈ (⊥ : AddSubgroup _) at hα
        rw [AddSubgroup.mem_bot] at hα; subst hα
        change (⟨fun σ => f ((0 : Cocycles G₁ X 0).1 σ), _⟩ : Cocycles G₂ X 0) ∈ (⊥ : AddSubgroup _)
        rw [AddSubgroup.mem_bot]; exact Subtype.ext (funext fun _ => map_zero f)
      | succ k' =>
        rcases hα with ⟨β, hβ⟩
        refine ⟨fun σ => f (β σ), Subtype.ext (funext fun τ => ?_)⟩
        have h := congrFun (congrArg Subtype.val hβ) τ
        change ∑ i : Fin (k' + 2), (-1 : ℤ) ^ i.1 • f (β (X.δ i τ)) = f (α.1 τ)
        rw [← h]; change _ = f (∑ i : Fin (k' + 2), (-1 : ℤ) ^ i.1 • β (X.δ i τ))
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_zsmul f _ _).symm)

private def kroneckerPair (G : Type) [AddCommGroup G] (X : SSet.{0}) (k : ℕ) :
    SimpCohomology G X k →+ (IntHomology X k →+ G) :=
  let pairChain (α : Cochain G X k) : IntChain X k →+ G :=
    Finsupp.liftAddHom fun σ => zmultiplesHom G (α σ)
  have hpair_single : ∀ (α : Cochain G X k) (σ : X _⦋k⦌) (a : ℤ), pairChain α (Finsupp.single σ a) = a • α σ :=
    fun α σ a => Finsupp.liftAddHom_apply_single _ σ a
  have hpair_bd : ∀ (k' : ℕ) (β : Cochain G X k') (c : IntChain X (k' + 1)),
      Finsupp.liftAddHom (fun σ => zmultiplesHom G (coboundary G X k' β σ)) c =
        Finsupp.liftAddHom (fun τ => zmultiplesHom G (β τ)) (intBoundary X k' c) := fun k' β c =>
    Finsupp.induction_linear c (by simp) (fun _ _ hx hy => by rw [map_add, map_add, map_add, hx, hy]) fun σ a => by
      rw [Finsupp.liftAddHom_apply_single, intBoundary_single, map_sum]
      change a • (∑ i : Fin (k' + 2), (-1 : ℤ) ^ i.1 • β (X.δ i σ)) = _
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.liftAddHom_apply_single]; change a • ((-1 : ℤ) ^ i.1 • β (X.δ i σ)) = ((-1 : ℤ) ^ i.1 * a) • β (X.δ i σ)
      rw [mul_comm, mul_zsmul]
  let onCocycle (α : Cocycles G X k) : IntHomology X k →+ G :=
    QuotientAddGroup.lift (intBoundaries X k).toAddSubgroup
      ((pairChain α.1).comp (intCycles X k).subtype.toAddMonoidHom)
      (by
        rintro _ ⟨w, rfl⟩; rw [AddMonoidHom.mem_ker]
        change pairChain α.1 (intBoundary X k w) = 0
        rw [← hpair_bd k α.1 w, α.2]
        exact Finsupp.induction_linear w (by simp) (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          fun σ a => by rw [Finsupp.liftAddHom_apply_single]; exact smul_zero a)
  QuotientAddGroup.lift (Coboundaries G X k)
    { toFun := onCocycle
      map_zero' := AddMonoidHom.ext fun x => Quotient.inductionOn' x fun c => by
        change pairChain 0 c.1 = 0
        exact Finsupp.induction_linear c.1 (by simp [pairChain])
          (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          fun σ a => by rw [hpair_single]; exact smul_zero a
      map_add' := fun α β => AddMonoidHom.ext fun x => Quotient.inductionOn' x fun c => by
        change pairChain (α.1 + β.1) c.1 = pairChain α.1 c.1 + pairChain β.1 c.1
        exact Finsupp.induction_linear c.1 (by simp [pairChain])
          (fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy]; abel)
          fun σ a => by rw [hpair_single, hpair_single, hpair_single]; exact smul_add a (α.1 σ) (β.1 σ) }
    (by
      intro α hα; rw [AddMonoidHom.mem_ker]; apply AddMonoidHom.ext; intro x
      refine Quotient.inductionOn' x fun c => ?_
      change pairChain α.1 c.1 = 0
      cases k with
      | zero =>
        change α ∈ (⊥ : AddSubgroup _) at hα
        rw [AddSubgroup.mem_bot] at hα; subst hα
        exact Finsupp.induction_linear c.1 (by simp [pairChain])
          (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero]) fun σ a => by rw [hpair_single]; exact smul_zero a
      | succ k' =>
        rcases hα with ⟨β, hβ⟩
        have hα' : α.1 = coboundary G X k' β := (congrArg Subtype.val hβ).symm
        rw [hα']; change Finsupp.liftAddHom (fun σ => zmultiplesHom G (coboundary G X k' β σ)) c.1 = 0
        rw [hpair_bd k' β c.1, show intBoundary X k' c.1 = 0 from c.2, map_zero])

private lemma kroneckerPair_natural {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂)
    (X : SSet.{0}) (k : ℕ) (c : SimpCohomology G₁ X k) :
    kroneckerPair G₂ X k (cohomPush f X k c) = f.comp (kroneckerPair G₁ X k c) :=
  QuotientAddGroup.induction_on c fun α => AddMonoidHom.ext fun x => Quotient.inductionOn' x fun z => by
    change Finsupp.liftAddHom (fun σ => zmultiplesHom G₂ (f (α.1 σ))) z.1 =
      f (Finsupp.liftAddHom (fun σ => zmultiplesHom G₁ (α.1 σ)) z.1)
    exact Finsupp.induction_linear z.1 (by simp) (fun _ _ hx hy => by rw [map_add, map_add, map_add, hx, hy])
      fun σ a => by rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]; exact (map_zsmul f a (α.1 σ)).symm

private def uctReduced (G : Type) [AddCommGroup G] {E : SSet.{0}} {e₀ : E _⦋0⦌} {n : ℕ}
    (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k) :
    SimpCohomology G E (n + 1) ≃+ (IntHomology E (n + 1) →+ G) := by
  have hdiff_cycle : ∀ σ : E _⦋n + 1⦌,
      Finsupp.single σ (1 : ℤ) - Finsupp.single (constSimplex e₀ (n + 1)) 1 ∈ intCycles E (n + 1) := fun σ => by
    change intBoundary E n (Finsupp.single σ 1 - Finsupp.single (constSimplex e₀ (n + 1)) 1) = 0
    rw [map_sub, intBoundary_single, intBoundary_single, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hred n (Nat.lt_succ_self n) (E.δ i σ), hred n (Nat.lt_succ_self n) (E.δ i (constSimplex e₀ (n + 1)))]
  let cls (σ : E _⦋n + 1⦌) : IntHomology E (n + 1) := intHomologyMk E (n + 1) ⟨_, hdiff_cycle σ⟩
  let invCocycle (φ : IntHomology E (n + 1) →+ G) : Cocycles G E (n + 1) :=
    ⟨fun σ => φ (cls σ), funext fun τ => by
      change ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.1 • φ (cls (E.δ i τ)) = 0
      rw [← map_zero φ]; simp_rw [← map_zsmul φ]; rw [← map_sum φ]; congr 1
      have hsum : (∑ i : Fin (n + 3), (-1 : ℤ) ^ i.1 • cls (E.δ i τ)) =
          intHomologyMk E (n + 1)
            ⟨intBoundary E (n + 1) (Finsupp.single τ 1 - Finsupp.single (constSimplex e₀ (n + 2)) 1),
             by change intBoundary E n (intBoundary E (n + 1) _) = 0; exact intBoundary_intBoundary E n _⟩ := by
        simp only [cls, ← map_zsmul, ← map_sum]; congr 1; apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        change ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.1 • (Finsupp.single (E.δ i τ) (1 : ℤ) - Finsupp.single (constSimplex e₀ (n + 1)) (1 : ℤ)) =
          intBoundary E (n + 1) (Finsupp.single τ (1 : ℤ) - Finsupp.single (constSimplex e₀ (n + 2)) (1 : ℤ))
        rw [map_sub, intBoundary_single, intBoundary_single, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, δ_constSimplex]
      rw [hsum]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩⟩
  let invFun : (IntHomology E (n + 1) →+ G) →+ SimpCohomology G E (n + 1) :=
    { toFun := fun φ => simpCohomologyMk G E (n + 1) (invCocycle φ)
      map_zero' := (congrArg (simpCohomologyMk G E (n + 1))
        (Subtype.ext (funext fun _ => rfl) : invCocycle 0 = 0)).trans (map_zero _)
      map_add' := fun φ ψ =>
        (congrArg (simpCohomologyMk G E (n + 1))
          (Subtype.ext (funext fun _ => rfl) : invCocycle (φ + ψ) = invCocycle φ + invCocycle ψ)).trans (map_add _ _ _) }
  refine
    { toFun := kroneckerPair G E (n + 1)
      invFun := invFun
      left_inv := fun c => QuotientAddGroup.induction_on c fun α => by
        change simpCohomologyMk G E (n + 1) _ = simpCohomologyMk G E (n + 1) α
        rw [← sub_eq_zero, ← map_sub]
        change QuotientAddGroup.mk _ = (0 : SimpCohomology G E (n + 1))
        rw [QuotientAddGroup.eq_zero_iff]
        have hval : ∀ σ : E _⦋n + 1⦌, kroneckerPair G E (n + 1) (simpCohomologyMk G E (n + 1) α) (cls σ) =
            α.1 σ - α.1 (constSimplex e₀ (n + 1)) := fun σ => by
          change Finsupp.liftAddHom (fun u => zmultiplesHom G (α.1 u))
              (Finsupp.single σ (1 : ℤ) - Finsupp.single (constSimplex e₀ (n + 1)) 1) = _
          rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]; simp
        by_cases hev : Even n
        · refine ⟨0, ?_⟩; rw [map_zero]; apply Subtype.ext; funext σ
          have hc := congrFun α.2 (constSimplex e₀ (n + 2))
          simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
          simp_rw [δ_constSimplex, ← Finset.sum_smul, sum_neg_one_pow (n + 2), if_pos (hev.add even_two), one_zsmul] at hc
          change (0 : G) = kroneckerPair G E (n + 1) (simpCohomologyMk G E (n + 1) α) (cls σ) - α.1 σ
          rw [hval, hc, sub_zero, sub_self]
        · refine ⟨fun _ => -α.1 (constSimplex e₀ (n + 1)), Subtype.ext (funext fun σ => ?_)⟩
          change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • (-α.1 (constSimplex e₀ (n + 1)))) =
            kroneckerPair G E (n + 1) (simpCohomologyMk G E (n + 1) α) (cls σ) - α.1 σ
          rw [hval, ← Finset.sum_smul, sum_neg_one_pow (n + 1), if_pos (by rwa [Nat.even_add_one]), one_zsmul]; abel
      right_inv := fun φ => AddMonoidHom.ext fun x => Quotient.inductionOn' x fun c => by
        change Finsupp.liftAddHom (fun σ => zmultiplesHom G (φ (cls σ))) c.1 = φ (intHomologyMk E (n + 1) c)
        have hlin : ∀ z : IntChain E (n + 1),
            Finsupp.liftAddHom (fun σ => zmultiplesHom G (φ (cls σ))) z =
              φ (Finsupp.liftAddHom (fun σ => zmultiplesHom _ (cls σ)) z) := fun z =>
          Finsupp.induction_linear z (by simp) (fun _ _ hx hy => by rw [map_add, map_add, map_add, hx, hy])
            fun σ a => by rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]; exact (map_zsmul φ a _).symm
        rw [hlin]; congr 1
        let aug : IntChain E (n + 1) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ
        have hodd_bd : ¬ Even n → ∀ z : IntChain E (n + 1),
            intBoundary E n z = aug z • Finsupp.single (constSimplex e₀ n) 1 := fun hodd z =>
          Finsupp.induction_linear z (by simp)
            (fun _ _ hx hy => by rw [map_add, map_add, add_smul, hx, hy]) fun σ a => by
              rw [intBoundary_single, Finsupp.liftAddHom_apply_single]
              ext u; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, zsmul_eq_mul]
              have hδ : ∀ i : Fin (n + 2), E.δ i σ = constSimplex e₀ n := fun i => hred n (Nat.lt_succ_self n) _
              simp_rw [hδ]
              have hev1 : Even (n + 1) := by rwa [Nat.even_add_one]
              by_cases hu : constSimplex e₀ n = u
              · subst hu; simp only [if_true, ← Finset.sum_mul, sum_neg_one_pow (n + 1), if_pos hev1,
                  one_mul, AddMonoidHom.id_apply, mul_one, Int.cast_id]
              · simp [hu]
        have hc_sub : c.1 - aug c.1 • Finsupp.single (constSimplex e₀ (n + 1)) 1 ∈ intCycles E (n + 1) := by
          change intBoundary E n (c.1 - _) = 0
          rw [map_sub, show intBoundary E n c.1 = 0 from c.2, zero_sub, neg_eq_zero]
          by_cases hev : Even n
          · rw [map_zsmul, intBoundary_single]
            have hev1 : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
            have hsum0 : ∑ i : Fin (n + 2), Finsupp.single (E.δ i (constSimplex e₀ (n + 1))) ((-1 : ℤ) ^ i.1 * 1) = 0 := by
              ext u; simp only [δ_constSimplex, mul_one, Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.zero_apply]
              by_cases hu : constSimplex e₀ n = u
              · subst hu; simp [sum_neg_one_pow (n + 1), hev1]
              · simp [hu]
            rw [hsum0, smul_zero]
          · have h0 : aug c.1 = 0 := by
              have h1 := congrFun (congrArg DFunLike.coe ((hodd_bd hev c.1).symm.trans c.2)) (constSimplex e₀ n)
              simpa using h1
            rw [h0, zero_smul, map_zero]
        have hdecomp : Finsupp.liftAddHom (fun σ => zmultiplesHom _ (cls σ)) c.1 =
            intHomologyMk E (n + 1) c +
              (intHomologyMk E (n + 1) ⟨c.1 - aug c.1 • Finsupp.single (constSimplex e₀ (n + 1)) 1, hc_sub⟩ -
                intHomologyMk E (n + 1) c) := by
          have hgoal : Finsupp.liftAddHom (fun σ => zmultiplesHom _ (cls σ)) c.1 =
              intHomologyMk E (n + 1) ⟨c.1 - aug c.1 • Finsupp.single (constSimplex e₀ (n + 1)) 1, hc_sub⟩ := by
            have hstep : ∀ z : IntChain E (n + 1),
                Finsupp.liftAddHom (fun σ => zmultiplesHom _ (cls σ)) z =
                  intHomologyMk E (n + 1) ⟨z - aug z • Finsupp.single (constSimplex e₀ (n + 1)) 1, by
                    exact Finsupp.induction_linear z (by simp [intCycles])
                      (fun x y hx hy => by
                        have hEq : (x + y) - aug (x + y) • Finsupp.single (constSimplex e₀ (n + 1)) 1 =
                            (x - aug x • Finsupp.single (constSimplex e₀ (n + 1)) 1) +
                            (y - aug y • Finsupp.single (constSimplex e₀ (n + 1)) 1) := by rw [map_add, add_smul]; abel
                        rw [hEq]; exact Submodule.add_mem _ hx hy)
                      fun σ a => by
                        rw [Finsupp.liftAddHom_apply_single]
                        have hEq : Finsupp.single σ a - a • Finsupp.single (constSimplex e₀ (n + 1)) 1 =
                            a • (Finsupp.single σ 1 - Finsupp.single (constSimplex e₀ (n + 1)) 1) := by
                          rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
                        change Finsupp.single σ a - a • Finsupp.single (constSimplex e₀ (n + 1)) 1 ∈ intCycles E (n + 1)
                        rw [hEq]; exact Submodule.smul_mem _ a (hdiff_cycle σ)⟩ := fun z =>
              Finsupp.induction_linear z
                (by rw [map_zero]; exact (map_zero (intHomologyMk E (n + 1))).symm.trans (congrArg _ (Subtype.ext (by simp))))
                (fun x y hx hy => by
                  rw [map_add, hx, hy, ← map_add]; congr 1; apply Subtype.ext
                  change (x - aug x • _) + (y - aug y • _) = (x + y) - aug (x + y) • _; rw [map_add, add_smul]; abel)
                fun σ a => by
                  rw [Finsupp.liftAddHom_apply_single]; change a • cls σ = _
                  rw [← map_zsmul]; congr 1; apply Subtype.ext
                  change a • (Finsupp.single σ 1 - Finsupp.single (constSimplex e₀ (n + 1)) 1) =
                    Finsupp.single σ a - aug (Finsupp.single σ a) • Finsupp.single (constSimplex e₀ (n + 1)) 1
                  rw [Finsupp.liftAddHom_apply_single, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
            exact hstep c.1
          rw [hgoal]; abel
        rw [hdecomp]; suffices hzero : intHomologyMk E (n + 1) ⟨c.1 - aug c.1 • Finsupp.single (constSimplex e₀ (n + 1)) 1, hc_sub⟩ -
            intHomologyMk E (n + 1) c = 0 by rw [hzero, add_zero]
        rw [← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
        by_cases hev : Even n
        · refine ⟨-aug c.1 • Finsupp.single (constSimplex e₀ (n + 2)) 1, Subtype.ext ?_⟩
          change intBoundary E (n + 1) (-aug c.1 • Finsupp.single (constSimplex e₀ (n + 2)) 1) =
            (c.1 - aug c.1 • Finsupp.single (constSimplex e₀ (n + 1)) 1) - c.1
          rw [map_zsmul, intBoundary_single, sub_sub_cancel_left]
          have h1 : (∑ i : Fin (n + 3), Finsupp.single (E.δ i (constSimplex e₀ (n + 2))) ((-1 : ℤ) ^ i.1 * 1)) =
              Finsupp.single (constSimplex e₀ (n + 1)) 1 := by
            ext u; simp only [δ_constSimplex, mul_one, Finsupp.finsetSum_apply, Finsupp.single_apply]
            by_cases hu : constSimplex e₀ (n + 1) = u
            · subst hu; simp [sum_neg_one_pow (n + 2), hev.add even_two]
            · simp [hu]
          rw [h1, neg_smul]
        · refine ⟨0, Subtype.ext ?_⟩
          have h0 : aug c.1 = 0 := by
            have h1 := congrFun (congrArg DFunLike.coe ((hodd_bd hev c.1).symm.trans c.2)) (constSimplex e₀ n)
            simpa using h1
          change intBoundary E (n + 1) 0 = (c.1 - aug c.1 • Finsupp.single (constSimplex e₀ (n + 1)) 1) - c.1
          rw [map_zero, h0, zero_smul, sub_zero, sub_self]
      map_add' := (kroneckerPair G E (n + 1)).map_add }

private lemma uctReduced_apply (G : Type) [AddCommGroup G] {E : SSet.{0}} {e₀ : E _⦋0⦌} {n : ℕ}
    (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k) (c : SimpCohomology G E (n + 1)) :
    uctReduced G hred c = kroneckerPair G E (n + 1) c := rfl

private lemma hurewicz_cohomology_equiv_natural {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    (f : G₁ →+ G₂) {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hconn : ∀ k < n + 1, Subsingleton (kanPi F f₀ k)) (c : SimpCohomology G₁ F (n + 1)) :
    hurewicz_cohomology_equiv G₂ f₀ n hconn (cohomPush f F (n + 1) c) =
      f.comp (hurewicz_cohomology_equiv G₁ f₀ n hconn c) := by
  refine QuotientAddGroup.induction_on c fun α => AddMonoidHom.ext fun x => ?_
  have hE_mk : ∀ (G : Type) [AddCommGroup G] (β : Cocycles G F (n + 1)),
      eilenbergSub_cohomologyEquiv G f₀ (n + 1) (n + 1) hconn (simpCohomologyMk G F (n + 1) β) =
        simpCohomologyMk G (eilenbergSub F f₀ (n + 1)) (n + 1)
          ⟨cochainMap G (eilenbergSub F f₀ (n + 1)).ι (n + 1) β.1, by
            change coboundary G _ (n + 1) (cochainMap G _ (n + 1) β.1) = 0
            rw [← cochainMap_coboundary, β.2]; rfl⟩ := fun _ _ _ => rfl
  simp only [hurewicz_cohomology_equiv, AddEquiv.trans_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change _ = f _
  have hpush : cohomPush f F (n + 1) (simpCohomologyMk G₁ F (n + 1) α) =
      simpCohomologyMk G₂ F (n + 1) ⟨fun σ => f (α.1 σ), funext fun τ => by
        have h := congrFun α.2 τ
        simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h ⊢
        rw [← map_zero f, ← h, map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_zsmul f _ _).symm⟩ := rfl
  rw [show (α : SimpCohomology G₁ F (n + 1)) = simpCohomologyMk G₁ F (n + 1) α from rfl, hpush, hE_mk, hE_mk]
  generalize ((MulEquiv.toAdditive (eilenbergSub_kanPiMulEquiv f₀ (n + 1) n hconn).symm).toAddMonoidHom x) = z
  change Quot.lift (fun s => f (α.1 ((eilenbergSub F f₀ (n + 1)).ι.app (op ⦋n + 1⦌) (SSet.yonedaEquiv s.map))) -
        f (α.1 ((eilenbergSub F f₀ (n + 1)).ι.app (op ⦋n + 1⦌) (constSimplex (eilenbergSubBase F f₀ (n + 1)) (n + 1)))))
      _ (Additive.toMul z) =
    f (Quot.lift (fun s => α.1 ((eilenbergSub F f₀ (n + 1)).ι.app (op ⦋n + 1⦌) (SSet.yonedaEquiv s.map)) -
        α.1 ((eilenbergSub F f₀ (n + 1)).ι.app (op ⦋n + 1⦌) (constSimplex (eilenbergSubBase F f₀ (n + 1)) (n + 1))))
      _ (Additive.toMul z))
  exact Quot.inductionOn (motive := fun q => Quot.lift _ _ q = f (Quot.lift _ _ q)) (Additive.toMul z)
    fun _ => (map_sub f _ _).symm

/-- **Integral Simplicial Hurewicz Theorem:** for every `(n + 1)`-connected Kan complex `(F, f₀)`,
there is an additive isomorphism `IntHomology F (n + 2) ≃+ Additive (kanPi F f₀ (n + 2))`. -/
def simplicial_intHurewicz_equiv {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hconn : ∀ k < n + 2, Subsingleton (kanPi F f₀ k)) :
    IntHomology F (n + 2) ≃+ Additive (kanPi F f₀ (n + 2)) := by
  let E := eilenbergSub F f₀ (n + 2)
  let e₀ := eilenbergSubBase F f₀ (n + 2)
  have hred : ∀ k < n + 2, ∀ σ : (E : SSet.{0}) _⦋k⦌, σ = constSimplex e₀ k :=
    fun _ hk σ => Subtype.ext (eilenbergSub_eq_const_of_lt hk σ.2)
  let Φ (G : Type) [AddCommGroup G] : (IntHomology E (n + 2) →+ G) ≃+ (Additive (kanPi F f₀ (n + 2)) →+ G) :=
    (uctReduced G hred).symm.trans
      ((eilenbergSub_cohomologyEquiv G f₀ (n + 2) (n + 2) hconn).symm.trans
        (hurewicz_cohomology_equiv G f₀ (n + 1) hconn))
  have hΦ_nat : ∀ {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂)
      (φ : IntHomology E (n + 2) →+ G₁), Φ G₂ (f.comp φ) = f.comp (Φ G₁ φ) := fun {G₁ G₂} _ _ f φ => by
    have h1 : ∀ c : SimpCohomology G₁ F (n + 2),
        eilenbergSub_cohomologyEquiv G₂ f₀ (n + 2) (n + 2) hconn (cohomPush f F (n + 2) c) =
          cohomPush f E (n + 2) (eilenbergSub_cohomologyEquiv G₁ f₀ (n + 2) (n + 2) hconn c) :=
      fun c => QuotientAddGroup.induction_on c fun _ => rfl
    let c₀ := (eilenbergSub_cohomologyEquiv G₁ f₀ (n + 2) (n + 2) hconn).symm ((uctReduced G₁ hred).symm φ)
    have hc₀ : (uctReduced G₂ hred).symm (f.comp φ) =
        eilenbergSub_cohomologyEquiv G₂ f₀ (n + 2) (n + 2) hconn (cohomPush f F (n + 2) c₀) := by
      apply (uctReduced G₂ hred).injective
      rw [AddEquiv.apply_symm_apply, h1, uctReduced_apply, kroneckerPair_natural, ← uctReduced_apply G₁ hred, AddEquiv.apply_symm_apply]
      exact congrArg f.comp (AddEquiv.apply_symm_apply (uctReduced G₁ hred) φ).symm
    change hurewicz_cohomology_equiv G₂ f₀ (n + 1) hconn
        ((eilenbergSub_cohomologyEquiv G₂ f₀ (n + 2) (n + 2) hconn).symm ((uctReduced G₂ hred).symm (f.comp φ))) =
      f.comp (hurewicz_cohomology_equiv G₁ f₀ (n + 1) hconn c₀)
    rw [hc₀, AddEquiv.symm_apply_apply]; exact hurewicz_cohomology_equiv_natural f f₀ (n + 1) hconn c₀
  let bwd : Additive (kanPi F f₀ (n + 2)) →+ IntHomology E (n + 2) := Φ (IntHomology E (n + 2)) (AddMonoidHom.id _)
  let fwd : IntHomology E (n + 2) →+ Additive (kanPi F f₀ (n + 2)) :=
    (Φ (Additive (kanPi F f₀ (n + 2)))).symm (AddMonoidHom.id _)
  have hfb : fwd.comp bwd = AddMonoidHom.id _ := by
    change fwd.comp (Φ _ (AddMonoidHom.id _)) = _
    rw [← hΦ_nat fwd, AddMonoidHom.comp_id, AddEquiv.apply_symm_apply]
  have hbf : bwd.comp fwd = AddMonoidHom.id _ := by
    apply (Φ (IntHomology E (n + 2))).injective
    rw [hΦ_nat bwd, AddEquiv.apply_symm_apply, AddMonoidHom.comp_id]
  let eE : IntHomology E (n + 2) ≃+ Additive (kanPi F f₀ (n + 2)) :=
    { toFun := fwd, invFun := bwd, left_inv := DFunLike.congr_fun hbf, right_inv := DFunLike.congr_fun hfb, map_add' := fwd.map_add }
  let hex := eilenbergRetract f₀ (n + 2) hconn
  exact (intHomologyEquivOfRetract E.ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1
    hex.choose_spec.choose_spec.2.2.1 (n + 2)).symm.toAddEquiv.trans eE

end IntegralHurewicz

end SymmetryPhysics.Topology.GeometricBordism.IntegralHurewicz
