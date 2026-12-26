/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPCohomology
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralRelativeCohomology

/-!
# Mod-`p` Reduction, Bockstein Long Exact Sequence, and Five-Lemma Transfer

Connects integral singular cohomology `IntCohomology` / `IntRelCohomology` to mod-`p`
cohomology `ModPCohomology` / `ModPRelCohomology` for every prime `p` (`[Fact (Nat.Prime p)]`):

1. **Topological abbreviations & mod-`p` reduction (`ModPTopCohomology`, `ModPTopRelCohomology`,
   `reduceModP`, `reduceModPRel`, `reduceModP_cup`).**
2. **Bockstein long exact sequence (`bocksteinRel`, `reduceModPRel_exact_at_int`,
   `reduceModPRel_exact_at_modP`, `reduceModPRel_exact_at_bockstein`).**
3. **Bockstein Five Lemma (`modPRelCohomologyMap_bijective_of_int`,
   `modPCohomologyMap_bijective_of_int`, `modPRelCohomology_subsingleton_of_int`,
   `modPCohomology_subsingleton_of_int`, `intCohomology_zero_torsion_free`).**
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

/-! ### 1. Topological Abbreviations and Mod-`p` Reduction -/

abbrev ModPTopCohomology (p : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  ModPCohomology p (topSSet X) n

abbrev ModPTopRelCohomology (p : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type :=
  ModPRelCohomology p (topSSet X) (subspaceSubcomplex X A) n

def modPTopCohomologyMap (p : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ModPTopCohomology p Y n →ₗ[ZMod p] ModPTopCohomology p X n :=
  modPCohomologyMap p (topSSetMap f) n

def modPTopRelCohomologyMap (p : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n : ℕ) :
    ModPTopRelCohomology p Y B n →ₗ[ZMod p] ModPTopRelCohomology p X A n :=
  modPRelCohomologyMap p (topSSetMap f) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)) n

def reduceModPCochain (p : ℕ) (S : SSet.{0}) (n : ℕ) : IntCochain S n →ₗ[ℤ] ModPCochain p S n where
  toFun α σ := (α σ : ZMod p)
  map_add' _ _ := funext fun _ => Int.cast_add _ _
  map_smul' _ _ := funext fun _ => by simp [zsmul_eq_mul]

lemma reduceModPCochain_coboundary (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    reduceModPCochain p S (n + 1) (intCoboundary S n α) = modPCoboundary p S n (reduceModPCochain p S n α) := by
  funext σ; change ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α (S.δ i σ) : ℤ) : ZMod p) = _
  rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ => by simp [reduceModPCochain]

/-- Mod-`p` reduction `H^n(S; ℤ) →ₗ[ℤ] H^n(S; 𝔽_p)`. -/
def reduceModP (p : ℕ) (S : SSet.{0}) (n : ℕ) : IntCohomology S n →ₗ[ℤ] ModPCohomology p S n :=
  (QuotientAddGroup.lift (intCoboundaries S n).toAddSubgroup
    ({ toFun := fun α => modPCohomologyMk p S n ⟨reduceModPCochain p S n α.1, by
          change modPCoboundary p S n (reduceModPCochain p S n α.1) = 0
          rw [← reduceModPCochain_coboundary, show intCoboundary S n α.1 = 0 from α.2, map_zero]⟩
       map_zero' := (congrArg (modPCohomologyMk p S n) (Subtype.ext (map_zero (reduceModPCochain p S n)))).trans (map_zero _)
       map_add' := fun _ _ => congrArg (modPCohomologyMk p S n) (Subtype.ext (map_add _ _ _)) } :
      intCocycles S n →+ ModPCohomology p S n)
    (by
      intro α hα; change modPCohomologyMk p S n _ = 0
      cases n with
      | zero => have h0 : α = 0 := hα; rw [show (⟨reduceModPCochain p S 0 α.1, _⟩ : modPCocycles p S 0) = 0 from Subtype.ext (by rw [h0]; exact map_zero _), map_zero]
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨reduceModPCochain p S k β,
          Subtype.ext ((reduceModPCochain_coboundary p S k β).symm.trans (congrArg (reduceModPCochain p S (k + 1)) (congrArg Subtype.val hβ)))⟩)).toIntLinearMap

/-- Relative mod-`p` reduction `H^n(S, A; ℤ) →ₗ[ℤ] H^n(S, A; 𝔽_p)`. -/
def reduceModPRel (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    IntRelCohomology S A n →ₗ[ℤ] ModPRelCohomology p S A n :=
  (QuotientAddGroup.lift (intRelCoboundaries S A n).toAddSubgroup
    ({ toFun := fun α => modPRelCohomologyMk p S A n ⟨reduceModPCochain p S n α.1,
          (modPRelCochains_mem_iff p S A _).mpr fun σ hσ => by
            change ((α.1 σ : ℤ) : ZMod p) = 0; rw [(intRelCochains_mem_iff S A α.1).mp α.2.1 σ hσ, Int.cast_zero],
          by change modPCoboundary p S n (reduceModPCochain p S n α.1) = 0
             rw [← reduceModPCochain_coboundary, show intCoboundary S n α.1 = 0 from α.2.2, map_zero]⟩
       map_zero' := (congrArg (modPRelCohomologyMk p S A n) (Subtype.ext (map_zero (reduceModPCochain p S n)))).trans (map_zero _)
       map_add' := fun _ _ => congrArg (modPRelCohomologyMk p S A n) (Subtype.ext (map_add _ _ _)) } :
      intRelCocycles S A n →+ ModPRelCohomology p S A n)
    (by
      intro α hα; change modPRelCohomologyMk p S A n _ = 0
      cases n with
      | zero =>
        have h0 : α = 0 := hα; subst h0
        exact (congrArg (modPRelCohomologyMk p S A 0) (Subtype.ext (map_zero (reduceModPCochain p S 0)))).trans (map_zero _)
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨reduceModPCochain p S k β.1,
          (modPRelCochains_mem_iff p S A _).mpr fun σ hσ => by
            change ((β.1 σ : ℤ) : ZMod p) = 0; rw [(intRelCochains_mem_iff S A β.1).mp β.2 σ hσ, Int.cast_zero]⟩,
          Subtype.ext ((reduceModPCochain_coboundary p S k β.1).symm.trans (congrArg (reduceModPCochain p S (k + 1)) (congrArg Subtype.val hβ)))⟩)).toIntLinearMap

lemma reduceModP_natural (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (x : IntCohomology S₂ n) :
    reduceModP p S₁ n (intCohomologyMap f n x) = modPCohomologyMap p f n (reduceModP p S₂ n x) :=
  Quotient.inductionOn' x fun _ => rfl

lemma reduceModPRel_natural (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (x : IntRelCohomology S₂ A₂ n) :
    reduceModPRel p S₁ A₁ n (intRelCohomologyMap f hf n x) = modPRelCohomologyMap p f hf n (reduceModPRel p S₂ A₂ n x) :=
  Quotient.inductionOn' x fun _ => rfl

lemma reduceModP_cup (p : ℕ) (S : SSet.{0}) {m n : ℕ} (x : IntCohomology S m) (y : IntCohomology S n) :
    reduceModP p S (m + n) (intCup S x y) = modPCup p S (reduceModP p S m x) (reduceModP p S n y) :=
  Quotient.inductionOn₂' x y fun α β => by
    change reduceModP p S (m + n) (intCup S (intCohomologyMk S m α) (intCohomologyMk S n β)) = _
    rw [intCup_mk]; change modPCohomologyMk p S (m + n) _ = modPCup p S (modPCohomologyMk p S m _) (modPCohomologyMk p S n _)
    rw [modPCup_mk]; exact congrArg (modPCohomologyMk p S (m + n)) (Subtype.ext (funext fun σ => Int.cast_mul _ _))

/-! ### 2. Relative Bockstein Long Exact Sequence and Five-Lemma Transfer -/

section Bockstein

variable (p : ℕ) [Fact (Nat.Prime p)]

private lemma p_pos : 0 < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : Nat.Prime p).pos
private lemma p_ne_zero_int : (p : ℤ) ≠ 0 := (p_pos p).ne'

private def liftZModCochain (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) : IntCochain S n :=
  fun σ => (ZMod.val (α σ) : ℤ)

private lemma reduceModP_liftZModCochain (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    reduceModPCochain p S n (liftZModCochain p S n α) = α :=
  funext fun σ => by change ((ZMod.val (α σ) : ℤ) : ZMod p) = α σ; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma dvd_of_reduceModP_zero {a : ℤ} (h : (a : ZMod p) = 0) : (p : ℤ) ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h

omit [Fact (Nat.Prime p)] in
private lemma liftZModCochain_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) {α : ModPCochain p S n}
    (hα : α ∈ modPRelCochains p S A n) : liftZModCochain p S n α ∈ intRelCochains S A n :=
  (intRelCochains_mem_iff S A _).mpr fun σ hσ => by
    change (ZMod.val (α σ) : ℤ) = 0; rw [(modPRelCochains_mem_iff p S A α).mp hα σ hσ, ZMod.val_zero]; rfl

private lemma divP_coboundary_cocycle (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) (α : modPRelCocycles p S A n) :
    let γ : IntCochain S (n + 1) := fun σ => intCoboundary S n (liftZModCochain p S n α.1) σ / (p : ℤ)
    γ ∈ intRelCocycles S A (n + 1) ∧ (p : ℤ) • γ = intCoboundary S n (liftZModCochain p S n α.1) := by
  intro γ
  have hdvd : ∀ σ, (p : ℤ) ∣ intCoboundary S n (liftZModCochain p S n α.1) σ := fun σ =>
    dvd_of_reduceModP_zero p (by
      have h1 := congrFun (reduceModPCochain_coboundary p S n (liftZModCochain p S n α.1)) σ
      rw [reduceModP_liftZModCochain, show modPCoboundary p S n α.1 = 0 from α.2.2] at h1; exact h1)
  have hpγ : (p : ℤ) • γ = intCoboundary S n (liftZModCochain p S n α.1) := funext fun σ =>
    Int.mul_ediv_cancel' (hdvd σ)
  refine ⟨⟨(intRelCochains_mem_iff S A γ).mpr fun σ hσ => ?_, ?_⟩, hpγ⟩
  · have h0 := (intRelCochains_mem_iff S A _).mp (intCoboundary_mem_relCochains S A (liftZModCochain_rel p S A n α.2.1)) σ hσ
    exact (mul_eq_zero.mp ((congrFun hpγ σ).trans h0)).resolve_left (p_ne_zero_int p)
  · change intCoboundary S (n + 1) γ = 0; funext σ
    have h0 := congrFun (by rw [← map_zsmul, hpγ, intCoboundary_intCoboundary] : (p : ℤ) • intCoboundary S (n + 1) γ = 0) σ
    exact (mul_eq_zero.mp h0).resolve_left (p_ne_zero_int p)

/-- Relative Bockstein connecting homomorphism `β : H^n(S, A; 𝔽_p) →ₗ[ℤ] H^{n+1}(S, A; ℤ)`. -/
def bocksteinRel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    ModPRelCohomology p S A n →ₗ[ℤ] IntRelCohomology S A (n + 1) :=
  (QuotientAddGroup.lift (modPRelCoboundaries p S A n).toAddSubgroup
    ({ toFun := fun α => intRelCohomologyMk S A (n + 1) ⟨_, (divP_coboundary_cocycle p S A n α).1⟩
       map_zero' := by
         change intRelCohomologyMk S A (n + 1) ⟨_, _⟩ = 0
         have hz : (fun σ => intCoboundary S n (liftZModCochain p S n (0 : ModPCochain p S n)) σ / (p : ℤ)) = 0 := by
           funext σ; change intCoboundary S n (fun _ => (ZMod.val (0 : ZMod p) : ℤ)) σ / (p : ℤ) = 0
           simp [Int.zero_ediv]
         exact (congrArg (intRelCohomologyMk S A (n + 1)) (Subtype.ext hz)).trans (map_zero _)
       map_add' := fun α₁ α₂ => by
         change intRelCohomologyMk S A (n + 1) _ = intRelCohomologyMk S A (n + 1) _ + intRelCohomologyMk S A (n + 1) _
         rw [← sub_eq_zero, ← map_add, ← map_sub]
         let d : IntCochain S n := liftZModCochain p S n (α₁.1 + α₂.1) - (liftZModCochain p S n α₁.1 + liftZModCochain p S n α₂.1)
         have hdvd : ∀ σ, (p : ℤ) ∣ d σ := fun σ => dvd_of_reduceModP_zero p (by
           dsimp only [d, Pi.sub_apply, Pi.add_apply]; rw [Int.cast_sub, Int.cast_add]; simp [liftZModCochain])
         let q : IntCochain S n := fun σ => d σ / (p : ℤ)
         have hq_rel : q ∈ intRelCochains S A n := (intRelCochains_mem_iff S A q).mpr fun σ hσ => by
           have h0 : d σ = 0 := by
             have h1 := (intRelCochains_mem_iff S A _).mp (liftZModCochain_rel p S A n (Submodule.add_mem _ α₁.2.1 α₂.2.1)) σ hσ
             have h2 := (intRelCochains_mem_iff S A _).mp (liftZModCochain_rel p S A n α₁.2.1) σ hσ
             have h3 := (intRelCochains_mem_iff S A _).mp (liftZModCochain_rel p S A n α₂.2.1) σ hσ
             dsimp only [d, Pi.sub_apply, Pi.add_apply]; rw [h1, h2, h3]; ring
           change d σ / (p : ℤ) = 0; rw [h0, Int.zero_ediv]
         have hpq : (p : ℤ) • q = d := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
         refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨q, hq_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
         refine mul_left_cancel₀ (p_ne_zero_int p) ?_
         change (p : ℤ) * intCoboundary S n q σ = (p : ℤ) *
           (intCoboundary S n (liftZModCochain p S n (α₁.1 + α₂.1)) σ / (p : ℤ) -
             (intCoboundary S n (liftZModCochain p S n α₁.1) σ / (p : ℤ) + intCoboundary S n (liftZModCochain p S n α₂.1) σ / (p : ℤ)))
         have hL : (p : ℤ) * intCoboundary S n q σ = intCoboundary S n d σ := by rw [← hpq, map_zsmul]; rfl
         have hR1 := congrFun (divP_coboundary_cocycle p S A n (α₁ + α₂)).2 σ
         have hR2 := congrFun (divP_coboundary_cocycle p S A n α₁).2 σ
         have hR3 := congrFun (divP_coboundary_cocycle p S A n α₂).2 σ
         rw [hL, show intCoboundary S n d σ = intCoboundary S n (liftZModCochain p S n (α₁.1 + α₂.1)) σ -
           (intCoboundary S n (liftZModCochain p S n α₁.1) σ + intCoboundary S n (liftZModCochain p S n α₂.1) σ) from by
             change intCoboundary S n (liftZModCochain p S n (α₁.1 + α₂.1) - (liftZModCochain p S n α₁.1 + liftZModCochain p S n α₂.1)) σ = _
             rw [map_sub, map_add]; rfl, mul_sub, mul_add]
         exact congrArg₂ (· - ·) hR1.symm (congrArg₂ (· + ·) hR2.symm hR3.symm) } :
      modPRelCocycles p S A n →+ IntRelCohomology S A (n + 1))
    (by
      intro α hα; cases n with
      | zero =>
        have h0 : α = 0 := hα; subst h0
        have hz : (fun σ => intCoboundary S 0 (liftZModCochain p S 0 (0 : ModPCochain p S 0)) σ / (p : ℤ)) = 0 := by
          funext σ; change intCoboundary S 0 (fun _ => (ZMod.val (0 : ZMod p) : ℤ)) σ / (p : ℤ) = 0; simp [Int.zero_ediv]
        exact (congrArg (intRelCohomologyMk S A 1) (Subtype.ext hz)).trans (map_zero _)
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        have hβ' : modPCoboundary p S k β.1 = α.1 := congrArg Subtype.val hβ
        let d : IntCochain S (k + 1) := liftZModCochain p S (k + 1) α.1 - intCoboundary S k (liftZModCochain p S k β.1)
        have hdvd : ∀ σ, (p : ℤ) ∣ d σ := fun σ => dvd_of_reduceModP_zero p (by
          dsimp only [d, Pi.sub_apply]; rw [Int.cast_sub]
          change ((liftZModCochain p S (k + 1) α.1 σ : ℤ) : ZMod p) -
            (reduceModPCochain p S (k + 1) (intCoboundary S k (liftZModCochain p S k β.1)) σ) = 0
          rw [reduceModPCochain_coboundary, reduceModP_liftZModCochain, hβ']; simp [liftZModCochain])
        let q : IntCochain S (k + 1) := fun σ => d σ / (p : ℤ)
        have hq_rel : q ∈ intRelCochains S A (k + 1) := (intRelCochains_mem_iff S A q).mpr fun σ hσ => by
          have h0 : d σ = 0 := by
            have h1 := (intRelCochains_mem_iff S A _).mp (liftZModCochain_rel p S A (k + 1) α.2.1) σ hσ
            have h2 := (intRelCochains_mem_iff S A _).mp (intCoboundary_mem_relCochains S A (liftZModCochain_rel p S A k β.2)) σ hσ
            dsimp only [d, Pi.sub_apply]; rw [h1, h2, sub_zero]
          change d σ / (p : ℤ) = 0; rw [h0, Int.zero_ediv]
        have hpq : (p : ℤ) • q = d := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨q, hq_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
        refine mul_left_cancel₀ (p_ne_zero_int p) ?_
        change (p : ℤ) * intCoboundary S (k + 1) q σ =
          (p : ℤ) * (intCoboundary S (k + 1) (liftZModCochain p S (k + 1) α.1) σ / (p : ℤ))
        have hL : (p : ℤ) * intCoboundary S (k + 1) q σ = intCoboundary S (k + 1) d σ := by rw [← hpq, map_zsmul]; rfl
        rw [hL, show intCoboundary S (k + 1) d σ = intCoboundary S (k + 1) (liftZModCochain p S (k + 1) α.1) σ from
          congrFun (by dsimp only [d]; rw [map_sub, intCoboundary_intCoboundary, sub_zero]) σ]
        exact (congrFun (divP_coboundary_cocycle p S A (k + 1) α).2 σ).symm)).toIntLinearMap

lemma bocksteinRel_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (x : ModPRelCohomology p S₂ A₂ n) :
    intRelCohomologyMap f hf (n + 1) (bocksteinRel p S₂ A₂ n x) =
      bocksteinRel p S₁ A₁ n (modPRelCohomologyMap p f hf n x) :=
  Quotient.inductionOn' x fun α => by
    change intRelCohomologyMk S₁ A₁ (n + 1) _ = intRelCohomologyMk S₁ A₁ (n + 1) _
    congr 1; apply Subtype.ext; funext σ
    change intCoboundary S₂ n (liftZModCochain p S₂ n α.1) (f.app (op ⦋n + 1⦌) σ) / (p : ℤ) =
      intCoboundary S₁ n (liftZModCochain p S₁ n (modPCochainMap p f n α.1)) σ / (p : ℤ)
    congr 1; exact congrFun (intCochainMap_coboundary f n (liftZModCochain p S₂ n α.1)) σ

/-- Exactness of `H^n(S, A; ℤ) --×p--> H^n(S, A; ℤ) --mod p--> H^n(S, A; 𝔽_p)`. -/
theorem reduceModPRel_exact_at_int (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (reduceModPRel p S A n) = LinearMap.range ((p : ℤ) • (LinearMap.id : IntRelCohomology S A n →ₗ[ℤ] IntRelCohomology S A n)) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine Quotient.inductionOn' x fun α => ?_; constructor
  · intro h0; cases n with
    | zero =>
      have hα0 : reduceModPCochain p S 0 α.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0)
      have hdvd : ∀ σ, (p : ℤ) ∣ α.1 σ := fun σ => dvd_of_reduceModP_zero p (congrFun hα0 σ)
      let γ : IntCochain S 0 := fun σ => α.1 σ / (p : ℤ)
      have hpγ : (p : ℤ) • γ = α.1 := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
      have hγ_rel : γ ∈ intRelCochains S A 0 := (intRelCochains_mem_iff S A γ).mpr fun σ hσ =>
        (mul_eq_zero.mp ((congrFun hpγ σ).trans ((intRelCochains_mem_iff S A α.1).mp α.2.1 σ hσ))).resolve_left (p_ne_zero_int p)
      have hγ_coc : intCoboundary S 0 γ = 0 := funext fun σ =>
        (mul_eq_zero.mp (congrFun (by rw [← map_zsmul, hpγ]; exact α.2.2 : (p : ℤ) • intCoboundary S 0 γ = 0) σ)).resolve_left (p_ne_zero_int p)
      exact ⟨intRelCohomologyMk S A 0 ⟨γ, hγ_rel, hγ_coc⟩, by change (p : ℤ) • intRelCohomologyMk S A 0 _ = _; rw [← map_zsmul]; exact congrArg (intRelCohomologyMk S A 0) (Subtype.ext hpγ)⟩
    | succ k =>
      rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨β, hβ⟩
      have hβ' : modPCoboundary p S k β.1 = reduceModPCochain p S (k + 1) α.1 := congrArg Subtype.val hβ
      let δβ := intCoboundary S k (liftZModCochain p S k β.1)
      have hdvd : ∀ σ, (p : ℤ) ∣ (α.1 - δβ) σ := fun σ => dvd_of_reduceModP_zero p (by
        dsimp only [Pi.sub_apply]; rw [Int.cast_sub]
        change ((α.1 σ : ℤ) : ZMod p) - reduceModPCochain p S (k + 1) δβ σ = 0
        rw [reduceModPCochain_coboundary, reduceModP_liftZModCochain, hβ']; simp [reduceModPCochain])
      let γ : IntCochain S (k + 1) := fun σ => (α.1 - δβ) σ / (p : ℤ)
      have hpγ : (p : ℤ) • γ = α.1 - δβ := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
      have hγ_rel : γ ∈ intRelCochains S A (k + 1) := (intRelCochains_mem_iff S A γ).mpr fun σ hσ =>
        (mul_eq_zero.mp ((congrFun hpγ σ).trans ((intRelCochains_mem_iff S A _).mp
          (Submodule.sub_mem _ α.2.1 (intCoboundary_mem_relCochains S A (liftZModCochain_rel p S A k β.2))) σ hσ))).resolve_left (p_ne_zero_int p)
      have hγ_coc : intCoboundary S (k + 1) γ = 0 := funext fun σ =>
        (mul_eq_zero.mp (congrFun (by
          rw [← map_zsmul, hpγ, map_sub, show intCoboundary S (k + 1) α.1 = 0 from α.2.2, intCoboundary_intCoboundary, sub_zero] :
          (p : ℤ) • intCoboundary S (k + 1) γ = 0) σ)).resolve_left (p_ne_zero_int p)
      refine ⟨intRelCohomologyMk S A (k + 1) ⟨γ, hγ_rel, hγ_coc⟩, ?_⟩
      change (p : ℤ) • intRelCohomologyMk S A (k + 1) ⟨γ, hγ_rel, hγ_coc⟩ = intRelCohomologyMk S A (k + 1) α
      rw [← sub_eq_zero, ← map_zsmul, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨-(liftZModCochain p S k β.1), Submodule.neg_mem _ (liftZModCochain_rel p S A k β.2)⟩, Subtype.ext ?_⟩
      change intCoboundary S k (-(liftZModCochain p S k β.1)) = (p : ℤ) • γ - α.1; rw [map_neg, hpγ]; abel
  · rintro ⟨u, hu⟩; rw [← hu]
    change reduceModPRel p S A n ((p : ℤ) • u) = 0; rw [map_zsmul]
    change (p : ℤ) • reduceModPRel p S A n u = 0
    rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_self, zero_smul]

/-- Exactness of `H^n(S, A; ℤ) --mod p--> H^n(S, A; 𝔽_p) --β--> H^{n+1}(S, A; ℤ)`. -/
theorem reduceModPRel_exact_at_modP (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (bocksteinRel p S A n) = LinearMap.range (reduceModPRel p S A n) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine Quotient.inductionOn' x fun α => ?_; constructor
  · intro h0; rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨β, hβ⟩
    have hβ' : intCoboundary S n β.1 = fun σ => intCoboundary S n (liftZModCochain p S n α.1) σ / (p : ℤ) := congrArg Subtype.val hβ
    let γ : IntCochain S n := liftZModCochain p S n α.1 - (p : ℤ) • β.1
    have hγ_rel : γ ∈ intRelCochains S A n := Submodule.sub_mem _ (liftZModCochain_rel p S A n α.2.1) (Submodule.smul_mem _ _ β.2)
    have hγ_coc : intCoboundary S n γ = 0 := by
      rw [map_sub, map_zsmul, hβ', (divP_coboundary_cocycle p S A n α).2, sub_self]
    refine ⟨intRelCohomologyMk S A n ⟨γ, hγ_rel, hγ_coc⟩, congrArg (modPRelCohomologyMk p S A n) (Subtype.ext (funext fun σ => ?_))⟩
    change ((liftZModCochain p S n α.1 σ - (p : ℤ) * β.1 σ : ℤ) : ZMod p) = α.1 σ
    simp [liftZModCochain]
  · rintro ⟨u, hu⟩; refine Quotient.inductionOn' u (fun γ hγ => ?_) hu
    rw [← hγ]; change intRelCohomologyMk S A (n + 1) _ = 0
    let d : IntCochain S n := liftZModCochain p S n (reduceModPCochain p S n γ.1) - γ.1
    have hdvd : ∀ σ, (p : ℤ) ∣ d σ := fun σ => dvd_of_reduceModP_zero p (by
      dsimp only [d, Pi.sub_apply]; rw [Int.cast_sub]; simp [liftZModCochain, reduceModPCochain])
    let q : IntCochain S n := fun σ => d σ / (p : ℤ)
    have hpq : (p : ℤ) • q = d := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
    have hγr_rel : reduceModPCochain p S n γ.1 ∈ modPRelCochains p S A n :=
      (modPRelCochains_mem_iff p S A _).mpr fun τ hτ => by
        change ((γ.1 τ : ℤ) : ZMod p) = 0; rw [(intRelCochains_mem_iff S A γ.1).mp γ.2.1 τ hτ, Int.cast_zero]
    have hγr_coc : reduceModPCochain p S n γ.1 ∈ modPCocycles p S n := by
      change modPCoboundary p S n (reduceModPCochain p S n γ.1) = 0
      rw [← reduceModPCochain_coboundary, show intCoboundary S n γ.1 = 0 from γ.2.2, map_zero]
    have hq_rel : q ∈ intRelCochains S A n := (intRelCochains_mem_iff S A q).mpr fun σ hσ =>
      (mul_eq_zero.mp ((congrFun hpq σ).trans ((intRelCochains_mem_iff S A _).mp
        (Submodule.sub_mem _ (liftZModCochain_rel p S A n hγr_rel) γ.2.1) σ hσ))).resolve_left (p_ne_zero_int p)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨q, hq_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
    refine mul_left_cancel₀ (p_ne_zero_int p) ?_
    change (p : ℤ) * intCoboundary S n q σ =
      (p : ℤ) * (intCoboundary S n (liftZModCochain p S n (reduceModPCochain p S n γ.1)) σ / (p : ℤ))
    have hL : (p : ℤ) * intCoboundary S n q σ = intCoboundary S n d σ := by rw [← hpq, map_zsmul]; rfl
    rw [hL, show intCoboundary S n d σ = intCoboundary S n (liftZModCochain p S n (reduceModPCochain p S n γ.1)) σ from
      congrFun (by dsimp only [d]; rw [map_sub, show intCoboundary S n γ.1 = 0 from γ.2.2, sub_zero]) σ]
    exact (congrFun (divP_coboundary_cocycle p S A n ⟨reduceModPCochain p S n γ.1, hγr_rel, hγr_coc⟩).2 σ).symm

/-- Exactness of `H^n(S, A; 𝔽_p) --β--> H^{n+1}(S, A; ℤ) --×p--> H^{n+1}(S, A; ℤ)`. -/
theorem reduceModPRel_exact_at_bockstein (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker ((p : ℤ) • (LinearMap.id : IntRelCohomology S A (n + 1) →ₗ[ℤ] IntRelCohomology S A (n + 1))) =
      LinearMap.range (bocksteinRel p S A n) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine Quotient.inductionOn' x fun γ => ?_; constructor
  · intro h0; rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨β, hβ⟩
    have hβ' : intCoboundary S n β.1 = (p : ℤ) • γ.1 := congrArg Subtype.val hβ
    let α : ModPCochain p S n := reduceModPCochain p S n β.1
    have hα_rel : α ∈ modPRelCochains p S A n := (modPRelCochains_mem_iff p S A α).mpr fun σ hσ => by
      change ((β.1 σ : ℤ) : ZMod p) = 0; rw [(intRelCochains_mem_iff S A β.1).mp β.2 σ hσ, Int.cast_zero]
    have hα_coc : modPCoboundary p S n α = 0 := by
      rw [← reduceModPCochain_coboundary, hβ']; funext σ
      change (((p : ℤ) * γ.1 σ : ℤ) : ZMod p) = 0; simp
    refine ⟨modPRelCohomologyMk p S A n ⟨α, hα_rel, hα_coc⟩, ?_⟩
    change intRelCohomologyMk S A (n + 1) _ = intRelCohomologyMk S A (n + 1) γ
    rw [← sub_eq_zero, ← map_sub]
    let d : IntCochain S n := liftZModCochain p S n α - β.1
    have hdvd : ∀ σ, (p : ℤ) ∣ d σ := fun σ => dvd_of_reduceModP_zero p (by
      dsimp only [d, Pi.sub_apply]; rw [Int.cast_sub]; simp [liftZModCochain, α, reduceModPCochain])
    let q : IntCochain S n := fun σ => d σ / (p : ℤ)
    have hpq : (p : ℤ) • q = d := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
    have hq_rel : q ∈ intRelCochains S A n := (intRelCochains_mem_iff S A q).mpr fun σ hσ =>
      (mul_eq_zero.mp ((congrFun hpq σ).trans ((intRelCochains_mem_iff S A _).mp
        (Submodule.sub_mem _ (liftZModCochain_rel p S A n hα_rel) β.2) σ hσ))).resolve_left (p_ne_zero_int p)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨q, hq_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
    refine mul_left_cancel₀ (p_ne_zero_int p) ?_
    change (p : ℤ) * intCoboundary S n q σ =
      (p : ℤ) * (intCoboundary S n (liftZModCochain p S n α) σ / (p : ℤ) - γ.1 σ)
    have hL : (p : ℤ) * intCoboundary S n q σ = intCoboundary S n d σ := by rw [← hpq, map_zsmul]; rfl
    rw [hL, show intCoboundary S n d σ = intCoboundary S n (liftZModCochain p S n α) σ - intCoboundary S n β.1 σ from by
      change intCoboundary S n (liftZModCochain p S n α - β.1) σ = _; rw [map_sub]; rfl, congrFun hβ' σ, mul_sub]
    exact congrArg (· - (p : ℤ) * γ.1 σ) (congrFun (divP_coboundary_cocycle p S A n ⟨α, hα_rel, hα_coc⟩).2 σ).symm
  · rintro ⟨u, hu⟩; refine Quotient.inductionOn' u (fun α hα => ?_) hu
    rw [← hα]; change (p : ℤ) • intRelCohomologyMk S A (n + 1) _ = 0; rw [← map_zsmul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨liftZModCochain p S n α.1, liftZModCochain_rel p S A n α.2.1⟩,
      Subtype.ext (divP_coboundary_cocycle p S A n α).2.symm⟩

/-- **Bockstein Five Lemma (relative):** if `f : (S₁, A₁) ⟶ (S₂, A₂)` induces bijections on
integral relative cohomology in degrees `n` and `n + 1`, then it induces a bijection on
mod-`p` relative cohomology in degree `n`. -/
theorem modPRelCohomologyMap_bijective_of_int {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ)
    (hbij_n : Function.Bijective (intRelCohomologyMap f hf n))
    (hbij_n1 : Function.Bijective (intRelCohomologyMap f hf (n + 1))) :
    Function.Bijective (modPRelCohomologyMap p f hf n) := by
  refine ⟨fun x₁ x₂ hx => sub_eq_zero.mp ?_, fun y => ?_⟩
  · set x := x₁ - x₂
    have hx0 : modPRelCohomologyMap p f hf n x = 0 := by rw [map_sub, hx, sub_self]
    have hbx : bocksteinRel p S₂ A₂ n x = 0 := hbij_n1.1 (by rw [bocksteinRel_natural, hx0, map_zero, map_zero])
    obtain ⟨u, hu⟩ := (reduceModPRel_exact_at_modP p S₂ A₂ n ▸ hbx : x ∈ LinearMap.range (reduceModPRel p S₂ A₂ n))
    have hfu : reduceModPRel p S₁ A₁ n (intRelCohomologyMap f hf n u) = 0 := by rw [reduceModPRel_natural, hu, hx0]
    obtain ⟨v, hv⟩ := (reduceModPRel_exact_at_int p S₁ A₁ n ▸ hfu :
      intRelCohomologyMap f hf n u ∈ LinearMap.range ((p : ℤ) • (LinearMap.id : IntRelCohomology S₁ A₁ n →ₗ[ℤ] _)))
    obtain ⟨w, rfl⟩ := hbij_n.2 v
    have huw : u = (p : ℤ) • w := hbij_n.1 (by rw [map_zsmul]; exact hv.symm)
    rw [← hu, huw]; exact (reduceModPRel_exact_at_int p S₂ A₂ n).ge ⟨w, rfl⟩
  · have hby_ker : (p : ℤ) • bocksteinRel p S₁ A₁ n y = 0 := (reduceModPRel_exact_at_bockstein p S₁ A₁ n).ge ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hbij_n1.2 (bocksteinRel p S₁ A₁ n y)
    have hz_ker : (p : ℤ) • z = 0 := hbij_n1.1 (by rw [map_zsmul, hz, hby_ker, map_zero])
    obtain ⟨x₁, hx₁⟩ := (reduceModPRel_exact_at_bockstein p S₂ A₂ n ▸ hz_ker : z ∈ LinearMap.range (bocksteinRel p S₂ A₂ n))
    have hdiff : bocksteinRel p S₁ A₁ n (y - modPRelCohomologyMap p f hf n x₁) = 0 := by
      rw [map_sub, ← bocksteinRel_natural, hx₁, hz, sub_self]
    obtain ⟨u, hu⟩ := (reduceModPRel_exact_at_modP p S₁ A₁ n ▸ hdiff :
      y - modPRelCohomologyMap p f hf n x₁ ∈ LinearMap.range (reduceModPRel p S₁ A₁ n))
    obtain ⟨v, rfl⟩ := hbij_n.2 u
    refine ⟨x₁ + reduceModPRel p S₂ A₂ n v, ?_⟩
    rw [map_add, ← reduceModPRel_natural, hu, add_sub_cancel]

/-- **Bockstein Five Lemma (absolute):** if `f : S₁ ⟶ S₂` induces bijections on `H^n(-; ℤ)` and
`H^{n+1}(-; ℤ)`, then it induces a bijection on `H^n(-; 𝔽_p)`. -/
theorem modPCohomologyMap_bijective_of_int {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ)
    (hbij_n : Function.Bijective (intCohomologyMap f n))
    (hbij_n1 : Function.Bijective (intCohomologyMap f (n + 1))) :
    Function.Bijective (modPCohomologyMap p f n) := by
  have hrel_n : Function.Bijective (intRelCohomologyMap f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) n) := by
    have hcomm : ∀ x, intRelCohomologyBotEquiv S₁ n (intRelCohomologyMap f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) n x) =
        intCohomologyMap f n (intRelCohomologyBotEquiv S₂ n x) := fun x => Quotient.inductionOn' x fun _ => rfl
    exact ⟨fun x y h => (intRelCohomologyBotEquiv S₂ n).injective (hbij_n.1 (by rw [← hcomm, ← hcomm, h])),
      fun y => by obtain ⟨x, hx⟩ := hbij_n.2 (intRelCohomologyBotEquiv S₁ n y)
                  exact ⟨(intRelCohomologyBotEquiv S₂ n).symm x, (intRelCohomologyBotEquiv S₁ n).injective (by rw [hcomm, LinearEquiv.apply_symm_apply, hx])⟩⟩
  have hrel_n1 : Function.Bijective (intRelCohomologyMap f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) (n + 1)) := by
    have hcomm : ∀ x, intRelCohomologyBotEquiv S₁ (n + 1) (intRelCohomologyMap f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) (n + 1) x) =
        intCohomologyMap f (n + 1) (intRelCohomologyBotEquiv S₂ (n + 1) x) := fun x => Quotient.inductionOn' x fun _ => rfl
    exact ⟨fun x y h => (intRelCohomologyBotEquiv S₂ (n + 1)).injective (hbij_n1.1 (by rw [← hcomm, ← hcomm, h])),
      fun y => by obtain ⟨x, hx⟩ := hbij_n1.2 (intRelCohomologyBotEquiv S₁ (n + 1) y)
                  exact ⟨(intRelCohomologyBotEquiv S₂ (n + 1)).symm x, (intRelCohomologyBotEquiv S₁ (n + 1)).injective (by rw [hcomm, LinearEquiv.apply_symm_apply, hx])⟩⟩
  have hbij := modPRelCohomologyMap_bijective_of_int p f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) n hrel_n hrel_n1
  have hcomm : ∀ x, modPRelCohomologyBotEquiv p S₁ n (modPRelCohomologyMap p f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) n x) =
      modPCohomologyMap p f n (modPRelCohomologyBotEquiv p S₂ n x) := fun x => Quotient.inductionOn' x fun _ => rfl
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h' : (modPRelCohomologyBotEquiv p S₂ n).symm x = (modPRelCohomologyBotEquiv p S₂ n).symm y :=
      hbij.1 ((modPRelCohomologyBotEquiv p S₁ n).injective
        (by rw [hcomm, hcomm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]))
    exact (modPRelCohomologyBotEquiv p S₂ n).symm.injective h'
  · obtain ⟨u, hu⟩ := hbij.2 ((modPRelCohomologyBotEquiv p S₁ n).symm y)
    exact ⟨modPRelCohomologyBotEquiv p S₂ n u, by rw [← hcomm, hu, LinearEquiv.apply_symm_apply]⟩

/-- Vanishing transfer (relative): if `H^n(S, A; ℤ) = 0` and `× p` is injective on `H^{n+1}(S, A; ℤ)`,
then `H^n(S, A; 𝔽_p) = 0`. -/
theorem modPRelCohomology_subsingleton_of_int (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    (h0 : Subsingleton (IntRelCohomology S A n))
    (htf : ∀ y : IntRelCohomology S A (n + 1), (p : ℤ) • y = 0 → y = 0) :
    Subsingleton (ModPRelCohomology p S A n) := ⟨fun a b => by
  have hz : ∀ x : ModPRelCohomology p S A n, x = 0 := fun x => by
    have hbx : bocksteinRel p S A n x = 0 := htf _ ((reduceModPRel_exact_at_bockstein p S A n).ge ⟨x, rfl⟩)
    obtain ⟨u, hu⟩ := (reduceModPRel_exact_at_modP p S A n ▸ hbx : x ∈ LinearMap.range (reduceModPRel p S A n))
    rw [← hu, h0.elim u 0, map_zero]
  rw [hz a, hz b]⟩

/-- Vanishing transfer (absolute). -/
theorem modPCohomology_subsingleton_of_int (S : SSet.{0}) (n : ℕ)
    (h0 : Subsingleton (IntCohomology S n))
    (htf : ∀ y : IntCohomology S (n + 1), (p : ℤ) • y = 0 → y = 0) :
    Subsingleton (ModPCohomology p S n) :=
  (modPRelCohomologyBotEquiv p S n).toEquiv.subsingleton_congr.mp
    (modPRelCohomology_subsingleton_of_int p S ⊥ n
      ((intRelCohomologyBotEquiv S n).toEquiv.subsingleton_congr.mpr h0)
      (fun y hy => (intRelCohomologyBotEquiv S (n + 1)).injective
        (htf _ (by rw [← map_zsmul, hy, map_zero]))))

/-- `H^0(S; ℤ)` is always `ℤ`-torsion-free. -/
lemma intCohomology_zero_torsion_free (S : SSet.{0}) (m : ℤ) (hm : m ≠ 0)
    (y : IntCohomology S 0) (hy : m • y = 0) : y = 0 :=
  Quotient.inductionOn' y (fun α hα => by
    have h0 : m • α = 0 := (Submodule.Quotient.mk_eq_zero _).mp (by
      change intCohomologyMk S 0 (m • α) = 0; rw [map_zsmul]; exact hα)
    have hα0 : α = 0 := Subtype.ext (funext fun σ => (mul_eq_zero.mp (congrFun (congrArg Subtype.val h0) σ)).resolve_left hm)
    change intCohomologyMk S 0 α = 0; rw [hα0, map_zero]) hy

/-- Concrete sanity check: `reduceModP` maps the integral unit `1 ∈ H^0(Δ[0]; ℤ)` to `1 ≠ 0` in `H^0(Δ[0]; 𝔽_p)`. -/
theorem modPBockstein_sanity :
    reduceModP p (Δ[0] : SSet.{0}) 0 (intCohomologyOne (Δ[0] : SSet.{0})) = modPCohomologyOne p (Δ[0] : SSet.{0}) ∧
    reduceModP p (Δ[0] : SSet.{0}) 0 (intCohomologyOne (Δ[0] : SSet.{0})) ≠ 0 := by
  have h1 : reduceModP p (Δ[0] : SSet.{0}) 0 (intCohomologyOne (Δ[0] : SSet.{0})) = modPCohomologyOne p (Δ[0] : SSet.{0}) :=
    congrArg (modPCohomologyMk p (Δ[0] : SSet.{0}) 0) (Subtype.ext (funext fun _ => Int.cast_one))
  exact ⟨h1, h1 ▸ (modPCohomology_sanity p).1⟩

end Bockstein

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
