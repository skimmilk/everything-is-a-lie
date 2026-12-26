/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralRelativeCohomology
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralUCT
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLaneCore

/-!
# Rational Simplicial Cohomology, Flatness of `ℚ`, and Universal Coefficient Base-Change

Develops rational simplicial cohomology `RatCohomology S n` as a `ℚ`-vector space with signed
Alexander–Whitney cup product `ratCup`, together with:

1. **Equivalence with `SimpCohomology ℚ` (`ratCohomologyEquivSimp`).**
2. **Divisibility and flatness of `ℚ` (`exists_extend_intLinearMap_rat`, `mapRatTensorMod_exact`).**
3. **Unconditional Kronecker & UCT base-change (`ratKroneckerEquiv`, `intTensorRatToRat_bijective`):**
   `H^n(S; ℚ) ≃ₗ[ℚ] Hom_ℤ(H_n(S; ℤ), ℚ)` for every simplicial set `S`, and
   `ℚ ⊗_ℤ H^n(S; ℤ) ≃ₗ[ℚ] H^n(S; ℚ)` whenever `H_n(S; ℤ)` and `H_{n-1}(S; ℤ)` are finitely
   generated over `ℤ`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators TensorProduct Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. Rational Simplicial Cohomology and Cup Product -/

/-- Rational simplicial `n`-cochains on `S : SSet.{0}`. -/
abbrev RatCochain (S : SSet.{0}) (n : ℕ) : Type := (S _⦋n⦌) → ℚ

/-- Degree cast on rational cochains. -/
def ratCochainCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : RatCochain S m ≃ₗ[ℚ] RatCochain S n where
  toFun α σ := α (S.map (simplexCast h).op σ)
  invFun α σ := α (S.map (simplexCast h.symm).op σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv α := funext fun σ => by
    change α ((S.map (simplexCast h.symm).op ≫ S.map (simplexCast h).op) σ) = α σ
    rw [← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl
  right_inv α := funext fun σ => by
    change α ((S.map (simplexCast h).op ≫ S.map (simplexCast h.symm).op) σ) = α σ
    rw [← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl

/-- Signed rational simplicial coboundary `δ α (σ) = ∑ i, (-1)^i * α (δ_i σ)`. -/
def ratCoboundary (S : SSet.{0}) (n : ℕ) : RatCochain S n →ₗ[ℚ] RatCochain S (n + 1) where
  toFun α σ := ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * α (S.δ i σ)
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r α := funext fun σ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma ratCoboundary_apply (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) (σ : S _⦋n + 1⦌) :
    ratCoboundary S n α σ = ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * α (S.δ i σ) := rfl

lemma ratCoboundary_eq_simp (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) :
    ratCoboundary S n α = SimplicialEM.coboundary ℚ S n α := by
  funext σ; simp only [ratCoboundary_apply, SimplicialEM.coboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem ratCoboundary_ratCoboundary (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) :
    ratCoboundary S (n + 1) (ratCoboundary S n α) = 0 := by
  rw [ratCoboundary_eq_simp, ratCoboundary_eq_simp]; exact SimplicialEM.coboundary_coboundary ℚ S n α

def ratCochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : RatCochain S₂ n →ₗ[ℚ] RatCochain S₁ n where
  toFun α σ := α (f.app (op ⦋n⦌) σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma ratCochainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : RatCochain S₂ n) :
    ratCochainMap f (n + 1) (ratCoboundary S₂ n α) = ratCoboundary S₁ n (ratCochainMap f n α) := by
  rw [ratCoboundary_eq_simp, ratCoboundary_eq_simp]
  exact SimplicialEM.cochainMap_coboundary ℚ f n α

def ratCocycles (S : SSet.{0}) (n : ℕ) : Submodule ℚ (RatCochain S n) := LinearMap.ker (ratCoboundary S n)

def ratCoboundaries (S : SSet.{0}) (n : ℕ) : Submodule ℚ (ratCocycles S n) :=
  match n with
  | 0 => ⊥
  | k + 1 => LinearMap.range ((ratCoboundary S k).codRestrict (ratCocycles S (k + 1)) (ratCoboundary_ratCoboundary S k))

/-- Rational simplicial cohomology `H^n(S; ℚ)` as a `ℚ`-vector space. -/
def RatCohomology (S : SSet.{0}) (n : ℕ) : Type := ratCocycles S n ⧸ ratCoboundaries S n
instance (S : SSet.{0}) (n : ℕ) : AddCommGroup (RatCohomology S n) := Submodule.Quotient.addCommGroup _
instance (S : SSet.{0}) (n : ℕ) : Module ℚ (RatCohomology S n) := Submodule.Quotient.module _

abbrev RatTopCohomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type := RatCohomology (topSSet X) n

def ratCohomologyMk (S : SSet.{0}) (n : ℕ) : ratCocycles S n →ₗ[ℚ] RatCohomology S n := (ratCoboundaries S n).mkQ

def ratCohomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : RatCohomology S m ≃ₗ[ℚ] RatCohomology S n := by
  subst h; exact LinearEquiv.refl ℚ _

def ratCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : RatCohomology S₂ n →ₗ[ℚ] RatCohomology S₁ n :=
  Submodule.mapQ _ _ ((ratCochainMap f n).restrict fun α hα => by
      change ratCoboundary S₁ n (ratCochainMap f n α) = 0
      rw [← ratCochainMap_coboundary, show ratCoboundary S₂ n α = 0 from hα, map_zero])
    (by cases n with
      | zero => simp [ratCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨ratCochainMap f k β, Subtype.ext (ratCochainMap_coboundary f k β).symm⟩)

def ratTopCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    RatTopCohomology Y n →ₗ[ℚ] RatTopCohomology X n := ratCohomologyMap (topSSetMap f) n

lemma ratCohomologyMap_id (S : SSet.{0}) (n : ℕ) : ratCohomologyMap (𝟙 S) n = LinearMap.id :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

lemma ratCohomologyMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) :
    ratCohomologyMap (f ≫ g) n = (ratCohomologyMap f n).comp (ratCohomologyMap g n) :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

/-- Additive equivalence `RatCohomology S n ≃+ SimpCohomology ℚ S n`. -/
def ratCohomologyEquivSimp (S : SSet.{0}) (n : ℕ) : RatCohomology S n ≃+ SimpCohomology ℚ S n := by
  let toSimp : ratCocycles S n →+ Cocycles ℚ S n :=
    { toFun := fun α => ⟨α.1, by change SimplicialEM.coboundary ℚ S n α.1 = 0; rw [← ratCoboundary_eq_simp]; exact α.2⟩
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fromSimp : Cocycles ℚ S n →+ ratCocycles S n :=
    { toFun := fun α => ⟨α.1, by change ratCoboundary S n α.1 = 0; rw [ratCoboundary_eq_simp]; exact α.2⟩
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fwd : RatCohomology S n →+ SimpCohomology ℚ S n :=
    QuotientAddGroup.lift (ratCoboundaries S n).toAddSubgroup ((simpCohomologyMk ℚ S n).comp toSimp) (by
      intro α hα; change simpCohomologyMk ℚ S n (toSimp α) = 0
      cases n with
      | zero => have h0 : α = 0 := hα; rw [h0, map_zero, map_zero]
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨β, Subtype.ext (by
          change SimplicialEM.coboundary ℚ S k β = α.1
          rw [← ratCoboundary_eq_simp]; exact congrArg Subtype.val hβ)⟩)
  let bwd : SimpCohomology ℚ S n →+ RatCohomology S n :=
    QuotientAddGroup.lift (Coboundaries ℚ S n) ((ratCohomologyMk S n).toAddMonoidHom.comp fromSimp) (by
      intro α hα; change ratCohomologyMk S n (fromSimp α) = 0
      cases n with
      | zero => have h0 : α = 0 := hα; rw [h0, map_zero, map_zero]
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (by
          change ratCoboundary S k β = α.1
          rw [ratCoboundary_eq_simp]; exact congrArg Subtype.val hβ)⟩)
  exact
    { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
      left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
      right_inv := fun x => Quotient.inductionOn' x fun _ => rfl }

/-- Rational unit `1 ∈ H^0(S; ℚ)`. -/
def ratCochainOne (S : SSet.{0}) : RatCochain S 0 := fun _ => 1

lemma ratCoboundary_one (S : SSet.{0}) : ratCoboundary S 0 (ratCochainOne S) = 0 := by
  funext σ; simp [ratCoboundary_apply, ratCochainOne, Fin.sum_univ_two]

def ratCohomologyOne (S : SSet.{0}) : RatCohomology S 0 :=
  ratCohomologyMk S 0 ⟨ratCochainOne S, ratCoboundary_one S⟩

/-- Signed Alexander–Whitney cup product on rational cochains. -/
def ratCochainCup (S : SSet.{0}) {p q : ℕ} : RatCochain S p →ₗ[ℚ] RatCochain S q →ₗ[ℚ] RatCochain S (p + q) :=
  LinearMap.mk₂ ℚ (fun α β σ => α (S.map (frontFace p q).op σ) * β (S.map (backFace p q).op σ))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma ratCoboundary_ratCochainCup (S : SSet.{0}) {p q : ℕ} (α : RatCochain S p) (β : RatCochain S q) :
    ratCoboundary S (p + q) (ratCochainCup S α β) =
      ratCochainCast S (Nat.add_right_comm p 1 q) (ratCochainCup S (ratCoboundary S p α) β) +
      (-1 : ℚ) ^ p • ratCochainCup S α (ratCoboundary S q β) := by
  funext σ
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (τ : S _⦋l⦌),
      S.map u.op (S.map v.op τ) = S.map (u ≫ v).op τ := fun u v τ => by rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {m : ℕ} (i : Fin (m + 2)) (τ : S _⦋m + 1⦌), S.δ i τ = S.map (SimplexCategory.δ i).op τ := fun _ _ => rfl
  change (∑ i : Fin (p + q + 2), (-1 : ℚ) ^ i.val *
      (α (S.map (frontFace p q).op (S.δ i σ)) * β (S.map (backFace p q).op (S.δ i σ)))) =
    (∑ i : Fin (p + 2), (-1 : ℚ) ^ i.val *
      α (S.δ i (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)))) *
      β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) +
    (-1 : ℚ) ^ p * (α (S.map (frontFace p (q + 1)).op σ) *
      ∑ j : Fin (q + 2), (-1 : ℚ) ^ j.val * β (S.δ j (S.map (backFace p (q + 1)).op σ)))
  simp only [Finset.sum_mul, Finset.mul_sum]
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  have hS1 : (∑ i : Fin (p + 1), (-1 : ℚ) ^ ((e (Fin.castAdd (q + 1) i) : Fin (p + q + 2)) : ℕ) *
      (α (S.map (frontFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)) *
       β (S.map (backFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)))) =
      ∑ i : Fin (p + 1), (-1 : ℚ) ^ (i.castSucc : ℕ) *
        α (S.δ i.castSucc (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ))) *
        β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) :=
    Finset.sum_congr rfl fun i _ => by
      have he : e (Fin.castAdd (q + 1) i) = ⟨i.1, by omega⟩ := Fin.ext rfl
      rw [he, hδ, hδ, hmap, hmap, hmap, hmap, hmap, Category.assoc, frontFace_comp_δ_le p q i,
        backFace_comp_δ_le p q i, Fin.val_castSucc, mul_assoc]
  have hS2 : (∑ j : Fin (q + 1), (-1 : ℚ) ^ ((e (Fin.natAdd (p + 1) j) : Fin (p + q + 2)) : ℕ) *
      (α (S.map (frontFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)) *
       β (S.map (backFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)))) =
      ∑ j : Fin (q + 1), (-1 : ℚ) ^ p *
        (α (S.map (frontFace p (q + 1)).op σ) *
          ((-1 : ℚ) ^ (j.succ : ℕ) * β (S.δ j.succ (S.map (backFace p (q + 1)).op σ)))) :=
    Finset.sum_congr rfl fun j _ => by
      have he : e (Fin.natAdd (p + 1) j) = ⟨p + 1 + j.1, by omega⟩ := Fin.ext rfl
      rw [he, hδ, hδ, hmap, hmap, hmap, frontFace_comp_δ_gt p q j, backFace_comp_δ_gt p q j]
      simp only [Fin.val_succ]; rw [show p + 1 + j.1 = p + (j.1 + 1) by omega, pow_add]; ring
  have hmidF : S.δ (Fin.last (p + 1)) (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) =
      S.map (frontFace p (q + 1)).op σ := by rw [hδ, hmap, hmap, Category.assoc, δ_last_comp_frontFace]
  have hmidB : S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ) =
      S.δ (0 : Fin (q + 2)) (S.map (backFace p (q + 1)).op σ) := by rw [hδ, hmap, hmap, backFace_eq_δ_zero_comp_backFace]
  rw [hS1, hS2, hmidF, hmidB, Fin.val_last, Fin.val_zero, pow_zero, one_mul, pow_succ]; ring

private lemma ratCup_cocycles_mem (S : SSet.{0}) {p q : ℕ} (α : ratCocycles S p) (β : ratCocycles S q) :
    ratCochainCup S α.1 β.1 ∈ ratCocycles S (p + q) := by
  change ratCoboundary S (p + q) (ratCochainCup S α.1 β.1) = 0
  rw [ratCoboundary_ratCochainCup, show ratCoboundary S p α.1 = 0 from α.2, show ratCoboundary S q β.1 = 0 from β.2]
  funext σ; simp [ratCochainCup, ratCochainCast]

private def ratCupRight (S : SSet.{0}) {p q : ℕ} (α : ratCocycles S p) : RatCohomology S q →ₗ[ℚ] RatCohomology S (p + q) :=
  Submodule.liftQ (ratCoboundaries S q)
    { toFun := fun β => ratCohomologyMk S (p + q) ⟨ratCochainCup S α.1 β.1, ratCup_cocycles_mem S α β⟩
      map_add' := fun _ _ => congrArg (ratCohomologyMk S (p + q)) (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => congrArg (ratCohomologyMk S (p + q)) (Subtype.ext (map_smul _ _ _)) }
    (by cases q with
      | zero => simp [ratCoboundaries]
      | succ q' =>
        rintro _ ⟨η, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(-1 : ℚ) ^ p • ratCochainCup S α.1 η, Subtype.ext ?_⟩
        change ratCoboundary S (p + q') ((-1 : ℚ) ^ p • ratCochainCup S α.1 η) = ratCochainCup S α.1 (ratCoboundary S q' η)
        rw [map_smul, ratCoboundary_ratCochainCup, show ratCoboundary S p α.1 = 0 from α.2]
        funext σ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ratCochainCup, ratCochainCast,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, Pi.zero_apply, zero_mul, zero_add]
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num)

/-- Rational cohomology cup product `H^p(S; ℚ) →ₗ H^q(S; ℚ) →ₗ H^{p+q}(S; ℚ)`. -/
def ratCup (S : SSet.{0}) {p q : ℕ} : RatCohomology S p →ₗ[ℚ] RatCohomology S q →ₗ[ℚ] RatCohomology S (p + q) :=
  Submodule.liftQ (ratCoboundaries S p)
    { toFun := ratCupRight S
      map_add' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ =>
        congrArg (ratCohomologyMk S (p + q)) (Subtype.ext (by simp [map_add]))
      map_smul' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ =>
        congrArg (ratCohomologyMk S (p + q)) (Subtype.ext (by simp [map_smul])) }
    (by cases p with
      | zero => simp [ratCoboundaries]
      | succ p' =>
        rintro _ ⟨ξ, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun y => Quotient.inductionOn' y fun β => ?_
        have hEq : (p' + 1) + q = (p' + q) + 1 := Nat.add_right_comm p' 1 q
        apply (ratCohomologyCast S hEq).injective
        change ratCohomologyCast S hEq (ratCohomologyMk S (p' + 1 + q) ⟨ratCochainCup S (ratCoboundary S p' ξ) β.1, _⟩) = ratCohomologyCast S hEq 0
        rw [map_zero]
        have hmk : ∀ {a b : ℕ} (h : a = b) (u : ratCocycles S a) (v : ratCocycles S b),
            ratCochainCast S h u.1 = v.1 → ratCohomologyCast S h (ratCohomologyMk S a u) = ratCohomologyMk S b v := by
          rintro _ _ rfl _ _ huv; exact congrArg (ratCohomologyMk S _) (Subtype.ext (by
            simpa [ratCochainCast, simplexCast_refl, op_id, S.map_id] using huv))
        have hleib := ratCoboundary_ratCochainCup S ξ β.1
        rw [show ratCoboundary S q β.1 = 0 from β.2, map_zero, smul_zero, add_zero] at hleib
        rw [hmk hEq _ ⟨ratCoboundary S (p' + q) (ratCochainCup S ξ β.1), ratCoboundary_ratCoboundary S _ _⟩ hleib.symm]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨ratCochainCup S ξ β.1, rfl⟩)

lemma ratCup_mk (S : SSet.{0}) {p q : ℕ} (α : ratCocycles S p) (β : ratCocycles S q) :
    ratCup S (ratCohomologyMk S p α) (ratCohomologyMk S q β) =
      ratCohomologyMk S (p + q) ⟨ratCochainCup S α.1 β.1, ratCup_cocycles_mem S α β⟩ := rfl

lemma ratCohomologyMap_cup {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {p q : ℕ} (x : RatCohomology S₂ p) (y : RatCohomology S₂ q) :
    ratCohomologyMap f (p + q) (ratCup S₂ x y) = ratCup S₁ (ratCohomologyMap f p x) (ratCohomologyMap f q y) :=
  Quotient.inductionOn₂' x y fun α β => congrArg (ratCohomologyMk S₁ (p + q)) (Subtype.ext (funext fun σ =>
    congrArg₂ (· * ·) (congrArg α.1 (ConcreteCategory.congr_hom (f.naturality (frontFace p q).op) σ).symm)
      (congrArg β.1 (ConcreteCategory.congr_hom (f.naturality (backFace p q).op) σ).symm)))

/-! ### 2. Divisibility of `ℚ` and Flatness of `ℚ ⊗_ℤ -` -/

/-- Functorial `ℚ`-linear map `ℚ ⊗_ℤ A →ₗ[ℚ] ℚ ⊗_ℤ B`. -/
def mapRatTensorMod {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (g : A →ₗ[ℤ] B) : TensorProduct ℤ ℚ A →ₗ[ℚ] TensorProduct ℤ ℚ B :=
  LinearMap.baseChange ℚ g

/-- `ℚ`-linear functional `ℚ ⊗_ℤ A →ₗ[ℚ] ℚ` induced by `φ : A →ₗ[ℤ] ℚ`. -/
def evalRatTensor {A : Type*} [AddCommGroup A] [Module ℤ A] (φ : A →ₗ[ℤ] ℚ) :
    TensorProduct ℤ ℚ A →ₗ[ℚ] ℚ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q =>
        { toFun := fun a => q * φ a
          map_add' := fun _ _ => by rw [map_add, mul_add]
          map_smul' := fun _ _ => by simp only [RingHom.id_apply, map_smul, zsmul_eq_mul]; ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => add_mul _ _ _
      map_smul' := fun c q => LinearMap.ext fun a => by change (c * q) * φ a = c * (q * φ a); ring }

/-- Divisibility of `ℚ`: every `ℤ`-linear map `K →ₗ[ℤ] ℚ` from a submodule `K ≤ C` extends to `C`. -/
theorem exists_extend_intLinearMap_rat {C : Type*} [AddCommGroup C] [mC : Module ℤ C]
    (K : Submodule ℤ C) (φ : K →ₗ[ℤ] ℚ) : ∃ ψ : C →ₗ[ℤ] ℚ, ∀ k : K, ψ k.1 = φ k := by
  obtain rfl : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  let F := C →₀ ℤ; let π : F →ₗ[ℤ] C := Finsupp.linearCombination ℤ (id : C → C)
  have hπ_single : ∀ c : C, π (Finsupp.single c (1 : ℤ)) = c := fun c => by
    change Finsupp.linearCombination ℤ (id : C → C) (Finsupp.single c (1 : ℤ)) = c; rw [Finsupp.linearCombination_single, one_zsmul]; rfl
  let K' : Submodule ℤ F := K.comap π
  let φ' : K' →ₗ[ℤ] ℚ :=
    { toFun := fun x => φ ⟨π x.1, x.2⟩
      map_add' := fun x y => by rw [← map_add]; exact congrArg φ (Subtype.ext (map_add π x.1 y.1))
      map_smul' := fun m x => by rw [← map_zsmul]; exact congrArg φ (Subtype.ext (map_zsmul π m x.1)) }
  let e : F →ₗ[ℤ] (C →₀ ℚ) := Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap
  have he_inj : Function.Injective e := fun _ _ h => Finsupp.ext fun c => Int.cast_injective (α := ℚ) (DFunLike.congr_fun h c)
  let W : Submodule ℚ (C →₀ ℚ) := Submodule.span ℚ (Set.range fun x : K' => e x.1)
  have hadd_eq : ∀ {N₁ N₂ : ℕ} {x₁ x₂ : K'} {u v : C →₀ ℚ}, (N₁ : ℚ) • u = e x₁.1 → (N₂ : ℚ) • v = e x₂.1 →
      ((N₁ * N₂ : ℕ) : ℚ) • (u + v) = e ((N₂ : ℤ) • x₁ + (N₁ : ℤ) • x₂).1 := by
    intro N₁ N₂ x₁ x₂ u v h1 h2; ext i; have a1 := DFunLike.congr_fun h1 i; have a2 := DFunLike.congr_fun h2 i
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Submodule.coe_add, Submodule.coe_smul_of_tower,
      map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N₂ : ℚ) * a1 + (N₁ : ℚ) * a2
  have hsmul_eq : ∀ {N : ℕ} {x : K'} {q : ℚ} {u : C →₀ ℚ}, (N : ℚ) • u = e x.1 →
      ((N * q.den : ℕ) : ℚ) • (q • u) = e (q.num • x).1 := by
    intro N x q u h1; ext i; have a1 := DFunLike.congr_fun h1 i
    simp only [Finsupp.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, map_zsmul, zsmul_eq_mul, Nat.cast_mul] at a1 ⊢
    calc (N : ℚ) * (q.den : ℚ) * (q * u i) = (q * (q.den : ℚ)) * ((N : ℚ) * u i) := by ring
      _ = (q.num : ℚ) * e x.1 i := by rw [Rat.mul_den_eq_num, a1]
  have hclear : ∀ w : W, ∃ (N : ℕ) (_ : 0 < N) (x : K'), (N : ℚ) • w.1 = e x.1 := fun ⟨w, hw⟩ =>
    Submodule.span_induction (by rintro _ ⟨x, rfl⟩; exact ⟨1, one_pos, x, by simp⟩) ⟨1, one_pos, 0, by simp⟩
      (by rintro _ _ _ _ ⟨N₁, h₁, x₁, hx₁⟩ ⟨N₂, h₂, x₂, hx₂⟩; exact ⟨N₁ * N₂, Nat.mul_pos h₁ h₂, _, hadd_eq hx₁ hx₂⟩)
      (by rintro q _ _ ⟨N, hN, x, hx⟩; exact ⟨N * q.den, Nat.mul_pos hN q.pos, _, hsmul_eq hx⟩) hw
  have hwd : ∀ (N₁ N₂ : ℕ) (_ : 0 < N₁) (_ : 0 < N₂) (x₁ x₂ : K') (w : C →₀ ℚ),
      (N₁ : ℚ) • w = e x₁.1 → (N₂ : ℚ) • w = e x₂.1 → (N₁ : ℚ)⁻¹ * φ' x₁ = (N₂ : ℚ)⁻¹ * φ' x₂ := fun N₁ N₂ h₁ h₂ x₁ x₂ w hw₁ hw₂ => by
    have hx : (N₂ : ℤ) • x₁ = (N₁ : ℤ) • x₂ := Subtype.ext (he_inj (Finsupp.ext fun i => by
      have a1 := DFunLike.congr_fun hw₁ i; have a2 := DFunLike.congr_fun hw₂ i
      simp only [Finsupp.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, map_zsmul, zsmul_eq_mul, Int.cast_natCast] at a1 a2 ⊢
      linear_combination -(N₂ : ℚ) * a1 + (N₁ : ℚ) * a2))
    have hφ := congrArg φ' hx; simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast] at hφ
    field_simp [Nat.cast_ne_zero.mpr h₁.ne', Nat.cast_ne_zero.mpr h₂.ne']; linarith
  let φW : W →ₗ[ℚ] ℚ :=
    { toFun := fun w => ((hclear w).choose : ℚ)⁻¹ * φ' (hclear w).choose_spec.choose_spec.choose
      map_add' := fun w₁ w₂ => by
        obtain ⟨N₁, hN₁, x₁, hx₁⟩ := hclear w₁; obtain ⟨N₂, hN₂, x₂, hx₂⟩ := hclear w₂
        rw [hwd _ N₁ (hclear w₁).choose_spec.choose hN₁ _ x₁ w₁.1 (hclear w₁).choose_spec.choose_spec.choose_spec hx₁,
          hwd _ N₂ (hclear w₂).choose_spec.choose hN₂ _ x₂ w₂.1 (hclear w₂).choose_spec.choose_spec.choose_spec hx₂,
          hwd _ (N₁ * N₂) (hclear (w₁ + w₂)).choose_spec.choose (Nat.mul_pos hN₁ hN₂) _ _ _
            (hclear (w₁ + w₂)).choose_spec.choose_spec.choose_spec (hadd_eq hx₁ hx₂), map_add, map_zsmul, map_zsmul]
        simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr hN₁.ne', Nat.cast_ne_zero.mpr hN₂.ne']
      map_smul' := fun q w => by
        obtain ⟨N, hN, x, hx⟩ := hclear w
        rw [hwd _ N (hclear w).choose_spec.choose hN _ x w.1 (hclear w).choose_spec.choose_spec.choose_spec hx,
          hwd _ (N * q.den) (hclear (q • w)).choose_spec.choose (Nat.mul_pos hN q.pos) _ _ _
            (hclear (q • w)).choose_spec.choose_spec.choose_spec (hsmul_eq hx), map_zsmul]
        simp only [RingHom.id_apply, zsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
        have hq := Rat.mul_den_eq_num q
        field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr q.pos.ne']; linear_combination -φ' x * hq }
  obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
  let ψ' : F →ₗ[ℤ] ℚ := ((φW.comp (W.projectionOnto W' hcomp)).restrictScalars ℤ).comp e
  have hψ'_ext : ∀ x : K', ψ' x.1 = φ' x := fun x => by
    let wx : W := ⟨e x.1, Submodule.subset_span ⟨x, rfl⟩⟩
    change φW (W.projectionOnto W' hcomp (e x.1)) = φ' x; rw [Submodule.projectionOnto_apply_left hcomp wx]
    exact (hwd _ 1 (hclear wx).choose_spec.choose one_pos _ x wx.1 (hclear wx).choose_spec.choose_spec.choose_spec (by simp [wx])).trans (by simp)
  have hψ'_ker : ∀ u : F, π u = 0 → ψ' u = 0 := fun u hu => by
    have huK : u ∈ K' := by show π u ∈ K; rw [hu]; exact K.zero_mem
    rw [hψ'_ext ⟨u, huK⟩]; change φ ⟨π u, huK⟩ = 0; rw [show (⟨π u, huK⟩ : K) = 0 from Subtype.ext hu, map_zero]
  refine ⟨{ toFun := fun c => ψ' (Finsupp.single c 1)
            map_add' := fun _ _ => sub_eq_zero.mp <| by rw [← map_add, ← map_sub]; exact hψ'_ker _ (by rw [map_sub, map_add, hπ_single, hπ_single, hπ_single, sub_self])
            map_smul' := fun _ _ => sub_eq_zero.mp <| by rw [RingHom.id_apply, ← map_zsmul, ← map_sub]; exact hψ'_ker _ (by rw [map_sub, map_zsmul, hπ_single, hπ_single, sub_self]) }, fun k => ?_⟩
  exact (hψ'_ext ⟨Finsupp.single k.1 1, by show π (Finsupp.single k.1 1) ∈ K; rw [hπ_single]; exact k.2⟩).trans (congrArg φ (Subtype.ext (hπ_single k.1)))

/-- Flatness of `ℚ` over `ℤ`: tensoring an exact sequence `A → B → C` with `ℚ` stays exact. -/
theorem mapRatTensorMod_exact {A B C : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [AddCommGroup C] [mC : Module ℤ C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hex : LinearMap.ker g = LinearMap.range f) :
    LinearMap.ker (mapRatTensorMod g) = LinearMap.range (mapRatTensorMod f) := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  refine le_antisymm (fun x hx => ?_) ?_
  · let R := LinearMap.range (mapRatTensorMod f)
    by_contra hxR
    have hq0 : R.mkQ x ≠ 0 := fun h => hxR ((Submodule.Quotient.mk_eq_zero R).mp h)
    let S : Submodule ℚ (TensorProduct ℤ ℚ B ⧸ R) := Submodule.span ℚ {R.mkQ x}
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    let ψS : S →ₗ[ℚ] ℚ :=
      { toFun := fun s => (Submodule.mem_span_singleton.mp s.2).choose
        map_add' := fun s₁ s₂ => sub_eq_zero.mp <| (smul_eq_zero.mp (by
          rw [sub_smul, add_smul, (Submodule.mem_span_singleton.mp s₁.2).choose_spec,
            (Submodule.mem_span_singleton.mp s₂.2).choose_spec, (Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose_spec]; exact sub_self _)).resolve_right hq0
        map_smul' := fun c s => sub_eq_zero.mp <| (smul_eq_zero.mp (by
          rw [RingHom.id_apply, smul_eq_mul, sub_smul, mul_smul, (Submodule.mem_span_singleton.mp s.2).choose_spec,
            (Submodule.mem_span_singleton.mp (c • s).2).choose_spec]; exact sub_self _)).resolve_right hq0 }
    let ψ : TensorProduct ℤ ℚ B →ₗ[ℚ] ℚ := (ψS.comp (S.projectionOnto T hST)).comp R.mkQ
    have hxS : R.mkQ x ∈ S := Submodule.subset_span (Set.mem_singleton _)
    have hψx : ψ x = 1 := by
      change ψS (S.projectionOnto T hST (R.mkQ x)) = 1
      rw [Submodule.projectionOnto_apply_left hST ⟨R.mkQ x, hxS⟩]
      exact sub_eq_zero.mp <| (smul_eq_zero.mp (by
        change ((Submodule.mem_span_singleton.mp hxS).choose - 1) • R.mkQ x = 0
        rw [sub_smul, one_smul, (Submodule.mem_span_singleton.mp hxS).choose_spec, sub_self])).resolve_right hq0
    let φB : B →ₗ[ℤ] ℚ :=
      { toFun := fun b => ψ (1 ⊗ₜ[ℤ] b), map_add' := fun _ _ => by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun m b => by
          change ψ ((1 : ℚ) ⊗ₜ[ℤ] (m • b)) = m • ψ ((1 : ℚ) ⊗ₜ[ℤ] b)
          have htmul : ((1 : ℚ) ⊗ₜ[ℤ] (m • b) : TensorProduct ℤ ℚ B) = (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] b) := by
            calc ((1 : ℚ) ⊗ₜ[ℤ] (m • b) : TensorProduct ℤ ℚ B) = m • ((1 : ℚ) ⊗ₜ[ℤ] b) := (TensorProduct.mk ℤ ℚ B (1 : ℚ)).map_smul m b
              _ = (m • (1 : ℚ)) ⊗ₜ[ℤ] b := TensorProduct.smul_tmul' m (1 : ℚ) b
              _ = ((m : ℚ) * 1) ⊗ₜ[ℤ] b := by rw [zsmul_eq_mul]
              _ = (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] b) := (TensorProduct.smul_tmul' (m : ℚ) (1 : ℚ) b).symm
          rw [htmul, map_smul, smul_eq_mul, zsmul_eq_mul] }
    have hφB_ker : ∀ b ∈ LinearMap.ker g, φB b = 0 := fun b hb => by
      rw [hex] at hb; rcases hb with ⟨a, rfl⟩
      change ψS (S.projectionOnto T hST (R.mkQ (mapRatTensorMod f (1 ⊗ₜ[ℤ] a)))) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr ⟨1 ⊗ₜ[ℤ] a, rfl⟩, map_zero, map_zero]
    let φImg : LinearMap.range g →ₗ[ℤ] ℚ :=
      { toFun := fun y => φB y.2.choose
        map_add' := fun y₁ y₂ => sub_eq_zero.mp <| by
          rw [← map_add, ← map_sub]; exact hφB_ker _ (by rw [LinearMap.mem_ker, map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec, (y₁ + y₂).2.choose_spec]; exact sub_self _)
        map_smul' := fun m y => sub_eq_zero.mp <| by
          rw [RingHom.id_apply, ← map_zsmul, ← map_sub]; exact hφB_ker _ (by rw [LinearMap.mem_ker, map_sub, map_zsmul, y.2.choose_spec, (m • y).2.choose_spec]; exact sub_self _) }
    obtain ⟨φC, hφC⟩ := exists_extend_intLinearMap_rat (LinearMap.range g) φImg
    have hφC_g : φC.comp g = φB := LinearMap.ext fun b => by
      have h1 : φC (g b) = φImg ⟨g b, ⟨b, rfl⟩⟩ := hφC ⟨g b, ⟨b, rfl⟩⟩
      change φC (g b) = φB b; rw [h1]; change φB _ = φB b
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hφB_ker _ (by rw [LinearMap.mem_ker, map_sub, (show ∃ b', g b' = g b from ⟨b, rfl⟩).choose_spec, sub_self]))
    have hψ_eq : ψ = (evalRatTensor φC).comp (mapRatTensorMod g) := LinearMap.ext fun y => TensorProduct.induction_on y (by simp)
      (fun q b => by
        change ψ (q ⊗ₜ[ℤ] b) = q * φC (g b)
        rw [show q ⊗ₜ[ℤ] b = q • ((1 : ℚ) ⊗ₜ[ℤ] b) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, smul_eq_mul, ← LinearMap.comp_apply, hφC_g]; rfl)
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    exact one_ne_zero (by rw [← hψx, hψ_eq, LinearMap.comp_apply, show mapRatTensorMod g x = 0 from hx, map_zero])
  · rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]
    refine TensorProduct.induction_on y (by simp) (fun q a => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    change q ⊗ₜ[ℤ] g (f a) = 0; rw [LinearMap.mem_ker.mp (hex.symm ▸ ⟨a, rfl⟩), TensorProduct.tmul_zero]

/-! ### 3. Rational Kronecker Isomorphism and UCT Base-Change -/

/-- Chain-level rational Kronecker pairing. -/
def ratKroneckerChain (S : SSet.{0}) (n : ℕ) : RatCochain S n →ₗ[ℚ] IntChain S n →ₗ[ℤ] ℚ where
  toFun α := Finsupp.lsum ℤ fun σ =>
    { toFun := fun c : ℤ => (c : ℚ) * α σ, map_add' := fun _ _ => by push_cast; ring
      map_smul' := fun _ _ => by simp only [smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul]; ring }
  map_add' _ _ := LinearMap.ext fun z => Finsupp.induction_linear z (by simp)
    (fun _ _ h1 h2 => by simp only [map_add, LinearMap.add_apply, h1, h2]) (fun _ _ => by simp [mul_add])
  map_smul' _ _ := LinearMap.ext fun z => Finsupp.induction_linear z (by simp)
    (fun _ _ h1 h2 => by simp only [map_add, LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2])
    (fun _ _ => by simp only [Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

@[simp] lemma ratKroneckerChain_single (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) (σ : S _⦋n⦌) (c : ℤ) :
    ratKroneckerChain S n α (Finsupp.single σ c) = (c : ℚ) * α σ := by simp [ratKroneckerChain]

@[simp] lemma ratKroneckerChain_simplex (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) (σ : S _⦋n⦌) :
    ratKroneckerChain S n α (intSimplexChain S σ) = α σ := by simp [intSimplexChain]

lemma ratKroneckerChain_coboundary (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) (z : IntChain S (n + 1)) :
    ratKroneckerChain S (n + 1) (ratCoboundary S n α) z = ratKroneckerChain S n α (intBoundary S n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
    simp only [ratKroneckerChain_single, ratCoboundary_apply, intBoundary_single, map_sum,
      Finset.mul_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Cohomology-level rational Kronecker pairing `H^n(S; ℚ) →ₗ[ℚ] Hom_ℤ(H_n(S; ℤ), ℚ)`. -/
def ratKronecker (S : SSet.{0}) (n : ℕ) : RatCohomology S n →ₗ[ℚ] (IntHomology S n →ₗ[ℤ] ℚ) :=
  Submodule.liftQ (ratCoboundaries S n)
    { toFun := fun α => Submodule.liftQ (intBoundaries S n) ((ratKroneckerChain S n α.1).comp (intCycles S n).subtype)
        (by rintro _ ⟨w, rfl⟩; change ratKroneckerChain S n α.1 (intBoundary S n w) = 0
            rw [← ratKroneckerChain_coboundary, show ratCoboundary S n α.1 = 0 from α.2, map_zero, LinearMap.zero_apply])
      map_add' := fun _ _ => LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => by change ratKroneckerChain S n (_ + _) _ = _; rw [map_add]; rfl
      map_smul' := fun _ _ => LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => by change ratKroneckerChain S n (_ • _) _ = _; rw [map_smul]; rfl }
    (by cases n with
      | zero => simp [ratCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; rw [LinearMap.mem_ker]; ext z; refine Submodule.Quotient.induction_on _ z fun c => ?_
                  change ratKroneckerChain S (k + 1) (ratCoboundary S k β) c.1 = 0
                  rw [ratKroneckerChain_coboundary, show intBoundary S k c.1 = 0 from c.2, map_zero])

private lemma exists_cycles_retract_rat (S : SSet.{0}) (n : ℕ) :
    ∃ r : IntChain S n →ₗ[ℤ] intCycles S n, ∀ z : intCycles S n, r z.1 = z := by
  have hFree : Module.Free ℤ (IntChain S n ⧸ intCycles S n) := by
    cases n with
    | zero =>
      have : Subsingleton (IntChain S 0 ⧸ intCycles S 0) := ⟨fun a b =>
        Quotient.inductionOn₂' a b fun _ _ => by rw [← sub_eq_zero]; exact (Submodule.Quotient.mk_eq_zero _).mpr trivial⟩
      exact Module.Free.of_subsingleton ℤ _
    | succ k => have := submodule_free_of_finsupp_int (LinearMap.range (intBoundary S k)); exact Module.Free.of_equiv (LinearMap.quotKerEquivRange (intBoundary S k)).symm
  let b := Module.Free.chooseBasis ℤ (IntChain S n ⧸ intCycles S n)
  let s : (IntChain S n ⧸ intCycles S n) →ₗ[ℤ] IntChain S n :=
    (Finsupp.linearCombination ℤ fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b i))).comp b.repr.toLinearMap
  have hs : ∀ q, (intCycles S n).mkQ (s q) = q := fun q => by
    conv_rhs => rw [← b.linearCombination_repr q]
    change (intCycles S n).mkQ (Finsupp.linearCombination ℤ _ (b.repr q)) = Finsupp.linearCombination ℤ b (b.repr q)
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun i _ => by rw [map_zsmul, Submodule.mkQ_apply, Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b i))]
  refine ⟨{ toFun := fun m => ⟨m - s ((intCycles S n).mkQ m), (Submodule.Quotient.mk_eq_zero _).mp (by change (intCycles S n).mkQ (m - s _) = 0; rw [map_sub, hs, sub_self])⟩
            map_add' := fun _ _ => Subtype.ext (by simp [map_add]; abel)
            map_smul' := fun _ _ => Subtype.ext (by simp only [RingHom.id_apply, SetLike.val_smul, map_zsmul, smul_sub]) },
    fun x => Subtype.ext (by change x.1 - s ((intCycles S n).mkQ x.1) = x.1; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr x.2, map_zero, sub_zero])⟩

/-- **Unconditional Rational Kronecker Isomorphism:** `H^n(S; ℚ) ≃ₗ[ℚ] Hom_ℤ(H_n(S; ℤ), ℚ)`. -/
theorem ratKronecker_bijective (S : SSet.{0}) (n : ℕ) : Function.Bijective (ratKronecker S n) := by
  have heval_lin : ∀ {m} (f : IntChain S m →ₗ[ℤ] ℚ) (z : IntChain S m),
      ratKroneckerChain S m (fun σ => f (intSimplexChain S σ)) z = f z := fun f z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ c => by
      rw [ratKroneckerChain_single, show Finsupp.single σ c = c • intSimplexChain S σ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, zsmul_eq_mul]
  constructor
  · exact LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun α hα => by
      have hvan : ∀ z : intCycles S n, ratKroneckerChain S n α.1 z.1 = 0 := fun z => LinearMap.congr_fun hα (intHomologyMk S n z)
      cases n with
      | zero => refine (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => by have := hvan ⟨intSimplexChain S σ, trivial⟩; rwa [ratKroneckerChain_simplex] at this))
      | succ k =>
        have hlift : ∀ b : intBoundaries S k, ∃ w : IntChain S (k + 1), intBoundary S k w = b.1.1 := fun b => by rcases b.2 with ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
        have huniq : ∀ w₁ w₂ : IntChain S (k + 1), intBoundary S k w₁ = intBoundary S k w₂ →
            ratKroneckerChain S (k + 1) α.1 w₁ = ratKroneckerChain S (k + 1) α.1 w₂ := fun w₁ w₂ h => by
          rw [← sub_eq_zero, ← map_sub]; exact hvan ⟨w₁ - w₂, by change intBoundary S k _ = 0; rw [map_sub, h, sub_self]⟩
        let φB : intBoundaries S k →ₗ[ℤ] ℚ :=
          { toFun := fun b => ratKroneckerChain S (k + 1) α.1 (hlift b).choose
            map_add' := fun b₁ b₂ => (huniq _ ((hlift b₁).choose + (hlift b₂).choose) (by rw [(hlift (b₁ + b₂)).choose_spec, map_add, (hlift b₁).choose_spec, (hlift b₂).choose_spec]; rfl)).trans (map_add _ _ _)
            map_smul' := fun m b => (huniq _ (m • (hlift b).choose) (by rw [(hlift (m • b)).choose_spec, map_zsmul, (hlift b).choose_spec]; rfl)).trans (map_zsmul _ _ _) }
        obtain ⟨ψZ, hψZ⟩ := exists_extend_intLinearMap_rat (intBoundaries S k) φB
        obtain ⟨r, hr_id⟩ := exists_cycles_retract_rat S k
        let β : RatCochain S k := fun τ => (ψZ.comp r) (intSimplexChain S τ)
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (funext fun σ => ?_)⟩
        change ratCoboundary S k β σ = α.1 σ
        rw [← ratKroneckerChain_simplex S (k + 1) (ratCoboundary S k β) σ, ratKroneckerChain_coboundary, heval_lin (ψZ.comp r)]
        let bσ : intBoundaries S k := ⟨⟨intBoundary S k (intSimplexChain S σ), intBoundary_mem_cycles S k _⟩, ⟨intSimplexChain S σ, rfl⟩⟩
        change ψZ (r bσ.1.1) = α.1 σ
        rw [hr_id bσ.1, hψZ bσ, ← ratKroneckerChain_simplex S (k + 1) α.1 σ]; exact huniq (hlift bσ).choose (intSimplexChain S σ) (hlift bσ).choose_spec) hx)
  · intro φ
    obtain ⟨r, hr_id⟩ := exists_cycles_retract_rat S n
    let g : IntChain S n →ₗ[ℤ] ℚ := (φ.comp (intBoundaries S n).mkQ).comp r
    let α : RatCochain S n := fun σ => g (intSimplexChain S σ)
    have hα_cyc : ratCoboundary S n α = 0 := funext fun τ => by
      rw [← ratKroneckerChain_simplex S (n + 1) (ratCoboundary S n α) τ, ratKroneckerChain_coboundary, heval_lin g]
      change φ (Submodule.Quotient.mk (r (intBoundary S n (intSimplexChain S τ)))) = 0
      rw [hr_id ⟨intBoundary S n (intSimplexChain S τ), intBoundary_mem_cycles S n _⟩]
      exact (congrArg φ ((Submodule.Quotient.mk_eq_zero (intBoundaries S n)).mpr ⟨intSimplexChain S τ, rfl⟩)).trans (map_zero φ)
    refine ⟨ratCohomologyMk S n ⟨α, hα_cyc⟩, LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun c => ?_⟩
    change ratKroneckerChain S n α c.1 = φ (intHomologyMk S n c); rw [heval_lin g]; change φ (intHomologyMk S n (r c.1)) = _; rw [hr_id c]

def ratKroneckerEquiv (S : SSet.{0}) (n : ℕ) : RatCohomology S n ≃ₗ[ℚ] (IntHomology S n →ₗ[ℤ] ℚ) :=
  LinearEquiv.ofBijective (ratKronecker S n) (ratKronecker_bijective S n)

/-- Canonical `ℤ`-linear map `H^n(S; ℤ) →ₗ[ℤ] H^n(S; ℚ)`. -/
def intToRatCohomology (S : SSet.{0}) (n : ℕ) : IntCohomology S n →ₗ[ℤ] RatCohomology S n :=
  Submodule.liftQ (intCoboundaries S n)
    { toFun := fun α => ratCohomologyMk S n ⟨fun σ => (α.1 σ : ℚ), funext fun σ => by
        have h := congrFun α.2 σ
        change ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * (α.1 (S.δ i σ) : ℚ) = 0
        have hcast : (∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * (α.1 (S.δ i σ) : ℚ)) = ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α.1 (S.δ i σ) : ℤ) : ℚ) := by push_cast; rfl
        rw [hcast, show (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α.1 (S.δ i σ)) = 0 from h, Int.cast_zero]⟩
      map_add' := fun _ _ => congrArg (ratCohomologyMk S n) (Subtype.ext (funext fun _ => Int.cast_add _ _))
      map_smul' := fun r α => by
        change ratCohomologyMk S n _ = r • ratCohomologyMk S n _
        rw [show r • ratCohomologyMk S n _ = (r : ℚ) • ratCohomologyMk S n _ by rw [← Int.cast_smul_eq_zsmul ℚ], ← map_smul]
        exact congrArg (ratCohomologyMk S n) (Subtype.ext (funext fun _ => Int.cast_mul _ _)) }
    (by cases n with
      | zero => simp [intCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨fun σ => (β σ : ℚ), Subtype.ext (funext fun σ => ?_)⟩
        change ∑ i : Fin (k + 2), (-1 : ℚ) ^ i.val * (β (S.δ i σ) : ℚ) = ((∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val * β (S.δ i σ) : ℤ) : ℚ)
        push_cast; rfl)

/-- Base-change map `ℚ ⊗_ℤ H^n(S; ℤ) →ₗ[ℚ] H^n(S; ℚ)`. -/
def intTensorRatToRat (S : SSet.{0}) (n : ℕ) : TensorProduct ℤ ℚ (IntCohomology S n) →ₗ[ℚ] RatCohomology S n :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q =>
        { toFun := fun x => q • intToRatCohomology S n x, map_add' := fun _ _ => by rw [map_add, smul_add]
          map_smul' := fun m x => by
            change q • intToRatCohomology S n (m • x) = m • (q • intToRatCohomology S n x)
            rw [map_zsmul, smul_comm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => add_smul _ _ _
      map_smul' := fun c q => LinearMap.ext fun x => by
        change (c * q) • intToRatCohomology S n x = c • (q • intToRatCohomology S n x); rw [mul_smul] }

@[simp] lemma intTensorRatToRat_tmul (S : SSet.{0}) (n : ℕ) (q : ℚ) (x : IntCohomology S n) :
    intTensorRatToRat S n (q ⊗ₜ[ℤ] x) = q • intToRatCohomology S n x := rfl

lemma intTensorRatToRat_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (x : TensorProduct ℤ ℚ (IntCohomology S₂ n)) :
    ratCohomologyMap f n (intTensorRatToRat S₂ n x) = intTensorRatToRat S₁ n (mapRatTensorMod (intCohomologyMap f n) x) :=
  TensorProduct.induction_on x (by simp) (fun q α => by
    change ratCohomologyMap f n (q • intToRatCohomology S₂ n α) = q • intToRatCohomology S₁ n (intCohomologyMap f n α)
    rw [map_smul]; congr 1; exact Quotient.inductionOn' α fun _ => rfl)
    (fun _ _ h1 h2 => by simp [map_add, h1, h2])

lemma intTensorRatToRat_intCup (S : SSet.{0}) {p q : ℕ} (q₁ q₂ : ℚ) (α : IntCohomology S p) (β : IntCohomology S q) :
    intTensorRatToRat S (p + q) ((q₁ * q₂) ⊗ₜ[ℤ] intCup S α β) =
      ratCup S (intTensorRatToRat S p (q₁ ⊗ₜ[ℤ] α)) (intTensorRatToRat S q (q₂ ⊗ₜ[ℤ] β)) :=
  Quotient.inductionOn₂' α β fun a b => by
    change (q₁ * q₂) • intToRatCohomology S (p + q) (intCup S (intCohomologyMk S p a) (intCohomologyMk S q b)) =
      ratCup S (q₁ • intToRatCohomology S p (intCohomologyMk S p a)) (q₂ • intToRatCohomology S q (intCohomologyMk S q b))
    rw [intCup_mk, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm q₂ q₁]; congr 1
    exact congrArg (ratCohomologyMk S (p + q)) (Subtype.ext (funext fun _ => Int.cast_mul _ _))

lemma tmul_zsmul_rat {A : Type*} [AddCommGroup A] (m : ℤ) (q : ℚ) (a : A) :
    ((m • q) ⊗ₜ[ℤ] a : TensorProduct ℤ ℚ A) = q ⊗ₜ[ℤ] (m • a) :=
  (TensorProduct.smul_tmul' m q a).symm.trans ((TensorProduct.mk ℤ ℚ A q).map_smul m a).symm

/-- Concrete non-vacuous witness: `ratCohomologyOne (topSSet PUnit)` pairs to `1`. -/
theorem ratCohomology_punit_sanity :
    ratKronecker (topSSet PUnit.{1}) 0 (ratCohomologyOne (topSSet PUnit.{1}))
      (intHomologyMk _ 0 ⟨intSimplexChain _ (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩), trivial⟩) = 1 := by
  change ratKroneckerChain (topSSet PUnit.{1}) 0 (ratCochainOne _) (intSimplexChain _ _) = 1
  rw [ratKroneckerChain_simplex]; rfl

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
