/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralSmallChains
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCupComm

/-!
# Pair Long Exact Sequence, Five Lemma, Small Chains, and Pair Homotopy Invariance over `ℤ`

Builds on `IntegralRelativeCohomology`, `IntegralCupComm`, and `IntegralSmallChains` to prove:

1. **Pair long exact sequence and Five Lemma over `ℤ`:** `intRelToAbs`, `intCoboundaryConnect`,
   exactness at all three terms, `fourLemmaZ_injective`, `fourLemmaZ_surjective`, `fiveLemmaZ`,
   and `intRelCohomologyMap_bijective_of_pair`.
2. **Chain-homotopy dualization, small-chains equivalence, and pair homotopy invariance:**
   `intSmallSSetIncl_cohomology_bijective`, `intTopRelCohomologyMap_eq_of_pairHomotopy`,
   and `intTopCohomologyMap_eq_of_homotopy`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Functor.LaxMonoidal
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.IntegralSmallChains
open scoped BigOperators

/-! ### 1. Pair Long Exact Sequence and Five Lemma over `ℤ` -/

/-- Restriction of a simplicial pair morphism `(S₁, A₁) → (S₂, A₂)` to subcomplexes. -/
def intSubRestrictHom {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) :
    (A₁ : SSet.{0}) ⟶ (A₂ : SSet.{0}) where
  app m := TypeCat.ofHom fun σ => ⟨f.app m σ.1, hf m σ.1 σ.2⟩
  naturality _ _ g := by ext ⟨σ, _⟩; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) (f.naturality g)) σ

/-- Map `H^n(S, A; ℤ) →ₗ H^n(S; ℤ)` forgetting relative vanishing. -/
def intRelToAbs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntRelCohomology S A n →ₗ[ℤ] IntCohomology S n :=
  Submodule.mapQ _ _ (LinearMap.id.restrict fun _ h => h.2) (by
    cases n with | zero => simp [intRelCoboundaries, intCoboundaries] | succ k => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)

lemma intRelToAbs_zero_injective (S : SSet.{0}) (A : S.Subcomplex) : Function.Injective (intRelToAbs S A 0) :=
  (injective_iff_map_eq_zero _).mpr fun x hx => Quotient.inductionOn' x (fun α hα => by
    have h0 : intCohomologyMk S 0 ⟨α.1, α.2.2⟩ = 0 := hα
    have h1 : (⟨α.1, α.2.2⟩ : intCocycles S 0) = 0 := (Submodule.Quotient.mk_eq_zero (intCoboundaries S 0)).mp h0
    have h2 : α.1 = 0 := congrArg Subtype.val h1
    exact congrArg (intRelCohomologyMk S A 0) (Subtype.ext h2)) hx

lemma intRelToAbs_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (x : IntRelCohomology S₂ A₂ n) :
    intCohomologyMap f n (intRelToAbs S₂ A₂ n x) = intRelToAbs S₁ A₁ n (intRelCohomologyMap f hf n x) :=
  Quotient.inductionOn' x fun _ => rfl

open Classical in
/-- Zero-extension of an integral cochain on `A` to `S`. -/
def intExtendZero (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntCochain (A : SSet.{0}) n →ₗ[ℤ] IntCochain S n where
  toFun γ σ := if h : σ ∈ A.obj (op ⦋n⦌) then γ ⟨σ, h⟩ else 0
  map_add' f g := funext fun σ => by
    change (if h : σ ∈ A.obj (op ⦋n⦌) then f ⟨σ, h⟩ + g ⟨σ, h⟩ else 0) =
      (if h : σ ∈ A.obj (op ⦋n⦌) then f ⟨σ, h⟩ else 0) + (if h : σ ∈ A.obj (op ⦋n⦌) then g ⟨σ, h⟩ else 0)
    split_ifs <;> simp
  map_smul' r f := funext fun σ => by
    change (if h : σ ∈ A.obj (op ⦋n⦌) then r * f ⟨σ, h⟩ else 0) =
      r * (if h : σ ∈ A.obj (op ⦋n⦌) then f ⟨σ, h⟩ else 0)
    split_ifs <;> simp

lemma intCochainMap_extendZero (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) (γ : IntCochain (A : SSet.{0}) n) :
    intCochainMap A.ι n (intExtendZero S A n γ) = γ := by
  classical funext ⟨σ, hσ⟩; change (if h : σ ∈ A.obj (op ⦋n⦌) then γ ⟨σ, h⟩ else 0) = γ ⟨σ, hσ⟩; rw [dif_pos hσ]

/-- Connecting homomorphism `δ : H^n(A; ℤ) →ₗ H^{n+1}(S, A; ℤ)`. -/
def intCoboundaryConnect (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    IntCohomology (A : SSet.{0}) n →ₗ[ℤ] IntRelCohomology S A (n + 1) :=
  Submodule.liftQ _ ({
    toFun := fun γ => intRelCohomologyMk S A (n + 1) ⟨intCoboundary S n (intExtendZero S A n γ.1),
      by change intCochainMap A.ι (n + 1) _ = 0; rw [intCochainMap_coboundary, intCochainMap_extendZero]; exact γ.2,
      intCoboundary_intCoboundary S n _⟩
    map_add' := fun _ _ => congrArg (intRelCohomologyMk S A (n + 1)) (Subtype.ext (by simp [map_add]))
    map_smul' := fun r γ => congrArg (intRelCohomologyMk S A (n + 1)) (Subtype.ext (by
      change intCoboundary S n (intExtendZero S A n (r • γ.1)) = r • intCoboundary S n (intExtendZero S A n γ.1)
      rw [map_smul, map_smul])) } :
    intCocycles (A : SSet.{0}) n →ₗ[ℤ] IntRelCohomology S A (n + 1)) (by
    cases n with
    | zero => rintro _ rfl; simp
    | succ k =>
      rintro _ ⟨η, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have hrel : intExtendZero S A (k + 1) (intCoboundary (A : SSet.{0}) k η) - intCoboundary S k (intExtendZero S A k η) ∈
          intRelCochains S A (k + 1) := by
        change intCochainMap A.ι (k + 1) _ = 0
        rw [map_sub, intCochainMap_extendZero, intCochainMap_coboundary, intCochainMap_extendZero, sub_self]
      exact ⟨⟨_, hrel⟩, Subtype.ext (by change intCoboundary S (k + 1) (_ - _) = _; rw [map_sub, intCoboundary_intCoboundary, sub_zero]; rfl)⟩)

lemma intCoboundaryConnect_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (y : IntCohomology (A₂ : SSet.{0}) n) :
    intCoboundaryConnect S₁ A₁ n (intCohomologyMap (intSubRestrictHom f hf) n y) =
      intRelCohomologyMap f hf (n + 1) (intCoboundaryConnect S₂ A₂ n y) := by
  refine Quotient.inductionOn' y fun γ => ?_
  change intRelCohomologyMk S₁ A₁ (n + 1) _ = intRelCohomologyMk S₁ A₁ (n + 1) _
  rw [← sub_eq_zero, ← map_sub]
  have hrel : intExtendZero S₁ A₁ n (intCochainMap (intSubRestrictHom f hf) n γ.1) -
      intCochainMap f n (intExtendZero S₂ A₂ n γ.1) ∈ intRelCochains S₁ A₁ n := by
    change intCochainMap A₁.ι n _ = 0
    rw [map_sub, intCochainMap_extendZero]
    funext ⟨σ, hσ⟩
    have h2 : intCochainMap A₂.ι n (intExtendZero S₂ A₂ n γ.1) ⟨f.app _ σ, hf _ σ hσ⟩ = γ.1 ⟨f.app _ σ, hf _ σ hσ⟩ :=
      congrFun (intCochainMap_extendZero S₂ A₂ n γ.1) ⟨f.app _ σ, hf _ σ hσ⟩
    change γ.1 ⟨f.app _ σ, hf _ σ hσ⟩ - intExtendZero S₂ A₂ n γ.1 (f.app _ σ) = 0
    rw [show intExtendZero S₂ A₂ n γ.1 (f.app _ σ) = γ.1 ⟨f.app _ σ, hf _ σ hσ⟩ from h2, sub_self]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hrel⟩, Subtype.ext ?_⟩
  change intCoboundary S₁ n (_ - _) = _ - intCochainMap f (n + 1) (intCoboundary S₂ n (intExtendZero S₂ A₂ n γ.1))
  rw [map_sub, intCochainMap_coboundary]; rfl

lemma intPairLES_exact_abs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (intCohomologyMap A.ι n) = LinearMap.range (intRelToAbs S A n) := by
  ext x; refine Quotient.inductionOn' x fun α => ?_
  change intCohomologyMk S n α ∈ LinearMap.ker _ ↔ intCohomologyMk S n α ∈ LinearMap.range _
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hα; rcases (Submodule.Quotient.mk_eq_zero _).mp hα with h0
    cases n with
    | zero => exact ⟨intRelCohomologyMk S A 0 ⟨α.1, congrArg Subtype.val h0, α.2⟩, rfl⟩
    | succ k =>
      rcases h0 with ⟨γ, hγ⟩; have hγ' : intCoboundary (A : SSet.{0}) k γ = intCochainMap A.ι (k + 1) α.1 := congrArg Subtype.val hγ
      let β := α.1 - intCoboundary S k (intExtendZero S A k γ)
      have hβr : β ∈ intRelCochains S A (k + 1) := by
        change intCochainMap A.ι (k + 1) β = 0; rw [map_sub, intCochainMap_coboundary, intCochainMap_extendZero, hγ', sub_self]
      have hβc : β ∈ intCocycles S (k + 1) := by
        change intCoboundary S (k + 1) β = 0; rw [map_sub, show intCoboundary S (k + 1) α.1 = 0 from α.2, intCoboundary_intCoboundary, sub_zero]
      refine ⟨intRelCohomologyMk S A (k + 1) ⟨β, hβr, hβc⟩, ?_⟩
      change intCohomologyMk S (k + 1) ⟨β, hβc⟩ = intCohomologyMk S (k + 1) α
      rw [← sub_eq_zero, ← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-intExtendZero S A k γ, Subtype.ext (by simp [β]; rfl)⟩
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun β hβ => ?_) hy; rw [← hβ]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_; convert Submodule.zero_mem (intCoboundaries (A : SSet.{0}) n); exact Subtype.ext β.2.1

lemma intPairLES_exact_sub (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (intCoboundaryConnect S A n) = LinearMap.range (intCohomologyMap A.ι n) := by
  ext y; refine Quotient.inductionOn' y fun γ => ?_
  change intCohomologyMk _ n γ ∈ LinearMap.ker _ ↔ intCohomologyMk _ n γ ∈ LinearMap.range _
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hγ; rcases (Submodule.Quotient.mk_eq_zero _).mp hγ with ⟨β, hβ⟩
    have hβ' : intCoboundary S n β.1 = intCoboundary S n (intExtendZero S A n γ.1) := congrArg Subtype.val hβ
    refine ⟨intCohomologyMk S n ⟨intExtendZero S A n γ.1 - β.1, by
      change intCoboundary S n _ = 0; rw [map_sub, hβ', sub_self]⟩, congrArg (intCohomologyMk _ n) (Subtype.ext ?_)⟩
    change intCochainMap A.ι n (intExtendZero S A n γ.1 - β.1) = γ.1
    rw [map_sub, intCochainMap_extendZero, show intCochainMap A.ι n β.1 = 0 from β.2, sub_zero]
  · rintro ⟨x, hx⟩; refine Quotient.inductionOn' x (fun α hα => ?_) hx; rw [← hα]
    have hdiff : intExtendZero S A n (intCochainMap A.ι n α.1) - α.1 ∈ intRelCochains S A n := by
      change intCochainMap A.ι n _ = 0; rw [map_sub, intCochainMap_extendZero, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext (by
      change intCoboundary S n (_ - _) = _; rw [map_sub, show intCoboundary S n α.1 = 0 from α.2, sub_zero]; rfl)⟩

lemma intPairLES_exact_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (intRelToAbs S A (n + 1)) = LinearMap.range (intCoboundaryConnect S A n) := by
  ext z; refine Quotient.inductionOn' z fun α => ?_
  change intRelCohomologyMk S A (n + 1) α ∈ LinearMap.ker _ ↔ intRelCohomologyMk S A (n + 1) α ∈ LinearMap.range _
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hα; rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨β, hβ⟩
    have hβ' : intCoboundary S n β = α.1 := congrArg Subtype.val hβ
    let γ := intCochainMap A.ι n β
    have hγ : γ ∈ intCocycles (A : SSet.{0}) n := by
      change intCoboundary (A : SSet.{0}) n γ = 0; rw [← intCochainMap_coboundary, hβ']; exact α.2.1
    refine ⟨intCohomologyMk (A : SSet.{0}) n ⟨γ, hγ⟩, ?_⟩
    change intRelCohomologyMk S A (n + 1) _ = intRelCohomologyMk S A (n + 1) α
    rw [← sub_eq_zero, ← map_sub]
    have hdiff : intExtendZero S A n γ - β ∈ intRelCochains S A n := by
      change intCochainMap A.ι n _ = 0; rw [map_sub, intCochainMap_extendZero, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext (by
      change intCoboundary S n (_ - _) = _ - α.1; rw [map_sub, hβ'])⟩
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun γ hγ => ?_) hy; rw [← hγ]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨intExtendZero S A n γ.1, rfl⟩

/-- Four-lemma (injectivity) over `ℤ`. -/
lemma fourLemmaZ_injective {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [Module ℤ A₁] [Module ℤ A₂] [Module ℤ A₃] [Module ℤ A₄]
    [Module ℤ B₁] [Module ℤ B₂] [Module ℤ B₃] [Module ℤ B₄]
    (f₁ : A₁ →ₗ[ℤ] A₂) (f₂ : A₂ →ₗ[ℤ] A₃) (f₃ : A₃ →ₗ[ℤ] A₄)
    (g₁ : B₁ →ₗ[ℤ] B₂) (g₂ : B₂ →ₗ[ℤ] B₃) (g₃ : B₃ →ₗ[ℤ] B₄)
    (α₁ : A₁ →ₗ[ℤ] B₁) (α₂ : A₂ →ₗ[ℤ] B₂) (α₃ : A₃ →ₗ[ℤ] B₃) (α₄ : A₄ →ₗ[ℤ] B₄)
    (h12 : ∀ x, g₁ (α₁ x) = α₂ (f₁ x)) (h23 : ∀ x, g₂ (α₂ x) = α₃ (f₂ x)) (h34 : ∀ x, g₃ (α₃ x) = α₄ (f₃ x))
    (hf1 : LinearMap.ker f₂ = LinearMap.range f₁) (hf2 : LinearMap.ker f₃ = LinearMap.range f₂)
    (hg1 : LinearMap.ker g₂ = LinearMap.range g₁)
    (hα₁ : Function.Surjective α₁) (hα₂ : Function.Injective α₂) (hα₄ : Function.Injective α₄) :
    Function.Injective α₃ := (injective_iff_map_eq_zero α₃).mpr fun a₃ ha₃ => by
  have hf₃ : f₃ a₃ = 0 := hα₄ (by rw [← h34, ha₃, map_zero, map_zero])
  obtain ⟨a₂, rfl⟩ : a₃ ∈ LinearMap.range f₂ := by rw [← hf2]; exact hf₃
  obtain ⟨b₁, hb₁⟩ : α₂ a₂ ∈ LinearMap.range g₁ := by rw [← hg1, LinearMap.mem_ker, h23, ha₃]
  obtain ⟨a₁, rfl⟩ := hα₁ b₁
  have ha₂ : a₂ = f₁ a₁ := hα₂ (by rw [← h12, hb₁])
  rw [ha₂]; exact LinearMap.mem_ker.mp (by rw [hf1]; exact ⟨a₁, rfl⟩)

/-- Four-lemma (surjectivity) over `ℤ`. -/
lemma fourLemmaZ_surjective {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [Module ℤ A₁] [Module ℤ A₂] [Module ℤ A₃] [Module ℤ A₄]
    [Module ℤ B₁] [Module ℤ B₂] [Module ℤ B₃] [Module ℤ B₄]
    (f₁ : A₁ →ₗ[ℤ] A₂) (f₂ : A₂ →ₗ[ℤ] A₃) (f₃ : A₃ →ₗ[ℤ] A₄)
    (g₁ : B₁ →ₗ[ℤ] B₂) (g₂ : B₂ →ₗ[ℤ] B₃) (g₃ : B₃ →ₗ[ℤ] B₄)
    (α₁ : A₁ →ₗ[ℤ] B₁) (α₂ : A₂ →ₗ[ℤ] B₂) (α₃ : A₃ →ₗ[ℤ] B₃) (α₄ : A₄ →ₗ[ℤ] B₄)
    (h12 : ∀ x, g₁ (α₁ x) = α₂ (f₁ x)) (h23 : ∀ x, g₂ (α₂ x) = α₃ (f₂ x)) (h34 : ∀ x, g₃ (α₃ x) = α₄ (f₃ x))
    (hf2 : LinearMap.ker f₃ = LinearMap.range f₂)
    (hg1 : LinearMap.ker g₂ = LinearMap.range g₁) (hg2 : LinearMap.ker g₃ = LinearMap.range g₂)
    (hα₁ : Function.Surjective α₁) (hα₃ : Function.Surjective α₃) (hα₄ : Function.Injective α₄) :
    Function.Surjective α₂ := fun b₂ => by
  obtain ⟨a₃, ha₃⟩ := hα₃ (g₂ b₂)
  have hf₃ : f₃ a₃ = 0 := hα₄ (by rw [← h34, ha₃, map_zero]; exact LinearMap.mem_ker.mp (by rw [hg2]; exact ⟨b₂, rfl⟩))
  obtain ⟨a₂, rfl⟩ : a₃ ∈ LinearMap.range f₂ := by rw [← hf2]; exact hf₃
  obtain ⟨b₁, hb₁⟩ : b₂ - α₂ a₂ ∈ LinearMap.range g₁ := by rw [← hg1, LinearMap.mem_ker, map_sub, h23, ha₃, sub_self]
  obtain ⟨a₁, rfl⟩ := hα₁ b₁
  exact ⟨a₂ + f₁ a₁, by rw [map_add, ← h12, hb₁]; abel⟩

/-- Five-lemma over `ℤ`. -/
lemma fiveLemmaZ {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    [Module ℤ A₁] [Module ℤ A₂] [Module ℤ A₃] [Module ℤ A₄] [Module ℤ A₅]
    [Module ℤ B₁] [Module ℤ B₂] [Module ℤ B₃] [Module ℤ B₄] [Module ℤ B₅]
    (f₁ : A₁ →ₗ[ℤ] A₂) (f₂ : A₂ →ₗ[ℤ] A₃) (f₃ : A₃ →ₗ[ℤ] A₄) (f₄ : A₄ →ₗ[ℤ] A₅)
    (g₁ : B₁ →ₗ[ℤ] B₂) (g₂ : B₂ →ₗ[ℤ] B₃) (g₃ : B₃ →ₗ[ℤ] B₄) (g₄ : B₄ →ₗ[ℤ] B₅)
    (α₁ : A₁ →ₗ[ℤ] B₁) (α₂ : A₂ →ₗ[ℤ] B₂) (α₃ : A₃ →ₗ[ℤ] B₃) (α₄ : A₄ →ₗ[ℤ] B₄) (α₅ : A₅ →ₗ[ℤ] B₅)
    (h12 : ∀ x, g₁ (α₁ x) = α₂ (f₁ x)) (h23 : ∀ x, g₂ (α₂ x) = α₃ (f₂ x))
    (h34 : ∀ x, g₃ (α₃ x) = α₄ (f₃ x)) (h45 : ∀ x, g₄ (α₄ x) = α₅ (f₄ x))
    (hf1 : LinearMap.ker f₂ = LinearMap.range f₁) (hf2 : LinearMap.ker f₃ = LinearMap.range f₂)
    (hf3 : LinearMap.ker f₄ = LinearMap.range f₃)
    (hg1 : LinearMap.ker g₂ = LinearMap.range g₁) (hg2 : LinearMap.ker g₃ = LinearMap.range g₂)
    (hg3 : LinearMap.ker g₄ = LinearMap.range g₃)
    (hα₁ : Function.Bijective α₁) (hα₂ : Function.Bijective α₂)
    (hα₄ : Function.Bijective α₄) (hα₅ : Function.Bijective α₅) : Function.Bijective α₃ :=
  ⟨fourLemmaZ_injective f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄ h12 h23 h34 hf1 hf2 hg1 hα₁.2 hα₂.1 hα₄.1,
   fourLemmaZ_surjective f₂ f₃ f₄ g₂ g₃ g₄ α₂ α₃ α₄ α₅ h23 h34 h45 hf3 hg2 hg3 hα₂.2 hα₄.2 hα₅.1⟩

/-- Five-lemma criterion for a simplicial pair map to induce bijections on `IntRelCohomology`. -/
lemma intRelCohomologyMap_bijective_of_pair {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hS : ∀ k, Function.Bijective (intCohomologyMap f k))
    (hA : ∀ k, Function.Bijective (intCohomologyMap (intSubRestrictHom f hf) k)) (n : ℕ) :
    Function.Bijective (intRelCohomologyMap f hf n) := by
  cases n with
  | zero =>
    refine ⟨fourLemmaZ_injective (0 : PUnit.{1} →ₗ[ℤ] PUnit.{1}) (0 : PUnit.{1} →ₗ[ℤ] _) (intRelToAbs S₂ A₂ 0)
        (0 : PUnit.{1} →ₗ[ℤ] PUnit.{1}) (0 : PUnit.{1} →ₗ[ℤ] _) (intRelToAbs S₁ A₁ 0)
        0 0 (intRelCohomologyMap f hf 0) (intCohomologyMap f 0)
        (fun _ => rfl) (fun _ => map_zero _) (fun x => (intRelToAbs_natural f hf 0 x).symm)
        (by ext _; simp) (by rw [LinearMap.ker_eq_bot.mpr (intRelToAbs_zero_injective _ _)]; ext _; simp)
        (by ext _; simp) (fun _ => ⟨PUnit.unit, rfl⟩) (fun _ _ _ => rfl) (hS 0).1,
      fourLemmaZ_surjective (0 : PUnit.{1} →ₗ[ℤ] _) (intRelToAbs S₂ A₂ 0) (intCohomologyMap A₂.ι 0)
        (0 : PUnit.{1} →ₗ[ℤ] _) (intRelToAbs S₁ A₁ 0) (intCohomologyMap A₁.ι 0)
        0 (intRelCohomologyMap f hf 0) (intCohomologyMap f 0)
        (intCohomologyMap (intSubRestrictHom f hf) 0)
        (fun _ => map_zero _) (fun x => (intRelToAbs_natural f hf 0 x).symm)
        (fun x => Quotient.inductionOn' x fun _ => rfl) (intPairLES_exact_abs _ _ 0)
        (by rw [LinearMap.ker_eq_bot.mpr (intRelToAbs_zero_injective _ _)]; ext _; simp)
        (intPairLES_exact_abs _ _ 0) (fun _ => ⟨PUnit.unit, rfl⟩) (hS 0).2 (hA 0).1⟩
  | succ k =>
    exact fiveLemmaZ (intCohomologyMap A₂.ι k) (intCoboundaryConnect S₂ A₂ k)
      (intRelToAbs S₂ A₂ (k + 1)) (intCohomologyMap A₂.ι (k + 1))
      (intCohomologyMap A₁.ι k) (intCoboundaryConnect S₁ A₁ k)
      (intRelToAbs S₁ A₁ (k + 1)) (intCohomologyMap A₁.ι (k + 1))
      (intCohomologyMap f k) (intCohomologyMap (intSubRestrictHom f hf) k)
      (intRelCohomologyMap f hf (k + 1)) (intCohomologyMap f (k + 1))
      (intCohomologyMap (intSubRestrictHom f hf) (k + 1))
      (fun x => Quotient.inductionOn' x fun _ => rfl) (intCoboundaryConnect_natural f hf k)
      (fun x => (intRelToAbs_natural f hf (k + 1) x).symm) (fun x => Quotient.inductionOn' x fun _ => rfl)
      (intPairLES_exact_sub _ _ k) (intPairLES_exact_rel _ _ k) (intPairLES_exact_abs _ _ (k + 1))
      (intPairLES_exact_sub _ _ k) (intPairLES_exact_rel _ _ k) (intPairLES_exact_abs _ _ (k + 1))
      (hS k) (hA k) (hS (k + 1)) (hA (k + 1))

/-! ### 2. Direct Chain-Homotopy Dualization, Small Chains, and Pair Homotopy Invariance -/

private def cochainToChainDual (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    (S.chainComplex ZModObj).X n ⟶ ZModObj :=
  intDescChain fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (α σ))

private lemma ι_cochainToChainDual (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) (σ : S _⦋n⦌) :
    (S.ιChainComplex (R := ZModObj) σ ≫ cochainToChainDual S n α).hom (1 : ℤ) = α σ := by
  rw [cochainToChainDual, ι_intDescChain]; simp

private lemma d_cochainToChainDual (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    (S.chainComplex ZModObj).d (n + 1) n ≫ cochainToChainDual S n α =
      cochainToChainDual S (n + 1) (intCoboundary S n α) := by
  refine SSet.chainComplex_hom_ext fun σ => ModuleCat.hom_ext <| LinearMap.ext_ring ?_
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, ι_cochainToChainDual]
  simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, intCoboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by
    change ((-1 : ℤ) ^ i.val • ModuleCat.Hom.hom (S.ιChainComplex (S.δ i σ) ≫ cochainToChainDual S n α)) 1 = _
    rw [LinearMap.smul_apply, zsmul_eq_mul, ι_cochainToChainDual, Int.cast_id]

private def dualChainMap {S₁ S₂ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj) (n : ℕ) :
    IntCochain S₂ n →ₗ[ℤ] IntCochain S₁ n where
  toFun α σ := (S₁.ιChainComplex (R := ZModObj) σ ≫ f.f n ≫ cochainToChainDual S₂ n α).hom 1
  map_add' α₁ α₂ := funext fun σ => by
    have h : cochainToChainDual S₂ n (α₁ + α₂) = cochainToChainDual S₂ n α₁ + cochainToChainDual S₂ n α₂ :=
      SSet.chainComplex_hom_ext fun τ => by
        rw [Preadditive.comp_add, cochainToChainDual, cochainToChainDual, cochainToChainDual,
          ι_intDescChain, ι_intDescChain, ι_intDescChain]
        apply ModuleCat.hom_ext; ext; simp
    rw [h, Preadditive.comp_add, Preadditive.comp_add]; rfl
  map_smul' r α := funext fun σ => by
    have h : cochainToChainDual S₂ n (r • α) = r • cochainToChainDual S₂ n α :=
      SSet.chainComplex_hom_ext fun τ => by
        rw [Linear.comp_smul, cochainToChainDual, cochainToChainDual, ι_intDescChain, ι_intDescChain]
        apply ModuleCat.hom_ext; ext; simp
    rw [h, Linear.comp_smul, Linear.comp_smul]; rfl

private lemma dualChainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj)
    (n : ℕ) (α : IntCochain S₂ n) :
    dualChainMap f (n + 1) (intCoboundary S₂ n α) = intCoboundary S₁ n (dualChainMap f n α) := by
  funext σ
  change (S₁.ιChainComplex (R := ZModObj) σ ≫ f.f (n + 1) ≫ cochainToChainDual S₂ (n + 1) (intCoboundary S₂ n α)).hom 1 = _
  rw [← d_cochainToChainDual, ← Category.assoc (f.f (n + 1)), f.comm (n + 1) n, Category.assoc,
    ← Category.assoc (S₁.ιChainComplex σ), SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, intCoboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by
    change ((-1 : ℤ) ^ i.val • ModuleCat.Hom.hom (S₁.ιChainComplex (S₁.δ i σ) ≫ f.f n ≫ cochainToChainDual S₂ n α)) 1 = _
    rw [LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id]; rfl

private def dualChainCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj) (n : ℕ) :
    IntCohomology S₂ n →ₗ[ℤ] IntCohomology S₁ n :=
  Submodule.mapQ _ _ ((dualChainMap f n).restrict fun α hα => by
      change intCoboundary S₁ n (dualChainMap f n α) = 0
      rw [← dualChainMap_coboundary, show intCoboundary S₂ n α = 0 from hα, map_zero])
    (by cases n with
      | zero => simp [intCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨dualChainMap f k β, Subtype.ext (dualChainMap_coboundary f k β).symm⟩)

private lemma dualChainCohomologyMap_eq_of_homotopy {S₁ S₂ : SSet.{0}}
    {f g : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj} (h : Homotopy f g) (n : ℕ) :
    dualChainCohomologyMap f n = dualChainCohomologyMap g n := by
  ext x; refine Quotient.inductionOn' x fun α => ?_
  change intCohomologyMk S₁ n _ = intCohomologyMk S₁ n _
  rw [← sub_eq_zero, ← map_sub]
  have hcomm := h.comm n
  have hdiff : ∀ σ : S₁ _⦋n⦌, dualChainMap f n α.1 σ - dualChainMap g n α.1 σ =
      (S₁.ιChainComplex (R := ZModObj) σ ≫ dNext n h.hom ≫ cochainToChainDual S₂ n α.1).hom 1 := fun σ => by
    have hprev : S₁.ιChainComplex (R := ZModObj) σ ≫ prevD n h.hom ≫ cochainToChainDual S₂ n α.1 = 0 := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), Category.assoc,
        d_cochainToChainDual, show intCoboundary S₂ n α.1 = 0 from α.2]
      have hz : cochainToChainDual S₂ (n + 1) 0 = 0 := SSet.chainComplex_hom_ext fun τ => by
        rw [cochainToChainDual, ι_intDescChain, comp_zero]; apply ModuleCat.hom_ext; ext; simp
      rw [hz, comp_zero, comp_zero]
    have h1 := congrArg (fun φ => (S₁.ιChainComplex (R := ZModObj) σ ≫ φ ≫ cochainToChainDual S₂ n α.1).hom 1) hcomm
    simp only [Preadditive.add_comp, Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply] at h1
    have hp0 : (S₁.ιChainComplex (R := ZModObj) σ ≫ prevD n h.hom ≫ cochainToChainDual S₂ n α.1).hom 1 = 0 := by
      rw [hprev]; rfl
    change (S₁.ιChainComplex (R := ZModObj) σ ≫ f.f n ≫ cochainToChainDual S₂ n α.1).hom 1 -
        (S₁.ιChainComplex (R := ZModObj) σ ≫ g.f n ≫ cochainToChainDual S₂ n α.1).hom 1 = _
    rw [h1, hp0, add_zero, add_sub_cancel_right]
  cases n with
  | zero =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => ?_))
    change dualChainMap f 0 α.1 σ - dualChainMap g 0 α.1 σ = 0
    rw [hdiff σ, dNext_eq_zero _ 0 (by simp), zero_comp, comp_zero]; rfl
  | succ k =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨fun τ =>
      (S₁.ιChainComplex (R := ZModObj) τ ≫ h.hom k (k + 1) ≫ cochainToChainDual S₂ (k + 1) α.1).hom 1, Subtype.ext (funext fun σ => ?_)⟩
    change intCoboundary S₁ k _ σ = dualChainMap f (k + 1) α.1 σ - dualChainMap g (k + 1) α.1 σ
    rw [hdiff σ, dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl),
      ← Category.assoc (S₁.ιChainComplex σ), ← Category.assoc (S₁.ιChainComplex σ), SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, intCoboundary_apply]
    exact Finset.sum_congr rfl fun i _ => by
      change _ = ((-1 : ℤ) ^ i.val • ModuleCat.Hom.hom ((S₁.ιChainComplex (S₁.δ i σ) ≫ h.hom k (k + 1)) ≫ cochainToChainDual S₂ (k + 1) α.1)) 1
      rw [LinearMap.smul_apply, zsmul_eq_mul, Category.assoc, Int.cast_id]

private lemma dualChainCohomologyMap_sset {S₁ S₂ : SSet.{0}} (φ : S₁ ⟶ S₂) (n : ℕ) :
    dualChainCohomologyMap (SSet.chainComplexMap φ ZModObj) n = intCohomologyMap φ n :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk S₁ n) (Subtype.ext (funext fun σ => by
    change (S₁.ιChainComplex (R := ZModObj) σ ≫ (SSet.chainComplexMap φ ZModObj).f n ≫ cochainToChainDual S₂ n α.1).hom 1 = _
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_cochainToChainDual]; rfl))

private lemma dualChainCohomologyMap_comp {S₁ S₂ S₃ : SSet.{0}}
    (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj)
    (g : S₂.chainComplex ZModObj ⟶ S₃.chainComplex ZModObj) (n : ℕ) :
    dualChainCohomologyMap (f ≫ g) n = (dualChainCohomologyMap f n).comp (dualChainCohomologyMap g n) :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk S₁ n) (Subtype.ext (funext fun σ => by
    change (S₁.ιChainComplex (R := ZModObj) σ ≫ (f.f n ≫ g.f n) ≫ cochainToChainDual S₃ n α.1).hom 1 = _
    have h : g.f n ≫ cochainToChainDual S₃ n α.1 = cochainToChainDual S₂ n (dualChainMap g n α.1) :=
      SSet.chainComplex_hom_ext fun τ => ModuleCat.hom_ext <| LinearMap.ext_ring (by
        rw [← Category.assoc, ι_cochainToChainDual]; rfl)
    rw [Category.assoc, h]; rfl))

private lemma dualChainCohomologyMap_id (S : SSet.{0}) (n : ℕ) :
    dualChainCohomologyMap (𝟙 (S.chainComplex ZModObj)) n = LinearMap.id :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk S n) (Subtype.ext (funext fun σ => by
    change (S.ιChainComplex (R := ZModObj) σ ≫ 𝟙 _ ≫ cochainToChainDual S n α.1).hom 1 = α.1 σ
    rw [Category.id_comp, ι_cochainToChainDual]))

/-- **Small-Chains Integral Cohomology Bijectivity:** for any cover `⋃ i, interior (𝒰 i) = univ`,
`smallSSetIncl X 𝒰` induces a bijection on `IntCohomology` in every degree. -/
theorem intSmallSSetIncl_cohomology_bijective {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    Function.Bijective (intCohomologyMap (smallSSetIncl X 𝒰) n) := by
  let e := intSmallChainsIncl_homotopyEquiv X 𝒰 h𝒰
  rw [← dualChainCohomologyMap_sset]
  refine Function.bijective_iff_has_inverse.mpr ⟨dualChainCohomologyMap e.inv n, fun x => ?_, fun y => ?_⟩
  · have h := LinearMap.congr_fun ((dualChainCohomologyMap_comp e.inv e.hom n).symm.trans
      ((dualChainCohomologyMap_eq_of_homotopy e.homotopyInvHomId n).trans (dualChainCohomologyMap_id _ n))) x
    exact h
  · have h := LinearMap.congr_fun ((dualChainCohomologyMap_comp e.hom e.inv n).symm.trans
      ((dualChainCohomologyMap_eq_of_homotopy e.homotopyHomInvId n).trans (dualChainCohomologyMap_id _ n))) y
    exact h

/-- **Pair Homotopy Invariance of Integral Relative Cohomology.** -/
theorem intTopRelCohomologyMap_eq_of_pairHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g A B}
    (H : ∃ H' : ContinuousMap.Homotopy f g, ∀ (t : unitInterval) (x : X), x ∈ A → H' (t, x) ∈ B) (n : ℕ) :
    intTopRelCohomologyMap f hf n = intTopRelCohomologyMap g hg n := by
  rcases H with ⟨H', hHA⟩
  let H_X : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H'
  let hChain : Homotopy (SSet.chainComplexMap (topSSetMap f) ZModObj) (SSet.chainComplexMap (topSSetMap g) ZModObj) :=
    H_X.singularChainComplexFunctorObjMap ZModObj
  let fA : C(↥A, ↥B) := ⟨fun a : ↥A => ⟨f a.1, hf a.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let gA : C(↥A, ↥B) := ⟨fun a : ↥A => ⟨g a.1, hg a.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H_A : TopCat.Homotopy (TopCat.ofHom fA) (TopCat.ofHom gA) :=
    { toFun := fun p => ⟨H' (p.1, p.2.1), hHA p.1 p.2.1 p.2.2⟩
      continuous_toFun := (H'.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun a => Subtype.ext (H'.map_zero_left a.1)
      map_one_left := fun a => Subtype.ext (H'.map_one_left a.1) }
  let hChainA : Homotopy (SSet.chainComplexMap (topSSetMap fA) ZModObj) (SSet.chainComplexMap (topSSetMap gA) ZModObj) :=
    H_A.singularChainComplexFunctorObjMap ZModObj
  have hnat : ∀ (k : ℕ) (σ : (topSSet X) _⦋k⦌) (hσ : σ ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌))
      (α : IntCochain (topSSet Y) (k + 1)) (hα : α ∈ intRelCochains (topSSet Y) (subspaceSubcomplex Y B) (k + 1)),
      ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ hChain.hom k (k + 1) ≫
        cochainToChainDual (topSSet Y) (k + 1) α).hom 1 = 0 := fun k σ hσ α hα => by
    let σA : (topSSet ↥A) _⦋k⦌ := ((TopCat.of ↥A).toSSetObjEquiv (op ⦋k⦌)).symm
      ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) t, hσ ⟨t, rfl⟩⟩,
        (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ).continuous).subtype_mk _⟩
    have hσA : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋k⦌) σA = σ :=
      ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; rfl)
    have htop : (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) ▷ TopCat.I) ≫ H_X.h =
        H_A.h ≫ TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y)) := by ext ⟨a, t⟩; rfl
    have hsset : topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) ▷ (SSet.stdSimplex.obj ⦋1⦌) ≫ H_X.toSSet.h =
        H_A.toSSet.h ≫ topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y)) := by
      dsimp [TopCat.Homotopy.toSSet]
      rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whisker_exchange _ SSet.stdSimplex.toSSetObjI,
        Category.assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc TopCat.toSSet,
        ← Functor.map_comp, htop, Functor.map_comp]; simp only [Category.assoc]
    have hmor : (topSSet X).ιChainComplex (R := ZModObj) σ ≫ hChain.hom k (k + 1) =
        (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫ hChainA.hom k (k + 1) ≫
        (SSet.chainComplexMap (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y))) ZModObj).f (k + 1) := by
      rw [← hσA]
      change (topSSet X).ιChainComplex (R := ZModObj) _ ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H_X.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)) k (k + 1) =
        (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)) k (k + 1) ≫ _
      simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg, Preadditive.neg_comp,
        Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
      have h1 : (topSSet X).ιChainComplex (R := ZModObj) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σA) ≫
          ((H_X.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).h j) =
          (topSSet Y).ιChainComplex (R := ZModObj) ((H_X.toSSet.toSimplicialObjectHomotopy.h j)
            ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σA)) := colimit.ι_desc _ _
      have h2 : (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫
          ((H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).h j) ≫
          (SSet.chainComplexMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) ZModObj).f (k + 1) =
          (topSSet Y).ιChainComplex (R := ZModObj) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _
            ((H_A.toSSet.toSimplicialObjectHomotopy.h j) σA)) := by
        rw [← Category.assoc, show (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫ _ =
          (topSSet ↥B).ιChainComplex (R := ZModObj) ((H_A.toSSet.toSimplicialObjectHomotopy.h j) σA) from colimit.ι_desc _ _,
          SSet.ι_chainComplexMap_f]
      rw [h1, h2]; congr 1
      change (SSet.yonedaEquiv.symm ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σA) ▷
          SSet.stdSimplex.obj ⦋1⦌ ≫ H_X.toSSet.h).app _ _ = _
      rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.comp_whiskerRight_assoc, hsset]; rfl
    have hzero : (SSet.chainComplexMap (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y))) ZModObj).f (k + 1) ≫
        cochainToChainDual (topSSet Y) (k + 1) α = 0 :=
      SSet.chainComplex_hom_ext fun τ => ModuleCat.hom_ext <| LinearMap.ext_ring (by
        rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_cochainToChainDual, comp_zero]
        exact (intRelCochains_mem_iff (topSSet Y) (subspaceSubcomplex Y B) α).mp hα _
          (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥B).toSSetObjEquiv _ τ) t).2))
    have hchain_eq : ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ hChain.hom k (k + 1)) ≫
        cochainToChainDual (topSSet Y) (k + 1) α = 0 := by
      rw [hmor, Category.assoc, Category.assoc, hzero, comp_zero, comp_zero]
    change (((topSSet X).ιChainComplex (R := ZModObj) σ ≫ hChain.hom k (k + 1)) ≫
      cochainToChainDual (topSSet Y) (k + 1) α).hom 1 = 0
    rw [hchain_eq]; rfl
  ext x; refine Quotient.inductionOn' x fun α => ?_
  change intRelCohomologyMk (topSSet X) (subspaceSubcomplex X A) n _ = intRelCohomologyMk (topSSet X) (subspaceSubcomplex X A) n _
  rw [← sub_eq_zero, ← map_sub]
  have hcomm := hChain.comm n
  have hdiff : ∀ σ : (topSSet X) _⦋n⦌,
      intCochainMap (topSSetMap f) n α.1 σ - intCochainMap (topSSetMap g) n α.1 σ =
      ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ dNext n hChain.hom ≫ cochainToChainDual (topSSet Y) n α.1).hom 1 := fun σ => by
    have hprev : (topSSet X).ιChainComplex (R := ZModObj) σ ≫ prevD n hChain.hom ≫ cochainToChainDual (topSSet Y) n α.1 = 0 := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), Category.assoc,
        d_cochainToChainDual, show intCoboundary (topSSet Y) n α.1 = 0 from α.2.2]
      have hz : cochainToChainDual (topSSet Y) (n + 1) 0 = 0 := SSet.chainComplex_hom_ext fun τ => by
        rw [cochainToChainDual, ι_intDescChain, comp_zero]; apply ModuleCat.hom_ext; ext; simp
      rw [hz, comp_zero, comp_zero]
    have h1 := congrArg (fun φ => ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ φ ≫ cochainToChainDual (topSSet Y) n α.1).hom 1) hcomm
    simp only [Preadditive.add_comp, Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply] at h1
    have hf1 : ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ (SSet.chainComplexMap (topSSetMap f) ZModObj).f n ≫
        cochainToChainDual (topSSet Y) n α.1).hom 1 = intCochainMap (topSSetMap f) n α.1 σ := by
      rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_cochainToChainDual]; rfl
    have hg1 : ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ (SSet.chainComplexMap (topSSetMap g) ZModObj).f n ≫
        cochainToChainDual (topSSet Y) n α.1).hom 1 = intCochainMap (topSSetMap g) n α.1 σ := by
      rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_cochainToChainDual]; rfl
    have hp0 : ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ prevD n hChain.hom ≫ cochainToChainDual (topSSet Y) n α.1).hom 1 = 0 := by
      rw [hprev]; rfl
    rw [← hf1, ← hg1, h1, hp0, add_zero, add_sub_cancel_right]
  cases n with
  | zero =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => ?_))
    change intCochainMap (topSSetMap f) 0 α.1 σ - intCochainMap (topSSetMap g) 0 α.1 σ = 0
    rw [hdiff σ, dNext_eq_zero _ 0 (by simp), zero_comp, comp_zero]; rfl
  | succ k =>
    let β : IntCochain (topSSet X) k := fun τ =>
      ((topSSet X).ιChainComplex (R := ZModObj) τ ≫ hChain.hom k (k + 1) ≫ cochainToChainDual (topSSet Y) (k + 1) α.1).hom 1
    have hβ : β ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A) k :=
      (intRelCochains_mem_iff _ _ _).mpr fun τ hτ => hnat k τ hτ α.1 α.2.1
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨β, hβ⟩, Subtype.ext (funext fun σ => ?_)⟩
    change intCoboundary (topSSet X) k β σ = intCochainMap (topSSetMap f) (k + 1) α.1 σ - intCochainMap (topSSetMap g) (k + 1) α.1 σ
    rw [hdiff σ, dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl),
      ← Category.assoc ((topSSet X).ιChainComplex σ), ← Category.assoc ((topSSet X).ιChainComplex σ),
      SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, intCoboundary_apply]
    exact Finset.sum_congr rfl fun i _ => by
      change _ = ((-1 : ℤ) ^ i.val • ModuleCat.Hom.hom (((topSSet X).ιChainComplex ((topSSet X).δ i σ) ≫ hChain.hom k (k + 1)) ≫ cochainToChainDual (topSSet Y) (k + 1) α.1)) 1
      rw [LinearMap.smul_apply, zsmul_eq_mul, Category.assoc, Int.cast_id]

/-- **Homotopy Invariance of Absolute Integral Singular Cohomology.** -/
theorem intTopCohomologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) :
    intTopCohomologyMap f n = intTopCohomologyMap g n := by
  let H_X : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  have hChain : Homotopy (SSet.chainComplexMap (topSSetMap f) ZModObj) (SSet.chainComplexMap (topSSetMap g) ZModObj) :=
    H_X.singularChainComplexFunctorObjMap ZModObj
  simpa only [intTopCohomologyMap, ← dualChainCohomologyMap_sset] using dualChainCohomologyMap_eq_of_homotopy hChain n

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
