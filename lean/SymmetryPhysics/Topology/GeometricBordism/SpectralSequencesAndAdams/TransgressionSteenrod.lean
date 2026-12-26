/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodRelativeCoboundary
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreBase

/-!
# Simplicial Transgression, Steenrod Commutativity, and Serre Spectral Sequence Bridge

Develops the cochain-level Serre transgression relation for any simplicial morphism `p : E ⟶ B`
with basepoint `b₀ : B _⦋0⦌` and fiber subcomplex `F = p⁻¹({b₀})`:

1. **Basepoint acyclicity (`relToAbsBasepointEquiv`):** proves `H^{m+1}({b₀}; 𝔽₂) = 0` and
   constructs `H^{q+1}(B, {b₀}; 𝔽₂) ≃ₗ H^{q+1}(B; 𝔽₂)` for all `q : ℕ`.
2. **Transgression & Steenrod commutativity (`IsTransgression`, `IsTransgression.sq`,
   `IsTransgression.sqList`, `IsTransgression.of_acyclic_total`):** defines `τ(x) = y` via the
   zigzag `H^q(F) --δ^*--> H^{q+1}(E, F) <--p^*-- H^{q+1}(B, {b₀}) ≃ H^{q+1}(B)` and proves
   `Sq^k ∘ τ = τ ∘ Sq^k` and iterated `Sq^I ∘ τ = τ ∘ Sq^I`.
3. **Serre spectral sequence bridge (`IsTransgression.serre_transgressive`):** via `normRetract`,
   every `IsTransgression p b₀ q x y` (`q ≥ 1`) lifts to a normalized cycle
   `α ∈ (serreDGA p).Z (q + 1) 0 q` restricting to `x` on `F` with `d_{q+1}[α] = [p^* y]`.
4. **Non-vacuous sanity check (`transgression_delta2_sanity`):** concrete witness on
   `p : Δ[2] ⟶ K(ℤ/2, 2)` classifying the top simplex of `(Δ[2], ∂Δ[2])`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.TransgressionSS

/-! ### 1. Pair Pullback, Relative-to-Absolute Map, and Basepoint Acyclicity -/

private lemma relCochains_mem_iff' (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} (α : Mod2Cochain S n) :
    α ∈ relCochains S A n ↔ ∀ σ : S _⦋n⦌, σ ∈ A.obj (op ⦋n⦌) → α σ = 0 :=
  ⟨fun h σ hσ => congrFun h ⟨σ, hσ⟩, fun h => funext fun ⟨σ, hσ⟩ => h σ hσ⟩

/-- Pullback on `RelCohomology` along a morphism of simplicial pairs `(S₁, A₁) → (S₂, A₂)`. -/
def pairRelMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) :
    RelCohomology S₂ A₂ n →ₗ[ZMod 2] RelCohomology S₁ A₁ n :=
  Submodule.mapQ (relCoboundaries S₂ A₂ n) (relCoboundaries S₁ A₁ n)
    ((Mod2CapProduct.cochainMap f n).restrict fun α hα =>
      ⟨(relCochains_mem_iff' S₁ A₁ _).mpr fun σ hσ => (relCochains_mem_iff' S₂ A₂ α).mp hα.1 _ (hf _ σ hσ),
        by change Mod2CapProduct.coboundary S₁ n (Mod2CapProduct.cochainMap f n α) = 0
           rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary S₂ n α = 0 from hα.2, map_zero]⟩)
    (by cases n with | zero => simp [relCoboundaries] | succ k =>
      rintro _ ⟨β, rfl⟩; exact ⟨⟨Mod2CapProduct.cochainMap f k β.1, (relCochains_mem_iff' S₁ A₁ _).mpr fun σ hσ =>
        (relCochains_mem_iff' S₂ A₂ β.1).mp β.2 _ (hf _ σ hσ)⟩, Subtype.ext (Mod2CapProduct.cochainMap_coboundary f k β.1).symm⟩)

lemma pairRelMap_relSq {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n k : ℕ) (x : RelCohomology S₂ A₂ n) :
    pairRelMap f hf (n + k) (relSq S₂ A₂ n k x) = relSq S₁ A₁ n k (pairRelMap f hf n x) := by
  by_cases hkn : k ≤ n
  · refine Quotient.inductionOn' x fun α => ?_
    change pairRelMap f hf (n + k) (relSq S₂ A₂ n k (relCohomologyMk S₂ A₂ n α)) = _
    rw [relSq_mk_of_le S₂ A₂ hkn α]
    change relCohomologyMk S₁ A₁ (n + k) _ = relSq S₁ A₁ n k (relCohomologyMk S₁ A₁ n _)
    rw [relSq_mk_of_le S₁ A₁ hkn]; congr 1; exact Subtype.ext (cochainMap_cupIAt f n n (n - k) (n + k) α.1 α.1)
  · rw [relSq_of_gt S₂ A₂ (lt_of_not_ge hkn), relSq_of_gt S₁ A₁ (lt_of_not_ge hkn), map_zero]

/-- Canonical map `j^* : H^n(S, A; 𝔽₂) →ₗ H^n(S; 𝔽₂)`. -/
def pairRelToAbs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    RelCohomology S A n →ₗ[ZMod 2] Mod2CapProduct.Cohomology S n :=
  Submodule.mapQ (relCoboundaries S A n) (Mod2CapProduct.coboundaries S n)
    (LinearMap.id.restrict fun _ hα => hα.2)
    (by cases n with | zero => simp [relCoboundaries, Mod2CapProduct.coboundaries] | succ k => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)

lemma pairRelToAbs_relSq (S : SSet.{0}) (A : S.Subcomplex) (n k : ℕ) (x : RelCohomology S A n) :
    pairRelToAbs S A (n + k) (relSq S A n k x) = ssetSq S n k (pairRelToAbs S A n x) := by
  by_cases hkn : k ≤ n
  · refine Quotient.inductionOn' x fun α => ?_
    change pairRelToAbs S A (n + k) (relSq S A n k (relCohomologyMk S A n α)) =
      ssetSq S n k (cohomologyMk S n ⟨α.1, α.2.2⟩)
    rw [relSq_mk_of_le S A hkn α, ssetSq_mk_of_le S hkn]; rfl
  · rw [relSq_of_gt S A (lt_of_not_ge hkn), ssetSq_of_gt S (lt_of_not_ge hkn), map_zero]

/-- Degree cast on `Mod2CapProduct.Cohomology`. -/
def cohomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) :
    Mod2CapProduct.Cohomology S m ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology S n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

@[simp] lemma cohomologyCast_rfl (S : SSet.{0}) {n : ℕ} (x : Mod2CapProduct.Cohomology S n) :
    cohomologyCast S rfl x = x := rfl

lemma pairRelToAbs_relCohomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (x : RelCohomology S A m) :
    pairRelToAbs S A n (relCohomologyCast S A h x) = cohomologyCast S h (pairRelToAbs S A m x) := by
  subst h; rfl

/-- Basepoint subcomplex `{b₀}` and fiber subcomplex `p⁻¹({b₀})`. -/
abbrev basepointSubcomplex (B : SSet.{0}) (b₀ : B _⦋0⦌) : B.Subcomplex := SSet.Subcomplex.ofSimplex b₀
abbrev fiberSubcomplex {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) : E.Subcomplex :=
  (basepointSubcomplex B b₀).preimage p

/-- Canonical `m`-simplex of `basepointSubcomplex B b₀`. -/
def basepointSimplex (B : SSet.{0}) (b₀ : B _⦋0⦌) (m : ℕ) :
    (basepointSubcomplex B b₀ : SSet.{0}) _⦋m⦌ :=
  ⟨B.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op b₀,
    (basepointSubcomplex B b₀).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (SSet.Subcomplex.mem_ofSimplex_obj b₀)⟩

lemma basepointSubcomplex_eq_simplex (B : SSet.{0}) (b₀ : B _⦋0⦌) (m : ℕ)
    (σ : (basepointSubcomplex B b₀ : SSet.{0}) _⦋m⦌) : σ = basepointSimplex B b₀ m := by
  apply Subtype.ext
  rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ σ.1).mp σ.2 with ⟨f, hf⟩
  rw [← hf, show f = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 by ext i; exact Fin.val_eq_zero _]; rfl

lemma basepointSubcomplex_coboundary_apply (B : SSet.{0}) (b₀ : B _⦋0⦌) (m : ℕ)
    (α : Mod2Cochain (basepointSubcomplex B b₀ : SSet.{0}) m)
    (σ : (basepointSubcomplex B b₀ : SSet.{0}) _⦋m + 1⦌) :
    Mod2CapProduct.coboundary (basepointSubcomplex B b₀ : SSet.{0}) m α σ =
      ((m + 2 : ℕ) : ZMod 2) * α (basepointSimplex B b₀ m) := by
  rw [Mod2CapProduct.coboundary_apply,
    Finset.sum_congr rfl fun i _ => congrArg α (basepointSubcomplex_eq_simplex B b₀ m _),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Positive-degree cohomology of `{b₀}` vanishes. -/
theorem subsingleton_cohomology_basepoint (B : SSet.{0}) (b₀ : B _⦋0⦌) (m : ℕ) :
    Subsingleton (Mod2CapProduct.Cohomology (basepointSubcomplex B b₀ : SSet.{0}) (m + 1)) := by
  let P : SSet.{0} := (basepointSubcomplex B b₀ : SSet.{0})
  refine ⟨fun x y => Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β => ?_⟩
  change cohomologyMk P (m + 1) α = cohomologyMk P (m + 1) β
  rw [← sub_eq_zero, ← map_sub, cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨fun _ => (α - β).1 (basepointSimplex B b₀ (m + 1)), Subtype.ext (funext fun σ => ?_)⟩
    change Mod2CapProduct.coboundary (basepointSubcomplex B b₀ : SSet.{0}) m _ σ = _
    rw [basepointSubcomplex_coboundary_apply, basepointSubcomplex_eq_simplex B b₀ (m + 1) σ]
    have hodd : ((m + 2 : ℕ) : ZMod 2) = 1 := by
      rw [show m + 2 = 2 * k + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide]; simp
    rw [hodd, one_mul]
  · refine ⟨0, Subtype.ext (funext fun σ => ?_)⟩; rw [map_zero]; symm
    have hd : Mod2CapProduct.coboundary (basepointSubcomplex B b₀ : SSet.{0}) (m + 1) (α - β).1
        (basepointSimplex B b₀ (m + 2)) = 0 := congrFun (α - β).2 (basepointSimplex B b₀ (m + 2))
    rw [basepointSubcomplex_coboundary_apply] at hd
    have hodd : ((m + 1 + 2 : ℕ) : ZMod 2) = 1 := by
      rw [show m + 1 + 2 = 2 * (k + 1) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide]; simp
    rw [hodd, one_mul] at hd; rw [basepointSubcomplex_eq_simplex B b₀ (m + 1) σ, hd]; rfl

/-- Canonical isomorphism `H^{q+1}(B, {b₀}; 𝔽₂) ≃ₗ[ZMod 2] H^{q+1}(B; 𝔽₂)` for all `q : ℕ`. -/
def relToAbsBasepointEquiv (B : SSet.{0}) (b₀ : B _⦋0⦌) (q : ℕ) :
    RelCohomology B (basepointSubcomplex B b₀) (q + 1) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology B (q + 1) := by
  let B₀ := basepointSubcomplex B b₀
  refine LinearEquiv.ofBijective (pairRelToAbs B B₀ (q + 1)) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro z hz
    refine Quotient.inductionOn' z (fun α hα => ?_) hz
    rcases (Submodule.Quotient.mk_eq_zero (Mod2CapProduct.coboundaries B (q + 1))).mp hα with ⟨β, hβ⟩
    have hβ' : Mod2CapProduct.coboundary B q β = α.1 := congrArg Subtype.val hβ
    let γ : Mod2Cochain (B₀ : SSet.{0}) q := Mod2CapProduct.cochainMap B₀.ι q β
    have hγ_coc : γ ∈ cocycles (B₀ : SSet.{0}) q := by
      change Mod2CapProduct.coboundary (B₀ : SSet.{0}) q γ = 0
      rw [← Mod2CapProduct.cochainMap_coboundary, hβ']; exact α.2.1
    have hex : ∃ δ : Mod2Cochain B q, Mod2CapProduct.coboundary B q δ = 0 ∧ Mod2CapProduct.cochainMap B₀.ι q δ = γ := by
      cases q with
      | zero =>
        refine ⟨(γ (basepointSimplex B b₀ 0)) • cochainOne B, by rw [map_smul, coboundary_cochainOne, smul_zero], ?_⟩
        funext σ; rw [basepointSubcomplex_eq_simplex B b₀ 0 σ]; change γ _ * 1 = γ _; rw [mul_one]
      | succ m =>
        have := subsingleton_cohomology_basepoint B b₀ m
        rcases (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim (cohomologyMk (B₀ : SSet.{0}) (m + 1) ⟨γ, hγ_coc⟩) 0)
          with ⟨η, hη⟩
        refine ⟨Mod2CapProduct.coboundary B m (extendZero B B₀ m η), Mod2CapProduct.coboundary_coboundary B m _, ?_⟩
        rw [Mod2CapProduct.cochainMap_coboundary, cochainMap_extendZero]; exact congrArg Subtype.val hη
    rcases hex with ⟨δ, hδ0, hδγ⟩
    refine (Submodule.Quotient.mk_eq_zero (relCoboundaries B B₀ (q + 1))).mpr
      ⟨⟨β + δ, by change Mod2CapProduct.cochainMap B₀.ι q (β + δ) = 0; rw [map_add, hδγ]; funext _; exact zmod2_add_self _⟩,
       Subtype.ext (by change Mod2CapProduct.coboundary B q (β + δ) = α.1; rw [map_add, hβ', hδ0, add_zero])⟩
  · intro x; refine Quotient.inductionOn' x fun α => ?_
    have := subsingleton_cohomology_basepoint B b₀ q
    rcases (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim (cohomologyMk (B₀ : SSet.{0}) (q + 1)
      ⟨Mod2CapProduct.cochainMap B₀.ι (q + 1) α.1, by
        change Mod2CapProduct.coboundary (B₀ : SSet.{0}) (q + 1) _ = 0
        rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary B (q + 1) α.1 = 0 from α.2, map_zero]⟩) 0)
      with ⟨γ, hγ⟩
    let β : Mod2Cochain B (q + 1) := α.1 + Mod2CapProduct.coboundary B q (extendZero B B₀ q γ)
    have hγ' : Mod2CapProduct.coboundary (B₀ : SSet.{0}) q γ = Mod2CapProduct.cochainMap B₀.ι (q + 1) α.1 :=
      congrArg Subtype.val hγ
    have hβ_rel : β ∈ relCochains B B₀ (q + 1) := by
      change Mod2CapProduct.cochainMap B₀.ι (q + 1) β = 0
      rw [map_add, Mod2CapProduct.cochainMap_coboundary, cochainMap_extendZero, hγ']
      funext _; exact zmod2_add_self _
    have hβ_coc : β ∈ cocycles B (q + 1) := by
      change Mod2CapProduct.coboundary B (q + 1) β = 0
      rw [map_add, show Mod2CapProduct.coboundary B (q + 1) α.1 = 0 from α.2, Mod2CapProduct.coboundary_coboundary, add_zero]
    refine ⟨relCohomologyMk B B₀ (q + 1) ⟨β, hβ_rel, hβ_coc⟩, ?_⟩
    change cohomologyMk B (q + 1) ⟨β, hβ_coc⟩ = cohomologyMk B (q + 1) α
    rw [← sub_eq_zero, ← map_sub, cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨extendZero B B₀ q γ, Subtype.ext (funext fun σ => ?_)⟩
    change Mod2CapProduct.coboundary B q (extendZero B B₀ q γ) σ = β σ - α.1 σ
    simp only [β, Pi.add_apply, zmod2_sub_eq_add, add_comm (α.1 σ), add_assoc, zmod2_add_self, add_zero]

/-! ### 2. Transgression Relation and Steenrod Commutativity -/

/-- Cochain-level Serre transgression relation `τ(x) = y`: `δ^*(x) = p^*(j^{*-1}(y))` in
`H^{q+1}(E, F; 𝔽₂)` where `F = fiberSubcomplex p b₀`. -/
def IsTransgression {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (q : ℕ)
    (x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q)
    (y : Mod2CapProduct.Cohomology B (q + 1)) : Prop :=
  coboundaryConnect E (fiberSubcomplex p b₀) q x =
    pairRelMap p (fun _ _ h => h) (q + 1) ((relToAbsBasepointEquiv B b₀ q).symm y)

/-- **Kudo–Serre Transgression–Steenrod Commutativity:** `IsTransgression` commutes with `Sq^k`. -/
theorem IsTransgression.sq {E B : SSet.{0}} {p : E ⟶ B} {b₀ : B _⦋0⦌} {q : ℕ}
    {x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q}
    {y : Mod2CapProduct.Cohomology B (q + 1)} (h : IsTransgression p b₀ q x y) (k : ℕ) :
    IsTransgression p b₀ (q + k)
      (ssetSq (fiberSubcomplex p b₀ : SSet.{0}) q k x)
      (cohomologyCast B (Nat.add_right_comm q k 1).symm (ssetSq B (q + 1) k y)) := by
  unfold IsTransgression at h ⊢
  have hcast_map : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : RelCohomology B (basepointSubcomplex B b₀) m₁),
      pairRelMap p (fun _ _ h => h) m₂ (relCohomologyCast B (basepointSubcomplex B b₀) hm z) =
        relCohomologyCast E (fiberSubcomplex p b₀) hm (pairRelMap p (fun _ _ h => h) m₁ z) := by
    rintro _ _ rfl _; rfl
  have hsq_rel := congrArg (relSq E (fiberSubcomplex p b₀) (q + 1) k) h
  rw [relSq_coboundaryConnect, ← pairRelMap_relSq p (fun _ _ h => h) (q + 1) k] at hsq_rel
  have hB : relCohomologyCast B (basepointSubcomplex B b₀) (Nat.add_right_comm q k 1).symm
      (relSq B (basepointSubcomplex B b₀) (q + 1) k ((relToAbsBasepointEquiv B b₀ q).symm y)) =
      (relToAbsBasepointEquiv B b₀ (q + k)).symm
        (cohomologyCast B (Nat.add_right_comm q k 1).symm (ssetSq B (q + 1) k y)) := by
    apply (relToAbsBasepointEquiv B b₀ (q + k)).injective; rw [LinearEquiv.apply_symm_apply]
    change pairRelToAbs B _ _ (relCohomologyCast B _ _ _) = _
    rw [pairRelToAbs_relCohomologyCast, pairRelToAbs_relSq]
    congr 2; exact (relToAbsBasepointEquiv B b₀ q).apply_symm_apply y
  apply (relCohomologyCast E (fiberSubcomplex p b₀) (Nat.add_right_comm q k 1)).injective
  rw [hsq_rel, ← hB, hcast_map]
  have hcancel : ∀ {a b : ℕ} (hab : a = b) (u : RelCohomology E (fiberSubcomplex p b₀) b),
      relCohomologyCast E (fiberSubcomplex p b₀) hab (relCohomologyCast E (fiberSubcomplex p b₀) hab.symm u) = u := by
    rintro _ _ rfl _; rfl
  rw [hcancel]

/-- Iterated Steenrod square `Sq^I = Sq^{i_1} ∘ ⋯ ∘ Sq^{i_m}` on `Mod2CapProduct.Cohomology`. -/
def ssetSqList (S : SSet.{0}) (I : List ℕ) (n : ℕ) :
    Mod2CapProduct.Cohomology S n →ₗ[ZMod 2] Mod2CapProduct.Cohomology S (n + I.sum) :=
  match I with
  | [] => LinearMap.id
  | a :: L =>
    (cohomologyCast S (by simp [List.sum_cons]; omega : (n + L.sum) + a = n + (a :: L).sum)).toLinearMap.comp
      ((ssetSq S (n + L.sum) a).comp (ssetSqList S L n))

/-- Iterated transgression–Steenrod commutativity for any sequence `I : List ℕ`. -/
theorem IsTransgression.sqList {E B : SSet.{0}} {p : E ⟶ B} {b₀ : B _⦋0⦌} {q : ℕ}
    {x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q}
    {y : Mod2CapProduct.Cohomology B (q + 1)} (h : IsTransgression p b₀ q x y) (I : List ℕ) :
    IsTransgression p b₀ (q + I.sum)
      (ssetSqList (fiberSubcomplex p b₀ : SSet.{0}) I q x)
      (cohomologyCast B (by omega : (q + 1) + I.sum = (q + I.sum) + 1) (ssetSqList B I (q + 1) y)) := by
  induction I with
  | nil => change IsTransgression p b₀ q x (cohomologyCast B rfl y); rw [cohomologyCast_rfl]; exact h
  | cons a L ih =>
    have hEqF : (q + L.sum) + a = q + (a :: L).sum := by simp [List.sum_cons]; omega
    have htrans_cast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
        (u : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q₁) (v : Mod2CapProduct.Cohomology B (q₁ + 1)),
        IsTransgression p b₀ q₁ u v → IsTransgression p b₀ q₂ (cohomologyCast _ hq u)
          (cohomologyCast B (congrArg (· + 1) hq) v) := by rintro _ _ rfl _ _ hu; exact hu
    convert htrans_cast hEqF _ _ (ih.sq a) using 1
    · rfl
    · have hcc : ∀ {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃) (u : Mod2CapProduct.Cohomology B m₁),
          cohomologyCast B h2 (cohomologyCast B h1 u) = cohomologyCast B (h1.trans h2) u := by rintro _ _ _ rfl rfl _; rfl
      have hsq_cast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (u : Mod2CapProduct.Cohomology B m₁),
          ssetSq B m₂ a (cohomologyCast B hm u) = cohomologyCast B (congrArg (· + a) hm) (ssetSq B m₁ a u) := by
        rintro _ _ rfl _; rfl
      change cohomologyCast B _ (cohomologyCast B _ (ssetSq B _ a (ssetSqList B L (q + 1) y))) =
        cohomologyCast B _ (cohomologyCast B _ (ssetSq B _ a (cohomologyCast B _ (ssetSqList B L (q + 1) y))))
      rw [hsq_cast, hcc, hcc, hcc]

/-- When `H^q(E; 𝔽₂) = 0` and `H^{q+1}(E; 𝔽₂) = 0`, every `y ∈ H^{q+1}(B)` is the transgression
of a unique `x ∈ H^q(F)`. -/
theorem IsTransgression.of_acyclic_total {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (q : ℕ)
    [Subsingleton (Mod2CapProduct.Cohomology E q)] [Subsingleton (Mod2CapProduct.Cohomology E (q + 1))]
    (y : Mod2CapProduct.Cohomology B (q + 1)) :
    ∃! x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q, IsTransgression p b₀ q x y := by
  let F := fiberSubcomplex p b₀
  have hbij : Function.Bijective (coboundaryConnect E F q) := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro u hu
      refine Quotient.inductionOn' u (fun γ hγ => ?_) hu
      rcases (Submodule.Quotient.mk_eq_zero (relCoboundaries E F (q + 1))).mp hγ with ⟨β, hβ⟩
      have hβ' : Mod2CapProduct.coboundary E q β.1 = Mod2CapProduct.coboundary E q (extendZero E F q γ.1) :=
        congrArg Subtype.val hβ
      let α : Mod2Cochain E q := extendZero E F q γ.1 + β.1
      have hα : α ∈ cocycles E q := by
        change Mod2CapProduct.coboundary E q α = 0; rw [map_add, hβ']; funext _; exact zmod2_add_self _
      have hrest : Mod2CapProduct.cochainMap F.ι q α = γ.1 := by
        simp only [α, map_add, cochainMap_extendZero, show Mod2CapProduct.cochainMap F.ι q β.1 = 0 from β.2, add_zero]
      have hmap0 := congrArg (Mod2CapProduct.cohomologyMap F.ι q) (Subsingleton.elim (cohomologyMk E q ⟨α, hα⟩) 0)
      rw [map_zero, Mod2CapProduct.cohomologyMap_mk] at hmap0
      convert hmap0 using 1; congr 1; exact Subtype.ext hrest.symm
    · intro z; refine Quotient.inductionOn' z fun α => ?_
      rcases (Submodule.Quotient.mk_eq_zero (Mod2CapProduct.coboundaries E (q + 1))).mp
        (Subsingleton.elim (cohomologyMk E (q + 1) ⟨α.1, α.2.2⟩) 0) with ⟨β, hβ⟩
      have hβ' : Mod2CapProduct.coboundary E q β = α.1 := congrArg Subtype.val hβ
      let γ : Mod2Cochain (F : SSet.{0}) q := Mod2CapProduct.cochainMap F.ι q β
      have hγ : γ ∈ cocycles (F : SSet.{0}) q := by
        change Mod2CapProduct.coboundary (F : SSet.{0}) q γ = 0; rw [← Mod2CapProduct.cochainMap_coboundary, hβ']; exact α.2.1
      refine ⟨cohomologyMk (F : SSet.{0}) q ⟨γ, hγ⟩, ?_⟩
      change relCohomologyMk E F (q + 1) ⟨Mod2CapProduct.coboundary E q (extendZero E F q γ), _⟩ = relCohomologyMk E F (q + 1) α
      rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨extendZero E F q γ + β, by
        change Mod2CapProduct.cochainMap F.ι q _ = 0; rw [map_add, cochainMap_extendZero]; funext _; exact zmod2_add_self _⟩,
        Subtype.ext (funext fun σ => by
          change Mod2CapProduct.coboundary E q (extendZero E F q γ + β) σ =
            Mod2CapProduct.coboundary E q (extendZero E F q γ) σ - α.1 σ
          rw [map_add, Pi.add_apply, hβ', zmod2_sub_eq_add])⟩
  obtain ⟨x, hx⟩ := hbij.2 (pairRelMap p (fun _ _ h => h) (q + 1) ((relToAbsBasepointEquiv B b₀ q).symm y))
  exact ⟨x, hx, fun x' hx' => hbij.1 (hx'.trans hx.symm)⟩

/-! ### 3. Bridge to the Serre Spectral Sequence `serreDGA p` -/

lemma normCochainMap_mem_baseFilt {E B : SSet.{0}} (p : E ⟶ B) (k : ℕ) (β : NormCochain B k) :
    normCochainMap p k β ∈ baseFilt p k k := fun σ ⟨m, hm, φ, τ, hτ⟩ => by
  change β.1 (p.app (op ⦋k⦌) σ) = 0; rw [hτ]; exact β.2 _ ⟨m, hm, φ, τ, rfl⟩

lemma baseFilt_vanish_on_fiber {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) {r n : ℕ}
    (hr : 1 ≤ r) {α : NormCochain E n} (hα : α ∈ baseFilt p r n) :
    normCochainMap (fiberSubcomplex p b₀).ι n α = 0 := by
  apply Subtype.ext; funext ⟨σ, hσ⟩; refine hα σ ?_
  rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ (p.app (op ⦋n⦌) σ)).mp hσ with ⟨f, hf⟩
  exact ⟨0, hr, f, b₀, hf.symm⟩

/-- Canonical base edge map `H^k(B; 𝔽₂) →ₗ (serreDGA p).E r k 0` for `r ≥ 2`. -/
def serreBaseEdgeMap {E B : SSet.{0}} (p : E ⟶ B) (r k : ℕ) (hr : 2 ≤ r) :
    Mod2CapProduct.Cohomology B k →ₗ[ZMod 2] (serreDGA p).E r k 0 :=
  (Submodule.liftQ (normCoboundaries B k)
    { toFun := fun β => (serreDGA p).pageMk r k (k + 0)
        ⟨normCochainMap p k β.1, normCochainMap_mem_baseFilt p k β.1, by
          change normCoboundary E k (normCochainMap p k β.1) ∈ baseFilt p (k + r) (k + 1)
          rw [← normCochainMap_coboundary, show normCoboundary B k β.1 = 0 from β.2, map_zero]
          exact (baseFilt p _ _).zero_mem⟩
      map_add' := fun _ _ => by rw [← map_add]; congr 1
      map_smul' := fun c _ => by
        change (serreDGA p).pageMk r k (k + 0) _ = c • (serreDGA p).pageMk r k (k + 0) _; rw [← map_smul]; congr 1 }
    (by
      cases k with
      | zero => simp [normCoboundaries]
      | succ m =>
        rintro _ ⟨γ, rfl⟩; rw [LinearMap.mem_ker]
        change (serreDGA p).pageMk r (m + 1) (m + 1) _ = 0; rw [(serreDGA p).pageMk_eq_zero_iff]
        cases r with
        | zero => omega
        | succ r' =>
          exact Submodule.mem_sup_right ⟨normCochainMap_mem_baseFilt p (m + 1) _, normCochainMap p m γ,
            (serreDGA p).F_le (by omega) m (normCochainMap_mem_baseFilt p m γ), (normCochainMap_coboundary p m γ).symm⟩)).comp
    (normCohomologyEquiv B k).symm.toLinearMap

/-- Canonical fiber edge map `(serreDGA p).Page 2 0 q →ₗ H^q(F; 𝔽₂)`. -/
def serreFiberEdgeMap {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (q : ℕ) :
    (serreDGA p).Page 2 0 q →ₗ[ZMod 2] Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q :=
  let liftFn : (serreDGA p).Z 2 0 q →ₗ[ZMod 2] NormCohomology (fiberSubcomplex p b₀ : SSet.{0}) q :=
    { toFun := fun α => normCohomologyMk (fiberSubcomplex p b₀ : SSet.{0}) q
        ⟨normCochainMap (fiberSubcomplex p b₀).ι q α.1, by
          let a : NormCochain E q := α.1
          change normCoboundary _ q (normCochainMap (fiberSubcomplex p b₀).ι q a) = 0
          rw [← normCochainMap_coboundary]; exact baseFilt_vanish_on_fiber p b₀ (by decide : 1 ≤ 0 + 2) α.2.2⟩
      map_add' := fun α₁ α₂ => by
        let a₁ : NormCochain E q := α₁.1; let a₂ : NormCochain E q := α₂.1
        change normCohomologyMk _ q ⟨normCochainMap _ q (a₁ + a₂), _⟩ = _; rw [← map_add]; congr 1
      map_smul' := fun c α => by
        let a : NormCochain E q := α.1
        change normCohomologyMk _ q ⟨normCochainMap _ q (c • a), _⟩ = c • normCohomologyMk _ q ⟨normCochainMap _ q a, _⟩
        rw [← map_smul]; congr 1 }
  (normCohomologyEquiv (fiberSubcomplex p b₀ : SSet.{0}) q).toLinearMap.comp <|
    Submodule.liftQ ((serreDGA p).denomInZ 2 0 q) liftFn
      (fun α hα => by
        rw [LinearMap.mem_ker]; change normCohomologyMk _ q _ = 0
        rw [normCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rcases Submodule.mem_sup.mp hα with ⟨u, hu, b, hb, hsum⟩
        let u' : NormCochain E q := u; let a' : NormCochain E q := α.1
        have hu0 : normCochainMap (fiberSubcomplex p b₀).ι q u' = 0 := baseFilt_vanish_on_fiber p b₀ le_rfl hu.1
        cases q with
        | zero =>
          rw [FilteredMod2DGA.B, Submodule.mem_bot] at hb
          let b' : NormCochain E 0 := b; have hsum' : u' + b' = a' := hsum
          apply Subtype.ext; change normCochainMap (fiberSubcomplex p b₀).ι 0 a' = 0
          rw [← hsum', map_add, hu0, show b' = 0 from hb, map_zero, add_zero]
        | succ m =>
          rcases hb with ⟨_, w, _, rfl⟩; let w' : NormCochain E m := w
          refine ⟨normCochainMap (fiberSubcomplex p b₀).ι m w', Subtype.ext ?_⟩
          have hsum' : u' + normCoboundary E m w' = a' := hsum
          change normCoboundary _ m (normCochainMap (fiberSubcomplex p b₀).ι m w') =
            normCochainMap (fiberSubcomplex p b₀).ι (m + 1) a'
          rw [← hsum', map_add, hu0, zero_add, normCochainMap_coboundary])

/-- **Serre Spectral Sequence Transgression Bridge:** any `IsTransgression p b₀ q x y` (`q ≥ 1`)
lifts to a normalized cycle `α ∈ (serreDGA p).Z (q + 1) 0 q` restricting to `x` on `F` whose
`(q + 1)`-differential hits `serreBaseEdgeMap p (q + 1) (q + 1) y`. -/
theorem IsTransgression.serre_transgressive {E B : SSet.{0}} {p : E ⟶ B} {b₀ : B _⦋0⦌} {q : ℕ}
    (hq : 1 ≤ q) {x : Mod2CapProduct.Cohomology (fiberSubcomplex p b₀ : SSet.{0}) q}
    {y : Mod2CapProduct.Cohomology B (q + 1)} (h : IsTransgression p b₀ q x y) :
    ∃ α : (serreDGA p).Z (q + 1) 0 q,
      serreFiberEdgeMap p b₀ q ((serreDGA p).pageMk 2 0 q
        ⟨α.1, (serreDGA p).Z_antitone_r (by omega) 0 q α.2⟩) = x ∧
      (serreDGA p).pageCast (q + 1) (Nat.zero_add (q + 1)) (by omega)
        ((serreDGA p).diff (q + 1) 0 q ((serreDGA p).pageMk (q + 1) 0 q α)) =
        serreBaseEdgeMap p (q + 1) (q + 1) (by omega) y := by
  let F := fiberSubcomplex p b₀
  obtain ⟨αF_norm, hαF⟩ := Submodule.Quotient.mk_surjective _ ((normCohomologyEquiv (F : SSet.{0}) q).symm x)
  obtain ⟨β_norm, hβ⟩ := Submodule.Quotient.mk_surjective _ ((normCohomologyEquiv B (q + 1)).symm y)
  have hx_eq : x = cohomologyMk (F : SSet.{0}) q ⟨αF_norm.1.1, congrArg Subtype.val αF_norm.2⟩ := by
    have := congrArg (normCohomologyEquiv (F : SSet.{0}) q) hαF; rw [LinearEquiv.apply_symm_apply] at this; exact this.symm
  have hβ_rel : β_norm.1.1 ∈ relCochains B (basepointSubcomplex B b₀) (q + 1) := by
    rw [relCochains_mem_iff']; intro σ hσ
    rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ σ).mp hσ with ⟨f, hf⟩
    exact β_norm.1.2 σ ⟨0, Nat.succ_pos q, f, b₀, hf⟩
  have hy_rel : (relToAbsBasepointEquiv B b₀ q).symm y =
      relCohomologyMk B (basepointSubcomplex B b₀) (q + 1) ⟨β_norm.1.1, hβ_rel, congrArg Subtype.val β_norm.2⟩ := by
    apply (relToAbsBasepointEquiv B b₀ q).injective; rw [LinearEquiv.apply_symm_apply]
    have := congrArg (normCohomologyEquiv B (q + 1)) hβ; rw [LinearEquiv.apply_symm_apply] at this; exact this.symm
  rw [IsTransgression, hx_eq, hy_rel] at h
  rcases (Submodule.Quotient.eq (relCoboundaries E F (q + 1))).mp h with ⟨γ, hγ⟩
  have hγ' : Mod2CapProduct.coboundary E q γ.1 =
      Mod2CapProduct.coboundary E q (extendZero E F q αF_norm.1.1) - Mod2CapProduct.cochainMap p (q + 1) β_norm.1.1 :=
    congrArg Subtype.val hγ
  let αraw : Mod2Cochain E q := extendZero E F q αF_norm.1.1 + γ.1
  have hd_raw : Mod2CapProduct.coboundary E q αraw = Mod2CapProduct.cochainMap p (q + 1) β_norm.1.1 := by
    simp only [αraw, map_add, hγ']; funext σ
    rw [Pi.add_apply, Pi.sub_apply, zmod2_sub_eq_add, ← add_assoc, zmod2_add_self, zero_add]
  have hrest_raw : Mod2CapProduct.cochainMap F.ι q αraw = αF_norm.1.1 := by
    simp only [αraw, map_add, cochainMap_extendZero, show Mod2CapProduct.cochainMap F.ι q γ.1 = 0 from γ.2, add_zero]
  let αn : NormCochain E q := normRetract E q αraw
  have hd_norm : normCoboundary E q αn = normCochainMap p (q + 1) β_norm.1 := by
    rw [← normRetract_coboundary, hd_raw, ← normRetract_natural, normRetract_of_norm]
  have hrest_norm : normCochainMap F.ι q αn = αF_norm.1 := by
    rw [normRetract_natural, hrest_raw, normRetract_of_norm]
  have hαZ : αn ∈ (serreDGA p).Z (q + 1) 0 q :=
    ⟨by simp [serreDGA, baseFilt_zero]; trivial, Submodule.mem_comap.mpr <| by
      change normCoboundary E q αn ∈ baseFilt p (0 + (q + 1)) (q + 1)
      rw [hd_norm, zero_add]; exact normCochainMap_mem_baseFilt p (q + 1) β_norm.1⟩
  refine ⟨⟨αn, hαZ⟩, ?_, ?_⟩
  · have h1 : serreFiberEdgeMap p b₀ q ((serreDGA p).pageMk 2 0 q ⟨αn, (serreDGA p).Z_antitone_r (by omega) 0 q hαZ⟩) =
        normCohomologyEquiv (F : SSet.{0}) q (Submodule.Quotient.mk αF_norm) := by
      change normCohomologyEquiv (F : SSet.{0}) q (normCohomologyMk (F : SSet.{0}) q _) =
        normCohomologyEquiv (F : SSet.{0}) q (normCohomologyMk (F : SSet.{0}) q αF_norm)
      congr 2; exact Subtype.ext hrest_norm
    rw [h1, hαF, LinearEquiv.apply_symm_apply]
  · rw [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk]
    have h2 : serreBaseEdgeMap p (q + 1) (q + 1) (by omega) y =
        (serreDGA p).pageMk (q + 1) (q + 1) (q + 1)
          ⟨normCochainMap p (q + 1) β_norm.1, normCochainMap_mem_baseFilt p (q + 1) β_norm.1,
            Submodule.mem_comap.mpr <| by
              change normCoboundary E (q + 1) (normCochainMap p (q + 1) β_norm.1) ∈ _
              rw [← normCochainMap_coboundary, show normCoboundary B (q + 1) β_norm.1 = 0 from β_norm.2, map_zero]
              exact (baseFilt p _ _).zero_mem⟩ := by
      unfold serreBaseEdgeMap; rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hβ]; rfl
    rw [h2]; congr 1; exact Subtype.ext hd_norm

/-! ### 4. Concrete Non-Vacuous Sanity Check on `p : Δ[2] ⟶ K(ℤ/2, 2)` -/

private lemma mod2_coboundary_eq_em (S : SSet.{0}) (n : ℕ) (α : Mod2Cochain S n) :
    SimplicialEM.coboundary (ZMod 2) S n α = Mod2CapProduct.coboundary S n α := by
  funext τ; simp only [SimplicialEM.coboundary_apply, Mod2CapProduct.coboundary_apply]
  exact Finset.sum_congr rfl fun i _ => (Nat.even_or_odd i.val).elim
    (fun h => by rw [h.neg_one_pow, one_zsmul]) (fun h => by rw [h.neg_one_pow, neg_one_zsmul, zmod2_neg_eq])

private lemma stdSimplexTwoTop_coboundary_zero :
    Mod2CapProduct.coboundary (Δ[2] : SSet.{0}) 2 stdSimplexTwoTopCochain = 0 := by
  funext τ; change ∑ i : Fin 4, (if (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoTop then (1 : ZMod 2) else 0) = 0
  let f : Fin 4 →o Fin 3 := SSet.stdSimplex.asOrderHom τ
  have hiff : ∀ i : Fin 4, (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoTop ↔
      (f (i.succAbove 0) = 0 ∧ f (i.succAbove 1) = 1 ∧ f (i.succAbove 2) = 2) := fun i =>
    ⟨fun h => let o := congrArg SSet.stdSimplex.asOrderHom h
      ⟨congrArg (fun g : Fin 3 →o Fin 3 => g 0) o, congrArg (fun g : Fin 3 →o Fin 3 => g 1) o, congrArg (fun g : Fin 3 →o Fin 3 => g 2) o⟩,
     fun ⟨h0, h1, h2⟩ => SSet.stdSimplex.objEquiv.injective <| by
       ext x; fin_cases x <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1; exact congrArg Fin.val h2]⟩
  have hdec : ∀ (a b c d : Fin 3), a ≤ b → b ≤ c → c ≤ d →
      (∑ i : Fin 4, if (![a, b, c, d] (i.succAbove 0) = 0 ∧ ![a, b, c, d] (i.succAbove 1) = 1 ∧
        ![a, b, c, d] (i.succAbove 2) = 2) then (1 : ZMod 2) else 0) = 0 := by decide
  have hv : ∀ j : Fin 4, f j = ![f 0, f 1, f 2, f 3] j := fun j => by fin_cases j <;> rfl
  have hsum : (∑ i : Fin 4, if (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoTop then (1 : ZMod 2) else 0) =
      ∑ i : Fin 4, if (![f 0, f 1, f 2, f 3] (i.succAbove 0) = 0 ∧ ![f 0, f 1, f 2, f 3] (i.succAbove 1) = 1 ∧
        ![f 0, f 1, f 2, f 3] (i.succAbove 2) = 2) then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun i _ => by simp only [hiff i, ← hv]
  rw [hsum]
  exact hdec (f 0) (f 1) (f 2) (f 3) (f.monotone (by decide)) (f.monotone (by decide)) (f.monotone (by decide))

private def stdSimplexTwoTopEMCocycle : SimplicialEM.Cocycles (ZMod 2) Δ[2] 2 :=
  ⟨stdSimplexTwoTopCochain, by
    change SimplicialEM.coboundary (ZMod 2) Δ[2] 2 stdSimplexTwoTopCochain = 0
    rw [mod2_coboundary_eq_em]; exact stdSimplexTwoTop_coboundary_zero⟩

/-- Classifying map `Δ[2] ⟶ K(ℤ/2, 2)` associated to `stdSimplexTwoTopCochain`. -/
private def delta2ClassifyingMap : (Δ[2] : SSet.{0}) ⟶ SimplicialEM.simplicialEM (ZMod 2) 2 :=
  (SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) Δ[2] 2).symm stdSimplexTwoTopEMCocycle

/-- Fundamental class `ι₂ ∈ H^2(K(ℤ/2, 2); 𝔽₂)` corresponding to `𝟙 K(ℤ/2, 2)`. -/
def k2FundamentalClass : Mod2CapProduct.Cohomology (SimplicialEM.simplicialEM (ZMod 2) 2) 2 :=
  cohomologyMk _ 2 ⟨(SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) _ 2 (𝟙 _)).1, by
    change Mod2CapProduct.coboundary _ 2 _ = 0
    rw [← mod2_coboundary_eq_em]; exact (SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) _ 2 (𝟙 _)).2⟩

private lemma fiberSubcomplex_delta2ClassifyingMap :
    fiberSubcomplex delta2ClassifyingMap (SimplicialEM.simplicialEMBase (ZMod 2) 2) = ∂Δ[2] := by
  ext ⟨m⟩ σ
  change delta2ClassifyingMap.app (op m) σ ∈ (SSet.Subcomplex.ofSimplex _).obj (op m) ↔
    σ ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op m)
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  have hzero_iff : (∃ f : m ⟶ ⦋0⦌, (SimplicialEM.simplicialEM (ZMod 2) 2).map f.op
      (SimplicialEM.simplicialEMBase (ZMod 2) 2) = delta2ClassifyingMap.app (op m) σ) ↔
      delta2ClassifyingMap.app (op m) σ = 0 :=
    ⟨fun ⟨_, hf⟩ => by rw [← hf]; apply Subtype.ext; funext _; rfl,
     fun h0 => ⟨SimplexCategory.const m ⦋0⦌ 0, by rw [h0]; apply Subtype.ext; funext _; rfl⟩⟩
  rw [hzero_iff]
  have hval : ∀ τ : Δ[m.len] _⦋2⦌,
      (delta2ClassifyingMap.app (op m) σ).1 τ = stdSimplexTwoTopCochain (Δ[2].map (SSet.stdSimplex.objEquiv τ).op σ) := fun τ => by
    have heq := congrArg Subtype.val ((SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) Δ[2] 2).apply_symm_apply stdSimplexTwoTopEMCocycle)
    have hcomp : (SimplicialEM.simplicialEM (ZMod 2) 2).map (SSet.stdSimplex.objEquiv τ).op (delta2ClassifyingMap.app (op m) σ) =
        delta2ClassifyingMap.app (op ⦋2⦌) (Δ[2].map (SSet.stdSimplex.objEquiv τ).op σ) :=
      (ConcreteCategory.congr_hom (delta2ClassifyingMap.naturality (SSet.stdSimplex.objEquiv τ).op) σ).symm
    have h1 : (delta2ClassifyingMap.app (op m) σ).1 τ =
        ((SimplicialEM.simplicialEM (ZMod 2) 2).map (SSet.stdSimplex.objEquiv τ).op
          (delta2ClassifyingMap.app (op m) σ)).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
      change (delta2ClassifyingMap.app (op m) σ).1 τ =
        (delta2ClassifyingMap.app (op m) σ).1 ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv τ)).app (op ⦋2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
      congr 1
    rw [h1, hcomp]; exact congrFun heq (Δ[2].map (SSet.stdSimplex.objEquiv τ).op σ)
  constructor
  · intro h0; rw [SSet.mem_boundary_iff_notMem_range]; by_contra hsurj; push Not at hsurj
    obtain ⟨a, ha⟩ := hsurj 0; obtain ⟨b, hb⟩ := hsurj 1; obtain ⟨c, hc⟩ := hsurj 2
    have hord : ∀ {x y : Fin (m.len + 1)} {u v : Fin 3}, (SSet.stdSimplex.asOrderHom σ) x = u →
        (SSet.stdSimplex.asOrderHom σ) y = v → u < v → x ≤ y := by
      intro x y u v hx hy huv; by_contra hlt
      have h1 : (SSet.stdSimplex.asOrderHom σ) y ≤ (SSet.stdSimplex.asOrderHom σ) x :=
        SSet.stdSimplex.monotone_apply σ (le_of_not_ge hlt)
      rw [hx, hy] at h1; exact not_lt_of_ge h1 huv
    have hab : a ≤ b := hord ha hb (by decide); have hbc : b ≤ c := hord hb hc (by decide)
    let τ : Δ[m.len] _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun i => if i = 0 then a else if i = 1 then b else c, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]⟩)
    have htop : Δ[2].map (SSet.stdSimplex.objEquiv τ).op σ = stdSimplexTwoTop := SSet.stdSimplex.objEquiv.injective <| by
      ext i; fin_cases i <;> [exact congrArg Fin.val ha; exact congrArg Fin.val hb; exact congrArg Fin.val hc]
    have h1 := hval τ; rw [h0, htop] at h1
    change (0 : ZMod 2) = if stdSimplexTwoTop = stdSimplexTwoTop then 1 else 0 at h1; simp at h1
  · intro hbdry; apply Subtype.ext; funext τ; rw [hval τ]; dsimp only [stdSimplexTwoTopCochain]
    have hne : Δ[2].map (SSet.stdSimplex.objEquiv τ).op σ ≠ stdSimplexTwoTop := fun htop =>
      SSet.stdSimplex.notMem_boundary 2 <| by
        change stdSimplexTwoTop ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)
        rw [← htop]; exact (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).map (SSet.stdSimplex.objEquiv τ).op hbdry
    rw [if_neg hne]; rfl

/-- Concrete non-vacuous sanity check: `k2FundamentalClass` is a transgression of `[ω₁] ∈ H^1(∂Δ[2]; 𝔽₂)`
along `delta2ClassifyingMap : Δ[2] ⟶ K(ℤ/2, 2)`. -/
theorem transgression_delta2_sanity :
    ∃ (x : Mod2CapProduct.Cohomology (fiberSubcomplex delta2ClassifyingMap (SimplicialEM.simplicialEMBase (ZMod 2) 2) : SSet.{0}) 1),
      x ≠ 0 ∧ k2FundamentalClass ≠ 0 ∧
      IsTransgression delta2ClassifyingMap (SimplicialEM.simplicialEMBase (ZMod 2) 2) 1 x k2FundamentalClass := by
  let b₀ := SimplicialEM.simplicialEMBase (ZMod 2) 2
  let eF : (fiberSubcomplex delta2ClassifyingMap b₀ : SSet.{0}) ≅ (∂Δ[2] : SSet.{0}) :=
    eqToIso (congrArg SSet.Subcomplex.toSSet fiberSubcomplex_delta2ClassifyingMap)
  let x := Mod2CapProduct.cohomologyMap eF.hom 1 boundaryTwoEdge01Class
  let hsubCast : ∀ {A B : (Δ[2] : SSet.{0}).Subcomplex} (_ : A = B),
      RelCohomology (Δ[2] : SSet.{0}) A 2 ≃ₗ[ZMod 2] RelCohomology (Δ[2] : SSet.{0}) B 2 := fun h => by
    subst h; exact LinearEquiv.refl (ZMod 2) _
  have hcb_eq : ∀ (A : (Δ[2] : SSet.{0}).Subcomplex) (hA : A = ∂Δ[2]),
      coboundaryConnect (Δ[2] : SSet.{0}) A 1
        (Mod2CapProduct.cohomologyMap (eqToIso (congrArg SSet.Subcomplex.toSSet hA)).hom 1 boundaryTwoEdge01Class) =
      hsubCast hA.symm stdSimplexTwoTopClass := by
    rintro _ rfl
    have hid : Mod2CapProduct.cohomologyMap (𝟙 (∂Δ[2] : SSet.{0})) 1 boundaryTwoEdge01Class =
        boundaryTwoEdge01Class := Quotient.inductionOn' boundaryTwoEdge01Class fun _ => rfl
    rw [eqToIso_refl, Iso.refl_hom, hid]; exact stdSimplexTwo_relSq_coboundaryConnect_sanity.1
  have hcb_ne : coboundaryConnect (Δ[2] : SSet.{0}) (fiberSubcomplex delta2ClassifyingMap b₀) 1 x ≠ 0 := by
    change coboundaryConnect (Δ[2] : SSet.{0}) _ 1 (Mod2CapProduct.cohomologyMap _ 1 _) ≠ 0
    rw [hcb_eq _ fiberSubcomplex_delta2ClassifyingMap]; intro hz
    have h0 : stdSimplexTwoTopClass = 0 := (hsubCast fiberSubcomplex_delta2ClassifyingMap.symm).injective (by rw [hz, map_zero])
    have := stdSimplexTwo_relSq_coboundaryConnect_sanity.2.2.1
    rw [stdSimplexTwo_relSq_coboundaryConnect_sanity.1, h0, map_zero] at this; exact this rfl
  have htrans : IsTransgression delta2ClassifyingMap b₀ 1 x k2FundamentalClass := by
    rw [IsTransgression]; change coboundaryConnect (Δ[2] : SSet.{0}) _ 1 (Mod2CapProduct.cohomologyMap _ 1 _) = _
    rw [hcb_eq _ fiberSubcomplex_delta2ClassifyingMap]
    have hk2_rel : (SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) _ 2 (𝟙 _)).1 ∈ relCochains _ (basepointSubcomplex _ b₀) 2 := by
      rw [relCochains_mem_iff']; intro σ hσ; rcases (SSet.Subcomplex.mem_ofSimplex_obj_iff b₀ σ).mp hσ with ⟨_, rfl⟩; rfl
    have hk2_coc : (SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) _ 2 (𝟙 _)).1 ∈ cocycles (SimplicialEM.simplicialEM (ZMod 2) 2) 2 := by
      change Mod2CapProduct.coboundary _ 2 _ = 0
      rw [← mod2_coboundary_eq_em]; exact (SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) _ 2 (𝟙 _)).2
    have hsymm : (relToAbsBasepointEquiv _ b₀ 1).symm k2FundamentalClass =
        relCohomologyMk _ (basepointSubcomplex _ b₀) 2 ⟨_, hk2_rel, hk2_coc⟩ := by
      apply (relToAbsBasepointEquiv _ b₀ 1).injective; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hsymm]
    have hsub : ∀ (A : (Δ[2] : SSet.{0}).Subcomplex) (hA : A = ∂Δ[2])
        (hf : ∀ m σ, σ ∈ A.obj m → delta2ClassifyingMap.app m σ ∈ (basepointSubcomplex _ b₀).obj m),
        pairRelMap delta2ClassifyingMap hf 2 (relCohomologyMk _ (basepointSubcomplex _ b₀) 2 ⟨_, hk2_rel, hk2_coc⟩) =
          hsubCast hA.symm stdSimplexTwoTopClass := by
      rintro _ rfl _
      change relCohomologyMk (Δ[2] : SSet.{0}) ∂Δ[2] 2 _ = relCohomologyMk (Δ[2] : SSet.{0}) ∂Δ[2] 2 _
      congr 1; apply Subtype.ext
      have hnat := SimplicialEM.simplicialEMHomEquivCocycles_natural (ZMod 2) 2 delta2ClassifyingMap (𝟙 _)
      rw [Category.comp_id] at hnat
      exact hnat.symm.trans (congrArg Subtype.val ((SimplicialEM.simplicialEMHomEquivCocycles (ZMod 2) Δ[2] 2).apply_symm_apply stdSimplexTwoTopEMCocycle))
    exact (hsub _ fiberSubcomplex_delta2ClassifyingMap _).symm
  exact ⟨x, fun h0 => hcb_ne (by rw [h0, map_zero]),
    fun h0 => by have ht : coboundaryConnect _ _ 1 x = _ := htrans; exact hcb_ne (by rw [ht, h0, map_zero, map_zero]), htrans⟩

end SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
