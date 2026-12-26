/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodCartan
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodRelativeCoboundary

/-!
# Relative Mod-2 Cup Products, Relative Cartan Formula, and Pair Cohomology LES

This module develops the simplicial relative mod-2 cohomology algebra on `Mod2CapProduct`:

1. **Functoriality & subcomplex relative cup product:** `relCohomologyOfLe`,
   `relCohomologySubCast`, `relCohomologyMap`, naturality with `relSq` and `cupRelRight`,
   and `cupRelSup : H^p(S, A) →ₗ H^q(S, B) →ₗ H^{p+q}(S, A ⊔ B)` with associativity
   (`cupRelSup_assoc`), graded commutativity (`cupRelSup_comm`), and naturality.
2. **Relative Cartan formulas:** `relSq_cupRelSup_cartan` for `cupRelSup` and
   `relSq_cupRelRight_cartan` for `cupRelRight`, proved directly from the equivariant
   chain homotopy `SteenrodCartan.cartanH`.
3. **Simplicial pair cohomology long exact sequence:** `relToAbs : H^n(S, A) →ₗ H^n(S)`
   with injectivity in degree `0` and exactness at all three positions (`pairLES_exact_at_rel`,
   `pairLES_exact_at_abs`, `pairLES_exact_at_sub`), plus naturality under simplicial pair maps.
4. **Sanity check:** concrete verification of `relSq_cupRelRight_cartan` on `(Δ[2], ∂Δ[2])`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan
open scoped BigOperators

universe u

/-! ### 1. Subcomplex Functoriality and `cupRelSup` -/

lemma relCochains_mem_iff (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ} (α : Mod2Cochain S n) :
    α ∈ relCochains S A n ↔ ∀ σ : S _⦋n⦌, σ ∈ A.obj (op ⦋n⦌) → α σ = 0 :=
  ⟨fun h σ hσ => congrFun h ⟨σ, hσ⟩, fun h => funext fun ⟨σ, hσ⟩ => h σ hσ⟩

lemma relCochains_sup (S : SSet.{u}) (A B : S.Subcomplex) (n : ℕ) :
    relCochains S (A ⊔ B) n = relCochains S A n ⊓ relCochains S B n := by
  ext α; simp only [Submodule.mem_inf, relCochains_mem_iff]
  exact ⟨fun h => ⟨fun σ hσ => h σ (Or.inl hσ), fun σ hσ => h σ (Or.inr hσ)⟩,
    fun ⟨hA, hB⟩ σ hσ => hσ.elim (hA σ) (hB σ)⟩

/-- Pullback on `RelCohomology` induced by an inclusion of subcomplexes `A ≤ B`. -/
def relCohomologyOfLe {S : SSet.{u}} {A B : S.Subcomplex} (hAB : A ≤ B) (n : ℕ) :
    RelCohomology S B n →ₗ[ZMod 2] RelCohomology S A n :=
  Submodule.mapQ (relCoboundaries S B n) (relCoboundaries S A n)
    (LinearMap.id.restrict fun α hα =>
      ⟨(relCochains_mem_iff S A α).mpr fun σ hσ => (relCochains_mem_iff S B α).mp hα.1 σ (hAB _ hσ), hα.2⟩)
    (by cases n with | zero => simp [relCoboundaries] | succ k =>
      rintro _ ⟨β, rfl⟩; exact ⟨⟨β.1, (relCochains_mem_iff S A β.1).mpr fun σ hσ =>
        (relCochains_mem_iff S B β.1).mp β.2 σ (hAB _ hσ)⟩, rfl⟩)

def relCohomologySubCast {S : SSet.{u}} {A B : S.Subcomplex} (h : A = B) (n : ℕ) :
    RelCohomology S A n ≃ₗ[ZMod 2] RelCohomology S B n := by subst h; exact LinearEquiv.refl (ZMod 2) _

@[simp] lemma relCohomologySubCast_rfl {S : SSet.{u}} (A : S.Subcomplex) (n : ℕ)
    (x : RelCohomology S A n) : relCohomologySubCast (rfl : A = A) n x = x := rfl

lemma relCohomologyOfLe_relSq {S : SSet.{u}} {A B : S.Subcomplex} (hAB : A ≤ B) (n k : ℕ)
    (x : RelCohomology S B n) :
    relCohomologyOfLe hAB (n + k) (relSq S B n k x) = relSq S A n k (relCohomologyOfLe hAB n x) := by
  by_cases hkn : k ≤ n
  · refine Quotient.inductionOn' x fun α => ?_
    change relCohomologyOfLe hAB (n + k) (relSq S B n k (relCohomologyMk S B n α)) = _
    rw [relSq_mk_of_le S B hkn α]
    change relCohomologyMk S A (n + k) _ = relSq S A n k (relCohomologyMk S A n _)
    rw [relSq_mk_of_le S A hkn]; rfl
  · rw [relSq_of_gt S B (lt_of_not_ge hkn), relSq_of_gt S A (lt_of_not_ge hkn), map_zero]

/-- Pullback on `RelCohomology` along a morphism of simplicial pairs `(S₁, A₁) → (S₂, A₂)`. -/
def relCohomologyMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) :
    RelCohomology S₂ A₂ n →ₗ[ZMod 2] RelCohomology S₁ A₁ n :=
  Submodule.mapQ (relCoboundaries S₂ A₂ n) (relCoboundaries S₁ A₁ n)
    ((cochainMap f n).restrict fun α hα =>
      ⟨(relCochains_mem_iff S₁ A₁ _).mpr fun σ hσ => (relCochains_mem_iff S₂ A₂ α).mp hα.1 _ (hf _ σ hσ),
        by change Mod2CapProduct.coboundary S₁ n (cochainMap f n α) = 0
           rw [← cochainMap_coboundary, show Mod2CapProduct.coboundary S₂ n α = 0 from hα.2, map_zero]⟩)
    (by cases n with | zero => simp [relCoboundaries] | succ k =>
      rintro _ ⟨β, rfl⟩; exact ⟨⟨cochainMap f k β.1, (relCochains_mem_iff S₁ A₁ _).mpr fun σ hσ =>
        (relCochains_mem_iff S₂ A₂ β.1).mp β.2 _ (hf _ σ hσ)⟩, Subtype.ext (cochainMap_coboundary f k β.1).symm⟩)

lemma relCohomologyMap_relSq {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex}
    {A₂ : S₂.Subcomplex} (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (n k : ℕ) (x : RelCohomology S₂ A₂ n) :
    relCohomologyMap f hf (n + k) (relSq S₂ A₂ n k x) =
      relSq S₁ A₁ n k (relCohomologyMap f hf n x) := by
  by_cases hkn : k ≤ n
  · refine Quotient.inductionOn' x fun α => ?_
    change relCohomologyMap f hf (n + k) (relSq S₂ A₂ n k (relCohomologyMk S₂ A₂ n α)) = _
    rw [relSq_mk_of_le S₂ A₂ hkn α]
    change relCohomologyMk S₁ A₁ (n + k) _ = relSq S₁ A₁ n k (relCohomologyMk S₁ A₁ n _)
    rw [relSq_mk_of_le S₁ A₁ hkn]
    congr 1; exact Subtype.ext (cochainMap_cupIAt f n n (n - k) (n + k) α.1 α.1)
  · rw [relSq_of_gt S₂ A₂ (lt_of_not_ge hkn), relSq_of_gt S₁ A₁ (lt_of_not_ge hkn), map_zero]

lemma topRelCohomologyMap_relSq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n k : ℕ) (x : topRelCohomology Y B n) :
    topRelCohomologyMap f hAB (n + k) (relSq (topSSet Y) (subspaceSubcomplex Y B) n k x) =
      relSq (topSSet X) (subspaceSubcomplex X A) n k (topRelCohomologyMap f hAB n x) :=
  relCohomologyMap_relSq (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex Y B)
    (topSSetMap f) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)) n k x

lemma topRelCohomologyMap_cupRelRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) {p q : ℕ}
    (a : topCohomology Y p) (x : topRelCohomology Y B q) :
    topRelCohomologyMap f hAB (p + q) (cupRelRight (topSSet Y) (subspaceSubcomplex Y B) a x) =
      cupRelRight (topSSet X) (subspaceSubcomplex X A)
        (Mod2CapProduct.cohomologyMap (topSSetMap f) p a) (topRelCohomologyMap f hAB q x) :=
  Quotient.inductionOn' a fun _ => Quotient.inductionOn' x fun _ =>
    congrArg (relCohomologyMk _ _ _) (Subtype.ext (cochainMap_cochainCup (topSSetMap f) _ _))

private lemma cochainCup_mem_relCochains_sup (S : SSet.{u}) (A B : S.Subcomplex) {p q : ℕ}
    {α : Mod2Cochain S p} (hα : α ∈ relCochains S A p) {β : Mod2Cochain S q} (hβ : β ∈ relCochains S B q) :
    cochainCup S α β ∈ relCochains S (A ⊔ B) (p + q) :=
  (relCochains_sup S A B (p + q)).symm ▸ ⟨cochainCup_mem_relCochains_left S A hα β, cochainCup_mem_relCochains_right S B α hβ⟩

private lemma cochainCup_mem_relCocycles_sup (S : SSet.{u}) (A B : S.Subcomplex) {p q : ℕ}
    (α : relCocycles S A p) (β : relCocycles S B q) : cochainCup S α.1 β.1 ∈ relCocycles S (A ⊔ B) (p + q) :=
  ⟨cochainCup_mem_relCochains_sup S A B α.2.1 β.2.1, by
    change Mod2CapProduct.coboundary S (p + q) _ = 0
    rw [coboundary_cochainCup, show Mod2CapProduct.coboundary S p α.1 = 0 from α.2.2,
      show Mod2CapProduct.coboundary S q β.1 = 0 from β.2.2]; simp⟩

private lemma relCohomologyMk_eq_zero_of_cast (S : SSet.{u}) (A : S.Subcomplex)
    {m n : ℕ} (h : m + 1 = n) (α : relCocycles S A n) (β : relCochains S A m)
    (hβ : cochainCast S h (Mod2CapProduct.coboundary S m β.1) = α.1) : relCohomologyMk S A n α = 0 := by
  subst h; rw [cochainCast_refl] at hβ; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext hβ⟩

/-- Relative cup product `H^p(S, A; 𝔽₂) →ₗ H^q(S, B; 𝔽₂) →ₗ H^{p+q}(S, A ⊔ B; 𝔽₂)`. -/
def cupRelSup (S : SSet.{u}) (A B : S.Subcomplex) {p q : ℕ} :
    RelCohomology S A p →ₗ[ZMod 2] RelCohomology S B q →ₗ[ZMod 2] RelCohomology S (A ⊔ B) (p + q) :=
  Submodule.liftQ (relCoboundaries S A p)
    { toFun := fun α => Submodule.liftQ (relCoboundaries S B q)
        { toFun := fun β => relCohomologyMk S (A ⊔ B) (p + q)
            ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_sup S A B α β⟩
          map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
        (by cases q with
          | zero => simp [relCoboundaries]
          | succ q' =>
            rintro _ ⟨γ, rfl⟩
            refine relCohomologyMk_eq_zero_of_cast S (A ⊔ B) rfl _
              ⟨cochainCup S α.1 γ.1, cochainCup_mem_relCochains_sup S A B α.2.1 γ.2⟩ ?_
            rw [cochainCast_refl]
            change Mod2CapProduct.coboundary S (p + q') (cochainCup S α.1 γ.1) = _
            rw [coboundary_cochainCup, show Mod2CapProduct.coboundary S p α.1 = 0 from α.2.2]; simp; rfl)
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relCohomologyMk S (A ⊔ B) _ _ = relCohomologyMk S (A ⊔ B) _ _ + relCohomologyMk S (A ⊔ B) _ _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relCohomologyMk S (A ⊔ B) _ _ = c • relCohomologyMk S (A ⊔ B) _ _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (by cases p with
      | zero => simp [relCoboundaries]
      | succ p' =>
        rintro _ ⟨γ, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
        refine relCohomologyMk_eq_zero_of_cast S (A ⊔ B) (Nat.add_right_comm p' q 1) _
          ⟨cochainCup S γ.1 β.1, cochainCup_mem_relCochains_sup S A B γ.2 β.2.1⟩ ?_
        rw [coboundary_cochainCup, show Mod2CapProduct.coboundary S q β.1 = 0 from β.2.2]
        simp [cochainCast_trans]; rfl)

@[simp] lemma cupRelSup_mk (S : SSet.{u}) (A B : S.Subcomplex) {p q : ℕ}
    (α : relCocycles S A p) (β : relCocycles S B q) :
    cupRelSup S A B (relCohomologyMk S A p α) (relCohomologyMk S B q β) =
      relCohomologyMk S (A ⊔ B) (p + q)
        ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_sup S A B α β⟩ := rfl

/-- Naturality of `cupRelSup` under simplicial pair maps. -/
lemma relCohomologyMap_cupRelSup {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂)
    {A₁ B₁ : S₁.Subcomplex} {A₂ B₂ : S₂.Subcomplex}
    (hA : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hB : ∀ m (σ : S₁.obj m), σ ∈ B₁.obj m → f.app m σ ∈ B₂.obj m) {p q : ℕ}
    (x : RelCohomology S₂ A₂ p) (y : RelCohomology S₂ B₂ q) :
    relCohomologyMap (A₁ := A₁ ⊔ B₁) (A₂ := A₂ ⊔ B₂) f
        (fun m σ hσ => by rcases hσ with h | h; exact Or.inl (hA m σ h); exact Or.inr (hB m σ h))
        (p + q) (cupRelSup S₂ A₂ B₂ x y) =
      cupRelSup S₁ A₁ B₁ (relCohomologyMap f hA p x) (relCohomologyMap f hB q y) :=
  Quotient.inductionOn' x fun _ => Quotient.inductionOn' y fun _ =>
    congrArg (relCohomologyMk S₁ (A₁ ⊔ B₁) (p + q)) (Subtype.ext (cochainMap_cochainCup f _ _))

/-- Associativity of `cupRelSup`. -/
lemma cupRelSup_assoc (S : SSet.{u}) (A B C : S.Subcomplex) {p q r : ℕ}
    (x : RelCohomology S A p) (y : RelCohomology S B q) (z : RelCohomology S C r) :
    relCohomologySubCast (sup_assoc A B C) ((p + q) + r)
        (cupRelSup S (A ⊔ B) C (cupRelSup S A B x y) z) =
      relCohomologyCast S (A ⊔ (B ⊔ C)) (Nat.add_assoc p q r).symm
        (cupRelSup S A (B ⊔ C) x (cupRelSup S B C y z)) := by
  refine Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β =>
    Quotient.inductionOn' z fun γ => ?_
  have h : ∀ (D₁ D₂ : S.Subcomplex) (hD : D₁ = D₂) (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (u : relCocycles S D₁ m₁) (v : relCocycles S D₂ m₂), cochainCast S hm u.1 = v.1 →
      relCohomologySubCast hD m₁ (relCohomologyMk S D₁ m₁ u) =
        relCohomologyCast S D₂ hm.symm (relCohomologyMk S D₂ m₂ v) := by
    rintro _ _ rfl _ _ rfl u v huv; rw [cochainCast_refl] at huv
    simp only [relCohomologySubCast_rfl, relCohomologyCast_rfl]; congr 1; exact Subtype.ext huv
  exact h _ _ (sup_assoc A B C) _ _ (Nat.add_assoc p q r) _ _ (cochainCup_assoc S α.1 β.1 γ.1)

/-- Graded commutativity of `cupRelSup` over `𝔽₂`. -/
lemma cupRelSup_comm (S : SSet.{u}) (A B : S.Subcomplex) {p q : ℕ}
    (x : RelCohomology S A p) (y : RelCohomology S B q) :
    relCohomologyCast S (A ⊔ B) (Nat.add_comm p q) (cupRelSup S A B x y) =
      relCohomologySubCast (sup_comm B A) (q + p) (cupRelSup S B A y x) := by
  refine Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β => ?_
  have ha0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) p α.1 = 0 := by
    rw [coboundary_sset_eq]; exact α.2.2
  have hb0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) q β.1 = 0 := by
    rw [coboundary_sset_eq]; exact β.2.2
  have hcast : ∀ (D : S.Subcomplex) (hD : B ⊔ A = D) (m : ℕ) (hm : p + q = m) (hm' : q + p = m)
      (u : relCocycles S D (p + q)) (v : relCocycles S (B ⊔ A) (q + p)),
      u.1 = cochainCup S α.1 β.1 → v.1 = cochainCup S β.1 α.1 →
      relCohomologyCast S D hm (relCohomologyMk S D (p + q) u) =
        relCohomologySubCast hD m (relCohomologyCast S (B ⊔ A) hm' (relCohomologyMk S (B ⊔ A) (q + p) v)) := by
    rintro _ rfl m hm hm' u v hu hv
    rw [relCohomologySubCast_rfl, relCohomologyCast_mk, relCohomologyCast_mk,
      ← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases m with
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
      rw [relCoboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ
      change cochainCast S hm u.1 σ - cochainCast S hm' v.1 σ = 0
      rw [hu, hv, cochainCast_refl, cochainCast_refl]
      have hfb : frontFace 0 0 = backFace 0 0 := by ext i; fin_cases i; rfl
      simp only [cochainCup_apply, hfb, mul_comm, sub_self]
    | succ m' =>
      refine ⟨⟨cupIAt (ssetToFaceComplex S) p q 1 m' α.1 β.1, (relCochains_sup S B A m').symm ▸
        ⟨cupIAt_mem_relCochains_right S B p q 1 m' α.1 β.2.1,
         cupIAt_mem_relCochains_left S A p q 1 m' α.2.1 β.1⟩⟩, Subtype.ext ?_⟩
      change Mod2CapProduct.coboundary S m' (cupIAt (ssetToFaceComplex S) p q 1 m' α.1 β.1) =
        cochainCast S hm u.1 - cochainCast S hm' v.1
      rw [← coboundary_sset_eq, coboundary_cupIAt_succ, ha0, hb0, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add]
      funext σ; rw [Pi.sub_apply, zmod2_sub_eq_add, hu, hv, ← cupIAt_zero_eq_cochainCup S α.1 β.1,
        ← cupIAt_zero_eq_cochainCup S β.1 α.1, cochainCast_cupIAt, cochainCast_cupIAt]; rfl
  exact hcast (A ⊔ B) (sup_comm B A) (q + p) (Nat.add_comm p q) rfl
    ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_sup S A B α β⟩
    ⟨cochainCup S β.1 α.1, cochainCup_mem_relCocycles_sup S B A β α⟩ rfl rfl

/-! ### 2. Relative Cartan Formulas -/

private lemma evalFace_eq_zero_of_rel (S : SSet.{u}) (A : S.Subcomplex) {p m : ℕ}
    {a : Mod2Cochain S p} (ha : a ∈ relCochains S A p) (F : Finset (Fin (m + 1)))
    {σ : S _⦋m⦌} (hσ : σ ∈ A.obj (op ⦋m⦌)) :
    SimplicialOrderFaces.evalFace (ssetToFaceComplex S) a F σ = 0 := by
  unfold SimplicialOrderFaces.evalFace; split_ifs with hcard
  · rw [ssetToFaceComplex_restrictFace]; exact (relCochains_mem_iff S A a).mp ha _ (A.map _ hσ)
  · rfl

private lemma evalChain4_mem_relCochains_sup (S : SSet.{u}) (A B : S.Subcomplex) {p q m : ℕ}
    {a : Mod2Cochain S p} (ha : a ∈ relCochains S A p)
    {b : Mod2Cochain S q} (hb : b ∈ relCochains S B q)
    (c : SimplexChainHomotopy.Chain (SimplexChainHomotopy.Quad m)) :
    (fun τ => evalChain4 (ssetToFaceComplex S) a b c τ) ∈ relCochains S (A ⊔ B) m := by
  rw [relCochains_mem_iff]; intro σ hσ; refine Finset.sum_eq_zero fun Q _ => ?_; unfold evalQ
  rcases hσ with hA | hB
  · rw [evalFace_eq_zero_of_rel S A ha Q.1.1 hA]; simp
  · rw [evalFace_eq_zero_of_rel S B hb Q.1.2 hB]; simp

private lemma cartan_evalChain4_mem_relCoboundaries (S : SSet.{u}) (A B : S.Subcomplex)
    {p q k : ℕ} (hk : k ≤ p + q) (α : relCocycles S A p) (β : relCocycles S B q)
    (d : ℕ) (hd : p + q + k = d) (w : relCocycles S (A ⊔ B) d)
    (hw : ∀ σ, w.1 σ = evalChain4 (ssetToFaceComplex S) α.1 β.1
      (CartanDiagonals.cartanL (p + q - k) d + CartanDiagonals.cartanR (p + q - k) d) σ) :
    w ∈ relCoboundaries S (A ⊔ B) d := by
  have ha0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) p α.1 = 0 := by
    rw [coboundary_sset_eq]; exact α.2.2
  have hb0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) q β.1 = 0 := by
    rw [coboundary_sset_eq]; exact β.2.2
  cases d with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 0 ∧ k = 0 := ⟨by omega, by omega, by omega⟩
    rw [relCoboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ; rw [hw σ]
    change evalChain4 (ssetToFaceComplex S) α.1 β.1
      (CartanDiagonals.cartanL 0 0 + CartanDiagonals.cartanR 0 0) σ = 0
    rw [CartanDiagonals.cartanL_zero_zero,
      show CartanDiagonals.cartanR 0 0 + CartanDiagonals.cartanR 0 0 = 0 from funext fun _ => zmod2_add_self _]
    simp [evalChain4]
  | succ m' =>
    refine ⟨⟨fun τ => evalChain4 (ssetToFaceComplex S) α.1 β.1 (cartanH (p + q - k) m') τ,
      evalChain4_mem_relCochains_sup S A B α.2.1 β.2.1 _⟩, Subtype.ext (funext fun σ => ?_)⟩
    rw [hw σ]; change SimplicialOrderFaces.coboundary (ssetToFaceComplex S) m'
      (fun τ => evalChain4 (ssetToFaceComplex S) α.1 β.1 (cartanH (p + q - k) m') τ) σ = _
    rw [← evalChain4_pushBdry (ssetToFaceComplex S) α.1 β.1 (cartanH (p + q - k)) σ]
    cases hi : p + q - k with
    | zero =>
      have h1 := congrArg (fun c => evalChain4 (ssetToFaceComplex S) α.1 β.1 c σ) (cartanH_props 0 (m' + 1)).2.2
      rwa [evalChain4_add, evalChain4_bdry4_eq_zero (ssetToFaceComplex S) α.1 β.1 ha0 hb0, zero_add] at h1
    | succ i' =>
      have h1 := congrArg (fun c => evalChain4 (ssetToFaceComplex S) α.1 β.1 c σ) (cartanH_props (i' + 1) (m' + 1)).2.2
      rwa [evalChain4_add, evalChain4_bdry4_eq_zero (ssetToFaceComplex S) α.1 β.1 ha0 hb0, zero_add,
        evalChain4_add (c₁ := CartanDiagonals.cartanL (i' + 1) (m' + 1) + CartanDiagonals.cartanR (i' + 1) (m' + 1)),
        evalChain4_add (c₁ := cartanH i' (m' + 1)), evalChain4_swap4, zmod2_add_self, add_zero] at h1

/-- **Relative Cartan Formula** for `cupRelSup`:
`Sq^k (x ⌣ y) = ∑_{r = 0}^k Sq^r x ⌣ Sq^{k - r} y` in `H^{p + q + k}(S, A ⊔ B; 𝔽₂)`. -/
theorem relSq_cupRelSup_cartan (S : SSet.{u}) (A B : S.Subcomplex) (p q k : ℕ)
    (x : RelCohomology S A p) (y : RelCohomology S B q) :
    relSq S (A ⊔ B) (p + q) k (cupRelSup S A B x y) =
      ∑ r : Fin (k + 1),
        relCohomologyCast S (A ⊔ B)
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (cupRelSup S A B (relSq S A p r.val x) (relSq S B q (k - r.val) y)) := by
  by_cases hk : k ≤ p + q
  · refine Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β => ?_
    have ha0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) p α.1 = 0 := by
      rw [coboundary_sset_eq]; exact α.2.2
    have hb0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) q β.1 = 0 := by
      rw [coboundary_sset_eq]; exact β.2.2
    change relSq S (A ⊔ B) (p + q) k
        (cupRelSup S A B (relCohomologyMk S A p α) (relCohomologyMk S B q β)) =
      ∑ r : Fin (k + 1), relCohomologyCast S (A ⊔ B)
        (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
        (cupRelSup S A B (relSq S A p r.val (relCohomologyMk S A p α))
          (relSq S B q (k - r.val) (relCohomologyMk S B q β)))
    rw [cupRelSup_mk, relSq_mk_of_le S (A ⊔ B) hk]
    let term : Fin (k + 1) → relCocycles S (A ⊔ B) (p + q + k) := fun r =>
      ⟨if r.val ≤ p ∧ k - r.val ≤ q then
          cupIAt (ssetToFaceComplex S) (p + r.val) (q + (k - r.val)) 0 (p + q + k)
            (cupIAt (ssetToFaceComplex S) p p (p - r.val) (p + r.val) α.1 α.1)
            (cupIAt (ssetToFaceComplex S) q q (q - (k - r.val)) (q + (k - r.val)) β.1 β.1)
        else 0, by
        split_ifs
        · refine ⟨(relCochains_sup S A B _).symm ▸
            ⟨cupIAt_mem_relCochains_left S A _ _ _ _ (cupIAt_mem_relCochains_left S A _ _ _ _ α.2.1 α.1) _,
             cupIAt_mem_relCochains_right S B _ _ _ _ _ (cupIAt_mem_relCochains_left S B _ _ _ _ β.2.1 β.1)⟩, ?_⟩
          change Mod2CapProduct.coboundary S _ _ = 0; rw [← coboundary_sset_eq]
          rw [coboundary_cupIAt_zero, cupIAt_self_cocycle (ssetToFaceComplex S) p _ _ α.1 ha0,
            cupIAt_self_cocycle (ssetToFaceComplex S) q _ _ β.1 hb0, cupIAt_zero_left, cupIAt_zero_right, add_zero]
        · exact Submodule.zero_mem _⟩
    have hterm : ∀ r : Fin (k + 1),
        relCohomologyCast S (A ⊔ B)
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (cupRelSup S A B (relSq S A p r.val (relCohomologyMk S A p α))
            (relSq S B q (k - r.val) (relCohomologyMk S B q β))) =
        relCohomologyMk S (A ⊔ B) (p + q + k) (term r) := fun r => by
      by_cases hcond : r.val ≤ p ∧ k - r.val ≤ q
      · rw [relSq_mk_of_le S A hcond.1 α, relSq_mk_of_le S B hcond.2 β, cupRelSup_mk, relCohomologyCast_mk]
        congr 1; apply Subtype.ext; dsimp only [term]
        rw [if_pos hcond, ← cupIAt_zero_eq_cochainCup S, cochainCast_cupIAt]
      · have hzero : cupRelSup S A B (relSq S A p r.val (relCohomologyMk S A p α))
            (relSq S B q (k - r.val) (relCohomologyMk S B q β)) = 0 := by
          by_cases hrp : r.val ≤ p
          · rw [relSq_of_gt S B (by omega : q < k - r.val), map_zero]
          · rw [relSq_of_gt S A (by omega : p < r.val), map_zero, LinearMap.zero_apply]
        rw [hzero, map_zero]; change relCohomologyMk S (A ⊔ B) (p + q + k) 0 = _
        congr 1; exact Subtype.ext (by dsimp only [term]; rw [if_neg hcond]; rfl)
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← map_sum, ← sub_eq_zero, ← map_sub]
    rw [relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine cartan_evalChain4_mem_relCoboundaries S A B hk α β (p + q + k) rfl _ fun σ => ?_
    change (cupIAt (ssetToFaceComplex S) (p + q) (p + q) (p + q - k) (p + q + k)
          (cochainCup S α.1 β.1) (cochainCup S α.1 β.1) - (∑ r : Fin (k + 1), term r).1) σ = _
    rw [Pi.sub_apply, zmod2_sub_eq_add, AddSubmonoidClass.coe_finsetSum,
      ← cupIAt_zero_eq_cochainCup S α.1 β.1,
      evalChain4_add, evalChain4_cartanL, evalChain4_cartanR (ssetToFaceComplex S) hk, Finset.sum_apply]
    congr 1; exact Finset.sum_congr rfl fun r _ => by dsimp only [term]; split_ifs <;> rfl
  · rw [relSq_of_gt S (A ⊔ B) (lt_of_not_ge hk)]
    symm; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hrp : r.val ≤ p
    · rw [relSq_of_gt S B (by have := r.isLt; omega : q < k - r.val), map_zero, map_zero]
    · rw [relSq_of_gt S A (by omega : p < r.val), map_zero, LinearMap.zero_apply, map_zero]

/-- Canonical equivalence `RelCohomology S ⊥ n ≃ₗ[ZMod 2] Cohomology S n`. -/
def relCohomologyBotEquiv (S : SSet.{u}) (n : ℕ) :
    RelCohomology S ⊥ n ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology S n := by
  have hrel : ∀ k, relCochains S ⊥ k = ⊤ := fun k => by
    ext α; simp only [relCochains_mem_iff, Submodule.mem_top, iff_true]; intro _ hσ; exact False.elim hσ
  have hcoc : relCocycles S ⊥ n = cocycles S n := by simp [relCocycles, hrel n]
  let eZ : relCocycles S ⊥ n ≃ₗ[ZMod 2] cocycles S n := LinearEquiv.ofEq _ _ hcoc
  have hmap : Submodule.map eZ.toLinearMap (relCoboundaries S ⊥ n) = coboundaries S n := by
    cases n with
    | zero => simp [relCoboundaries, coboundaries]
    | succ k =>
      ext ⟨α, hα⟩; simp only [Submodule.mem_map, relCoboundaries, coboundaries, LinearMap.mem_range, Subtype.ext_iff]
      exact ⟨fun ⟨_, ⟨⟨β, _⟩, h1⟩, h2⟩ => ⟨β, h1.trans h2⟩, fun ⟨β, hβ⟩ =>
        ⟨⟨Mod2CapProduct.coboundary S k β, by rw [hcoc]; exact Mod2CapProduct.coboundary_coboundary S k β⟩,
          ⟨⟨β, by rw [hrel k]; trivial⟩, rfl⟩, hβ⟩⟩
  exact Submodule.Quotient.equiv _ _ eZ hmap

/-- **Relative Cartan Formula** for `cupRelRight : H^p(S) × H^q(S, A) → H^{p+q}(S, A)`. -/
theorem relSq_cupRelRight_cartan (S : SSet.{u}) (A : S.Subcomplex) (p q k : ℕ)
    (x : Mod2CapProduct.Cohomology S p) (y : RelCohomology S A q) :
    relSq S A (p + q) k (cupRelRight S A x y) =
      ∑ r : Fin (k + 1),
        relCohomologyCast S A
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (cupRelRight S A (ssetSq S p r.val x) (relSq S A q (k - r.val) y)) := by
  have hcup : ∀ {a b : ℕ} (u : Mod2CapProduct.Cohomology S a) (v : RelCohomology S A b),
      cupRelRight S A u v = relCohomologySubCast (bot_sup_eq A) (a + b)
        (cupRelSup S ⊥ A ((relCohomologyBotEquiv S a).symm u) v) := by
    intro a b u v; refine Quotient.inductionOn' u fun α => Quotient.inductionOn' v fun β => ?_
    have hsub : ∀ (D : S.Subcomplex) (hD : ⊥ ⊔ A = D) (w : relCocycles S (⊥ ⊔ A) (a + b))
        (w' : relCocycles S D (a + b)), w.1 = w'.1 →
        relCohomologySubCast hD (a + b) (relCohomologyMk S (⊥ ⊔ A) (a + b) w) =
          relCohomologyMk S D (a + b) w' := by
      rintro _ rfl w w' h; rw [relCohomologySubCast_rfl]; congr 1; exact Subtype.ext h
    exact (hsub A (bot_sup_eq A) _ _ rfl).symm
  have hsq_bot : ∀ (a b : ℕ) (u : Mod2CapProduct.Cohomology S a),
      (relCohomologyBotEquiv S (a + b)).symm (ssetSq S a b u) =
        relSq S ⊥ a b ((relCohomologyBotEquiv S a).symm u) := by
    intro a b u; by_cases hba : b ≤ a
    · refine Quotient.inductionOn' u fun α => ?_
      change (relCohomologyBotEquiv S (a + b)).symm (ssetSq S a b (cohomologyMk S a α)) = _
      rw [ssetSq_mk_of_le S hba α]
      change relCohomologyMk S ⊥ (a + b) _ = relSq S ⊥ a b (relCohomologyMk S ⊥ a _)
      rw [relSq_mk_of_le S ⊥ hba]; rfl
    · rw [ssetSq_of_gt S (lt_of_not_ge hba), relSq_of_gt S ⊥ (lt_of_not_ge hba), map_zero]
  have hsq_sub : ∀ (D : S.Subcomplex) (hD : ⊥ ⊔ A = D) (n j : ℕ) (z : RelCohomology S (⊥ ⊔ A) n),
      relSq S D n j (relCohomologySubCast hD n z) =
        relCohomologySubCast hD (n + j) (relSq S (⊥ ⊔ A) n j z) := by rintro _ rfl _ _ _; rfl
  have hcast_sub : ∀ (D : S.Subcomplex) (hD : ⊥ ⊔ A = D) {m n : ℕ} (hm : m = n)
      (z : RelCohomology S (⊥ ⊔ A) m),
      relCohomologyCast S D hm (relCohomologySubCast hD m z) =
        relCohomologySubCast hD n (relCohomologyCast S (⊥ ⊔ A) hm z) := by rintro _ rfl _ _ rfl _; rfl
  rw [hcup x y, hsq_sub A (bot_sup_eq A), relSq_cupRelSup_cartan, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hcup (ssetSq S p r.val x), hcast_sub A (bot_sup_eq A), hsq_bot]

/-! ### 3. Simplicial Pair Cohomology Long Exact Sequence -/

/-- Canonical map `j^* : H^n(S, A; 𝔽₂) →ₗ H^n(S; 𝔽₂)`. -/
def relToAbs (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    RelCohomology S A n →ₗ[ZMod 2] Mod2CapProduct.Cohomology S n :=
  Submodule.mapQ (relCoboundaries S A n) (coboundaries S n)
    (LinearMap.id.restrict fun _ hα => hα.2)
    (by cases n with | zero => simp [relCoboundaries, coboundaries] | succ k => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)

lemma relToAbs_cupRelRight (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (a : Mod2CapProduct.Cohomology S p) (x : RelCohomology S A q) :
    relToAbs S A (p + q) (cupRelRight S A a x) = cup S a (relToAbs S A q x) :=
  Quotient.inductionOn' a fun _ => Quotient.inductionOn' x fun _ => rfl

lemma relSq_self_eq_cupRelRight (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) (x : RelCohomology S A n) :
    relSq S A n n x = cupRelRight S A (relToAbs S A n x) x := by
  refine Quotient.inductionOn' x fun α => ?_
  change relSq S A n n (relCohomologyMk S A n α) =
    cupRelRight S A (cohomologyMk S n ⟨α.1, α.2.2⟩) (relCohomologyMk S A n α)
  rw [relSq_mk_of_le S A (le_refl n) α, cupRelRight_mk]; congr 1; apply Subtype.ext
  simpa only [Nat.sub_self] using cupIAt_zero_eq_cochainCup S α.1 α.1

lemma relToAbs_zero_injective (S : SSet.{u}) (A : S.Subcomplex) :
    Function.Injective (relToAbs S A 0) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Quotient.inductionOn' x (fun α hα => ?_) hx
  have h0 : α.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hα :
    (⟨α.1, α.2.2⟩ : cocycles S 0) = 0)
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext h0)

/-- Exactness at `H^n(S; 𝔽₂)`: `range (j^*) = ker (i^*)`. -/
theorem pairLES_exact_at_abs (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.range (relToAbs S A n) = LinearMap.ker (Mod2CapProduct.cohomologyMap A.ι n) := by
  ext x; refine Quotient.inductionOn' x fun α => ?_; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun β hβ => ?_) hy; rw [← hβ]
    change Mod2CapProduct.cohomologyMap A.ι n (cohomologyMk S n ⟨β.1, β.2.2⟩) = 0
    rw [Mod2CapProduct.cohomologyMap_mk]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have h0 : (⟨cochainMap A.ι n β.1, by
        change Mod2CapProduct.coboundary (A : SSet.{u}) n _ = 0
        rw [← cochainMap_coboundary, show Mod2CapProduct.coboundary S n β.1 = 0 from β.2.2, map_zero]⟩ :
        cocycles (A : SSet.{u}) n) = 0 := Subtype.ext β.2.1
    rw [h0]; exact Submodule.zero_mem _
  · intro hα; change cohomologyMk (A : SSet.{u}) n ⟨cochainMap A.ι n α.1, _⟩ = 0 at hα
    rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hα
    cases n with
    | zero => exact ⟨relCohomologyMk S A 0 ⟨α.1, congrArg Subtype.val hα, α.2⟩, rfl⟩
    | succ k =>
      rcases hα with ⟨γ, hγ⟩
      have hγ' : Mod2CapProduct.coboundary (A : SSet.{u}) k γ = cochainMap A.ι (k + 1) α.1 :=
        congrArg Subtype.val hγ
      let β : Mod2Cochain S (k + 1) := α.1 + Mod2CapProduct.coboundary S k (extendZero S A k γ)
      have hβ_rel : β ∈ relCochains S A (k + 1) := by
        change cochainMap A.ι (k + 1) β = 0
        rw [map_add, cochainMap_coboundary, cochainMap_extendZero, hγ']; funext σ; exact zmod2_add_self _
      have hβ_coc : β ∈ cocycles S (k + 1) := by
        change Mod2CapProduct.coboundary S (k + 1) β = 0
        rw [map_add, show Mod2CapProduct.coboundary S (k + 1) α.1 = 0 from α.2,
          Mod2CapProduct.coboundary_coboundary, add_zero]
      refine ⟨relCohomologyMk S A (k + 1) ⟨β, hβ_rel, hβ_coc⟩, ?_⟩
      change cohomologyMk S (k + 1) ⟨β, hβ_coc⟩ = cohomologyMk S (k + 1) α
      rw [← sub_eq_zero, ← map_sub, cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨extendZero S A k γ, Subtype.ext (funext fun σ => ?_)⟩
      change Mod2CapProduct.coboundary S k (extendZero S A k γ) σ = β σ - α.1 σ
      simp only [β, Pi.add_apply, zmod2_sub_eq_add, add_comm (α.1 σ), add_assoc, zmod2_add_self, add_zero]

/-- Exactness at `H^n(A; 𝔽₂)`: `range (i^*) = ker (δ^*)`. -/
theorem pairLES_exact_at_sub (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.range (Mod2CapProduct.cohomologyMap A.ι n) = LinearMap.ker (coboundaryConnect S A n) := by
  ext y; refine Quotient.inductionOn' y fun γ => ?_; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, hx⟩; refine Quotient.inductionOn' x (fun α hα => ?_) hx; rw [← hα]
    have hdiff : extendZero S A n (cochainMap A.ι n α.1) + α.1 ∈ relCochains S A n := by
      change cochainMap A.ι n _ = 0; rw [map_add, cochainMap_extendZero]; funext σ; exact zmod2_add_self _
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
    change Mod2CapProduct.coboundary S n (extendZero S A n (cochainMap A.ι n α.1) + α.1) =
      Mod2CapProduct.coboundary S n (extendZero S A n (cochainMap A.ι n α.1))
    rw [map_add, show Mod2CapProduct.coboundary S n α.1 = 0 from α.2, add_zero]
  · intro hγ; rcases (Submodule.Quotient.mk_eq_zero _).mp hγ with ⟨β, hβ⟩
    have hβ' : Mod2CapProduct.coboundary S n β.1 = Mod2CapProduct.coboundary S n (extendZero S A n γ.1) :=
      congrArg Subtype.val hβ
    let α : Mod2Cochain S n := extendZero S A n γ.1 + β.1
    have hα : α ∈ cocycles S n := by
      change Mod2CapProduct.coboundary S n α = 0; rw [map_add, hβ']; funext σ; exact zmod2_add_self _
    refine ⟨cohomologyMk S n ⟨α, hα⟩, ?_⟩
    change cohomologyMk (A : SSet.{u}) n ⟨cochainMap A.ι n α, _⟩ = cohomologyMk (A : SSet.{u}) n γ
    congr 1; apply Subtype.ext; change cochainMap A.ι n (extendZero S A n γ.1 + β.1) = γ.1
    rw [map_add, cochainMap_extendZero, show cochainMap A.ι n β.1 = 0 from β.2, add_zero]

/-- Exactness at `H^{n+1}(S, A; 𝔽₂)`: `range (δ^*) = ker (j^*)`. -/
theorem pairLES_exact_at_rel (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.range (coboundaryConnect S A n) = LinearMap.ker (relToAbs S A (n + 1)) := by
  ext z; refine Quotient.inductionOn' z fun α => ?_; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun γ hγ => ?_) hy; rw [← hγ]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨extendZero S A n γ.1, rfl⟩
  · intro hα; rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨β, hβ⟩
    have hβ' : Mod2CapProduct.coboundary S n β = α.1 := congrArg Subtype.val hβ
    let γ : Mod2Cochain (A : SSet.{u}) n := cochainMap A.ι n β
    have hγ : γ ∈ cocycles (A : SSet.{u}) n := by
      change Mod2CapProduct.coboundary (A : SSet.{u}) n γ = 0; rw [← cochainMap_coboundary, hβ']; exact α.2.1
    refine ⟨cohomologyMk (A : SSet.{u}) n ⟨γ, hγ⟩, ?_⟩
    change relCohomologyMk S A (n + 1) ⟨Mod2CapProduct.coboundary S n (extendZero S A n γ), _⟩ =
      relCohomologyMk S A (n + 1) α
    rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hdiff : extendZero S A n γ + β ∈ relCochains S A n := by
      change cochainMap A.ι n _ = 0; rw [map_add, cochainMap_extendZero]; funext σ; exact zmod2_add_self _
    refine ⟨⟨_, hdiff⟩, Subtype.ext (funext fun σ => ?_)⟩
    change Mod2CapProduct.coboundary S n (extendZero S A n γ + β) σ =
      Mod2CapProduct.coboundary S n (extendZero S A n γ) σ - α.1 σ
    rw [map_add, Pi.add_apply, hβ', zmod2_sub_eq_add]

lemma relToAbs_natural {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ)
    (x : RelCohomology S₂ A₂ n) :
    relToAbs S₁ A₁ n (relCohomologyMap f hf n x) =
      Mod2CapProduct.cohomologyMap f n (relToAbs S₂ A₂ n x) :=
  Quotient.inductionOn' x fun _ => rfl

/-- Induced morphism of subcomplexes from a simplicial pair map. -/
def subcomplexRestrictHom {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex}
    {A₂ : S₂.Subcomplex} (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) :
    (A₁ : SSet.{u}) ⟶ (A₂ : SSet.{u}) where
  app m := TypeCat.ofHom fun σ => ⟨f.app m σ.1, hf m σ.1 σ.2⟩
  naturality _ _ g := by
    ext ⟨σ, hσ⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (f.naturality g) σ

/-- Naturality of `coboundaryConnect` under simplicial pair maps. -/
lemma coboundaryConnect_natural {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ)
    (y : Mod2CapProduct.Cohomology (A₂ : SSet.{u}) n) :
    relCohomologyMap f hf (n + 1) (coboundaryConnect S₂ A₂ n y) =
      coboundaryConnect S₁ A₁ n (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom f hf) n y) := by
  refine Quotient.inductionOn' y fun γ => ?_
  change relCohomologyMk S₁ A₁ (n + 1) ⟨cochainMap f (n + 1) (Mod2CapProduct.coboundary S₂ n (extendZero S₂ A₂ n γ.1)), _⟩ =
    relCohomologyMk S₁ A₁ (n + 1) ⟨Mod2CapProduct.coboundary S₁ n (extendZero S₁ A₁ n (cochainMap (subcomplexRestrictHom f hf) n γ.1)), _⟩
  rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hdiff : cochainMap f n (extendZero S₂ A₂ n γ.1) +
      extendZero S₁ A₁ n (cochainMap (subcomplexRestrictHom f hf) n γ.1) ∈ relCochains S₁ A₁ n := by
    rw [relCochains_mem_iff]; intro σ hσ
    change extendZero S₂ A₂ n γ.1 (f.app (op ⦋n⦌) σ) + extendZero S₁ A₁ n (cochainMap (subcomplexRestrictHom f hf) n γ.1) σ = 0
    have h1 : extendZero S₂ A₂ n γ.1 (f.app (op ⦋n⦌) σ) = γ.1 ⟨f.app (op ⦋n⦌) σ, hf _ σ hσ⟩ := dif_pos (hf _ σ hσ)
    have h2 : extendZero S₁ A₁ n (cochainMap (subcomplexRestrictHom f hf) n γ.1) σ = γ.1 ⟨f.app (op ⦋n⦌) σ, hf _ σ hσ⟩ := dif_pos hσ
    rw [h1, h2, zmod2_add_self]
  refine ⟨⟨_, hdiff⟩, Subtype.ext (funext fun σ => ?_)⟩
  change Mod2CapProduct.coboundary S₁ n (cochainMap f n (extendZero S₂ A₂ n γ.1) +
      extendZero S₁ A₁ n (cochainMap (subcomplexRestrictHom f hf) n γ.1)) σ =
    cochainMap f (n + 1) (Mod2CapProduct.coboundary S₂ n (extendZero S₂ A₂ n γ.1)) σ -
      Mod2CapProduct.coboundary S₁ n (extendZero S₁ A₁ n (cochainMap (subcomplexRestrictHom f hf) n γ.1)) σ
  rw [map_add, Pi.add_apply, cochainMap_coboundary, zmod2_sub_eq_add]

/-! ### 4. Sanity Check on `(Δ[2], ∂Δ[2])` -/

/-- Non-vacuous sanity check: `relSq_cupRelRight_cartan` applied to `1 ⌣ u₂` on `(Δ[2], ∂Δ[2])`
and exactness of the pair LES on `u₂ = δ^* [ω₁]`. -/
theorem stdSimplexTwo_relative_cartan_sanity :
    relSq (Δ[2] : SSet.{0}) ∂Δ[2] (0 + 2) 0
        (cupRelRight (Δ[2] : SSet.{0}) ∂Δ[2] (cohomologyOne (Δ[2] : SSet.{0})) stdSimplexTwoTopClass) =
      cupRelRight (Δ[2] : SSet.{0}) ∂Δ[2] (cohomologyOne (Δ[2] : SSet.{0})) stdSimplexTwoTopClass ∧
    relToAbs (Δ[2] : SSet.{0}) ∂Δ[2] 2 stdSimplexTwoTopClass = 0 := by
  refine ⟨?_, ?_⟩
  · rw [relSq_cupRelRight_cartan, Fin.sum_univ_one]; simp [ssetSq_zero, relSq_zero]
  · rw [← stdSimplexTwo_relSq_coboundaryConnect_sanity.1]
    exact LinearMap.mem_ker.mp ((pairLES_exact_at_rel (Δ[2] : SSet.{0}) ∂Δ[2] 1) ▸ ⟨_, rfl⟩)

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
