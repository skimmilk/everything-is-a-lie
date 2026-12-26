/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomologyMV
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PoincareDualityCap
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.RelativeCupSteenrod

/-!
# Cross Product, Compactly Supported Künneth Map, and Tensor Exactness over `𝔽₂`

This module constructs the mod-2 cohomological cross product and the compactly supported Künneth
comparison map together with their algebraic and functorial foundations:

1. **Cross product on `topCohomology`:** `crossProd`, graded commutativity (`cup_comm_sset`),
   associativity (`cup_assoc_sset`), multiplicativity (`crossProd_cup_crossProd`), and the
   Cartan formula (`ssetSq_cup_cartan`, `ssetSq_crossProd_cartan`).
2. **Compactly supported cross product and Künneth map:** `compactCrossProd`,
   `kunnethCompactMap`, pushforward naturality (`compactCrossProd_push`), and degree-0
   injectivity (`compactCohomologyPush_zero_injective`).
3. **Cochain-level MV compatibility & `𝔽₂`-tensor exactness:** `relCohDeltaSup_cupRelRight`,
   `relCohDeltaSup_natural_preimage`, `tensorEquivFinsupp`, and `rTensor_exact`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Kunneth

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan
open scoped BigOperators TensorProduct

/-! ### 1. Cross Product, Cup Commutativity, and Cartan Formula on `topCohomology` -/

lemma ssetCohomologyEquiv_cup (S : SSet.{0}) {p q : ℕ}
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q) :
    ssetCohomologyEquiv S (p + q) (cup S x y) =
      cohomologyCup (ssetToFaceComplex S) p q (ssetCohomologyEquiv S p x) (ssetCohomologyEquiv S q y) :=
  Quotient.inductionOn₂' x y fun α β => by
    change ssetCohomologyEquiv S (p + q) (cup S (cohomologyMk S p α) (cohomologyMk S q β)) =
      cohomologyCup (ssetToFaceComplex S) p q
        (ssetCohomologyEquiv S p (cohomologyMk S p α))
        (ssetCohomologyEquiv S q (cohomologyMk S q β))
    rw [cup_mk, ssetCohomologyEquiv_mk, ssetCohomologyEquiv_mk, ssetCohomologyEquiv_mk,
      cohomologyCup_class]
    congr 1; funext σ
    change cochainCup S α.1 β.1 σ = cupIAt (ssetToFaceComplex S) p q 0 (p + q) α.1 β.1 σ
    rw [cupIAt_zero_eq_cochainCup]

lemma ssetCohomologyEquiv_cast (S : SSet.{0}) {m n : ℕ} (h : m = n) (x : Mod2CapProduct.Cohomology S m) :
    ssetCohomologyEquiv S n (Mod2CapProduct.cohomologyCast S h x) =
      SteenrodSquares.cohomologyCast h (ssetCohomologyEquiv S m x) := by
  subst h; rfl

/-- Graded commutativity of the mod-2 cup product on `Mod2CapProduct.Cohomology`. -/
theorem cup_comm_sset (S : SSet.{0}) {p q : ℕ}
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q) :
    Mod2CapProduct.cohomologyCast S (Nat.add_comm p q) (cup S x y) = cup S y x := by
  apply (ssetCohomologyEquiv S (q + p)).injective
  rw [ssetCohomologyEquiv_cast, ssetCohomologyEquiv_cup, ssetCohomologyEquiv_cup,
    cohomologyCup_comm, SteenrodSquares.cohomologyCast_trans, SteenrodSquares.cohomologyCast_rfl]

/-- Associativity of the mod-2 cup product on `Mod2CapProduct.Cohomology`. -/
theorem cup_assoc_sset (S : SSet.{0}) {p q r : ℕ}
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q)
    (z : Mod2CapProduct.Cohomology S r) :
    Mod2CapProduct.cohomologyCast S (Nat.add_assoc p q r) (cup S (cup S x y) z) =
      cup S x (cup S y z) :=
  Quotient.inductionOn₃' x y z fun α β γ => by
    change Mod2CapProduct.cohomologyCast S (Nat.add_assoc p q r)
      (cohomologyMk S ((p + q) + r) ⟨cochainCup S (cochainCup S α.1 β.1) γ.1, _⟩) =
      cohomologyMk S (p + (q + r)) ⟨cochainCup S α.1 (cochainCup S β.1 γ.1), _⟩
    rw [cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCup_assoc S α.1 β.1 γ.1)

/-- Cartan formula for `ssetSq` on `Mod2CapProduct.Cohomology`. -/
theorem ssetSq_cup_cartan (S : SSet.{0}) (p q k : ℕ)
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q) :
    ssetSq S (p + q) k (cup S x y) =
      ∑ r : Fin (k + 1),
        Mod2CapProduct.cohomologyCast S
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (cup S (ssetSq S p r.val x) (ssetSq S q (k - r.val) y)) := by
  apply (ssetCohomologyEquiv S ((p + q) + k)).injective
  simp only [ssetSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    ssetCohomologyEquiv_cup, sq_cup_cartan, map_sum, ssetCohomologyEquiv_cast]

/-- External mod-2 cross product `H^p(X; 𝔽₂) →ₗ H^q(Y; 𝔽₂) →ₗ H^{p+q}(X × Y; 𝔽₂)` via `p₁^* a ⌣ p₂^* b`. -/
def crossProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ} :
    topCohomology X p →ₗ[ZMod 2] topCohomology Y q →ₗ[ZMod 2] topCohomology (X × Y) (p + q) where
  toFun a :=
    (cup (topSSet (X × Y)) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) p a)).comp
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) q)
  map_add' a₁ a₂ := LinearMap.ext fun b => by simp [map_add]
  map_smul' c a := LinearMap.ext fun b => by simp [map_smul]

@[simp] lemma crossProd_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}
    (a : topCohomology X p) (b : topCohomology Y q) :
    crossProd a b =
      cup (topSSet (X × Y))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) p a)
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) q b) := rfl

lemma cohomologyMap_cup_sset {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {p q : ℕ}
    (x : Mod2CapProduct.Cohomology S₂ p) (y : Mod2CapProduct.Cohomology S₂ q) :
    Mod2CapProduct.cohomologyMap f (p + q) (cup S₂ x y) =
      cup S₁ (Mod2CapProduct.cohomologyMap f p x) (Mod2CapProduct.cohomologyMap f q y) :=
  Quotient.inductionOn₂' x y fun α β =>
    congrArg (cohomologyMk S₁ (p + q)) (Subtype.ext (cochainMap_cochainCup f α.1 β.1))

lemma cohomologyCast_natural_sset {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {m n : ℕ} (h : m = n)
    (x : Mod2CapProduct.Cohomology S₂ m) :
    Mod2CapProduct.cohomologyMap f n (Mod2CapProduct.cohomologyCast S₂ h x) =
      Mod2CapProduct.cohomologyCast S₁ h (Mod2CapProduct.cohomologyMap f m x) := by subst h; rfl
lemma cup_cohomologyCast_left (S : SSet.{0}) {p₁ p₂ q : ℕ} (h : p₁ = p₂)
    (x : Mod2CapProduct.Cohomology S p₁) (y : Mod2CapProduct.Cohomology S q) :
    cup S (Mod2CapProduct.cohomologyCast S h x) y =
      Mod2CapProduct.cohomologyCast S (congrArg (· + q) h) (cup S x y) := by subst h; rfl
lemma cup_cohomologyCast_right (S : SSet.{0}) {p q₁ q₂ : ℕ} (h : q₁ = q₂)
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q₁) :
    cup S x (Mod2CapProduct.cohomologyCast S h y) =
      Mod2CapProduct.cohomologyCast S (congrArg (p + ·) h) (cup S x y) := by subst h; rfl
lemma cohomologyCast_trans_sset (S : SSet.{0}) {k l m : ℕ} (h1 : k = l) (h2 : l = m)
    (x : Mod2CapProduct.Cohomology S k) :
    Mod2CapProduct.cohomologyCast S h2 (Mod2CapProduct.cohomologyCast S h1 x) =
      Mod2CapProduct.cohomologyCast S (h1.trans h2) x := by subst h1; subst h2; rfl
lemma cohomologyCast_rfl_sset (S : SSet.{0}) {k : ℕ} (x : Mod2CapProduct.Cohomology S k) :
    Mod2CapProduct.cohomologyCast S rfl x = x := rfl
lemma cup_one_left_sset (S : SSet.{0}) {q : ℕ} (y : Mod2CapProduct.Cohomology S q) :
    Mod2CapProduct.cohomologyCast S (Nat.zero_add q) (cup S (cohomologyOne S) y) = y :=
  Quotient.inductionOn' y fun β => by
    change Mod2CapProduct.cohomologyCast S (Nat.zero_add q)
      (cohomologyMk S (0 + q) ⟨cochainCup S (cochainOne S) β.1, _⟩) = cohomologyMk S q β
    rw [cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCup_one_left S β.1)
lemma cup_one_right_sset (S : SSet.{0}) {p : ℕ} (x : Mod2CapProduct.Cohomology S p) :
    cup S x (cohomologyOne S) = x :=
  Quotient.inductionOn' x fun α => congrArg (cohomologyMk S p) (Subtype.ext (cochainCup_one_right S α.1))
lemma crossProd_one_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : ℕ}
    (a : topCohomology X p) :
    crossProd a (cohomologyOne (topSSet Y)) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) p a := by
  rw [crossProd_apply, show Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 0
      (cohomologyOne (topSSet Y)) = cohomologyOne (topSSet (X × Y)) from rfl, cup_one_right_sset]
lemma crossProd_one_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}
    (b : topCohomology Y q) :
    Mod2CapProduct.cohomologyCast (topSSet (X × Y)) (Nat.zero_add q)
      (crossProd (cohomologyOne (topSSet X)) b) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) q b := by
  rw [crossProd_apply, show Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 0
      (cohomologyOne (topSSet X)) = cohomologyOne (topSSet (X × Y)) from rfl, cup_one_left_sset]

/-- Cartan formula for the external cross product. -/
theorem ssetSq_crossProd_cartan {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q k : ℕ) (a : topCohomology X p) (b : topCohomology Y q) :
    ssetSq (topSSet (X × Y)) (p + q) k (crossProd a b) =
      ∑ r : Fin (k + 1),
        Mod2CapProduct.cohomologyCast (topSSet (X × Y))
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (crossProd (ssetSq (topSSet X) p r.val a) (ssetSq (topSSet Y) q (k - r.val) b)) := by
  rw [crossProd_apply, ssetSq_cup_cartan]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← cohomologyMap_ssetSq, ← cohomologyMap_ssetSq]; rfl

/-- Multiplicativity of cross product under cup product: `(a × b) ⌣ (c × d) = (a ⌣ c) × (b ⌣ d)`. -/
theorem crossProd_cup_crossProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q r s : ℕ} (a : topCohomology X p) (b : topCohomology Y q)
    (c : topCohomology X r) (d : topCohomology Y s) :
    Mod2CapProduct.cohomologyCast (topSSet (X × Y)) (by omega : (p + q) + (r + s) = (p + r) + (q + s))
      (cup (topSSet (X × Y)) (crossProd a b) (crossProd c d)) =
      crossProd (cup (topSSet X) a c) (cup (topSSet Y) b d) := by
  let S := topSSet (X × Y)
  let p₁ : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
  let p₂ : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  let a' := Mod2CapProduct.cohomologyMap (topSSetMap p₁) p a
  let b' := Mod2CapProduct.cohomologyMap (topSSetMap p₂) q b
  let c' := Mod2CapProduct.cohomologyMap (topSSetMap p₁) r c
  let d' := Mod2CapProduct.cohomologyMap (topSSetMap p₂) s d
  have h1 : Mod2CapProduct.cohomologyCast S (by omega : (p + q) + (r + s) = p + ((q + r) + s))
      (cup S (cup S a' b') (cup S c' d')) = cup S a' (cup S (cup S b' c') d') := by
    have ha := cup_assoc_sset S a' b' (cup S c' d')
    have hb := cup_assoc_sset S b' c' d'
    have hstep := congrArg (Mod2CapProduct.cohomologyCast S (by omega : p + (q + (r + s)) = p + ((q + r) + s))) ha
    rw [cohomologyCast_trans_sset] at hstep
    rw [hstep, ← hb, cup_cohomologyCast_right, cohomologyCast_trans_sset, cohomologyCast_rfl_sset]
  have h2 : cup S b' c' = Mod2CapProduct.cohomologyCast S (Nat.add_comm r q) (cup S c' b') := by
    rw [← cup_comm_sset S b' c', cohomologyCast_trans_sset, cohomologyCast_rfl_sset]
  have h3 : Mod2CapProduct.cohomologyCast S (by omega : p + ((q + r) + s) = (p + r) + (q + s))
      (cup S a' (cup S (cup S b' c') d')) = cup S (cup S a' c') (cup S b' d') := by
    rw [h2, cup_cohomologyCast_left, cup_cohomologyCast_right, cohomologyCast_trans_sset]
    have ha1 := cup_assoc_sset S c' b' d'
    have ha2 := cup_assoc_sset S a' c' (cup S b' d')
    have h4 : Mod2CapProduct.cohomologyCast S (by omega : p + ((r + q) + s) = p + (r + (q + s)))
        (cup S a' (cup S (cup S c' b') d')) = cup S a' (cup S c' (cup S b' d')) := by
      rw [← ha1, cup_cohomologyCast_right]
    calc Mod2CapProduct.cohomologyCast S (by omega : p + ((r + q) + s) = (p + r) + (q + s))
          (cup S a' (cup S (cup S c' b') d'))
        = Mod2CapProduct.cohomologyCast S (Nat.add_assoc p r (q + s)).symm
            (Mod2CapProduct.cohomologyCast S (by omega : p + ((r + q) + s) = p + (r + (q + s)))
              (cup S a' (cup S (cup S c' b') d'))) := by rw [cohomologyCast_trans_sset]
      _ = Mod2CapProduct.cohomologyCast S (Nat.add_assoc p r (q + s)).symm
            (cup S a' (cup S c' (cup S b' d'))) := by rw [h4]
      _ = cup S (cup S a' c') (cup S b' d') := by
            rw [← ha2, cohomologyCast_trans_sset, cohomologyCast_rfl_sset]
  rw [crossProd_apply, crossProd_apply, crossProd_apply, cohomologyMap_cup_sset, cohomologyMap_cup_sset]
  calc Mod2CapProduct.cohomologyCast S (by omega : (p + q) + (r + s) = (p + r) + (q + s))
        (cup S (cup S a' b') (cup S c' d'))
      = Mod2CapProduct.cohomologyCast S (by omega : p + ((q + r) + s) = (p + r) + (q + s))
          (Mod2CapProduct.cohomologyCast S (by omega : (p + q) + (r + s) = p + ((q + r) + s))
            (cup S (cup S a' b') (cup S c' d'))) := by rw [cohomologyCast_trans_sset]
    _ = cup S (cup S a' c') (cup S b' d') := by rw [h1, h3]

/-! ### 2. Compactly Supported Cross Product and `kunnethCompactMap` -/

section CompactCrossProd

variable {M : Type} [TopologicalSpace M]

/-- Projection `(U ×ˢ univ : Set (M × Y)) → U`. -/
def prodOpenFst {Y : Type} [TopologicalSpace Y] (U : Set M) :
    C(↥(U ×ˢ (Set.univ : Set Y)), ↥U) :=
  ⟨fun p => ⟨p.1.1, p.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- Projection `(U ×ˢ univ : Set (M × Y)) → Y`. -/
def prodOpenSnd {Y : Type} [TopologicalSpace Y] (U : Set M) :
    C(↥(U ×ˢ (Set.univ : Set Y)), Y) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- Compact product `K × Y` inside `U × Y` for compact `Y`. -/
def compactProd {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {U : Set M} (K : CompactIn U) :
    CompactIn (U ×ˢ (Set.univ : Set Y)) :=
  ⟨K.1 ×ˢ Set.univ, K.2.1.prod isCompact_univ, Set.prod_mono K.2.2 Set.Subset.rfl⟩

lemma uCompl_compactProd_mapsTo {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {U : Set M} (K : CompactIn U) :
    Set.MapsTo (prodOpenFst (Y := Y) U) (uCompl (U ×ˢ (Set.univ : Set Y)) (compactProd K)) (uCompl U K) :=
  fun _ hp hK => hp ⟨hK, trivial⟩

lemma uCompl_compactProd_preimage {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {U : Set M} (K : CompactIn U) :
    uCompl (U ×ˢ (Set.univ : Set Y)) (compactProd K) = (prodOpenFst (Y := Y) U) ⁻¹' (uCompl U K) := by
  ext ⟨⟨x, y⟩, hx, _⟩; simp [uCompl, compactProd, prodOpenFst]

/-- Relative cross product `H^p(U, U \ K) →ₗ H^q(Y) →ₗ H^{p+q}(U × Y, (U \ K) × Y)` using `cupRelRight`. -/
def relCrossProdRight {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {U : Set M} (K : CompactIn U) {p q : ℕ} :
    topRelCohomology ↥U (uCompl U K) p →ₗ[ZMod 2] topCohomology Y q →ₗ[ZMod 2]
      topRelCohomology ↥(U ×ˢ (Set.univ : Set Y)) (uCompl (U ×ˢ (Set.univ : Set Y)) (compactProd K)) (p + q) where
  toFun α :=
    { toFun := fun β =>
        relCohomologyCast _ _ (Nat.add_comm q p)
          (cupRelRight (topSSet _) (subspaceSubcomplex _ _)
            (Mod2CapProduct.cohomologyMap (topSSetMap (prodOpenSnd (Y := Y) U)) q β)
            (topRelCohomologyMap (prodOpenFst (Y := Y) U) (uCompl_compactProd_mapsTo K) p α))
      map_add' := fun β₁ β₂ => by simp [map_add]
      map_smul' := fun c β => by simp [map_smul] }
  map_add' α₁ α₂ := LinearMap.ext fun β => by simp [map_add]
  map_smul' c α := LinearMap.ext fun β => by simp [map_smul]

lemma relCrossProdRight_natural_res {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {U : Set M} {K₁ K₂ : CompactIn U} (h : K₁ ≤ K₂) {p q : ℕ}
    (α : topRelCohomology ↥U (uCompl U K₁) p) (β : topCohomology Y q) :
    compactRes (U ×ˢ (Set.univ : Set Y)) (p + q) (compactProd K₁) (compactProd K₂)
        (show compactProd K₁ ≤ compactProd K₂ from Set.prod_mono h Set.Subset.rfl)
        (relCrossProdRight K₁ α β) =
      relCrossProdRight K₂ (compactRes U p K₁ K₂ h α) β := by
  let hP : compactProd (Y := Y) K₁ ≤ compactProd K₂ := Set.prod_mono h Set.Subset.rfl
  dsimp only [relCrossProdRight, compactRes, LinearMap.coe_mk, AddHom.coe_mk]
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (uCompl _ (compactProd K₁)) k),
      topRelCohomologyMap (ContinuousMap.id _) (uCompl_mapsTo (U ×ˢ (Set.univ : Set Y)) hP) l
        (relCohomologyCast _ _ hk z) =
      relCohomologyCast _ _ hk
        (topRelCohomologyMap (ContinuousMap.id _) (uCompl_mapsTo (U ×ˢ (Set.univ : Set Y)) hP) k z) := by
    rintro _ _ rfl _; rfl
  rw [hcast, ThomCohomology.topRelCohomologyMap_cupRelRight]
  congr 1; apply congrArg₂ (fun a b => cupRelRight _ _ a b)
  · refine Quotient.inductionOn' β fun γ => congrArg (cohomologyMk _ q) (Subtype.ext rfl)
  · refine Quotient.inductionOn' α fun γ => congrArg (relCohomologyMk _ _ p) (Subtype.ext rfl)

private def compactCrossProdWith {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (U : Set M) {p q : ℕ} (β : topCohomology Y q) :
    CompactCohomology U p →ₗ[ZMod 2] CompactCohomology (U ×ˢ (Set.univ : Set Y)) (p + q) :=
  Module.DirectLimit.lift (ZMod 2) (CompactIn U)
    (fun K => topRelCohomology ↥U (uCompl U K) p) (compactRes U p)
    (fun K => (compactCohomologyOf (U ×ˢ (Set.univ : Set Y)) (p + q) (compactProd K)).comp
      ((relCrossProdRight (Y := Y) K).flip β))
    (fun K₁ K₂ h α => by
      have hP : compactProd (Y := Y) K₁ ≤ compactProd K₂ := Set.prod_mono h Set.Subset.rfl
      change compactCohomologyOf _ (p + q) (compactProd K₂) (relCrossProdRight K₂ (compactRes U p K₁ K₂ h α) β) =
        compactCohomologyOf _ (p + q) (compactProd K₁) (relCrossProdRight K₁ α β)
      rw [← relCrossProdRight_natural_res h α β, compactCohomologyOf_res hP])

/-- Compactly supported cross product `H^p_c(U; 𝔽₂) →ₗ H^q(Y; 𝔽₂) →ₗ H^{p+q}_c(U × Y; 𝔽₂)`. -/
def compactCrossProd (U : Set M) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] {p q : ℕ} :
    CompactCohomology U p →ₗ[ZMod 2] topCohomology Y q →ₗ[ZMod 2]
      CompactCohomology (U ×ˢ (Set.univ : Set Y)) (p + q) :=
  LinearMap.flip
    { toFun := compactCrossProdWith U
      map_add' := fun β₁ β₂ => LinearMap.ext fun x => by
        obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U p x
        change compactCrossProdWith U (β₁ + β₂) (compactCohomologyOf U p K α) =
          compactCrossProdWith U β₁ (compactCohomologyOf U p K α) +
            compactCrossProdWith U β₂ (compactCohomologyOf U p K α)
        simp only [compactCrossProdWith, compactCohomologyOf, Module.DirectLimit.lift_of,
          LinearMap.comp_apply, LinearMap.flip_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c β => LinearMap.ext fun x => by
        obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U p x
        change compactCrossProdWith U (c • β) (compactCohomologyOf U p K α) =
          c • compactCrossProdWith U β (compactCohomologyOf U p K α)
        simp only [compactCrossProdWith, compactCohomologyOf, Module.DirectLimit.lift_of,
          LinearMap.comp_apply, LinearMap.flip_apply, map_smul, LinearMap.smul_apply] }

@[simp] lemma compactCrossProd_of (U : Set M) {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {p q : ℕ} (K : CompactIn U) (α : topRelCohomology ↥U (uCompl U K) p) (β : topCohomology Y q) :
    compactCrossProd U Y (compactCohomologyOf U p K α) β =
      compactCohomologyOf (U ×ˢ (Set.univ : Set Y)) (p + q) (compactProd K) (relCrossProdRight K α β) := by
  change compactCrossProdWith U β (compactCohomologyOf U p K α) = _
  dsimp only [compactCrossProdWith, compactCohomologyOf]
  exact Module.DirectLimit.lift_of _ _ _

/-- Compactly supported Künneth domain `∏_{i=0}^n H^i_c(U; 𝔽₂) ⊗ H^{n-i}(Y; 𝔽₂)`. -/
abbrev KunnethCompactDomain (U : Set M) (Y : Type) [TopologicalSpace Y] (n : ℕ) : Type :=
  ∀ i : Fin (n + 1), CompactCohomology U i.val ⊗[ZMod 2] topCohomology Y (n - i.val)

/-- Degree-cast linear equivalence on `CompactCohomology W`. -/
def compactCohomologyCast {W : Set M} {m n : ℕ} (h : m = n) :
    CompactCohomology W m ≃ₗ[ZMod 2] CompactCohomology W n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

/-- Set-equality transport on `CompactCohomology`. -/
def compactCohomologyCastSet {W₁ W₂ : Set M} (h : W₁ = W₂) (k : ℕ) :
    CompactCohomology W₁ k ≃ₗ[ZMod 2] CompactCohomology W₂ k := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

@[simp] lemma compactCohomologyCast_rfl {W : Set M} {n : ℕ} (x : CompactCohomology W n) :
    compactCohomologyCast rfl x = x := rfl

/-- Compactly supported Künneth map `∏_{i=0}^n (H^i_c(U) ⊗ H^{n-i}(Y)) →ₗ H^n_c(U × Y)`. -/
def kunnethCompactMap (U : Set M) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] (n : ℕ) :
    KunnethCompactDomain U Y n →ₗ[ZMod 2] CompactCohomology (U ×ˢ (Set.univ : Set Y)) n where
  toFun f := ∑ i : Fin (n + 1),
    compactCohomologyCast (by have := i.isLt; omega : i.val + (n - i.val) = n)
      (TensorProduct.lift (compactCrossProd U Y (p := i.val) (q := n - i.val)) (f i))
  map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Compatibility of `compactCrossProd` with extension-by-zero pushforward `compactCohomologyPush`. -/
theorem compactCrossProd_push [T2Space M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) {p q : ℕ}
    (x : CompactCohomology U p) (β : topCohomology Y q) :
    compactCrossProd V Y (compactCohomologyPush hU hUV p x) β =
      compactCohomologyPush (hU.prod isOpen_univ) (Set.prod_mono hUV Set.Subset.rfl) (p + q)
        (compactCrossProd U Y x β) := by
  obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U p x
  rw [compactCohomologyPush_of, compactCrossProd_of, compactCrossProd_of, compactCohomologyPush_of]
  let KV : CompactIn V := ⟨K.1, K.2.1, K.2.2.trans hUV⟩
  let hUVp : U ×ˢ (Set.univ : Set Y) ⊆ V ×ˢ (Set.univ : Set Y) := Set.prod_mono hUV Set.Subset.rfl
  let eU := openInclRelCohomologyEquiv hU hUV K p
  let eP := openInclRelCohomologyEquiv (hU.prod isOpen_univ) hUVp (compactProd K) (p + q)
  have hKP : (⟨(compactProd K).1, (compactProd K).2.1, (compactProd K).2.2.trans hUVp⟩ :
      CompactIn (V ×ˢ (Set.univ : Set Y))) = compactProd KV := rfl
  change compactCohomologyOf (V ×ˢ (Set.univ : Set Y)) (p + q) (compactProd KV)
      (relCrossProdRight KV (eU.symm α) β) =
    compactCohomologyOf (V ×ˢ (Set.univ : Set Y)) (p + q) (compactProd KV)
      (eP.symm (relCrossProdRight K α β))
  congr 1; apply eP.injective; rw [LinearEquiv.apply_symm_apply]
  change topRelCohomologyMap (openIncl hUVp) (uCompl_openIncl_mapsTo hUVp (compactProd K)) (p + q)
      (relCrossProdRight KV (eU.symm α) β) = relCrossProdRight K α β
  dsimp only [relCrossProdRight, LinearMap.coe_mk, AddHom.coe_mk]
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (uCompl (V ×ˢ (Set.univ : Set Y)) ⟨(compactProd K).1, (compactProd K).2.1, (compactProd K).2.2.trans hUVp⟩) k),
      topRelCohomologyMap (openIncl hUVp) (uCompl_openIncl_mapsTo hUVp (compactProd K)) l
        (relCohomologyCast _ _ hk z) =
      relCohomologyCast _ _ hk
        (topRelCohomologyMap (openIncl hUVp) (uCompl_openIncl_mapsTo hUVp (compactProd K)) k z) := by
    rintro _ _ rfl _; rfl
  change topRelCohomologyMap (openIncl hUVp) (uCompl_openIncl_mapsTo hUVp (compactProd K)) (p + q)
      (relCohomologyCast _ _ (Nat.add_comm q p)
        (cupRelRight (topSSet _) (subspaceSubcomplex _ (uCompl (V ×ˢ (Set.univ : Set Y)) ⟨(compactProd K).1, (compactProd K).2.1, (compactProd K).2.2.trans hUVp⟩))
          (Mod2CapProduct.cohomologyMap (topSSetMap (prodOpenSnd (Y := Y) V)) q β)
          (topRelCohomologyMap (prodOpenFst (Y := Y) V) (uCompl_compactProd_mapsTo KV) p (eU.symm α)))) = _
  rw [hcast]; congr 1
  refine (ThomCohomology.topRelCohomologyMap_cupRelRight (openIncl hUVp)
      (uCompl_openIncl_mapsTo hUVp (compactProd K)) _ _).trans ?_
  apply congrArg₂ (fun a b => cupRelRight _ _ a b)
  · refine Quotient.inductionOn' β fun γ => congrArg (cohomologyMk _ q) (Subtype.ext rfl)
  · have hcomm : topRelCohomologyMap (openIncl hUVp) (uCompl_openIncl_mapsTo hUVp (compactProd K)) p
        (topRelCohomologyMap (prodOpenFst (Y := Y) V) (uCompl_compactProd_mapsTo KV) p (eU.symm α)) =
        topRelCohomologyMap (prodOpenFst (Y := Y) U) (uCompl_compactProd_mapsTo K) p
          (eU (eU.symm α)) :=
      Quotient.inductionOn' (eU.symm α) fun _ => rfl
    rw [hcomm, LinearEquiv.apply_symm_apply]

/-- Extension-by-zero in degree `0` is injective on compactly supported cohomology. -/
theorem compactCohomologyPush_zero_injective [T2Space M] {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) :
    Function.Injective (compactCohomologyPush hU hUV 0) := by
  have h0 : ∀ z : CompactCohomology U 0, compactCohomologyPush hU hUV 0 z = 0 → z = 0 := by
    intro z hz
    obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U 0 z
    rw [compactCohomologyPush_of, compactCohomologyOf_eq_zero_iff] at hz
    obtain ⟨K', hKK', hres⟩ := hz
    have hβ0 : (openInclRelCohomologyEquiv hU hUV K 0).symm α = 0 := by
      refine Quotient.inductionOn' ((openInclRelCohomologyEquiv hU hUV K 0).symm α) (fun β hβ => ?_) hres
      have h0' : β.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hβ)
      exact congrArg (relCohomologyMk _ _ 0) (Subtype.ext h0')
    have hα0 : α = 0 := (openInclRelCohomologyEquiv hU hUV K 0).symm.injective (hβ0.trans (map_zero _).symm)
    rw [hα0, map_zero]
  intro z₁ z₂ hz
  have hself : ∀ w : CompactCohomology U 0, w + w = 0 := fun w => by
    have := congrArg (· • w) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this
  have hsum : z₁ + z₂ = 0 := h0 (z₁ + z₂) (by
    rw [map_add, hz]
    have := congrArg (· • compactCohomologyPush hU hUV 0 z₂) (show (1 : ZMod 2) + 1 = 0 by decide)
    simpa [add_smul] using this)
  calc z₁ = z₁ + (z₂ + z₂) := by rw [hself, add_zero]
    _ = (z₁ + z₂) + z₂ := (add_assoc z₁ z₂ z₂).symm
    _ = z₂ := by rw [hsum, zero_add]

/-! ### 3. Cochain MV Compatibility and Exactness of Tensoring over `𝔽₂` -/

/-- `relCohDeltaSup` commutes with `cupRelRight` by an absolute class `b ∈ H^q(X; 𝔽₂)`. -/
theorem relCohDeltaSup_cupRelRight {X : Type} [TopologicalSpace X] (A B : Set X) {p q : ℕ}
    (b : topCohomology X q) (a : topRelCohomology X (A ∩ B) p) :
    relCohDeltaSup A B (q + p) (cupRelRight (topSSet X) (subspaceSubcomplex X (A ∩ B)) b a) =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B)
        (Nat.add_assoc q p 1).symm
        (cupRelRight (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) b
          (relCohDeltaSup A B p a)) := by
  refine Quotient.inductionOn₂' b a fun β α => ?_
  have hmem : cochainCup (topSSet X) β.1 (cochainSplitA A p α.1) +
      cochainSplitA A (q + p) (cochainCup (topSSet X) β.1 α.1) ∈
      relCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (q + p) := by
    rw [ThomCohomology.relCochains_sup]
    refine ⟨Submodule.add_mem _
        (cochainCup_mem_relCochains_right _ _ β.1 (cochainSplitA_mem A p α.1))
        (cochainSplitA_mem A (q + p) _), ?_⟩
    have hEqB : cochainCup (topSSet X) β.1 (cochainSplitA A p α.1) +
        cochainSplitA A (q + p) (cochainCup (topSSet X) β.1 α.1) =
        cochainCup (topSSet X) β.1 (cochainSplitB A p α.1) +
        cochainSplitB A (q + p) (cochainCup (topSSet X) β.1 α.1) := by
      have h1 : cochainCup (topSSet X) β.1 (cochainSplitA A p α.1) +
          cochainCup (topSSet X) β.1 (cochainSplitB A p α.1) =
          cochainCup (topSSet X) β.1 α.1 := by rw [← map_add, cochainSplit_add]
      have h2 := cochainSplit_add A (q + p) (cochainCup (topSSet X) β.1 α.1)
      funext σ
      have s1 := congrFun h1 σ; have s2 := congrFun h2 σ
      simp only [Pi.add_apply] at s1 s2 ⊢
      exact PoincareDuality.zmod2_eq_of_add_eq_zero (by
        calc _ = (cochainCup (topSSet X) β.1 (cochainSplitA A p α.1) σ +
                  cochainCup (topSSet X) β.1 (cochainSplitB A p α.1) σ) +
                 (cochainSplitA A (q + p) (cochainCup (topSSet X) β.1 α.1) σ +
                  cochainSplitB A (q + p) (cochainCup (topSSet X) β.1 α.1) σ) := by ring
          _ = cochainCup (topSSet X) β.1 α.1 σ + cochainCup (topSSet X) β.1 α.1 σ := by rw [s1, s2]
          _ = 0 := Mod2CapProduct.zmod2_add_self _)
    rw [hEqB]
    exact Submodule.add_mem _
      (cochainCup_mem_relCochains_right _ _ β.1 (cochainSplitB_mem α.2.1))
      (cochainSplitB_mem (cochainCup_mem_relCochains_right _ _ β.1 α.2.1))
  rw [← sub_eq_zero]
  change relCohomologyMk _ _ ((q + p) + 1) _ -
      relCohomologyCast _ _ (Nat.add_assoc q p 1).symm (relCohomologyMk _ _ (q + (p + 1)) _) = 0
  rw [relCohomologyCast_mk, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hmem⟩, Subtype.ext (funext fun σ => ?_)⟩
  change Mod2CapProduct.coboundary (topSSet X) (q + p)
      (cochainCup (topSSet X) β.1 (cochainSplitA A p α.1) +
       cochainSplitA A (q + p) (cochainCup (topSSet X) β.1 α.1)) σ =
    Mod2CapProduct.coboundary (topSSet X) (q + p) (cochainSplitA A (q + p) (cochainCup (topSSet X) β.1 α.1)) σ -
    cochainCast (topSSet X) (Nat.add_assoc q p 1).symm
      (cochainCup (topSSet X) β.1 (Mod2CapProduct.coboundary (topSSet X) p (cochainSplitA A p α.1))) σ
  rw [map_add, coboundary_cochainCup, show Mod2CapProduct.coboundary (topSSet X) q β.1 = 0 from β.2,
    map_zero, LinearMap.zero_apply, map_zero, zero_add, Pi.add_apply,
    Mod2CapProduct.zmod2_sub_eq_add, add_comm, cochainCast_refl]

/-- `relCohDeltaSup` is natural under continuous maps pulling back both subsets by preimage. -/
lemma relCohDeltaSup_natural_preimage {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (f : C(X₁, X₂)) (A B : Set X₂) (k : ℕ) (a : topRelCohomology X₂ (A ∩ B) k) :
    relCohDeltaSup (f ⁻¹' A) (f ⁻¹' B) k
        (topRelCohomologyMap (A := f ⁻¹' A ∩ f ⁻¹' B) (B := A ∩ B) f (fun _ h => h) k a) =
      relCohMapSSet (topSSetMap f)
        (A₁ := subspaceSubcomplex X₁ (f ⁻¹' A) ⊔ subspaceSubcomplex X₁ (f ⁻¹' B))
        (A₂ := subspaceSubcomplex X₂ A ⊔ subspaceSubcomplex X₂ B)
        (fun _ _ h => h.elim (fun h1 => Or.inl fun _ ⟨t, ht⟩ => ht ▸ h1 ⟨t, rfl⟩)
          (fun h2 => Or.inr fun _ ⟨t, ht⟩ => ht ▸ h2 ⟨t, rfl⟩)) (k + 1)
        (relCohDeltaSup A B k a) := by
  classical
  refine Quotient.inductionOn' a fun α => congrArg (relCohomologyMk _ _ (k + 1)) (Subtype.ext ?_)
  change Mod2CapProduct.coboundary (topSSet X₁) k (cochainSplitA (f ⁻¹' A) k (cochainMap (topSSetMap f) k α.1)) =
    cochainMap (topSSetMap f) (k + 1) (Mod2CapProduct.coboundary (topSSet X₂) k (cochainSplitA A k α.1))
  rw [cochainMap_coboundary]; congr 1; funext σ
  have hiff : σ ∈ (subspaceSubcomplex X₁ (f ⁻¹' A)).obj (op ⦋k⦌) ↔
      (topSSetMap f).app (op ⦋k⦌) σ ∈ (subspaceSubcomplex X₂ A).obj (op ⦋k⦌) :=
    ⟨fun h _ ⟨t, ht⟩ => ht ▸ h ⟨t, rfl⟩, fun h _ ⟨t, ht⟩ => ht ▸ h ⟨t, rfl⟩⟩
  change (if σ ∈ (subspaceSubcomplex X₁ (f ⁻¹' A)).obj (op ⦋k⦌) then 0 else α.1 ((topSSetMap f).app _ σ)) =
    if (topSSetMap f).app (op ⦋k⦌) σ ∈ (subspaceSubcomplex X₂ A).obj (op ⦋k⦌) then 0 else α.1 ((topSSetMap f).app _ σ)
  by_cases h : σ ∈ (subspaceSubcomplex X₁ (f ⁻¹' A)).obj (op ⦋k⦌)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- Choosing a basis `b : Basis ι 𝔽₂ V` identifies `N ⊗[𝔽₂] V ≃ₗ[𝔽₂] (ι →₀ N)`. -/
def tensorEquivFinsupp {ι V N : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommMonoid N] [Module (ZMod 2) N] (b : Module.Basis ι (ZMod 2) V) :
    (N ⊗[ZMod 2] V) ≃ₗ[ZMod 2] (ι →₀ N) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun n =>
          { toFun := fun v => Finsupp.mapRange (fun c : ZMod 2 => c • n) (zero_smul _ _) (b.repr v)
            map_add' := fun v₁ v₂ => by ext i; simp [add_smul]
            map_smul' := fun r v => by ext i; simp [mul_smul] }
        map_add' := fun n₁ n₂ => LinearMap.ext fun v => by ext i; simp [smul_add]
        map_smul' := fun r n => LinearMap.ext fun v => by
          ext i
          change (b.repr v i) • (r • n) = r • ((b.repr v i) • n)
          rw [smul_comm] })
    (Finsupp.lsum (ZMod 2) fun i =>
      { toFun := fun n => n ⊗ₜ[ZMod 2] b i
        map_add' := fun n₁ n₂ => TensorProduct.add_tmul n₁ n₂ (b i)
        map_smul' := fun r n => TensorProduct.smul_tmul' r n (b i) })
    (LinearMap.ext fun f => by
      classical
      refine Finsupp.induction_linear f (by simp) (fun _ _ h1 h2 => by simp [map_add, h1, h2]) fun i n => ?_
      change TensorProduct.lift _ (Finsupp.lsum (ZMod 2) _ (Finsupp.single i n)) = Finsupp.single i n
      rw [Finsupp.lsum_single]
      change Finsupp.mapRange (fun c : ZMod 2 => c • n) (zero_smul _ _) (b.repr (b i)) = Finsupp.single i n
      rw [b.repr_self]; ext j
      rw [Finsupp.mapRange_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hij <;> simp)
    (TensorProduct.ext' fun n v => by
      change Finsupp.lsum (ZMod 2) _ (Finsupp.mapRange (fun c : ZMod 2 => c • n) (zero_smul _ _) (b.repr v)) = n ⊗ₜ v
      have hv : (b.repr v).sum (fun i c => c • b i) = v := by
        simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr v
      conv_rhs => rw [← hv]
      rw [Finsupp.sum, TensorProduct.tmul_sum, Finsupp.lsum_apply, Finsupp.sum]
      rw [Finset.sum_subset Finsupp.support_mapRange (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi]; simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((b.repr v i) • n) ⊗ₜ[ZMod 2] b i = n ⊗ₜ[ZMod 2] ((b.repr v i) • b i)
      exact TensorProduct.smul_tmul _ _ _)

lemma tensorEquivFinsupp_natural {ι V N₁ N₂ : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommMonoid N₁] [Module (ZMod 2) N₁] [AddCommMonoid N₂] [Module (ZMod 2) N₂]
    (b : Module.Basis ι (ZMod 2) V) (h : N₁ →ₗ[ZMod 2] N₂) (x : N₁ ⊗[ZMod 2] V) :
    tensorEquivFinsupp b (h.rTensor V x) = Finsupp.mapRange.linearMap h (tensorEquivFinsupp b x) := by
  refine TensorProduct.induction_on x (by simp) (fun n v => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  ext i
  simp [tensorEquivFinsupp, Finsupp.mapRange.linearMap_apply, map_smul]

/-- Over the field `𝔽₂`, tensoring an exact sequence of vector spaces with any `V` preserves exactness. -/
theorem rTensor_exact {A B C V : Type*}
    [AddCommMonoid A] [Module (ZMod 2) A] [AddCommMonoid B] [Module (ZMod 2) B]
    [AddCommMonoid C] [Module (ZMod 2) C] [AddCommGroup V] [Module (ZMod 2) V]
    (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (hex : LinearMap.ker g = LinearMap.range f) :
    LinearMap.ker (g.rTensor V) = LinearMap.range (f.rTensor V) := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod 2) V
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hx
    have hx' : Finsupp.mapRange.linearMap g (tensorEquivFinsupp b x) = 0 := by
      rw [← tensorEquivFinsupp_natural b g x, hx, map_zero]
    have hcoord : ∀ i, ∃ a : A, f a = (tensorEquivFinsupp b x) i := fun i => by
      have hi : g ((tensorEquivFinsupp b x) i) = 0 := by
        simpa [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] using DFunLike.congr_fun hx' i
      change (tensorEquivFinsupp b x) i ∈ LinearMap.range f
      rw [← hex]; exact hi
    choose a ha using hcoord
    let yF := Finsupp.onFinset (tensorEquivFinsupp b x).support
      (fun i => if i ∈ (tensorEquivFinsupp b x).support then a i else 0)
      (fun i hi => by by_contra hni; simp [hni] at hi)
    refine ⟨(tensorEquivFinsupp b).symm yF, (tensorEquivFinsupp b).injective ?_⟩
    rw [tensorEquivFinsupp_natural b f, LinearEquiv.apply_symm_apply]
    ext i; simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, yF, Finsupp.onFinset_apply]
    split_ifs with hi
    · exact ha i
    · rw [map_zero]; exact (Finsupp.notMem_support_iff.mp hi).symm
  · rintro ⟨a, rfl⟩
    apply (tensorEquivFinsupp b).injective; rw [map_zero, tensorEquivFinsupp_natural b g, tensorEquivFinsupp_natural b f]
    ext i; simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.zero_apply]
    exact LinearMap.mem_ker.mp (hex.symm ▸ ⟨(tensorEquivFinsupp b a) i, rfl⟩)

end CompactCrossProd

end

end SymmetryPhysics.Topology.GeometricBordism.Kunneth
