/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ThomFreeAModule
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.GrassmannianFullCohomology
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.RelativeSteenrodAction

/-!
# Geometric Free `𝒜`-Module Structure on `H^{*+k}(MO(k, N), *; 𝔽₂)`

Connects the algebraic Thom `𝒜`-module `thomSWAModule k` (`𝔽₂[w₁, …, w_k] · U`) to the geometric
relative mod-2 cohomology `shiftedRelAModule (MO k N) {moBase k N} k` of the tautological Thom
space `MO(k, N) = Th(γ_k → Gr_k(ℝ^N))`:

1. **Flag-manifold Steenrod compatibility (`ringSq_evalOrthoFlagsRing`):** on `OrthoFlags k N`,
   `ringSq` intertwines the polynomial Steenrod action `sqPolyOp` with `evalOrthoFlagsRing`.
2. **Geometric Thom `𝒜`-module homomorphism (`thomSWToMO`, `thomSWToMO_bijective`):** composing
   `swPolyMapDeg` with the Thom isomorphism `moThomIso` intertwines the twisted Cartan `𝒜`-action
   on `thomSWAModule k` with `topRelSteenrodAct` on `MO(k, N)`, and is bijective for `d < N - k`.
3. **Free `𝒜`-module theorem for `MO(k, N)` (`moFreeAModuleHom`, `moFreeAModuleHom_bijective`):**
   composing with `freeToThomSW k` gives `AHom freeNonDyadicAModule (shiftedRelAModule (MO k N) {moBase k N} k)`,
   bijective in every degree `d` with `d ≤ k` and `d < N - k`.
4. **Non-dyadic `𝒜`-basis (`moBasisClass`, `moCohomology_unique_free_expansion`):** the classes
   `moBasisClass k N ω ∈ H^{k + |ω|}(MO(k, N), *; 𝔽₂)` freely generate `H^{*+k}(MO(k, N), *; 𝔽₂)`
   over `𝒜` in the stable range.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. General `AHom` Constructor from `actSq` Compatibility -/

/-- Any graded `𝔽₂`-linear family commuting with `actSq i` for all `i : ℕ` is a full `AHom`. -/
def ahomOfActSq {M N : GradedAModule} (f : ∀ t, M.carrier t →ₗ[ZMod 2] N.carrier t)
    (hsq : ∀ i q (x : M.carrier q), f (q + i) (M.actSq i q x) = N.actSq i q (f q x)) :
    AHom M N where
  toFun := f
  map_actA := by
    have hcast : ∀ {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : M.carrier t₁),
        f t₂ (M.castDeg h x) = N.castDeg h (f t₁ x) := by rintro _ _ rfl _; rfl
    have hmon : ∀ (I : List ℕ) (q : ℕ) (x : M.carrier q),
        f (q + I.sum) (M.actA I.sum q ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ x) =
          N.actA I.sum q ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ (f q x) := by
      intro I; induction I with
      | nil =>
        intro q x
        have hM1 : M.actA 0 q ⟨sqMonomial [], sqMonomial_mem_steenrodDeg []⟩ x = x :=
          (M.actA_eq_of_val_eq (b := ⟨1, one_mem_steenrodDeg⟩) sqMonomial_nil x).trans (M.actA_one q x)
        have hN1 : N.actA 0 q ⟨sqMonomial [], sqMonomial_mem_steenrodDeg []⟩ (f q x) = f q x :=
          (N.actA_eq_of_val_eq (b := ⟨1, one_mem_steenrodDeg⟩) sqMonomial_nil (f q x)).trans (N.actA_one q (f q x))
        change f q (M.actA 0 q ⟨sqMonomial [], sqMonomial_mem_steenrodDeg []⟩ x) =
          N.actA 0 q ⟨sqMonomial [], sqMonomial_mem_steenrodDeg []⟩ (f q x)
        exact (congrArg (f q) hM1).trans hN1.symm
      | cons k L ih =>
        intro q x
        have hsum : (k :: L).sum = k + L.sum := List.sum_cons
        have hM := M.actA_mul_cast k L.sum q ⟨sqGen k, sqGen_mem_steenrodDeg k⟩
          ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ x
        have hN := N.actA_mul_cast k L.sum q ⟨sqGen k, sqGen_mem_steenrodDeg k⟩
          ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ (f q x)
        change f (q + (k + L.sum)) (M.actA (k + L.sum) q
            ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ x) =
          N.actA (k + L.sum) q
            ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ (f q x)
        rw [hM, hN, hcast, ← ih q x]
        exact congrArg (N.castDeg _) (hsq k (q + L.sum) _)
    intro p q a x
    rcases a with ⟨u, hu⟩
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨I, rfl, rfl⟩
      exact hmon I q x
    | zero =>
      change f (q + p) (M.actA p q 0 x) = N.actA p q 0 (f q x)
      simp
    | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      change f (q + p) (M.actA p q (⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩) x) =
        N.actA p q (⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩) (f q x)
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul r y hy ih =>
      change f (q + p) (M.actA p q (r • ⟨y, hy⟩) x) = N.actA p q (r • ⟨y, hy⟩) (f q x)
      simp only [map_smul, LinearMap.smul_apply, ih]

/-! ### 2. Steenrod Squares on `OrthoFlags k N` and `Grassmannian k N` -/

private lemma topCohomologyEquivSingular_eq_ssetBridge_mo (X : Type) [TopologicalSpace X] (k : ℕ) :
    topCohomologyEquivSingular X k =
      (ssetCohomologyEquiv (topSSet X) k).trans (singularCohomologyEquiv (TopCat.of X) k) := by
  ext x; exact Quotient.inductionOn' x fun _ => rfl

private lemma topToRing_ssetSq (X : Type) [TopologicalSpace X] (d i : ℕ) (x : topCohomology X d) :
    topToRing X (d + i) (ssetSq (topSSet X) d i x) = ringSq (TopCat.of X) i (topToRing X d x) := by
  rw [topToRing_apply, topToRing_apply, ringSq_of]
  congr 1
  simp only [topCohomologyEquivSingular_eq_ssetBridge_mo, LinearEquiv.trans_apply, ssetSq, topSq,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- On `OrthoFlags k N`, `ringSq` intertwines `sqPolyOp` with `evalOrthoFlagsRing`. -/
theorem ringSq_evalOrthoFlagsRing (k N : ℕ) (f : PolyMod2 k) (i : ℕ) :
    ringSq (TopCat.of (OrthoFlags k N)) i (evalOrthoFlagsRing k N f) =
      evalOrthoFlagsRing k N (sqPolyOp k i f) := by
  induction f using MvPolynomial.induction_on generalizing i with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      map_smul, map_smul, map_one, sqPolyOp_one]
    cases i with
    | zero => rw [ringSq_zero, if_pos rfl, map_one]
    | succ i' =>
      rw [ringSq_gt (Nat.succ_pos i') (one_mem_homog _), if_neg (Nat.succ_ne_zero i'), map_zero]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
  | mul_X p j ih =>
    rw [map_mul, ringSq_cartan, mul_comm p (MvPolynomial.X j), sqPolyOp_X_mul, map_add, map_mul]
    have hx_hom : evalOrthoFlagsRing k N (MvPolynomial.X j) ∈ homog (TopCat.of (OrthoFlags k N)) 1 := by
      simp only [evalOrthoFlagsRing, MvPolynomial.aeval_X, topToRing_apply]
      exact of_mem_homog _ 1 _
    have hx0 : ringSq (TopCat.of (OrthoFlags k N)) 0 (evalOrthoFlagsRing k N (MvPolynomial.X j)) =
        evalOrthoFlagsRing k N (MvPolynomial.X j) := ringSq_zero _ _
    have hx1 : ringSq (TopCat.of (OrthoFlags k N)) 1 (evalOrthoFlagsRing k N (MvPolynomial.X j)) =
        evalOrthoFlagsRing k N (MvPolynomial.X j) ^ 2 := ringSq_self hx_hom
    have hxgt : ∀ s, 1 < s →
        ringSq (TopCat.of (OrthoFlags k N)) s (evalOrthoFlagsRing k N (MvPolynomial.X j)) = 0 :=
      fun _ hs => ringSq_gt hs hx_hom
    cases i with
    | zero =>
      simp [hx0, ih 0, mul_comm]
    | succ i' =>
      rw [Finset.sum_range_succ, Nat.sub_self, hx0, ih (i' + 1),
        Finset.sum_range_succ, show i' + 1 - i' = 1 by omega, hx1, ih i']
      have hrest : ∑ r ∈ Finset.range i',
          ringSq (TopCat.of (OrthoFlags k N)) r (evalOrthoFlagsRing k N p) *
            ringSq (TopCat.of (OrthoFlags k N)) (i' + 1 - r) (evalOrthoFlagsRing k N (MvPolynomial.X j)) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [hxgt (i' + 1 - r) (by have := Finset.mem_range.mp hr; omega), mul_zero]
      rw [hrest, zero_add, if_pos (Nat.succ_le_succ (Nat.zero_le i')), Nat.add_sub_cancel, map_mul, map_pow]
      ring

private lemma pullback_swRingMap_eq_evalOrthoFlags (k N : ℕ) (P : PolyMod2 k) :
    pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N)) (swRingMap k N P) =
      evalOrthoFlagsRing k N (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) P).1 := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [swRingMap, evalOrthoFlagsRing]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, Subalgebra.coe_mul, map_mul, ha]
    congr 1
    simp only [swRingMap, MvPolynomial.aeval_X, MvPolynomial.esymmAlgEquiv_apply,
      MvPolynomial.esymmAlgHom_apply]
    exact orthoFlagsSumProj_pullback_swClass_eq_esymm k N (j.1 + 1)

/-- Degree-`d` evaluation of weighted Stiefel–Whitney polynomials into `H^d(Gr_k(ℝ^N); 𝔽₂)`. -/
def swDegToGrassmann (k N d : ℕ) :
    thomSWPolyDeg k d →ₗ[ZMod 2] topCohomology (Grassmannian k N) d :=
  (swPolyMapDeg k N d).comp (LinearEquiv.ofEq (thomSWPolyDeg k d) (swPolyDeg k d) rfl).toLinearMap

lemma topToRing_swDegToGrassmann (k N d : ℕ) (P : thomSWPolyDeg k d) :
    topToRing (Grassmannian k N) d (swDegToGrassmann k N d P) = swRingMap k N P.1 :=
  topToRing_swPolyMapDeg k N d ⟨P.1, P.2⟩

theorem swDegToGrassmann_bijective (k N d : ℕ) (hd : d < N - k) :
    Function.Bijective (swDegToGrassmann k N d) :=
  (grassmannian_swPoly_bijective k N d hd).comp (LinearEquiv.ofEq _ _ rfl).bijective

/-- Twisted Cartan compatibility between `swDegToGrassmann` and `(thomSWAModule k).actSq`. -/
theorem swDegToGrassmann_twistedCartan (k N d i : ℕ) (P : thomSWPolyDeg k d) :
    (∑ r : Fin (i + 1), topCohomologyCast (by have := r.isLt; omega : (d + r.1) + (i - r.1) = d + i)
        (cup (topSSet (Grassmannian k N))
          (ssetSq (topSSet (Grassmannian k N)) d r.1 (swDegToGrassmann k N d P))
          (bundleSWClass k (TautFiber k N) (i - r.1)))) =
      swDegToGrassmann k N (d + i) ((thomSWAModule k).actSq i d P) := by
  apply orthoFlagsSumProj_cohomologyMap_injective k N (d + i)
  apply topToRing_injective (OrthoFlags k N) (d + i)
  let Q : thomSWPolyDeg k (d + i) := (thomSWAModule k).actSq i d P
  change topToRing (OrthoFlags k N) (d + i) (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj k N)) (d + i) _) =
    topToRing (OrthoFlags k N) (d + i) (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj k N)) (d + i) (swDegToGrassmann k N (d + i) Q))
  rw [← topToRing_pullback, ← topToRing_pullback, map_sum, map_sum, topToRing_swDegToGrassmann,
    pullback_swRingMap_eq_evalOrthoFlags]
  have hR_poly : (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) Q.1).1 =
      ∑ p ∈ Finset.antidiagonal i,
        sqPolyOp k p.1 (esymmDegEquiv k d P).1 * MvPolynomial.esymm (Fin k) (ZMod 2) p.2 := by
    have h1 := (thomSWEquivSym k).map_actA i d ⟨sqGen i, sqGen_mem_steenrodDeg i⟩ P
    exact (congrArg Subtype.val h1).trans (thomSymAModule_actSq k i d (esymmDegEquiv k d P))
  rw [hR_poly, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [topToRing_cast, ← topToRing_mul, map_mul, topToRing_ssetSq, pullbackAlgHom_ringSq,
    topToRing_swDegToGrassmann, pullback_swRingMap_eq_evalOrthoFlags,
    orthoFlagsSumProj_pullback_swClass_eq_esymm, ringSq_evalOrthoFlagsRing, map_mul]
  rfl

/-! ### 3. Geometric Thom Isomorphism `thomSWToMO` and `moFreeAModuleHom` -/

/-- Basepoint `∞` of `MO k N` (definitionally equal to `PontryaginThom.moBase k N`). -/
abbrev moBasePoint (k N : ℕ) : MO k N :=
  thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)

private lemma relCohomologyCast_trans_mo (S : SSet.{0}) (A : S.Subcomplex) {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (z : RelCohomology S A a) :
    relCohomologyCast S A h2 (relCohomologyCast S A h1 z) = relCohomologyCast S A (h1.trans h2) z := by
  subst h1; subst h2; rfl

private lemma cupRelRight_cast_left_mo (S : SSet.{0}) (A : S.Subcomplex) {p₁ p₂ q : ℕ}
    (hp : p₁ = p₂) (a : Mod2CapProduct.Cohomology S p₁) (u : RelCohomology S A q) :
    cupRelRight S A (Mod2CapProduct.cohomologyCast S hp a) u =
      relCohomologyCast S A (congrArg (· + q) hp) (cupRelRight S A a u) := by
  subst hp; rfl

private lemma cupRelRight_cast_right_mo (S : SSet.{0}) (A : S.Subcomplex) {p q₁ q₂ : ℕ}
    (hq : q₁ = q₂) (a : Mod2CapProduct.Cohomology S p) (u : RelCohomology S A q₁) :
    cupRelRight S A a (relCohomologyCast S A hq u) =
      relCohomologyCast S A (congrArg (p + ·) hq) (cupRelRight S A a u) := by
  subst hq; rfl

private lemma cohomologyMap_topCast_mo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {p q : ℕ} (h : p = q) (a : topCohomology Y p) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) q (topCohomologyCast h a) =
      Mod2CapProduct.cohomologyCast (topSSet X) h (Mod2CapProduct.cohomologyMap (topSSetMap f) p a) := by
  subst h; rfl

/-- Mod-2 Thom isomorphism `H^d(Gr_k(ℝ^N); 𝔽₂) ≃ₗ H^{d+k}(MO(k, N), *; 𝔽₂)`. -/
def moThomIso (k N d : ℕ) :
    topCohomology (Grassmannian k N) d ≃ₗ[ZMod 2]
      topRelCohomology (MO k N) {moBasePoint k N} (d + k) :=
  thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) d

/-- Thom–Wu–Cartan formula on `MO(k, N)`:
`Sq^i (moThomIso k N d a) = moThomIso k N (d + i) (∑_{r=0}^i Sq^r a ⌣ w_{i - r}(γ_k))`. -/
theorem moThomIso_relSq (k N d i : ℕ) (a : topCohomology (Grassmannian k N) d) :
    relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
      (Nat.add_right_comm d k i)
      (relSq (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (d + k) i
        (moThomIso k N d a)) =
    moThomIso k N (d + i)
      (∑ r : Fin (i + 1), topCohomologyCast (by have := r.isLt; omega : (d + r.val) + (i - r.val) = d + i)
        (cup (topSSet (Grassmannian k N))
          (ssetSq (topSSet (Grassmannian k N)) d r.val a)
          (bundleSWClass k (TautFiber k N) (i - r.val)))) := by
  let E := TautFiber k N
  let F := EuclideanSpace ℝ (Fin k)
  let hnorm := continuous_tautFiber_norm k N
  let π : C(Bundle.TotalSpace F E, Grassmannian k N) :=
    ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩
  have hcast_eqv : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : topRelCohomology (MO k N) {moBasePoint k N} m₁),
      thomSpaceRelCohomologyEquiv E hnorm m₂ (relCohomologyCast _ _ h z) =
        relCohomologyCast _ _ h (thomSpaceRelCohomologyEquiv E hnorm m₁ z) := by
    rintro _ _ rfl _; rfl
  apply (thomSpaceRelCohomologyEquiv E hnorm ((d + i) + k)).injective
  rw [hcast_eqv, thomSpaceRelCohomologyEquiv_relSq]
  have heq : ∀ (m : ℕ) (x : topCohomology (Grassmannian k N) m),
      thomSpaceRelCohomologyEquiv E hnorm (m + k) (moThomIso k N m x) = thomCupEquiv k E m x :=
    fun m x => (thomSpaceRelCohomologyEquiv E hnorm (m + k)).apply_symm_apply _
  rw [heq d a, heq (d + i)]
  change relCohomologyCast _ _ (Nat.add_right_comm d k i)
      (relSq _ _ (d + k) i (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap π) d a) (thomClass k E))) = _
  rw [relSq_cupRelRight_cartan, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change relCohomologyCast _ _ _
      (relCohomologyCast _ _ _ (cupRelRight _ _ (ssetSq _ d r.val (Mod2CapProduct.cohomologyMap (topSSetMap π) d a))
        (relSq _ _ k (i - r.val) (thomClass k E)))) =
    cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap π) (d + i)
      (topCohomologyCast (by have := r.isLt; omega)
        (cup (topSSet (Grassmannian k N)) (ssetSq (topSSet (Grassmannian k N)) d r.val a)
          (bundleSWClass k E (i - r.val))))) (thomClass k E)
  rw [cohomologyMap_topCast_mo, cupRelRight_cast_left_mo, cohomologyMap_cup, cupRelRight_cup_assoc,
    relCohomologyCast_trans_mo, ← cohomologyMap_ssetSq]
  have hsw : cupRelRight (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E))
      (Mod2CapProduct.cohomologyMap (topSSetMap π) (i - r.val) (bundleSWClass k E (i - r.val)))
      (thomClass k E) =
      relCohomologyCast _ _ (Nat.add_comm k (i - r.val))
        (relSq (topSSet _) (subspaceSubcomplex _ (nonzeroSet F E)) k (i - r.val) (thomClass k E)) :=
    bundleSWClass_spec k E (i - r.val)
  rw [hsw, cupRelRight_cast_right_mo, relCohomologyCast_trans_mo, relCohomologyCast_trans_mo]

/-- `𝒜`-module homomorphism `thomSWAModule k →_𝒜 H^{*+k}(MO(k, N), *; 𝔽₂)`. -/
def thomSWToMO (k N : ℕ) :
    AHom (thomSWAModule k) (shiftedRelAModule (MO k N) {moBasePoint k N} k) :=
  ahomOfActSq (fun d => (moThomIso k N d).toLinearMap.comp (swDegToGrassmann k N d)) fun i d P => by
    let P' : thomSWPolyDeg k d := P
    change moThomIso k N (d + i) (swDegToGrassmann k N (d + i) ((thomSWAModule k).actSq i d P')) =
      relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
        (by omega : d + k + i = d + i + k)
        (topRelSteenrodAct (MO k N) {moBasePoint k N} i (d + k) ⟨sqGen i, sqGen_mem_steenrodDeg i⟩
          (moThomIso k N d (swDegToGrassmann k N d P')))
    rw [topRelSteenrodAct, relSteenrodAct_sqGen, moThomIso_relSq, swDegToGrassmann_twistedCartan]

/-- `thomSWToMO k N` is bijective in every degree `d < N - k`. -/
theorem thomSWToMO_bijective (k N d : ℕ) (hd : d < N - k) :
    Function.Bijective ((thomSWToMO k N).toFun d) :=
  (moThomIso k N d).bijective.comp (swDegToGrassmann_bijective k N d hd)

/-- **Geometric Free `𝒜`-Module Homomorphism for `MO(k, N)`:**
`freeNonDyadicAModule →_𝒜 shiftedRelAModule (MO k N) {moBasePoint k N} k`. -/
def moFreeAModuleHom (k N : ℕ) :
    AHom freeNonDyadicAModule (shiftedRelAModule (MO k N) {moBasePoint k N} k) :=
  (thomSWToMO k N).comp (freeToThomSW k)

/-- **Geometric Free `𝒜`-Module Theorem for `MO(k, N)`:**
`moFreeAModuleHom k N` is bijective in every degree `d` with `d ≤ k` and `d < N - k`. -/
theorem moFreeAModuleHom_bijective (k N d : ℕ) (hdk : d ≤ k) (hdN : d < N - k) :
    Function.Bijective ((moFreeAModuleHom k N).toFun d) :=
  (thomSWToMO_bijective k N d hdN).comp (freeToThomSW_bijective k d hdk)

/-! ### 4. Non-Dyadic Basis Classes and Unique Free `𝒜`-Module Expansion -/

/-- Stiefel–Whitney polynomial `P_ω ∈ 𝔽₂[w₁, …, w_k]_{|ω|}` corresponding to the non-dyadic
generator `u_ω` of `freeNonDyadicAModule`. -/
def moBasisPoly (k : ℕ) (ω : NonDyadicIdx →₀ ℕ) : thomSWPolyDeg k (nonDyadicMonoDeg ω) :=
  (freeToThomSW k).toFun (nonDyadicMonoDeg ω) (freeNonDyadicGen ω)

/-- Shifted-degree basis class `moBasisClassShifted k N ω ∈ H^{|ω| + k}(MO(k, N), *; 𝔽₂)`. -/
def moBasisClassShifted (k N : ℕ) (ω : NonDyadicIdx →₀ ℕ) :
    topRelCohomology (MO k N) {moBasePoint k N} (nonDyadicMonoDeg ω + k) :=
  (moFreeAModuleHom k N).toFun (nonDyadicMonoDeg ω) (freeNonDyadicGen ω)

lemma moBasisClassShifted_eq_thomIso (k N : ℕ) (ω : NonDyadicIdx →₀ ℕ) :
    moBasisClassShifted k N ω =
      moThomIso k N (nonDyadicMonoDeg ω) (swDegToGrassmann k N (nonDyadicMonoDeg ω) (moBasisPoly k ω)) :=
  rfl

/-- Exact non-dyadic basis class `moBasisClass k N ω ∈ H^{k + |ω|}(MO(k, N), *; 𝔽₂)`. -/
def moBasisClass (k N : ℕ) (ω : NonDyadicIdx →₀ ℕ) :
    topRelCohomology (MO k N) {moBasePoint k N} (k + nonDyadicMonoDeg ω) :=
  relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
    (Nat.add_comm (nonDyadicMonoDeg ω) k) (moBasisClassShifted k N ω)

lemma moBasisClass_eq_cast_thomIso (k N : ℕ) (ω : NonDyadicIdx →₀ ℕ) :
    moBasisClass k N ω =
      relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
        (Nat.add_comm (nonDyadicMonoDeg ω) k)
        (moThomIso k N (nonDyadicMonoDeg ω)
          (swDegToGrassmann k N (nonDyadicMonoDeg ω) (moBasisPoly k ω))) :=
  rfl

/-- **Unique Free `𝒜`-Expansion in `H^{d+k}(MO(k, N), *; 𝔽₂)`:** for every `d ≤ k` with `d < N - k`,
every relative class `x ∈ H^{d+k}(MO(k, N), *; 𝔽₂)` expands uniquely as an `𝒜`-linear combination
`∑_{ω : NonDyadicMonoLe d} a_ω · moBasisClassShifted k N ω`. -/
theorem moCohomology_unique_free_expansion (k N d : ℕ) (hdk : d ≤ k) (hdN : d < N - k)
    (x : topRelCohomology (MO k N) {moBasePoint k N} (d + k)) :
    ∃! a : (ω : NonDyadicMonoLe d) → steenrodDeg (d - nonDyadicMonoDeg ω.1),
      x = ∑ ω : NonDyadicMonoLe d,
        (shiftedRelAModule (MO k N) {moBasePoint k N} k).castDeg
          (show nonDyadicMonoDeg ω.1 + (d - nonDyadicMonoDeg ω.1) = d by have := ω.2; omega)
          ((shiftedRelAModule (MO k N) {moBasePoint k N} k).actA
            (d - nonDyadicMonoDeg ω.1) (nonDyadicMonoDeg ω.1) (a ω)
            (moBasisClassShifted k N ω.1)) := by
  have hmap_sum : ∀ f : freeNonDyadicAModule.carrier d,
      (moFreeAModuleHom k N).toFun d f =
        ∑ ω : NonDyadicMonoLe d,
          (shiftedRelAModule (MO k N) {moBasePoint k N} k).castDeg
            (show nonDyadicMonoDeg ω.1 + (d - nonDyadicMonoDeg ω.1) = d by have := ω.2; omega)
            ((shiftedRelAModule (MO k N) {moBasePoint k N} k).actA
              (d - nonDyadicMonoDeg ω.1) (nonDyadicMonoDeg ω.1) (f ω)
              (moBasisClassShifted k N ω.1)) := fun f => by
    conv_lhs => rw [freeNonDyadic_eq_sum_actA_gen d f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [AHom.map_castDeg, (moFreeAModuleHom k N).map_actA]; rfl
  obtain ⟨f, hf⟩ := (moFreeAModuleHom_bijective k N d hdk hdN).2 x
  refine ⟨f, (hf.symm.trans (hmap_sum f)), fun g hg => ?_⟩
  exact (moFreeAModuleHom_bijective k N d hdk hdN).1 ((hmap_sum g).trans (hg.symm.trans hf.symm))

/-! ### 5. Concrete Non-Vacuous Sanity Check on `MO(2, 5)` -/

/-- Non-vacuous witness on `MO(2, 5)`: `moFreeAModuleHom 2 5` is bijective in degrees `0, 1, 2`,
the degree-`0` basis class `moBasisClass 2 5 0` equals the Thom class `U` and is nonzero, and
`Sq^1(U) = Φ(w_1)`. -/
theorem moCohomologyFreeAModule_sanity :
    (∀ d ≤ 2, Function.Bijective ((moFreeAModuleHom 2 5).toFun d)) ∧
    moBasisClass 2 5 0 ≠ 0 ∧
    (shiftedRelAModule (MO 2 5) {moBasePoint 2 5} 2).actSq 1 0
      (moThomIso 2 5 0 (cohomologyOne (topSSet (Grassmannian 2 5)))) =
      moThomIso 2 5 1 (bundleSWClass 2 (TautFiber 2 5) 1) := by
  have hu0 : (moBasisPoly 2 0).1 = 1 := by
    have hsym : (((freeToThomSym 2).toFun 0) (freeNonDyadicGen 0)).1 = 1 :=
      (sanity_thom_free_AModule).2.2.2.1
    have heq : (esymmDegEquiv 2 (nonDyadicMonoDeg (0 : NonDyadicIdx →₀ ℕ)) (moBasisPoly 2 0)).1 = 1 := by
      have h1 : esymmDegEquiv 2 (nonDyadicMonoDeg (0 : NonDyadicIdx →₀ ℕ)) (moBasisPoly 2 0) =
          (freeToThomSym 2).toFun (nonDyadicMonoDeg (0 : NonDyadicIdx →₀ ℕ)) (freeNonDyadicGen 0) :=
        (esymmDegEquiv 2 (nonDyadicMonoDeg (0 : NonDyadicIdx →₀ ℕ))).apply_symm_apply _
      rw [h1]; exact hsym
    have h1 : (MvPolynomial.esymmAlgEquiv (Fin 2) (ZMod 2) (Fintype.card_fin 2) (moBasisPoly 2 0).1) = 1 :=
      Subtype.ext heq
    exact (MvPolynomial.esymmAlgEquiv (Fin 2) (ZMod 2) (Fintype.card_fin 2)).injective
      (h1.trans (map_one _).symm)
  let P0poly : thomSWPolyDeg 2 0 := ⟨(moBasisPoly 2 0).1, nonDyadicMonoDeg_zero ▸ (moBasisPoly 2 0).2⟩
  have hsw0 : swDegToGrassmann 2 5 0 P0poly = cohomologyOne (topSSet (Grassmannian 2 5)) := by
    apply topToRing_injective (Grassmannian 2 5) 0
    rw [topToRing_swDegToGrassmann, show P0poly.1 = 1 from hu0, map_one, topToRing_one]
  have hcls0_cast : relCohomologyCast (topSSet (MO 2 5)) (subspaceSubcomplex (MO 2 5) {moBasePoint 2 5})
      (by rw [nonDyadicMonoDeg_zero] : nonDyadicMonoDeg (0 : NonDyadicIdx →₀ ℕ) + 2 = 0 + 2)
      (moBasisClassShifted 2 5 0) =
      moThomIso 2 5 0 (cohomologyOne (topSSet (Grassmannian 2 5))) := by
    rw [moBasisClassShifted_eq_thomIso, ← hsw0]
    have haux : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (Q₁ : thomSWPolyDeg 2 d₁) (Q₂ : thomSWPolyDeg 2 d₂),
        Q₁.1 = Q₂.1 →
        relCohomologyCast (topSSet (MO 2 5)) (subspaceSubcomplex (MO 2 5) {moBasePoint 2 5})
          (congrArg (· + 2) hd) (moThomIso 2 5 d₁ (swDegToGrassmann 2 5 d₁ Q₁)) =
          moThomIso 2 5 d₂ (swDegToGrassmann 2 5 d₂ Q₂) := by
      rintro _ _ rfl Q₁ Q₂ hQ; cases Subtype.ext hQ; rfl
    exact haux nonDyadicMonoDeg_zero (moBasisPoly 2 0) P0poly rfl
  have hne : moBasisClass 2 5 0 ≠ 0 := by
    intro h0
    have h0' : moThomIso 2 5 0 (cohomologyOne (topSSet (Grassmannian 2 5))) = 0 := by
      rw [← hcls0_cast]
      have hc := congrArg (relCohomologyCast (topSSet (MO 2 5)) (subspaceSubcomplex (MO 2 5) {moBasePoint 2 5})
        (by rw [nonDyadicMonoDeg_zero] : 2 + nonDyadicMonoDeg (0 : NonDyadicIdx →₀ ℕ) = 0 + 2)) h0
      rw [moBasisClass, relCohomologyCast_trans_mo, map_zero] at hc
      exact hc
    have h1 := (moThomIso 2 5 0).injective (h0'.trans (map_zero _).symm)
    have h2 : cochainOne (topSSet (Grassmannian 2 5)) = 0 :=
      congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h1)
    let diag2 : Fin 5 → ℝ := fun i => if i.1 < 2 then 1 else 0
    let P0 : Grassmannian 2 5 := ⟨Matrix.diagonal diag2, by
      refine ⟨Matrix.diagonal_transpose diag2, ?_, ?_⟩
      · rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; dsimp only [diag2]; split_ifs <;> norm_num
      · rw [Matrix.trace_diagonal, Fin.sum_univ_five]; norm_num [diag2]⟩
    exact one_ne_zero (congrFun h2 (((TopCat.of (Grassmannian 2 5)).toSSetObjEquiv (op ⦋0⦌)).symm
      ⟨fun _ => P0, continuous_const⟩))
  refine ⟨fun d hd => moFreeAModuleHom_bijective 2 5 d hd (by omega), hne, ?_⟩
  change relCohomologyCast (topSSet (MO 2 5)) (subspaceSubcomplex (MO 2 5) {moBasePoint 2 5})
      (by omega : 0 + 2 + 1 = 0 + 1 + 2)
      (topRelSteenrodAct (MO 2 5) {moBasePoint 2 5} 1 (0 + 2) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩
        (moThomIso 2 5 0 (cohomologyOne (topSSet (Grassmannian 2 5))))) = _
  rw [topRelSteenrodAct, relSteenrodAct_sqGen, moThomIso_relSq, Fin.sum_univ_two]
  congr 1
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, ssetSq_zero,
    ssetSq_of_gt _ (Nat.zero_lt_one), map_zero, LinearMap.zero_apply, add_zero]
  exact topToRing_injective (Grassmannian 2 5) 1 (by
    rw [topToRing_cast, ← topToRing_mul, topToRing_one, one_mul])

end SymmetryPhysics.Topology.GeometricBordism
