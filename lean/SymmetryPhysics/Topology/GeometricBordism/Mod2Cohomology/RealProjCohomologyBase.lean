/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.BundleStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaceCohomology
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TautologicalThom

/-!
# Point Cohomology, Absolute Cartan Formula, and Non-Vanishing of `w₁(γ₁ over ℝℙ^{N+1})`

Establishes the foundational cohomology lemmas for computing `H^*(RealProjManifold N; 𝔽₂)`:

1. **Point & singleton-pair cohomology:** `punit_cohomology_pos_subsingleton`,
   `topCohomologyHomeomorphEquiv`, `relToAbsPointEquiv : H^{m+1}(X, {x₀}; 𝔽₂) ≃ₗ H^{m+1}(X; 𝔽₂)`,
   and `cohomologyZeroEquivOfRelZero`.
2. **Absolute Cartan formula:** `ssetSq_cup_cartan` on `Mod2CapProduct.Cohomology`.
3. **Canonical generator & non-vanishing:** `rpGen N := bundleSWClass 1 (TautLineFiber N) 1`,
   its cup powers `rpGenPow N t`, and `rpGen_succ_ne_zero` proved via the Möbius path in
   `TautLineFiber (N + 1) \ 0`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom

instance instNormedAddCommGroupTautLineFiber (n : ℕ) (p : RealProjManifold n) :
    NormedAddCommGroup (TautLineFiber n p) :=
  inferInstanceAs (NormedAddCommGroup (TautFiber 1 (n + 1) (realProjHomeomorphGrassmannian n p)))

instance instNormedSpaceTautLineFiber (n : ℕ) (p : RealProjManifold n) :
    NormedSpace ℝ (TautLineFiber n p) :=
  inferInstanceAs (NormedSpace ℝ (TautFiber 1 (n + 1) (realProjHomeomorphGrassmannian n p)))

/-! ### 1. Point Cohomology, Singleton-Pair Equivalence, and Absolute Cartan Formula -/

private def punitSimplex (m : ℕ) : (topSSet PUnit.{1}) _⦋m⦌ :=
  ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋m⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩

private lemma punitSimplex_unique {m : ℕ} (σ : (topSSet PUnit.{1}) _⦋m⦌) : σ = punitSimplex m :=
  ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋m⦌)).injective (ContinuousMap.ext fun _ => rfl)

/-- Positive-degree mod-2 cohomology of a point vanishes. -/
theorem punit_cohomology_pos_subsingleton (k : ℕ) :
    Subsingleton (topCohomology PUnit.{1} (k + 1)) := by
  have hcob : ∀ (m : ℕ) (α : Mod2Cochain (topSSet PUnit.{1}) m),
      Mod2CapProduct.coboundary (topSSet PUnit.{1}) m α (punitSimplex (m + 1)) =
        ((m + 2 : ℕ) : ZMod 2) * α (punitSimplex m) := fun m α => by
    rw [Mod2CapProduct.coboundary_apply]
    simp only [show ∀ i : Fin (m + 2), α ((topSSet PUnit.{1}).δ i (punitSimplex (m + 1))) = α (punitSimplex m) from
      fun _ => congrArg α (punitSimplex_unique _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine subsingleton_iff.mpr fun x y => ?_
  suffices hzero : ∀ z : topCohomology PUnit.{1} (k + 1), z = 0 by rw [hzero x, hzero y]
  intro z; refine Quotient.inductionOn' z fun α => ?_
  change cohomologyMk (topSSet PUnit.{1}) (k + 1) α = 0
  rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  by_cases hpar : (k + 1) % 2 = 1
  · have hodd : ((k + 3 : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod (k + 3) 2, show (k + 3) % 2 = 1 by omega]; rfl
    have h0 := congrFun (show Mod2CapProduct.coboundary (topSSet PUnit.{1}) (k + 1) α.1 = 0 from α.2) (punitSimplex (k + 2))
    rw [hcob (k + 1) α.1, hodd, one_mul] at h0
    refine ⟨0, Subtype.ext (funext fun σ => ?_)⟩
    change Mod2CapProduct.coboundary (topSSet PUnit.{1}) k 0 σ = α.1 σ
    rw [map_zero, Pi.zero_apply, punitSimplex_unique σ, h0]; rfl
  · have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod (k + 2) 2, show (k + 2) % 2 = 1 by omega]; rfl
    refine ⟨fun _ => α.1 (punitSimplex (k + 1)), Subtype.ext (funext fun σ => ?_)⟩
    change Mod2CapProduct.coboundary (topSSet PUnit.{1}) k (fun _ => α.1 (punitSimplex (k + 1))) σ = α.1 σ
    rw [punitSimplex_unique σ, hcob k, hodd, one_mul]

/-- Linear equivalence on `topCohomology` induced by a homeomorphism. -/
def topCohomologyHomeomorphEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) : topCohomology Y k ≃ₗ[ZMod 2] topCohomology X k where
  toFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) k
  invFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e.symm, e.symm.continuous⟩) k
  map_add' := map_add _; map_smul' := map_smul _
  left_inv z := (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (fun y => e.apply_symm_apply y) k z).trans
    (topCohomologyMap_id_t (fun _ => rfl) k z)
  right_inv z := (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (fun x => e.symm_apply_apply x) k z).trans
    (topCohomologyMap_id_t (fun _ => rfl) k z)

private def subspacePointIso (X : Type) [TopologicalSpace X] (x₀ : X) :
    ((subspaceSubcomplex X {x₀} : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet PUnit.{1} where
  hom := { app := fun m => TypeCat.ofHom fun _ => ((TopCat.of PUnit.{1}).toSSetObjEquiv m).symm ⟨fun _ => PUnit.unit, continuous_const⟩
           naturality := fun _ _ _ => by ext _; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective; ext _ }
  inv := { app := fun m => TypeCat.ofHom fun _ => ⟨((TopCat.of X).toSSetObjEquiv m).symm ⟨fun _ => x₀, continuous_const⟩, by rintro _ ⟨_, rfl⟩; rfl⟩
           naturality := fun _ _ _ => by ext _; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
  hom_inv_id := by ext m ⟨σ, hσ⟩; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; exact (Set.mem_singleton_iff.mp (hσ ⟨t, rfl⟩)).symm
  inv_hom_id := by ext m _; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv m).injective; ext _

private lemma pointSubcomplex_pos_subsingleton (X : Type) [TopologicalSpace X] (x₀ : X) (k : ℕ) :
    Subsingleton (Mod2CapProduct.Cohomology ((subspaceSubcomplex X {x₀} : (topSSet X).Subcomplex) : SSet.{0}) (k + 1)) :=
  (LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap (subspacePointIso X x₀).inv (k + 1))
    (cohomologyMap_bijective_of_iso (subspacePointIso X x₀).symm (k + 1))).toEquiv.subsingleton_congr.mpr
    (punit_cohomology_pos_subsingleton k)

private lemma pointSubcomplex_zero_surjective (X : Type) [TopologicalSpace X] (x₀ : X) :
    Function.Surjective (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X {x₀}).ι 0) := by
  let e : Mod2CapProduct.Cohomology ((subspaceSubcomplex X {x₀} : (topSSet X).Subcomplex) : SSet.{0}) 0 ≃ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap (subspacePointIso X x₀).inv 0)
      (cohomologyMap_bijective_of_iso (subspacePointIso X x₀).symm 0)).trans punitCohomologyZeroEquiv
  intro y; refine ⟨e y • cohomologyOne (topSSet X), e.injective ?_⟩
  rw [map_smul, map_smul]; change e y • (1 : ZMod 2) = e y; rw [smul_eq_mul, mul_one]

/-- For any pointed space `(X, x₀)` and `m : ℕ`, `relToAbs : H^{m+1}(X, {x₀}; 𝔽₂) ≃ₗ H^{m+1}(X; 𝔽₂)`. -/
def relToAbsPointEquiv (X : Type) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    topRelCohomology X {x₀} (m + 1) ≃ₗ[ZMod 2] topCohomology X (m + 1) := by
  refine LinearEquiv.ofBijective (relToAbs (topSSet X) (subspaceSubcomplex X {x₀}) (m + 1)) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, ← pairLES_exact_at_rel, LinearMap.range_eq_bot]
    cases m with
    | zero =>
      exact LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := pointSubcomplex_zero_surjective X x₀ y
        exact LinearMap.mem_ker.mp ((pairLES_exact_at_sub (topSSet X) (subspaceSubcomplex X {x₀}) 0) ▸ ⟨x, rfl⟩)
    | succ k =>
      have := pointSubcomplex_pos_subsingleton X x₀ k
      exact LinearMap.ext fun y => by rw [Subsingleton.elim y 0, map_zero]; rfl
  · rw [← LinearMap.range_eq_top, pairLES_exact_at_abs]
    have := pointSubcomplex_pos_subsingleton X x₀ m
    exact Submodule.eq_top_iff'.mpr fun _ => Subsingleton.elim _ 0

@[simp] lemma relToAbsPointEquiv_apply (X : Type) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (z : topRelCohomology X {x₀} (m + 1)) :
    relToAbsPointEquiv X x₀ m z = relToAbs (topSSet X) (subspaceSubcomplex X {x₀}) (m + 1) z := rfl

/-- If `H^0(X, {x₀}; 𝔽₂) = 0`, then `H^0(X; 𝔽₂) ≃ₗ 𝔽₂` sending `cohomologyOne ↦ 1`. -/
def cohomologyZeroEquivOfRelZero (X : Type) [TopologicalSpace X] (x₀ : X)
    [Subsingleton (topRelCohomology X {x₀} 0)] : topCohomology X 0 ≃ₗ[ZMod 2] ZMod 2 := by
  let e : Mod2CapProduct.Cohomology ((subspaceSubcomplex X {x₀} : (topSSet X).Subcomplex) : SSet.{0}) 0 ≃ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap (subspacePointIso X x₀).inv 0)
      (cohomologyMap_bijective_of_iso (subspacePointIso X x₀).symm 0)).trans punitCohomologyZeroEquiv
  refine LinearEquiv.ofBijective (e.toLinearMap.comp (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X {x₀}).ι 0))
    ⟨e.injective.comp ?_, e.surjective.comp (pointSubcomplex_zero_surjective X x₀)⟩
  rw [← LinearMap.ker_eq_bot, ← pairLES_exact_at_abs, LinearMap.range_eq_bot]
  exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero]; rfl

/-- **Cartan Formula** for `ssetSq` on `Mod2CapProduct.Cohomology S`. -/
theorem ssetSq_cup_cartan (S : SSet.{0}) (p q k : ℕ)
    (x : Mod2CapProduct.Cohomology S p) (y : Mod2CapProduct.Cohomology S q) :
    ssetSq S (p + q) k (cup S x y) =
      ∑ r : Fin (k + 1), Mod2CapProduct.cohomologyCast S
        (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
        (cup S (ssetSq S p r.val x) (ssetSq S q (k - r.val) y)) := by
  have hcup : ∀ {a b : ℕ} (u : Mod2CapProduct.Cohomology S a) (v : Mod2CapProduct.Cohomology S b),
      ssetCohomologyEquiv S (a + b) (cup S u v) =
        cohomologyCup (ssetToFaceComplex S) a b (ssetCohomologyEquiv S a u) (ssetCohomologyEquiv S b v) := by
    intro a b u v; refine Quotient.inductionOn' u fun α => Quotient.inductionOn' v fun β => ?_
    change cohomologyClass (cochainCup S α.1 β.1) _ = cohomologyClass (cupIAt (ssetToFaceComplex S) a b 0 (a + b) α.1 β.1) _
    congr 1; exact (cupIAt_zero_eq_cochainCup S α.1 β.1).symm
  have hcast : ∀ {a b : ℕ} (h : a = b) (u : Mod2CapProduct.Cohomology S a),
      ssetCohomologyEquiv S b (Mod2CapProduct.cohomologyCast S h u) =
        SteenrodSquares.cohomologyCast h (ssetCohomologyEquiv S a u) := by rintro _ _ rfl _; rfl
  have hsq : ∀ (a b : ℕ) (u : Mod2CapProduct.Cohomology S a),
      ssetCohomologyEquiv S (a + b) (ssetSq S a b u) =
        sq (ssetToFaceComplex S) a b (ssetCohomologyEquiv S a u) := fun _ _ _ => LinearEquiv.apply_symm_apply _ _
  apply (ssetCohomologyEquiv S ((p + q) + k)).injective
  rw [hsq, hcup, sq_cup_cartan, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [hcast, hcup, hsq, hsq]

/-! ### 2. Canonical Generator `rpGen N` and Non-Vanishing via the Möbius Path -/

/-- The canonical degree-1 generator `x_N := w_1(γ_1 over ℝℙ^N) ∈ H^1(ℝℙ^N; 𝔽₂)`. -/
def rpGen (N : ℕ) : topCohomology (RealProjManifold N) 1 := bundleSWClass 1 (TautLineFiber N) 1

/-- The `t`-th cup power `x_N^t ∈ H^t(ℝℙ^N; 𝔽₂)` (`0 ↦ 1`, `t + 1 ↦ x_N^t ⌣ x_N`). -/
def rpGenPow (N : ℕ) (t : ℕ) : topCohomology (RealProjManifold N) t :=
  match t with
  | 0 => cohomologyOne (topSSet (RealProjManifold N))
  | t + 1 => cup (topSSet (RealProjManifold N)) (rpGenPow N t) (rpGen N)

@[simp] lemma rpGenPow_zero (N : ℕ) : rpGenPow N 0 = cohomologyOne (topSSet (RealProjManifold N)) := rfl
lemma rpGenPow_one (N : ℕ) : rpGenPow N 1 = rpGen N := cup_one_left (topSSet (RealProjManifold N)) (rpGen N)
lemma rpGenPow_succ (N t : ℕ) : rpGenPow N (t + 1) = cup (topSSet (RealProjManifold N)) (rpGenPow N t) (rpGen N) := rfl

private lemma cocycle_zero_eq_of_path {Y : Type} [TopologicalSpace Y] {A : Set Y}
    (α : Mod2CapProduct.cocycles ((subspaceSubcomplex Y A : (topSSet Y).Subcomplex) : SSet.{0}) 0)
    (γ : C(unitInterval, Y)) (hγ : ∀ s, γ s ∈ A) :
    α.1 ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => γ 0, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact hγ 0⟩ =
      α.1 ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => γ 1, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact hγ 1⟩ := by
  let σ : ((subspaceSubcomplex Y A : (topSSet Y).Subcomplex) : SSet.{0}) _⦋1⦌ :=
    ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋1⦌)).symm
      ⟨fun t => γ ⟨t.1 1, t.2.1 1, by have hs := t.2.2; rw [Fin.sum_univ_two] at hs; linarith [t.2.1 0]⟩,
        γ.continuous.comp ((continuous_apply 1).comp continuous_subtype_val |>.subtype_mk _)⟩,
      by rintro _ ⟨t, rfl⟩; exact hγ _⟩
  have h0 := congrFun (show Mod2CapProduct.coboundary _ 0 α.1 = 0 from α.2) σ
  rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two] at h0
  have hd0 : ((subspaceSubcomplex Y A : (topSSet Y).Subcomplex) : SSet.{0}).δ 0 σ =
      ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => γ 1, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact hγ 1⟩ := by
    apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
    change γ ⟨(stdSimplex.map (0 : Fin 2).succAbove t).1 1, _⟩ = γ 1; congr 1; apply Subtype.ext
    change (stdSimplex.map (0 : Fin 2).succAbove t).1 1 = 1
    rw [Subsingleton.elim t (stdSimplex.vertex (0 : Fin 1)), stdSimplex.map_vertex]; simp
  have hd1 : ((subspaceSubcomplex Y A : (topSSet Y).Subcomplex) : SSet.{0}).δ 1 σ =
      ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => γ 0, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact hγ 0⟩ := by
    apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
    change γ ⟨(stdSimplex.map (1 : Fin 2).succAbove t).1 1, _⟩ = γ 0; congr 1; apply Subtype.ext
    change (stdSimplex.map (1 : Fin 2).succAbove t).1 1 = 0
    rw [Subsingleton.elim t (stdSimplex.vertex (0 : Fin 1)), stdSimplex.map_vertex]; simp
  rw [hd0, hd1, add_comm] at h0
  simpa [add_assoc, zmod2_add_self] using congrArg (· + α.1 ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).symm
    ⟨fun _ => γ 1, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact hγ 1⟩) h0

private lemma convex_same_sign_ne_zero {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : t ≠ 0) :
    (1 - s) * t + s * (if t < 0 then -1 else 1) ≠ 0 := by
  by_cases hlt : t < 0
  · rw [if_pos hlt]; rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · have : (1 - s) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) hlt.le; linarith
  · rw [if_neg hlt]; have hgt : 0 < t := lt_of_le_of_ne (not_lt.mp hlt) ht.symm
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · have : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) hgt.le; linarith

/-- For every `N : ℕ`, `w_1(γ_1 over ℝℙ^{N+1}) ≠ 0`, proved via the Möbius path in `γ₁ \ 0`. -/
theorem rpGen_succ_ne_zero (N : ℕ) : rpGen (N + 1) ≠ 0 := by
  intro h0
  let F := EuclideanSpace ℝ (Fin 1); let E := TautLineFiber (N + 1); let U := thomClass 1 E
  have heul : Mod2CapProduct.cohomologyMap (topSSetMap (zeroSection F E)) 1 (relToAbs _ _ 1 U) = 0 := by
    rw [← bundleSWClass_top_eq_euler 1 E]; exact h0
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Bundle.TotalSpace F E))
      ((zeroSection F E).comp ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) :=
    { toFun := fun q => Bundle.TotalSpace.mk' F q.2.1 ((1 - (q.1 : ℝ)) • q.2.2)
      continuous_toFun := continuous_bundle_smul E (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) continuous_snd
      map_zero_left := fun ⟨_, _⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))
      map_one_left := fun ⟨_, _⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [zeroSection])) }
  have hrel0 : relToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E)) 1 U = 0 := by
    have h1 := LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H 1) (relToAbs _ _ 1 U)
    rw [topCohomologyMap_id_t (fun _ => rfl), ← topCohomologyMap_comp_eq_t (f := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩)
      (g := zeroSection F E) (fun _ => rfl), heul, map_zero] at h1; exact h1
  obtain ⟨c, hc⟩ : U ∈ LinearMap.range (coboundaryConnect (topSSet (Bundle.TotalSpace F E))
      (subspaceSubcomplex _ (nonzeroSet F E)) 0) := by rw [pairLES_exact_at_rel]; exact hrel0
  let b₀ : RealProjManifold (N + 1) := rpBasepoint (N + 1); let hN := realProjHomeomorphGrassmannian (N + 1)
  let e0 : EuclideanSpace ℝ (Fin (N + 2)) := EuclideanSpace.single (0 : Fin (N + 2)) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin (N + 2)) := EuclideanSpace.single (1 : Fin (N + 2)) (1 : ℝ)
  have h01 : (0 : Fin (N + 2)) ≠ (1 : Fin (N + 2)) := Fin.ne_of_val_ne (by simp)
  have he0_mem : ∀ t : ℝ, t • e0 ∈ TautSubmodule (hN b₀) := fun t => by
    funext i; change ∑ l : Fin (N + 2), (e0 i * e0 l) * (t * e0 l) = t * e0 i
    rw [Finset.sum_eq_single (0 : Fin (N + 2)) (fun l _ hl => by simp [e0, hl]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [e0, mul_comm]
  let vpos : E b₀ := ⟨(1 : ℝ) • e0, he0_mem 1⟩; let vneg : E b₀ := ⟨(-1 : ℝ) • e0, he0_mem (-1)⟩
  let w : unitInterval → EuclideanSpace ℝ (Fin (N + 2)) := fun s => (1 - 2 * (s : ℝ)) • e0 + ((s : ℝ) * (1 - (s : ℝ))) • e1
  have hw_cont : Continuous w :=
    ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul continuous_const).add
      ((continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).smul continuous_const)
  have hw_ne : ∀ s : unitInterval, ‖w s‖ ≠ 0 := fun s hnorm => by
    have h0 := norm_eq_zero.mp hnorm
    have c0 : 1 - 2 * (s : ℝ) = 0 := by simpa [w, e0, e1, h01.symm] using congrArg (fun z : EuclideanSpace ℝ (Fin (N + 2)) => z 0) h0
    have c1 : (s : ℝ) * (1 - (s : ℝ)) = 0 := by simpa [w, e0, e1, h01] using congrArg (fun z : EuclideanSpace ℝ (Fin (N + 2)) => z 1) h0
    nlinarith
  let u : unitInterval → SmoothSphere (N + 1) := fun s =>
    ⟨‖w s‖⁻¹ • w s, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (hw_ne s).symm)), inv_mul_cancel₀ (hw_ne s)]⟩
  have hu_cont : Continuous u := ((continuous_norm.comp hw_cont).inv₀ hw_ne |>.smul hw_cont).subtype_mk _
  have hu_mem : ∀ s : unitInterval, (u s).1 ∈ TautSubmodule (hN (rpProj (N + 1) (u s))) := fun s => by
    have hsq : ∑ l : Fin (N + 2), ((u s).1 l) ^ 2 = 1 := by
      have := congrArg (· ^ 2) (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp (u s).2 : ‖(u s).1‖ = 1)
      rw [EuclideanSpace.norm_sq_eq] at this; simpa using this
    funext i; change ∑ l : Fin (N + 2), ((u s).1 i * (u s).1 l) * (u s).1 l = (u s).1 i
    calc ∑ l : Fin (N + 2), ((u s).1 i * (u s).1 l) * (u s).1 l
        = (u s).1 i * ∑ l : Fin (N + 2), ((u s).1 l) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (u s).1 i := by rw [hsq, mul_one]
  let γ : C(unitInterval, Bundle.TotalSpace F E) :=
    ⟨fun s => Bundle.TotalSpace.mk' F (rpProj (N + 1) (u s)) ⟨(u s).1, hu_mem s⟩, by
      rw [(inducing_pullbackTotalSpaceEmbedding F (TautFiber 1 (N + 2)) hN).continuous_iff]
      refine ((continuous_rpProj (N + 1)).comp hu_cont).prodMk ?_; rw [(isInducing_tautEmbed 1 (N + 2)).continuous_iff]
      exact (hN.continuous.comp ((continuous_rpProj (N + 1)).comp hu_cont)).prodMk (continuous_subtype_val.comp hu_cont)⟩
  have hγ_nz : ∀ s, γ s ∈ nonzeroSet F E := fun s h => ne_zero_of_mem_unit_sphere (u s) (congrArg Subtype.val h)
  have hγ0 : γ 0 = Bundle.TotalSpace.mk' F b₀ vpos := by
    have hu0 : u 0 = smoothSphereBasepoint (N + 1) := Subtype.ext (by simp [u, w, smoothSphereBasepoint, e0])
    have hb0 : rpProj (N + 1) (u 0) = b₀ := congrArg (rpProj (N + 1)) hu0
    refine Bundle.TotalSpace.ext hb0 ((Subtype.heq_iff_coe_eq fun _ => by
      change _ ∈ TautSubmodule (hN (rpProj (N + 1) (u 0))) ↔ _ ∈ TautSubmodule (hN b₀); rw [hb0]).mpr ?_)
    change (u 0).1 = (1 : ℝ) • e0; rw [hu0, one_smul]; rfl
  have hγ1 : γ 1 = Bundle.TotalSpace.mk' F b₀ vneg := by
    have hw1 : w 1 = -e0 := by simp [w]; norm_num
    have hu1 : u 1 = -smoothSphereBasepoint (N + 1) := Subtype.ext (by simp [u, hw1, smoothSphereBasepoint, e0])
    have hb1 : rpProj (N + 1) (u 1) = b₀ := by rw [hu1, rpProj_neg]; rfl
    refine Bundle.TotalSpace.ext hb1 ((Subtype.heq_iff_coe_eq fun _ => by
      change _ ∈ TautSubmodule (hN (rpProj (N + 1) (u 1))) ↔ _ ∈ TautSubmodule (hN b₀); rw [hb1]).mpr ?_)
    change (u 1).1 = (-1 : ℝ) • e0; rw [hu1, neg_one_smul]; rfl
  refine thomClassGen_fiber_ne_zero (E := E) (eucEquivFin 1) (eucEquivFin_nonzero 1) b₀ ?_
  have hfmap : ∀ m (σ : (topSSet (E b₀)).obj m), σ ∈ (subspaceSubcomplex (E b₀) {v | v ≠ 0}).obj m →
      (topSSetMap (fiberIncl F E b₀)).app m σ ∈ (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E)).obj m :=
    fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩
  have hnat := coboundaryConnect_natural (topSSetMap (fiberIncl F E b₀)) hfmap 0 c
  change relCohomologyMap (topSSetMap (fiberIncl F E b₀)) hfmap 1 U = 0; rw [← hc, hnat]
  refine LinearMap.mem_ker.mp ((pairLES_exact_at_sub (topSSet (E b₀)) (subspaceSubcomplex _ {v | v ≠ 0}) 0) ▸ ?_)
  refine Quotient.inductionOn' c fun α => ?_
  let val0 : ZMod 2 := α.1 ⟨((TopCat.of (Bundle.TotalSpace F E)).toSSetObjEquiv (op ⦋0⦌)).symm
    ⟨fun _ => Bundle.TotalSpace.mk' F b₀ vpos, continuous_const⟩, by rintro _ ⟨_, rfl⟩; rw [← hγ0]; exact hγ_nz 0⟩
  have hα_eq : val0 = α.1 ⟨((TopCat.of (Bundle.TotalSpace F E)).toSSetObjEquiv (op ⦋0⦌)).symm
      ⟨fun _ => Bundle.TotalSpace.mk' F b₀ vneg, continuous_const⟩, by rintro _ ⟨_, rfl⟩; rw [← hγ1]; exact hγ_nz 1⟩ := by
    simpa only [hγ0, hγ1] using cocycle_zero_eq_of_path α γ hγ_nz
  refine ⟨val0 • cohomologyOne (topSSet (E b₀)), congrArg (cohomologyMk _ 0) (Subtype.ext (funext fun ⟨σ, hσ⟩ => ?_))⟩
  let v : E b₀ := ((TopCat.of (E b₀)).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0)
  have hv_nz : v ≠ 0 := hσ ⟨stdSimplexVertex 0, rfl⟩
  have hv_form : v.1 = (v.1 0) • e0 := by
    apply PiLp.ext; intro i; have hi := congrFun v.2 i
    change ∑ l : Fin (N + 2), (e0 i * e0 l) * v.1 l = v.1 i at hi
    rw [Finset.sum_eq_single (0 : Fin (N + 2)) (fun l _ hl => by simp [e0, hl]) (fun h => absurd (Finset.mem_univ _) h)] at hi
    simpa [e0, mul_comm] using hi.symm
  have ht_ne : v.1 0 ≠ 0 := fun ht0 => hv_nz (Subtype.ext (by rw [hv_form, ht0, zero_smul]; rfl))
  have hpt : (subcomplexRestrictHom (topSSetMap (fiberIncl F E b₀)) hfmap).app (op ⦋0⦌) ⟨σ, hσ⟩ =
      ⟨((TopCat.of (Bundle.TotalSpace F E)).toSSetObjEquiv (op ⦋0⦌)).symm
        ⟨fun _ => Bundle.TotalSpace.mk' F b₀ v, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact hv_nz⟩ := by
    apply Subtype.ext; apply ((TopCat.of (Bundle.TotalSpace F E)).toSSetObjEquiv (op ⦋0⦌)).injective
    apply ContinuousMap.ext; intro t
    change fiberIncl F E b₀ (((TopCat.of (E b₀)).toSSetObjEquiv (op ⦋0⦌) σ) t) = Bundle.TotalSpace.mk' F b₀ v
    rw [Subsingleton.elim t (stdSimplexVertex 0)]; rfl
  change val0 * 1 = α.1 ((subcomplexRestrictHom (topSSetMap (fiberIncl F E b₀)) hfmap).app (op ⦋0⦌) ⟨σ, hσ⟩)
  rw [mul_one, hpt]
  let sgn : ℝ := if v.1 0 < 0 then -1 else 1
  let δ : C(unitInterval, Bundle.TotalSpace F E) :=
    (fiberIncl F E b₀).comp ⟨fun s => ⟨((1 - (s : ℝ)) * v.1 0 + (s : ℝ) * sgn) • e0, he0_mem _⟩,
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const) |>.smul continuous_const).subtype_mk _⟩
  have hδ_nz : ∀ s, δ s ∈ nonzeroSet F E := fun s hs => by
    have h0' := congrArg (fun z : E b₀ => z.1 0) hs
    change ((1 - (s : ℝ)) * v.1 0 + (s : ℝ) * sgn) * e0 0 = 0 at h0'
    simp only [e0, PiLp.single_apply, ↓reduceIte, mul_one] at h0'
    exact convex_same_sign_ne_zero s.2.1 s.2.2 ht_ne h0'
  have hδ0 : δ 0 = Bundle.TotalSpace.mk' F b₀ v :=
    congrArg (Bundle.TotalSpace.mk' F b₀) (Subtype.ext (by
      change ((1 - (0 : ℝ)) * v.1 0 + (0 : ℝ) * sgn) • e0 = v.1
      rw [sub_zero, one_mul, zero_mul, add_zero, ← hv_form]))
  by_cases hlt : v.1 0 < 0
  · have hδ1 : δ 1 = Bundle.TotalSpace.mk' F b₀ vneg :=
      congrArg (Bundle.TotalSpace.mk' F b₀) (Subtype.ext (by
        change ((1 - (1 : ℝ)) * v.1 0 + (1 : ℝ) * sgn) • e0 = (-1 : ℝ) • e0
        rw [sub_self, zero_mul, one_mul, zero_add]; simp only [sgn, if_pos hlt]))
    simpa only [hδ0, hδ1, ← hα_eq] using (cocycle_zero_eq_of_path α δ hδ_nz).symm
  · have hδ1 : δ 1 = Bundle.TotalSpace.mk' F b₀ vpos :=
      congrArg (Bundle.TotalSpace.mk' F b₀) (Subtype.ext (by
        change ((1 - (1 : ℝ)) * v.1 0 + (1 : ℝ) * sgn) • e0 = (1 : ℝ) • e0
        rw [sub_self, zero_mul, one_mul, zero_add]; simp only [sgn, if_neg hlt]))
    simpa only [hδ0, hδ1] using (cocycle_zero_eq_of_path α δ hδ_nz).symm

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
