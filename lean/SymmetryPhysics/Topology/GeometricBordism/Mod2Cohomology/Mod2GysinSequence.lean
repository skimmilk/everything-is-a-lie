/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.BundleStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaceCohomology

/-!
# Mod-2 Gysin Long Exact Sequence for Real Euclidean Vector Bundles

For any rank-`r` real normed Euclidean vector bundle `E → B` over a compact base `B` with
continuous fiber norm `hnorm`, combines the pair long exact sequence of `(D(E), S(E))` with
the disk retraction `D(E) ≃ B`, radial comparison `(D(E), S(E)) ≃ (E, E \ 0)`, the mod-2
Thom isomorphism `H^k(B; 𝔽₂) ≃ₗ H^{k+r}(E, E \ 0; 𝔽₂)`, and `w_r(E) = z^*(relToAbs U_E)`
to establish the mod-2 Gysin long exact sequence:

`⋯ → H^k(B; 𝔽₂) ──(· ⌣ w_r(E))──▶ H^{k+r}(B; 𝔽₂) ──(π^*)──▶ H^{k+r}(S(E); 𝔽₂) ──(δ)──▶ H^{k+1}(B; 𝔽₂) → ⋯`

## Main Results
- `gysinPullback_injective_of_lt`: `π^* : H^m(B; 𝔽₂) → H^m(S(E); 𝔽₂)` is injective for `m < r`.
- `gysinPullback_bijective_of_lt_pred`: `π^* : H^m(B; 𝔽₂) → H^m(S(E); 𝔽₂)` is bijective for `m + 1 < r`.
- `gysin_exact_at_base`, `gysin_exact_at_sphere`, `gysin_exact_at_cup`: exactness at all three
  positions for any positive rank `r = r' + 1`.
- Concrete non-vacuous sanity check on the trivial rank-2 bundle over `PUnit` (`S(ℝ² → pt) ≃ₜ S¹`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom

section GysinSetup

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  (r : ℕ) (E : B → Type)
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]

/-- Projection `S(E) → B` of the unit sphere bundle. -/
def sphereBundleProj : C(SphereBundle (EuclideanSpace ℝ (Fin r)) E, B) :=
  ⟨fun p => p.1.1, (FiberBundle.continuous_proj _ E).comp continuous_subtype_val⟩

/-- Projection `D(E) → B` of the closed unit disk bundle. -/
def diskBundleProj : C(DiskBundle (EuclideanSpace ℝ (Fin r)) E, B) :=
  ⟨fun p => p.1.1, (FiberBundle.continuous_proj _ E).comp continuous_subtype_val⟩

/-- Zero section `B → D(E)` landing in the closed unit disk bundle. -/
def diskBundleZero : C(B, DiskBundle (EuclideanSpace ℝ (Fin r)) E) :=
  ⟨fun b => ⟨zeroSection (EuclideanSpace ℝ (Fin r)) E b, by
      show ‖(0 : E b)‖ ≤ 1; rw [norm_zero]; exact zero_le_one⟩,
    (zeroSection (EuclideanSpace ℝ (Fin r)) E).continuous.subtype_mk fun b => by
      show ‖(0 : E b)‖ ≤ 1; rw [norm_zero]; exact zero_le_one⟩

/-- Inclusion `S(E) → D(E)` of the unit sphere bundle into the closed unit disk bundle. -/
def sphereBundleIncl : C(SphereBundle (EuclideanSpace ℝ (Fin r)) E, DiskBundle (EuclideanSpace ℝ (Fin r)) E) :=
  ⟨fun p => ⟨p.1, le_of_eq p.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Pullback `π^* : H^m(B; 𝔽₂) →ₗ H^m(S(E); 𝔽₂)` along the sphere bundle projection. -/
def gysinPullback (m : ℕ) :
    topCohomology B m →ₗ[ZMod 2] topCohomology (SphereBundle (EuclideanSpace ℝ (Fin r)) E) m :=
  Mod2CapProduct.cohomologyMap (topSSetMap (sphereBundleProj r E)) m

/-- Cup product with the top Stiefel–Whitney class `x ↦ x ⌣ w_r(E)`. -/
def gysinCup (m : ℕ) : topCohomology B m →ₗ[ZMod 2] topCohomology B (m + r) where
  toFun x := cup (topSSet B) x (bundleSWClass r E r)
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Disk-bundle homotopy equivalence `H^m(B; 𝔽₂) ≃ₗ H^m(D(E); 𝔽₂)` induced by `diskBundleProj`. -/
def diskBundleProjEquiv (m : ℕ) :
    topCohomology B m ≃ₗ[ZMod 2] topCohomology (DiskBundle (EuclideanSpace ℝ (Fin r)) E) m := by
  let F := EuclideanSpace ℝ (Fin r)
  have hbound : ∀ sd : unitInterval × DiskBundle F E,
      ‖(Bundle.TotalSpace.mk' F sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2)).2‖ ≤ 1 := fun sd => by
    change ‖(1 - (sd.1 : ℝ)) • sd.2.1.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr sd.1.2.2)]
    nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2, norm_nonneg sd.2.1.2]
  let H : ContinuousMap.Homotopy (ContinuousMap.id (DiskBundle F E))
      ((diskBundleZero r E).comp (diskBundleProj r E)) :=
    { toFun := fun sd => ⟨Bundle.TotalSpace.mk' F sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2), hbound sd⟩
      continuous_toFun := (continuous_bundle_smul E
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk hbound
      map_zero_left := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp)))
      map_one_left := fun ⟨⟨b, v⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
        change (1 - (1 : ℝ)) • v = (0 : E b); rw [sub_self, zero_smul]))) }
  exact
    { toFun := Mod2CapProduct.cohomologyMap (topSSetMap (diskBundleProj r E)) m
      invFun := Mod2CapProduct.cohomologyMap (topSSetMap (diskBundleZero r E)) m
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun x =>
        (topCohomologyMap_comp_eq_t (h := ContinuousMap.id B) (fun _ => rfl) m x).trans
          (topCohomologyMap_id_t (fun _ => rfl) m x)
      right_inv := fun y =>
        (topCohomologyMap_comp_eq_t (h := (diskBundleZero r E).comp (diskBundleProj r E))
          (fun _ => rfl) m y).trans
          ((LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H m).symm y).trans
            (topCohomologyMap_id_t (fun _ => rfl) m y)) }

/-- Simplicial isomorphism identifying `subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E)`
with `topSSet (SphereBundle F E)`. -/
private def sphereSubcomplexIso :
    ((subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E)
      (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) : _) : SSet.{0}) ≅
    topSSet (SphereBundle (EuclideanSpace ℝ (Fin r)) E) where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ =>
        ((TopCat.of (SphereBundle (EuclideanSpace ℝ (Fin r)) E)).toSSetObjEquiv m).symm <|
          ⟨fun t => ⟨(((TopCat.of (DiskBundle _ E)).toSSetObjEquiv m σ.1) t).1, σ.2 ⟨t, rfl⟩⟩,
            (continuous_subtype_val.comp ((TopCat.of (DiskBundle _ E)).toSSetObjEquiv m σ.1).continuous).subtype_mk _⟩
      naturality := fun _ _ _ => by
        ext σ; apply ((TopCat.of (SphereBundle (EuclideanSpace ℝ (Fin r)) E)).toSSetObjEquiv _).injective
        exact ContinuousMap.ext fun _ => rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun τ =>
        ⟨(topSSetMap (sphereBundleIncl r E)).app m τ,
          by rintro _ ⟨t, rfl⟩; exact (((TopCat.of (SphereBundle _ E)).toSSetObjEquiv m τ) t).2⟩
      naturality := fun _ _ _ => by
        ext τ; apply Subtype.ext
        apply ((TopCat.of (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).toSSetObjEquiv _).injective
        exact ContinuousMap.ext fun _ => rfl }
  hom_inv_id := by
    ext m σ; apply Subtype.ext
    apply ((TopCat.of (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).toSSetObjEquiv m).injective
    exact ContinuousMap.ext fun _ => rfl
  inv_hom_id := by
    ext m τ; apply ((TopCat.of (SphereBundle (EuclideanSpace ℝ (Fin r)) E)).toSSetObjEquiv m).injective
    exact ContinuousMap.ext fun _ => rfl

/-- Linear equivalence `H^m(S(E); 𝔽₂) ≃ₗ H^m(subspaceSubcomplex D(E) S(E); 𝔽₂)`. -/
private def sphereSubcomplexCohomologyEquiv (m : ℕ) :
    topCohomology (SphereBundle (EuclideanSpace ℝ (Fin r)) E) m ≃ₗ[ZMod 2]
      Mod2CapProduct.Cohomology
        ((subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E)
          (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) : _) : SSet.{0}) m :=
  { toFun := Mod2CapProduct.cohomologyMap (sphereSubcomplexIso r E).hom m
    invFun := Mod2CapProduct.cohomologyMap (sphereSubcomplexIso r E).inv m
    map_add' := map_add _, map_smul' := map_smul _
    left_inv := fun y => Quotient.inductionOn' y fun α => congrArg (cohomologyMk _ m) (Subtype.ext (funext fun σ =>
      congrArg α.1 (congrFun (congrArg (fun φ => φ.hom)
        (NatTrans.congr_app (sphereSubcomplexIso r E).inv_hom_id (op ⦋m⦌))) σ)))
    right_inv := fun z => Quotient.inductionOn' z fun α => congrArg (cohomologyMk _ m) (Subtype.ext (funext fun σ =>
      congrArg α.1 (congrFun (congrArg (fun φ => φ.hom)
        (NatTrans.congr_app (sphereSubcomplexIso r E).hom_inv_id (op ⦋m⦌))) σ))) }

omit [CompactSpace B] in
private lemma sphereSubcomplexEquiv_pullback (m : ℕ) (x : topCohomology B m) :
    sphereSubcomplexCohomologyEquiv r E m (gysinPullback r E m x) =
      Mod2CapProduct.cohomologyMap
        (subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E)
          (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)).ι m
        (diskBundleProjEquiv r E m x) := by
  refine Quotient.inductionOn' x fun α => ?_
  change cohomologyMk _ m _ = cohomologyMk _ m _
  apply congrArg (cohomologyMk _ m); apply Subtype.ext; funext ⟨σ, hσ⟩
  exact congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))

/-- Combined Thom-disk-sphere equivalence `H^k(B; 𝔽₂) ≃ₗ H^{k+r}(D(E), S(E); 𝔽₂)`. -/
def diskSphereThomEquiv
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (k : ℕ) :
    topCohomology B k ≃ₗ[ZMod 2]
      topRelCohomology (DiskBundle (EuclideanSpace ℝ (Fin r)) E)
        (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) (k + r) :=
  (thomCupEquiv r E k).trans
    ((diskBundleRelEquiv E hnorm (k + r)).trans (diskSphereRelEquiv E hnorm (k + r)))

/-- Compatibility of `diskSphereThomEquiv` with `relToAbs` and `gysinCup`:
`relToAbs (diskSphereThomEquiv k x) = diskBundleProjEquiv (k + r) (x ⌣ w_r(E))`. -/
lemma relToAbs_diskSphereThomEquiv
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (k : ℕ) (x : topCohomology B k) :
    relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E))
        (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)) (k + r)
        (diskSphereThomEquiv r E hnorm k x) =
      diskBundleProjEquiv r E (k + r) (gysinCup r E k x) := by
  apply (diskBundleProjEquiv r E (k + r)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change Mod2CapProduct.cohomologyMap (topSSetMap (diskBundleZero r E)) (k + r)
      (relToAbs _ _ (k + r) (diskSphereRelEquiv E hnorm (k + r)
        (diskBundleRelEquiv E hnorm (k + r) (thomCupEquiv r E k x)))) =
    cup (topSSet B) x (bundleSWClass r E r)
  rw [diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
  have h1 : relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E))
        (subspaceSubcomplex _ (diskSphereSet _ E)) (k + r)
        (topRelCohomologyMap (A := diskSphereSet _ E) (B := diskNonzeroSet _ E) (ContinuousMap.id _)
          (fun p hp hv => by
            change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp)
          (k + r) (topRelCohomologyMap (A := diskNonzeroSet _ E) (B := nonzeroSet _ E)
            ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) (k + r)
            (thomCupEquiv r E k x))) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) (k + r)
        (relToAbs (topSSet (Bundle.TotalSpace _ E)) (subspaceSubcomplex _ (nonzeroSet _ E)) (k + r)
          (thomCupEquiv r E k x)) := by
    refine (relToAbs_natural (topSSetMap (ContinuousMap.id _))
      (fun _ σ hσ => by
        rintro _ ⟨t, rfl⟩ hv
        have hp : ‖(((TopCat.of (DiskBundle _ E)).toSSetObjEquiv _ σ) t).1.2‖ = 1 := hσ ⟨t, rfl⟩
        have heq : (topSSetMap (ContinuousMap.id (DiskBundle (EuclideanSpace ℝ (Fin r)) E))).app _ σ = σ := by
          change (TopCat.toSSet.map (𝟙 _)).app _ σ = σ
          rw [CategoryTheory.Functor.map_id]; rfl
        change (((TopCat.of (DiskBundle _ E)).toSSetObjEquiv _
          ((topSSetMap (ContinuousMap.id (DiskBundle _ E))).app _ σ)) t).1.2 = 0 at hv
        rw [heq] at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp) (k + r) _).trans ?_
    rw [topCohomologyMap_id_t (fun _ => rfl)]
    exact relToAbs_natural (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩)
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩) (k + r) (thomCupEquiv r E k x)
  rw [h1, topCohomologyMap_comp_eq_t (h := zeroSection (EuclideanSpace ℝ (Fin r)) E) (fun _ => rfl)]
  change Mod2CapProduct.cohomologyMap (topSSetMap (zeroSection _ E)) (k + r)
      (relToAbs _ _ (k + r) (cupRelRight _ _
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) k x)
        (thomClass r E))) = _
  rw [relToAbs_cupRelRight, topCohomologyMap_cup_t,
    topCohomologyMap_comp_eq_t (h := ContinuousMap.id B) (fun _ => rfl),
    topCohomologyMap_id_t (fun _ => rfl), bundleSWClass_top_eq_euler r E]

/-- Vanishing of `H^m(D(E), S(E); 𝔽₂)` below the bundle rank `r`. -/
theorem diskSphere_relCohomology_lt_subsingleton
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    {m : ℕ} (hm : m < r) :
    Subsingleton (topRelCohomology (DiskBundle (EuclideanSpace ℝ (Fin r)) E)
      (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) m) :=
  ((diskBundleRelEquiv E hnorm m).trans (diskSphereRelEquiv E hnorm m)).toEquiv.subsingleton_congr.mp
    (thom_relCohomology_lt_subsingleton r E hm)

/-- Below the bundle rank (`m < r`), `π^* : H^m(B; 𝔽₂) → H^m(S(E); 𝔽₂)` is injective. -/
theorem gysinPullback_injective_of_lt
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    {m : ℕ} (hm : m < r) :
    Function.Injective (gysinPullback r E m) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hmem : diskBundleProjEquiv r E m x ∈ LinearMap.ker
      (Mod2CapProduct.cohomologyMap
        (subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E)
          (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)).ι m) := by
    rw [LinearMap.mem_ker, ← sphereSubcomplexEquiv_pullback, hx, map_zero]
  rw [← pairLES_exact_at_abs] at hmem
  rcases hmem with ⟨u, hu⟩
  have := diskSphere_relCohomology_lt_subsingleton r E hnorm hm
  rw [Subsingleton.elim u 0, map_zero] at hu
  exact (diskBundleProjEquiv r E m).injective (hu.symm.trans (map_zero _).symm)

/-- Strictly below `r - 1` (`m + 1 < r`), `π^* : H^m(B; 𝔽₂) → H^m(S(E); 𝔽₂)` is bijective. -/
theorem gysinPullback_bijective_of_lt_pred
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    {m : ℕ} (hm : m + 1 < r) :
    Function.Bijective (gysinPullback r E m) := by
  refine ⟨gysinPullback_injective_of_lt r E hnorm (Nat.lt_of_succ_lt hm), fun y => ?_⟩
  have := diskSphere_relCohomology_lt_subsingleton r E hnorm hm
  have hmem : sphereSubcomplexCohomologyEquiv r E m y ∈ LinearMap.ker
      (coboundaryConnect (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E))
        (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)) m) :=
    Subsingleton.elim _ 0
  rw [← pairLES_exact_at_sub] at hmem
  rcases hmem with ⟨z, hz⟩
  refine ⟨(diskBundleProjEquiv r E m).symm z, (sphereSubcomplexCohomologyEquiv r E m).injective ?_⟩
  rw [sphereSubcomplexEquiv_pullback, LinearEquiv.apply_symm_apply, hz]

end GysinSetup

/-! ### 2. Full Mod-2 Gysin Long Exact Sequence for Positive-Rank Bundles (`r = r' + 1`) -/

section PositiveRankGysin

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  (r' : ℕ) (E : B → Type)
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (r' + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r' + 1))) E]

/-- Gysin connecting homomorphism `δ : H^{k + r'}(S(E); 𝔽₂) →ₗ H^k(B; 𝔽₂)` for rank `r' + 1`. -/
def gysinPush
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖))
    (k : ℕ) :
    topCohomology (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) E) (k + r') →ₗ[ZMod 2]
      topCohomology B k :=
  (diskSphereThomEquiv (r' + 1) E hnorm k).symm.toLinearMap.comp <|
    (coboundaryConnect (topSSet (DiskBundle (EuclideanSpace ℝ (Fin (r' + 1))) E))
      (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin (r' + 1))) E)) (k + r')).comp
      (sphereSubcomplexCohomologyEquiv (r' + 1) E (k + r')).toLinearMap

/-- Exactness at `H^{k + (r' + 1)}(B; 𝔽₂)`: `range (· ⌣ w_{r'+1}) = ker (π^*)`. -/
theorem gysin_exact_at_base
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖))
    (k : ℕ) :
    LinearMap.range (gysinCup (r' + 1) E k) =
      LinearMap.ker (gysinPullback (r' + 1) E (k + (r' + 1))) := by
  ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    apply (sphereSubcomplexCohomologyEquiv (r' + 1) E (k + (r' + 1))).injective
    rw [map_zero, sphereSubcomplexEquiv_pullback, ← relToAbs_diskSphereThomEquiv (r' + 1) E hnorm k x]
    exact LinearMap.mem_ker.mp ((pairLES_exact_at_abs _ _ (k + (r' + 1))) ▸ ⟨_, rfl⟩)
  · intro hy
    have hmem : diskBundleProjEquiv (r' + 1) E (k + (r' + 1)) y ∈
        LinearMap.ker (Mod2CapProduct.cohomologyMap
          (subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin (r' + 1))) E)
            (diskSphereSet (EuclideanSpace ℝ (Fin (r' + 1))) E)).ι (k + (r' + 1))) := by
      rw [LinearMap.mem_ker, ← sphereSubcomplexEquiv_pullback, hy, map_zero]
    rw [← pairLES_exact_at_abs] at hmem
    rcases hmem with ⟨u, hu⟩
    let x := (diskSphereThomEquiv (r' + 1) E hnorm k).symm u
    refine ⟨x, (diskBundleProjEquiv (r' + 1) E (k + (r' + 1))).injective ?_⟩
    rw [← relToAbs_diskSphereThomEquiv (r' + 1) E hnorm k x,
      LinearEquiv.apply_symm_apply, hu]

/-- Exactness at `H^{k + r'}(S(E); 𝔽₂)`: `range (π^*) = ker (gysinPush)`. -/
theorem gysin_exact_at_sphere
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖))
    (k : ℕ) :
    LinearMap.range (gysinPullback (r' + 1) E (k + r')) =
      LinearMap.ker (gysinPush r' E hnorm k) := by
  ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker, gysinPush, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
  change (∃ x, gysinPullback (r' + 1) E (k + r') x = y) ↔
    sphereSubcomplexCohomologyEquiv (r' + 1) E (k + r') y ∈ LinearMap.ker (coboundaryConnect _ _ (k + r'))
  rw [← pairLES_exact_at_sub, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨diskBundleProjEquiv (r' + 1) E (k + r') x, (sphereSubcomplexEquiv_pullback _ E _ x).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨(diskBundleProjEquiv (r' + 1) E (k + r')).symm z,
      (sphereSubcomplexCohomologyEquiv (r' + 1) E (k + r')).injective ?_⟩
    rw [sphereSubcomplexEquiv_pullback, LinearEquiv.apply_symm_apply, hz]

/-- Exactness at `H^k(B; 𝔽₂)`: `range (gysinPush) = ker (· ⌣ w_{r'+1})`. -/
theorem gysin_exact_at_cup
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖))
    (k : ℕ) :
    LinearMap.range (gysinPush r' E hnorm k) = LinearMap.ker (gysinCup (r' + 1) E k) := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  have hker_iff : gysinCup (r' + 1) E k x = 0 ↔
      diskSphereThomEquiv (r' + 1) E hnorm k x ∈ LinearMap.ker
        (relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin (r' + 1))) E))
          (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin (r' + 1))) E)) (k + r' + 1)) := by
    rw [LinearMap.mem_ker]
    change gysinCup (r' + 1) E k x = 0 ↔
      relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin (r' + 1))) E))
        (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin (r' + 1))) E)) (k + (r' + 1))
        (diskSphereThomEquiv (r' + 1) E hnorm k x) = 0
    rw [relToAbs_diskSphereThomEquiv (r' + 1) E hnorm k x, LinearEquiv.map_eq_zero_iff]
  rw [hker_iff, ← pairLES_exact_at_rel (topSSet (DiskBundle (EuclideanSpace ℝ (Fin (r' + 1))) E))
    (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin (r' + 1))) E)) (k + r'), LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨sphereSubcomplexCohomologyEquiv (r' + 1) E (k + r') y, ?_⟩
    exact ((diskSphereThomEquiv (r' + 1) E hnorm k).apply_symm_apply _).symm
  · rintro ⟨z, hz⟩
    refine ⟨(sphereSubcomplexCohomologyEquiv (r' + 1) E (k + r')).symm z, ?_⟩
    simp only [gysinPush, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]

end PositiveRankGysin

/-! ### 3. Concrete Non-Vacuous Sanity Check: `S(ℝ² → pt) ≃ₜ S¹` -/

/-- Non-vacuous sanity check on the trivial rank-2 bundle over `PUnit`:
`π^* : H^0(PUnit; 𝔽₂) → H^0(S(ℝ² → pt); 𝔽₂)` is bijective and
`gysinPush : H^1(S(ℝ² → pt); 𝔽₂) → H^0(PUnit; 𝔽₂)` is surjective (hence `H^1(S(ℝ² → pt); 𝔽₂)` is
nontrivial, recovering `H^1(S¹; 𝔽₂) ≃ₗ 𝔽₂`). -/
theorem mod2Gysin_trivialRank2_punit_sanity :
    let E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))
    let hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E => ‖p.2‖) :=
      continuous_iff_continuousAt.mpr fun _ => continuous_norm.continuousAt.comp
        ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 2)) (E := E) id).mp
          continuousAt_id).2
    Function.Bijective (gysinPullback 2 E 0) ∧
    Function.Surjective (gysinPush 1 E hnorm 0) ∧
    Nontrivial (topCohomology (SphereBundle (EuclideanSpace ℝ (Fin 2)) E) 1) := by
  intro E hnorm
  have hbij0 : Function.Bijective (gysinPullback 2 E 0) :=
    gysinPullback_bijective_of_lt_pred 2 E hnorm (by omega)
  have hsurj : Function.Surjective (gysinPush 1 E hnorm 0) := by
    intro x
    have hmem : x ∈ LinearMap.ker (gysinCup 2 E 0) := by
      rw [LinearMap.mem_ker]
      have h0 : ∀ z : topCohomology PUnit.{1} 2, z = 0 := fun z =>
        Quotient.inductionOn' z fun α => (Submodule.Quotient.mk_eq_zero _).mpr <|
          ⟨fun _ => α.1 (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋2⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩),
            Subtype.ext (funext fun σ => by
              have hσ : σ = ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋2⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩ :=
                ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋2⦌)).injective (ContinuousMap.ext fun _ => rfl)
              rw [hσ]; change ∑ _ : Fin 3, α.1 _ = α.1 _
              rw [Fin.sum_univ_three, zmod2_add_self, zero_add])⟩
      exact h0 _
    rw [← gysin_exact_at_cup 1 E hnorm 0] at hmem
    exact hmem
  refine ⟨hbij0, hsurj, ?_⟩
  obtain ⟨y, hy⟩ := hsurj (cohomologyOne (topSSet PUnit.{1}))
  refine ⟨⟨y, 0, fun h0 => ?_⟩⟩
  rw [h0, map_zero] at hy
  have h1 : cohomologyOne (topSSet PUnit.{1}) ≠ 0 := fun hz => by
    have h2 : cochainOne (topSSet PUnit.{1}) = 0 :=
      congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hz)
    exact one_ne_zero (congrFun h2 (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm
      ⟨fun _ => PUnit.unit, continuous_const⟩))
  exact h1 hy.symm

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
