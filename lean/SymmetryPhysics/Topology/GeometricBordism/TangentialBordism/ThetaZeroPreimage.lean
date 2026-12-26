/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaFiberSard
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HalfSmashHomotopyLift
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomBordism
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomFiberHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomTubeHomotopy

/-!
# Zero-Section Preimage `θ`-Manifolds and Matrix-Choice Independence

Given a ball-supported map `h : ℝ^{n+k} → HalfSmash X (Mθ θ)` whose `MO`-projection is transverse
to `zeroSection k N`, constructs its `θ`-singular preimage manifold and proves independence of
both the Kato `SO(N)`-lift and the Sard perturbation matrix:

1. `zeroPreimageX`, `zeroPreimageB`, `zeroPreimagePlanePath`, `zeroPreimageThetaManifoldOfSOLift`,
   and `zeroPreimageThetaManifoldWithMatrix`.
2. `zeroPreimageThetaManifoldOfSOLift_bordant`: any two `SO(N)`-lifts of the same Grassmannian
   homotopy yield `θ`-bordant manifolds via `verticalHomotopyBetweenSOLifts` and
   `thetaBordism_of_vertical_lift_homotopy`.
3. `zeroPreimageThetaManifoldWithMatrix_bordant`: matrix-choice independence (`1 ≤ k`,
   `n + k + 2 ≤ N`) via `exists_connectingMatrix_on_compact`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Transversality
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Zero-Preimage Extraction and Kato-Lifted `θ`-Manifold -/

section ZeroPreimageTheta

lemma zeroPreimage_ne_base {m k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    [TopologicalSpace X] (h : BallSupportedTheta m k N θ X) (x : ZeroPreimage h.toMO) :
    h.toContinuousMap x.1 ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
  (halfSmashToMO_mem_openDiskMO_iff (h.toContinuousMap x.1)).mp
    (zeroSection_subset_openDiskMO zero_lt_one x.2)

/-- Continuous target map `ZeroPreimage h.toMO → X` extracted from `h : BallSupportedTheta`. -/
def zeroPreimageX {m k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta m k N θ X) : C(ZeroPreimage h.toMO, X) :=
  ⟨fun x => (liftHalfSmashOpen (zeroPreimage_ne_base h x)).1,
    continuous_fst.comp <| (isOpenEmbedding_openDiskToHalfSmash θ).continuous_iff.mpr <| by
      have heq : openDiskToHalfSmash X θ ∘ (fun x : ZeroPreimage h.toMO =>
          liftHalfSmashOpen (zeroPreimage_ne_base h x)) = fun x => h.toContinuousMap x.1 :=
        funext fun x => openDiskToHalfSmash_liftHalfSmashOpen _
      rw [heq]; exact h.toContinuousMap.continuous.comp continuous_subtype_val⟩

/-- Continuous classifying map `ZeroPreimage h.toMO → θ.B` extracted from `h : BallSupportedTheta`. -/
def zeroPreimageB {m k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta m k N θ X) : C(ZeroPreimage h.toMO, θ.B) :=
  ⟨fun x => (liftHalfSmashOpen (zeroPreimage_ne_base h x)).2.1.1,
    (Pullback.continuous_proj _ _ θ.map).comp <| continuous_subtype_val.comp <| continuous_snd.comp <|
      (isOpenEmbedding_openDiskToHalfSmash θ).continuous_iff.mpr <| by
        have heq : openDiskToHalfSmash X θ ∘ (fun x : ZeroPreimage h.toMO =>
            liftHalfSmashOpen (zeroPreimage_ne_base h x)) = fun x => h.toContinuousMap x.1 :=
          funext fun x => openDiskToHalfSmash_liftHalfSmashOpen _
        rw [heq]; exact h.toContinuousMap.continuous.comp continuous_subtype_val⟩

lemma liftOpenDisk_of_smoothNearZero {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k N : ℕ} {f' : E' → MO k N} {S' : Set E'} (D' : SmoothNearZeroData f' S')
    {z : E'} (hz : z ∈ D'.nbhd) :
    liftOpenDisk (D'.mapsTo_openDisk hz) =
      ⟨Bundle.TotalSpace.mk (D'.baseProj z hz) ⟨D'.fiberVec z, D'.fiberVec_mem z hz⟩,
        D'.fiberVec_norm_lt z hz⟩ := by
  apply (isOpenEmbedding_openDiskToMO k N).injective
  rw [openDiskToMO_liftOpenDisk, D'.eq_mkMO z hz, openDiskToMO,
    mkMO_of_norm_le_one (by rw [grProjVec_eq_self (D'.fiberVec_mem z hz)]; exact (D'.fiberVec_norm_lt z hz).le)]
  exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl
    (heq_of_eq (Subtype.ext (grProjVec_eq_self (D'.fiberVec_mem z hz))))))

lemma zeroPreimageB_map {m k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta m k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (x : ZeroPreimage h.toMO) :
    θ.map (zeroPreimageB h x) = T_h.baseProj x.1 (T_h.zero_subset ⟨mem_univ _, x.2⟩) := by
  have hxD := T_h.zero_subset ⟨mem_univ _, x.2⟩
  have h1 := liftOpenDisk_halfSmashToMO (zeroPreimage_ne_base h x)
  have h2 := liftOpenDisk_of_smoothNearZero T_h.toSmoothNearZeroData hxD
  have hmid : liftOpenDisk ((halfSmashToMO_mem_openDiskMO_iff (h.toContinuousMap x.1)).mpr
      (zeroPreimage_ne_base h x)) = liftOpenDisk (T_h.mapsTo_openDisk hxD) :=
    (isOpenEmbedding_openDiskToMO k N).injective (by rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk]; rfl)
  exact congrArg (fun p : OpenDiskBundle k N => p.1.1) (h1.symm.trans (hmid.trans h2))

lemma contMDiff_fderiv_zeroPreimage {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T_h : TransverseZeroData h.toContinuousMap Set.univ) :
    letI := chartedSpaceZeroPreimage h T_h
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞
      (fun x : ZeroPreimage h => fderiv ℝ T_h.fiberVec x.1) := by
  let _ := chartedSpaceZeroPreimage h T_h; have _ := isManifold_zeroPreimage h T_h
  have hfd_cd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ T_h.fiberVec z) T_h.nbhd :=
    T_h.contDiffOn_fiber.fderiv_of_isOpen (m := ∞) T_h.isOpen_nbhd (by simp)
  intro x₀
  exact (hfd_cd.contDiffAt (T_h.isOpen_nbhd.mem_nhds (T_h.zero_subset ⟨mem_univ _, x₀.2⟩))).contMDiffAt.comp
    x₀ (contMDiff_zeroPreimage_val h T_h x₀)

/-- Grassmannian homotopy `I × ZeroPreimage h.toMO → Gr_k(ℝ^N)` from `T_h.baseProj` to
`normalGaussMap` determined by a good perturbation matrix `P_vec`. -/
def zeroPreimagePlanePath {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (hN0 : n + k ≤ N) (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec) :
    C(unitInterval × ZeroPreimage h.toMO, Grassmannian k N) := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h; have _ := isManifold_zeroPreimage h.toMO T_h
  let A : ZeroPreimage h.toMO → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun x => fderiv ℝ T_h.fiberVec x.1
  let L := matrixNormalHomotopy hN0 A P_vec
  have hL_cont : Continuous L :=
    (continuous_matrixNormalHomotopy hN0 (contMDiff_fderiv_zeroPreimage h.toMO T_h).continuous
      (continuous_const (y := P_vec))).comp (continuous_const.prodMk continuous_id :
        Continuous (fun p : unitInterval × ZeroPreimage h.toMO => ((), p)))
  have hL_inj : ∀ p : unitInterval × ZeroPreimage h.toMO,
      ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k))) p.2,
        L p v = 0 → v = 0 := fun p v hv h0 =>
    matrixNormalHomotopy_injective hN0 (fun x _ w hw h => fderiv_fiberVec_injOn_normal x w hw h)
      hP (mem_univ p.2) hv h0
  exact ⟨fun p => grassmannianOfSubmodule
      (Submodule.map (L p).toLinearMap (normalSubspace n Subtype.val p.2))
      (finrank_map_normalSubspace (mfderiv_zeroPreimage_val_injective h.toMO T_h) (L p) (hL_inj p)),
    continuous_grassmannianOfNormalFamily (contMDiff_zeroPreimage_val h.toMO T_h)
      (mfderiv_zeroPreimage_val_injective h.toMO T_h) hL_cont hL_inj⟩

lemma zeroPreimagePlanePath_zero {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    [TopologicalSpace X] (h : BallSupportedTheta (n + k) k N θ X)
    (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ) (hN0 : n + k ≤ N)
    (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec)
    (x : ZeroPreimage h.toMO) :
    zeroPreimagePlanePath h T_h hN0 P_vec hP (0, x) = θ.map (zeroPreimageB h x) := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h
  rw [zeroPreimageB_map h T_h x]
  dsimp only [zeroPreimagePlanePath, ContinuousMap.coe_mk]
  refine grassmannianOfSubmodule_eq_of_mem_iff _ _ fun w => ?_
  rw [matrixNormalHomotopy_zero]
  exact fderiv_fiberVec_range_normal x (T_h.zero_subset ⟨mem_univ _, x.2⟩) w

lemma zeroPreimagePlanePath_one {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    [TopologicalSpace X] (h : BallSupportedTheta (n + k) k N θ X)
    (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ) (hN0 : n + k ≤ N)
    (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec)
    (x : ZeroPreimage h.toMO) :
    letI := chartedSpaceZeroPreimage h.toMO T_h
    zeroPreimagePlanePath h T_h hN0 P_vec hP (1, x) =
      normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (mfderiv_zeroPreimage_val_injective h.toMO T_h) hN0 x := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h
  dsimp only [zeroPreimagePlanePath, ContinuousMap.coe_mk]
  refine grassmannianOfSubmodule_eq_of_mem_iff _ _ fun w => ?_
  rw [matrixNormalHomotopy_one]
  refine ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ normalGaussMap_mulVec_padVec (mfderiv_zeroPreimage_val_injective h.toMO T_h) hN0 hv,
    fun hw => ?_⟩
  have hmul : normalProjMatrix n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k))) hN0 x *ᵥ w =
      (w : Fin N → ℝ) := hw
  rw [normalProjMatrix_mulVec] at hmul
  exact ⟨normalProj n Subtype.val x (projVec hN0 w), normalProj_mem _ x _, PiLp.ext fun i => congrFun hmul i⟩

/-- Build a `ThetaSingularManifold` on `ZeroPreimage h.toMO` from any continuous normal `θ`-lift. -/
def zeroPreimageThetaManifoldOfLift {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    [TopologicalSpace X] (h : BallSupportedTheta (n + k) k N θ X)
    (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ) (hN0 : n + k ≤ N)
    (liftB : C(ZeroPreimage h.toMO, θ.B))
    (hliftB : letI := chartedSpaceZeroPreimage h.toMO T_h
      ∀ x, θ.map (liftB x) =
        normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (mfderiv_zeroPreimage_val_injective h.toMO T_h) hN0 x) :
    ThetaSingularManifold n k N hN0 θ X :=
  letI := chartedSpaceZeroPreimage h.toMO T_h
  haveI := isManifold_zeroPreimage h.toMO T_h
  { M := ZeroPreimage h.toMO, e := Subtype.val, e_smooth := contMDiff_zeroPreimage_val h.toMO T_h
    e_inj := Subtype.val_injective, e_imm := mfderiv_zeroPreimage_val_injective h.toMO T_h
    f := zeroPreimageX h
    lift := ⟨liftB, hliftB⟩ }

/-- Build a `ThetaSingularManifold` on `ZeroPreimage h.toMO` from any `SO(N)`-lift `A_so` of
`zeroPreimagePlanePath h T_h hN0 P_vec hP`. -/
def zeroPreimageThetaManifoldOfSOLift {n k N : ℕ} {θ : TangentialStructure k N}
    [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (hN0 : n + k ≤ N) (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec)
    (A_so : C(unitInterval × ZeroPreimage h.toMO, Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hA_act : ∀ s x, A_so (s, x) • zeroPreimagePlanePath h T_h hN0 P_vec hP (0, x) =
      zeroPreimagePlanePath h T_h hN0 P_vec hP (s, x)) :
    ThetaSingularManifold n k N hN0 θ X :=
  zeroPreimageThetaManifoldOfLift h T_h hN0
    ⟨fun x => SOEquivariantStructure.act (A_so (1, x)) (zeroPreimageB h x),
      SOEquivariantStructure.continuous_act.comp
        ((A_so.continuous.comp (continuous_const.prodMk continuous_id)).prodMk (zeroPreimageB h).continuous)⟩
    (fun x => by
      let _ := chartedSpaceZeroPreimage h.toMO T_h
      change θ.map (SOEquivariantStructure.act (A_so (1, x)) (zeroPreimageB h x)) =
        normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (mfderiv_zeroPreimage_val_injective h.toMO T_h) hN0 x
      rw [SOEquivariantStructure.map_act, ← zeroPreimagePlanePath_zero h T_h hN0 P_vec hP x,
        hA_act 1 x, zeroPreimagePlanePath_one h T_h hN0 P_vec hP x])

/-- Canonical `ThetaSingularManifold` on `ZeroPreimage h.toMO` associated to a good matrix `P_vec`. -/
def zeroPreimageThetaManifoldWithMatrix {n k N : ℕ} {θ : TangentialStructure k N}
    [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (hN0 : n + k ≤ N) (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec) :
    ThetaSingularManifold n k N hN0 θ X :=
  let hLift := exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 P_vec hP)
  zeroPreimageThetaManifoldOfSOLift h T_h hN0 P_vec hP hLift.choose hLift.choose_spec.2.1

/-! ### 2. `SO(N)`-Lift Independence and Matrix-Choice Independence -/

/-- Any two `SO(N)`-lifts of the same `zeroPreimagePlanePath` give `θ`-bordant manifolds via
`verticalHomotopyBetweenSOLifts` and `thetaBordism_of_vertical_lift_homotopy`. -/
theorem zeroPreimageThetaManifoldOfSOLift_bordant {n k N : ℕ} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec)
    (A₁ A₂ : C(unitInterval × ZeroPreimage h.toMO, Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hA₁0 : ∀ x, A₁ (0, x) = 1) (hA₂0 : ∀ x, A₂ (0, x) = 1)
    (hA₁_act : ∀ s x, A₁ (s, x) • zeroPreimagePlanePath h T_h (by omega) P_vec hP (0, x) =
      zeroPreimagePlanePath h T_h (by omega) P_vec hP (s, x))
    (hA₂_act : ∀ s x, A₂ (s, x) • zeroPreimagePlanePath h T_h (by omega) P_vec hP (0, x) =
      zeroPreimagePlanePath h T_h (by omega) P_vec hP (s, x)) :
    ThetaBordant hN1
      (zeroPreimageThetaManifoldOfSOLift h T_h (by omega) P_vec hP A₁ hA₁_act)
      (zeroPreimageThetaManifoldOfSOLift h T_h (by omega) P_vec hP A₂ hA₂_act) := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h
  have _ := isManifold_zeroPreimage h.toMO T_h
  have hN0 : n + k ≤ N := by omega
  obtain ⟨B, hB0, hB1, hBsmul⟩ := verticalHomotopyBetweenSOLifts
    (zeroPreimagePlanePath h T_h hN0 P_vec hP) A₂ A₁ hA₂0 hA₁0 hA₂_act hA₁_act
  let H : C(unitInterval × ZeroPreimage h.toMO, θ.B) :=
    ⟨fun p => SOEquivariantStructure.act (B p) (zeroPreimageB h p.2),
      SOEquivariantStructure.continuous_act.comp
        (B.continuous.prodMk ((zeroPreimageB h).continuous.comp continuous_snd))⟩
  refine ⟨thetaBordism_of_vertical_lift_homotopy hN1
    (zeroPreimageThetaManifoldOfSOLift h T_h hN0 P_vec hP A₁ hA₁_act)
    (zeroPreimageThetaManifoldOfSOLift h T_h hN0 P_vec hP A₂ hA₂_act).lift H
    (fun x => by
      change SOEquivariantStructure.act (B (0, x)) (zeroPreimageB h x) =
        SOEquivariantStructure.act (A₁ (1, x)) (zeroPreimageB h x)
      rw [hB0 x])
    (fun x => by
      change SOEquivariantStructure.act (B (1, x)) (zeroPreimageB h x) =
        SOEquivariantStructure.act (A₂ (1, x)) (zeroPreimageB h x)
      rw [hB1 x])
    (fun u x => by
      change θ.map (SOEquivariantStructure.act (B (u, x)) (zeroPreimageB h x)) =
        normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (mfderiv_zeroPreimage_val_injective h.toMO T_h) hN0 x
      rw [SOEquivariantStructure.map_act, ← zeroPreimagePlanePath_zero h T_h hN0 P_vec hP x,
        hBsmul u x, zeroPreimagePlanePath_one h T_h hN0 P_vec hP x])⟩

private def zeroPreimagePlanePathFamily {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    [TopologicalSpace X] (h : BallSupportedTheta (n + k) k N θ X)
    (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ) (hN0 : n + k ≤ N)
    (Pfn : unitInterval → EuclideanSpace ℝ (Fin ((n + k) * N))) (hPfn_cont : Continuous Pfn)
    (hPfn : ∀ u : unitInterval, letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ (Pfn u)) :
    C(unitInterval × (unitInterval × ZeroPreimage h.toMO), Grassmannian k N) where
  toFun p := zeroPreimagePlanePath h T_h hN0 (Pfn p.2.1) (hPfn p.2.1) (p.1, p.2.2)
  continuous_toFun := by
    let _ := chartedSpaceZeroPreimage h.toMO T_h
    have _ := isManifold_zeroPreimage h.toMO T_h
    let A_f : ZeroPreimage h.toMO → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      fun x => fderiv ℝ T_h.fiberVec x.1
    let L2 : (unitInterval × unitInterval) × ZeroPreimage h.toMO →
        (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      fun q => matrixNormalHomotopy hN0 A_f (Pfn q.1.2) (q.1.1, q.2)
    have hL2_cont : Continuous L2 :=
      (continuous_matrixNormalHomotopy hN0 (contMDiff_fderiv_zeroPreimage h.toMO T_h).continuous hPfn_cont).comp
        ((continuous_snd.comp continuous_fst).prodMk ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    have hL2_inj : ∀ q : (unitInterval × unitInterval) × ZeroPreimage h.toMO,
        ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k))) q.2,
          L2 q v = 0 → v = 0 := fun q v hv h0 =>
      matrixNormalHomotopy_injective hN0 (fun x _ w hw h => fderiv_fiberVec_injOn_normal x w hw h)
        (hPfn q.1.2) (mem_univ q.2) hv h0
    exact ((continuous_grassmannianOfNormalFamily (contMDiff_zeroPreimage_val h.toMO T_h)
      (mfderiv_zeroPreimage_val_injective h.toMO T_h) hL2_cont hL2_inj).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).congr
      fun p => by dsimp only [Function.comp_apply, zeroPreimagePlanePath, ContinuousMap.coe_mk]

private lemma zeroPreimageThetaManifoldOfLift_bordant {n k N : ℕ} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (lift₀ lift₁ : C(ZeroPreimage h.toMO, θ.B))
    (h₀ : letI := chartedSpaceZeroPreimage h.toMO T_h
      ∀ x, θ.map (lift₀ x) =
        normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (mfderiv_zeroPreimage_val_injective h.toMO T_h) (by omega) x)
    (h₁ : letI := chartedSpaceZeroPreimage h.toMO T_h
      ∀ x, θ.map (lift₁ x) =
        normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (mfderiv_zeroPreimage_val_injective h.toMO T_h) (by omega) x)
    (H : C(unitInterval × ZeroPreimage h.toMO, θ.B))
    (hH0 : ∀ x, H (0, x) = lift₀ x) (hH1 : ∀ x, H (1, x) = lift₁ x)
    (hHmap : letI := chartedSpaceZeroPreimage h.toMO T_h
      ∀ u x, θ.map (H (u, x)) =
        normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (mfderiv_zeroPreimage_val_injective h.toMO T_h) (by omega) x) :
    ThetaBordant hN1
      (zeroPreimageThetaManifoldOfLift h T_h (by omega) lift₀ h₀)
      (zeroPreimageThetaManifoldOfLift h T_h (by omega) lift₁ h₁) :=
  ⟨thetaBordism_of_vertical_lift_homotopy hN1
    (zeroPreimageThetaManifoldOfLift h T_h (by omega) lift₀ h₀)
    ⟨lift₁, h₁⟩ H hH0 hH1 hHmap⟩

private lemma zeroPreimageThetaManifoldWithMatrix_bordant_of_path {n k N : ℕ} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (Pfn : unitInterval → EuclideanSpace ℝ (Fin ((n + k) * N))) (hPfn_cont : Continuous Pfn)
    (hPfn : ∀ u : unitInterval, letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ (Pfn u)) :
    ThetaBordant hN1
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) (Pfn 0) (hPfn 0))
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) (Pfn 1) (hPfn 1)) := by
  have hN0 : n + k ≤ N := by omega
  let P2 := zeroPreimagePlanePathFamily h T_h hN0 Pfn hPfn_cont hPfn
  obtain ⟨A2, hA2_0, hA2_act, _⟩ := exists_soLift_of_homotopy P2
  let A2_at : unitInterval → C(unitInterval × ZeroPreimage h.toMO, Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    fun u => ⟨fun p => A2 (p.1, (u, p.2)),
      A2.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  have hA2_at_act : ∀ u s x,
      A2_at u (s, x) • zeroPreimagePlanePath h T_h hN0 (Pfn u) (hPfn u) (0, x) =
        zeroPreimagePlanePath h T_h hN0 (Pfn u) (hPfn u) (s, x) := fun u s x => hA2_act s (u, x)
  obtain ⟨B₀⟩ := zeroPreimageThetaManifoldOfSOLift_bordant hN1 h T_h (Pfn 0) (hPfn 0) _ (A2_at 0)
    (exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 (Pfn 0) (hPfn 0))).choose_spec.1
    (fun x => hA2_0 (0, x))
    (exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 (Pfn 0) (hPfn 0))).choose_spec.2.1 (hA2_at_act 0)
  obtain ⟨B₁⟩ := zeroPreimageThetaManifoldOfSOLift_bordant hN1 h T_h (Pfn 1) (hPfn 1) (A2_at 1) _
    (fun x => hA2_0 (1, x))
    (exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 (Pfn 1) (hPfn 1))).choose_spec.1
    (hA2_at_act 1) (exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 (Pfn 1) (hPfn 1))).choose_spec.2.1
  let Hmid : C(unitInterval × ZeroPreimage h.toMO, θ.B) :=
    ⟨fun p => SOEquivariantStructure.act (A2 (1, p)) (zeroPreimageB h p.2),
      SOEquivariantStructure.continuous_act.comp
        ((A2.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
          ((zeroPreimageB h).continuous.comp continuous_snd))⟩
  have hBmid : ThetaBordant hN1
      (zeroPreimageThetaManifoldOfSOLift h T_h hN0 (Pfn 0) (hPfn 0) (A2_at 0) (hA2_at_act 0))
      (zeroPreimageThetaManifoldOfSOLift h T_h hN0 (Pfn 1) (hPfn 1) (A2_at 1) (hA2_at_act 1)) :=
    zeroPreimageThetaManifoldOfLift_bordant hN1 h T_h _ _ _ _ Hmid
      (fun _ => rfl) (fun _ => rfl) (fun u x => by
        let _ := chartedSpaceZeroPreimage h.toMO T_h
        change θ.map (SOEquivariantStructure.act (A2_at u (1, x)) (zeroPreimageB h x)) =
          normalGaussMap n (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
            (mfderiv_zeroPreimage_val_injective h.toMO T_h) hN0 x
        rw [SOEquivariantStructure.map_act, ← zeroPreimagePlanePath_zero h T_h hN0 (Pfn u) (hPfn u) x,
          hA2_at_act u 1 x, zeroPreimagePlanePath_one h T_h hN0 (Pfn u) (hPfn u) x])
  rcases hBmid with ⟨Bmid⟩
  exact ⟨(B₀.trans Bmid).trans B₁⟩

/-- **Matrix-choice independence (`1 ≤ k`, `n + k + 2 ≤ N`):** any two good perturbation matrices
`P₀, P₁` for `(h, T_h)` yield `θ`-bordant `ThetaSingularManifold`s. -/
theorem zeroPreimageThetaManifoldWithMatrix_bordant {n k N : ℕ} (hk : 1 ≤ k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (P₀ P₁ : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP₀ : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P₀)
    (hP₁ : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P₁) :
    ThetaBordant (by omega)
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) P₀ hP₀)
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) P₁ hP₁) := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h; have _ := isManifold_zeroPreimage h.toMO T_h
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_connectingMatrix_on_compact hk hN2
    (contMDiff_zeroPreimage_val h.toMO T_h) (mfderiv_zeroPreimage_val_injective h.toMO T_h)
    isCompact_univ (contMDiff_fderiv_zeroPreimage h.toMO T_h) hP₀ hP₁
  have hQ : IsGoodPerturbMatrix (by omega : n + k ≤ N)
      (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
      (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ Q := by simpa using hQ₀ 1
  obtain ⟨B₀⟩ := zeroPreimageThetaManifoldWithMatrix_bordant_of_path (by omega) h T_h
    (fun u => (1 - (u : ℝ)) • P₀ + (u : ℝ) • Q)
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)) hQ₀
  obtain ⟨B₁⟩ := zeroPreimageThetaManifoldWithMatrix_bordant_of_path (by omega) h T_h
    (fun u => (1 - (u : ℝ)) • P₁ + (u : ℝ) • Q)
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)) hQ₁
  have hcongr : ∀ {P Q' : EuclideanSpace ℝ (Fin ((n + k) * N))} (hPQ : P = Q')
      (hP' : IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P)
      (hQ' : IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ Q'),
      zeroPreimageThetaManifoldWithMatrix h T_h (by omega) P hP' =
        zeroPreimageThetaManifoldWithMatrix h T_h (by omega) Q' hQ' := by
    intro P Q' hPQ hP' hQ'; subst hPQ; rfl
  have hB₀' : ThetaBordant (by omega)
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) P₀ hP₀)
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) Q hQ) := by
    rw [← hcongr (by simp : (1 - ((0 : unitInterval) : ℝ)) • P₀ + ((0 : unitInterval) : ℝ) • Q = P₀) (hQ₀ 0) hP₀,
      ← hcongr (by simp : (1 - ((1 : unitInterval) : ℝ)) • P₀ + ((1 : unitInterval) : ℝ) • Q = Q) (hQ₀ 1) hQ]
    exact ⟨B₀⟩
  have hB₁' : ThetaBordant (by omega)
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) P₁ hP₁)
      (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) Q hQ) := by
    rw [← hcongr (by simp : (1 - ((0 : unitInterval) : ℝ)) • P₁ + ((0 : unitInterval) : ℝ) • Q = P₁) (hQ₁ 0) hP₁,
      ← hcongr (by simp : (1 - ((1 : unitInterval) : ℝ)) • P₁ + ((1 : unitInterval) : ℝ) • Q = Q) (hQ₁ 1) hQ]
    exact ⟨B₁⟩
  rcases hB₀' with ⟨B₀'⟩; rcases hB₁' with ⟨B₁'⟩
  exact ⟨B₀'.trans (B₁'.symm hN2)⟩

end ZeroPreimageTheta

section CollarClampAndMatrix

/-- Piecewise-linear collar clamp `ρ : ℝ → [0, 1]` collapsing `(-∞, 1/32]` to `0` and `[31/32, ∞)`
to `1`, while preserving `(-∞, 1/16)` and `(15/16, ∞)` and fixing `[1/16, 15/16]`. -/
def collarClamp (t : ℝ) : ℝ :=
  max 0 (min 1 (max (min (2 * t - 1 / 16) t) (2 * t - 15 / 16)))

lemma continuous_collarClamp : Continuous collarClamp :=
  continuous_const.max (continuous_const.min
    ((((continuous_const.mul continuous_id).sub continuous_const).min continuous_id).max
      ((continuous_const.mul continuous_id).sub continuous_const)))

lemma collarClamp_mem_Icc (t : ℝ) : collarClamp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma collarClamp_eq_zero {t : ℝ} (ht : t ≤ 1 / 32) : collarClamp t = 0 := by
  unfold collarClamp
  exact max_eq_left (min_le_of_right_le (max_le (min_le_of_left_le (by linarith)) (by linarith)))

lemma collarClamp_eq_one {t : ℝ} (ht : 31 / 32 ≤ t) : collarClamp t = 1 := by
  unfold collarClamp
  rw [min_eq_left (le_max_of_le_right (by linarith)), max_eq_right zero_le_one]

lemma collarClamp_lt_left {t : ℝ} (ht : t < 1 / 16) : collarClamp t < 1 / 16 := by
  unfold collarClamp
  exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _)
    (max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith)))

lemma collarClamp_gt_right {t : ℝ} (ht : 15 / 16 < t) : 15 / 16 < collarClamp t := by
  unfold collarClamp
  exact lt_max_of_lt_right (lt_min (by norm_num) (lt_max_of_lt_right (by linarith)))

lemma collarClamp_eq_self_mid {t : ℝ} (h1 : 1 / 16 ≤ t) (h2 : t ≤ 15 / 16) : collarClamp t = t := by
  unfold collarClamp
  rw [min_eq_right (show t ≤ 2 * t - 1 / 16 by linarith),
    max_eq_left (show 2 * t - 15 / 16 ≤ t by linarith),
    min_eq_right (show t ≤ 1 by linarith),
    max_eq_right (show 0 ≤ t by linarith)]

def restrictMatrix {n k N : ℕ} (P_W : EuclideanSpace ℝ (Fin (((n + 1) + k) * N))) :
    EuclideanSpace ℝ (Fin ((n + k) * N)) :=
  matToVec fun a (j : Fin (n + k)) => vecToMat P_W a ⟨j.1, by omega⟩

lemma norm_restrictMatrix_le {n k N : ℕ}
    (P_W : EuclideanSpace ℝ (Fin (((n + 1) + k) * N))) :
    ‖restrictMatrix P_W‖ ≤ ‖P_W‖ := by
  have hsq : ‖restrictMatrix P_W‖ ^ 2 ≤ ‖P_W‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun a _ => ?_
    let ι : Fin (n + k) ↪ Fin ((n + 1) + k) :=
      ⟨fun j => ⟨j.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    calc ∑ j : Fin (n + k), ‖restrictMatrix P_W (finProdFinEquiv (j, a))‖ ^ 2
        = ∑ j : Fin (n + k), ‖P_W (finProdFinEquiv (ι j, a))‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by
            have h1 : restrictMatrix P_W (finProdFinEquiv (j, a)) = P_W (finProdFinEquiv (ι j, a)) := by
              simp only [restrictMatrix, matToVec, vecToMat, WithLp.equiv_symm_apply,
                Equiv.symm_apply_apply]; rfl
            rw [h1]
      _ = ∑ j ∈ Finset.univ.map ι, ‖P_W (finProdFinEquiv (j, a))‖ ^ 2 :=
          (Finset.sum_map Finset.univ ι (fun j => ‖P_W (finProdFinEquiv (j, a))‖ ^ 2)).symm
      _ ≤ ∑ j : Fin ((n + 1) + k), ‖P_W (finProdFinEquiv (j, a))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  nlinarith [norm_nonneg (restrictMatrix P_W), norm_nonneg P_W]

/-- Linear isometry `ℝ^{n + k + 1} ≃ₗᵢ ℝ^{(n + 1) + k}` reassociating coordinates. -/
def assocIso (n k : ℕ) :
    EuclideanSpace ℝ (Fin (n + k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n + 1) + k)) where
  toFun v := WithLp.toLp 2 fun i => v ⟨i.1, by omega⟩
  invFun w := WithLp.toLp 2 fun i => w ⟨i.1, by omega⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  norm_map' v := by
    have hsq : ‖(WithLp.toLp 2 fun i : Fin ((n + 1) + k) => v ⟨i.1, by omega⟩ :
        EuclideanSpace ℝ (Fin ((n + 1) + k)))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (finCongr (by omega : (n + 1) + k = n + k + 1)) _ _ fun _ => rfl
    change ‖(WithLp.toLp 2 fun i : Fin ((n + 1) + k) => v ⟨i.1, by omega⟩ :
      EuclideanSpace ℝ (Fin ((n + 1) + k)))‖ = ‖v‖
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 fun i : Fin ((n + 1) + k) => v ⟨i.1, by omega⟩ :
      EuclideanSpace ℝ (Fin ((n + 1) + k)))]

/-- Continuous linear equivalence `ℝ^{m + 1} ≃L ℝ × ℝ^m` placing the last coordinate first. -/
def snocSwapEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  (snocVec m).toContinuousLinearEquiv.symm.trans
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) ℝ)

lemma snocSwapEquiv_snocVec {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    snocSwapEquiv m (snocVec m (x, r)) = (r, x) := by simp [snocSwapEquiv]

lemma vecToCLM_restrictMatrix {n k N : ℕ}
    (P_W : EuclideanSpace ℝ (Fin (((n + 1) + k) * N))) (w : EuclideanSpace ℝ (Fin (n + k))) :
    vecToCLM (restrictMatrix P_W) w = vecToCLM P_W (assocIso n k (snocVec (n + k) (w, 0))) := by
  ext a
  change ∑ j : Fin (n + k), vecToMat (restrictMatrix P_W) a j * w j =
    ∑ j : Fin ((n + 1) + k), vecToMat P_W a j * (assocIso n k (snocVec (n + k) (w, 0))) j
  let eqF : Fin ((n + k) + 1) ≃ Fin ((n + 1) + k) := finCongr (by omega)
  rw [← eqF.sum_comp, Fin.sum_univ_castSucc]
  have hlast : (assocIso n k (snocVec (n + k) (w, 0))) (eqF (Fin.last (n + k))) = 0 := by
    change (snocVec (n + k) (w, 0)) (Fin.last (n + k)) = 0; exact snocVec_last w 0
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : vecToMat (restrictMatrix P_W) a j = vecToMat P_W a (eqF j.castSucc) := by
    simp only [restrictMatrix, matToVec, vecToMat, WithLp.equiv_symm_apply, Equiv.symm_apply_apply]; rfl
  have h2 : (assocIso n k (snocVec (n + k) (w, 0))) (eqF j.castSucc) = w j := by
    change (snocVec (n + k) (w, 0)) j.castSucc = w j; exact snocVec_castSucc w 0 j
  rw [h1, h2]

lemma padVec_assocIso_snoc {n k N : ℕ} (hN0 : n + k ≤ N) (hN1' : (n + 1) + k ≤ N)
    (w : EuclideanSpace ℝ (Fin (n + k))) :
    padVec hN1' (assocIso n k (snocVec (n + k) (w, 0))) = padVec hN0 w := by
  ext i
  by_cases hi : i.1 < n + k
  · rw [padVec_apply_lt hN1' _ (by omega), padVec_apply_lt hN0 _ hi]
    exact snocVec_castSucc w 0 ⟨i.1, hi⟩
  · by_cases hi1 : i.1 < n + k + 1
    · rw [padVec_apply_lt hN1' _ (by omega), padVec_apply_ge hN0 _ (not_lt.mp hi)]
      have hlast : (⟨i.1, hi1⟩ : Fin (n + k + 1)) = Fin.last (n + k) :=
        Fin.ext (show i.1 = n + k by omega)
      change (snocVec (n + k) (w, 0)) ⟨i.1, hi1⟩ = 0; rw [hlast, snocVec_last]
    · rw [padVec_apply_ge hN1' _ (by omega), padVec_apply_ge hN0 _ (not_lt.mp hi)]

end CollarClampAndMatrix

end SymmetryPhysics.Topology.GeometricBordism.Theta
