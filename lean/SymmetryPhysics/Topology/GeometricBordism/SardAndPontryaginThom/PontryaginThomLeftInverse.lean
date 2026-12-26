/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomMap
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomInverse
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ZeroDimBordismNonzero

/-!
# Left Inverse and Injectivity of the Pontryagin–Thom Homomorphism

Proves that `pontryaginThomInv` is a left inverse to `pontryaginThomHom`:

1. **Transversality of the collapse map:** For any smooth immersion `e : M → ℝ^{n+k}` of a compact
   Hausdorff smooth `n`-manifold with tubular neighbourhood `T` and `n + k ≤ N`, the collapse map
   `ptCollapseMap T hN` is already smooth on `T.nbhd` and transverse to `zeroSection k N`
   (`ptCollapseSmoothNearZero`, `ptCollapseTransverseZeroData`).
2. **Preimage diffeomorphism:** The smooth preimage manifold `ZeroPreimage (ptCollapseBallSupported T hN)`
   is `C^∞` diffeomorphic to `M` via `x ↦ e x` and `y ↦ T.retract y` (`zeroPreimageDiffeomorph`).
3. **Left inverse and injectivity:** `pontryaginThomInv_ptHomotopyClass`,
   `pontryaginThomInv_comp_hom`, and `pontryaginThomHom_injective`.
4. **Non-vacuous sanity checks:** The image of `[Unit]` under `pontryaginThomHom 0 k N` (`1 < k`,
   `k + 2 ≤ N`, in particular `n = 0, k = 2, N = 4`) is nonzero in `π_k(MO(k, N))`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Ball-Supported Packaging, Smoothness, and Zero-Section Transversality -/

section CollapseTransversality

variable {n k N : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {he_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

/-- Package the canonical Pontryagin–Thom collapse map `ptCollapseMap T hN` as a `BallSupportedMO`. -/
def ptCollapseBallSupported (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) : BallSupportedMO (n + k) k N where
  toContinuousMap := ptCollapseMap T hN
  radius := ptSupportRadius T
  radius_pos := ptSupportRadius_pos T
  support_ball := fun _ hy =>
    ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl hy

lemma ptCollapseBallSupported_homotopyClass
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N) :
    (ptCollapseBallSupported T hN).homotopyClass = ptHomotopyClass T hN := rfl

/-- Continuous linear map sending a normal projection operator on `ℝ^{n+k}` to its padded
`N × N` matrix flattened into `ℝ^{N²}`. -/
private def normalProjToEuclid (hN : n + k ≤ N) :
    (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k))) →L[ℝ]
      EuclideanSpace ℝ (Fin (N * N)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A =>
        matToEuclid fun i j =>
          (padVec hN (A (projVec hN (EuclideanSpace.single j (1 : ℝ))))) i
      map_add' := fun A B => by ext idx; simp [matToEuclid]
      map_smul' := fun c A => by ext idx; simp [matToEuclid] }

private lemma moBase_not_mem_zeroSection' {k N : ℕ} : moBase k N ∉ zeroSection k N := by
  rintro ⟨P, hP⟩
  have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm
  simp at h0

/-- The canonical collapse map `ptCollapseMap T hN` is `C^∞` near its zero section on `T.nbhd`. -/
def ptCollapseSmoothNearZero (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) : SmoothNearZeroData (ptCollapseMap T hN) Set.univ where
  nbhd := (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))
  isOpen_nbhd := T.nbhd.isOpen
  zero_subset := fun y ⟨_, hyz⟩ => by
    by_contra hy
    have hb : ptCollapseMap T hN y = moBase k N :=
      ptCollapseFunAt_of_not_mem T hN T.radius_pos hy
    change ptCollapseMap T hN y ∈ zeroSection k N at hyz
    rw [hb] at hyz
    exact moBase_not_mem_zeroSection' hyz
  baseProj := fun y hy => normalGaussMap n e he_imm hN (T.retract ⟨y, hy⟩)
  baseEmb := fun y =>
    if hy : y ∈ T.nbhd then grEmbed k N (normalGaussMap n e he_imm hN (T.retract ⟨y, hy⟩)) else 0
  fiberVec := fun y =>
    if hy : y ∈ T.nbhd then T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩) else 0
  baseEmb_eq := fun _ hy => dif_pos hy
  eq_mkMO := fun y hy => by
    have hlt := T.fiberVec_norm_lt ⟨y, hy⟩
    have hmem : (normalGaussMap n e he_imm hN (T.retract ⟨y, hy⟩)).1 *ᵥ
        (T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩)) =
        ((T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩) : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ) := by
      change (normalGaussMap n e he_imm hN (T.retract ⟨y, hy⟩)).1 *ᵥ
          (T.radius⁻¹ • (padVec hN (T.fiberVec ⟨y, hy⟩) : Fin N → ℝ)) =
        T.radius⁻¹ • (padVec hN (T.fiberVec ⟨y, hy⟩) : Fin N → ℝ)
      rw [Matrix.mulVec_smul, normalGaussMap_mulVec_padVec he_imm hN (T.fiberVec_mem_normal ⟨y, hy⟩)]
    have hproj : grProjVec (normalGaussMap n e he_imm hN (T.retract ⟨y, hy⟩))
        (T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩)) =
        T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩) :=
      grProjVec_eq_self hmem
    have hnorm : ‖T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.radius_pos), norm_padVec]
      exact (inv_mul_lt_iff₀ T.radius_pos).mpr (by simpa using hlt)
    have hy' : y ∈ T.nbhd := hy
    rw [dif_pos hy', show ptCollapseMap T hN y = _ from
        ptCollapseFunAt_of_mem T hN T.radius_pos hy' hlt,
      mkMO_of_norm_le_one (by rw [hproj]; exact hnorm.le)]
    exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl
      (heq_of_eq (Subtype.ext hproj.symm))))
  fiberVec_mem := fun y hy => by
    have hy' : y ∈ T.nbhd := hy
    rw [dif_pos hy']
    change (normalGaussMap n e he_imm hN (T.retract ⟨y, hy'⟩)).1 *ᵥ
        (T.radius⁻¹ • (padVec hN (T.fiberVec ⟨y, hy'⟩) : Fin N → ℝ)) =
      T.radius⁻¹ • (padVec hN (T.fiberVec ⟨y, hy'⟩) : Fin N → ℝ)
    rw [Matrix.mulVec_smul, normalGaussMap_mulVec_padVec he_imm hN (T.fiberVec_mem_normal ⟨y, hy'⟩)]
  fiberVec_norm_lt := fun y hy => by
    have hy' : y ∈ T.nbhd := hy
    rw [dif_pos hy', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.radius_pos), norm_padVec]
    exact (inv_mul_lt_iff₀ T.radius_pos).mpr (by simpa using T.fiberVec_norm_lt ⟨y, hy'⟩)
  contDiffOn_base := fun y hy => by
    have hmd : ContMDiff (𝓡 (n + k)) (𝓡 (N * N)) ∞
        (fun z : T.nbhd => grEmbed k N (normalGaussMap n e he_imm hN (T.retract z))) :=
      (normalProjToEuclid hN).contDiff.contMDiff.comp
        ((contMDiff_normalProj he he_imm).comp T.contMDiff_retract)
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact ((contMDiffAt_subtype_iff (U := T.nbhd) (x := ⟨y, hy⟩)).mp
      ((hmd ⟨y, hy⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => dif_pos z.2))).contMDiffWithinAt
  contDiffOn_fiber := fun y hy => by
    have hmd : ContMDiff (𝓡 (n + k)) (𝓡 N) ∞
        (fun z : T.nbhd => T.radius⁻¹ • padVec hN (T.fiberVec z)) :=
      ((T.radius⁻¹ • padVec hN).contDiff.contMDiff).comp T.contMDiff_fiberVec
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact ((contMDiffAt_subtype_iff (U := T.nbhd) (x := ⟨y, hy⟩)).mp
      ((hmd ⟨y, hy⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => dif_pos z.2))).contMDiffWithinAt

private lemma ptCollapse_fiberVec_eq_zero_iff
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N)
    {y : EuclideanSpace ℝ (Fin (n + k))} (hy : y ∈ T.nbhd) :
    (ptCollapseSmoothNearZero T hN).fiberVec y = 0 ↔ T.fiberVec ⟨y, hy⟩ = 0 := by
  change (if hy' : y ∈ T.nbhd then T.radius⁻¹ • padVec hN (T.fiberVec ⟨y, hy'⟩) else 0) = 0 ↔ _
  rw [dif_pos hy, smul_eq_zero, or_iff_right (inv_ne_zero T.radius_pos.ne')]
  exact ⟨fun h => padVec_injective hN (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

omit [CompactSpace M] [T2Space M] in
private lemma tubular_fiberVec_apply_emb
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (x : M) :
    T.fiberVec ⟨e x, T.mem_nbhd_of_mem_range x⟩ = 0 := by
  have h := T.val_eq_emb_add_fiberVec ⟨e x, T.mem_nbhd_of_mem_range x⟩
  rw [T.retract_apply_emb x] at h
  exact (add_left_cancel (show e x + 0 = e x + T.fiberVec ⟨e x, T.mem_nbhd_of_mem_range x⟩ by
    simpa using h)).symm

private lemma ptCollapse_mem_zeroSection_iff
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N)
    (y : EuclideanSpace ℝ (Fin (n + k))) :
    ptCollapseMap T hN y ∈ zeroSection k N ↔ y ∈ Set.range e := by
  let D := ptCollapseSmoothNearZero T hN
  constructor
  · intro hyz
    have hy : y ∈ T.nbhd := D.zero_subset ⟨mem_univ _, hyz⟩
    have hv0 : T.fiberVec ⟨y, hy⟩ = 0 :=
      (ptCollapse_fiberVec_eq_zero_iff T hN hy).mp ((D.mem_zeroSection_iff hy).mp hyz)
    exact ⟨T.retract ⟨y, hy⟩, by simpa [hv0] using (T.val_eq_emb_add_fiberVec ⟨y, hy⟩).symm⟩
  · rintro ⟨x, rfl⟩
    have hy : e x ∈ T.nbhd := T.mem_nbhd_of_mem_range x
    exact (D.mem_zeroSection_iff hy).mpr
      ((ptCollapse_fiberVec_eq_zero_iff T hN hy).mpr (tubular_fiberVec_apply_emb T x))

/-- Along any normal direction `v ∈ N_x M`, the differential of the collapse fiber coordinate at
`e x` is `T.radius⁻¹ • padVec hN v`. -/
private lemma fderiv_ptCollapse_fiberVec_normal
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N)
    (x : M) {v : EuclideanSpace ℝ (Fin (n + k))} (hv : v ∈ normalSubspace n e x) :
    fderiv ℝ (ptCollapseSmoothNearZero T hN).fiberVec (e x) v =
      T.radius⁻¹ • padVec hN v := by
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he he_imm
  let D := ptCollapseSmoothNearZero T hN
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + k)) := fun t => e x + t • v
  have hγ : HasDerivAt γ v 0 := by
    rw [show γ = fun t => e x + t • v from rfl, hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hdiff : DifferentiableAt ℝ D.fiberVec (γ 0) := by
    have h0 : γ 0 = e x := by simp [γ]
    rw [h0]
    exact (D.contDiffOn_fiber.contDiffAt
      (T.nbhd.isOpen.mem_nhds (T.mem_nbhd_of_mem_range x))).differentiableAt (by simp)
  have hchain : HasDerivAt (D.fiberVec ∘ γ) (fderiv ℝ D.fiberVec (e x) v) 0 := by
    have h0 : γ 0 = e x := by simp [γ]
    simpa [h0] using hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun t => t • (T.radius⁻¹ • padVec hN v)
  have hg : HasDerivAt g (T.radius⁻¹ • padVec hN v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (T.radius⁻¹ • padVec hN v)
  let δ : ℝ := T.radius / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos T.radius_pos (by positivity)
  have hev : (D.fiberVec ∘ γ) =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht_lt : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have htv_lt : ‖t • v‖ < T.radius := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |t| * (‖v‖ + 1) < T.radius := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht_lt
      nlinarith [abs_nonneg t]
    let p : NormalOpenDiskBundle n e T.radius :=
      ⟨⟨(x, t • v), Submodule.smul_mem _ t hv⟩, htv_lt⟩
    have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = γ t := T.diffeo_val p
    have hy : γ t ∈ T.nbhd := hdp ▸ (T.diffeo p).2
    have hsub : (⟨γ t, hy⟩ : T.nbhd) = T.diffeo p := Subtype.ext hdp.symm
    have hfv : T.fiberVec ⟨γ t, hy⟩ = t • v := by
      rw [hsub]; simp [TubularNeighborhood.fiberVec, p]
    change (if hy' : γ t ∈ T.nbhd then T.radius⁻¹ • padVec hN (T.fiberVec ⟨γ t, hy'⟩) else 0) =
      t • (T.radius⁻¹ • padVec hN v)
    rw [dif_pos hy, hfv, map_smul, smul_comm]
  exact hchain.unique (hg.congr_of_eventuallyEq hev)

/-- The canonical Pontryagin–Thom collapse map `ptCollapseMap T hN` is transverse to
`zeroSection k N` on `Set.univ`. -/
def ptCollapseTransverseZeroData (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) : TransverseZeroData (ptCollapseMap T hN) Set.univ where
  toSmoothNearZeroData := ptCollapseSmoothNearZero T hN
  transverse := fun y _ hyz => by
    let D := ptCollapseSmoothNearZero T hN
    have hy : y ∈ T.nbhd := D.zero_subset ⟨mem_univ _, hyz⟩
    refine ⟨hy, fun hv0 e_gr hPe w => ?_⟩
    set x := T.retract ⟨y, hy⟩
    have hfv0 : T.fiberVec ⟨y, hy⟩ = 0 := (ptCollapse_fiberVec_eq_zero_iff T hN hy).mp hv0
    have hy_eq : y = e x := by simpa [hfv0, x] using T.val_eq_emb_add_fiberVec ⟨y, hy⟩
    let P : Grassmannian k N := normalGaussMap n e he_imm hN x
    let z : TautFiber k N P := tautLift e_gr P w
    have hz_pad : padVec hN (normalProj n e x (projVec hN z.1)) = z.1 := by
      ext i
      have h1 := congrFun z.2 i
      change (normalProjMatrix n e hN x *ᵥ z.1) i = z.1 i at h1
      rw [normalProjMatrix_mulVec] at h1
      exact h1
    let v : EuclideanSpace ℝ (Fin (n + k)) := T.radius • normalProj n e x (projVec hN z.1)
    have hv : v ∈ normalSubspace n e x := Submodule.smul_mem _ _ (normalProj_mem e x _)
    have hdiff : DifferentiableAt ℝ D.fiberVec y :=
      (D.contDiffOn_fiber.contDiffAt (T.nbhd.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hcomp_fd : fderiv ℝ (tautProjCLM e_gr ∘ D.fiberVec) y =
        (tautProjCLM e_gr).comp (fderiv ℝ D.fiberVec y) :=
      ((tautProjCLM e_gr).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    refine ⟨v, ?_⟩
    rw [hcomp_fd, ContinuousLinearMap.comp_apply, hy_eq, fderiv_ptCollapse_fiberVec_normal T hN x hv]
    have hscale : T.radius⁻¹ • padVec hN v = z.1 := by
      simp only [v, map_smul, smul_smul, inv_mul_cancel₀ T.radius_pos.ne', one_smul, hz_pad]
    rw [hscale]
    exact tautProj_tautLift e_gr hPe w

end CollapseTransversality

/-! ### 2. Smooth Diffeomorphism `M ≃ₘ ZeroPreimage (ptCollapseBallSupported T hN)` -/

section PreimageDiffeomorphism

variable {n k N : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {he_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

/-- `M` is `C^∞` diffeomorphic to the zero-section preimage of `ptCollapseBallSupported T hN`. -/
def zeroPreimageDiffeomorph (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) :
    let h := ptCollapseBallSupported T hN
    let Tz := ptCollapseTransverseZeroData T hN
    letI := chartedSpaceZeroPreimage h Tz
    Diffeomorph (𝓡 n) (𝓡 n) M (ZeroPreimage h) ∞ := by
  let h := ptCollapseBallSupported T hN
  let Tz := ptCollapseTransverseZeroData T hN
  let _ := chartedSpaceZeroPreimage h Tz
  have _ := isManifold_zeroPreimage h Tz
  let toF : M → ZeroPreimage h := fun x =>
    ⟨e x, (ptCollapse_mem_zeroSection_iff T hN (e x)).mpr ⟨x, rfl⟩⟩
  let invF : ZeroPreimage h → M := fun y =>
    T.retract ⟨y.1, Tz.zero_subset ⟨mem_univ _, y.2⟩⟩
  refine
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun x => T.retract_apply_emb x
          right_inv := fun y => Subtype.ext <| by
            have hy : y.1 ∈ T.nbhd := Tz.zero_subset ⟨mem_univ _, y.2⟩
            have hfv0 : T.fiberVec ⟨y.1, hy⟩ = 0 :=
              (ptCollapse_fiberVec_eq_zero_iff T hN hy).mp ((Tz.mem_zeroSection_iff hy).mp y.2)
            simpa [toF, invF, hfv0] using (T.val_eq_emb_add_fiberVec ⟨y.1, hy⟩).symm }
      contMDiff_toFun := fun x₀ => by
        rw [contMDiffAt_iff]
        refine ⟨(he.continuous.subtype_mk _).continuousAt, ?_⟩
        let y₀ : ZeroPreimage h := toF x₀
        let c := Classical.choice (exists_zeroPreimageChartData h Tz y₀)
        let L : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (euclidAddSubEquiv n k).toContinuousLinearMap.comp c.d.π
        have he_at := (contMDiffAt_iff.mp (he x₀)).2
        have hL_at : ContDiffAt ℝ ∞
            (L ∘ (writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x₀ e))
            (extChartAt (𝓡 n) x₀ x₀) :=
          L.contDiff.contDiffAt.comp _ (by
            simpa [modelWithCornersSelf_coe, range_id] using he_at.contDiffAt (by simp))
        have hcont_w : ContinuousAt (writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x₀ e)
            (extChartAt (𝓡 n) x₀ x₀) :=
          (by simpa [modelWithCornersSelf_coe, range_id] using he_at.contDiffAt (by simp) :
            ContDiffAt ℝ ∞ _ _).continuousAt
        have hmem_src : writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x₀ e (extChartAt (𝓡 n) x₀ x₀) ∈
            c.d.ψ.source := by
          have h1 : writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x₀ e (extChartAt (𝓡 n) x₀ x₀) = y₀.1 := by
            simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
              OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
              modelWithCornersSelf_coe_symm, id_eq, Function.comp_apply,
              (chartAt _ x₀).left_inv (mem_chart_source _ x₀), y₀, toF]
            rfl
          rw [h1]; exact c.d.mem_source
        have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x₀ toF =ᶠ[𝓝 (extChartAt (𝓡 n) x₀ x₀)]
            (L ∘ writtenInExtChartAt (𝓡 n) (𝓡 (n + k)) x₀ e) := by
          filter_upwards [hcont_w.preimage_mem_nhds (c.d.ψ.open_source.mem_nhds hmem_src)] with u hu
          have hpsi : (c.d.ψ (e ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm u))).1 =
              c.d.π (e ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm u)) :=
            congrArg Prod.fst (c.d.eq_pair _ hu)
          exact congrArg (euclidAddSubEquiv n k) hpsi
        exact (hL_at.congr_of_eventuallyEq hev).contDiffWithinAt
      contMDiff_invFun := by
        let incl : ZeroPreimage h → T.nbhd := fun y => ⟨y.1, Tz.zero_subset ⟨mem_univ _, y.2⟩⟩
        have hincl : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ incl :=
          (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_zeroPreimage_val h Tz)
        exact T.contMDiff_retract.comp hincl }

end PreimageDiffeomorphism

/-! ### 3. Left Inverse, Injectivity, and Concrete Sanity Checks -/

section MainTheorems

/-- `pontryaginThomInv` recovers the bordism class `[s]` from `ptHomotopyClass T hN` for any
immersed tubular neighbourhood `T` of `s` in `ℝ^{n+k}` (`n + k ≤ N`). -/
theorem pontryaginThomInv_ptHomotopyClass {n k N : ℕ}
    {s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 n)}
    {e : s.M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x : s.M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N) :
    pontryaginThomInv n k N (ptHomotopyClass T hN) = UnorientedBordismGroupK.mk s := by
  let h := ptCollapseBallSupported T hN
  let Tz := ptCollapseTransverseZeroData T hN
  let _ := chartedSpaceZeroPreimage h Tz
  have _ := isManifold_zeroPreimage h Tz
  rw [← ptCollapseBallSupported_homotopyClass T hN,
    pontryaginThomInv_eq_mk_of_transverse h Tz]
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph
    (zeroPreimageDiffeomorph T hN).symm (fun _ => rfl)⟩

/-- **Left inverse of the Pontryagin–Thom homomorphism:**
`pontryaginThomInv n k N (pontryaginThomHom n k N hk hN x) = x` for all `x ∈ 𝔑_n(pt)` whenever
`n + 1 < k` and `n + k + 2 ≤ N`. -/
theorem pontryaginThomInv_comp_hom (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (x : UnorientedBordismGroup n PUnit) :
    pontryaginThomInv n k N (pontryaginThomHom n k N hk hN x) = x := by
  refine Quotient.inductionOn' x fun s => ?_
  change pontryaginThomInv n k N (pontryaginThomClass n k N hk hN s) = UnorientedBordismGroupK.mk s
  unfold pontryaginThomClass
  exact pontryaginThomInv_ptHomotopyClass _ _ _ (by omega)

/-- **Injectivity of the Pontryagin–Thom homomorphism:**
`pontryaginThomHom n k N hk hN : 𝔑_n(pt) →+ π_{n+k}(MO(k, N))` is injective for `n + 1 < k` and
`n + k + 2 ≤ N`. -/
theorem pontryaginThomHom_injective (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    Injective (pontryaginThomHom n k N hk hN) :=
  Function.LeftInverse.injective (pontryaginThomInv_comp_hom n k N hk hN)

/-- Concrete non-vacuous sanity check: the Pontryagin–Thom class of a single point is nonzero in
`π_k(MO(k, N))` for all `1 < k` and `k + 2 ≤ N`. -/
theorem pontryaginThomHom_point_ne_zero (k N : ℕ) (hk : 1 < k) (hN : k + 2 ≤ N) :
    letI : Nontrivial (Fin (0 + k)) := fin_nontrivial_of_two_le (by omega)
    pontryaginThomHom 0 k N hk (by omega)
      (UnorientedBordismGroupK.mk pointSingularManifold) ≠ 0 := by
  let _ : Nontrivial (Fin (0 + k)) := fin_nontrivial_of_two_le (by omega)
  intro h
  have h0 : pontryaginThomHom 0 k N hk (by omega)
      (UnorientedBordismGroupK.mk pointSingularManifold) =
      pontryaginThomHom 0 k N hk (by omega) 0 := by
    rw [h, map_zero]
  exact point_ne_zero (pontryaginThomHom_injective 0 k N hk (by omega) h0)

/-- Concrete numerical witness (`n = 0, k = 2, N = 4`): `pontryaginThomHom 0 2 4` sends `[Unit]`
to a nonzero class in `π_2(MO(2, 4))`. -/
theorem pontryaginThomHom_point_ne_zero_2_4 :
    letI : Nontrivial (Fin (0 + 2)) := fin_nontrivial_of_two_le (by omega)
    pontryaginThomHom 0 2 4 (by omega) (by omega)
      (UnorientedBordismGroupK.mk pointSingularManifold) ≠ 0 :=
  pontryaginThomHom_point_ne_zero 2 4 (by omega) (by omega)

end MainTheorems

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
