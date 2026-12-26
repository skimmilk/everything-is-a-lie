/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ZeroSectionTransversality
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.RegularValueSubmanifold
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore

/-!
# Smooth Preimage Manifold of the Zero Section in `MO(k, N)`

Given a ball-supported continuous map `h : ℝ^{n+k} → MO(k, N)` that is smooth and transverse to
the zero section `Grassmannian k N ⊂ MO(k, N)` (witnessed by `T : TransverseZeroData h univ`),
this file equips the preimage `ZeroPreimage h := {x : ℝ^{n+k} // h x ∈ zeroSection k N}` with:

1. `CompactSpace (ZeroPreimage h)` and `T2Space (ZeroPreimage h)`.
2. A `C^∞` `n`-manifold structure `chartedSpaceZeroPreimage` and `isManifold_zeroPreimage`
   modelled on `𝓡 n` via local submersion straightening (`exists_submersionChartData`) in
   `tautTriv e` charts.
3. Smoothness and immersion (`contMDiff_zeroPreimage_val`, `mfderiv_zeroPreimage_val_injective`,
   `isClosedEmbedding_zeroPreimage_val`) of `Subtype.val : ZeroPreimage h ↪ ℝ^{n+k}`.
4. The packaged `HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)` `zeroPreimageManifold h T`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Linear Dimension Reindexing and Zero-Set Chart Open -/

section Helpers

/-- Canonical linear homeomorphism `ℝ^{(n + k) - k} ≃L[ℝ] ℝ^n`. -/
def euclidAddSubEquiv (n k : ℕ) :
    EuclideanSpace ℝ (Fin ((n + k) - k)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin ((n + k) - k)) ℝ).toLinearEquiv.trans
    ((LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr (Nat.add_sub_cancel n k))).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv) |>.toContinuousLinearEquiv

/-- Open subset of `D.nbhd` on which `D.baseProj` lies in `grChartSource e`. -/
def zeroChartOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : Set E :=
  D.nbhd ∩ {x | (block11 e (euclidToMat (D.baseEmb x))).det ≠ 0}

lemma isOpen_zeroChartOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : IsOpen (zeroChartOpen D e) :=
  (continuousOn_matrix_det fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (e (Sum.inl b), e (Sum.inl a)))).continuous.comp_continuousOn
      D.contDiffOn_base.continuousOn).isOpen_inter_preimage D.isOpen_nbhd isOpen_ne

lemma mem_zeroChartOpen_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    {e : Fin k ⊕ Fin (N - k) ≃ Fin N} {x : E} (hx : x ∈ D.nbhd) :
    x ∈ zeroChartOpen D e ↔ D.baseProj x hx ∈ grChartSource e := by
  refine ⟨fun h => ?_, fun h => ⟨hx, ?_⟩⟩
  · have hne := h.2
    change (block11 e (euclidToMat (D.baseEmb x))).det ≠ 0 at hne
    rwa [D.baseEmb_eq x hx, euclidToMat_grEmbed] at hne
  · change (block11 e (euclidToMat (D.baseEmb x))).det ≠ 0
    rwa [D.baseEmb_eq x hx, euclidToMat_grEmbed]

/-- On `zeroChartOpen D e`, `f x ∈ zeroSection k N` iff the fiber coordinate `tautProjCLM e (D.fiberVec x)` vanishes. -/
lemma mem_zeroSection_iff_tautProjCLM_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    {e : Fin k ⊕ Fin (N - k) ≃ Fin N} {x : E} (hx : x ∈ zeroChartOpen D e) :
    f x ∈ zeroSection k N ↔ tautProjCLM e (D.fiberVec x) = 0 := by
  rw [D.mem_zeroSection_iff hx.1]
  refine ⟨fun hv => by rw [hv, map_zero], fun hp => ?_⟩
  have hPe : D.baseProj x hx.1 ∈ grChartSource e := (mem_zeroChartOpen_iff D hx.1).mp hx
  let v : TautFiber k N (D.baseProj x hx.1) := ⟨D.fiberVec x, D.fiberVec_mem x hx.1⟩
  have hv : v = tautLift e (D.baseProj x hx.1) 0 := by
    rw [← tautLift_tautProj e hPe v]; exact congrArg (tautLift e (D.baseProj x hx.1)) hp
  have hval := congrArg Subtype.val hv
  change D.fiberVec x = tautLiftVec e (D.baseProj x hx.1).1 0 at hval
  rwa [tautLiftVec_zero] at hval

lemma contDiffOn_tautProj_fiberVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) :
    ContDiffOn ℝ ∞ (tautProjCLM e ∘ D.fiberVec) (zeroChartOpen D e) :=
  (tautProjCLM e).contDiff.comp_contDiffOn (D.contDiffOn_fiber.mono inter_subset_left)

end Helpers

/-! ### 2. Smooth `n`-Manifold Structure on `ZeroPreimage h` -/

section ZeroPreimage

/-- The preimage of the zero section `Grassmannian k N ⊂ MO(k, N)` under a ball-supported map. -/
abbrev ZeroPreimage {m k N : ℕ} (h : BallSupportedMO m k N) : Type :=
  {x : EuclideanSpace ℝ (Fin m) // h.toContinuousMap x ∈ zeroSection k N}

theorem zeroPreimage_subset_closedBall {m k N : ℕ} (h : BallSupportedMO m k N) :
    h.toContinuousMap ⁻¹' zeroSection k N ⊆ Metric.closedBall 0 h.radius := by
  intro x hx; by_contra hnot
  have hb := h.support_ball x fun hb => hnot (Metric.ball_subset_closedBall hb)
  change h.toContinuousMap x ∈ zeroSection k N at hx
  rw [hb] at hx; rcases hx with ⟨P, hP⟩
  have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm
  simp at h0

instance instCompactSpaceZeroPreimage {m k N : ℕ} (h : BallSupportedMO m k N) :
    CompactSpace (ZeroPreimage h) :=
  isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) h.radius).of_isClosed_subset
      ((isClosed_zeroSection k N).preimage h.toContinuousMap.continuous)
      (zeroPreimage_subset_closedBall h))

instance instT2SpaceZeroPreimage {m k N : ℕ} (h : BallSupportedMO m k N) :
    T2Space (ZeroPreimage h) := inferInstance

/-- Submersion straightening chart data at a zero `x₀ : ZeroPreimage h`. -/
structure ZeroPreimageChartData {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) (x₀ : ZeroPreimage h) where
  e : Fin k ⊕ Fin (N - k) ≃ Fin N
  d : SubmersionChartData (n + k) k (tautProjCLM e ∘ T.fiberVec)
    (zeroChartOpen T.toSmoothNearZeroData e) x₀.1

theorem exists_zeroPreimageChartData {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) (x₀ : ZeroPreimage h) :
    Nonempty (ZeroPreimageChartData h T x₀) := by
  have hxD : x₀.1 ∈ T.nbhd := T.zero_subset ⟨mem_univ _, x₀.2⟩
  obtain ⟨e, he⟩ := grChart_exists_mem (T.baseProj x₀.1 hxD)
  have hxU : x₀.1 ∈ zeroChartOpen T.toSmoothNearZeroData e :=
    (mem_zeroChartOpen_iff T.toSmoothNearZeroData hxD).mpr he
  have hv0 : T.fiberVec x₀.1 = 0 := (T.mem_zeroSection_iff hxD).mp x₀.2
  have hsurj : Surjective (fderiv ℝ (tautProjCLM e ∘ T.fiberVec) x₀.1) :=
    (T.transverse x₀.1 (mem_univ _) x₀.2).2 hv0 e he
  obtain ⟨d⟩ := exists_submersionChartData (Nat.le_add_left k n)
    (isOpen_zeroChartOpen T.toSmoothNearZeroData e)
    (contDiffOn_tautProj_fiberVec T.toSmoothNearZeroData e) hxU hsurj
  exact ⟨⟨e, d⟩⟩

/-- Local manifold chart on `ZeroPreimage h` modelled on `ℝ^n` induced by `ZeroPreimageChartData`. -/
def zeroPreimageChart {n k N : ℕ} {h : BallSupportedMO (n + k) k N}
    {T : TransverseZeroData h.toContinuousMap Set.univ}
    (x₀ : ZeroPreimage h) (c : ZeroPreimageChartData h T x₀) :
    OpenPartialHomeomorph (ZeroPreimage h) (EuclideanSpace ℝ (Fin n)) where
  toFun x := euclidAddSubEquiv n k (c.d.ψ x.1).1
  invFun u :=
    if hu : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target then
      ⟨c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0), by
        have hsrc := c.d.source_subset (c.d.ψ.map_target hu)
        rw [mem_zeroSection_iff_tautProjCLM_eq_zero T.toSmoothNearZeroData hsrc]
        have h1 := c.d.eq_pair (c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0)) (c.d.ψ.map_target hu)
        rw [c.d.ψ.right_inv hu] at h1
        exact (congrArg Prod.snd h1).symm⟩
    else x₀
  source := {x : ZeroPreimage h | x.1 ∈ c.d.ψ.source}
  target := {u : EuclideanSpace ℝ (Fin n) |
    ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target}
  map_source' x hx := by
    have hsrc : x.1 ∈ zeroChartOpen T.toSmoothNearZeroData c.e := c.d.source_subset hx
    have hfz : (tautProjCLM c.e ∘ T.fiberVec) x.1 = 0 :=
      (mem_zeroSection_iff_tautProjCLM_eq_zero T.toSmoothNearZeroData hsrc).mp x.2
    have hpair : c.d.ψ x.1 = ((c.d.ψ x.1).1, 0) :=
      Prod.ext rfl (by rw [c.d.eq_pair x.1 hx]; exact hfz)
    change ((euclidAddSubEquiv n k).symm (euclidAddSubEquiv n k (c.d.ψ x.1).1), 0) ∈ c.d.ψ.target
    rw [(euclidAddSubEquiv n k).symm_apply_apply, ← hpair]
    exact c.d.ψ.map_source hx
  map_target' u hu := by
    have hu' : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := hu
    change (if _ : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target
      then (⟨c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0), _⟩ : ZeroPreimage h) else x₀).1 ∈ c.d.ψ.source
    rw [dif_pos hu']; exact c.d.ψ.map_target hu'
  left_inv' x hx := by
    have hsrc : x.1 ∈ zeroChartOpen T.toSmoothNearZeroData c.e := c.d.source_subset hx
    have hfz : (tautProjCLM c.e ∘ T.fiberVec) x.1 = 0 :=
      (mem_zeroSection_iff_tautProjCLM_eq_zero T.toSmoothNearZeroData hsrc).mp x.2
    have hpair : c.d.ψ x.1 = ((c.d.ψ x.1).1, 0) :=
      Prod.ext rfl (by rw [c.d.eq_pair x.1 hx]; exact hfz)
    have hmem : ((euclidAddSubEquiv n k).symm (euclidAddSubEquiv n k (c.d.ψ x.1).1), 0) ∈ c.d.ψ.target := by
      rw [(euclidAddSubEquiv n k).symm_apply_apply, ← hpair]; exact c.d.ψ.map_source hx
    apply Subtype.ext
    change (if _ : ((euclidAddSubEquiv n k).symm (euclidAddSubEquiv n k (c.d.ψ x.1).1), 0) ∈ c.d.ψ.target
      then (⟨c.d.ψ.symm ((euclidAddSubEquiv n k).symm (euclidAddSubEquiv n k (c.d.ψ x.1).1), 0), _⟩ : ZeroPreimage h)
      else x₀).1 = x.1
    rw [dif_pos hmem]
    change c.d.ψ.symm ((euclidAddSubEquiv n k).symm (euclidAddSubEquiv n k (c.d.ψ x.1).1), 0) = x.1
    rw [(euclidAddSubEquiv n k).symm_apply_apply, ← hpair, c.d.ψ.left_inv hx]
  right_inv' u hu := by
    have hu' : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := hu
    change euclidAddSubEquiv n k (c.d.ψ (if _ : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target
      then (⟨c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0), _⟩ : ZeroPreimage h) else x₀).1).1 = u
    rw [dif_pos hu']
    have h1 := congrArg Prod.fst (c.d.ψ.right_inv hu')
    change euclidAddSubEquiv n k (c.d.ψ (c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0))).1 = u
    rw [h1, (euclidAddSubEquiv n k).apply_symm_apply]
  open_source := c.d.ψ.open_source.preimage continuous_subtype_val
  open_target := c.d.ψ.open_target.preimage ((euclidAddSubEquiv n k).symm.continuous.prodMk continuous_const)
  continuousOn_toFun :=
    (euclidAddSubEquiv n k).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn
        (c.d.ψ.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun _ hx => hx))
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    refine (c.d.ψ.continuousOn_invFun.comp_continuous
      (((euclidAddSubEquiv n k).symm.continuous.comp continuous_subtype_val).prodMk continuous_const)
      fun u => u.2).congr fun u => ?_
    have hu' : ((euclidAddSubEquiv n k).symm u.1, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := u.2
    change c.d.ψ.symm ((euclidAddSubEquiv n k).symm u.1, 0) =
      (if _ : ((euclidAddSubEquiv n k).symm u.1, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target
        then (⟨c.d.ψ.symm ((euclidAddSubEquiv n k).symm u.1, 0), _⟩ : ZeroPreimage h) else x₀).1
    rw [dif_pos hu']

lemma zeroPreimageChart_symm_val {n k N : ℕ} {h : BallSupportedMO (n + k) k N}
    {T : TransverseZeroData h.toContinuousMap Set.univ}
    (x₀ : ZeroPreimage h) (c : ZeroPreimageChartData h T x₀)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (zeroPreimageChart x₀ c).target) :
    ((zeroPreimageChart x₀ c).symm u).1 = c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0) := by
  have hu' : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := hu
  change (if _ : ((euclidAddSubEquiv n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target
    then (⟨c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0), _⟩ : ZeroPreimage h) else x₀).1 = _
  rw [dif_pos hu']

/-- Charted space structure on `ZeroPreimage h` over `ℝ^n`. -/
@[instance_reducible]
def chartedSpaceZeroPreimage {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroPreimage h) where
  atlas := {φ | ∃ (x₀ : ZeroPreimage h) (c : ZeroPreimageChartData h T x₀),
    φ = zeroPreimageChart x₀ c}
  chartAt x₀ := zeroPreimageChart x₀ (Classical.choice (exists_zeroPreimageChartData h T x₀))
  mem_chart_source x₀ := (Classical.choice (exists_zeroPreimageChartData h T x₀)).d.mem_source
  chart_mem_atlas x₀ := ⟨x₀, _, rfl⟩

/-- `ZeroPreimage h` is a boundaryless `C^∞` `n`-manifold modelled on `𝓡 n`. -/
theorem isManifold_zeroPreimage {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) :
    letI := chartedSpaceZeroPreimage h T
    IsManifold (𝓡 n) ∞ (ZeroPreimage h) := by
  let _ := chartedSpaceZeroPreimage h T
  refine isManifold_of_contDiffOn (𝓡 n) ∞ (ZeroPreimage h) ?_
  rintro _ _ ⟨x₁, c₁, rfl⟩ ⟨x₂, c₂, rfl⟩
  have hg : ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin n) =>
        euclidAddSubEquiv n k (c₂.d.π (c₁.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0))))
      (zeroPreimageChart x₁ c₁).target :=
    (euclidAddSubEquiv n k).contDiff.comp_contDiffOn
      (c₂.d.π.contDiff.comp_contDiffOn
        (c₁.d.contDiffOn_symm.comp
          ((euclidAddSubEquiv n k).symm.contDiff.prodMk contDiff_const).contDiffOn
          fun _ hu => hu))
  refine hg.congr_mono ?_ fun u hu => by
    have hu' : u ∈ ((zeroPreimageChart x₁ c₁).symm.trans (zeroPreimageChart x₂ c₂)).source := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
    exact hu'.1
  intro u hu
  have hu' : u ∈ ((zeroPreimageChart x₁ c₁).symm.trans (zeroPreimageChart x₂ c₂)).source := by
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
  have hu1 : u ∈ (zeroPreimageChart x₁ c₁).target := hu'.1
  have hu2 : c₁.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0) ∈ c₂.d.ψ.source := by
    have hmem : ((zeroPreimageChart x₁ c₁).symm u).1 ∈ c₂.d.ψ.source := hu'.2
    rwa [zeroPreimageChart_symm_val x₁ c₁ hu1] at hmem
  change euclidAddSubEquiv n k (c₂.d.ψ ((zeroPreimageChart x₁ c₁).symm u).1).1 = _
  rw [zeroPreimageChart_symm_val x₁ c₁ hu1]
  exact congrArg (euclidAddSubEquiv n k) (congrArg Prod.fst (c₂.d.eq_pair _ hu2))

/-- The ambient inclusion `Subtype.val : ZeroPreimage h → ℝ^{n+k}` is `C^∞` smooth. -/
theorem contMDiff_zeroPreimage_val {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) :
    letI := chartedSpaceZeroPreimage h T
    ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) := by
  let _ := chartedSpaceZeroPreimage h T
  have _ := isManifold_zeroPreimage h T
  intro x₀; rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let c := Classical.choice (exists_zeroPreimageChartData h T x₀)
  have htgt := (zeroPreimageChart x₀ c).open_target.mem_nhds
    ((zeroPreimageChart x₀ c).map_source c.d.mem_source)
  have hcd : ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin n) => c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0))
      (zeroPreimageChart x₀ c).target :=
    c.d.contDiffOn_symm.comp ((euclidAddSubEquiv n k).symm.contDiff.prodMk contDiff_const).contDiffOn
      fun _ hu => hu
  refine ((hcd.contDiffAt htgt).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [htgt] with u hu
  exact zeroPreimageChart_symm_val x₀ c hu

/-- The ambient inclusion `Subtype.val : ZeroPreimage h → ℝ^{n+k}` is a smooth immersion:
its differential is injective at every point. -/
theorem mfderiv_zeroPreimage_val_injective {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) (x₀ : ZeroPreimage h) :
    letI := chartedSpaceZeroPreimage h T
    Injective (mfderiv (𝓡 n) (𝓡 (n + k)) (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x₀) := by
  let _ := chartedSpaceZeroPreimage h T
  have _ := isManifold_zeroPreimage h T
  let c := Classical.choice (exists_zeroPreimageChartData h T x₀)
  let L : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (euclidAddSubEquiv n k).toContinuousLinearMap.comp c.d.π
  have hmd : MDifferentiableAt (𝓡 n) (𝓡 (n + k)) (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x₀ :=
    (contMDiff_zeroPreimage_val h T x₀).mdifferentiableAt (by simp)
  have hcomp_eq : (fun u : EuclideanSpace ℝ (Fin n) => L ((zeroPreimageChart x₀ c).symm u).1) =ᶠ[𝓝 (zeroPreimageChart x₀ c x₀)]
      id := by
    filter_upwards [(zeroPreimageChart x₀ c).open_target.mem_nhds
      ((zeroPreimageChart x₀ c).map_source c.d.mem_source)] with u hu
    rw [zeroPreimageChart_symm_val x₀ c hu]
    have hsrc := c.d.ψ.map_target hu
    have h1 := congrArg Prod.fst (c.d.eq_pair _ hsrc)
    rw [c.d.ψ.right_inv hu] at h1
    dsimp only at h1
    change euclidAddSubEquiv n k (c.d.π (c.d.ψ.symm ((euclidAddSubEquiv n k).symm u, 0))) = u
    rw [← h1, (euclidAddSubEquiv n k).apply_symm_apply]
  have hfd_val : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => ((zeroPreimageChart x₀ c).symm u).1)
      (mfderiv (𝓡 n) (𝓡 (n + k)) (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x₀)
      (zeroPreimageChart x₀ c x₀) := by
    have hfd := hmd.hasMFDerivAt.2.hasFDerivAt
      (by simp [modelWithCornersSelf_coe] : range (𝓡 n) ∈ 𝓝 (extChartAt (𝓡 n) x₀ x₀))
    exact hfd
  have hcomp_fd : L.comp (mfderiv (𝓡 n) (𝓡 (n + k)) (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x₀) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have h1 := (L.hasFDerivAt.comp (zeroPreimageChart x₀ c x₀) hfd_val).congr_of_eventuallyEq hcomp_eq.symm
    exact h1.unique (hasFDerivAt_id _)
  intro u v huv
  have hu : L (mfderiv (𝓡 n) (𝓡 (n + k)) Subtype.val x₀ u) = u :=
    congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A u) hcomp_fd
  have hv : L (mfderiv (𝓡 n) (𝓡 (n + k)) Subtype.val x₀ v) = v :=
    congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v) hcomp_fd
  exact hu.symm.trans ((congrArg L huv).trans hv)

/-- The ambient inclusion `Subtype.val : ZeroPreimage h → ℝ^{n+k}` is a closed topological embedding. -/
theorem isClosedEmbedding_zeroPreimage_val {n k N : ℕ} (h : BallSupportedMO (n + k) k N) :
    Topology.IsClosedEmbedding (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) :=
  continuous_subtype_val.isClosedEmbedding Subtype.val_injective

/-- Package `ZeroPreimage h` as a compact Hausdorff boundaryless smooth `n`-manifold
`HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)`. -/
def zeroPreimageManifold {n k N : ℕ} (h : BallSupportedMO (n + k) k N)
    (T : TransverseZeroData h.toContinuousMap Set.univ) :
    HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n) :=
  letI := chartedSpaceZeroPreimage h T
  haveI := isManifold_zeroPreimage h T
  { M := ZeroPreimage h
    f := fun _ => PUnit.unit
    hf := continuous_const }

end ZeroPreimage

/-! ### 3. Linear Model and Collar Coordinate Helpers for Homotopy Preimages -/

section HomotopyChartHelpers

/-- Linear homeomorphism `ℝ^{(n + k + 1) - k} ≃L[ℝ] ℝ^n × ℝ`. -/
def splitInteriorEquiv (n k : ℕ) :
    EuclideanSpace ℝ (Fin ((n + k + 1) - k)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  (((EuclideanSpace.equiv (Fin ((n + k + 1) - k)) ℝ).toLinearEquiv.trans
    ((LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr (by omega : (n + k + 1) - k = n + 1))).trans
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv).trans
    ((prodRealEquivEuclid n).symm.trans (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin n))))

lemma prodHalf_symm_fst {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    (((𝓡 n).prod (𝓡∂ 1)).symm w).1 = w.1 := rfl

lemma prodHalf_symm_snd_zero {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hw : w ∈ range ((𝓡 n).prod (𝓡∂ 1))) :
    (((𝓡 n).prod (𝓡∂ 1)).symm w).2.1 0 = w.2 0 := by
  rcases hw with ⟨⟨u, s⟩, rfl⟩
  change (((𝓡 n).prod (𝓡∂ 1)).symm (((𝓡 n).prod (𝓡∂ 1)) (u, s))).2.1 0 = s.1 0
  rw [ModelWithCorners.left_inv]

/-- Collar time coordinate `t ∈ [0, 1]` from half-space coordinate `r ∈ [0, 1)`. -/
def collarT (isRight : Bool) (r : ℝ) : ℝ := if isRight then 1 - r / 16 else r / 16

/-- Half-space collar coordinate `r ∈ [0, 1)` from time coordinate `t ∈ [0, 1]`. -/
def collarS (isRight : Bool) (t : ℝ) : ℝ := if isRight then 16 * (1 - t) else 16 * t

lemma collarS_collarT (b : Bool) (r : ℝ) : collarS b (collarT b r) = r := by
  cases b
  · simp only [collarS, collarT, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [collarS, collarT, ↓reduceIte]; ring

lemma collarT_collarS (b : Bool) (t : ℝ) : collarT b (collarS b t) = t := by
  cases b
  · simp only [collarS, collarT, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [collarS, collarT, ↓reduceIte]; ring

lemma collarS_nonneg (b : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ collarS b t := by
  cases b <;> simp only [collarS, Bool.false_eq_true, ↓reduceIte] <;> linarith [ht.1, ht.2]

lemma collarT_mem_Icc (b : Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    collarT b r ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp only [collarT, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

lemma contDiff_collarT (b : Bool) : ContDiff ℝ ∞ (collarT b) := by
  cases b
  · exact contDiff_id.div_const 16
  · exact contDiff_const.sub (contDiff_id.div_const 16)

lemma contDiff_collarS (b : Bool) : ContDiff ℝ ∞ (collarS b) := by
  cases b
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_const.mul (contDiff_const.sub contDiff_id)

/-- Preimage of the zero section in `[0, 1] × ℝ^{n+k}` under a homotopy `G`. -/
abbrev HomotopyZeroPreimage {m k N : ℕ} (G : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N)) : Type :=
  {p : ℝ × EuclideanSpace ℝ (Fin m) // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ G p ∈ zeroSection k N}

lemma compactSpace_homotopyZeroPreimage {m k N : ℕ}
    {G : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N)} {R : ℝ}
    (hGR : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R → G (t, x) = moBase k N) :
    CompactSpace (HomotopyZeroPreimage G) := by
  refine isCompact_iff_compactSpace.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_zeroSection k N).preimage G.continuous)) ?_)
  rintro ⟨t, x⟩ ⟨ht, hxz⟩; refine ⟨ht, ?_⟩; by_contra hx
  have hb := hGR t x fun hb => hx (Metric.ball_subset_closedBall hb)
  change G (t, x) ∈ zeroSection k N at hxz; rw [hb] at hxz
  rcases hxz with ⟨P, hP⟩
  have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm
  simp at h0

/-- Open subset of `ℝ^{n+k+1}` where `(t, x)` lies in `(0, 1)` and `TG` lies in `grChartSource e`. -/
def interiorChartOpen {n k N : ℕ} {G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), MO k N)}
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : Set (EuclideanSpace ℝ (Fin (n + k + 1))) :=
  (prodRealEquivEuclid (n + k)).symm ⁻¹'
    (zeroChartOpen TG.toSmoothNearZeroData e ∩ {q | 0 < q.1 ∧ q.1 < 1})

lemma isOpen_interiorChartOpen {n k N : ℕ} {G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), MO k N)}
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : IsOpen (interiorChartOpen TG e) :=
  ((isOpen_zeroChartOpen TG.toSmoothNearZeroData e).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))).preimage (prodRealEquivEuclid (n + k)).symm.continuous

/-- Submersion straightening data at an interior zero `p₀` (`0 < p₀.1.1 < 1`) of `G`. -/
structure InteriorZeroChartData {n k N : ℕ}
    {G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), MO k N)}
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (p₀ : HomotopyZeroPreimage G) where
  e : Fin k ⊕ Fin (N - k) ≃ Fin N
  d : SubmersionChartData (n + k + 1) k
    ((tautProjCLM e ∘ TG.fiberVec) ∘ (prodRealEquivEuclid (n + k)).symm)
    (interiorChartOpen TG e) (prodRealEquivEuclid (n + k) p₀.1)

lemma exists_interiorZeroChartData {n k N : ℕ}
    {G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), MO k N)}
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (p₀ : HomotopyZeroPreimage G) (hp₀ : 0 < p₀.1.1 ∧ p₀.1.1 < 1) :
    Nonempty (InteriorZeroChartData TG p₀) := by
  have hpD : p₀.1 ∈ TG.nbhd := TG.zero_subset ⟨⟨p₀.2.1, mem_univ _⟩, p₀.2.2⟩
  obtain ⟨e, he⟩ := grChart_exists_mem (TG.baseProj p₀.1 hpD)
  have hpU : prodRealEquivEuclid (n + k) p₀.1 ∈ interiorChartOpen TG e := by
    show (prodRealEquivEuclid (n + k)).symm (prodRealEquivEuclid (n + k) p₀.1) ∈
      zeroChartOpen TG.toSmoothNearZeroData e ∩ {q | 0 < q.1 ∧ q.1 < 1}
    rw [(prodRealEquivEuclid (n + k)).symm_apply_apply]
    exact ⟨(mem_zeroChartOpen_iff TG.toSmoothNearZeroData hpD).mpr he, hp₀⟩
  have hcd : ContDiffOn ℝ ∞ ((tautProjCLM e ∘ TG.fiberVec) ∘ (prodRealEquivEuclid (n + k)).symm)
      (interiorChartOpen TG e) :=
    (contDiffOn_tautProj_fiberVec TG.toSmoothNearZeroData e).comp
      (prodRealEquivEuclid (n + k)).symm.contDiff.contDiffOn fun _ hz => hz.1
  have hv0 : TG.fiberVec p₀.1 = 0 := (TG.mem_zeroSection_iff hpD).mp p₀.2.2
  have hsurj0 : Surjective (fderiv ℝ (tautProjCLM e ∘ TG.fiberVec) p₀.1) :=
    (TG.transverse p₀.1 ⟨p₀.2.1, mem_univ _⟩ p₀.2.2).2 hv0 e he
  have hdiff : DifferentiableAt ℝ (tautProjCLM e ∘ TG.fiberVec) p₀.1 :=
    ((contDiffOn_tautProj_fiberVec TG.toSmoothNearZeroData e).contDiffAt
      ((isOpen_zeroChartOpen TG.toSmoothNearZeroData e).mem_nhds
        ((mem_zeroChartOpen_iff TG.toSmoothNearZeroData hpD).mpr he))).differentiableAt (by simp)
  have hsurj : Surjective (fderiv ℝ ((tautProjCLM e ∘ TG.fiberVec) ∘ (prodRealEquivEuclid (n + k)).symm)
      (prodRealEquivEuclid (n + k) p₀.1)) := by
    have hfd : fderiv ℝ ((tautProjCLM e ∘ TG.fiberVec) ∘ (prodRealEquivEuclid (n + k)).symm)
        (prodRealEquivEuclid (n + k) p₀.1) =
        (fderiv ℝ (tautProjCLM e ∘ TG.fiberVec) p₀.1).comp
          (prodRealEquivEuclid (n + k)).symm.toContinuousLinearMap := by
      have h1 := hdiff.hasFDerivAt
      rw [← (prodRealEquivEuclid (n + k)).symm_apply_apply p₀.1] at h1
      exact (h1.comp (prodRealEquivEuclid (n + k) p₀.1)
        (prodRealEquivEuclid (n + k)).symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hfd]
    exact hsurj0.comp (prodRealEquivEuclid (n + k)).symm.surjective
  obtain ⟨d⟩ := exists_submersionChartData (by omega : k ≤ n + k + 1)
    (isOpen_interiorChartOpen TG e) hcd hpU hsurj
  exact ⟨⟨e, d⟩⟩

end HomotopyChartHelpers

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
