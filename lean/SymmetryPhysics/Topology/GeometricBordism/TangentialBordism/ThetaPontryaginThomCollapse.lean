/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HalfSmash
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomMap

/-!
# The Generalized Pontryagin–Thom Collapse Map `ℝ^{n+k} → X_+ ∧ Mθ`

Constructs the generalized Pontryagin–Thom collapse map for any `TangentialStructure k N`
and any topological space `X`:

1. **Compact-base Thom neighborhood lemma (`exists_radius_lt_one_of_compact_halfSmash`):**
   works for arbitrary (not necessarily compact or Hausdorff) `X` and `θ.B` using compactness of
   the manifold `M` (or bordism slab).
2. **Collapse map (`thetaCollapseMapAt`, `thetaCollapseMap`, `thetaPtHomotopyClass`):**
   ball-supported collapse `ℝ^{n+k} → HalfSmash X (Mθ θ) (mthetaBase θ)`, radial radius invariance,
   and empty manifold vanishing.
3. **Ball-supported reduction (`BallSupportedTheta`):**
   every class in `π_m(HalfSmash X (Mθ θ))` is represented by a ball-supported map, and equal
   classes are joined by a ball-supported homotopy via `halfSmashThomScale`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Compact-Base Half-Smash Neighborhood Lemma & Collapse Map -/

section CollapseMap

/-- For any compact parameter space `K` with continuous maps `fX : K → X` and `gB : K → θ.B`,
every open neighborhood of the basepoint in `HalfSmash X (Mθ θ)` contains all points over `K`
whose fiber norm exceeds a uniform threshold `r ∈ (0, 1)`. Requires no compactness on `X` or `θ.B`. -/
theorem exists_radius_lt_one_of_compact_halfSmash {k N : ℕ} {θ : TangentialStructure k N}
    {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
    {fX : K → X} (hfX : Continuous fX) {gB : K → θ.B} (hgB : Continuous gB)
    {U : Set (HalfSmash X (Mθ θ) (mthetaBase θ))} (hU_open : IsOpen U)
    (hU_mem : halfSmashBasepoint X (Mθ θ) (mthetaBase θ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ (x : K) (v : EuclideanSpace ℝ (Fin N))
        (hv : (θ.map (gB x)).1 *ᵥ v = (v : Fin N → ℝ)) (hle : ‖v‖ ≤ 1),
        r < ‖v‖ →
          halfSmashMk (fX x) (thomMk ⟨Bundle.TotalSpace.mk (gB x) ⟨v, hv⟩, hle⟩) ∈ U := by
  let S : Set (K × EuclideanSpace ℝ (Fin N)) :=
    {q | (θ.map (gB q.1)).1 *ᵥ q.2 = (q.2 : Fin N → ℝ) ∧ ‖q.2‖ ≤ 1 ∧
      halfSmashMk (fX q.1) (mkMTheta (gB q.1) q.2) ∉ U}
  have hmul : Continuous (fun q : K × EuclideanSpace ℝ (Fin N) => (θ.map (gB q.1)).1 *ᵥ q.2) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_grassmannian_val.comp (θ.map.continuous.comp (hgB.comp continuous_fst))))).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_snd)
  have hval : Continuous (fun q : K × EuclideanSpace ℝ (Fin N) => (q.2 : Fin N → ℝ)) :=
    continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hmap_cont : Continuous (fun q : K × EuclideanSpace ℝ (Fin N) =>
      halfSmashMk (y₀ := mthetaBase θ) (fX q.1) (mkMTheta (gB q.1) q.2)) :=
    continuous_halfSmashMk.comp ((hfX.comp continuous_fst).prodMk
      ((continuous_mkMTheta θ).comp ((hgB.comp continuous_fst).prodMk continuous_snd)))
  have hS_closed : IsClosed S :=
    (isClosed_eq hmul hval).inter
      ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
        (hU_open.preimage hmap_cont).isClosed_compl)
  have hS_compact : IsCompact S :=
    (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).of_isClosed_subset
      hS_closed fun q hq => ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.1⟩
  have hmk_eq : ∀ (x : K) (v : EuclideanSpace ℝ (Fin N))
      (hv : (θ.map (gB x)).1 *ᵥ v = (v : Fin N → ℝ)) (hle : ‖v‖ ≤ 1),
      mkMTheta (gB x) v = thomMk ⟨Bundle.TotalSpace.mk (gB x) ⟨v, hv⟩, hle⟩ := fun x v hv hle => by
    have hgv : grProjVec (θ.map (gB x)) v = v := grProjVec_eq_self hv
    rw [mkMTheta_of_norm_le_one (by rw [hgv]; exact hle)]
    exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hgv))))
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun x v hv hle _ => ?_⟩
    rw [← hmk_eq x v hv hle]
    by_contra hnot; exact (hS_emp ▸ (⟨hv, hle, hnot⟩ : (x, v) ∈ S) : (x, v) ∈ (∅ : Set _))
  · obtain ⟨q₀, hq₀S, hq₀_max⟩ := hS_compact.exists_isMaxOn hS_ne
      (continuous_norm.comp continuous_snd).continuousOn
    have hq₀_lt : ‖q₀.2‖ < 1 := lt_of_le_of_ne hq₀S.2.1 fun h1 =>
      hq₀S.2.2 (by
        rw [mkMTheta_of_one_le_norm (by rw [grProjVec_eq_self hq₀S.1]; exact h1.ge), halfSmashMk_base]
        exact hU_mem)
    refine ⟨max (1 / 2) ((‖q₀.2‖ + 1) / 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith), fun x v hv hle hgt => ?_⟩
    rw [← hmk_eq x v hv hle]
    by_contra hnot
    have hle₀ : (norm ∘ Prod.snd) (x, v) ≤ (norm ∘ Prod.snd) q₀ := hq₀_max ⟨hv, hle, hnot⟩
    dsimp only [Function.comp_apply] at hle₀
    linarith [le_max_right (1 / 2 : ℝ) ((‖q₀.2‖ + 1) / 2)]

/-- Build a point in `DiskBundle θ.tautBundle` from a normal vector of `s` with norm `< ε`. -/
def mkThetaDiskPoint {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    {ε : ℝ} (hε0 : 0 < ε) {x : s.M} {v : EuclideanSpace ℝ (Fin (n + k))}
    (hv : v ∈ normalSubspace n s.e x) (hlt : ‖v‖ < ε) :
    DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle :=
  ⟨Bundle.TotalSpace.mk (s.lift.lift x)
    ⟨ε⁻¹ • padVec hN v, by
      rw [s.lift.map_lift x]
      change (normalGaussMap n s.e s.e_imm hN x).1 *ᵥ (ε⁻¹ • (padVec hN v : Fin N → ℝ)) =
        ε⁻¹ • (padVec hN v : Fin N → ℝ)
      rw [Matrix.mulVec_smul, normalGaussMap_mulVec_padVec s.e_imm hN hv]⟩,
    by
      change ‖ε⁻¹ • padVec hN v‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0), norm_padVec]
      exact le_of_lt ((inv_mul_lt_iff₀ hε0).mpr (by simpa using hlt))⟩

/-- Pointwise generalized Pontryagin–Thom collapse value at radius `ε ∈ (0, T.radius]`. -/
def thetaCollapseFunAt {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (ε : ℝ) (hε0 : 0 < ε) (y : EuclideanSpace ℝ (Fin (n + k))) :
    HalfSmash X (Mθ θ) (mthetaBase θ) :=
  if hy : y ∈ T.nbhd then
    if hlt : ‖T.fiberVec ⟨y, hy⟩‖ < ε then
      halfSmashMk (s.f (T.retract ⟨y, hy⟩))
        (thomMk (mkThetaDiskPoint s hε0 (T.fiberVec_mem_normal ⟨y, hy⟩) hlt))
    else halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  else halfSmashBasepoint X (Mθ θ) (mthetaBase θ)

lemma thetaCollapseFunAt_of_mem {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    {ε : ℝ} (hε0 : 0 < ε) {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∈ T.nbhd) (hlt : ‖T.fiberVec ⟨y, hy⟩‖ < ε) :
    thetaCollapseFunAt s T ε hε0 y =
      halfSmashMk (s.f (T.retract ⟨y, hy⟩))
        (thomMk (mkThetaDiskPoint s hε0 (T.fiberVec_mem_normal ⟨y, hy⟩) hlt)) := by
  simp [thetaCollapseFunAt, hy, hlt]

lemma thetaCollapseFunAt_of_not_mem {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    {ε : ℝ} (hε0 : 0 < ε) {y : EuclideanSpace ℝ (Fin (n + k))} (hy : y ∉ T.nbhd) :
    thetaCollapseFunAt s T ε hε0 y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
  simp [thetaCollapseFunAt, hy]

lemma thetaCollapseFunAt_of_ge {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    {ε : ℝ} (hε0 : 0 < ε) {y : EuclideanSpace ℝ (Fin (n + k))} (hy : y ∈ T.nbhd)
    (hge : ε ≤ ‖T.fiberVec ⟨y, hy⟩‖) :
    thetaCollapseFunAt s T ε hε0 y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
  simp [thetaCollapseFunAt, hy, not_lt.mpr hge]

/-- Continuity of a 1-parameter family of generalized collapse maps with continuously varying
tubular radius `ε : I → (0, T.radius]`. -/
theorem continuous_thetaCollapseFamily {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (ε : unitInterval → ℝ) (hε_cont : Continuous ε)
    (hε_pos : ∀ u, 0 < ε u) (hε_le : ∀ u, ε u ≤ T.radius) :
    Continuous (fun p : unitInterval × EuclideanSpace ℝ (Fin (n + k)) =>
      thetaCollapseFunAt s T (ε p.1) (hε_pos p.1) p.2) := by
  let H : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → HalfSmash X (Mθ θ) (mthetaBase θ) :=
    fun p => thetaCollapseFunAt s T (ε p.1) (hε_pos p.1) p.2
  let tubeSet : Set (unitInterval × EuclideanSpace ℝ (Fin (n + k))) :=
    {p | ∃ hy : p.2 ∈ T.nbhd, ‖T.fiberVec ⟨p.2, hy⟩‖ < ε p.1}
  rw [continuous_iff_continuousAt]; rintro ⟨u₀, y₀⟩
  by_cases hmem : (u₀, y₀) ∈ tubeSet
  · let subSet : Set (unitInterval × T.nbhd) := {q | ‖T.fiberVec q.2‖ < ε q.1}
    have hsub_open : IsOpen subSet :=
      isOpen_lt (continuous_norm.comp (T.contMDiff_fiberVec.continuous.comp continuous_snd))
        (hε_cont.comp continuous_fst)
    let rawDisk : subSet → DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle := fun q =>
      mkThetaDiskPoint s (hε_pos q.1.1) (T.fiberVec_mem_normal q.1.2) q.2
    have hraw_cont : Continuous (fun q : subSet =>
        halfSmashMk (y₀ := mthetaBase θ) (s.f (T.retract q.1.2)) (thomMk (rawDisk q))) := by
      refine continuous_halfSmashMk.comp
        ((s.f.continuous.comp (T.contMDiff_retract.continuous.comp
          (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_thomMk.comp (Continuous.subtype_mk ?_ _)))
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ.map).continuous_iff]
      refine (s.lift.lift.continuous.comp (T.contMDiff_retract.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk ?_
      rw [(isInducing_tautEmbed k N).continuous_iff]
      exact ((θ.map.continuous.comp s.lift.lift.continuous).comp (T.contMDiff_retract.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk
        (((hε_cont.comp (continuous_fst.comp continuous_subtype_val)).inv₀
          (fun q => (hε_pos q.1.1).ne')).smul
          ((padVec hN).continuous.comp
            (T.contMDiff_fiberVec.continuous.comp (continuous_snd.comp continuous_subtype_val))))
    have hemb : IsOpenEmbedding (fun q : subSet => (q.1.1, (q.1.2 : EuclideanSpace ℝ (Fin (n + k))))) :=
      (IsOpenEmbedding.id.prodMap T.nbhd.isOpen.isOpenEmbedding_subtypeVal).comp
        hsub_open.isOpenEmbedding_subtypeVal
    rcases hmem with ⟨hy₀, hlt₀⟩
    have hcomp_eq : (H ∘ fun q : subSet => (q.1.1, (q.1.2 : EuclideanSpace ℝ (Fin (n + k))))) =
        fun q => halfSmashMk (s.f (T.retract q.1.2)) (thomMk (rawDisk q)) := by
      funext ⟨⟨u, ⟨y, hy⟩⟩, hlt⟩; exact thetaCollapseFunAt_of_mem s T (hε_pos u) hy hlt
    exact (hemb.continuousAt_iff (x := (⟨(u₀, ⟨y₀, hy₀⟩), hlt₀⟩ : subSet))).mp
      (hcomp_eq ▸ hraw_cont.continuousAt)
  · have hH0 : H (u₀, y₀) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
      by_cases hy₀ : y₀ ∈ T.nbhd
      · exact thetaCollapseFunAt_of_ge s T (hε_pos u₀) hy₀ (not_lt.mp fun hlt => hmem ⟨hy₀, hlt⟩)
      · exact thetaCollapseFunAt_of_not_mem s T (hε_pos u₀) hy₀
    change Tendsto H (𝓝 (u₀, y₀)) (𝓝 (H (u₀, y₀)))
    rw [hH0, Filter.tendsto_def]; intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := mem_nhds_iff.mp hU
    obtain ⟨r, hr0, hr1, hrU⟩ := exists_radius_lt_one_of_compact_halfSmash
      s.f.continuous s.lift.lift.continuous hU₀_open hU₀_mem
    let Bbox : Set (s.M × EuclideanSpace ℝ (Fin (n + k))) :=
      {q | q.2 ∈ normalSubspace n s.e q.1 ∧ ‖q.2‖ ≤ r * T.radius}
    have hBbox_closed : IsClosed Bbox := by
      have h1 : IsClosed {q : s.M × EuclideanSpace ℝ (Fin (n + k)) | q.2 ∈ normalSubspace n s.e q.1} := by
        simp_rw [(Submodule.starProjection_eq_self_iff (K := normalSubspace n s.e _)).symm]
        exact isClosed_eq (((contMDiff_normalProj s.e_smooth s.e_imm).continuous.comp continuous_fst).clm_apply
          continuous_snd) continuous_snd
      exact h1.inter (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
    have hBbox_compact : IsCompact Bbox :=
      (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) (r * T.radius))).of_isClosed_subset
        hBbox_closed fun q hq => ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2⟩
    let Cr : Set (unitInterval × (s.M × EuclideanSpace ℝ (Fin (n + k)))) :=
      {z | z.2 ∈ Bbox ∧ ‖z.2.2‖ ≤ r * ε z.1}
    have hCr_compact : IsCompact Cr :=
      (isCompact_univ.prod hBbox_compact).of_isClosed_subset
        ((hBbox_closed.preimage continuous_snd).inter
          (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd))
            (continuous_const.mul (hε_cont.comp continuous_fst))))
        fun _ hz => ⟨mem_univ _, hz.1⟩
    let φ : unitInterval × (s.M × EuclideanSpace ℝ (Fin (n + k))) → unitInterval × EuclideanSpace ℝ (Fin (n + k)) :=
      fun z => (z.1, s.e z.2.1 + z.2.2)
    have hKr_closed : IsClosed (φ '' Cr) :=
      (hCr_compact.image (continuous_fst.prodMk ((s.e_smooth.continuous.comp (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)))).isClosed
    have hnot_mem : (u₀, y₀) ∉ φ '' Cr := by
      rintro ⟨⟨u, ⟨x, v⟩⟩, ⟨⟨hv_norm, hv_box⟩, hv_rε⟩, hEq⟩
      cases congrArg Prod.fst hEq; have hy : s.e x + v = y₀ := congrArg Prod.snd hEq
      let p : NormalOpenDiskBundle n s.e T.radius :=
        ⟨⟨(x, v), hv_norm⟩, lt_of_le_of_lt hv_box (by nlinarith [T.radius_pos])⟩
      have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = y₀ := by
        simpa [p, normalExp] using (T.diffeo_val p).trans hy
      have hy₀_nbhd : y₀ ∈ T.nbhd := hdp ▸ (T.diffeo p).2
      have hfv : T.fiberVec ⟨y₀, hy₀_nbhd⟩ = v := by
        let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) s.e_smooth s.e_imm
        rw [show (⟨y₀, hy₀_nbhd⟩ : T.nbhd) = T.diffeo p from Subtype.ext hdp.symm,
          TubularNeighborhood.fiberVec, T.diffeo.symm_apply_apply]
      exact hmem ⟨hy₀_nbhd, by rw [hfv]; exact lt_of_le_of_lt hv_rε (by nlinarith [hε_pos u₀])⟩
    refine mem_of_superset (hKr_closed.isOpen_compl.mem_nhds hnot_mem) ?_
    rintro ⟨u, y⟩ hyKr; apply hU₀_sub
    by_cases hyT : (u, y) ∈ tubeSet
    · rcases hyT with ⟨hy_nbhd, hlt_ε⟩
      rw [show H (u, y) = _ from thetaCollapseFunAt_of_mem s T (hε_pos u) hy_nbhd hlt_ε]
      apply hrU; change r < ‖(ε u)⁻¹ • padVec hN (T.fiberVec ⟨y, hy_nbhd⟩)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hε_pos u)), norm_padVec]
      have hgt : r * ε u < ‖T.fiberVec ⟨y, hy_nbhd⟩‖ := by
        by_contra hle; push Not at hle
        exact hyKr ⟨(u, (T.retract ⟨y, hy_nbhd⟩, T.fiberVec ⟨y, hy_nbhd⟩)),
          ⟨⟨T.fiberVec_mem_normal _, hle.trans (mul_le_mul_of_nonneg_left (hε_le u) hr0.le)⟩, hle⟩,
          Prod.ext rfl (T.val_eq_emb_add_fiberVec ⟨y, hy_nbhd⟩).symm⟩
      exact (lt_inv_mul_iff₀ (hε_pos u)).mpr (by linarith)
    · have hbase : H (u, y) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
        by_cases hy_nbhd : y ∈ T.nbhd
        · exact thetaCollapseFunAt_of_ge s T (hε_pos u) hy_nbhd (not_lt.mp fun hlt => hyT ⟨hy_nbhd, hlt⟩)
        · exact thetaCollapseFunAt_of_not_mem s T (hε_pos u) hy_nbhd
      rw [hbase]; exact hU₀_mem

/-- Continuous generalized collapse map `ℝ^{n+k} → HalfSmash X (Mθ θ)` at radius `ε ∈ (0, T.radius]`. -/
def thetaCollapseMapAt {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) :
    C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) where
  toFun := thetaCollapseFunAt s T ε hε0
  continuous_toFun :=
    (continuous_thetaCollapseFamily s T (fun _ => ε) continuous_const
      (fun _ => hε0) (fun _ => hεle)).comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)

/-- Canonical generalized collapse map using `T.radius`. -/
abbrev thetaCollapseMap {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
  thetaCollapseMapAt s T T.radius T.radius_pos le_rfl

lemma thetaCollapseMapAt_eq_basepoint_outside_ball {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T)) :
    thetaCollapseMapAt s T ε hε0 hεle y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
  thetaCollapseFunAt_of_not_mem s T hε0 fun hmem =>
    hy ((Classical.choose_spec (exists_ball_bound_nbhd T)).2 y hmem)

/-- Pointed homotopy class in `π_{n+k}(HalfSmash X (Mθ θ))` at radius `ε`. -/
def thetaPtHomotopyClassAt {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) :
    PointedHomotopyGroup (n + k) (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :=
  homotopyGroupClassOfBallSupport (thetaCollapseMapAt s T ε hε0 hεle)
    (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) (ptSupportRadius T)
    (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T ε hε0 hεle hy)

/-- Canonical pointed homotopy class of `thetaCollapseMap s T`. -/
def thetaPtHomotopyClass {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    PointedHomotopyGroup (n + k) (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :=
  thetaPtHomotopyClassAt s T T.radius T.radius_pos le_rfl

/-- Radius invariance of `thetaPtHomotopyClassAt`. -/
theorem thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) :
    thetaPtHomotopyClassAt s T ε hε0 hεle = thetaPtHomotopyClass s T := by
  let rFun : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * ε + (u : ℝ) * T.radius
  have hr_cont : Continuous rFun :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hr_pos : ∀ u : unitInterval, 0 < rFun u := fun u => by
    have h1 : 0 ≤ (1 - (u : ℝ)) * ε := mul_nonneg (sub_nonneg.mpr u.2.2) hε0.le
    by_cases hu : (u : ℝ) = 0
    · simp [rFun, hu, hε0]
    · linarith [mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu)) T.radius_pos]
  have hr_le : ∀ u : unitInterval, rFun u ≤ T.radius := fun u => by dsimp [rFun]; nlinarith [u.2.1, u.2.2]
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy
    (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T ε hε0 hεle hy)
    (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T T.radius T.radius_pos le_rfl hy)
    ⟨fun p => thetaCollapseFunAt s T (rFun p.1) (hr_pos p.1) p.2,
      continuous_thetaCollapseFamily s T rFun hr_cont hr_pos hr_le⟩
    (fun y => by
      change thetaCollapseFunAt s T (rFun 0) _ y = thetaCollapseFunAt s T ε hε0 y
      have h0 : rFun 0 = ε := by simp [rFun]
      simp_rw [h0])
    (fun y => by
      change thetaCollapseFunAt s T (rFun 1) _ y = thetaCollapseFunAt s T T.radius T.radius_pos y
      have h1 : rFun 1 = T.radius := by simp [rFun]
      simp_rw [h1])
    (fun u y hy => thetaCollapseFunAt_of_not_mem s T (hr_pos u) fun hmem =>
      hy ((Classical.choose_spec (exists_ball_bound_nbhd T)).2 y hmem))

/-- Any empty `θ`-singular manifold maps to `0` (`1 ≤ n + k`). -/
theorem thetaPtHomotopyClass_of_isEmpty {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) [IsEmpty s.M] (hpos : 1 ≤ n + k)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    letI : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le hpos
    thetaPtHomotopyClass s T = 0 := by
  have : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le hpos
  have hconst : thetaCollapseMapAt s T T.radius T.radius_pos le_rfl =
      ContinuousMap.const (EuclideanSpace ℝ (Fin (n + k)))
        (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) := by
    ext y; exact thetaCollapseFunAt_of_not_mem s T T.radius_pos fun hy => IsEmpty.false (T.retract ⟨y, hy⟩)
  exact (homotopyGroupClassOfBallSupport_eq_of_homotopy
    (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T T.radius T.radius_pos le_rfl hy)
    (fun _ _ => rfl)
    (ContinuousMap.const _ (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)))
    (fun y => by rw [hconst]; rfl) (fun _ => rfl) (R := ptSupportRadius T) (fun _ _ _ => rfl)).trans
    (homotopyGroupClassOfBallSupport_const_eq_zero (n + k) _ (ptSupportRadius T))

end CollapseMap

/-! ### 3. Ball-Supported Maps into `HalfSmash X (Mθ θ)` -/

section BallSupported

/-- A continuous map `ℝ^m → HalfSmash X (Mθ θ)` equal to the basepoint outside `ball 0 radius`. -/
structure BallSupportedTheta (m k N : ℕ) (θ : TangentialStructure k N)
    (X : Type*) [TopologicalSpace X] where
  toContinuousMap : C(EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ))
  radius : ℝ
  radius_pos : 0 < radius
  support_ball : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) radius,
    toContinuousMap x = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)

namespace BallSupportedTheta

/-- Pointed homotopy class in `π_m(HalfSmash X (Mθ θ))`. -/
def homotopyClass {m k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (f : BallSupportedTheta m k N θ X) :
    PointedHomotopyGroup m (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :=
  homotopyGroupClassOfBallSupport f.toContinuousMap (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
    f.radius f.support_ball

/-- Projection `BallSupportedTheta → BallSupportedMO` via `halfSmashToMO`. -/
def toMO {m k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (f : BallSupportedTheta m k N θ X) : BallSupportedMO m k N where
  toContinuousMap := (halfSmashToMO X θ).comp f.toContinuousMap
  radius := f.radius
  radius_pos := f.radius_pos
  support_ball := fun x hx => by
    change halfSmashToMO X θ (f.toContinuousMap x) = moBase k N
    rw [f.support_ball x hx, halfSmashToMO_basepoint]

/-- Constant basepoint map `ℝ^m → {*}`. -/
def constBase (m k N : ℕ) (θ : TangentialStructure k N) (X : Type*) [TopologicalSpace X] :
    BallSupportedTheta m k N θ X where
  toContinuousMap := ContinuousMap.const _ (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
  radius := 1
  radius_pos := zero_lt_one
  support_ball := fun _ _ => rfl

end BallSupportedTheta

/-- Every pointed homotopy class in `π_m(HalfSmash X (Mθ θ))` is represented by a `BallSupportedTheta`. -/
theorem exists_ballSupportedTheta_of_homotopyClass (m k N : ℕ) (θ : TangentialStructure k N)
    (X : Type*) [TopologicalSpace X]
    (c : PointedHomotopyGroup m (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) :
    ∃ f : BallSupportedTheta m k N θ X, f.homotopyClass = c := by
  let y₀ := halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  let pc := (spherePointedHomotopyClassEquivPointedHomotopyGroup m y₀).symm c
  obtain ⟨F, hF⟩ := Quotient.exists_rep pc
  let U : Set (HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    (halfSmashToMO X θ) ⁻¹' (closedDiskMO k N (1 / 2))ᶜ
  have hU_open : IsOpen U :=
    (isClosed_closedDiskMO (by norm_num)).isOpen_compl.preimage (halfSmashToMO X θ).continuous
  have hU_mem : y₀ ∈ U := by
    change halfSmashToMO X θ y₀ ∉ closedDiskMO k N (1 / 2)
    rw [halfSmashToMO_basepoint]; rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
  have hinf : OnePoint.infty ∈ (F.toContinuousMap.comp
      ⟨onePointEuclideanHomeoSphere m, (onePointEuclideanHomeoSphere m).continuous⟩) ⁻¹' U := by
    simpa [F.map_base] using hU_mem
  have hK := ((OnePoint.isOpen_iff_of_mem hinf).mp
    (hU_open.preimage (F.continuous.comp (onePointEuclideanHomeoSphere m).continuous))).2
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin m))
  let R : ℝ := max r 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : (((↑) : EuclideanSpace ℝ (Fin m) → OnePoint _) ⁻¹'
      ((F.toContinuousMap.comp ⟨onePointEuclideanHomeoSphere m,
        (onePointEuclideanHomeoSphere m).continuous⟩) ⁻¹' U))ᶜ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R :=
    hr.trans (Metric.ball_subset_ball (le_max_left _ _))
  let sc := halfSmashThomScale X θ 2 (by norm_num)
  let g : C(EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun x => sc (1, F (onePointEuclideanHomeoSphere m x)),
      sc.continuous.comp (continuous_const.prodMk
        (F.continuous.comp ((onePointEuclideanHomeoSphere m).continuous.comp OnePoint.continuous_coe)))⟩
  have hg_supp : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, g x = y₀ := fun x hx =>
    halfSmashThomScale_one_of_notMem_openDisk (r := 1 / 2) (by norm_num) (by norm_num) fun hmem =>
      hx (hK_sub (by
        change F (onePointEuclideanHomeoSphere m x) ∉ U
        simp only [U, mem_preimage, mem_compl_iff, not_not]
        rcases hmem with ⟨p, hp, h⟩; exact ⟨p, hp.le, h⟩))
  refine ⟨⟨g, R, hR_pos, hg_supp⟩, ?_⟩
  have hhom : PointedHomotopic F (extendOfBallSupport g y₀ R hg_supp) := by
    refine ⟨⟨⟨⟨fun p => sc (p.1, F p.2),
      sc.continuous.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))⟩,
      fun z => halfSmashThomScale_zero X θ 2 (by norm_num) (F z), fun z => ?_⟩, ?_⟩⟩
    · cases hz : (onePointEuclideanHomeoSphere m).symm z using OnePoint.rec with
      | infty =>
        have hz' : z = smoothSphereBasepoint m := by
          simpa using congrArg (onePointEuclideanHomeoSphere m) hz
        subst hz'; simp [sc, y₀]
      | coe x =>
        have hz' : z = onePointEuclideanHomeoSphere m x := by
          simpa using congrArg (onePointEuclideanHomeoSphere m) hz
        subst hz'; simp [extendOfBallSupport, g]
    · intro t z hz; rcases mem_singleton_iff.mp hz with rfl
      change sc (t, F.toContinuousMap (smoothSphereBasepoint m)) = F.toContinuousMap (smoothSphereBasepoint m)
      rw [F.map_base]; exact halfSmashThomScale_base X θ 2 (by norm_num) t
  change Additive.ofMul (spherePointedHomotopyClassEquivPi m y₀
    (PointedHomotopyClass.mk (extendOfBallSupport g y₀ R hg_supp))) = c
  rw [← PointedHomotopyClass.sound hhom]
  change spherePointedHomotopyClassEquivPointedHomotopyGroup m y₀ (PointedHomotopyClass.mk F) = c
  rw [show PointedHomotopyClass.mk F = pc from hF]
  exact Equiv.apply_symm_apply _ c

/-- Two `BallSupportedTheta` maps with the same homotopy class are joined by a ball-supported homotopy. -/
theorem exists_ballSupportedTheta_homotopy_of_eq {m k N : ℕ} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] {f₀ f₁ : BallSupportedTheta m k N θ X}
    (heq : f₀.homotopyClass = f₁.homotopyClass) :
    ∃ (R : ℝ) (H : C(unitInterval × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ))),
      0 < R ∧ (∀ x, H (0, x) = f₀.toContinuousMap x) ∧ (∀ x, H (1, x) = f₁.toContinuousMap x) ∧
      (∀ s x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R →
        H (s, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) := by
  let y₀ := halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  have hpc : PointedHomotopic
      (extendOfBallSupport f₀.toContinuousMap y₀ f₀.radius f₀.support_ball)
      (extendOfBallSupport f₁.toContinuousMap y₀ f₁.radius f₁.support_ball) :=
    PointedHomotopyClass.exact
      ((spherePointedHomotopyClassEquivPointedHomotopyGroup m y₀).injective heq)
  rcases hpc with ⟨H⟩
  let U : Set (HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    (halfSmashToMO X θ) ⁻¹' (closedDiskMO k N (1 / 2))ᶜ
  have hU_open : IsOpen U :=
    (isClosed_closedDiskMO (by norm_num)).isOpen_compl.preimage (halfSmashToMO X θ).continuous
  have hU_mem : y₀ ∈ U := by
    change halfSmashToMO X θ y₀ ∉ closedDiskMO k N (1 / 2)
    rw [halfSmashToMO_basepoint]; rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
  let S : Set (unitInterval × OnePoint (EuclideanSpace ℝ (Fin m))) :=
    (fun p : unitInterval × OnePoint (EuclideanSpace ℝ (Fin m)) =>
      H (p.1, onePointEuclideanHomeoSphere m p.2)) ⁻¹' U
  have hS_open : IsOpen S := hU_open.preimage
    (H.continuous.comp (continuous_fst.prodMk ((onePointEuclideanHomeoSphere m).continuous.comp continuous_snd)))
  have hS_inf : ∀ t : unitInterval, (t, OnePoint.infty) ∈ S := fun t => by
    change H (t, onePointEuclideanHomeoSphere m OnePoint.infty) ∈ U
    rw [onePointEuclideanHomeoSphere_infty, H.eq_fst t (mem_singleton _)]
    simpa [extendOfBallSupport] using hU_mem
  obtain ⟨_, V, _, hV_open, hU1, hV_inf, hsub⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin m)))))
      hS_open (by rintro ⟨t, z⟩ ⟨_, hz⟩; rcases mem_singleton_iff.mp hz with rfl; exact hS_inf t)
  have hK := ((OnePoint.isOpen_iff_of_mem (hV_inf rfl)).mp hV_open).2
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin m))
  let R : ℝ := max (max f₀.radius f₁.radius) (max r 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right r 1).trans (le_max_right _ _))
  have hR_f₀ : f₀.radius ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_f₁ : f₁.radius ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_r : r ≤ R := (le_max_left r 1).trans (le_max_right _ _)
  let pIcc : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  let sc := halfSmashThomScale X θ 2 (by norm_num)
  let H1 : C(unitInterval × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun ⟨t, x⟩ => sc (pIcc (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ)))),
        H (pIcc (3 * (t : ℝ) - 1), onePointEuclideanHomeoSphere m x)),
      sc.continuous.comp <|
        (continuous_projIcc.comp <|
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).min
            (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).prodMk <|
        H.continuous.comp <|
          (continuous_projIcc.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            ((onePointEuclideanHomeoSphere m).continuous.comp (OnePoint.continuous_coe.comp continuous_snd))⟩
  refine ⟨R, H1, hR_pos, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · have h1 : pIcc (min (3 * ((0 : unitInterval) : ℝ)) (3 * (1 - ((0 : unitInterval) : ℝ)))) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    have h2 : pIcc (3 * ((0 : unitInterval) : ℝ) - 1) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    change sc (_, H (_, onePointEuclideanHomeoSphere m x)) = f₀.toContinuousMap x
    rw [h1, h2, halfSmashThomScale_zero, H.apply_zero]; simp [extendOfBallSupport]
  · have h1 : pIcc (min (3 * ((1 : unitInterval) : ℝ)) (3 * (1 - ((1 : unitInterval) : ℝ)))) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    have h2 : pIcc (3 * ((1 : unitInterval) : ℝ) - 1) = 1 :=
      Set.projIcc_of_right_le zero_le_one (by norm_num)
    change sc (_, H (_, onePointEuclideanHomeoSphere m x)) = f₁.toContinuousMap x
    rw [h1, h2, halfSmashThomScale_zero, H.apply_one]; simp [extendOfBallSupport]
  · change sc (_, H (_, onePointEuclideanHomeoSphere m x)) = y₀
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · have h0 : pIcc (3 * (t : ℝ) - 1) = 0 := Set.projIcc_of_le_left zero_le_one (by linarith)
      rw [h0, H.apply_zero]
      simp [extendOfBallSupport, f₀.support_ball x (fun hb => hx (Metric.ball_subset_ball hR_f₀ hb)), sc, y₀]
    · have h1' : (1 / 3 : ℝ) < (t : ℝ) := lt_of_not_ge h1
      by_cases h2 : (t : ℝ) ≤ 2 / 3
      · have h1m : pIcc (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ)))) = 1 :=
          Set.projIcc_of_right_le zero_le_one (le_min (by linarith) (by linarith))
        rw [h1m]
        exact halfSmashThomScale_one_of_notMem_openDisk (r := 1 / 2) (by norm_num) (by norm_num) fun hmem => by
          have hxV : (x : OnePoint _) ∈ V := by
            by_contra hnot; exact hx (Metric.ball_subset_ball hR_r (hr hnot))
          have hmemU := hsub (a := (pIcc (3 * (t : ℝ) - 1), (x : OnePoint _))) ⟨hU1 (mem_univ _), hxV⟩
          rcases hmem with ⟨p, hp, h⟩; exact hmemU ⟨p, hp.le, h⟩
      · have h2' : (2 / 3 : ℝ) < (t : ℝ) := lt_of_not_ge h2
        have h1t : pIcc (3 * (t : ℝ) - 1) = 1 := Set.projIcc_of_right_le zero_le_one (by linarith)
        rw [h1t, H.apply_one]
        simp [extendOfBallSupport, f₁.support_ball x (fun hb => hx (Metric.ball_subset_ball hR_f₁ hb)), sc, y₀]

end BallSupported

end SymmetryPhysics.Topology.GeometricBordism.Theta
