/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralModelCylinder

/-!
# Integral Boundary Fundamental Class `∂_* [W, ∂W]_ℤ = [∂W]_ℤ`

Builds on `IntegralCollaredLefschetz` and `IntegralModelCylinder` to prove the integral boundary
fundamental-class theorem for compact Hausdorff collared smooth `(d + 1)`-manifolds with boundary
`(W, ∂W)`:

1. **Local generator formula** (`intCollaredBoundaryFundClass_localGen_eq`): for every boundary
   chart `e` around `x ∈ ∂W`, the local restriction of `∂_* (intCollaredFundRel C O_int)` at `x`
   equals the image of `O_int.localGen (collarInteriorPt C x)` under `modelCylBoundaryEquiv d`.
2. **Induced boundary orientation** (`intCollaredBoundaryOrientation C O_int`) and exact identity
   `intCollaredBoundaryFundClass_eq : intCollaredBoundaryFundClass C O_int = intManifoldFundamentalClass d ↥∂W (intCollaredBoundaryOrientation C O_int)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory Opposite Simplicial
open scoped Classical BigOperators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

private def chartBallHomeo {d : ℕ} {Y : Type} [TopologicalSpace Y] {x : Y}
    (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) (hr_sub : Metric.ball (e x) r ⊆ e.target) :
    ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ ↥(e.source ∩ e ⁻¹' Metric.ball (e x) r) := by
  have hball : ∀ v : EuclideanSpace ℝ (Fin d), v ∈ Metric.ball 0 1 → e x + r • v ∈ Metric.ball (e x) r := fun v hv => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hv' : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    nlinarith
  have hinv : ∀ y : ↥(e.source ∩ e ⁻¹' Metric.ball (e x) r), r⁻¹ • (e y.1 - e x) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun y => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
    have hdist : ‖e y.1 - e x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using y.2.2
    linarith
  exact
    { toFun := fun v => ⟨e.symm (e x + r • v.1), e.map_target (hr_sub (hball v.1 v.2)), by
        change e (e.symm (e x + r • v.1)) ∈ Metric.ball (e x) r; rw [e.right_inv (hr_sub (hball v.1 v.2))]; exact hball v.1 v.2⟩
      invFun := fun y => ⟨r⁻¹ • (e y.1 - e x), hinv y⟩
      left_inv := fun v => Subtype.ext (by change r⁻¹ • (e (e.symm (e x + r • v.1)) - e x) = v.1
                                           rw [e.right_inv (hr_sub (hball v.1 v.2)), add_sub_cancel_left, inv_smul_smul₀ hr.ne'])
      right_inv := fun y => Subtype.ext (by change e.symm (e x + r • (r⁻¹ • (e y.1 - e x))) = y.1
                                            rw [smul_inv_smul₀ hr.ne', add_sub_cancel, e.left_inv y.2.1])
      continuous_toFun := (e.continuousOn_symm.comp_continuous (continuous_const.add ((continuous_const_smul r).comp continuous_subtype_val)) fun v => hr_sub (hball v.1 v.2)).subtype_mk _
      continuous_invFun := ((continuous_const_smul r⁻¹).comp ((e.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1).sub continuous_const)).subtype_mk hinv }

section CollaredBoundary

variable {d : ℕ} {W : Type} [TopologicalSpace W]

/-- Boundary-indexed collar homeomorphism `∂W × [0, 1) ≃ₜ C.collarSet` with `ψ(x, 0) = x`. -/
def boundaryIndexedCollar {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) :
    (↥bdy × Set.Ico (0 : ℝ) 1) ≃ₜ C.collarSet :=
  let eB : ↥bdy ≃ₜ C.B :=
    { toFun := fun x => (C.collarHomeo.symm ⟨x.1, C.bdy_subset_collar x.2⟩).1
      invFun := fun b => ⟨(C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩) : W), (C.mem_bdy_iff _).mpr rfl⟩
      left_inv := fun x => Subtype.ext <| by
        let q := C.collarHomeo.symm ⟨x.1, C.bdy_subset_collar x.2⟩
        have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by rw [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)]; exact x.2)
        change (C.collarHomeo (q.1, ⟨0, le_rfl, zero_lt_one⟩) : W) = x.1
        rw [show (q.1, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) = q from Prod.ext rfl (Subtype.ext hq0.symm)]
        exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)
      right_inv := fun b => by
        change (C.collarHomeo.symm ⟨(C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩) : W), _⟩).1 = b
        rw [show (⟨(C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩) : W), _⟩ : C.collarSet) = C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩) from Subtype.ext rfl, C.collarHomeo.symm_apply_apply]
      continuous_toFun := continuous_fst.comp (C.collarHomeo.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
      continuous_invFun := (continuous_subtype_val.comp (C.collarHomeo.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _ }
  (eB.prodCongr (Homeomorph.refl _)).trans C.collarHomeo

lemma boundaryIndexedCollar_zero {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) (x : ↥bdy) :
    (boundaryIndexedCollar C (x, ⟨0, le_rfl, zero_lt_one⟩) : W) = x.1 := by
  let q := C.collarHomeo.symm ⟨x.1, C.bdy_subset_collar x.2⟩
  have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by rw [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)]; exact x.2)
  change (C.collarHomeo (q.1, ⟨0, le_rfl, zero_lt_one⟩) : W) = x.1
  rw [show (q.1, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) = q from Prod.ext rfl (Subtype.ext hq0.symm)]
  exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)

lemma boundaryIndexedCollar_mem_bdy_iff {bdy : Set W} (C : TopologicalBoundaryCollar W bdy)
    (p : ↥bdy × Set.Ico (0 : ℝ) 1) : (boundaryIndexedCollar C p : W) ∈ bdy ↔ p.2.1 = 0 := C.mem_bdy_iff _

/-- Interior point `ψ(x, 3/8) ∈ ∂Wᶜ` associated to `x ∈ ∂W` via `boundaryIndexedCollar C`. -/
def collarInteriorPt {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) (x : ↥bdy) : ↥(bdyᶜ : Set W) :=
  ⟨(boundaryIndexedCollar C (x, ⟨3 / 8, by norm_num, by norm_num⟩) : W), fun h => by
    have h0 := (boundaryIndexedCollar_mem_bdy_iff C _).mp h; norm_num at h0⟩

private def collarLocalOpen {bdy : Set W} (C : TopologicalBoundaryCollar W bdy)
    {x : ↥bdy} (e : OpenPartialHomeomorph ↥bdy (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Set W :=
  (fun p : ↥bdy × Set.Ico (0 : ℝ) 1 => (boundaryIndexedCollar C p : W)) '' ((e.source ∩ e ⁻¹' Metric.ball (e x) r) ×ˢ Set.univ)

private lemma isOpen_collarLocalOpen {bdy : Set W} (C : TopologicalBoundaryCollar W bdy)
    {x : ↥bdy} (e : OpenPartialHomeomorph ↥bdy (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    IsOpen (collarLocalOpen C e r (x := x)) := by
  have hUx : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x) r) := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  rw [show collarLocalOpen C e r (x := x) = Subtype.val '' (boundaryIndexedCollar C '' ((e.source ∩ e ⁻¹' Metric.ball (e x) r) ×ˢ Set.univ)) from Set.image_comp Subtype.val _ _]
  exact C.isOpen_collarSet.isOpenMap_subtype_val _ ((boundaryIndexedCollar C).isOpenMap _ (hUx.prod isOpen_univ))

private def collarLocalHomeo {bdy : Set W} (C : TopologicalBoundaryCollar W bdy)
    {x : ↥bdy} (e : OpenPartialHomeomorph ↥bdy (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) (hr_sub : Metric.ball (e x) r ⊆ e.target) :
    ModelCyl d ≃ₜ ↥(collarLocalOpen C e r (x := x)) := by
  let ψ := boundaryIndexedCollar C; let ψB := chartBallHomeo e hr hr_sub
  have hwC : ∀ w : ↥(collarLocalOpen C e r (x := x)), w.1 ∈ C.collarSet := fun w => by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2
  have hqU : ∀ w : ↥(collarLocalOpen C e r (x := x)), (ψ.symm ⟨w.1, hwC w⟩).1 ∈ e.source ∩ e ⁻¹' Metric.ball (e x) r := fun w => by
    rcases w.2 with ⟨p, hp, hpw⟩
    rw [show ψ.symm ⟨w.1, hwC w⟩ = p from by rw [show (⟨w.1, hwC w⟩ : C.collarSet) = ψ p from Subtype.ext hpw.symm, ψ.symm_apply_apply]]; exact hp.1
  exact
    { toFun := fun v => ⟨(ψ ((ψB ⟨v.1.1, v.2.1⟩).1, ⟨v.1.2, v.2.2⟩) : W), ⟨((ψB ⟨v.1.1, v.2.1⟩).1, ⟨v.1.2, v.2.2⟩), ⟨(ψB ⟨v.1.1, v.2.1⟩).2, trivial⟩, rfl⟩⟩
      invFun := fun w => ⟨((ψB.symm ⟨(ψ.symm ⟨w.1, hwC w⟩).1, hqU w⟩).1, (ψ.symm ⟨w.1, hwC w⟩).2.1), (ψB.symm _).2, (ψ.symm _).2.2⟩
      left_inv := fun v => Subtype.ext <| Prod.ext
        (by have h1 : ψ.symm (ψ ((ψB ⟨v.1.1, v.2.1⟩).1, ⟨v.1.2, v.2.2⟩)) = _ := ψ.symm_apply_apply _
            change (ψB.symm ⟨(ψ.symm (ψ _)).1, _⟩).1 = v.1.1
            rw [show (⟨(ψ.symm (ψ _)).1, _⟩ : ↥(e.source ∩ e ⁻¹' Metric.ball (e x) r)) = ψB ⟨v.1.1, v.2.1⟩ from Subtype.ext (congrArg Prod.fst h1), ψB.symm_apply_apply])
        (by change (ψ.symm (ψ _)).2.1 = v.1.2; rw [ψ.symm_apply_apply])
      right_inv := fun w => Subtype.ext <| by
        have hqEq : ((ψB (ψB.symm ⟨(ψ.symm ⟨w.1, hwC w⟩).1, hqU w⟩)).1, (⟨(ψ.symm ⟨w.1, hwC w⟩).2.1, (ψ.symm ⟨w.1, hwC w⟩).2.2⟩ : Set.Ico (0 : ℝ) 1)) = ψ.symm ⟨w.1, hwC w⟩ :=
          Prod.ext (congrArg Subtype.val (ψB.apply_symm_apply _)) rfl
        change (ψ _ : W) = w.1; rw [hqEq]; exact congrArg Subtype.val (ψ.apply_symm_apply ⟨w.1, hwC w⟩)
      continuous_toFun := (continuous_subtype_val.comp (ψ.continuous.comp
        ((continuous_subtype_val.comp (ψB.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk fun v => v.2.1))).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun v => v.2.2)))).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
        (continuous_subtype_val.comp (ψB.symm.continuous.comp ((continuous_fst.comp (ψ.symm.continuous.comp (continuous_subtype_val.subtype_mk hwC))).subtype_mk hqU)))
        (continuous_subtype_val.comp (continuous_snd.comp (ψ.symm.continuous.comp (continuous_subtype_val.subtype_mk hwC))))) _ }

section CollaredManifoldBoundary

variable [T2Space W] [CompactSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- Integral boundary class `∂_* [W, ∂W]_ℤ ∈ H_d(∂W; ℤ)` of a collared manifold with boundary. -/
def intCollaredBoundaryFundClass
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) :
    IntTopHomology ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) d :=
  intHomologyMap (intSubspaceSSetIso W (((𝓡 d).prod (𝓡∂ 1)).boundary W)).hom d
    (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) d
      (intCollaredFundRel C O_int))

/-- Local chart-collar isomorphism `H_{d+1}(ModelCyl d, ModelCyl d \ {p}; ℤ) ≃ₗ[ℤ] H_{d+1}(∂Wᶜ, ∂Wᶜ \ {ψ(x, 3/8)}; ℤ)`. -/
def collarLocalTopEquiv
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {x : ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W)}
    (e : OpenPartialHomeomorph ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) (EuclideanSpace ℝ (Fin d)))
    (hx : x ∈ e.source) {r : ℝ} (hr : 0 < r) (hr_sub : Metric.ball (e x) r ⊆ e.target) :
    IntTopRelHomology (ModelCyl d) ({modelCylPt d}ᶜ : Set (ModelCyl d)) (d + 1) ≃ₗ[ℤ]
      IntTopRelHomology ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W) ({collarInteriorPt C x}ᶜ : Set _) (d + 1) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W; let Ex := collarLocalOpen C e r (x := x)
  let Φ := collarLocalHomeo C e hr hr_sub; let pInt := collarInteriorPt C x
  have hΦ_pt : (Φ (modelCylPt d) : W) = pInt.1 := by
    change (boundaryIndexedCollar C (e.symm (e x + r • (0 : EuclideanSpace ℝ (Fin d))), ⟨3 / 8, by norm_num, by norm_num⟩) : W) = _
    rw [smul_zero, add_zero, e.left_inv hx]; rfl
  have hExcEx : Exᶜ ⊆ interior ({pInt.1}ᶜ : Set W) := by
    rw [isOpen_compl_singleton.interior_eq]; intro w hw hEq; apply hw; rw [Set.mem_singleton_iff.mp hEq, ← hΦ_pt]; exact (Φ _).2
  have hExcInt : (bdyᶜ : Set W)ᶜ ⊆ interior ({pInt.1}ᶜ : Set W) := by
    rw [compl_compl, isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact pInt.2 (Set.mem_singleton_iff.mp hEq ▸ hw)
  have hΦ_compl : ∀ v : ModelCyl d, v ∈ ({modelCylPt d}ᶜ : Set (ModelCyl d)) ↔ Φ v ∈ (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set W) : Set ↥Ex) :=
    fun v => not_congr ⟨fun h => by rw [Set.mem_singleton_iff.mp h]; exact Set.mem_singleton_iff.mpr hΦ_pt,
      fun h => Set.mem_singleton_iff.mpr (Φ.injective (Subtype.ext ((Set.mem_singleton_iff.mp h).trans hΦ_pt.symm)))⟩
  have hsubInt : (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set W) : Set ↥(bdyᶜ : Set W)) = ({pInt}ᶜ : Set _) := by ext u; simp [Subtype.ext_iff]
  exact (intTopRelHomologyEquivOfPairHomeomorph Φ hΦ_compl (d + 1)).trans
    ((intTopRelHomology_excision_open (isOpen_collarLocalOpen C e r) hExcEx (d + 1)).trans
      ((intTopRelHomology_excision_open C.isOpen_bdyCompl hExcInt (d + 1)).symm.trans
        (intTopRelHomologyEquivOfEq hsubInt (d + 1))))

/-- **Local Generator Formula for `∂_* [W, ∂W]_ℤ`:** for every boundary chart `e` around `x ∈ ∂W`,
the local restriction of `intCollaredBoundaryFundClass C O_int` at `x` equals the model-cylinder
boundary image of `O_int.localGen (collarInteriorPt C x)`. -/
theorem intCollaredBoundaryFundClass_localGen_eq
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    {x : ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W)}
    (e : OpenPartialHomeomorph ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) (EuclideanSpace ℝ (Fin d)))
    (hx : x ∈ e.source) {r : ℝ} (hr : 0 < r) (hr_sub : Metric.ball (e x) r ⊆ e.target) :
    intLocalHomologyMap ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) x d (intCollaredBoundaryFundClass C O_int) =
      (intChartLocalHomologyEquiv e hx d).symm
        (modelCylBoundaryEquiv d ((collarLocalTopEquiv C e hx hr hr_sub).symm (O_int.localGen (collarInteriorPt C x)))) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W; let intW := ↥(bdyᶜ : Set W)
  let ψ := boundaryIndexedCollar C; let Ex := collarLocalOpen C e r (x := x)
  let Φ := collarLocalHomeo C e hr hr_sub; let pInt := collarInteriorPt C x
  let N := collarNbhd C (1 / 4)
  have hqpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hψ_N : ∀ p : ↥bdy × Set.Ico (0 : ℝ) 1, (ψ p : W) ∈ N ↔ p.2.1 < 1 / 4 := fun p =>
    ⟨fun ⟨q, hq, hEq⟩ => by
      have hqp : q.2 = p.2 := congrArg Prod.snd (C.collarHomeo.injective (Subtype.ext hEq))
      rw [← hqp]; exact hq, fun hp => ⟨((C.collarHomeo.symm ⟨p.1.1, C.bdy_subset_collar p.1.2⟩).1, p.2), hp, rfl⟩⟩
  let Dx : Set ↥bdy := e.symm '' Metric.closedBall (e x) (r / 2)
  have hDx_sub : Metric.closedBall (e x) (r / 2) ⊆ e.target := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  have hDx_comp : IsCompact Dx := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hDx_sub)
  let Ihalf : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 ≤ 1 / 2}
  have hIhalf : IsCompact Ihalf := by
    rw [show Ihalf = (fun s : Set.Icc (0 : ℝ) (1 / 2) => (⟨s.1, s.2.1, lt_of_le_of_lt s.2.2 (by norm_num)⟩ : Set.Ico (0 : ℝ) 1)) '' Set.univ from by
      ext t; exact ⟨fun ht => ⟨⟨t.1, t.2.1, ht⟩, trivial, rfl⟩, by rintro ⟨s, _, rfl⟩; exact s.2.2⟩]
    exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  let Qx : Set W := (fun p : ↥bdy × Set.Ico (0 : ℝ) 1 => (ψ p : W)) '' (Dx ×ˢ Ihalf)
  have hQx_comp : IsCompact Qx := (hDx_comp.prod hIhalf).image (continuous_subtype_val.comp ψ.continuous)
  let Bout : Set W := Qxᶜ; let A : Set W := N ∪ Bout
  have hBout_open : IsOpen Bout := hQx_comp.isClosed.isOpen_compl; have hA_open : IsOpen A := (isOpen_collarNbhd C (1 / 4)).union hBout_open
  have hExC_Bout : Exᶜ ⊆ Bout := fun w hw ⟨p, ⟨⟨z, hz, hp1⟩, _⟩, hpw⟩ => hw ⟨p, ⟨⟨hp1 ▸ e.map_target (hDx_sub hz), by
    change e p.1 ∈ Metric.ball (e x) r; rw [← hp1, e.right_inv (hDx_sub hz)]; exact Metric.closedBall_subset_ball (half_lt_self hr) hz⟩, trivial⟩, hpw⟩
  have hExC_A : Exᶜ ⊆ interior A := by rw [hA_open.interior_eq]; exact hExC_Bout.trans Set.subset_union_right
  have hΦ_B : ∀ v : ModelCyl d, v ∈ modelCylB d ↔ Φ v ∈ (Subtype.val ⁻¹' Bout : Set ↥Ex) := fun v => by
    have hmem : e x + r • v.1.1 ∈ Metric.ball (e x) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hv : ‖v.1.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using v.2.1
      nlinarith
    refine not_congr ⟨fun ⟨hv1, hv2⟩ => ⟨(e.symm (e x + r • v.1.1), ⟨v.1.2, v.2.2⟩), ⟨⟨e x + r • v.1.1, by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hv1' : ‖v.1.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv1
      nlinarith, rfl⟩, hv2⟩, rfl⟩, fun ⟨p, ⟨⟨z, hz, hp1⟩, hp2⟩, hpEq⟩ => ?_⟩
    have hpv := ψ.injective (Subtype.ext hpEq : ψ p = ψ (e.symm (e x + r • v.1.1), ⟨v.1.2, v.2.2⟩))
    have hzEq : z = e x + r • v.1.1 := by
      have := congrArg e (hp1.trans (congrArg Prod.fst hpv)); rwa [e.right_inv (hDx_sub hz), e.right_inv (hr_sub hmem)] at this
    have h2 : p.2.1 = v.1.2 := congrArg (fun q : ↥bdy × Set.Ico (0 : ℝ) 1 => q.2.1) hpv
    refine ⟨?_, h2 ▸ hp2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzn : ‖r • v.1.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, hzEq] using hz
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hzn; nlinarith
  have hΦ_A : ∀ v : ModelCyl d, v ∈ modelCylA d ↔ Φ v ∈ (Subtype.val ⁻¹' A : Set ↥Ex) := fun v =>
    or_congr (hψ_N ((chartBallHomeo e hr hr_sub ⟨v.1.1, v.2.1⟩).1, ⟨v.1.2, v.2.2⟩)).symm (hΦ_B v)
  let μW := intCollaredFundRel C O_int
  have hBdyA : Set.MapsTo (ContinuousMap.id W) bdy A := fun _ hw => Or.inl (bdy_subset_collarNbhd C hqpos hw)
  let zx : IntTopRelHomology W A (d + 1) := intTopRelHomologyMap (ContinuousMap.id W) hBdyA (d + 1) μW
  let eExc1 := intTopRelHomology_excision_open (isOpen_collarLocalOpen C e r) hExC_A (d + 1)
  let eΦ := intTopRelHomologyEquivOfPairHomeomorph Φ hΦ_A (d + 1)
  let zM : IntTopRelHomology (ModelCyl d) (modelCylA d) (d + 1) := eΦ.symm (eExc1.symm zx)
  have hA_pt : Set.MapsTo (ContinuousMap.id W) A ({pInt.1}ᶜ : Set W) := fun w hw hEq => by
    have hwEq : w = pInt.1 := Set.mem_singleton_iff.mp hEq
    rw [hwEq] at hw
    rcases hw with hN | hB
    · have := (hψ_N _).mp hN; norm_num at this
    · exact hB ⟨(x, ⟨3 / 8, by norm_num, by norm_num⟩), ⟨⟨e x, Metric.mem_closedBall_self (by linarith), e.left_inv hx⟩, by show (3 / 8 : ℝ) ≤ 1 / 2; norm_num⟩, rfl⟩
  have hTopMatch : intTopRelHomologyMap (ContinuousMap.id (ModelCyl d)) (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) zM =
      (collarLocalTopEquiv C e hx hr hr_sub).symm (O_int.localGen pInt) := by
    apply (collarLocalTopEquiv C e hx hr hr_sub).injective; rw [LinearEquiv.apply_symm_apply]
    have hExcInt : (bdyᶜ : Set W)ᶜ ⊆ interior ({pInt.1}ᶜ : Set W) := by
      rw [compl_compl, isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact pInt.2 (Set.mem_singleton_iff.mp hEq ▸ hw)
    have hsubInt : (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set W) : Set intW) = ({pInt}ᶜ : Set intW) := by ext u; exact not_congr Subtype.ext_iff.symm
    let eIntW := (intTopRelHomologyEquivOfEq hsubInt.symm (d + 1)).trans (intTopRelHomology_excision_open C.isOpen_bdyCompl hExcInt (d + 1))
    apply eIntW.injective
    have hBdyPt : Set.MapsTo (ContinuousMap.id W) bdy ({pInt.1}ᶜ : Set W) := fun _ hw => hA_pt (hBdyA hw)
    have hLHS : eIntW (collarLocalTopEquiv C e hx hr hr_sub
        (intTopRelHomologyMap (ContinuousMap.id (ModelCyl d)) (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) zM)) =
        intTopRelHomologyMap (ContinuousMap.id W) hBdyPt (d + 1) μW := by
      have hsimp : eIntW (collarLocalTopEquiv C e hx hr hr_sub
          (intTopRelHomologyMap (ContinuousMap.id (ModelCyl d)) (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) zM)) =
          intTopRelHomologyMap (ContinuousMap.id W) hA_pt (d + 1) (eExc1 (eΦ zM)) := by
        dsimp only [eIntW, collarLocalTopEquiv, LinearEquiv.trans_apply]
        rw [intTopRelHomologyEquivOfEq_symm_self, LinearEquiv.apply_symm_apply]
        let fW : C(ModelCyl d, W) := ⟨fun v => (Φ v).1, continuous_subtype_val.comp Φ.continuous⟩
        have hfA : Set.MapsTo fW (modelCylA d) A := fun v hv => (hΦ_A v).mp hv
        have hfPt : Set.MapsTo fW (modelCylA d) ({pInt.1}ᶜ : Set W) := fun v hv => hA_pt ((hΦ_A v).mp hv)
        have hΦPt : Set.MapsTo (⟨Φ, Φ.continuous⟩ : C(ModelCyl d, ↥Ex)) (modelCylA d) (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set W)) :=
          fun v hv => hA_pt ((hΦ_A v).mp hv)
        have hΦPt0 : Set.MapsTo (⟨Φ, Φ.continuous⟩ : C(ModelCyl d, ↥Ex)) ({modelCylPt d}ᶜ : Set (ModelCyl d))
            (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set W)) := fun v hv hEq => hv (Set.mem_singleton_iff.mpr
          (Φ.injective (Subtype.ext ((Set.mem_singleton_iff.mp hEq).trans (by
            change pInt.1 = (boundaryIndexedCollar C (e.symm (e x + r • (0 : EuclideanSpace ℝ (Fin d))), ⟨3 / 8, by norm_num, by norm_num⟩) : W)
            rw [smul_zero, add_zero, e.left_inv hx]; rfl)))))
        have h1 : intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) (d + 1)
            (intTopRelHomologyMap ⟨Φ, Φ.continuous⟩ hΦPt0 (d + 1)
              (intTopRelHomologyMap (ContinuousMap.id (ModelCyl d)) (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) zM)) =
            intTopRelHomologyMap fW hfPt (d + 1) zM := by
          rw [intTopRelHomologyMap_comp_apply (f := ContinuousMap.id (ModelCyl d)) (g := ⟨Φ, Φ.continuous⟩)
              (h := ⟨Φ, Φ.continuous⟩) (hf := fun _ hp => modelCylA_subset_ptCompl d hp) (hg := hΦPt0) (hh := hΦPt) (fun _ => rfl),
            intTopRelHomologyMap_comp_apply (f := ⟨Φ, Φ.continuous⟩) (g := ⟨Subtype.val, continuous_subtype_val⟩)
              (h := fW) (hf := hΦPt) (hg := fun _ h => h) (hh := hfPt) (fun _ => rfl)]
        have h2 : intTopRelHomologyMap (ContinuousMap.id W) hA_pt (d + 1)
            (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) (d + 1)
              (intTopRelHomologyMap ⟨Φ, Φ.continuous⟩ (fun v hv => (hΦ_A v).mp hv) (d + 1) zM)) =
            intTopRelHomologyMap fW hfPt (d + 1) zM := by
          rw [intTopRelHomologyMap_comp_apply (f := ⟨Φ, Φ.continuous⟩) (g := ⟨Subtype.val, continuous_subtype_val⟩)
              (h := fW) (hf := fun v hv => (hΦ_A v).mp hv) (hg := fun _ h => h) (hh := hfA) (fun _ => rfl),
            intTopRelHomologyMap_comp_apply (f := fW) (g := ContinuousMap.id W)
              (h := fW) (hf := hfA) (hg := hA_pt) (hh := hfPt) (fun _ => rfl)]
        exact h1.trans h2.symm
      rw [hsimp, eΦ.apply_symm_apply, eExc1.apply_symm_apply]
      exact intTopRelHomologyMap_comp_apply (h := ContinuousMap.id W) (hh := hBdyPt) (fun _ => rfl) (d + 1) μW
    rw [hLHS]
    have hBdyN : Set.MapsTo (ContinuousMap.id W) bdy N := fun _ hw => bdy_subset_collarNbhd C hqpos hw
    have hN_pt : Set.MapsTo (ContinuousMap.id W) N ({pInt.1}ᶜ : Set W) := fun _ hN => hA_pt (Or.inl hN)
    have hμN : intTopRelHomologyMap (ContinuousMap.id W) hBdyN (d + 1) μW =
        intCollarExcisionHomologyEquiv C hqpos (d + 1) (intCollarUnivHomologyEquiv C hqpos (d + 1)
          ((intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C hqpos))) := by
      dsimp only [μW]; rw [intCollaredFundRel_eq_of_eps C O_int hqpos hq1]
      exact (intCollarRetractHomologyEquiv C hqpos hq1 (d + 1)).apply_symm_apply _
    rw [← intTopRelHomologyMap_comp_apply (f := ContinuousMap.id W) (hf := hBdyN) (g := ContinuousMap.id W) (hg := hN_pt) (fun _ => rfl) (d + 1) μW, hμN]
    let μ₀ := (intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C hqpos)
    have hpInt_K : (⟨pInt, Set.mem_univ pInt⟩ : ↥(Set.univ : Set intW)).1 ∈ (collarCompact C hqpos).1 :=
      fun hN => hN_pt hN (Set.mem_singleton pInt.1)
    have hspec := intManifoldLocalFund_spec O_int isOpen_univ (collarCompact C hqpos) ⟨pInt, Set.mem_univ pInt⟩ hpInt_K
    have hExcU : (Set.univ : Set intW)ᶜ ⊆ interior ({pInt}ᶜ : Set intW) := by simp
    have hsubU : (Subtype.val ⁻¹' ({pInt}ᶜ : Set intW) : Set ↥(Set.univ : Set intW)) =
        ({(⟨pInt, Set.mem_univ pInt⟩ : ↥(Set.univ : Set intW))}ᶜ : Set _) :=
      by ext u; exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have hOpenExc : intTopRelHomology_excision_open isOpen_univ hExcU (d + 1)
        (intTopRelHomologyEquivOfEq hsubU.symm (d + 1)
          (@IntManifoldOrientation.localGen (d + 1) _ _ _ (intOpenChartedSpace isOpen_univ)
            (O_int.restrictOpen isOpen_univ) ⟨pInt, Set.mem_univ pInt⟩)) = O_int.localGen pInt :=
      ((intTopRelHomologyEquivOfEq hsubU.symm (d + 1)).trans (intTopRelHomology_excision_open isOpen_univ hExcU (d + 1))).apply_symm_apply _
    have hspec' : intLocalRestrictMap ⟨pInt, Set.mem_univ pInt⟩ hpInt_K (d + 1) μ₀ =
        @IntManifoldOrientation.localGen (d + 1) _ _ _ (intOpenChartedSpace isOpen_univ)
          (O_int.restrictOpen isOpen_univ) ⟨pInt, Set.mem_univ pInt⟩ := hspec
    rw [← hOpenExc, ← hspec']
    let uVal : C(↥(Set.univ : Set intW), intW) := ⟨Subtype.val, continuous_subtype_val⟩
    have huN : Set.MapsTo uVal (uCompl Set.univ (collarCompact C hqpos)) (Subtype.val ⁻¹' N) :=
      fun u hu => (mem_uCompl_collarCompact_iff C hqpos u).mp hu
    have hincN : Set.MapsTo (collarIncl bdy) (Subtype.val ⁻¹' N) N := fun _ h => h
    have haux : ∀ (S₁ : Set intW) (hS₁ : S₁ = ({pInt}ᶜ : Set intW))
        (S₂ : Set ↥(Set.univ : Set intW)) (hS₂ : S₂ = ({(⟨pInt, Set.mem_univ pInt⟩ : ↥(Set.univ : Set intW))}ᶜ : Set _))
        (hM₁ : Set.MapsTo (collarIncl bdy) S₁ ({pInt.1}ᶜ : Set W))
        (hM₂ : Set.MapsTo uVal S₂ ({pInt}ᶜ : Set intW))
        (w : IntTopRelHomology ↥(Set.univ : Set intW) (uCompl Set.univ (collarCompact C hqpos)) (d + 1)),
        intTopRelHomologyMap (ContinuousMap.id W) hN_pt (d + 1)
          (intTopRelHomologyMap (collarIncl bdy) hincN (d + 1) (intTopRelHomologyMap uVal huN (d + 1) w)) =
        intTopRelHomologyMap (collarIncl bdy) hM₁ (d + 1) (intTopRelHomologyEquivOfEq hS₁.symm (d + 1)
          (intTopRelHomologyMap uVal hM₂ (d + 1) (intTopRelHomologyEquivOfEq hS₂.symm (d + 1)
            (intLocalRestrictMap (K := Subtype.val ⁻¹' (collarCompact C hqpos).1) ⟨pInt, Set.mem_univ pInt⟩ hpInt_K (d + 1) w)))) := by
      rintro _ rfl _ rfl hM₁ hM₂ w; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
      let gAll : C(↥(Set.univ : Set intW), W) := (collarIncl bdy).comp uVal
      have hgN : Set.MapsTo gAll (uCompl Set.univ (collarCompact C hqpos)) N := fun u hu => huN hu
      have hgAll : Set.MapsTo gAll (uCompl Set.univ (collarCompact C hqpos)) ({pInt.1}ᶜ : Set W) := fun u hu => hN_pt (huN hu)
      have hpK' : (⟨pInt, Set.mem_univ pInt⟩ : ↥(Set.univ : Set intW)) ∈ (Subtype.val ⁻¹' (collarCompact C hqpos).1 : Set _) := hpInt_K
      have huPt : Set.MapsTo uVal (uCompl Set.univ (collarCompact C hqpos)) ({pInt}ᶜ : Set intW) :=
        fun u hu => hM₂ (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hpK') hu)
      have h1 : intTopRelHomologyMap (ContinuousMap.id W) hN_pt (d + 1)
          (intTopRelHomologyMap (collarIncl bdy) hincN (d + 1) (intTopRelHomologyMap uVal huN (d + 1) w)) =
          intTopRelHomologyMap gAll hgAll (d + 1) w := by
        rw [intTopRelHomologyMap_comp_apply (f := uVal) (g := collarIncl bdy) (h := gAll) (hf := huN) (hg := hincN) (hh := hgN) (fun _ => rfl),
          intTopRelHomologyMap_comp_apply (f := gAll) (g := ContinuousMap.id W) (h := gAll) (hf := hgN) (hg := hN_pt) (hh := hgAll) (fun _ => rfl)]
      have h2 : intTopRelHomologyMap (collarIncl bdy) hM₁ (d + 1)
          (intTopRelHomologyMap uVal hM₂ (d + 1) (intLocalRestrictMap (K := Subtype.val ⁻¹' (collarCompact C hqpos).1) ⟨pInt, Set.mem_univ pInt⟩ hpK' (d + 1) w)) =
          intTopRelHomologyMap gAll hgAll (d + 1) w := by
        have h2a : intTopRelHomologyMap uVal hM₂ (d + 1)
            (intLocalRestrictMap (K := Subtype.val ⁻¹' (collarCompact C hqpos).1) ⟨pInt, Set.mem_univ pInt⟩ hpK' (d + 1) w) =
            intTopRelHomologyMap uVal huPt (d + 1) w :=
          intTopRelHomologyMap_comp_apply (f := ContinuousMap.id _) (g := uVal) (h := uVal)
            (hf := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hpK')) (hg := hM₂) (hh := huPt) (fun _ => rfl) (d + 1) w
        exact (congrArg (intTopRelHomologyMap (collarIncl bdy) hM₁ (d + 1)) h2a).trans
          (intTopRelHomologyMap_comp_apply (f := uVal) (g := collarIncl bdy) (h := gAll) (hf := huPt) (hg := hM₁) (hh := hgAll) (fun _ => rfl) (d + 1) w)
      exact h1.trans h2.symm
    have hL_uVal : intTopRelHomologyMap (ContinuousMap.id W) hN_pt (d + 1)
        (intCollarExcisionHomologyEquiv C hqpos (d + 1) (intCollarUnivHomologyEquiv C hqpos (d + 1) μ₀)) =
        intTopRelHomologyMap (ContinuousMap.id W) hN_pt (d + 1)
          (intTopRelHomologyMap (collarIncl bdy) hincN (d + 1) (intTopRelHomologyMap uVal huN (d + 1) μ₀)) := rfl
    exact hL_uVal.trans (haux _ hsubInt _ hsubU (fun _ h => h) (fun _ h => h) μ₀)
  apply (intChartLocalHomologyEquiv e hx d).injective; rw [LinearEquiv.apply_symm_apply, ← hTopMatch]
  let ballD := ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let bdyOut : Set ballD := modelCylBallOut d
  let iBdyA := modelCylBotIncl d
  let Ux : Set ↥bdy := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hUx : IsOpen Ux := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hExcUx : Uxᶜ ⊆ interior (Dxᶜ : Set ↥bdy) := by
    rw [hDx_comp.isClosed.isOpen_compl.interior_eq]; intro y hy ⟨z, hz, hyz⟩
    exact hy ⟨hyz ▸ e.map_target (hDx_sub hz), show e y ∈ Metric.ball (e x) r by
      rw [← hyz, e.right_inv (hDx_sub hz)]; exact Metric.closedBall_subset_ball (half_lt_self hr) hz⟩
  have hball : ∀ v : EuclideanSpace ℝ (Fin d), v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
      e x + r • v ∈ Metric.ball (e x) r := fun v hv => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hv' : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    nlinarith
  let ψBdy : ballD ≃ₜ ↥Ux := chartBallHomeo e hr hr_sub
  have hψBdy_out : ∀ v : ballD, v ∈ bdyOut ↔ ψBdy v ∈ (Subtype.val ⁻¹' (Dxᶜ : Set ↥bdy) : Set ↥Ux) := fun v =>
    not_congr ⟨fun hv => ⟨e x + r • v.1, by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        have hv' : ‖v.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
        nlinarith, rfl⟩,
      fun ⟨z, hz, hzEq⟩ => by
        have hzE : z = e x + r • v.1 := by
          have := congrArg e hzEq; rw [e.right_inv (hDx_sub hz)] at this
          change z = e (e.symm (e x + r • v.1)) at this; rwa [e.right_inv (hr_sub (hball v.1 v.2))] at this
        rw [Metric.mem_closedBall, dist_zero_right]
        have hzn : ‖r • v.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, hzE] using hz
        rw [norm_smul, Real.norm_of_nonneg hr.le] at hzn; nlinarith⟩
  let eBdyBall : IntTopRelHomology ballD bdyOut d ≃ₗ[ℤ] IntTopRelHomology ↥bdy (Dxᶜ : Set ↥bdy) d :=
    (intTopRelHomologyEquivOfPairHomeomorph ψBdy hψBdy_out d).trans (intTopRelHomology_excision_open hUx hExcUx d)
  let bdyClass : IntTopRelHomology ballD bdyOut d :=
    eBdyBall.symm (intHomQuot (topSSet ↥bdy) (subspaceSubcomplex ↥bdy (Dxᶜ : Set ↥bdy)) d (intCollaredBoundaryFundClass C O_int))
  have hBotMatch : intTopRelHomologyMap iBdyA (A := bdyOut) (B := Subtype.val ⁻¹' modelCylB d) (fun _ hv h => hv h.1) d bdyClass =
      (intHomQuot (topSSet ↥(modelCylA d)) (subspaceSubcomplex ↥(modelCylA d) (Subtype.val ⁻¹' modelCylB d)) d)
        (intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d
          (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d zM)) := by
    let UA : Set ↥A := Subtype.val ⁻¹' Ex
    have hUA_open : IsOpen UA := (isOpen_collarLocalOpen C e r).preimage continuous_subtype_val
    have hUAC_Bout : UAᶜ ⊆ interior (Subtype.val ⁻¹' Bout : Set ↥A) := by
      rw [(hBout_open.preimage continuous_subtype_val).interior_eq]; intro a ha; exact hExC_Bout ha
    let eExcA := intTopRelHomology_excision_open hUA_open hUAC_Bout d
    let φAm : ↥(modelCylA d) ≃ₜ ↥UA :=
      { toFun := fun p => ⟨⟨(Φ p.1).1, (hΦ_A p.1).mp p.2⟩, (Φ p.1).2⟩
        invFun := fun q => ⟨Φ.symm ⟨q.1.1, q.2⟩, (hΦ_A _).mpr (by simp [q.1.2])⟩
        left_inv := fun p => Subtype.ext (by simp)
        right_inv := fun q => Subtype.ext (Subtype.ext (by simp))
        continuous_toFun := ((continuous_subtype_val.comp (Φ.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
        continuous_invFun := (Φ.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
    have hφAm_B : ∀ p : ↥(modelCylA d), p ∈ (Subtype.val ⁻¹' modelCylB d : Set _) ↔
        φAm p ∈ (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bout : Set ↥A) : Set ↥UA) := fun p => hΦ_B p.1
    let eAmA := (intTopRelHomologyEquivOfPairHomeomorph φAm hφAm_B d).trans eExcA
    apply eAmA.injective
    let jBdyA : C(↥bdy, ↥A) := ⟨fun y => ⟨y.1, hBdyA y.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hjBdyA : Set.MapsTo jBdyA (Dxᶜ : Set ↥bdy) (Subtype.val ⁻¹' Bout) := fun y hy ⟨p, ⟨hpD, _⟩, hpEq⟩ => by
      have hp0 : p.2.1 = 0 := (boundaryIndexedCollar_mem_bdy_iff C p).mp (by
        have hEqW : (ψ p : W) = y.1 := hpEq; rw [hEqW]; exact y.2)
      have hpEq' : p = (p.1, ⟨0, le_rfl, zero_lt_one⟩) := Prod.ext rfl (Subtype.ext hp0)
      have hyEq : p.1 = y := Subtype.ext (by rw [← boundaryIndexedCollar_zero C p.1, ← hpEq']; exact hpEq)
      exact hy (hyEq ▸ hpD)
    have hL : eAmA (intTopRelHomologyMap iBdyA (A := bdyOut) (B := Subtype.val ⁻¹' modelCylB d) (fun _ hv h => hv h.1) d bdyClass) =
        intTopRelHomologyMap jBdyA hjBdyA d (intHomQuot (topSSet ↥bdy) (subspaceSubcomplex ↥bdy (Dxᶜ : Set ↥bdy)) d
          (intCollaredBoundaryFundClass C O_int)) := by
      have hcomm : ∀ v : IntTopRelHomology ballD bdyOut d,
          eAmA (intTopRelHomologyMap iBdyA (A := bdyOut) (B := Subtype.val ⁻¹' modelCylB d) (fun _ hv h => hv h.1) d v) =
          intTopRelHomologyMap jBdyA hjBdyA d (eBdyBall v) := fun v => by
        let iUx : C(↥Ux, ↥bdy) := ⟨Subtype.val, continuous_subtype_val⟩
        let fBdy : C(ballD, ↥bdy) := iUx.comp ⟨ψBdy, ψBdy.continuous⟩
        let g : C(ballD, ↥A) := jBdyA.comp fBdy
        have hg : Set.MapsTo g bdyOut (Subtype.val ⁻¹' Bout) := fun _ hv => hjBdyA ((hψBdy_out _).mp hv)
        let fAm : C(ballD, ↥UA) := (⟨φAm, φAm.continuous⟩ : C(↥(modelCylA d), ↥UA)).comp iBdyA
        have hgi : Set.MapsTo fAm bdyOut (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bout : Set ↥A)) :=
          fun u hu => (hφAm_B _).mp (fun h => hu h.1)
        have hgB : Set.MapsTo fBdy bdyOut (Dxᶜ : Set ↥bdy) := fun u hu => (hψBdy_out u).mp hu
        have h1 : eAmA (intTopRelHomologyMap iBdyA (A := bdyOut) (B := Subtype.val ⁻¹' modelCylB d) (fun _ hv h => hv h.1) d v) =
            intTopRelHomologyMap g hg d v := by
          have h1a : intTopRelHomologyMap (⟨φAm, φAm.continuous⟩ : C(↥(modelCylA d), ↥UA))
              (fun p hp => (hφAm_B p).mp hp) d
              (intTopRelHomologyMap iBdyA (modelCylBotIncl_mapsTo d) d v) =
              intTopRelHomologyMap fAm hgi d v :=
            intTopRelHomologyMap_comp_apply (f := iBdyA) (g := ⟨φAm, φAm.continuous⟩) (h := fAm)
              (hf := modelCylBotIncl_mapsTo d) (hg := fun p hp => (hφAm_B p).mp hp) (hh := hgi) (fun _ => rfl) d v
          exact (congrArg (intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥UA, ↥A))
              (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' Bout : Set ↥A)) (B := Subtype.val ⁻¹' Bout) (fun _ h => h) d) h1a).trans
            (intTopRelHomologyMap_comp_apply (f := fAm) (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := g)
              (hf := hgi) (hg := fun _ h => h) (hh := hg)
              (fun u => Subtype.ext (boundaryIndexedCollar_zero C (ψBdy u).1)) d v)
        have h2 : intTopRelHomologyMap jBdyA hjBdyA d (eBdyBall v) = intTopRelHomologyMap g hg d v := by
          have h2a : intTopRelHomologyMap iUx (A := Subtype.val ⁻¹' (Dxᶜ : Set ↥bdy)) (B := Dxᶜ) (fun _ h => h) d
              (intTopRelHomologyMap (⟨ψBdy, ψBdy.continuous⟩ : C(ballD, ↥Ux)) (fun u hu => (hψBdy_out u).mp hu) d v) =
              intTopRelHomologyMap fBdy hgB d v :=
            intTopRelHomologyMap_comp_apply (f := ⟨ψBdy, ψBdy.continuous⟩) (g := iUx) (h := fBdy)
              (hf := fun u hu => (hψBdy_out u).mp hu) (hg := fun _ h => h) (hh := hgB) (fun _ => rfl) d v
          exact (congrArg (intTopRelHomologyMap jBdyA hjBdyA d) h2a).trans
            (intTopRelHomologyMap_comp_apply (f := fBdy) (g := jBdyA) (h := g)
              (hf := hgB) (hg := hjBdyA) (hh := hg) (fun _ => rfl) d v)
        exact h1.trans h2.symm
      rw [hcomm, eBdyBall.apply_symm_apply]
    have hR : eAmA ((intHomQuot (topSSet ↥(modelCylA d)) (subspaceSubcomplex ↥(modelCylA d) (Subtype.val ⁻¹' modelCylB d)) d)
        (intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d
          (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d zM))) =
        intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A (Subtype.val ⁻¹' Bout)) d
          (intHomologyMap (intSubspaceSSetIso W A).hom d (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W A) d zx)) := by
      let fW : C(ModelCyl d, W) := ⟨fun v => (Φ v).1, continuous_subtype_val.comp Φ.continuous⟩
      have hfA : Set.MapsTo fW (modelCylA d) A := fun v hv => (hΦ_A v).mp hv
      have hzx : zx = intTopRelHomologyMap fW hfA (d + 1) zM := by
        rw [← (by rw [eΦ.apply_symm_apply, eExc1.apply_symm_apply] : eExc1 (eΦ zM) = zx)]
        exact intTopRelHomologyMap_comp_apply (hf := fun v hv => (hΦ_A v).mp hv) (hg := fun _ h => h)
          (h := fW) (hh := hfA) (fun _ => rfl) (d + 1) zM
      rw [hzx]
      have hnat := intHomBoundaryConnect_natural (topSSetMap fW) (A₁ := subspaceSubcomplex (ModelCyl d) (modelCylA d))
        (A₂ := subspaceSubcomplex W A) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hfA (hσ ⟨t, rfl⟩)) d zM
      let iUA : C(↥UA, ↥A) := ⟨Subtype.val, continuous_subtype_val⟩
      let gAmA : C(↥(modelCylA d), ↥A) := iUA.comp ⟨φAm, φAm.continuous⟩
      have hnat' : intHomologyMap (intSubspaceSSetIso W A).hom d (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W A) d (intTopRelHomologyMap fW hfA (d + 1) zM)) =
          intTopHomologyMap gAmA d (intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d
              (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d zM)) := by
        have hrelEq : intTopRelHomologyMap fW hfA (d + 1) zM = intRelHomologyMap (topSSetMap fW)
            (A₁ := subspaceSubcomplex (ModelCyl d) (modelCylA d)) (A₂ := subspaceSubcomplex W A)
            (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hfA (hσ ⟨t, rfl⟩)) (d + 1) zM := rfl
        rw [hrelEq, ← hnat]; exact intHomologyMap_comp_eq _ _ _ _ (by ext m σ; rfl) d _
      rw [hnat']
      generalize intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d
        (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d zM) = w
      exact Quotient.inductionOn' w fun c => congrArg (intRelHomologyMk _ _ d) (Subtype.ext (by
        change intChainMap _ d (intChainMap _ d c.1) = intChainMap _ d c.1
        exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
          fun _ _ => by simp only [intChainMap_single]; rfl))
    rw [hL, hR]
    have hbdNat := intHomBoundaryConnect_natural (topSSetMap (ContinuousMap.id W)) (A₁ := subspaceSubcomplex W bdy)
      (A₂ := subspaceSubcomplex W A) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hBdyA (hσ ⟨t, rfl⟩)) d μW
    have hbdNat' : intHomologyMap (intSubspaceSSetIso W A).hom d (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W A) d zx) =
        intTopHomologyMap jBdyA d (intCollaredBoundaryFundClass C O_int) := by
      have hzx_eq : zx = intRelHomologyMap (topSSetMap (ContinuousMap.id W))
          (A₁ := subspaceSubcomplex W bdy) (A₂ := subspaceSubcomplex W A)
          (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hBdyA (hσ ⟨t, rfl⟩)) (d + 1) μW := rfl
      rw [hzx_eq, ← hbdNat]; exact intHomologyMap_comp_eq _ _ _ _ (by ext m σ; rfl) d _
    rw [hbdNat']; exact Quotient.inductionOn' (intCollaredBoundaryFundClass C O_int) fun _ => rfl
  rw [modelCylBoundaryEquiv_spec d zM bdyClass hBotMatch]
  let scC : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) := ⟨fun v => r⁻¹ • v, continuous_const_smul r⁻¹⟩
  have hscM : Set.MapsTo scC (puncturedEuclid d) (puncturedEuclid d) :=
    fun _ hv h0 => hv (Set.mem_singleton_iff.mpr ((smul_eq_zero.mp (Set.mem_singleton_iff.mp h0)).resolve_left (inv_pos.mpr hr).ne'))
  have hscale := congrArg (fun f : IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d →ₗ[ℤ] _ =>
    f (intChartLocalHomologyEquiv e hx d (intLocalHomologyMap ↥bdy x d (intCollaredBoundaryFundClass C O_int))))
    (pos_smul_intEuclidLocalHomology (d := d) (inv_pos.mpr hr) hscM d)
  rw [LinearMap.id_apply] at hscale; rw [← hscale]; symm
  have hsubE : Set.MapsTo (⟨fun y : ↥Ux => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥Ux, ↥e.source))
      (Subtype.val ⁻¹' (Dxᶜ : Set ↥bdy)) (Subtype.val ⁻¹' ({x}ᶜ : Set ↥bdy)) :=
    fun y hy hEq => hy ⟨e x, Metric.mem_closedBall_self (by linarith), by rw [e.left_inv hx]; exact (Set.mem_singleton_iff.mp hEq).symm⟩
  have hDxX : Set.MapsTo (ContinuousMap.id ↥bdy) (Dxᶜ : Set ↥bdy) ({x}ᶜ : Set ↥bdy) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ⟨e x, Metric.mem_closedBall_self (by linarith), e.left_inv hx⟩)
  have hchart_bdy : ∀ w : IntTopRelHomology ballD bdyOut d,
      intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(ballD, EuclideanSpace ℝ (Fin d)))
        (A := bdyOut) (B := puncturedEuclid d)
        (fun v hv h0 => hv (by have h0' : v.1 = 0 := Set.mem_singleton_iff.mp h0; rw [h0']; exact Metric.mem_closedBall_self (by norm_num))) d w =
      intTopRelHomologyMap scC hscM d (intChartLocalHomologyEquiv e hx d (intTopRelHomologyMap (ContinuousMap.id ↥bdy) hDxX d (eBdyBall w))) := fun w => by
    let iUx : C(↥Ux, ↥bdy) := ⟨Subtype.val, continuous_subtype_val⟩
    let iSrc : C(↥e.source, ↥bdy) := ⟨Subtype.val, continuous_subtype_val⟩
    let iUxSrc : C(↥Ux, ↥e.source) := ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    have hValUx : Set.MapsTo iUx (Subtype.val ⁻¹' (Dxᶜ : Set ↥bdy)) ({x}ᶜ : Set ↥bdy) := fun _ hy => hsubE hy
    let wUx := intTopRelHomologyEquivOfPairHomeomorph ψBdy hψBdy_out d w
    have heq_src : intTopRelHomologyMap (ContinuousMap.id ↥bdy) hDxX d (eBdyBall w) =
        intTopRelHomologyMap iSrc (A := Subtype.val ⁻¹' ({x}ᶜ : Set ↥bdy)) (B := ({x}ᶜ : Set ↥bdy)) (fun _ h => h) d
          (intTopRelHomologyMap iUxSrc hsubE d wUx) :=
      (intTopRelHomologyMap_comp_apply (f := iUx) (g := ContinuousMap.id ↥bdy) (h := iUx)
        (hf := fun _ h => h) (hg := hDxX) (hh := hValUx) (fun _ => rfl) d wUx).trans
      (intTopRelHomologyMap_comp_apply (f := iUxSrc) (g := iSrc) (h := iUx)
        (hf := hsubE) (hg := fun _ h => h) (hh := hValUx) (fun _ => rfl) d wUx).symm
    rw [heq_src, intChartLocalHomologyEquiv_excision]
    let f1 : C(ballD, ↥e.source) := iUxSrc.comp ⟨ψBdy, ψBdy.continuous⟩
    have hf1 : Set.MapsTo f1 bdyOut (Subtype.val ⁻¹' ({x}ᶜ : Set ↥bdy)) := fun u hu => hsubE ((hψBdy_out u).mp hu)
    let f2 : C(ballD, EuclideanSpace ℝ (Fin d)) := ⟨fun v => e (f1 v).1 - e x,
      ((e.continuousOn.comp_continuous (continuous_subtype_val.comp f1.continuous) fun v => (f1 v).2).sub continuous_const)⟩
    have hf2 : Set.MapsTo f2 bdyOut (puncturedEuclid d) := fun v hv h0 =>
      hf1 hv (Set.mem_singleton_iff.mpr (e.injOn (f1 v).2 hx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))
    have hcomp1 : intTopRelHomologyMap iUxSrc hsubE d wUx = intTopRelHomologyMap f1 hf1 d w :=
      intTopRelHomologyMap_comp_apply (f := ⟨ψBdy, ψBdy.continuous⟩) (g := iUxSrc) (h := f1)
        (hf := fun u hu => (hψBdy_out u).mp hu) (hg := hsubE) (hh := hf1) (fun _ => rfl) d w
    have hcomp2 : intTopRelHomologyMap
        (⟨fun u : ↥e.source => e u.1 - e x, (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩ : C(↥e.source, EuclideanSpace ℝ (Fin d)))
        (A := Subtype.val ⁻¹' ({x}ᶜ : Set ↥bdy)) (B := puncturedEuclid d)
        (fun u hu h0 => hu (Set.mem_singleton_iff.mpr (e.injOn u.2 hx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))) d
        (intTopRelHomologyMap iUxSrc hsubE d wUx) = intTopRelHomologyMap f2 hf2 d w := by
      rw [hcomp1]; exact intTopRelHomologyMap_comp_apply (h := f2) (hh := hf2) (fun _ => rfl) d w
    symm; rw [hcomp2]
    exact intTopRelHomologyMap_comp_apply (f := f2) (g := scC)
      (h := ⟨Subtype.val, continuous_subtype_val⟩) (hf := hf2) (hg := hscM)
      (hh := fun v hv h0 => hv (by have h0' : v.1 = 0 := Set.mem_singleton_iff.mp h0; rw [h0']; exact Metric.mem_closedBall_self (by norm_num)))
      (fun v => by
        change r⁻¹ • (e (e.symm (e x + r • v.1)) - e x) = v.1
        rw [e.right_inv (hr_sub (hball v.1 v.2)), add_sub_cancel_left, inv_smul_smul₀ hr.ne']) d w
  rw [hchart_bdy bdyClass, eBdyBall.apply_symm_apply]
  congr 2
  refine Quotient.inductionOn' (intCollaredBoundaryFundClass C O_int) fun c => congrArg (intRelHomologyMk _ _ d) (Subtype.ext ?_)
  change intChainMap (topSSetMap (ContinuousMap.id ↥bdy)) d c.1 = c.1
  rw [show topSSetMap (ContinuousMap.id ↥bdy) = 𝟙 _ from TopCat.toSSet.map_id _, intChainMap_id]

/-- Induced integral boundary orientation on `∂W` from an interior orientation `O_int` on `∂Wᶜ`. -/
def intCollaredBoundaryOrientation
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) :
    IntManifoldOrientation d ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) where
  localGen x := intLocalHomologyMap ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) x d (intCollaredBoundaryFundClass C O_int)
  generates x := by
    let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x; have hx : x ∈ e.source := mem_chart_source _ x
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    rw [intCollaredBoundaryFundClass_localGen_eq C O_int e hx hr hr_sub]
    let eTot := (collarLocalTopEquiv C e hx hr hr_sub).symm.trans
      ((modelCylBoundaryEquiv d).trans (intChartLocalHomologyEquiv e hx d).symm)
    have hfac : (LinearMap.toSpanSingleton ℤ _ (eTot (O_int.localGen (collarInteriorPt C x))) : ℤ → _) =
        eTot ∘ LinearMap.toSpanSingleton ℤ _ (O_int.localGen (collarInteriorPt C x)) :=
      funext fun c => by change c • eTot _ = eTot (c • _); rw [map_zsmul]
    change Function.Bijective (LinearMap.toSpanSingleton ℤ _ (eTot (O_int.localGen (collarInteriorPt C x))))
    rw [hfac]; exact eTot.bijective.comp (O_int.generates (collarInteriorPt C x))
  local_compat x := by
    let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x,
      intTopRelHomologyEquivOfEq (by simp : (∅ : Set ↥bdy) = (Set.univ : Set ↥bdy)ᶜ) d
        ((intTopRelHomologyEmptyEquiv ↥bdy d).symm (intCollaredBoundaryFundClass C O_int)),
      fun y _ => ?_⟩
    have haux : ∀ (S : Set ↥bdy) (hS : (∅ : Set ↥bdy) = S)
        (hSub : Set.MapsTo (ContinuousMap.id ↥bdy) S ({y}ᶜ : Set ↥bdy)),
        intTopRelHomologyMap (ContinuousMap.id ↥bdy) hSub d
          (intTopRelHomologyEquivOfEq hS d ((intTopRelHomologyEmptyEquiv ↥bdy d).symm (intCollaredBoundaryFundClass C O_int))) =
          intLocalHomologyMap ↥bdy y d (intCollaredBoundaryFundClass C O_int) := by
      rintro _ rfl hSub; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
      refine Quotient.inductionOn' (intCollaredBoundaryFundClass C O_int) fun c => congrArg (intRelHomologyMk _ _ d) (Subtype.ext ?_)
      change intChainMap (topSSetMap (ContinuousMap.id ↥bdy)) d c.1 = c.1
      rw [show topSSetMap (ContinuousMap.id ↥bdy) = 𝟙 _ from TopCat.toSSet.map_id _, intChainMap_id]
    exact haux _ (by simp) _

/-- **Integral Boundary Fundamental Class Identity (`∂_* [W, ∂W]_ℤ = [∂W]_ℤ`):**
`intCollaredBoundaryFundClass C O_int` equals the canonical integral fundamental class of
`(∂W, intCollaredBoundaryOrientation C O_int)`. -/
theorem intCollaredBoundaryFundClass_eq
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) :
    intCollaredBoundaryFundClass C O_int =
      intManifoldFundamentalClass d ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) (intCollaredBoundaryOrientation C O_int) :=
  intManifoldFundamentalClass_unique fun _ => rfl

end CollaredManifoldBoundary
end CollaredBoundary
end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
