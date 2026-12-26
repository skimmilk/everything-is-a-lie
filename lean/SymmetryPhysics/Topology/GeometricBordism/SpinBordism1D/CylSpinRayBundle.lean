/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedCylinder

/-!
# Spin-Ray Bundle Over the Cylinder `X.M × [0, 1]`

Constructs the fiber bundle `cylSpinRayCore X` over `X.M × [0, 1]` with fiber `S¹` and transition
functions `spinScale (deriv1 (e₁⁻¹ ∘ e₂))`, equips its total space `CylSpinRayTotal X` with
`T2Space`, `CompactSpace`, `ChartedSpace H_UT`, and `IsManifold I_UT ∞`, and defines the covering
projection `CylSpinRay.proj` with its local trivialization formula `CylSpinRay.proj_localTriv`
and antipodal deck involution `CylSpinRay.deck`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

lemma contMDiffOn_diagRayAct {ε : ℝ} (hε : ε ≠ 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × SmoothSphere 1 ↦ diagRayAct p.1 ε p.2) ({c : ℝ | c ≠ 0} ×ˢ univ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let S : Set (ℝ × SmoothSphere 1) := {c : ℝ | c ≠ 0} ×ˢ univ
  let raw : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.1 * q.2.1, ε * q.2.2]
  have hraw : ContDiff ℝ ∞ raw :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_fst.mul (contDiff_fst.comp contDiff_snd)
      · exact contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hin : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
      (fun p : ℝ × SmoothSphere 1 ↦ (p.1, (p.2.1 0 : ℝ), (p.2.1 1 : ℝ))) S := by
    have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : ℝ × SmoothSphere 1 ↦ (p.2 : EuclideanSpace ℝ (Fin 2))) S :=
      ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd).contMDiffOn
    exact contMDiff_fst.contMDiffOn.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp_contMDiffOn hv).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff.comp_contMDiffOn hv))
  have hraw_md : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ raw :=
    contMDiff_iff.mpr ⟨hraw.continuous, fun _ _ ↦ by
      simp [extChartAt, chartAt_self_eq]; change ContDiffOn ℝ ∞ (raw ∘ id) univ; simpa using hraw.contDiffOn⟩
  exact contMDiffOn_normalizeR2.comp (hraw_md.comp_contMDiffOn hin) fun p hp h0 ↦ by
    have h00 : p.1 * p.2.1 0 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    have h01 : ε * p.2.1 1 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    have hu0 : p.2.1 0 = 0 := (mul_eq_zero.mp h00).resolve_left hp.1
    have hu1 : p.2.1 1 = 0 := (mul_eq_zero.mp h01).resolve_left hε
    have hsq := sphere1_sq_sum p.2; rw [hu0, hu1] at hsq; norm_num at hsq

lemma contDiffOn_deriv1 {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun y ↦ deriv1 f y) s := by
  let ev : (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn
    (ev.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen (m := ∞) hs (by simp)))

lemma deriv1_chartTrans_comp {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {e₁ e₂ e₃ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M)
    (he₃ : e₃ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (hx₃ : x ∈ e₃.source) :
    deriv1 (e₂.symm.trans e₃) (e₂ x) * deriv1 (e₁.symm.trans e₂) (e₁ x) =
      deriv1 (e₁.symm.trans e₃) (e₁ x) := by
  have h12 : e₁ x ∈ (e₁.symm.trans e₂).source := ⟨e₁.map_source hx₁, by change e₁.symm (e₁ x) ∈ e₂.source; rw [e₁.left_inv hx₁]; exact hx₂⟩
  have h13 : e₁ x ∈ (e₁.symm.trans e₃).source := ⟨e₁.map_source hx₁, by change e₁.symm (e₁ x) ∈ e₃.source; rw [e₁.left_inv hx₁]; exact hx₃⟩
  have h12val : (e₁.symm.trans e₂) (e₁ x) = e₂ x := by change e₂ (e₁.symm (e₁ x)) = e₂ x; rw [e₁.left_inv hx₁]
  have h23 : (e₁.symm.trans e₂) (e₁ x) ∈ (e₂.symm.trans e₃).source := by
    rw [h12val]; exact ⟨e₂.map_source hx₂, by change e₂.symm (e₂ x) ∈ e₃.source; rw [e₂.left_inv hx₂]; exact hx₃⟩
  have hd12 := hasFDerivAt_of_contMDiffOn_1D (e₁.symm.trans e₂).open_source (deriv1_chartTrans_contMDiff he₁ he₂) h12
  have hd23 := hasFDerivAt_of_contMDiffOn_1D (e₂.symm.trans e₃).open_source (deriv1_chartTrans_contMDiff he₂ he₃) h23
  have hfeq : (e₁.symm.trans e₃) =ᶠ[𝓝 (e₁ x)] ((e₂.symm.trans e₃) ∘ (e₁.symm.trans e₂)) := by
    filter_upwards [((e₁.symm.trans e₂).open_source.inter (e₁.symm.trans e₃).open_source).mem_nhds ⟨h12, h13⟩] with y hy
    have hy2 : e₁.symm y ∈ e₂.source := hy.1.2
    change e₃ (e₁.symm y) = e₃ (e₂.symm (e₂ (e₁.symm y))); rw [e₂.left_inv hy2]
  have hc := (hd23.comp (e₁ x) hd12).congr_of_eventuallyEq hfeq
  have hEq := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
    L (EuclideanSpace.single 0 1) 0) hc.fderiv
  simpa [deriv1, h12val, mul_comm] using hEq.symm

/-- Fiber bundle core of the spin-ray double cover on `X.M × [0, 1]` with transitions `spinScale`. -/
def cylSpinRayCore (X : OrientedSmoothManifold1.{u}) :
    FiberBundleCore (↑X.orientAtlas) (X.M × Icc (0 : ℝ) 1) (SmoothSphere 1) where
  baseSet e := e.1.source ×ˢ univ
  isOpen_baseSet e := e.1.open_source.prod isOpen_univ
  indexAt p := ⟨(X.orientAtlas_cover p.1).choose, (X.orientAtlas_cover p.1).choose_spec.1⟩
  mem_baseSet_at p := ⟨(X.orientAtlas_cover p.1).choose_spec.2, mem_univ _⟩
  coordChange e₁ e₂ p z := spinScale (deriv1 (e₁.1.symm.trans e₂.1) (e₁.1 p.1)) z
  coordChange_self e p hp z := by
    have hEq : (e.1.symm.trans e.1) =ᶠ[𝓝 (e.1 p.1)] id := by
      filter_upwards [e.1.open_target.mem_nhds (e.1.map_source hp.1)] with y hy
      exact e.1.right_inv hy
    have hd : deriv1 (e.1.symm.trans e.1) (e.1 p.1) = 1 := by
      unfold deriv1; rw [hEq.fderiv_eq, fderiv_id]; simp
    rw [hd, spinScale_one]
  continuousOn_coordChange e₁ e₂ := by
    have htr := contMDiffOn_iff_contDiffOn.mp (deriv1_chartTrans_contMDiff
      (X.orientAtlas_subset e₁.2) (X.orientAtlas_subset e₂.2))
    have hfd := contDiffOn_deriv1 (e₁.1.symm.trans e₂.1).open_source htr
    have hd_cont : ContinuousOn (fun p : X.M × Icc (0 : ℝ) 1 ↦ deriv1 (e₁.1.symm.trans e₂.1) (e₁.1 p.1))
        ((e₁.1.source ×ˢ univ) ∩ (e₂.1.source ×ˢ univ)) :=
      hfd.continuousOn.comp ((e₁.1.continuousOn_toFun.comp continuous_fst.continuousOn (fun _ h ↦ h.1.1)))
        fun _ h ↦ ⟨e₁.1.map_source h.1.1, by change e₁.1.symm (e₁.1 _) ∈ e₂.1.source; rw [e₁.1.left_inv h.1.1]; exact h.2.1⟩
    exact contMDiffOn_spinScale.continuousOn.comp
      ((hd_cont.comp continuous_fst.continuousOn (fun _ h ↦ h.1)).prodMk continuous_snd.continuousOn)
      fun _ h ↦ ⟨X.orientAtlas_pos e₁.1 e₁.2 e₂.1 e₂.2 (e₁.1 _) ⟨e₁.1.map_source h.1.1.1,
        by change e₁.1.symm (e₁.1 _) ∈ e₂.1.source; rw [e₁.1.left_inv h.1.1.1]; exact h.1.2.1⟩, mem_univ _⟩
  coordChange_comp e₁ e₂ e₃ p hp z := by
    have h1 : p.1 ∈ e₁.1.source := hp.1.1.1; have h2 : p.1 ∈ e₂.1.source := hp.1.2.1; have h3 : p.1 ∈ e₃.1.source := hp.2.1
    have hp12 := X.orientAtlas_pos e₁.1 e₁.2 e₂.1 e₂.2 (e₁.1 p.1)
      ⟨e₁.1.map_source h1, by change e₁.1.symm (e₁.1 p.1) ∈ e₂.1.source; rw [e₁.1.left_inv h1]; exact h2⟩
    have hp23 := X.orientAtlas_pos e₂.1 e₂.2 e₃.1 e₃.2 (e₂.1 p.1)
      ⟨e₂.1.map_source h2, by change e₂.1.symm (e₂.1 p.1) ∈ e₃.1.source; rw [e₂.1.left_inv h2]; exact h3⟩
    rw [spinScale_mul hp23 hp12,
      deriv1_chartTrans_comp (X.orientAtlas_subset e₁.2) (X.orientAtlas_subset e₂.2) (X.orientAtlas_subset e₃.2) h1 h2 h3]

/-- Total space of the canonical cylinder spin-ray double cover. -/
abbrev CylSpinRayTotal (X : OrientedSmoothManifold1.{u}) : Type u :=
  (cylSpinRayCore X).TotalSpace

namespace CylSpinRay

variable {X : OrientedSmoothManifold1.{u}}

instance instTopologicalSpace : TopologicalSpace (CylSpinRayTotal X) :=
  (cylSpinRayCore X).toTopologicalSpace

instance instT2Space : T2Space (CylSpinRayTotal X) := by
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  by_cases hbase : q₁.proj = q₂.proj
  · let i := (cylSpinRayCore X).indexAt q₁.proj; let triv := (cylSpinRayCore X).localTriv i
    have hq₁ : q₁ ∈ triv.source := (cylSpinRayCore X).mem_baseSet_at q₁.proj
    have hq₂ : q₂ ∈ triv.source := by change q₂.proj ∈ i.1.source ×ˢ univ; rw [← hbase]; exact hq₁
    obtain ⟨U₁, U₂, hU₁o, hU₂o, h1, h2, hdisj⟩ := t2_separation (fun h ↦ hne (triv.injOn hq₁ hq₂ h))
    exact ⟨triv.source ∩ triv ⁻¹' U₁, triv.source ∩ triv ⁻¹' U₂,
      triv.continuousOn_toFun.isOpen_inter_preimage triv.open_source hU₁o,
      triv.continuousOn_toFun.isOpen_inter_preimage triv.open_source hU₂o, ⟨hq₁, h1⟩, ⟨hq₂, h2⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hz1⟩ ⟨_, hz2⟩ ↦ Set.disjoint_left.mp hdisj hz1 hz2⟩
  · obtain ⟨U₁, U₂, hU₁o, hU₂o, h1, h2, hdisj⟩ := t2_separation hbase
    exact ⟨Bundle.TotalSpace.proj ⁻¹' U₁, Bundle.TotalSpace.proj ⁻¹' U₂,
      hU₁o.preimage (cylSpinRayCore X).continuous_proj, hU₂o.preimage (cylSpinRayCore X).continuous_proj,
      h1, h2, hdisj.preimage Bundle.TotalSpace.proj⟩

instance instCompactSpace : CompactSpace (CylSpinRayTotal X) := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]; intro f _
  obtain ⟨p, _, hp⟩ := isCompact_univ.ultrafilter_le_nhds (f.map Bundle.TotalSpace.proj) (by simp)
  let triv := (cylSpinRayCore X).localTriv ((cylSpinRayCore X).indexAt p)
  have hmem : triv.source ∈ (f : Filter _) :=
    hp (((cylSpinRayCore X).isOpen_baseSet _).mem_nhds ((cylSpinRayCore X).mem_baseSet_at p))
  obtain ⟨z, _, hz⟩ := isCompact_univ.ultrafilter_le_nhds (f.map (fun q ↦ (triv q).2)) (by simp)
  refine ⟨triv.toOpenPartialHomeomorph.symm (p, z), mem_univ _, ?_⟩
  have hprod : Filter.map triv (f : Filter _) ≤ 𝓝 (p, z) := by
    rw [nhds_prod_eq, Filter.le_prod]; refine ⟨?_, by rw [Filter.Tendsto, Filter.map_map]; exact hz⟩
    rw [Filter.Tendsto, Filter.map_map]
    have hfst : Filter.map (Prod.fst ∘ triv) (f : Filter _) = Filter.map (cylSpinRayCore X).proj (f : Filter _) :=
      Filter.map_congr (Filter.mem_of_superset hmem fun q hq ↦ triv.proj_toFun q hq)
    rw [hfst]; exact hp
  have hcont : ContinuousAt triv.toOpenPartialHomeomorph.symm (p, z) :=
    triv.continuousOn_invFun.continuousAt (triv.open_target.mem_nhds ⟨(cylSpinRayCore X).mem_baseSet_at p, mem_univ _⟩)
  exact (Filter.map_congr (Filter.mem_of_superset hmem fun q hq ↦ triv.left_inv hq)).symm.trans_le
    ((Filter.map_map (m := triv) (m' := triv.toOpenPartialHomeomorph.symm) (f := (f : Filter _))).symm.trans_le
      ((Filter.map_mono hprod).trans hcont.tendsto))

/-- Model-space homeomorphism rearranging `((ℝ¹ × [0, ∞)) × ℝ¹)` to `H_UT = ((ℝ¹ × ℝ¹) × [0, ∞))`. -/
def rayRearrange :
    Homeomorph (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) (EuclideanSpace ℝ (Fin 1))) H_UT where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)

/-- Product chart on `CylSpinRayTotal X` induced by an oriented chart `e`, an interval chart `fI`, and a sphere chart `fS`. -/
def rayChart (e : ↑X.orientAtlas) (fI : atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
    (fS : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph (CylSpinRayTotal X) H_UT :=
  (((cylSpinRayCore X).localTriv e).toOpenPartialHomeomorph.trans ((e.1.prod fI.1).prod fS)).trans
    rayRearrange.toOpenPartialHomeomorph

instance instChartedSpace : ChartedSpace H_UT (CylSpinRayTotal X) where
  atlas := {φ | ∃ (e : ↑X.orientAtlas) (fI : atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
    (fS : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
    fS ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1) ∧ φ = rayChart e fI fS}
  chartAt q := let z : SmoothSphere 1 := q.2
    rayChart ((cylSpinRayCore X).indexAt q.proj) (achart (EuclideanHalfSpace 1) q.proj.2)
      (chartAt (EuclideanSpace ℝ (Fin 1)) z)
  mem_chart_source q := by
    let z : SmoothSphere 1 := q.2
    refine ⟨⟨(cylSpinRayCore X).mem_baseSet_at q.proj, ⟨⟨((cylSpinRayCore X).mem_baseSet_at q.proj).1,
      mem_chart_source _ q.proj.2⟩, ?_⟩⟩, mem_univ _⟩
    change ((cylSpinRayCore X).coordChange ((cylSpinRayCore X).indexAt q.proj)
      ((cylSpinRayCore X).indexAt q.proj) q.proj z) ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) z).source
    rw [(cylSpinRayCore X).coordChange_self _ _ ((cylSpinRayCore X).mem_baseSet_at q.proj)]
    exact mem_chart_source _ z
  chart_mem_atlas q := let z : SmoothSphere 1 := q.2
    ⟨(cylSpinRayCore X).indexAt q.proj, achart _ q.proj.2, chartAt _ z, chart_mem_atlas _ z, rfl⟩

lemma localTriv_symm_trans (e₁ e₂ : ↑X.orientAtlas) {b : X.M × Icc (0 : ℝ) 1}
    (hb₁ : b ∈ (cylSpinRayCore X).baseSet e₁) (hb₂ : b ∈ (cylSpinRayCore X).baseSet e₂) (z : SmoothSphere 1) :
    ((cylSpinRayCore X).localTriv e₂ (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm (b, z))).2 =
      spinScale (deriv1 (e₁.1.symm.trans e₂.1) (e₁.1 b.1)) z := by
  have h1 : (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm (b, z)) =
      ⟨b, (cylSpinRayCore X).coordChange e₁ ((cylSpinRayCore X).indexAt b) b z⟩ :=
    (cylSpinRayCore X).localTriv_symm_apply e₁ (b, z)
  rw [h1]
  change (cylSpinRayCore X).coordChange ((cylSpinRayCore X).indexAt b) e₂ b
    ((cylSpinRayCore X).coordChange e₁ ((cylSpinRayCore X).indexAt b) b z) = _
  rw [(cylSpinRayCore X).coordChange_comp e₁ ((cylSpinRayCore X).indexAt b) e₂ b
    ⟨⟨hb₁, (cylSpinRayCore X).mem_baseSet_at b⟩, hb₂⟩ z]; rfl

instance instIsManifold : IsManifold I_UT ∞ (CylSpinRayTotal X) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e₁, fI₁, fS₁, hfS₁, rfl⟩ ⟨e₂, fI₂, fS₂, hfS₂, rfl⟩
  let S := I_UT.symm ⁻¹' ((rayChart e₁ fI₁ fS₁).symm.trans (rayChart e₂ fI₂ fS₂)).source ∩ range I_UT
  have hM : ContDiffOn ℝ ∞ (e₁.1.symm.trans e₂.1) (e₁.1.symm.trans e₂.1).source :=
    contMDiffOn_iff_contDiffOn.mp (deriv1_chartTrans_contMDiff (X.orientAtlas_subset e₁.2) (X.orientAtlas_subset e₂.2))
  have hI : ContDiffOn ℝ ∞ ((𝓡∂ 1) ∘ (fI₁.1.symm.trans fI₂.1) ∘ (𝓡∂ 1).symm)
      ((𝓡∂ 1).symm ⁻¹' (fI₁.1.symm.trans fI₂.1).source ∩ range (𝓡∂ 1)) :=
    (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡∂ 1)) fI₁.2 fI₂.2).1
  have hfd := contDiffOn_deriv1 (e₁.1.symm.trans e₂.1).open_source hM
  have hdec : ∀ p ∈ S, ∃ (a b : EuclideanSpace ℝ (Fin 1)) (c : EuclideanHalfSpace 1),
      p = I_UT ((a, b), c) ∧ a ∈ e₁.1.target ∧ c ∈ fI₁.1.target ∧ b ∈ fS₁.target ∧
      e₁.1.symm a ∈ e₂.1.source ∧ fI₁.1.symm c ∈ fI₂.1.source ∧
      spinScale (deriv1 (e₁.1.symm.trans e₂.1) a) (fS₁.symm b) ∈ fS₂.source := by
    rintro _ ⟨⟨hp1, hp2⟩, ⟨⟨⟨a, b⟩, c⟩, rfl⟩⟩
    have hli : I_UT.symm (I_UT ((a, b), c)) = ((a, b), c) := I_UT.left_inv ((a, b), c)
    rw [hli] at hp1 hp2
    have ha : a ∈ e₁.1.target := hp1.2.1.1.1
    have hc : c ∈ fI₁.1.target := hp1.2.1.1.2
    have hb : b ∈ fS₁.target := hp1.2.1.2
    have hb₁ : (e₁.1.symm a, fI₁.1.symm c) ∈ (cylSpinRayCore X).baseSet e₁ := ⟨e₁.1.map_target ha, mem_univ _⟩
    change ((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b) ∈
      (rayChart e₂ fI₂ fS₂).source at hp2
    have hpr : (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b)).proj =
        (e₁.1.symm a, fI₁.1.symm c) := by
      rw [(cylSpinRayCore X).localTriv_symm_apply e₁ ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b)]
    have hb₂ : (e₁.1.symm a, fI₁.1.symm c) ∈ (cylSpinRayCore X).baseSet e₂ := by
      have h : (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b)).proj ∈
          (cylSpinRayCore X).baseSet e₂ := hp2.1.1
      rwa [hpr] at h
    have hc₂ : fI₁.1.symm c ∈ fI₂.1.source := by
      have h : ((((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b)).proj).2 ∈
          fI₂.1.source := hp2.1.2.1.2
      rwa [hpr] at h
    have hs₂ : spinScale (deriv1 (e₁.1.symm.trans e₂.1) a) (fS₁.symm b) ∈ fS₂.source := by
      have h : (((cylSpinRayCore X).localTriv e₂ (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm
          ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b))).2) ∈ fS₂.source := hp2.1.2.2
      rwa [localTriv_symm_trans e₁ e₂ hb₁ hb₂, e₁.1.right_inv ha] at h
    exact ⟨a, b, c, rfl, ha, hc, hb, hb₂.1, hc₂, hs₂⟩
  have hmapsM : MapsTo (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦ p.1.1)
      S (e₁.1.symm.trans e₂.1).source := fun p hp ↦ by
    obtain ⟨a, b, c, rfl, ha, _, _, he₂, _, _⟩ := hdec p hp; exact ⟨ha, he₂⟩
  have hmapsI : MapsTo (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦ p.2)
      S ((𝓡∂ 1).symm ⁻¹' (fI₁.1.symm.trans fI₂.1).source ∩ range (𝓡∂ 1)) := fun p hp ↦ by
    obtain ⟨a, b, c, rfl, _, hc, _, _, hc₂, _⟩ := hdec p hp
    have hci : (𝓡∂ 1).symm ((𝓡∂ 1) c) = c := (𝓡∂ 1).left_inv c
    exact ⟨⟨by change (𝓡∂ 1).symm ((𝓡∂ 1) c) ∈ fI₁.1.target; rw [hci]; exact hc,
      by change fI₁.1.symm ((𝓡∂ 1).symm ((𝓡∂ 1) c)) ∈ fI₂.1.source; rw [hci]; exact hc₂⟩, ⟨c, rfl⟩⟩
  have hS_md : ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)))
      (𝓡 1) ∞ (fun p ↦ spinScale (deriv1 (e₁.1.symm.trans e₂.1) p.1.1) (fS₁.symm p.1.2)) S := by
    have h1 : ContMDiffOn _ 𝓘(ℝ, ℝ) ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
        deriv1 (e₁.1.symm.trans e₂.1) p.1.1) S :=
      contMDiffOn_iff_contDiffOn.mpr (hfd.comp (contDiff_fst.comp contDiff_fst).contDiffOn hmapsM)
    have h2 : ContMDiffOn _ (𝓡 1) ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
        fS₁.symm p.1.2) S :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hfS₁)).comp
        (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn fun p hp ↦ by
          obtain ⟨a, b, c, rfl, _, _, hb, _, _, _⟩ := hdec p hp; exact hb
    exact contMDiffOn_spinScale.comp (h1.prodMk h2) fun p hp ↦
      ⟨X.orientAtlas_pos e₁.1 e₁.2 e₂.1 e₂.2 p.1.1 (hmapsM hp), mem_univ _⟩
  have hS_cd : ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
      fS₂ (spinScale (deriv1 (e₁.1.symm.trans e₂.1) p.1.1) (fS₁.symm p.1.2))) S :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hfS₂)).comp hS_md
      fun p hp ↦ by obtain ⟨a, b, c, rfl, _, _, _, _, _, hs₂⟩ := hdec p hp; exact hs₂)
  refine (((hM.comp (contDiff_fst.comp contDiff_fst).contDiffOn hmapsM).prodMk hS_cd).prodMk
    (hI.comp contDiff_snd.contDiffOn hmapsI)).congr fun p hp ↦ ?_
  obtain ⟨a, b, c, rfl, ha, hc, hb, he₂, hc₂, _⟩ := hdec p hp
  have hli : I_UT.symm (I_UT ((a, b), c)) = ((a, b), c) := I_UT.left_inv ((a, b), c)
  have hb₁ : (e₁.1.symm a, fI₁.1.symm c) ∈ (cylSpinRayCore X).baseSet e₁ := ⟨e₁.1.map_target ha, mem_univ _⟩
  have hb₂ : (e₁.1.symm a, fI₁.1.symm c) ∈ (cylSpinRayCore X).baseSet e₂ := ⟨he₂, mem_univ _⟩
  have htr := localTriv_symm_trans e₁ e₂ hb₁ hb₂ (fS₁.symm b)
  rw [e₁.1.right_inv ha] at htr
  have hpr : ((cylSpinRayCore X).localTriv e₂ (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm
      ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b))).1 = (e₁.1.symm a, fI₁.1.symm c) := by
    rw [(cylSpinRayCore X).localTriv_symm_apply e₁ ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b)]; rfl
  simp only [comp_apply, OpenPartialHomeomorph.trans_apply, hli]
  change I_UT (((e₂.1 (((cylSpinRayCore X).localTriv e₂ (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm
      ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b))).1).1,
    fS₂ (((cylSpinRayCore X).localTriv e₂ (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm
      ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b))).2)),
    fI₂.1 (((cylSpinRayCore X).localTriv e₂ (((cylSpinRayCore X).localTriv e₁).toOpenPartialHomeomorph.symm
      ((e₁.1.symm a, fI₁.1.symm c), fS₁.symm b))).1).2)) = _
  rw [hpr, htr]
  have hci : (𝓡∂ 1).symm ((𝓡∂ 1) c) = c := (𝓡∂ 1).left_inv c
  refine Prod.ext (Prod.ext rfl rfl) ?_
  change (𝓡∂ 1) (fI₂.1 (fI₁.1.symm c)) = (𝓡∂ 1) (fI₂.1 (fI₁.1.symm ((𝓡∂ 1).symm ((𝓡∂ 1) c))))
  rw [hci]

/-- Covering projection `CylSpinRayTotal X → UnitTangentBundle2 (X.M × [0, 1])`. -/
def proj (q : CylSpinRayTotal X) : UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1) :=
  let e₀ := (cylSpinRayCore X).indexAt q.proj
  let cM := chartAt (EuclideanSpace ℝ (Fin 1)) q.proj.1
  ⟨q.proj, diagRayAct (deriv1 (e₀.1.symm.trans cM) (e₀.1 q.proj.1))
    (if (q.proj.2 : ℝ) < 1 then 1 else -1) (sqS1 (q.2 : SmoothSphere 1))⟩

/-- Local trivialization formula for `CylSpinRay.proj` in any chart `e ∈ X.orientAtlas` and `iW = cM × cI`. -/
lemma proj_localTriv (e : ↑X.orientAtlas) (cM : atlas (EuclideanSpace ℝ (Fin 1)) X.M)
    (cI : atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
    (hcI : cI.1 = IccLeftChart (0 : ℝ) 1 ∨ cI.1 = IccRightChart (0 : ℝ) 1)
    (q : CylSpinRayTotal X) (hqM : q.proj.1 ∈ e.1.source ∩ cM.1.source) (hqI : q.proj.2 ∈ cI.1.source) :
    let iW : atlas H2 (X.M × Icc (0 : ℝ) 1) := ⟨cM.1.prod cI.1, mem_image2_of_mem cM.2 cI.2⟩
    let ε : ℝ := open Classical in if cI.1 = IccLeftChart (0 : ℝ) 1 then 1 else -1
    ((unitTangentCore (X.M × Icc (0 : ℝ) 1)).localTriv iW (proj q)).2 =
      diagRayAct (deriv1 (e.1.symm.trans cM.1) (e.1 q.proj.1)) ε
        (sqS1 (((cylSpinRayCore X).localTriv e q).2)) := by
  classical
  intro iW ε
  let x := q.proj.1; let r := q.proj.2
  let e₀ := (cylSpinRayCore X).indexAt q.proj
  let cM₀ := chartAt (EuclideanSpace ℝ (Fin 1)) x
  let cI₀ := chartAt (EuclideanHalfSpace 1) r
  let ε₀ : ℝ := if (r : ℝ) < 1 then 1 else -1
  have hI_trans : ∀ (u : SmoothSphere 1),
      actUnit ((tangentBundleCore J2 (X.M × Icc (0 : ℝ) 1)).coordChange (achart H2 q.proj) iW q.proj) u =
        diagRayAct (deriv1 (cM₀.symm.trans cM.1) (cM₀ x)) (ε * ε₀) u := fun u ↦ by
    have hfd_M := hasFDerivAt_of_contMDiffOn_1D (cM₀.symm.trans cM.1).open_source
      (deriv1_chartTrans_contMDiff (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
        (IsManifold.subset_maximalAtlas cM.2)) ⟨mem_chart_target _ x, by
          change cM₀.symm (cM₀ x) ∈ cM.1.source; rw [cM₀.left_inv (mem_chart_source _ x)]; exact hqM.2⟩
    have hcc : (tangentBundleCore J2 (X.M × Icc (0 : ℝ) 1)).coordChange (achart H2 q.proj) iW q.proj =
        prodMapDiag (deriv1 (cM₀.symm.trans cM.1) (cM₀ x)) (ε * ε₀) := by
      change fderivWithin ℝ (J2 ∘ ((cM₀.prod cI₀).symm.trans (cM.1.prod cI.1)) ∘ J2.symm)
          (range J2) (J2 (cM₀ x, cI₀ r)) = _
      have hrg : J2 (cM₀ x, cI₀ r) ∈ range J2 := mem_range_self _
      have hO : IsOpen {p : E2 | p.2 0 < 1} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd) continuous_const
      by_cases hr : (r : ℝ) < 1
      · have hcI₀ : cI₀ = IccLeftChart (0 : ℝ) 1 := Icc_chartedSpaceChartAt_of_le_top hr
        have hε₀ : ε₀ = 1 := if_pos hr
        rcases hcI with hL | hR
        · have hε : ε = 1 := if_pos hL
          rw [hε, hε₀, mul_one]
          refine fderivWithin_J2_prod_diag hrg hfd_M (hasFDerivAt_smul_fin1 1 _) ?_
          have hlt : (J2 (cM₀ x, cI₀ r)).2 0 < 1 := by
            change (cI₀ r).1 0 < 1; rw [hcI₀]; change r.1 - 0 < 1; linarith
          filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
          obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
          have hp_lt' : p.2 0 < 1 := hp_lt
          refine Prod.ext (congrArg (cM₀.symm.trans cM.1) hp1) ?_
          ext i; rw [Subsingleton.elim i 0]; simp only [hcI₀, hL]
          change min ((J2.symm p).2.1 0 + 0) 1 - 0 = 1 * p.2 0
          rw [hp2, add_zero, min_eq_left hp_lt'.le, sub_zero, one_mul]
        · have hne : cI.1 ≠ IccLeftChart (0 : ℝ) 1 := by
            rw [hR]; intro heq
            have h0 : (⊤ : Icc (0 : ℝ) 1) ∈ (IccRightChart (0 : ℝ) 1).source := by change (0 : ℝ) < 1; norm_num
            rw [heq] at h0; exact lt_irrefl (1 : ℝ) h0
          have hε : ε = -1 := if_neg hne
          rw [hε, hε₀, mul_one]
          refine fderivWithin_J2_prod_diag hrg hfd_M (hasFDerivAt_one_sub_fin1 1 _) ?_
          have hlt : (J2 (cM₀ x, cI₀ r)).2 0 < 1 := by
            change (cI₀ r).1 0 < 1; rw [hcI₀]; change r.1 - 0 < 1; linarith
          filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
          obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
          have hp_lt' : p.2 0 < 1 := hp_lt
          refine Prod.ext (congrArg (cM₀.symm.trans cM.1) hp1) ?_
          ext i; rw [Subsingleton.elim i 0]; simp only [hcI₀, hR]
          change 1 - min ((J2.symm p).2.1 0 + 0) 1 = 1 - 1 * p.2 0
          rw [hp2, add_zero, min_eq_left hp_lt'.le, one_mul]
      · have hrge : (1 : ℝ) ≤ r.1 := le_of_not_gt hr
        have hcI₀ : cI₀ = IccRightChart (0 : ℝ) 1 := Icc_chartedSpaceChartAt_of_top_le hrge
        have hε₀ : ε₀ = -1 := if_neg hr
        have hR : cI.1 = IccRightChart (0 : ℝ) 1 := hcI.resolve_left fun hL ↦ by
          rw [hL] at hqI; exact hr hqI
        have hne : cI.1 ≠ IccLeftChart (0 : ℝ) 1 := by
          rw [hR]; intro heq
          have h0 : (⊤ : Icc (0 : ℝ) 1) ∈ (IccRightChart (0 : ℝ) 1).source := by change (0 : ℝ) < 1; norm_num
          rw [heq] at h0; exact lt_irrefl (1 : ℝ) h0
        have hε : ε = -1 := if_neg hne
        rw [hε, hε₀, show (-1 : ℝ) * -1 = 1 by norm_num]
        refine fderivWithin_J2_prod_diag hrg hfd_M (hasFDerivAt_smul_fin1 1 _) ?_
        have hlt : (J2 (cM₀ x, cI₀ r)).2 0 < 1 := by
          change (cI₀ r).1 0 < 1; rw [hcI₀]; change 1 - r.1 < 1; linarith
        filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
        obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
        have hp_lt' : p.2 0 < 1 := hp_lt
        refine Prod.ext (congrArg (cM₀.symm.trans cM.1) hp1) ?_
        ext i; rw [Subsingleton.elim i 0]; simp only [hcI₀, hR]
        change 1 - max (1 - (J2.symm p).2.1 0) 0 = 1 * p.2 0
        rw [hp2, max_eq_left (by linarith)]; ring
    rw [hcc, actUnit_prodMapDiag]
  let z : SmoothSphere 1 := q.2
  change actUnit ((tangentBundleCore J2 (X.M × Icc (0 : ℝ) 1)).coordChange (achart H2 q.proj) iW q.proj)
    (diagRayAct (deriv1 (e₀.1.symm.trans cM₀) (e₀.1 x)) ε₀ (sqS1 z)) = _
  rw [hI_trans]
  have he₀x : x ∈ e₀.1.source := ((cylSpinRayCore X).mem_baseSet_at q.proj).1
  have hxe : x ∈ e.1.source := hqM.1
  have hxcM : x ∈ cM.1.source := hqM.2
  have hd0 : deriv1 (e₀.1.symm.trans cM₀) (e₀.1 x) ≠ 0 :=
    deriv1_chartTrans_ne_zero (X.orientAtlas_subset e₀.2) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
      ⟨e₀.1.map_source he₀x, by change e₀.1.symm (e₀.1 x) ∈ cM₀.source; rw [e₀.1.left_inv he₀x]; exact mem_chart_source _ x⟩
  have hε₀_ne : ε₀ ≠ 0 := by dsimp [ε₀]; split_ifs <;> norm_num
  rw [diagRayAct_comp hd0 hε₀_ne]
  have hε_sq : ε * ε₀ * ε₀ = ε := by dsimp [ε₀]; split_ifs <;> ring
  rw [hε_sq]
  have hcomp_deriv : deriv1 (cM₀.symm.trans cM.1) (cM₀ x) * deriv1 (e₀.1.symm.trans cM₀) (e₀.1 x) =
      deriv1 (e.1.symm.trans cM.1) (e.1 x) * deriv1 (e₀.1.symm.trans e.1) (e₀.1 x) := by
    rw [deriv1_chartTrans_comp (X.orientAtlas_subset e₀.2) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
        (IsManifold.subset_maximalAtlas cM.2) he₀x (mem_chart_source _ x) hxcM,
      deriv1_chartTrans_comp (X.orientAtlas_subset e₀.2) (X.orientAtlas_subset e.2)
        (IsManifold.subset_maximalAtlas cM.2) he₀x hxe hxcM]
  have hpos_e : 0 < deriv1 (e₀.1.symm.trans e.1) (e₀.1 x) :=
    X.orientAtlas_pos e₀.1 e₀.2 e.1 e.2 (e₀.1 x)
      ⟨e₀.1.map_source he₀x, by change e₀.1.symm (e₀.1 x) ∈ e.1.source; rw [e₀.1.left_inv he₀x]; exact hxe⟩
  rw [hcomp_deriv, show ε = ε * 1 by ring, ← diagRayAct_comp hpos_e.ne' one_ne_zero,
    ← rayScale_eq_diagRayAct, ← sqS1_spinScale hpos_e z, mul_one]
  rfl

/-- Fiberwise antipodal deck involution on `CylSpinRayTotal X`. -/
def deck (q : CylSpinRayTotal X) : CylSpinRayTotal X :=
  let z : SmoothSphere 1 := q.2; ⟨q.proj, (-z : SmoothSphere 1)⟩

end CylSpinRay

end SymmetryPhysics.Topology.GeometricBordism
