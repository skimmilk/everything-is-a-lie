/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaOrientedBridge
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilBoundaryVanishing

/-!
# Smooth Immersion and Normal Determinant on the Compact Slab of a 4D `SO`-Bordism

Equips the compact 5-dimensional bordism slab `B.Slab` of any oriented 4D `ThetaBordism B`
between `s` and `t` with its maximal smooth structure and normal-frame determinant calculus:

1. `SlabMax B`: type synonym for `B.Slab` carrying `maximalAtlas Model5Bdy ∞ B.Slab` with the
   same `chartAt` (hence identical boundary `Model5Bdy.boundary (SlabMax B) = Model5Bdy.boundary B.Slab`).
2. `contMDiff_slab_val`, `slabEmbedE`, `slabEmbedE_smooth`, `slabEmbedE_imm`: smooth immersion of
   `B.Slab` into `ℝ^{5+m}` and collar-chart derivative `fderivWithin_slabEmbedE_collar`.
3. `slabNormalDet`, `slabNormalDet_so_invariant`, `slabNormalDet_chart_change`, `slabDetSign`,
   `exists_slab_const_sign_nhds`: local constant-sign neighborhoods for constructing the oriented
   smooth atlas on `SlabMax B`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality LocalEuclideanHomology IntegralCohomology Tubular PontryaginThom Tangential Theta

section SlabMaxStructure

variable {m N : ℕ} {hN : 4 + m ≤ N} {hN1 : 4 + m + 1 ≤ N}
  {s t : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}}

/-- Type synonym for `B.Slab` carrying the maximal smooth atlas and identical `chartAt`. -/
def SlabMax (B : ThetaBordism hN1 s t) : Type := B.Slab

instance instTopSlabMax (B : ThetaBordism hN1 s t) : TopologicalSpace (SlabMax B) := inferInstanceAs (TopologicalSpace B.Slab)
instance instT2SlabMax (B : ThetaBordism hN1 s t) : T2Space (SlabMax B) := inferInstanceAs (T2Space B.Slab)
instance instCompactSlabMax (B : ThetaBordism hN1 s t) : CompactSpace (SlabMax B) := inferInstanceAs (CompactSpace B.Slab)

instance instChartedSlabMax (B : ThetaBordism hN1 s t) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) (SlabMax B) where
  atlas := maximalAtlas Model5Bdy ∞ B.Slab
  chartAt := ChartedSpace.chartAt (H := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) (M := B.Slab)
  mem_chart_source := ChartedSpace.mem_chart_source (H := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) (M := B.Slab)
  chart_mem_atlas z := IsManifold.subset_maximalAtlas (I := Model5Bdy) (n := ∞) (M := B.Slab)
    (ChartedSpace.chart_mem_atlas (H := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) (M := B.Slab) z)

instance instIsManifoldSlabMax (B : ThetaBordism hN1 s t) : IsManifold Model5Bdy ∞ (SlabMax B) where
  compatible he₁ he₂ := StructureGroupoid.compatible_of_mem_maximalAtlas (M := B.Slab) he₁ he₂

/-- Restriction of a maximal-atlas chart on `B.Slab` to an open subset remains in the maximal atlas. -/
lemma restr_mem_maximalAtlas_slab (B : ThetaBordism hN1 s t)
    {e : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1))}
    (he : e ∈ maximalAtlas Model5Bdy ∞ B.Slab) {U : Set B.Slab} :
    e.restr U ∈ maximalAtlas Model5Bdy ∞ B.Slab := by
  intro e' he'
  have hcomp := StructureGroupoid.compatible_of_mem_maximalAtlas (M := B.Slab) he
    (IsManifold.subset_maximalAtlas (I := Model5Bdy) (n := ∞) (M := B.Slab) he')
  have h1 : (e.restr U).symm.trans e' ∈ contDiffGroupoid ∞ Model5Bdy := by
    have hsub₁ : ((e.restr U).symm.trans e').source ⊆ (e.symm.trans e').source := fun y ⟨hy1, hy2⟩ ↦
      ⟨(e.restr_target U ▸ hy1).1, hy2⟩
    have hsub₂ : ((e.restr U).symm.trans e').target ⊆ (e.symm.trans e').target := fun y ⟨hy1, hy2⟩ ↦
      ⟨hy1, by have h := hy2; change e'.symm y ∈ (e.restr U).source at h; exact (e.restr_source U ▸ h).1⟩
    exact ⟨(hcomp.1.mono fun p hp ↦ ⟨hsub₁ hp.1, hp.2⟩).congr fun _ _ ↦ rfl,
      (hcomp.2.mono fun p hp ↦ ⟨hsub₂ hp.1, hp.2⟩).congr fun _ _ ↦ rfl⟩
  have h2 : e'.symm.trans (e.restr U) ∈ contDiffGroupoid ∞ Model5Bdy := by
    simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm] using
      (contDiffGroupoid ∞ Model5Bdy).symm h1
  exact ⟨h1, h2⟩

private lemma collarSide_val_contMDiffAt (B : ThetaBordism hN1 s t) (S : ThetaBordism.Slab.CollarSide B)
    {z z₀ : B.Slab} {c : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) S.M)
    (hch : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z = S.chart B z₀ c) :
    ContMDiffAt Model5Bdy (𝓡 5) ∞ (Subtype.val : B.Slab → B.U) z := by
  have hz : z ∈ (S.chart B z₀ c).source := hch ▸ mem_chart_source _ z
  let p₀ := (S.chart B z₀ c).extend Model5Bdy z
  have hp₀_rg : p₀ ∈ Set.range Model5Bdy :=
    (S.chart B z₀ c).extend_target_subset_range
      (((S.chart B z₀ c).extend Model5Bdy).map_source (by rwa [(S.chart B z₀ c).extend_source]))
  have hp₀_nonneg : 0 ≤ p₀.2 0 := (mem_halfPosSet_iff _).mp hp₀_rg
  have hlt : p₀.2 0 < B.δ := ((S.chart B z₀ c).map_source hz).2
  have hp1 : p₀.1 ∈ c.target := ((S.chart B z₀ c).map_source hz).1
  have hp2 : S.σ (p₀.2 0) ∈ Set.Ioo S.a S.b := S.σ_mem_Ioo _ hp₀_nonneg hlt
  let g : Space5Bdy → B.U := fun p ↦
    if hp : S.σ (p.2 0) ∈ Set.Ioo S.a S.b then (S.col (c.symm p.1, ⟨S.σ (p.2 0), hp⟩)).1 else z.1
  have hg_p₀ : g p₀ = z.1 := by
    have hval := S.chart_symm_val B (z₁ := z₀) (c₁ := c) hp₀_rg hlt
    have hleft : (S.chart B z₀ c).symm (Model5Bdy.symm p₀) = z :=
      ((S.chart B z₀ c).extend Model5Bdy).left_inv (by rwa [(S.chart B z₀ c).extend_source])
    dsimp only [g]; rw [dif_pos hp2, ← hval, hleft]
  have hIoo_nhds : {p : Space5Bdy | S.σ (p.2 0) ∈ Set.Ioo S.a S.b} ∈ 𝓝 p₀ :=
    (isOpen_Ioo.preimage (S.σ_smooth.continuous.comp
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd))).mem_nhds hp2
  have hg_sm : ContMDiffAt 𝓘(ℝ, Space5Bdy) (𝓡 5) ∞ g p₀ := by
    let φ2 : Space5Bdy → (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ) := fun p ↦
      if h : S.σ (p.2 0) ∈ Set.Ioo S.a S.b then ⟨S.σ (p.2 0), h⟩ else ⟨S.σ (p₀.2 0), hp2⟩
    have hfst : ContMDiffAt 𝓘(ℝ, Space5Bdy) (𝓡 4) ∞ Prod.fst p₀ :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))).contDiff
        (n := ∞)).contDiffAt.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, Space5Bdy) (𝓡 1) ∞ Prod.snd p₀ :=
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))).contDiff
        (n := ∞)).contDiffAt.contMDiffAt
    have hφ2 : ContMDiffAt 𝓘(ℝ, Space5Bdy) 𝓘(ℝ, ℝ) ∞ φ2 p₀ := by
      rw [← ContMDiffAt.subtypeVal_comp_iff]
      have hbase : ContMDiffAt 𝓘(ℝ, Space5Bdy) 𝓘(ℝ, ℝ) ∞ (fun p : Space5Bdy ↦ S.σ (p.2 0)) p₀ :=
        S.σ_smooth.contDiffAt.contMDiffAt.comp p₀
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞)).contDiffAt.contMDiffAt.comp p₀ hsnd)
      exact hbase.congr_of_eventuallyEq (by
        filter_upwards [hIoo_nhds] with p hp
        change (φ2 p).1 = S.σ (p.2 0); dsimp only [φ2]; rw [dif_pos hp])
    have hmap : ContMDiffAt 𝓘(ℝ, Space5Bdy) ((𝓡 4).prod 𝓘(ℝ, ℝ)) ∞ (fun p : Space5Bdy ↦ (c.symm p.1, φ2 p)) p₀ :=
      ((((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞)
        (subset_maximalAtlas hc)).contMDiffAt (c.open_target.mem_nhds hp1)).comp p₀ hfst).prodMk hφ2)
    exact ((contMDiff_subtype_val.comp S.col.contMDiff).contMDiffAt.comp p₀ hmap).congr_of_eventuallyEq (by
      filter_upwards [hIoo_nhds] with p hp
      change g p = (S.col (c.symm p.1, φ2 p)).1; dsimp only [g, φ2]; rw [dif_pos hp, dif_pos hp])
  rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hcd : ContDiffWithinAt ℝ ∞ (extChartAt (𝓡 5) z.1 ∘ g) (Set.range Model5Bdy) p₀ := by
    have h := (contMDiffAt_iff.mp hg_sm).2.mono (t := Set.range Model5Bdy)
      (by rw [modelWithCornersSelf_coe, Set.range_id]; exact subset_univ _)
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_assoc, hg_p₀] using h
  have hnhds : (S.chart B z₀ c).extend Model5Bdy '' (S.chart B z₀ c).source ∈ 𝓝[Set.range Model5Bdy] p₀ :=
    extend_image_mem_nhdsWithin Model5Bdy (S.chart B z₀ c).open_source Subset.rfl hz
  have hev : writtenInExtChartAt Model5Bdy (𝓡 5) z (Subtype.val : B.Slab → B.U) =ᶠ[𝓝[Set.range Model5Bdy] p₀]
      (extChartAt (𝓡 5) z.1 ∘ g) := by
    filter_upwards [hnhds, self_mem_nhdsWithin] with p hp hp_rg
    rcases hp with ⟨w, hw, rfl⟩
    have hlt_w : ((S.chart B z₀ c).extend Model5Bdy w).2 0 < B.δ := ((S.chart B z₀ c).map_source hw).2
    have hmem_Ioo : S.σ (((S.chart B z₀ c).extend Model5Bdy w).2 0) ∈ Set.Ioo S.a S.b :=
      S.σ_mem_Ioo _ ((mem_halfPosSet_iff _).mp hp_rg) hlt_w
    have hval := S.chart_symm_val B (z₁ := z₀) (c₁ := c) hp_rg hlt_w
    change extChartAt (𝓡 5) z.1 (((chartAt _ z).extend Model5Bdy).symm _).1 = extChartAt (𝓡 5) z.1 (g _)
    rw [hch]; congr 1
    change ((S.chart B z₀ c).symm (Model5Bdy.symm _)).1 = _
    rw [hval]; dsimp only [g]; rw [dif_pos hmem_Ioo]
  simpa [p₀, hch] using hcd.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀_rg)

/-- Smooth inclusion `B.Slab → B.U`. -/
lemma contMDiff_slab_val (B : ThetaBordism hN1 s t) :
    ContMDiff Model5Bdy (𝓡 5) ∞ (Subtype.val : B.Slab → B.U) := fun z ↦ by
  rcases ChartedSpace.chart_mem_atlas
      (H := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) (M := B.Slab) z with
      (⟨z₀, c, hc, hch⟩ | ⟨z₀, c, hc, hch⟩) | ⟨z₀, c, hc, hch⟩
  · exact collarSide_val_contMDiffAt B (ThetaBordism.Slab.leftSide B) hc hch
  · exact collarSide_val_contMDiffAt B (ThetaBordism.Slab.rightSide B) hc hch
  · have hz : z ∈ (ThetaBordism.Slab.intChart B z₀ c).source := hch ▸ mem_chart_source _ z
    let e := ThetaBordism.Slab.intChart B z₀ c
    let p₀ := e.extend Model5Bdy z
    have hp₀_rg : p₀ ∈ Set.range Model5Bdy :=
      e.extend_target_subset_range ((e.extend Model5Bdy).map_source (by rwa [e.extend_source]))
    have hp₀_tgt : Model5Bdy.symm p₀ ∈ e.target :=
      ((e.extend Model5Bdy).map_source (by rwa [e.extend_source])).2
    have hp₀_props := ThetaBordism.Slab.intChart_target_props B hp₀_rg hp₀_tgt
    let g : Space5Bdy → B.U := fun p ↦ c.symm (snocVec 4 (p.1, Real.log (p.2 0)))
    have hg_p₀ : g p₀ = z.1 := by
      have hval := ThetaBordism.Slab.intChart_symm_val B (z₀ := z₀) (c := c) hp₀_rg hp₀_props.2.2.1.le hp₀_props.2.2.2.le
      have hleft : e.symm (Model5Bdy.symm p₀) = z := (e.extend Model5Bdy).left_inv (by rwa [e.extend_source])
      change c.symm (snocVec 4 (p₀.1, Real.log (p₀.2 0))) = z.1; rw [← hval, hleft]
    have hlog_cd : ContDiffAt ℝ ∞ (fun p : Space5Bdy ↦ snocVec 4 (p.1, Real.log (p.2 0))) p₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun p : Space5Bdy ↦ p.1) p₀ :=
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))).contDiff (n := ∞)).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun p : Space5Bdy ↦ Real.log (p.2 0)) p₀ :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1)))).contDiff
          (n := ∞)).contDiffAt).log hp₀_props.1.ne'
      exact ((snocVec 4).toContinuousLinearEquiv.contDiff (n := ∞)).contDiffAt.comp p₀ (h1.prodMk h2)
    have hg_sm : ContMDiffAt 𝓘(ℝ, Space5Bdy) (𝓡 5) ∞ g p₀ :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 5) (n := ∞) (subset_maximalAtlas hc)).contMDiffAt
        (c.open_target.mem_nhds hp₀_props.2.1)).comp p₀ hlog_cd.contMDiffAt
    rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have hcd : ContDiffWithinAt ℝ ∞ (extChartAt (𝓡 5) z.1 ∘ g) (Set.range Model5Bdy) p₀ := by
      have h := (contMDiffAt_iff.mp hg_sm).2.mono (t := Set.range Model5Bdy)
        (by rw [modelWithCornersSelf_coe, Set.range_id]; exact subset_univ _)
      simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_assoc, hg_p₀] using h
    have hnhds : e.extend Model5Bdy '' e.source ∈ 𝓝[Set.range Model5Bdy] p₀ :=
      extend_image_mem_nhdsWithin Model5Bdy e.open_source Subset.rfl hz
    have hev : writtenInExtChartAt Model5Bdy (𝓡 5) z (Subtype.val : B.Slab → B.U) =ᶠ[𝓝[Set.range Model5Bdy] p₀]
        (extChartAt (𝓡 5) z.1 ∘ g) := by
      filter_upwards [hnhds, self_mem_nhdsWithin] with p hp hp_rg
      rcases hp with ⟨w, hw, rfl⟩
      have hpw := ThetaBordism.Slab.intChart_target_props B hp_rg
        (((e.extend Model5Bdy).map_source (by rwa [e.extend_source])).2)
      have hval := ThetaBordism.Slab.intChart_symm_val B (z₀ := z₀) (c := c) hp_rg hpw.2.2.1.le hpw.2.2.2.le
      have hch' : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z = e := hch
      change extChartAt (𝓡 5) z.1 (((chartAt _ z).extend Model5Bdy).symm _).1 = extChartAt (𝓡 5) z.1 (g _)
      rw [hch']; exact congrArg (extChartAt (𝓡 5) z.1) hval
    have hch' : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z = e := hch
    simpa [p₀, e, hch'] using hcd.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀_rg)

/-- Smooth immersion `B.Slab → ℝ^{5+m}` obtained by restricting `bordismEmbedE B`. -/
def slabEmbedE (B : ThetaBordism hN1 s t) (z : B.Slab) : EuclideanSpace ℝ (Fin (5 + m)) :=
  bordismEmbedE B z.1

lemma slabEmbedE_smooth (B : ThetaBordism hN1 s t) :
    ContMDiff Model5Bdy (𝓡 (5 + m)) ∞ (slabEmbedE B) :=
  (bordismEmbedE_smooth B).comp (contMDiff_slab_val B)

/-- Chart tangent 5-frame of `slabEmbedE B` in a chart `e` of `B.Slab`. -/
def slabTangentFrame (B : ThetaBordism hN1 s t)
    (e : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)))
    (z : B.Slab) (k : Fin 5) : EuclideanSpace ℝ (Fin (5 + m)) :=
  fderivWithin ℝ (slabEmbedE B ∘ (e.extend Model5Bdy).symm) (Set.range Model5Bdy)
    (e.extend Model5Bdy z) (halfSpaceBasis 4 k)

/-- Determinant of the `(5 + m) × (5 + m)` frame matrix combining `slabTangentFrame` with a
normal Stiefel frame `F`. -/
def slabNormalDet (B : ThetaBordism hN1 s t)
    (e : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)))
    (z : B.Slab) (F : Stiefel m N) : ℝ :=
  (frameMatrix (slabTangentFrame B e z) (fun a ↦ projVec (by omega) (stiefelCol F a))).det

lemma slabNormalDet_so_invariant (B : ThetaBordism hN1 s t)
    (e : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)))
    (z : B.Slab) {F₁ F₂ : Stiefel m N}
    (hEq : (Quotient.mk _ F₁ : OrientedGrassmannian m N) = Quotient.mk _ F₂) :
    slabNormalDet B e z F₁ = slabNormalDet B e z F₂ := by
  rcases Quotient.exact hEq with ⟨A, hA⟩
  have hmat : F₂.1 * A.1ᵀ = F₁.1 := congrArg Subtype.val hA
  have hAdet : A.1.det = 1 := A.2.2
  have hmul : frameMatrix (slabTangentFrame B e z) (fun a ↦ projVec (by omega) (stiefelCol F₁ a)) =
      frameMatrix (slabTangentFrame B e z) (fun a ↦ projVec (by omega) (stiefelCol F₂ a)) *
        blockDiagFin 1 A.1ᵀ := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext a; simp [Matrix.one_apply]
    · funext b; ext r
      have hcol := congrFun (congrFun hmat ⟨r.1, by omega⟩) b; rw [Matrix.mul_apply] at hcol
      simpa [projVec, stiefelCol, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mul_comm] using hcol.symm
  unfold slabNormalDet
  rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul, Matrix.det_transpose, hAdet, mul_one]

/-- Derivative of `slabEmbedE B` in a collar chart `S.chart B z₀ c`. -/
lemma fderivWithin_slabEmbedE_collar (B : ThetaBordism hN1 s t) (S : ThetaBordism.Slab.CollarSide B)
    (eM : S.M → EuclideanSpace ℝ (Fin (4 + m))) (heM : ContMDiff (𝓡 4) (𝓡 (4 + m)) ∞ eM)
    (hcolE : ∀ x r, B.E (S.col (x, r)).1 = snocVec (4 + m) (eM x, r.1))
    (σ' : ℝ) (hσ_deriv : ∀ r, HasDerivAt S.σ σ' r)
    {z z₀ : B.Slab} {c : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) S.M) (hz : z ∈ (S.chart B z₀ c).source) :
    let e := S.chart B z₀ c; let p₀ := e.extend Model5Bdy z
    fderivWithin ℝ (slabEmbedE B ∘ (e.extend Model5Bdy).symm) (Set.range Model5Bdy) p₀ =
      (bordismEmbedEquiv 4 m).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((snocVec (4 + m)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (((fderiv ℝ (eM ∘ c.symm) p₀.1).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1)))).prod
            (σ' • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))))))) := by
  intro e p₀
  have hp₀_rg : p₀ ∈ Set.range Model5Bdy :=
    e.extend_target_subset_range ((e.extend Model5Bdy).map_source (by rwa [e.extend_source]))
  have hnhds : e.extend Model5Bdy '' e.source ∈ 𝓝[Set.range Model5Bdy] p₀ :=
    extend_image_mem_nhdsWithin Model5Bdy e.open_source Subset.rfl hz
  have hev : (slabEmbedE B ∘ (e.extend Model5Bdy).symm) =ᶠ[𝓝[Set.range Model5Bdy] p₀]
      fun p : Space5Bdy ↦ bordismEmbedEquiv 4 m (snocVec (4 + m) (eM (c.symm p.1), S.σ (p.2 0))) := by
    filter_upwards [hnhds, self_mem_nhdsWithin] with p hp hp_rg
    rcases hp with ⟨w, hw, rfl⟩
    have hval := S.chart_symm_val B (z₁ := z₀) (c₁ := c) hp_rg (e.map_source hw).2
    change bordismEmbedEquiv 4 m (B.E ((e.symm (Model5Bdy.symm _)).1)) = _; rw [hval, hcolE]
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))
  have h1 : HasFDerivAt (eM ∘ c.symm) (fderiv ℝ (eM ∘ c.symm) p₀.1) p₀.1 :=
    (((contMDiffOn_iff_contDiffOn.mp (heM.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (subset_maximalAtlas hc)))).contDiffAt
      (c.open_target.mem_nhds (e.map_source hz).1)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Space5Bdy ↦ S.σ (p.2 0))
      (σ' • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp sndL)) p₀ :=
    ((hσ_deriv (p₀.2 0)).hasFDerivAt.comp p₀
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp p₀ sndL.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [sndL, mul_comm])
  have hcd : HasFDerivAt (fun p : Space5Bdy ↦ bordismEmbedEquiv 4 m (snocVec (4 + m) (eM (c.symm p.1), S.σ (p.2 0)))) _ p₀ :=
    (bordismEmbedEquiv 4 m).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p₀
      ((snocVec (4 + m)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p₀
        ((h1.comp p₀ fstL.hasFDerivAt).prodMk h2))
  exact (hcd.hasFDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀_rg)).fderivWithin
    (Model5Bdy.uniqueDiffOn p₀ hp₀_rg)

private lemma fderiv_imm_chart_inj {M' : Type} [TopologicalSpace M'] {r k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) M'] [IsManifold (𝓡 r) ∞ M']
    {eM : M' → EuclideanSpace ℝ (Fin k)} (heM : ContMDiff (𝓡 r) (𝓡 k) ∞ eM)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 r) (𝓡 k) eM x))
    {c : OpenPartialHomeomorph M' (EuclideanSpace ℝ (Fin r))} (hc : c ∈ atlas _ M')
    {y : EuclideanSpace ℝ (Fin r)} (hy : y ∈ c.target) :
    Function.Injective (fderiv ℝ (eM ∘ c.symm) y) := by
  have hmd_cs : MDifferentiableAt (𝓡 r) (𝓡 r) c.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 r) (n := ∞) (subset_maximalAtlas hc)).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hmd_c : MDifferentiableAt (𝓡 r) (𝓡 r) c (c.symm y) :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 r) (n := ∞) (subset_maximalAtlas hc)).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hy))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y ((heM (c.symm y)).mdifferentiableAt (by simp)) hmd_cs
  rw [mfderiv_eq_fderiv] at hcomp; rw [hcomp]
  have hcs_inj : Function.Injective (mfderiv (𝓡 r) (𝓡 r) c.symm y) := by
    have hc2 := mfderiv_comp y hmd_c hmd_cs
    have hev_id : (c ∘ c.symm) =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy) fun u hu ↦ c.right_inv hu
    rw [hev_id.mfderiv_eq, mfderiv_id] at hc2
    exact fun a b hab ↦ (DFunLike.congr_fun hc2 a).trans ((congrArg (mfderiv (𝓡 r) (𝓡 r) c _) hab).trans (DFunLike.congr_fun hc2 b).symm)
  exact (himm (c.symm y)).comp hcs_inj

/-- `slabEmbedE B` is an immersion at every point of `B.Slab`. -/
lemma slabEmbedE_imm (B : ThetaBordism hN1 s t) (z : B.Slab) :
    Function.Injective (mfderiv Model5Bdy (𝓡 (5 + m)) (slabEmbedE B) z) := by
  have hmdE : MDifferentiableAt Model5Bdy (𝓡 (5 + m)) (slabEmbedE B) z := (slabEmbedE_smooth B z).mdifferentiableAt (by simp)
  have hmf : mfderiv Model5Bdy (𝓡 (5 + m)) (slabEmbedE B) z =
      fderivWithin ℝ (slabEmbedE B ∘ (extChartAt Model5Bdy z).symm) (Set.range Model5Bdy) (extChartAt Model5Bdy z z) := by
    simp only [mfderiv, hmdE, ↓reduceIte]; rfl
  rw [hmf]
  rcases ChartedSpace.chart_mem_atlas
      (H := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) (M := B.Slab) z with
      (⟨z₀, c, hc, hch⟩ | ⟨z₀, c, hc, hch⟩) | ⟨z₀, c, hc, hch⟩
  · have hch' : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z =
        (ThetaBordism.Slab.leftSide B).chart B z₀ c := hch
    have hz : z ∈ ((ThetaBordism.Slab.leftSide B).chart B z₀ c).source := hch' ▸ mem_chart_source _ z
    rw [extChartAt, hch']
    have hfd := fderivWithin_slabEmbedE_collar B (ThetaBordism.Slab.leftSide B) s.e s.e_smooth B.leftCollar_E
      1 (fun r ↦ hasDerivAt_id r) hc hz
    change Function.Injective (fderivWithin ℝ (slabEmbedE B ∘ (((ThetaBordism.Slab.leftSide B).chart B z₀ c).extend Model5Bdy).symm) (Set.range Model5Bdy) _)
    rw [hfd]
    intro v₁ v₂ hv; have hp := (snocVec (4 + m)).injective ((bordismEmbedEquiv 4 m).injective hv)
    exact Prod.ext (fderiv_imm_chart_inj s.e_smooth s.e_imm hc (((ThetaBordism.Slab.leftSide B).chart B z₀ c).map_source hz).1 (congrArg Prod.fst hp))
      (by ext i; rw [Subsingleton.elim i 0]; simpa using congrArg Prod.snd hp)
  · have hch' : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z =
        (ThetaBordism.Slab.rightSide B).chart B z₀ c := hch
    have hz : z ∈ ((ThetaBordism.Slab.rightSide B).chart B z₀ c).source := hch' ▸ mem_chart_source _ z
    rw [extChartAt, hch']
    have hfd := fderivWithin_slabEmbedE_collar B (ThetaBordism.Slab.rightSide B) t.e t.e_smooth B.rightCollar_E
      (-1) (fun r ↦ by simpa [ThetaBordism.Slab.rightSide, Pi.sub_def] using (hasDerivAt_const r B.L).sub (hasDerivAt_id r)) hc hz
    change Function.Injective (fderivWithin ℝ (slabEmbedE B ∘ (((ThetaBordism.Slab.rightSide B).chart B z₀ c).extend Model5Bdy).symm) (Set.range Model5Bdy) _)
    rw [hfd]
    intro v₁ v₂ hv; have hp := (snocVec (4 + m)).injective ((bordismEmbedEquiv 4 m).injective hv)
    exact Prod.ext (fderiv_imm_chart_inj t.e_smooth t.e_imm hc (((ThetaBordism.Slab.rightSide B).chart B z₀ c).map_source hz).1 (congrArg Prod.fst hp))
      (by ext i; rw [Subsingleton.elim i 0]; exact neg_inj.mp (by simpa using congrArg Prod.snd hp))
  · have hch' : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z =
        ThetaBordism.Slab.intChart B z₀ c := hch
    have hz : z ∈ (ThetaBordism.Slab.intChart B z₀ c).source := hch' ▸ mem_chart_source _ z
    let e := ThetaBordism.Slab.intChart B z₀ c
    let p₀ := e.extend Model5Bdy z
    have hp₀_rg : p₀ ∈ Set.range Model5Bdy :=
      e.extend_target_subset_range ((e.extend Model5Bdy).map_source (by rwa [e.extend_source]))
    have hp₀_props := ThetaBordism.Slab.intChart_target_props B hp₀_rg
      (((e.extend Model5Bdy).map_source (by rwa [e.extend_source])).2)
    have hnhds : e.extend Model5Bdy '' e.source ∈ 𝓝[Set.range Model5Bdy] p₀ :=
      extend_image_mem_nhdsWithin Model5Bdy e.open_source Subset.rfl hz
    have hev : (slabEmbedE B ∘ (e.extend Model5Bdy).symm) =ᶠ[𝓝[Set.range Model5Bdy] p₀]
        fun p : Space5Bdy ↦ bordismEmbedE B (c.symm (snocVec 4 (p.1, Real.log (p.2 0)))) := by
      filter_upwards [hnhds, self_mem_nhdsWithin] with p hp hp_rg
      rcases hp with ⟨w, hw, rfl⟩
      have hpw := ThetaBordism.Slab.intChart_target_props B hp_rg
        (((e.extend Model5Bdy).map_source (by rwa [e.extend_source])).2)
      have hval := ThetaBordism.Slab.intChart_symm_val B (z₀ := z₀) (c := c) hp_rg hpw.2.2.1.le hpw.2.2.2.le
      change bordismEmbedE B ((e.symm (Model5Bdy.symm _)).1) = _; rw [hval]
    let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))
    let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1))
    have hlog : HasFDerivAt (fun p : Space5Bdy ↦ Real.log (p.2 0))
        ((p₀.2 0)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp sndL)) p₀ := by
      have h := (Real.hasDerivAt_log hp₀_props.1.ne').hasFDerivAt.comp p₀
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp p₀ sndL.hasFDerivAt)
      exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [sndL, mul_comm])
    have hcd1 : HasFDerivAt (bordismEmbedE B ∘ c.symm)
        (fderiv ℝ (bordismEmbedE B ∘ c.symm) (snocVec 4 (p₀.1, Real.log (p₀.2 0)))) (snocVec 4 (p₀.1, Real.log (p₀.2 0))) :=
      (((contMDiffOn_iff_contDiffOn.mp ((bordismEmbedE_smooth B).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 5) (n := ∞) (subset_maximalAtlas hc)))).contDiffAt
        (c.open_target.mem_nhds hp₀_props.2.1)).differentiableAt (by simp)).hasFDerivAt
    have hcd2 : HasFDerivAt (fun p : Space5Bdy ↦ snocVec 4 (p.1, Real.log (p.2 0))) _ p₀ :=
      (snocVec 4).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p₀ (fstL.hasFDerivAt.prodMk hlog)
    have hfd := ((hcd1.comp p₀ hcd2).hasFDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀_rg)).fderivWithin
      (Model5Bdy.uniqueDiffOn p₀ hp₀_rg)
    rw [extChartAt, hch']; change Function.Injective (fderivWithin ℝ (slabEmbedE B ∘ (e.extend Model5Bdy).symm) (Set.range Model5Bdy) p₀)
    rw [hfd]; intro v₁ v₂ hv
    have hp := (snocVec 4).injective (fderiv_imm_chart_inj (bordismEmbedE_smooth B) (bordismEmbedE_imm B) hc hp₀_props.2.1 hv)
    have h1 : v₁.1 = v₂.1 := congrArg (Prod.fst (α := EuclideanSpace ℝ (Fin 4)) (β := ℝ)) hp
    have h2 : (p₀.2 0)⁻¹ * v₁.2 0 = (p₀.2 0)⁻¹ * v₂.2 0 := by
      simpa [sndL] using congrArg (Prod.snd (α := EuclideanSpace ℝ (Fin 4)) (β := ℝ)) hp
    exact Prod.ext h1 (by ext i; rw [Subsingleton.elim i 0]; exact mul_left_cancel₀ (inv_ne_zero hp₀_props.1.ne') h2)

private lemma stiefelCol_projVec_norm_ortho (B : ThetaBordism hN1 s t) (z : B.Slab) {F : Stiefel m N}
    (hF : (Quotient.mk _ F : OrientedGrassmannian m N) = B.lift.lift z.1) :
    (∀ a, projVec (by omega : 5 + m ≤ N) (stiefelCol F a) ∈ normalSubspace 5 (bordismEmbedE B) z.1) ∧
    Orthonormal ℝ (fun a ↦ projVec (by omega : 5 + m ≤ N) (stiefelCol F a)) := by
  have hGr : stiefelToGr F = normalGaussMap 5 (bordismEmbedE B) (bordismEmbedE_imm B) (by omega) z.1 := by
    have h1 := B.lift.map_lift z.1; rw [← hF] at h1; exact h1.trans (congrFun (bordismEmbedEquiv_normalGaussMap B) z.1).symm
  have hpad_eq : ∀ a, padVec (by omega : 5 + m ≤ N) (normalProj 5 (bordismEmbedE B) z.1 (projVec (by omega) (stiefelCol F a))) = stiefelCol F a := fun a ↦ by
    have h1 : (normalGaussMap 5 (bordismEmbedE B) (bordismEmbedE_imm B) (by omega) z.1).1 *ᵥ stiefelCol F a = (stiefelCol F a : Fin N → ℝ) := by
      rw [← hGr]; change (F.1 * F.1ᵀ) *ᵥ stiefelCol F a = _; ext r; rw [← Matrix.mulVec_mulVec]
      have h2 : F.1ᵀ *ᵥ (stiefelCol F a : Fin N → ℝ) = Pi.single a 1 := by
        ext b; have h := congrFun (congrFun F.2 b) a; rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
      rw [h2]; simp [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply]
    ext r; have := congrFun h1 r
    change (normalProjMatrix 5 (bordismEmbedE B) (by omega) z.1 *ᵥ stiefelCol F a) r = _ at this
    rwa [normalProjMatrix_mulVec] at this
  have hmem : ∀ a, projVec (by omega : 5 + m ≤ N) (stiefelCol F a) ∈ normalSubspace 5 (bordismEmbedE B) z.1 := fun a ↦ by
    have h3 := congrArg (projVec (by omega : 5 + m ≤ N)) (hpad_eq a); rw [projVec_padVec] at h3; rw [← h3]; exact normalProj_mem _ _ _
  refine ⟨hmem, orthonormal_iff_ite.mpr fun a b ↦ ?_⟩
  rw [← inner_padVec_left, show padVec (by omega : 5 + m ≤ N) (projVec (by omega) (stiefelCol F a)) = stiefelCol F a by
    rw [← normalProj_eq_self (hmem a)]; exact hpad_eq a]
  have h := congrFun (congrFun F.2 a) b; rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [PiLp.inner_apply, stiefelCol, mul_comm] using h

private lemma slabNormalDet_ne_zero (B : ThetaBordism hN1 s t)
    {e : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) B.Slab)
    {z : B.Slab} (hz : z ∈ e.source) {F : Stiefel m N}
    (hF : (Quotient.mk _ F : OrientedGrassmannian m N) = B.lift.lift z.1) :
    slabNormalDet B e z F ≠ 0 := by
  obtain ⟨hcol_norm, hcol_ortho⟩ := stiefelCol_projVec_norm_ortho B z hF
  have hctd_eq : ∀ v : Space5Bdy,
      fderivWithin ℝ (slabEmbedE B ∘ (e.extend Model5Bdy).symm) (Set.range Model5Bdy) (e.extend Model5Bdy z) v =
        mfderiv Model5Bdy (𝓡 (5 + m)) (slabEmbedE B) z (chartTangentDeriv Model5Bdy e (e.extend Model5Bdy z) v) :=
    fun v ↦ fderivWithin_comp_chart_eq (W := B.Slab) (slabEmbedE_smooth B) he hz v
  have hT_mem : ∀ k : Fin 5, slabTangentFrame B e z k ∈ tangentSubspace 5 (bordismEmbedE B) z.1 := fun k ↦ by
    unfold slabTangentFrame; rw [hctd_eq (halfSpaceBasis 4 k)]
    have hcomp := mfderiv_comp (I := Model5Bdy) (I' := 𝓡 5) (I'' := 𝓡 (5 + m)) z
      ((bordismEmbedE_smooth B z.1).mdifferentiableAt (by simp)) ((contMDiff_slab_val B z).mdifferentiableAt (by simp))
    change mfderiv Model5Bdy (𝓡 (5 + m)) (bordismEmbedE B ∘ Subtype.val) z _ ∈ _; rw [hcomp]; exact ⟨_, rfl⟩
  intro h0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let vT : Fin 5 → ℝ := fun k ↦ v (Fin.castAdd m k); let vN : Fin m → ℝ := fun b ↦ v (Fin.natAdd 5 b)
  have hsum0 : ∑ k : Fin 5, vT k • slabTangentFrame B e z k + ∑ b : Fin m, vN b • projVec (by omega) (stiefelCol F b) = 0 := by
    ext r; have hr := congrFun hv0 r; rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hr
    simpa [frameMatrix, vT, vN, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mul_comm] using hr
  have hT0 : ∑ k : Fin 5, vT k • slabTangentFrame B e z k = 0 := by
    have hsq := congrArg (⟪∑ k : Fin 5, vT k • slabTangentFrame B e z k, ·⟫) hsum0
    rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hT_mem k))
      (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hcol_norm b)), add_zero, inner_zero_right] at hsq
    exact inner_self_eq_zero.mp hsq
  have hN0 : ∑ b : Fin m, vN b • projVec (by omega : 5 + m ≤ N) (stiefelCol F b) = 0 := by
    rw [hT0, zero_add] at hsum0; exact hsum0
  have hvN0 : ∀ b, vN b = 0 := fun b ↦ by
    have h := congrArg (⟪projVec (by omega : 5 + m ≤ N) (stiefelCol F b), ·⟫) hN0
    rw [inner_sum, inner_zero_right, Finset.sum_eq_single b] at h
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hcol_ortho.1 b] at h; simpa using h
    · intro a _ hab; rw [inner_smul_right, hcol_ortho.2 hab.symm, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hvT0 : ∀ k, vT k = 0 := by
    have hsum_f : fderivWithin ℝ (slabEmbedE B ∘ (e.extend Model5Bdy).symm) (Set.range Model5Bdy) (e.extend Model5Bdy z)
        (∑ k : Fin 5, vT k • halfSpaceBasis 4 k) = 0 := by rw [map_sum]; simp_rw [map_smul]; exact hT0
    rw [hctd_eq] at hsum_f
    let p := e.extend Model5Bdy z
    have hp_left : (e.extend Model5Bdy).symm p = z := (e.extend Model5Bdy).left_inv (by rw [e.extend_source]; exact hz)
    have hp_rg : p ∈ Set.range Model5Bdy := e.extend_target_subset_range ((e.extend Model5Bdy).map_source (by rw [e.extend_source]; exact hz))
    have hτ_nhds := Model5Bdy.extendCoordChange_source_mem_nhdsWithin' (e := e) (e' := chartAt _ z) hz (mem_chart_source _ z)
    have hp_src : p ∈ (Model5Bdy.extendCoordChange e (chartAt _ z)).source := mem_of_mem_nhdsWithin hp_rg hτ_nhds
    have hinv := Model5Bdy.isInvertible_fderivWithin_extendCoordChange (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
      (subset_maximalAtlas he) (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ z)) hp_src
    have hfd_sub : fderivWithin ℝ (Model5Bdy.extendCoordChange e (chartAt _ z))
        (Model5Bdy.extendCoordChange e (chartAt _ z)).source p =
        fderivWithin ℝ (Model5Bdy.extendCoordChange e (chartAt _ z)) (Set.range Model5Bdy) p :=
      fderivWithin_subset (fun q hq ↦ e.extend_target_subset_range hq.1)
        ((Model5Bdy.uniqueDiffOn _ hp_rg).mono_nhds (nhdsWithin_le_iff.mpr hτ_nhds))
        (((Model5Bdy.contDiffOn_extendCoordChange (subset_maximalAtlas he)
          (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ z))).differentiableOn
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) _ hp_src).mono_of_mem_nhdsWithin hτ_nhds)
    rw [hfd_sub] at hinv
    have hctd : chartTangentDeriv Model5Bdy e p = fderivWithin ℝ (Model5Bdy.extendCoordChange e (chartAt _ z)) (Set.range Model5Bdy) p :=
      ContinuousLinearMap.ext fun w ↦ by dsimp only [chartTangentDeriv]; rw [hp_left]; rfl
    have hvec0 : ∑ k : Fin 5, vT k • halfSpaceBasis 4 k = 0 :=
      (hctd ▸ hinv.injective) ((slabEmbedE_imm B z (hsum_f.trans (map_zero _).symm)).trans (map_zero _).symm)
    intro k; simpa [map_sum, map_smul, Finsupp.single_apply] using congrArg ((halfSpaceBasis 4).repr · k) hvec0
  exact hv_ne (funext fun r ↦ Fin.addCases (motive := fun r ↦ v r = 0) hvT0 hvN0 r)

/-- Chart-change transformation law for `slabNormalDet`. -/
lemma slabNormalDet_chart_change (B : ThetaBordism hN1 s t)
    {e₁ e₂ : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1))}
    (he₁ : e₁ ∈ maximalAtlas Model5Bdy ∞ B.Slab) (he₂ : e₂ ∈ maximalAtlas Model5Bdy ∞ B.Slab)
    {z : B.Slab} (hz₁ : z ∈ e₁.source) (hz₂ : z ∈ e₂.source) (F : Stiefel m N) :
    slabNormalDet B e₁ z F =
      slabNormalDet B e₂ z F *
        (fderivWithin ℝ (Model5Bdy.extendCoordChange e₁ e₂) (Set.range Model5Bdy) (e₁.extend Model5Bdy z)).det := by
  let p₁ := e₁.extend Model5Bdy z; let p₂ := e₂.extend Model5Bdy z
  have hp₁_left : (e₁.extend Model5Bdy).symm p₁ = z := (e₁.extend Model5Bdy).left_inv (by rw [e₁.extend_source]; exact hz₁)
  have hp₁_rg : p₁ ∈ Set.range Model5Bdy := e₁.extend_target_subset_range ((e₁.extend Model5Bdy).map_source (by rw [e₁.extend_source]; exact hz₁))
  let τ := Model5Bdy.extendCoordChange e₁ e₂
  have hτ_nhds : τ.source ∈ 𝓝[Set.range Model5Bdy] p₁ := Model5Bdy.extendCoordChange_source_mem_nhdsWithin' hz₁ hz₂
  have hp₁_src : p₁ ∈ τ.source := mem_of_mem_nhdsWithin hp₁_rg hτ_nhds
  have hτ_val : τ p₁ = p₂ := by change e₂.extend Model5Bdy ((e₁.extend Model5Bdy).symm p₁) = p₂; rw [hp₁_left]
  let L := fderivWithin ℝ τ (Set.range Model5Bdy) p₁
  let A : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix (halfSpaceBasis 4) (halfSpaceBasis 4) L.toLinearMap
  have hτ_diff : HasFDerivWithinAt τ L (Set.range Model5Bdy) p₁ :=
    (((Model5Bdy.contDiffOn_extendCoordChange he₁ he₂).differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0) p₁ hp₁_src).mono_of_mem_nhdsWithin hτ_nhds).hasFDerivWithinAt
  have he₂_cd : ContDiffOn ℝ ∞ (slabEmbedE B ∘ (e₂.extend Model5Bdy).symm) ((e₂.extend Model5Bdy) '' e₂.source) := by
    simpa [chartAt_self_eq] using (contMDiffOn_iff_of_mem_maximalAtlas' he₂
      (subset_maximalAtlas (I := 𝓡 (5 + m)) (n := ∞) (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin (5 + m)))))
      Subset.rfl (fun _ _ ↦ mem_univ _)).mp ((slabEmbedE_smooth B).contMDiffOn (s := e₂.source))
  have he₂_diff : HasFDerivWithinAt (slabEmbedE B ∘ (e₂.extend Model5Bdy).symm)
      (fderivWithin ℝ (slabEmbedE B ∘ (e₂.extend Model5Bdy).symm) (Set.range Model5Bdy) p₂) (Set.range Model5Bdy) p₂ :=
    ((he₂_cd.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0) p₂ ⟨z, hz₂, rfl⟩).mono_of_mem_nhdsWithin
      (extend_image_mem_nhdsWithin Model5Bdy e₂.open_source Subset.rfl hz₂)).hasFDerivWithinAt
  have hev : ((slabEmbedE B ∘ (e₂.extend Model5Bdy).symm) ∘ τ) =ᶠ[𝓝[Set.range Model5Bdy] p₁]
      (slabEmbedE B ∘ (e₁.extend Model5Bdy).symm) := by
    filter_upwards [hτ_nhds] with q hq
    have hq2 : (e₁.extend Model5Bdy).symm q ∈ e₂.source := by have h := hq.2; rwa [e₂.extend_source] at h
    change slabEmbedE B ((e₂.extend Model5Bdy).symm (e₂.extend Model5Bdy ((e₁.extend Model5Bdy).symm q))) = _
    rw [(e₂.extend Model5Bdy).left_inv (by rw [e₂.extend_source]; exact hq2)]; rfl
  have hval_eq : ((slabEmbedE B ∘ (e₂.extend Model5Bdy).symm) ∘ τ) p₁ = (slabEmbedE B ∘ (e₁.extend Model5Bdy).symm) p₁ := by
    change slabEmbedE B ((e₂.extend Model5Bdy).symm (e₂.extend Model5Bdy ((e₁.extend Model5Bdy).symm p₁))) = slabEmbedE B ((e₁.extend Model5Bdy).symm p₁)
    rw [hp₁_left, (e₂.extend Model5Bdy).left_inv (by rw [e₂.extend_source]; exact hz₂)]
  have hfd := (((hτ_val.symm ▸ he₂_diff).comp p₁ hτ_diff (fun _ _ ↦ mem_range_self _)).congr_of_eventuallyEq hev.symm hval_eq.symm).fderivWithin
    (Model5Bdy.uniqueDiffOn p₁ hp₁_rg)
  rw [hτ_val] at hfd
  have hmat : frameMatrix (slabTangentFrame B e₁ z) (fun a ↦ projVec (by omega) (stiefelCol F a)) =
      frameMatrix (slabTangentFrame B e₂ z) (fun a ↦ projVec (by omega) (stiefelCol F a)) * blockDiagFin A 1 := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext k; unfold slabTangentFrame
      change fderivWithin ℝ (slabEmbedE B ∘ (e₁.extend Model5Bdy).symm) (Set.range Model5Bdy) p₁ (halfSpaceBasis 4 k) = _
      rw [hfd, ContinuousLinearMap.comp_apply]
      have hdecomp : L (halfSpaceBasis 4 k) = ∑ l : Fin 5, A l k • halfSpaceBasis 4 l := by
        simp [A, LinearMap.toMatrix_apply]
      rw [hdecomp, map_sum]; exact Finset.sum_congr rfl fun l _ ↦ map_smul _ _ _
    · funext b; simp [Matrix.one_apply]
  unfold slabNormalDet; rw [hmat, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, mul_one, LinearMap.det_toMatrix]

/-- Sign `±1 : ℤˣ` of a chart `e` on `B.Slab` at `z`. -/
def slabDetSign (B : ThetaBordism hN1 s t)
    (e : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)))
    (z : B.Slab) : ℤˣ :=
  if 0 < slabNormalDet B e z (Quotient.out (B.lift.lift z.1)) then 1 else -1

/-- Open constant-sign neighborhood of any point `z₀ ∈ B.Slab` inside `(chartAt z₀).source`. -/
lemma exists_slab_const_sign_nhds (B : ThetaBordism hN1 s t) (z₀ : B.Slab) :
    ∃ U : Set B.Slab, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z₀).source ∧
      ∀ z ∈ U, 0 < ((slabDetSign B (chartAt _ z₀) z₀ : ℤ) : ℝ) * slabNormalDet B (chartAt _ z₀) z (Quotient.out (B.lift.lift z.1)) := by
  let e₀ := chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z₀
  have he₀ : e₀ ∈ maximalAtlas Model5Bdy ∞ B.Slab := subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ z₀)
  have hz₀ : z₀ ∈ e₀.source := mem_chart_source _ z₀
  let F₀ := Quotient.out (B.lift.lift z₀.1); have hF₀ : (Quotient.mk _ F₀ : OrientedGrassmannian m N) = B.lift.lift z₀.1 := Quotient.out_eq _
  let ψ : OrientedGrassmannian m N → ℝ :=
    Quotient.lift (fun F : Stiefel m N ↦ (F₀.1ᵀ * F.1).det) fun F₁ F₂ ⟨A, hA⟩ ↦ by
      have hmat : F₂.1 * A.1ᵀ = F₁.1 := congrArg Subtype.val hA
      have hAdet : A.1.det = 1 := A.2.2
      change (F₀.1ᵀ * F₁.1).det = (F₀.1ᵀ * F₂.1).det
      rw [← hmat, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose, hAdet, mul_one]
  have hψ_cont : Continuous ψ := ((continuous_id.matrix_det).comp (continuous_const.matrix_mul continuous_subtype_val)).quotient_lift _
  let w : B.Slab → Fin m → EuclideanSpace ℝ (Fin (5 + m)) := fun y a ↦
    normalProj 5 (bordismEmbedE B) y.1 (projVec (by omega) (stiefelCol F₀ a))
  have hw_cont : ∀ a, Continuous (fun y ↦ w y a) := fun a ↦
    ((contMDiff_normalProj (bordismEmbedE_smooth B) (bordismEmbedE_imm B)).continuous.comp continuous_subtype_val).clm_apply continuous_const
  have hT_cont : ∀ k, ContinuousOn (fun y ↦ slabTangentFrame B e₀ y k) e₀.source := fun k ↦ by
    have hF_cd : ContDiffOn ℝ ∞ (slabEmbedE B ∘ (e₀.extend Model5Bdy).symm) ((e₀.extend Model5Bdy) '' e₀.source) := by
      simpa [chartAt_self_eq] using (contMDiffOn_iff_of_mem_maximalAtlas' he₀
        (subset_maximalAtlas (I := 𝓡 (5 + m)) (n := ∞) (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin (5 + m)))))
        Subset.rfl (fun _ _ ↦ mem_univ _)).mp ((slabEmbedE_smooth B).contMDiffOn (s := e₀.source))
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (5 + m))) (halfSpaceBasis 4 k)).continuous.comp_continuousOn
      (contDiffOn_fderivWithin_range_of_open_image Model5Bdy e₀.open_source Subset.rfl hF_cd).continuousOn).comp
      ((e₀.continuousOn_extend (I := Model5Bdy)).mono (by rw [e₀.extend_source])) (fun y hy ↦ ⟨y, hy, rfl⟩)
  let ε₀ : ℤˣ := slabDetSign B e₀ z₀
  let D : B.Slab → ℝ := fun y ↦ ((ε₀ : ℤ) : ℝ) * (frameMatrix (slabTangentFrame B e₀ y) (w y)).det
  have hD_cont : ContinuousOn D e₀.source :=
    continuousOn_const.mul ((continuous_id.matrix_det).comp_continuousOn
      (continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun j ↦ Fin.addCases
        (motive := fun j ↦ ContinuousOn (fun y ↦ frameMatrix (slabTangentFrame B e₀ y) (w y) r j) e₀.source)
        (fun a ↦ by simp only [frameMatrix, Fin.addCases_left]; exact (EuclideanSpace.proj r).continuous.comp_continuousOn (hT_cont a))
        (fun b ↦ by simp only [frameMatrix, Fin.addCases_right]; exact (EuclideanSpace.proj r).continuous.comp_continuousOn (hw_cont b).continuousOn) j))
  have hfactor : ∀ y ∈ e₀.source, ∀ F : Stiefel m N, (Quotient.mk _ F : OrientedGrassmannian m N) = B.lift.lift y.1 →
      (frameMatrix (slabTangentFrame B e₀ y) (w y)).det = slabNormalDet B e₀ y F * ψ (B.lift.lift y.1) := fun y _ F hF ↦ by
    have hGr : F.1 * F.1ᵀ = normalProjMatrix 5 (bordismEmbedE B) (by omega) y.1 := by
      have h1 := B.lift.map_lift y.1; rw [← hF] at h1
      exact congrArg Subtype.val (h1.trans (congrFun (bordismEmbedEquiv_normalGaussMap B) y.1).symm)
    have hmul : frameMatrix (slabTangentFrame B e₀ y) (w y) =
        frameMatrix (slabTangentFrame B e₀ y) (fun a ↦ projVec (by omega) (stiefelCol F a)) * blockDiagFin 1 (F.1ᵀ * F₀.1) := by
      rw [frameMatrix_mul_blockDiagFin]; congr 1
      · funext a; simp [Matrix.one_apply]
      · funext b; ext r
        have h1 : (normalProjMatrix 5 (bordismEmbedE B) (by omega) y.1 *ᵥ stiefelCol F₀ b) ⟨r.1, by omega⟩ = w y b r := by
          rw [normalProjMatrix_mulVec]; exact padVec_apply_lt (by omega) _ r.2
        rw [← h1, ← hGr]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hF₀j : (stiefelCol F₀ b).ofLp j = F₀.1 j b := rfl
        have hFkr : (projVec (by omega : 5 + m ≤ N) (stiefelCol F k)).ofLp r = F.1 ⟨r.1, by omega⟩ k := rfl
        rw [hF₀j, hFkr]; ring
    rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul, ← hF]
    change slabNormalDet B e₀ y F * (F.1ᵀ * F₀.1).det = slabNormalDet B e₀ y F * (F₀.1ᵀ * F.1).det
    rw [← Matrix.det_transpose (F₀.1ᵀ * F.1), Matrix.transpose_mul, Matrix.transpose_transpose]
  have hψ₀ : ψ (B.lift.lift z₀.1) = 1 := by rw [← hF₀]; change (F₀.1ᵀ * F₀.1).det = 1; rw [F₀.2, Matrix.det_one]
  have hD₀ : 0 < D z₀ := by
    have hne : slabNormalDet B e₀ z₀ F₀ ≠ 0 := slabNormalDet_ne_zero B (chart_mem_atlas _ z₀) hz₀ hF₀
    dsimp only [D, ε₀, slabDetSign]; rw [hfactor z₀ hz₀ F₀ hF₀, hψ₀, mul_one]
    split_ifs with hp
    · simpa only [Units.val_one, Int.cast_one, one_mul] using hp
    · simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hne)
  let U : Set B.Slab := (ψ ∘ B.lift.lift ∘ Subtype.val) ⁻¹' Ioi 0 ∩ (e₀.source ∩ D ⁻¹' Ioi 0)
  refine ⟨U, (isOpen_Ioi.preimage (hψ_cont.comp (B.lift.lift.continuous.comp continuous_subtype_val))).inter
    (hD_cont.isOpen_inter_preimage e₀.open_source isOpen_Ioi),
    ⟨by change 0 < ψ (B.lift.lift z₀.1); rw [hψ₀]; norm_num, hz₀, hD₀⟩,
    Set.inter_subset_right.trans Set.inter_subset_left, fun z hz ↦ ?_⟩
  have hDz : 0 < D z := hz.2.2; dsimp only [D] at hDz
  rw [hfactor z hz.2.1 (Quotient.out (B.lift.lift z.1)) (Quotient.out_eq _), ← mul_assoc] at hDz
  exact pos_of_mul_pos_left hDz (hz.1 : 0 < ψ (B.lift.lift z.1)).le

end SlabMaxStructure

end SymmetryPhysics.Topology.GeometricBordism
