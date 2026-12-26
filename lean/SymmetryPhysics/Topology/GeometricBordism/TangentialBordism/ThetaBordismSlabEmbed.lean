/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlab
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinFrameBundle

/-!
# Smooth Immersion of the Compact Bordism Slab `B.Slab → ℝ^{1+k+1}`

Establishes the smooth manifold-with-boundary immersion properties of the compact `[0, B.L]`-slab
`B.Slab` of any 1-dimensional collared `θ`-bordism `B : ThetaBordism hN1 s t`:

1. `extend_image_inter_J2`: image characterization of `e.extend J2 '' (e.source ∩ A)` in `range J2`.
2. `mfderiv_chart_extend_injective`: injectivity of `mfderiv J2 𝓘(ℝ, E2) (eW.extend J2) z₀`.
3. `contMDiff_slabVal`, `mfderiv_slabVal_injective`, `contMDiff_slabE`, `mfderiv_slabE_injective`,
   and `range_mfderiv_slabE`: `slabVal B : B.Slab → B.U` is a smooth immersion of full rank 2, so
   `slabE B : B.Slab → ℝ^{1+k+1}` is a smooth immersion whose derivative has image
   `tangentSubspace 2 B.E z.1` at every `z : B.Slab`.
-/

noncomputable section

open Set Metric Topology TopologicalSpace Manifold ContDiff Function
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

lemma extend_image_inter_J2 {W : Type*} [TopologicalSpace W] (e : OpenPartialHomeomorph W H2) (A : Set W) :
    e.extend J2 '' (e.source ∩ A) = range J2 ∩ J2.symm ⁻¹' (e.target ∩ e.symm ⁻¹' A) := by
  ext q; constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨mem_range_self _, by show J2.symm (J2 (e p)) ∈ _; rw [J2.left_inv]; exact e.map_source hp1,
      by show e.symm (J2.symm (J2 (e p))) ∈ A; rw [J2.left_inv, e.left_inv hp1]; exact hp2⟩
  · rintro ⟨hqr, hq1, hq2⟩
    refine ⟨e.symm (J2.symm q), ⟨e.map_target hq1, hq2⟩, ?_⟩
    change J2 (e (e.symm (J2.symm q))) = q; rw [e.right_inv hq1, J2.right_inv (J2.range_eq_target ▸ hqr)]

lemma contDiffOn_extendCoordChange_J2 {W : Type*} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    {e₁ e₂ : OpenPartialHomeomorph W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ W) (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ W) :
    ContDiffOn ℝ ∞ (e₂.extend J2 ∘ (e₁.extend J2).symm)
      (J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2) :=
  (J2.contDiffOn_extendCoordChange he₁ he₂).mono fun _ ⟨⟨hq1, hq2⟩, hqr⟩ =>
    ⟨⟨J2.range_eq_target ▸ hqr, hq1⟩, ⟨hq2, ⟨mem_univ _, mem_univ _⟩⟩⟩

lemma chart_extend_fderiv_bijective {W : Type*} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    {e₁ e₂ : OpenPartialHomeomorph W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ W) (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ W)
    {z₀ : W} (hz₁ : z₀ ∈ e₁.source) (hz₂ : z₀ ∈ e₂.source) :
    let q₁ := e₁.extend J2 z₀; let q₂ := e₂.extend J2 z₀
    (fderivWithin ℝ (e₁.extend J2 ∘ (e₂.extend J2).symm) (range J2) q₂).comp
      (fderivWithin ℝ (e₂.extend J2 ∘ (e₁.extend J2).symm) (range J2) q₁) = ContinuousLinearMap.id ℝ E2 := by
  intro q₁ q₂
  have h12 := contDiffOn_extendCoordChange_J2 he₁ he₂
  have h21 := contDiffOn_extendCoordChange_J2 he₂ he₁
  have hq₁_mem : q₁ ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2 :=
    ⟨⟨by change J2.symm (J2 (e₁ z₀)) ∈ e₁.target; rw [J2.left_inv]; exact e₁.map_source hz₁,
      by change e₁.symm (J2.symm (J2 (e₁ z₀))) ∈ e₂.source; rw [J2.left_inv, e₁.left_inv hz₁]; exact hz₂⟩, ⟨e₁ z₀, rfl⟩⟩
  have hq₂_mem : q₂ ∈ J2.symm ⁻¹' (e₂.symm.trans e₁).source ∩ range J2 :=
    ⟨⟨by change J2.symm (J2 (e₂ z₀)) ∈ e₂.target; rw [J2.left_inv]; exact e₂.map_source hz₂,
      by change e₂.symm (J2.symm (J2 (e₂ z₀))) ∈ e₁.source; rw [J2.left_inv, e₂.left_inv hz₂]; exact hz₁⟩, ⟨e₂ z₀, rfl⟩⟩
  have h1d : HasFDerivWithinAt (e₂.extend J2 ∘ (e₁.extend J2).symm)
      (fderivWithin ℝ (e₂.extend J2 ∘ (e₁.extend J2).symm) (range J2) q₁) (range J2) q₁ :=
    ((h12.differentiableOn (by simp) q₁ hq₁_mem).mono_of_mem_nhdsWithin
      (inter_comm _ _ ▸ inter_mem_nhdsWithin _
        (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hq₁_mem.1))).hasFDerivWithinAt
  have h2d : HasFDerivWithinAt (e₁.extend J2 ∘ (e₂.extend J2).symm)
      (fderivWithin ℝ (e₁.extend J2 ∘ (e₂.extend J2).symm) (range J2) q₂) (range J2) q₂ :=
    ((h21.differentiableOn (by simp) q₂ hq₂_mem).mono_of_mem_nhdsWithin
      (inter_comm _ _ ▸ inter_mem_nhdsWithin _
        (((e₂.symm.trans e₁).open_source.preimage J2.continuous_symm).mem_nhds hq₂_mem.1))).hasFDerivWithinAt
  have hval : (e₂.extend J2 ∘ (e₁.extend J2).symm) q₁ = q₂ := by
    change J2 (e₂ (e₁.symm (J2.symm (J2 (e₁ z₀))))) = J2 (e₂ z₀); rw [J2.left_inv, e₁.left_inv hz₁]
  have hid : ((e₁.extend J2 ∘ (e₂.extend J2).symm) ∘ (e₂.extend J2 ∘ (e₁.extend J2).symm)) =ᶠ[𝓝[range J2] q₁] id := by
    filter_upwards [inter_mem_nhdsWithin _ (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hq₁_mem.1)] with q ⟨hq_r, hq1, hq2⟩
    have hq1' : J2.symm q ∈ e₁.target := hq1; have hq2' : e₁.symm (J2.symm q) ∈ e₂.source := hq2
    change J2 (e₁ (e₂.symm (J2.symm (J2 (e₂ (e₁.symm (J2.symm q))))))) = q
    rw [J2.left_inv, e₂.left_inv hq2', e₁.right_inv hq1', J2.right_inv (J2.range_eq_target ▸ hq_r)]
  have h2d' : HasFDerivWithinAt (e₁.extend J2 ∘ (e₂.extend J2).symm)
      (fderivWithin ℝ (e₁.extend J2 ∘ (e₂.extend J2).symm) (range J2) q₂) (range J2)
      ((e₂.extend J2 ∘ (e₁.extend J2).symm) q₁) := by rw [hval]; exact h2d
  exact (J2.uniqueDiffOn q₁ ⟨e₁ z₀, rfl⟩).eq (h2d'.comp q₁ h1d (fun _ _ => mem_range_self _))
    ((hasFDerivWithinAt_id q₁ (range J2)).congr_of_eventuallyEq hid (by
      change J2 (e₁ (e₂.symm (J2.symm (J2 (e₂ (e₁.symm (J2.symm (J2 (e₁ z₀))))))))) = J2 (e₁ z₀)
      rw [J2.left_inv, J2.left_inv, e₁.left_inv hz₁, e₂.left_inv hz₂]))

lemma mfderiv_chart_extend_injective {W : Type*} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    {eW : OpenPartialHomeomorph W H2} (heW : eW ∈ IsManifold.maximalAtlas J2 ∞ W) {z₀ : W} (hz₀ : z₀ ∈ eW.source) :
    Function.Injective (mfderiv J2 𝓘(ℝ, E2) (eW.extend J2) z₀) := by
  have hmd_e : MDifferentiableAt J2 𝓘(ℝ, E2) (eW.extend J2) z₀ :=
    ((ModelWithCorners.contMDiff J2).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas heW)).contMDiffAt
      (eW.open_source.mem_nhds hz₀) |>.mdifferentiableAt (by simp)
  have hco : mfderiv J2 𝓘(ℝ, E2) (eW.extend J2) z₀ =
      fderivWithin ℝ (eW.extend J2 ∘ (extChartAt J2 z₀).symm) (range J2) (extChartAt J2 z₀ z₀) := by
    simp only [mfderiv, hmd_e, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id]
    exact fderivWithin_congr (fun _ _ => rfl) rfl
  have hcomp := chart_extend_fderiv_bijective (IsManifold.subset_maximalAtlas (chart_mem_atlas H2 z₀)) heW
    (mem_chart_source H2 z₀) hz₀
  intro a b hab; rw [hco] at hab
  have h1 := congrArg (fun v => fderivWithin ℝ (((chartAt H2 z₀).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z₀) v) hab
  change ((fderivWithin ℝ (((chartAt H2 z₀).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z₀)).comp
    (fderivWithin ℝ (eW.extend J2 ∘ ((chartAt H2 z₀).extend J2).symm) (range J2) ((chartAt H2 z₀).extend J2 z₀))) a =
    ((fderivWithin ℝ (((chartAt H2 z₀).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z₀)).comp
    (fderivWithin ℝ (eW.extend J2 ∘ ((chartAt H2 z₀).extend J2).symm) (range J2) ((chartAt H2 z₀).extend J2 z₀))) b at h1
  rw [hcomp] at h1; exact h1

section SlabSmooth

variable {k N : ℕ} {hN : 1 + k ≤ N} {hN1 : 1 + k + 1 ≤ N}
  {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
  {s t : ThetaSingularManifold 1 k N hN θ X}

/-- Inclusion `B.Slab → B.U`. -/
abbrev slabVal (B : ThetaBordism hN1 s t) (z : B.Slab) : B.U := z.1

/-- Ambient embedding `B.Slab → ℝ^{1+k+1}` obtained by restricting `B.E`. -/
abbrev slabE (B : ThetaBordism hN1 s t) (z : B.Slab) : EuclideanSpace ℝ (Fin (1 + k + 1)) := B.E z.1

private lemma contMDiffAt_slabVal_collar (B : ThetaBordism hN1 s t) (S : ThetaBordism.Slab.CollarSide B)
    (hchart : ∀ z₀ c, c ∈ atlas (EuclideanSpace ℝ (Fin 1)) S.M → S.chart B z₀ c ∈ ThetaBordism.Slab.slabAtlas B)
    {z₀ : B.Slab} (hz₀ : z₀.1 ∈ S.O) :
    ContMDiffAt J2 (𝓡 2) ∞ (slabVal B) z₀ ∧ Function.Injective (mfderiv J2 (𝓡 2) (slabVal B) z₀) := by
  let x₀ := (S.col.symm ⟨z₀.1, hz₀⟩).1; let c := chartAt (EuclideanSpace ℝ (Fin 1)) x₀; let eW := S.chart B z₀ c
  have heW : eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab := IsManifold.subset_maximalAtlas (hchart z₀ c (chart_mem_atlas _ x₀))
  have hz₀_eW : z₀ ∈ eW.source := ⟨hz₀, mem_chart_source _ x₀⟩; let q₀ : E2 := eW.extend J2 z₀
  have hq₀_t : q₀.2 0 < B.δ := by simpa [q₀, eW, ThetaBordism.Slab.CollarSide.chart, hz₀] using (eW.map_source hz₀_eW).2
  have hq₀_nn : 0 ≤ q₀.2 0 := by rcases (⟨eW z₀, rfl⟩ : q₀ ∈ range J2) with ⟨⟨_, r⟩, hr⟩; rw [← congrArg (fun p : E2 => p.2 0) hr]; exact r.2
  let g : E2 → B.U := fun q => if hq : S.σ (q.2 0) ∈ Set.Ioo S.a S.b then (S.col (c.symm q.1, ⟨S.σ (q.2 0), hq⟩)).1 else z₀.1
  have hg_cd : ContMDiffAt (𝓘(ℝ, E2)) (𝓡 2) ∞ g q₀ := by
    let Oq : Opens E2 := ⟨{q : E2 | q.1 ∈ c.target ∧ S.σ (q.2 0) ∈ Set.Ioo S.a S.b},
      (c.open_target.preimage continuous_fst).inter ((isOpen_Ioo.preimage S.σ_smooth.continuous).preimage
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd))⟩
    have hq₀_O : q₀ ∈ Oq := ⟨by simpa [q₀, eW, ThetaBordism.Slab.CollarSide.chart, hz₀] using c.map_source (mem_chart_source _ x₀),
      S.σ_mem_Ioo _ hq₀_nn hq₀_t⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E2) (𝓡 1) ∞ (fun q : Oq => c.symm q.1.1) ⟨q₀, hq₀_O⟩ :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀))).contMDiffAt
        (c.open_target.mem_nhds hq₀_O.1)).comp (⟨q₀, hq₀_O⟩ : Oq)
          (contDiff_fst.contMDiff.contMDiffAt.comp (⟨q₀, hq₀_O⟩ : Oq) contMDiff_subtype_val.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun q : Oq => (⟨S.σ (q.1.2 0), q.2.2⟩ : (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ))) ⟨q₀, hq₀_O⟩ :=
      (contMDiff_opens_mk (U := (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ))
        (S.σ_smooth.contMDiff.comp ((EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp
          (contDiff_snd.contMDiff.comp contMDiff_subtype_val)))).contMDiffAt
    exact (contMDiffAt_subtype_iff (U := Oq) (x := ⟨q₀, hq₀_O⟩)).mp
      ((contMDiff_subtype_val.contMDiffAt.comp (⟨q₀, hq₀_O⟩ : Oq) (S.col.contMDiff.contMDiffAt.comp (⟨q₀, hq₀_O⟩ : Oq) (h1.prodMk h2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by dsimp only [g]; rw [dif_pos q.2.2]; rfl))
  have hcongr : (slabVal B ∘ (eW.extend J2).symm) =ᶠ[𝓝[range J2] q₀] g := by
    filter_upwards [inter_mem_nhdsWithin _ ((isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd) continuous_const).mem_nhds hq₀_t)] with q ⟨hq_rng, hq_lt⟩
    have hq_nn : 0 ≤ q.2 0 := by rcases hq_rng with ⟨⟨_, r⟩, hr⟩; rw [← congrArg (fun p : E2 => p.2 0) hr]; exact r.2
    change (eW.symm (J2.symm q)).1 = g q; rw [S.chart_symm_val B (z₁ := z₀) (c₁ := c) hq_rng hq_lt]; dsimp only [g]; rw [dif_pos (S.σ_mem_Ioo _ hq_nn hq_lt)]
  have hmd : ContMDiffAt J2 (𝓡 2) ∞ (slabVal B) z₀ := by
    rw [contMDiffAt_iff_of_mem_maximalAtlas heW (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z₀.1)) hz₀_eW (mem_chart_source _ z₀.1)]
    have hgq₀ : g q₀ = z₀.1 := by
      have := hcongr.self_of_nhdsWithin ⟨eW z₀, rfl⟩
      change (eW.symm (J2.symm (J2 (eW z₀)))).1 = g q₀ at this
      rw [J2.left_inv, eW.left_inv hz₀_eW] at this; exact this.symm
    have h1 := (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z₀.1))).contMDiffAt
      (hgq₀.symm ▸ (chartAt _ z₀.1).open_source.mem_nhds (mem_chart_source _ z₀.1))).comp q₀ hg_cd)
    exact ⟨continuous_subtype_val.continuousAt,
      (contMDiffAt_iff_contDiffAt.mp h1).contDiffWithinAt.congr_of_eventuallyEq
        (hcongr.mono fun q hq => congrArg (chartAt _ z₀.1) hq) (congrArg (chartAt _ z₀.1) (hcongr.self_of_nhdsWithin ⟨eW z₀, rfl⟩))⟩
  refine ⟨hmd, fun v₁ v₂ hv => ?_⟩
  let invU : B.U → E2 := fun u =>
    if hu : u ∈ S.O then (c (S.col.symm ⟨u, hu⟩).1, WithLp.toLp 2 (fun _ : Fin 1 => S.σ (B.E u (Fin.last (1 + k))))) else q₀
  have hinv_md : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ invU z₀.1 := by
    have h1 : ContMDiffAt (𝓡 2) (𝓡 1) ∞ (fun u : S.O => c (S.col.symm u).1) ⟨z₀.1, hz₀⟩ :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀))).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ x₀))).comp _ (contMDiff_fst.contMDiffAt.comp _ S.col.symm.contMDiff.contMDiffAt)
    have h2 : ContMDiffAt (𝓡 2) (𝓡 1) ∞ (fun u : S.O => WithLp.toLp 2 (fun _ : Fin 1 => S.σ (B.E u.1 (Fin.last (1 + k))))) ⟨z₀.1, hz₀⟩ :=
      (contDiffAt_halfVec_of_real _).contMDiffAt.comp _ (S.σ_smooth.contMDiff.contMDiffAt.comp _
        ((EuclideanSpace.proj (Fin.last (1 + k))).contDiff.contMDiff.contMDiffAt.comp _
          (B.E_smooth.contMDiffAt.comp _ contMDiff_subtype_val.contMDiffAt)))
    exact (contMDiffAt_subtype_iff (U := S.O) (x := ⟨z₀.1, hz₀⟩)).mp
      ((h1.prodMk_space h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by dsimp only [invU]; rw [dif_pos u.2]))
  have hcomp_id : (invU ∘ slabVal B) =ᶠ[𝓝 z₀] eW.extend J2 := by
    filter_upwards [eW.open_source.mem_nhds hz₀_eW] with z hz
    have hinv_z : invU z.1 = (c (S.col.symm ⟨z.1, hz.1⟩).1, WithLp.toLp 2 (fun _ : Fin 1 => S.σ (B.E z.1 (Fin.last (1 + k))))) := dif_pos hz.1
    have heW_z : eW z = (c (S.col.symm ⟨z.1, hz.1⟩).1, mkHalf (S.σ (B.E z.1 (Fin.last (1 + k)))) (S.σ_nonneg_of_slab z)) := dif_pos hz.1
    change invU z.1 = J2 (eW z); rw [hinv_z, heW_z]; rfl
  have hfd_comp : HasMFDerivAt J2 𝓘(ℝ, E2) (eW.extend J2) z₀
      ((mfderiv (𝓡 2) 𝓘(ℝ, E2) invU z₀.1).comp (mfderiv J2 (𝓡 2) (slabVal B) z₀)) :=
    ((hinv_md.mdifferentiableAt (by simp)).hasMFDerivAt.comp z₀ (hmd.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hcomp_id.symm
  exact mfderiv_chart_extend_injective heW hz₀_eW (by rw [hfd_comp.mfderiv]; exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, E2) invU z₀.1) hv)

private lemma contMDiffAt_slabVal_int (B : ThetaBordism hN1 s t) {z₀ : B.Slab}
    (h0 : 0 < B.E z₀.1 (Fin.last (1 + k))) (hL : B.E z₀.1 (Fin.last (1 + k)) < B.L) :
    ContMDiffAt J2 (𝓡 2) ∞ (slabVal B) z₀ ∧ Function.Injective (mfderiv J2 (𝓡 2) (slabVal B) z₀) := by
  let c₁ := chartAt (EuclideanSpace ℝ (Fin 2)) z₀.1; let eW := ThetaBordism.Slab.intChart B z₀ c₁
  have heW : eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab := IsManifold.subset_maximalAtlas (Or.inr ⟨z₀, c₁, chart_mem_atlas _ z₀.1, rfl⟩)
  have hz₀_eW : z₀ ∈ eW.source := ⟨⟨⟨h0, hL⟩, mem_chart_source _ z₀.1⟩, ⟨mem_univ _, ⟨mem_univ _, mem_univ _⟩⟩⟩
  let q₀ : E2 := eW.extend J2 z₀
  have hq₀_pos : 0 < q₀.2 0 := by change 0 < Real.exp ((snocVec 1).symm (c₁ z₀.1)).2; exact Real.exp_pos _
  have hcongr : (c₁ ∘ slabVal B ∘ (eW.extend J2).symm) =ᶠ[𝓝[range J2] q₀]
      fun q : E2 => snocVec 1 (q.1, Real.log (q.2 0)) := by
    let g_u : E2 → B.U := fun q => c₁.symm (snocVec 1 (q.1, Real.log (q.2 0)))
    have hsn : snocVec 1 (q₀.1, Real.log (q₀.2 0)) = c₁ z₀.1 := by
      change snocVec 1 (((snocVec 1).symm (c₁ z₀.1)).1, Real.log (Real.exp ((snocVec 1).symm (c₁ z₀.1)).2)) = c₁ z₀.1
      rw [Real.log_exp]; exact (snocVec 1).apply_symm_apply _
    have hg_cont : ContinuousAt g_u q₀ :=
      (c₁.continuousOn_invFun.continuousAt (c₁.open_target.mem_nhds (hsn.symm ▸ c₁.map_source (mem_chart_source _ z₀.1)))).comp
        (contDiffAt_fromHalf_vec hq₀_pos).continuousAt
    have hsn₀ : g_u q₀ = z₀.1 := by dsimp only [g_u]; rw [hsn, c₁.left_inv (mem_chart_source _ z₀.1)]
    have hO : {q : E2 | 0 < q.2 0 ∧ snocVec 1 (q.1, Real.log (q.2 0)) ∈ c₁.target ∧
        0 < B.E (g_u q) (Fin.last (1 + k)) ∧ B.E (g_u q) (Fin.last (1 + k)) < B.L} ∈ 𝓝 q₀ :=
      Filter.inter_mem ((isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).mem_nhds hq₀_pos)
        (Filter.inter_mem ((contDiffAt_fromHalf_vec hq₀_pos).continuousAt.preimage_mem_nhds (c₁.open_target.mem_nhds (hsn.symm ▸ c₁.map_source (mem_chart_source _ z₀.1))))
          (hg_cont.preimage_mem_nhds (((isOpen_lt continuous_const B.continuous_tau).inter
            (isOpen_lt B.continuous_tau continuous_const)).mem_nhds (hsn₀.symm ▸ ⟨h0, hL⟩))))
    filter_upwards [inter_mem_nhdsWithin _ hO] with q ⟨hq_rng, _, hq_tgt, hq_0, hq_L⟩
    change c₁ (eW.symm (J2.symm q)).1 = snocVec 1 (q.1, Real.log (q.2 0))
    rw [ThetaBordism.Slab.intChart_symm_val B hq_rng hq_0.le hq_L.le, c₁.right_inv hq_tgt]
  have hmd : ContMDiffAt J2 (𝓡 2) ∞ (slabVal B) z₀ := by
    rw [contMDiffAt_iff_of_mem_maximalAtlas heW (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z₀.1)) hz₀_eW (mem_chart_source _ z₀.1)]
    exact ⟨continuous_subtype_val.continuousAt, (contDiffAt_fromHalf_vec hq₀_pos).contDiffWithinAt.congr_of_eventuallyEq hcongr (hcongr.self_of_nhdsWithin ⟨eW z₀, rfl⟩)⟩
  refine ⟨hmd, fun v₁ v₂ hv => ?_⟩
  let invU : B.U → E2 := fun u =>
    let w := (snocVec 1).symm (c₁ u); (w.1, WithLp.toLp 2 (fun _ : Fin 1 => Real.exp w.2))
  have hinv_md : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ invU z₀.1 :=
    (contDiffAt_toHalf_vec (c₁ z₀.1)).contMDiffAt.comp z₀.1
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z₀.1))).contMDiffAt
        (c₁.open_source.mem_nhds (mem_chart_source _ z₀.1)))
  have hcomp_id : (invU ∘ slabVal B) =ᶠ[𝓝 z₀] eW.extend J2 :=
    Filter.Eventually.of_forall fun z => (ThetaBordism.Slab.intChart_apply_J B z).symm
  have hfd_comp : HasMFDerivAt J2 𝓘(ℝ, E2) (eW.extend J2) z₀
      ((mfderiv (𝓡 2) 𝓘(ℝ, E2) invU z₀.1).comp (mfderiv J2 (𝓡 2) (slabVal B) z₀)) :=
    ((hinv_md.mdifferentiableAt (by simp)).hasMFDerivAt.comp z₀ (hmd.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hcomp_id.symm
  exact mfderiv_chart_extend_injective heW hz₀_eW (by rw [hfd_comp.mfderiv]; exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, E2) invU z₀.1) hv)

lemma contMDiff_slabVal (B : ThetaBordism hN1 s t) : ContMDiff J2 (𝓡 2) ∞ (slabVal B) := fun z₀ => by
  by_cases hL : B.E z₀.1 (Fin.last (1 + k)) < B.δ
  · exact (contMDiffAt_slabVal_collar B (ThetaBordism.Slab.leftSide B) (fun z c hc => Or.inl (Or.inl ⟨z, c, hc, rfl⟩)) hL).1
  · by_cases hR : B.L - B.δ < B.E z₀.1 (Fin.last (1 + k))
    · exact (contMDiffAt_slabVal_collar B (ThetaBordism.Slab.rightSide B) (fun z c hc => Or.inl (Or.inr ⟨z, c, hc, rfl⟩)) hR).1
    · exact (contMDiffAt_slabVal_int B (by linarith [B.δ_pos]) (by linarith [B.δ_pos])).1

lemma mfderiv_slabVal_injective (B : ThetaBordism hN1 s t) (z₀ : B.Slab) :
    Function.Injective (mfderiv J2 (𝓡 2) (slabVal B) z₀) := by
  by_cases hL : B.E z₀.1 (Fin.last (1 + k)) < B.δ
  · exact (contMDiffAt_slabVal_collar B (ThetaBordism.Slab.leftSide B) (fun z c hc => Or.inl (Or.inl ⟨z, c, hc, rfl⟩)) hL).2
  · by_cases hR : B.L - B.δ < B.E z₀.1 (Fin.last (1 + k))
    · exact (contMDiffAt_slabVal_collar B (ThetaBordism.Slab.rightSide B) (fun z c hc => Or.inl (Or.inr ⟨z, c, hc, rfl⟩)) hR).2
    · exact (contMDiffAt_slabVal_int B (by linarith [B.δ_pos]) (by linarith [B.δ_pos])).2

lemma contMDiff_slabE (B : ThetaBordism hN1 s t) : ContMDiff J2 (𝓡 (1 + k + 1)) ∞ (slabE B) :=
  B.E_smooth.comp (contMDiff_slabVal B)

lemma mfderiv_slabE_injective (B : ThetaBordism hN1 s t) (z₀ : B.Slab) :
    Function.Injective (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) z₀) := by
  have hcomp := mfderiv_comp z₀ ((B.E_smooth z₀.1).mdifferentiableAt (by simp)) ((contMDiff_slabVal B z₀).mdifferentiableAt (by simp))
  change Function.Injective (mfderiv J2 (𝓡 (1 + k + 1)) (B.E ∘ slabVal B) z₀)
  rw [hcomp]; exact (B.E_imm z₀.1).comp (mfderiv_slabVal_injective B z₀)

lemma range_mfderiv_slabE (B : ThetaBordism hN1 s t) (z₀ : B.Slab) :
    LinearMap.range (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) z₀).toLinearMap = tangentSubspace 2 B.E z₀.1 := by
  have hcomp := mfderiv_comp z₀ ((B.E_smooth z₀.1).mdifferentiableAt (by simp)) ((contMDiff_slabVal B z₀).mdifferentiableAt (by simp))
  let L2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv J2 (𝓡 2) (slabVal B) z₀).toLinearMap.comp e2ToR2.symm.toLinearEquiv.toLinearMap
  have hsurj : Function.Surjective L2 :=
    LinearMap.surjective_of_injective ((mfderiv_slabVal_injective B z₀).comp e2ToR2.symm.injective)
  ext w; constructor
  · rintro ⟨v, rfl⟩; change (mfderiv J2 (𝓡 (1 + k + 1)) (B.E ∘ slabVal B) z₀) v ∈ _; rw [hcomp]; exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩; obtain ⟨v, hv⟩ := hsurj u
    exact ⟨e2ToR2.symm v, by change (mfderiv J2 (𝓡 (1 + k + 1)) (B.E ∘ slabVal B) z₀) (e2ToR2.symm v) = _; rw [hcomp]; exact congrArg _ hv⟩

end SlabSmooth

end SymmetryPhysics.Topology.GeometricBordism.Theta
