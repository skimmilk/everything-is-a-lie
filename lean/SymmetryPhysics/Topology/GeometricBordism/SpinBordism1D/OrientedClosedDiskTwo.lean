/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.ClosedDiskTwo
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedSurfaceOps

/-!
# Oriented Closed 2-Disk `D²`

Equips `ClosedDiskTwo` with its standard positively-oriented smooth 2-manifold structure
`orientedClosedDiskTwo`, proves that `diskTwoBoundaryCollar` is orientation-preserving from
`orientedSmoothSphere1` into `orientedClosedDiskTwo`, and exposes radial stereographic Jacobian
helpers used by `DiskSpinStructure`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

local instance : ChartedSpace H2 ClosedDiskTwo := instChartedSpaceClosedDiskTwo
local instance : IsManifold J2 ∞ ClosedDiskTwo := instIsManifoldClosedDiskTwo

/-! ### 1. Determinant and Radial Stereographic Chart Helpers -/

lemma det2_ne_zero_injective {L : E2 →L[ℝ] E2} (hdet : det2 L ≠ 0) : Injective L := by
  rw [injective_iff_map_eq_zero]; intro u hu
  let e1 : E2 := (EuclideanSpace.single 0 1, 0); let e2 : E2 := (0, EuclideanSpace.single 0 1)
  have hu_eq : u = (u.1 0) • e1 + (u.2 0) • e2 := by
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_) <;>
      · rw [Subsingleton.elim i 0]; simp [e1, e2]
  have h0 : (u.1 0) • L e1 + (u.2 0) • L e2 = 0 := by rw [← map_smul, ← map_smul, ← map_add, ← hu_eq, hu]
  have h01 : u.1 0 * (L e1).1 0 + u.2 0 * (L e2).1 0 = 0 := by simpa using congrArg (fun v : E2 ↦ v.1 0) h0
  have h02 : u.1 0 * (L e1).2 0 + u.2 0 * (L e2).2 0 = 0 := by simpa using congrArg (fun v : E2 ↦ v.2 0) h0
  have hdet_eq : det2 L = (L e1).1 0 * (L e2).2 0 - (L e2).1 0 * (L e1).2 0 := rfl
  have h1 : u.1 0 * det2 L = 0 := by
    calc u.1 0 * det2 L = (u.1 0 * (L e1).1 0 + u.2 0 * (L e2).1 0) * (L e2).2 0 -
          (u.1 0 * (L e1).2 0 + u.2 0 * (L e2).2 0) * (L e2).1 0 := by rw [hdet_eq]; ring
      _ = 0 := by rw [h01, h02]; ring
  have h2 : u.2 0 * det2 L = 0 := by
    calc u.2 0 * det2 L = (u.1 0 * (L e1).2 0 + u.2 0 * (L e2).2 0) * (L e1).1 0 -
          (u.1 0 * (L e1).1 0 + u.2 0 * (L e2).1 0) * (L e1).2 0 := by rw [hdet_eq]; ring
      _ = 0 := by rw [h01, h02]; ring
  have hu1 : u.1 0 = 0 := (mul_eq_zero.mp h1).resolve_right hdet
  have hu2 : u.2 0 = 0 := (mul_eq_zero.mp h2).resolve_right hdet
  rw [hu_eq, hu1, hu2, zero_smul, zero_smul, add_zero]

lemma fderivWithin_chartTrans_injective {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    {e₁ e₂ : OpenPartialHomeomorph W H2} (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ W)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ W) {x : E2}
    (hx : x ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2) :
    Injective (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (range J2) x) := by
  let f := J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm; let g := J2 ∘ (e₂.symm.trans e₁) ∘ J2.symm
  have hfx : f x ∈ J2.symm ⁻¹' (e₂.symm.trans e₁).source ∩ range J2 :=
    ⟨by change J2.symm (J2 ((e₁.symm.trans e₂) (J2.symm x))) ∈ (e₂.symm.trans e₁).source
        rw [J2.left_inv]; exact (e₁.symm.trans e₂).map_source hx.1, mem_range_self _⟩
  have hcongr : id =ᶠ[𝓝[range J2] x] g ∘ f := by
    filter_upwards [inter_mem_nhdsWithin _ (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hx.1)] with q ⟨hq_rg, hq1, hq2⟩
    have hq1' : J2.symm q ∈ e₁.target := hq1
    have hq2' : e₁.symm (J2.symm q) ∈ e₂.source := hq2
    change q = J2 (e₁ (e₂.symm (J2.symm (J2 (e₂ (e₁.symm (J2.symm q)))))))
    rw [J2.left_inv, e₂.left_inv hq2', e₁.right_inv hq1', J2.right_inv hq_rg]
  have hEq := (J2.uniqueDiffOn x hx.2).eq
    (((hasFDerivWithinAt_chartTrans he₂ he₁ hfx).comp x (hasFDerivWithinAt_chartTrans he₁ he₂ hx)
      (fun _ _ ↦ mem_range_self _)).congr_of_eventuallyEq hcongr (hcongr.self_of_nhdsWithin hx.2))
    (hasFDerivWithinAt_id x (range J2))
  exact Function.LeftInverse.injective (g := fderivWithin ℝ g (range J2) (f x)) fun v ↦ by
    have h1 := congrArg (fun M : E2 →L[ℝ] E2 ↦ M v) hEq
    exact h1

lemma diskCollarChart_mem_maximalAtlas
    {e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (SmoothSphere 1)) :
    diskCollarChart e ∈ IsManifold.maximalAtlas J2 ∞ ClosedDiskTwo := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro w hw
    let z := normalizeDisk w; let e₀ := chartAt (EuclideanSpace ℝ (Fin 1)) z; let c₀ := diskCollarChart e₀
    have hc₀ : c₀ ∈ IsManifold.maximalAtlas J2 ∞ ClosedDiskTwo :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨e₀, chart_mem_atlas _ z, rfl⟩)
    let S : Set ClosedDiskTwo := (diskCollarChart e).source ∩ c₀.source
    have hwS : w ∈ S := ⟨hw, ⟨hw.1, mem_chart_source _ z⟩⟩
    have htr : ContDiffOn ℝ ∞ (e₀.symm.trans e) (e₀.symm.trans e).source := by
      have h := (contDiffGroupoid ∞ (𝓡 1)).compatible_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 1)) z)) he
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h.1
    have hsub : c₀.extend J2 '' S ⊆ (e₀.symm.trans e).source ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨e₀.map_source hx2.2, by change e₀.symm (e₀ (normalizeDisk x)) ∈ e.source; rw [e₀.left_inv hx2.2]; exact hx1.2⟩, mem_univ _⟩
    have hrefl : OpenPartialHomeomorph.refl H2 ∈ IsManifold.maximalAtlas J2 ∞ H2 :=
      IsManifold.subset_maximalAtlas (Set.mem_singleton _)
    have hon : ContMDiffOn J2 J2 ∞ (diskCollarChart e) S := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (e := c₀) (e' := OpenPartialHomeomorph.refl H2)
        hc₀ hrefl inter_subset_right (fun _ _ ↦ mem_univ _)]
      refine ((htr.comp contDiff_fst.contDiffOn (fun (p : E2) (hp : p ∈ (e₀.symm.trans e).source ×ˢ (univ : Set _)) ↦ hp.1)).prodMk
        contDiff_snd.contDiffOn).mono hsub |>.congr ?_
      rintro _ ⟨x, ⟨_, hx2⟩, rfl⟩
      have hli := OpenPartialHomeomorph.extend_left_inv c₀ (I := J2) hx2
      change J2 (diskCollarChart e ((c₀.extend J2).symm (c₀.extend J2 x))) = ((e₀.symm.trans e) (e₀ (normalizeDisk x)), (c₀ x).2.1)
      rw [hli]; exact Prod.ext (by change e (normalizeDisk x) = e (e₀.symm (e₀ (normalizeDisk x))); rw [e₀.left_inv hx2.2]) rfl
    exact ((hon w hwS).contMDiffAt (((diskCollarChart e).open_source.inter c₀.open_source).mem_nhds hwS)).contMDiffWithinAt
  · intro p hp
    let z := e.symm p.1; let e₀ := chartAt (EuclideanSpace ℝ (Fin 1)) z; let c₀ := diskCollarChart e₀
    have hc₀ : c₀ ∈ IsManifold.maximalAtlas J2 ∞ ClosedDiskTwo :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨e₀, chart_mem_atlas _ z, rfl⟩)
    let U : Set H2 := (e.symm.trans e₀).source ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1}
    have hpU : p ∈ U := ⟨⟨hp.1, show e.symm p.1 ∈ e₀.source from mem_chart_source _ z⟩, hp.2⟩
    have htr : ContDiffOn ℝ ∞ (e.symm.trans e₀) (e.symm.trans e₀).source := by
      have h := (contDiffGroupoid ∞ (𝓡 1)).compatible_of_mem_maximalAtlas he
        (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 1)) z))
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h.1
    have hmaps : ∀ q ∈ U, (diskCollarChart e).symm q ∈ c₀.source := fun q hq ↦ by
      have hmt := (diskCollarChart e).map_target ⟨hq.1.1, hq.2⟩
      have h1' : e (normalizeDisk ((diskCollarChart e).symm q)) = q.1 := congrArg Prod.fst ((diskCollarChart e).right_inv ⟨hq.1.1, hq.2⟩)
      exact ⟨hmt.1, (by rw [← h1', e.left_inv hmt.2] : normalizeDisk ((diskCollarChart e).symm q) = e.symm q.1) ▸ hq.1.2⟩
    have hsub : (OpenPartialHomeomorph.refl H2).extend J2 '' U ⊆ (e.symm.trans e₀).source ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨hq.1, mem_univ _⟩
    have hrefl : OpenPartialHomeomorph.refl H2 ∈ IsManifold.maximalAtlas J2 ∞ H2 :=
      IsManifold.subset_maximalAtlas (Set.mem_singleton _)
    have hon : ContMDiffOn J2 J2 ∞ (diskCollarChart e).symm U := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (e := OpenPartialHomeomorph.refl H2) (e' := c₀)
        hrefl hc₀ (fun _ _ ↦ mem_univ _) hmaps]
      refine ((htr.comp contDiff_fst.contDiffOn (fun (p : E2) (hp : p ∈ (e.symm.trans e₀).source ×ˢ (univ : Set _)) ↦ hp.1)).prodMk
        contDiff_snd.contDiffOn).mono hsub |>.congr ?_
      rintro _ ⟨q, hq, rfl⟩
      have hmt := (diskCollarChart e).map_target ⟨hq.1.1, hq.2⟩
      have hri := (diskCollarChart e).right_inv ⟨hq.1.1, hq.2⟩
      have hnd : normalizeDisk ((diskCollarChart e).symm q) = e.symm q.1 := by
        have h1' : e (normalizeDisk ((diskCollarChart e).symm q)) = q.1 := congrArg Prod.fst hri
        rw [← h1', e.left_inv hmt.2]
      have hli := OpenPartialHomeomorph.extend_left_inv (OpenPartialHomeomorph.refl H2) (I := J2) (mem_univ q)
      change J2 (c₀ ((diskCollarChart e).symm (((OpenPartialHomeomorph.refl H2).extend J2).symm (((OpenPartialHomeomorph.refl H2).extend J2) q)))) = _
      rw [hli]; refine Prod.ext (by change e₀ (normalizeDisk ((diskCollarChart e).symm q)) = e₀ (e.symm q.1); rw [hnd]) ?_
      ext i; rw [Subsingleton.elim i 0]
      change max (1 - ‖((diskCollarChart e).symm q).1‖) 0 = q.2.1 0
      exact congrArg (fun r : H2 ↦ r.2.1 0) hri
    exact ((hon p hpU).contMDiffAt
      (((e.symm.trans e₀).open_source.prod (isOpen_lt continuous_halfCoord continuous_const)).mem_nhds hpU)).contMDiffWithinAt

/-- Radial stereographic parametrization `(t, r) ↦ sgn * (1 - r) * ((1 - t²)/(1+t²), 2t/(1+t²))`. -/
def stereoRadialVec (sgn : ℝ) (q : E2) : EuclideanSpace ℝ (Fin 2) :=
  let t := q.1 0; let r := q.2 0
  WithLp.toLp 2 ![sgn * (1 - r) * (1 - t ^ 2) / (1 + t ^ 2), sgn * (1 - r) * (2 * t) / (1 + t ^ 2)]

lemma contDiff_stereoRadialVec (sgn : ℝ) : ContDiff ℝ ∞ (stereoRadialVec sgn) := by
  have hp1 : ContDiff ℝ ∞ (fun q : E2 ↦ q.1 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
  have hp2 : ContDiff ℝ ∞ (fun q : E2 ↦ q.2 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  have hden : ContDiff ℝ ∞ (fun q : E2 ↦ 1 + (q.1 0) ^ 2) := contDiff_const.add (hp1.pow 2)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((contDiff_const.mul (contDiff_const.sub hp2)).mul (contDiff_const.sub (hp1.pow 2))).div hden (fun _ ↦ by positivity)
  · exact ((contDiff_const.mul (contDiff_const.sub hp2)).mul (contDiff_const.mul hp1)).div hden (fun _ ↦ by positivity)

private lemma hasFDerivAt_stereoRadialVec (sgn : ℝ) (q : E2) :
    let t := q.1 0; let r := q.2 0; let d := 1 + t ^ 2
    let p1 : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
    let p2 : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    let a00 := sgn * (1 - r) * (-4 * t) / d ^ 2; let a01 := -(sgn * (1 - t ^ 2) / d)
    let a10 := sgn * (1 - r) * (2 * (1 - t ^ 2)) / d ^ 2; let a11 := -(sgn * (2 * t) / d)
    let L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ Fin.cases (a00 • p1 + a01 • p2) (fun _ ↦ a10 • p1 + a11 • p2) i)
    HasFDerivAt (stereoRadialVec sgn) L q := by
  intro t r d p1 p2 a00 a01 a10 a11 L
  have hd : d ≠ 0 := by dsimp only [d]; positivity
  have hp1 : HasFDerivAt (fun x : E2 ↦ x.1 0) p1 q := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : E2 ↦ x.2 0) p2 q := p2.hasFDerivAt
  have h1r : HasFDerivAt (fun x : E2 ↦ 1 - x.2 0) (-p2) q := by
    simpa using (hasFDerivAt_const (1 : ℝ) q).fun_sub hp2
  have ht2 : HasFDerivAt (fun x : E2 ↦ (x.1 0) ^ 2) ((2 * t) • p1) q := by
    have h := hp1.pow 2
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [t]
  have hden : HasFDerivAt (fun x : E2 ↦ 1 + (x.1 0) ^ 2) ((2 * t) • p1) q := by
    simpa using (hasFDerivAt_const (1 : ℝ) q).fun_add ht2
  have hden_inv : HasFDerivAt (fun x : E2 ↦ (1 + (x.1 0) ^ 2)⁻¹) ((-(d ^ 2)⁻¹) • ((2 * t) • p1)) q :=
    (hasDerivAt_inv hd).comp_hasFDerivAt q hden
  have h0 : HasFDerivAt (fun x : E2 ↦ sgn * (1 - x.2 0) * (1 - (x.1 0) ^ 2) / (1 + (x.1 0) ^ 2)) (a00 • p1 + a01 • p2) q := by
    have hsub : HasFDerivAt (fun x : E2 ↦ 1 - (x.1 0) ^ 2) (-((2 * t) • p1)) q := by
      simpa using (hasFDerivAt_const (1 : ℝ) q).fun_sub ht2
    have hdiv := ((h1r.const_mul sgn).fun_mul hsub).fun_mul hden_inv
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, a00, a01, t, r, d]
    field_simp [hd]; ring
  have h1 : HasFDerivAt (fun x : E2 ↦ sgn * (1 - x.2 0) * (2 * x.1 0) / (1 + (x.1 0) ^ 2)) (a10 • p1 + a11 • p2) q := by
    have hdiv := ((h1r.const_mul sgn).fun_mul (hp1.const_mul 2)).fun_mul hden_inv
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, a10, a11, t, r, d]
    field_simp [hd]; ring
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp q
    (hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact h0; exact h1)

lemma det2_stereoRadialVec {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {q : E2} (hr : q.2 0 < 1) :
    0 < det2 ((e2ToR2.symm.toContinuousLinearMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] E2).comp
      (fderiv ℝ (stereoRadialVec sgn) q)) := by
  rw [(hasFDerivAt_stereoRadialVec sgn q).fderiv]
  set t := q.1 0; set r := q.2 0; set d := 1 + t ^ 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hval : det2 ((e2ToR2.symm.toContinuousLinearMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] E2).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ Fin.cases
          ((sgn * (1 - r) * (-4 * t) / d ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)) +
            (-(sgn * (1 - t ^ 2) / d)) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)))
          (fun _ ↦ (sgn * (1 - r) * (2 * (1 - t ^ 2)) / d ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)) +
            (-(sgn * (2 * t) / d)) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _))) i))) =
      2 * (1 - r) / d := by
    unfold det2
    change (sgn * (1 - r) * (-4 * t) / d ^ 2 * 1 + -(sgn * (1 - t ^ 2) / d) * 0) *
      (sgn * (1 - r) * (2 * (1 - t ^ 2)) / d ^ 2 * 0 + -(sgn * (2 * t) / d) * 1) -
      (sgn * (1 - r) * (-4 * t) / d ^ 2 * 0 + -(sgn * (1 - t ^ 2) / d) * 1) *
      (sgn * (1 - r) * (2 * (1 - t ^ 2)) / d ^ 2 * 1 + -(sgn * (2 * t) / d) * 0) = 2 * (1 - r) / d
    field_simp [hd.ne']; dsimp only [d]; rw [show sgn ^ 2 = 1 from hsgn]; ring
  rw [hval]; exact div_pos (by linarith) hd

lemma diskCollarChart_stereo_val_eq {sgn : ℝ}
    {e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he : (sgn = 1 ∧ e = s1StereoChart0) ∨ (sgn = -1 ∧ e = s1StereoChart1))
    {q : E2} (hq_rg : q ∈ range J2) (hr : q.2 0 < 1) :
    ((diskCollarChart e).symm (J2.symm q)).1 = stereoRadialVec sgn q := by
  obtain ⟨h1, h2, h0⟩ := J2_symm_eq_of_mem_range hq_rg
  have hsc : ((diskCollarChart e).symm (J2.symm q)).1 = (1 - q.2 0) • (e.symm q.1).1 := by
    change (max (min (1 - (J2.symm q).2.1 0) 1) 0) • (e.symm (J2.symm q).1).1 = _
    rw [h1, h2, min_eq_left (by linarith), max_eq_left (by linarith)]
  rw [hsc]; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ext i; fin_cases i
    · change (1 - q.2 0) * ((1 - (q.1 0) ^ 2) / (1 + (q.1 0) ^ 2)) = 1 * (1 - q.2 0) * (1 - (q.1 0) ^ 2) / (1 + (q.1 0) ^ 2); ring
    · change (1 - q.2 0) * (2 * q.1 0 / (1 + (q.1 0) ^ 2)) = 1 * (1 - q.2 0) * (2 * q.1 0) / (1 + (q.1 0) ^ 2); ring
  · ext i; fin_cases i
    · change (1 - q.2 0) * -((1 - (q.1 0) ^ 2) / (1 + (q.1 0) ^ 2)) = (-1) * (1 - q.2 0) * (1 - (q.1 0) ^ 2) / (1 + (q.1 0) ^ 2); ring
    · change (1 - q.2 0) * -(2 * q.1 0 / (1 + (q.1 0) ^ 2)) = (-1) * (1 - q.2 0) * (2 * q.1 0) / (1 + (q.1 0) ^ 2); ring

private lemma det2_collar_to_int {sgn : ℝ}
    {e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he : (sgn = 1 ∧ e = s1StereoChart0) ∨ (sgn = -1 ∧ e = s1StereoChart1))
    {x : E2} (hx : x ∈ J2.symm ⁻¹' ((diskCollarChart e).symm.trans diskIntChart).source ∩ range J2) :
    0 < det2 (fderivWithin ℝ (J2 ∘ ((diskCollarChart e).symm.trans diskIntChart) ∘ J2.symm) (range J2) x) := by
  have hsgn : sgn ^ 2 = 1 := by rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hr : x.2 0 < 1 := (J2_symm_eq_of_mem_range hx.2).2.1 ▸ hx.1.1.2
  let f : E2 → E2 := fun q ↦ e2ToR2.symm (stereoRadialVec sgn q + WithLp.toLp 2 ![(0 : ℝ), 2])
  have hfeq : (J2 ∘ ((diskCollarChart e).symm.trans diskIntChart) ∘ J2.symm) =ᶠ[𝓝[range J2] x] f := by
    filter_upwards [inter_mem_nhdsWithin _
      ((((diskCollarChart e).symm.trans diskIntChart).open_source.preimage J2.continuous_symm).mem_nhds hx.1)] with q ⟨hq_rg, hq1, hq2⟩
    have hval := diskCollarChart_stereo_val_eq he hq_rg ((J2_symm_eq_of_mem_range hq_rg).2.1 ▸ hq1.2)
    have hlt1 : ‖((diskCollarChart e).symm (J2.symm q)).1‖ < 1 := hq2
    have hpos : 0 ≤ stereoRadialVec sgn q 1 + 2 := by
      have h1 : |((diskCollarChart e).symm (J2.symm q)).1 1| ≤ ‖((diskCollarChart e).symm (J2.symm q)).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((diskCollarChart e).symm (J2.symm q)).1 1
      rw [hval] at h1; linarith [(abs_lt.mp (h1.trans_lt (hval ▸ hlt1))).1]
    refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]
                        change ((diskCollarChart e).symm (J2.symm q)).1 0 = (stereoRadialVec sgn q 0) + 0
                        rw [hval, add_zero]) ?_
    ext i; rw [Subsingleton.elim i 0]
    change max (((diskCollarChart e).symm (J2.symm q)).1 1 + 2) 0 = stereoRadialVec sgn q 1 + 2
    rw [hval, max_eq_left hpos]
  have hf_at : HasFDerivAt f ((e2ToR2.symm.toContinuousLinearMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] E2).comp
      (fderiv ℝ (stereoRadialVec sgn) x)) x := by
    have hadd : HasFDerivAt (fun q : E2 ↦ stereoRadialVec sgn q + WithLp.toLp 2 ![(0 : ℝ), 2])
        (fderiv ℝ (stereoRadialVec sgn) x) x := by
      simpa using ((contDiff_stereoRadialVec sgn).differentiable (by simp) x).hasFDerivAt.fun_add
        (hasFDerivAt_const (WithLp.toLp 2 ![(0 : ℝ), 2]) x)
    exact (e2ToR2.symm.toContinuousLinearMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] E2).hasFDerivAt.comp x hadd
  rw [(hf_at.hasFDerivWithinAt.congr_of_eventuallyEq hfeq (hfeq.self_of_nhdsWithin hx.2)).fderivWithin
    (J2.uniqueDiffOn x hx.2)]
  exact det2_stereoRadialVec hsgn hr

private lemma det2_collar_to_collar {e₁ e₂ : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he₁ : e₁ ∈ orientedSmoothSphere1.orientAtlas) (he₂ : e₂ ∈ orientedSmoothSphere1.orientAtlas)
    {x : E2} (hx : x ∈ J2.symm ⁻¹' ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)).source ∩ range J2) :
    0 < det2 (fderivWithin ℝ (J2 ∘ ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)) ∘ J2.symm) (range J2) x) := by
  have hx12 : x.1 ∈ (e₁.symm.trans e₂).source := by
    have hmt := (diskCollarChart e₁).map_target hx.1.1
    have h1 : e₁ (normalizeDisk ((diskCollarChart e₁).symm (J2.symm x))) = x.1 :=
      (J2_symm_eq_of_mem_range hx.2).1 ▸ congrArg Prod.fst ((diskCollarChart e₁).right_inv hx.1.1)
    have hnd : normalizeDisk ((diskCollarChart e₁).symm (J2.symm x)) = e₁.symm x.1 := by rw [← h1, e₁.left_inv hmt.2]
    exact ⟨(J2_symm_eq_of_mem_range hx.2).1 ▸ hx.1.1.1, by change e₁.symm x.1 ∈ e₂.source; rw [← hnd]; exact hx.1.2.2⟩
  have hcongr : (J2 ∘ ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
      fun q : E2 ↦ ((e₁.symm.trans e₂) q.1, (1 : ℝ) • q.2) := by
    filter_upwards [inter_mem_nhdsWithin _
      ((((diskCollarChart e₁).symm.trans (diskCollarChart e₂)).open_source.preimage J2.continuous_symm).mem_nhds hx.1)] with q ⟨hq_rg, hq1, _⟩
    have hmt := (diskCollarChart e₁).map_target hq1; have hri := (diskCollarChart e₁).right_inv hq1
    have hnd : normalizeDisk ((diskCollarChart e₁).symm (J2.symm q)) = e₁.symm q.1 := by
      have h1 : e₁ (normalizeDisk ((diskCollarChart e₁).symm (J2.symm q))) = q.1 := (J2_symm_eq_of_mem_range hq_rg).1 ▸ congrArg Prod.fst hri
      rw [← h1, e₁.left_inv hmt.2]
    have h2 : max (1 - ‖((diskCollarChart e₁).symm (J2.symm q)).1‖) 0 = q.2 0 :=
      (J2_symm_eq_of_mem_range hq_rg).2.1 ▸ congrArg (fun r : H2 ↦ r.2.1 0) hri
    refine Prod.ext (by change e₂ (normalizeDisk ((diskCollarChart e₁).symm (J2.symm q))) = e₂ (e₁.symm q.1); rw [hnd]) ?_
    ext i; rw [Subsingleton.elim i 0]; change max (1 - ‖((diskCollarChart e₁).symm (J2.symm q)).1‖) 0 = 1 * q.2 0
    rw [h2, one_mul]
  rw [fderivWithin_J2_prod_diag hx.2
    (hasFDerivAt_of_contMDiffOn_1D (e₁.symm.trans e₂).open_source
      (deriv1_chartTrans_contMDiff (orientedSmoothSphere1.orientAtlas_subset he₁)
        (orientedSmoothSphere1.orientAtlas_subset he₂)) hx12)
    (hasFDerivAt_smul_fin1 1 x.2) hcongr, det2_prodMapDiag, mul_one]
  exact orientedSmoothSphere1.orientAtlas_pos e₁ he₁ e₂ he₂ x.1 hx12

/-! ### 2. Oriented Closed 2-Disk and Orientation-Preserving Collar -/

/-- The standard positively-oriented smooth 2-manifold structure on `ClosedDiskTwo`. -/
def orientedClosedDiskTwo : OrientedSmoothManifold2.{0} where
  W := ClosedDiskTwo
  orientAtlas := {diskIntChart, diskCollarChart s1StereoChart0, diskCollarChart s1StereoChart1}
  orientAtlas_subset := by
    rintro c (rfl | rfl | rfl)
    · exact IsManifold.subset_maximalAtlas (Or.inl rfl)
    · exact diskCollarChart_mem_maximalAtlas s1StereoChart0_mem_maximalAtlas
    · exact diskCollarChart_mem_maximalAtlas s1StereoChart1_mem_maximalAtlas
  orientAtlas_cover w := by
    by_cases h : ‖w.1‖ < 1
    · exact ⟨diskIntChart, Or.inl rfl, h⟩
    · obtain ⟨e, he, hw⟩ := orientedSmoothSphere1.orientAtlas_cover (normalizeDisk w)
      rcases he with rfl | rfl
      · exact ⟨diskCollarChart s1StereoChart0, Or.inr (Or.inl rfl), by linarith, hw⟩
      · exact ⟨diskCollarChart s1StereoChart1, Or.inr (Or.inr rfl), by linarith, hw⟩
  orientAtlas_pos := by
    rintro c₁ (rfl | rfl | rfl) c₂ (rfl | rfl | rfl) x hx
    · have hcongr : (J2 ∘ (diskIntChart.symm.trans diskIntChart) ∘ J2.symm) =ᶠ[𝓝[range J2] x] id := by
        filter_upwards [inter_mem_nhdsWithin _
          (((diskIntChart.symm.trans diskIntChart).open_source.preimage J2.continuous_symm).mem_nhds hx.1)] with q ⟨hq_rg, hq1, _⟩
        change J2 (diskIntChart (diskIntChart.symm (J2.symm q))) = q; rw [diskIntChart.right_inv hq1, J2.right_inv hq_rg]
      rw [(hasFDerivWithinAt_id x (range J2)).congr_of_eventuallyEq hcongr (hcongr.self_of_nhdsWithin hx.2)
        |>.fderivWithin (J2.uniqueDiffOn x hx.2), det2_id]; exact zero_lt_one
    · refine det2_pos_of_inv_chartTrans (IsManifold.subset_maximalAtlas (Or.inl rfl))
        (diskCollarChart_mem_maximalAtlas s1StereoChart0_mem_maximalAtlas) hx
        (det2_collar_to_int (Or.inl ⟨rfl, rfl⟩) ⟨?_, mem_range_self _⟩)
      show J2.symm (J2 ((diskIntChart.symm.trans (diskCollarChart s1StereoChart0)) (J2.symm x))) ∈
        ((diskCollarChart s1StereoChart0).symm.trans diskIntChart).source
      rw [J2.left_inv]; exact (diskIntChart.symm.trans (diskCollarChart s1StereoChart0)).map_source hx.1
    · refine det2_pos_of_inv_chartTrans (IsManifold.subset_maximalAtlas (Or.inl rfl))
        (diskCollarChart_mem_maximalAtlas s1StereoChart1_mem_maximalAtlas) hx
        (det2_collar_to_int (Or.inr ⟨rfl, rfl⟩) ⟨?_, mem_range_self _⟩)
      show J2.symm (J2 ((diskIntChart.symm.trans (diskCollarChart s1StereoChart1)) (J2.symm x))) ∈
        ((diskCollarChart s1StereoChart1).symm.trans diskIntChart).source
      rw [J2.left_inv]; exact (diskIntChart.symm.trans (diskCollarChart s1StereoChart1)).map_source hx.1
    · exact det2_collar_to_int (Or.inl ⟨rfl, rfl⟩) hx
    · exact det2_collar_to_collar (Or.inl rfl) (Or.inl rfl) hx
    · exact det2_collar_to_collar (Or.inl rfl) (Or.inr rfl) hx
    · exact det2_collar_to_int (Or.inr ⟨rfl, rfl⟩) hx
    · exact det2_collar_to_collar (Or.inr rfl) (Or.inl rfl) hx
    · exact det2_collar_to_collar (Or.inr rfl) (Or.inr rfl) hx

/-- The radial collar `diskTwoBoundaryCollar` is orientation-preserving from `orientedSmoothSphere1`
into `orientedClosedDiskTwo`. -/
lemma isOrientPreservingCollar_diskTwoBoundaryCollar :
    OrientedSmoothManifold2.IsOrientPreservingCollar orientedSmoothSphere1 orientedClosedDiskTwo diskTwoBoundaryCollar := by
  refine isOrientCollarSign_of_exists_chart orientedSmoothSphere1 orientedClosedDiskTwo diskTwoBoundaryCollar ?_
  intro eM heM x hx hmem
  have heW : diskCollarChart eM ∈ orientedClosedDiskTwo.orientAtlas := by
    rcases heM with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  have hprops : ∀ (q : E2) (hq_rg : q ∈ range J2)
      (hq : (eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm q) ∈ collarDomain (SmoothSphere 1)),
      q.1 ∈ eM.target →
      ‖(diskTwoBoundaryCollar.val ⟨_, hq⟩).1‖ = 1 - q.2 0 / 2 ∧
      normalizeDisk (diskTwoBoundaryCollar.val ⟨_, hq⟩) = eM.symm q.1 := fun q hq_rg hq _ ↦ by
    obtain ⟨hq1, hq2, hq0⟩ := J2_symm_eq_of_mem_range hq_rg
    have hqlt : q.2 0 < 1 := hq2 ▸ hq; have hpos : 0 < 1 - q.2 0 / 2 := by linarith
    have hv : (diskTwoBoundaryCollar.val ⟨_, hq⟩).1 = (1 - q.2 0 / 2) • (eM.symm q.1).1 := by
      change (max (min (1 - (J2.symm q).2.1 0 / 2) 1) 0) • (eM.symm (J2.symm q).1).1 = _
      rw [hq1, hq2, min_eq_left (by linarith), max_eq_left (by linarith)]
    have hnorm : ‖(diskTwoBoundaryCollar.val ⟨_, hq⟩).1‖ = 1 - q.2 0 / 2 := by
      rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_eq_of_mem_sphere, mul_one]
    have hne : (diskTwoBoundaryCollar.val ⟨_, hq⟩).1 ≠ 0 :=
      norm_pos_iff.mp (by rw [hnorm]; exact hpos)
    refine ⟨hnorm, Subtype.ext ?_⟩
    dsimp only [normalizeDisk]; rw [dif_pos hne]
    change ‖(diskTwoBoundaryCollar.val ⟨_, hq⟩).1‖⁻¹ • (diskTwoBoundaryCollar.val ⟨_, hq⟩).1 = (eM.symm q.1).1
    rw [hnorm, hv, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  obtain ⟨hxnorm, hxnd⟩ := hprops x hx.2 hmem ((J2_symm_eq_of_mem_range hx.2).1 ▸ hx.1.1.1)
  have hlt1 : x.2 0 < 1 := (J2_symm_eq_of_mem_range hx.2).2.1 ▸ hmem
  refine ⟨diskCollarChart eM, heW, ⟨by change 0 < ‖(diskTwoBoundaryCollar.val ⟨_, hmem⟩).1‖; rw [hxnorm]; linarith,
    hxnd ▸ eM.map_target ((J2_symm_eq_of_mem_range hx.2).1 ▸ hx.1.1.1)⟩, ?_⟩
  let w₀ := diskTwoBoundaryCollar.val ⟨_, hmem⟩
  have hcongr : OrientedSmoothManifold2.collarChartMap diskTwoBoundaryCollar eM (diskCollarChart eM) w₀ =ᶠ[𝓝[range J2] x]
      fun q : E2 ↦ ((1 : ℝ) • q.1, (2⁻¹ : ℝ) • q.2) := by
    have hOo : IsOpen (J2.symm ⁻¹' ((eM.prod (OpenPartialHomeomorph.refl _)).target ∩
        (eM.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain (SmoothSphere 1))) :=
      ((eM.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
        (eM.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain _)).preimage J2.continuous_symm
    filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds hx.1)] with q ⟨hq_rg, hq1, hq2⟩
    obtain ⟨hqnorm, hqnd⟩ := hprops q hq_rg hq2 ((J2_symm_eq_of_mem_range hq_rg).1 ▸ hq1.1)
    change J2 (diskCollarChart eM (diskTwoBoundaryCollar.extendVal w₀
      ((eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm q)))) = ((1 : ℝ) • q.1, (2⁻¹ : ℝ) • q.2)
    rw [diskTwoBoundaryCollar.extendVal_of_lt w₀ hq2, one_smul]
    refine Prod.ext (by change eM (normalizeDisk _) = q.1; rw [hqnd, eM.right_inv ((J2_symm_eq_of_mem_range hq_rg).1 ▸ hq1.1)]) ?_
    ext i; rw [Subsingleton.elim i 0]; change max (1 - ‖(diskTwoBoundaryCollar.val ⟨_, hq2⟩).1‖) 0 = 2⁻¹ * q.2 0
    rw [hqnorm, show 1 - (1 - q.2 0 / 2) = 2⁻¹ * q.2 0 by ring, max_eq_left (by linarith [(J2_symm_eq_of_mem_range hq_rg).2.2])]
  have hfd := fderivWithin_J2_prod_diag hx.2 (hasFDerivAt_smul_fin1 1 x.1) (hasFDerivAt_smul_fin1 2⁻¹ x.2) hcongr
  change 0 < 1 * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap diskTwoBoundaryCollar eM (diskCollarChart eM) w₀) (range J2) x)
  rw [hfd, det2_prodMapDiag]; norm_num

end SymmetryPhysics.Topology.GeometricBordism
