/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.ClosedDiskTwo
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.CircleDeRham

/-!
# Stokes' Theorem Witness on the Closed 2-Disk `D²`

Equips `ClosedDiskTwo` with an explicit oriented 3-chart atlas `closedDiskTwoOrientedAtlas`
(interior disk chart plus two antipodal stereographic radial collar charts), pulls back the
smooth angle 1-form `ω = x dy - y dx` from `ℝ²` to `D²` and `∂D²`, and proves:

- `disk_integralForm_extDeriv_angleForm`: `∫_{D²} d(x dy - y dx) = ∫_{D²} 2 dx dy = 2π`.
- `disk_stokes_two_pi`: `∫_{∂D²} i^*(x dy - y dx) = 2π` directly via `manifold_stokes_bundled`.
- `extDeriv_angleFormBdy`: `d(i^*(x dy - y dx)) = 0` on `∂D²`.
- `deRhamMk_angleFormBdy_ne_zero`: `[i^*(x dy - y dx)] ≠ 0` in `H¹_{dR}(∂D²)`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff MeasureTheory
open SymmetryPhysics.Topology.GeometricBordism.Generators
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

/-! ### 1. Linear Equivalence `ℝ¹ × ℝ¹ ≃ ℝ²` and Planar Determinant -/

private def prodFin1Equiv : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.2 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd) }
    { toFun := fun w ↦ (WithLp.toLp 2 (fun _ ↦ w 0), WithLp.toLp 2 (fun _ ↦ w 1))
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      cont := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ 0)).prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ 1)) }
    (fun p ↦ by
      refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; rfl) (by ext i; rw [Subsingleton.elim i 0]; rfl))
    (fun _ ↦ by ext i; fin_cases i <;> rfl)

private lemma measurePreserving_prodFin1Equiv : MeasurePreserving prodFin1Equiv volume volume := by
  let e1 : E₂ ≃ᵐ ℝ × ℝ := euclidFin1Equiv.prodCongr euclidFin1Equiv
  let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  let e3 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hcomp : (prodFin1Equiv : E₂ → EuclideanSpace ℝ (Fin 2)) = e3 ∘ e2 ∘ e1 := by
    ext p i; fin_cases i <;> rfl
  rw [hcomp]
  have h1 : MeasurePreserving e1 volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact volume_preserving_euclidFin1Equiv.prod volume_preserving_euclidFin1Equiv
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp ((MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.comp h1)

private lemma det_prodFin1Equiv_symm_comp (L : E₂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (prodFin1Equiv.symm.toContinuousLinearMap.comp L).det =
      cross2 (L (halfSpaceBasis 1 0)) (L (halfSpaceBasis 1 1)) := by
  let hb : Module.Basis (Fin 2) ℝ E₂ :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map prodFin1Equiv.symm.toLinearEquiv
  have hb0 : hb 0 = halfSpaceBasis 1 0 := by
    have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
    rw [h0, halfSpaceBasis_castSucc]
    refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [hb, prodFin1Equiv, stdBasis])
      (by ext i; rw [Subsingleton.elim i 0]; simp [hb, prodFin1Equiv])
  have hb1 : hb 1 = halfSpaceBasis 1 1 := by
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h1, halfSpaceBasis_last]
    refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [hb, prodFin1Equiv])
      (by ext i; rw [Subsingleton.elim i 0]; simp [hb, prodFin1Equiv, unitVec1])
  have hdet : (prodFin1Equiv.symm.toContinuousLinearMap.comp L).det =
      (LinearMap.toMatrix hb hb (prodFin1Equiv.symm.toContinuousLinearMap.comp L).toLinearMap).det :=
    (LinearMap.det_toMatrix hb _).symm
  rw [hdet, Matrix.det_fin_two]
  have hrepr : ∀ (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), hb.repr (prodFin1Equiv.symm w) i = w i := fun w i ↦ by
    simp [hb, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hb0, hb1, hrepr, cross2]; ring

/-! ### 2. Oriented 3-Chart Atlas on `ClosedDiskTwo` -/

private def collarEmb (v : SmoothSphere 1) (p : E₂) : EuclideanSpace ℝ (Fin 2) :=
  (1 - p.2 0) • sphereParam v p.1

private lemma hasFDerivAt_collarEmb (v : SmoothSphere 1) (p : E₂) :
    HasFDerivAt (collarEmb v)
      (((1 - p.2 0) • (fderiv ℝ (sphereParam v) p.1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) +
        (coordZeroCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).smulRight
          (-sphereParam v p.1)) p := by
  have ht : HasFDerivAt (fun q : E₂ ↦ 1 - q.2 0)
      (-(coordZeroCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) p := by
    have hsub := (hasFDerivAt_const (1 : ℝ) p).sub
      (coordZeroCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))
        (F := EuclideanSpace ℝ (Fin 1)) (p := p)))
    rwa [zero_sub] at hsub
  have hz : HasFDerivAt (fun q : E₂ ↦ sphereParam v q.1)
      ((fderiv ℝ (sphereParam v) p.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) p := by
    have hsp := hasFDerivAt_sphereParam v p.1
    have hsp' : HasFDerivAt (sphereParam v) (fderiv ℝ (sphereParam v) p.1) p.1 := by
      rwa [hsp.fderiv]
    exact hsp'.comp p hasFDerivAt_fst
  have hprod := ht.smul hz
  have hlin : (1 - p.2 0) • ((fderiv ℝ (sphereParam v) p.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) +
      (-(coordZeroCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))).smulRight
        (sphereParam v p.1) =
      (((1 - p.2 0) • (fderiv ℝ (sphereParam v) p.1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) +
        (coordZeroCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).smulRight
          (-sphereParam v p.1)) :=
    ContinuousLinearMap.ext fun w ↦ by ext i; simp [ContinuousLinearMap.smulRight_apply]
  rwa [hlin] at hprod

private lemma det_collarEmb_pos (v : SmoothSphere 1) {p : E₂} (h1 : p.2 0 < 1) :
    0 < ((collarSign v : ℤ) : ℝ) *
      (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (collarEmb v) p)).det := by
  rw [det_prodFin1Equiv_symm_comp, (hasFDerivAt_collarEmb v p).fderiv]
  let L : E₂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 - p.2 0) • (fderiv ℝ (sphereParam v) p.1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) +
    (coordZeroCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).smulRight
      (-sphereParam v p.1)
  have h0 : L (halfSpaceBasis 1 0) = (1 - p.2 0) • fderiv ℝ (sphereParam v) p.1 (stdBasis 1 0) := by
    have hidx : (0 : Fin 2) = Fin.castSucc 0 := rfl
    rw [hidx, halfSpaceBasis_castSucc]; simp [L, ContinuousLinearMap.smulRight_apply]
  have h1' : L (halfSpaceBasis 1 1) = -sphereParam v p.1 := by
    have hidx : (1 : Fin 2) = Fin.last 1 := rfl
    rw [hidx, halfSpaceBasis_last]; simp [L, ContinuousLinearMap.smulRight_apply, unitVec1]
  change 0 < ((collarSign v : ℤ) : ℝ) * cross2 (L (halfSpaceBasis 1 0)) (L (halfSpaceBasis 1 1))
  rw [h0, h1']
  have hcr : cross2 ((1 - p.2 0) • fderiv ℝ (sphereParam v) p.1 (stdBasis 1 0)) (-sphereParam v p.1) =
      (1 - p.2 0) * cross2 (sphereParam v p.1) (fderiv ℝ (sphereParam v) p.1 (stdBasis 1 0)) := by
    unfold cross2; simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  rw [hcr, cross2_sphereParam_deriv]
  have hcs := collarSign_mul_cross2 v
  have hd_pos : 0 < (p.1 0) ^ 2 + 4 := by positivity
  calc ((collarSign v : ℤ) : ℝ) * ((1 - p.2 0) * (-(4 / ((p.1 0) ^ 2 + 4)) * cross2 v.1 (collarOrthoVec v)))
      = -(1 - p.2 0) * (4 / ((p.1 0) ^ 2 + 4)) * (((collarSign v : ℤ) : ℝ) * cross2 v.1 (collarOrthoVec v)) := by ring
    _ = (1 - p.2 0) * (4 / ((p.1 0) ^ 2 + 4)) := by rw [hcs]; ring
    _ > 0 := mul_pos (by linarith) (div_pos (by norm_num) hd_pos)

private def diskCoverChart : Fin 3 →
    OpenPartialHomeomorph ClosedDiskTwo (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
  | 0 => diskIntChart
  | 1 => diskCollarChart (sphereCoverChart 0)
  | 2 => diskCollarChart (sphereCoverChart 1)

private def diskCoverSign : Fin 3 → ℤˣ
  | 0 => 1
  | 1 => collarSign (sphereBasePt 0)
  | 2 => collarSign (sphereBasePt 1)

private def diskCoverEmb : Fin 3 → E₂ → EuclideanSpace ℝ (Fin 2)
  | 0 => fun p ↦ WithLp.toLp 2 ![p.1 0, p.2 0 - 2]
  | 1 => collarEmb (sphereBasePt 0)
  | 2 => collarEmb (sphereBasePt 1)

private lemma diskCoverChart_mem_atlas (i : Fin 3) :
    diskCoverChart i ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) ClosedDiskTwo := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr ⟨sphereCoverChart 0, ⟨sphereBasePt 0, rfl⟩, rfl⟩
  · exact Or.inr ⟨sphereCoverChart 1, ⟨sphereBasePt 1, rfl⟩, rfl⟩

private lemma diskCoverEmb_eq_val (i : Fin 3) {p : E₂}
    (hp : p ∈ ((diskCoverChart i).extend ((𝓡 1).prod (𝓡∂ 1))).target) :
    (((diskCoverChart i).extend ((𝓡 1).prod (𝓡∂ 1))).symm p).1 = diskCoverEmb i p := by
  let J := (𝓡 1).prod (𝓡∂ 1)
  have h0 : 0 ≤ p.2 0 := (mem_halfPosSet_iff p).mp ((diskCoverChart i).extend_target_subset_range hp)
  have hsymm : J.symm p = (p.1, ⟨p.2, h0⟩) := J.left_inv (p.1, ⟨p.2, h0⟩)
  fin_cases i
  · have hlt : (p.1 0) ^ 2 + (p.2 0 - 2) ^ 2 < 1 := by
      have ht : J.symm p ∈ diskIntChart.target := hp.2; rwa [hsymm] at ht
    have hnorm : ‖diskCoverEmb 0 p‖ ≤ 1 := by
      have hsq : ‖diskCoverEmb 0 p‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, diskCoverEmb] using hlt
      nlinarith [norm_nonneg (diskCoverEmb 0 p)]
    change (diskIntChart.symm (J.symm p)).1 = diskCoverEmb 0 p
    rw [hsymm]; change (if h : ‖diskCoverEmb 0 p‖ ≤ 1 then (⟨diskCoverEmb 0 p, _⟩ : ClosedDiskTwo) else _).1 = _
    rw [dif_pos hnorm]
  · have h1 : p.2 0 < 1 := by
      have ht : J.symm p ∈ (diskCollarChart (sphereCoverChart 0)).target := hp.2
      rw [hsymm] at ht; exact ht.2
    change (max (min (1 - (J.symm p).2.1 0) 1) 0) •
      ((sphereCoverChart 0).symm (J.symm p).1 : EuclideanSpace ℝ (Fin 2)) = collarEmb (sphereBasePt 0) p
    rw [hsymm, min_eq_left (by linarith), max_eq_left (by linarith)]
    dsimp only [collarEmb, sphereCoverChart]; rw [sphereParam_eq_val]
  · have h1 : p.2 0 < 1 := by
      have ht : J.symm p ∈ (diskCollarChart (sphereCoverChart 1)).target := hp.2
      rw [hsymm] at ht; exact ht.2
    change (max (min (1 - (J.symm p).2.1 0) 1) 0) •
      ((sphereCoverChart 1).symm (J.symm p).1 : EuclideanSpace ℝ (Fin 2)) = collarEmb (sphereBasePt 1) p
    rw [hsymm, min_eq_left (by linarith), max_eq_left (by linarith)]
    dsimp only [collarEmb, sphereCoverChart]; rw [sphereParam_eq_val]

private lemma diskCoverEmb_diff (i : Fin 3) (p : E₂) : DifferentiableAt ℝ (diskCoverEmb i) p := by
  fin_cases i
  · have h : diskCoverEmb 0 = fun q ↦ prodFin1Equiv q - WithLp.toLp 2 ![0, (2 : ℝ)] := by
      ext q j; fin_cases j <;> simp [diskCoverEmb, prodFin1Equiv]
    exact (h ▸ (prodFin1Equiv.hasFDerivAt.sub_const _)).differentiableAt
  · exact (hasFDerivAt_collarEmb (sphereBasePt 0) p).differentiableAt
  · exact (hasFDerivAt_collarEmb (sphereBasePt 1) p).differentiableAt

private lemma diskCoverEmb_det_pos (i : Fin 3) {p : E₂}
    (hp : p ∈ ((diskCoverChart i).extend ((𝓡 1).prod (𝓡∂ 1))).target) :
    0 < ((diskCoverSign i : ℤ) : ℝ) *
      (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).det := by
  let J := (𝓡 1).prod (𝓡∂ 1)
  have h0 : 0 ≤ p.2 0 := (mem_halfPosSet_iff p).mp ((diskCoverChart i).extend_target_subset_range hp)
  have hsymm : J.symm p = (p.1, ⟨p.2, h0⟩) := J.left_inv (p.1, ⟨p.2, h0⟩)
  fin_cases i
  · have h1 : diskCoverEmb 0 = fun q ↦ prodFin1Equiv q - WithLp.toLp 2 ![0, (2 : ℝ)] := by
      ext q j; fin_cases j <;> simp [diskCoverEmb, prodFin1Equiv]
    have hfd : fderiv ℝ (diskCoverEmb 0) p = prodFin1Equiv.toContinuousLinearMap :=
      (h1 ▸ (prodFin1Equiv.hasFDerivAt.sub_const _)).fderiv
    change 0 < ((diskCoverSign 0 : ℤ) : ℝ) *
      (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb 0) p)).det
    rw [hfd]
    have hcomp : prodFin1Equiv.symm.toContinuousLinearMap.comp prodFin1Equiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E₂ := ContinuousLinearMap.ext fun x ↦ prodFin1Equiv.symm_apply_apply x
    rw [hcomp]; change 0 < ((1 : ℤˣ) : ℤ) * (LinearMap.id (R := ℝ) (M := E₂)).det
    rw [LinearMap.det_id]; norm_num
  · have h1 : p.2 0 < 1 := by
      have ht : J.symm p ∈ (diskCollarChart (sphereCoverChart 0)).target := hp.2
      rw [hsymm] at ht; exact ht.2
    exact det_collarEmb_pos (sphereBasePt 0) h1
  · have h1 : p.2 0 < 1 := by
      have ht : J.symm p ∈ (diskCollarChart (sphereCoverChart 1)).target := hp.2
      rw [hsymm] at ht; exact ht.2
    exact det_collarEmb_pos (sphereBasePt 1) h1

/-- Explicit oriented 3-chart atlas on `ClosedDiskTwo`. -/
def closedDiskTwoOrientedAtlas : OrientedAtlas ((𝓡 1).prod (𝓡∂ 1)) ClosedDiskTwo where
  ι := Fin 3
  chart := diskCoverChart
  mem_atlas := diskCoverChart_mem_atlas
  covers w := by
    by_cases h : ‖w.1‖ < 1
    · exact ⟨0, h⟩
    · have hpos : 0 < ‖w.1‖ := by linarith [mem_closedBall_zero_iff.mp w.2]
      have hcov : ∃ j : Fin 2, normalizeDisk w ∈ (sphereCoverChart j).source :=
        smoothSphereOneOrientedAtlas.covers (normalizeDisk w)
      rcases hcov with ⟨j, hj⟩
      fin_cases j
      · exact ⟨1, hpos, hj⟩
      · exact ⟨2, hpos, hj⟩
  sign := diskCoverSign
  oriented i j p hp := by
    let J := (𝓡 1).prod (𝓡∂ 1)
    let τ := J.extendCoordChange (diskCoverChart i) (diskCoverChart j)
    have hp_i : p ∈ ((diskCoverChart i).extend J).target := hp.1
    have hp_j : τ p ∈ ((diskCoverChart j).extend J).target := (τ.mapsTo hp).1
    have hw_i : ((diskCoverChart i).extend J).symm p ∈ (diskCoverChart i).source := by
      have := ((diskCoverChart i).extend J).map_target hp_i; rwa [(diskCoverChart i).extend_source] at this
    have hw_j : ((diskCoverChart i).extend J).symm p ∈ (diskCoverChart j).source := by
      have := hp.2; rwa [(diskCoverChart j).extend_source] at this
    have hnhds : τ.source ∈ 𝓝[halfPosSet 1] p :=
      ((diskCoverChart i).extend J).right_inv hp_i ▸ J.extendCoordChange_source_mem_nhdsWithin' hw_i hw_j
    have hτ_diff : HasFDerivWithinAt τ (fderivWithin ℝ τ (halfPosSet 1) p) (halfPosSet 1) p :=
      (((J.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (diskCoverChart_mem_atlas i))
        (IsManifold.subset_maximalAtlas (diskCoverChart_mem_atlas j))).differentiableOn
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) p hp).mono_of_mem_nhdsWithin hnhds).hasFDerivWithinAt
    have hcomp_eq : (diskCoverEmb j ∘ τ) =ᶠ[𝓝[halfPosSet 1] p] diskCoverEmb i := by
      filter_upwards [hnhds] with q hq
      rw [Function.comp_apply, ← diskCoverEmb_eq_val j (τ.mapsTo hq).1, ← diskCoverEmb_eq_val i hq.1]
      congr 1; exact ((diskCoverChart j).extend J).left_inv hq.2
    have hcomp_pt : (diskCoverEmb j ∘ τ) p = diskCoverEmb i p := by
      rw [Function.comp_apply, ← diskCoverEmb_eq_val j hp_j, ← diskCoverEmb_eq_val i hp_i]
      congr 1; exact ((diskCoverChart j).extend J).left_inv hp.2
    have hchain : (fderiv ℝ (diskCoverEmb j) (τ p)).comp (fderivWithin ℝ τ (halfPosSet 1) p) =
        fderiv ℝ (diskCoverEmb i) p := by
      have h1 : HasFDerivWithinAt (diskCoverEmb i)
          ((fderiv ℝ (diskCoverEmb j) (τ p)).comp (fderivWithin ℝ τ (halfPosSet 1) p)) (halfPosSet 1) p :=
        ((diskCoverEmb_diff j (τ p)).hasFDerivAt.comp_hasFDerivWithinAt p hτ_diff).congr_of_eventuallyEq
          hcomp_eq.symm hcomp_pt.symm
      have huniq := J.uniqueDiffOn p ((diskCoverChart i).extend_target_subset_range hp_i)
      rw [← h1.fderivWithin huniq, (diskCoverEmb_diff i p).hasFDerivAt.hasFDerivWithinAt.fderivWithin huniq]
    have hdet_eq : (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb j) (τ p))).det *
        (fderivWithin ℝ τ (halfPosSet 1) p).det =
        (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).det := by
      rw [← hchain, ← ContinuousLinearMap.comp_assoc]; exact (LinearMap.det_comp _ _).symm
    have hi_pos := diskCoverEmb_det_pos i hp_i
    have hj_pos := diskCoverEmb_det_pos j hp_j
    have hjsq : ((diskCoverSign j : ℤ) : ℝ) * ((diskCoverSign j : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (diskCoverSign j) with h | h <;> simp [h]
    have hmul : (((diskCoverSign j : ℤ) : ℝ) *
        (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb j) (τ p))).det) *
        (((diskCoverSign i : ℤ) : ℝ) * ((diskCoverSign j : ℤ) : ℝ) * (fderivWithin ℝ τ (halfPosSet 1) p).det) =
        ((diskCoverSign i : ℤ) : ℝ) * (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).det := by
      calc _ = (((diskCoverSign j : ℤ) : ℝ) * ((diskCoverSign j : ℤ) : ℝ)) * ((diskCoverSign i : ℤ) : ℝ) *
              ((prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb j) (τ p))).det *
                (fderivWithin ℝ τ (halfPosSet 1) p).det) := by ring
        _ = _ := by rw [hjsq, hdet_eq, one_mul]
    exact pos_of_mul_pos_right (hmul.symm ▸ hi_pos) hj_pos.le

/-- `ClosedDiskTwo` packaged as a compact oriented 2-manifold with boundary. -/
def closedDiskTwoOriented : OrientedCompactManifoldWithBoundary 1 where
  carrier := ClosedDiskTwo
  orientedAtlas := closedDiskTwoOrientedAtlas

private lemma contDiff_collarEmb (v : SmoothSphere 1) : ContDiff ℝ ∞ (collarEmb v) := by
  have h1 : ContDiff ℝ ∞ (fun q : E₂ ↦ q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : E₂ ↦ 1 - q.2 0) :=
    (contDiff_const (c := (1 : ℝ))).sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)
  have hd : ∀ q : E₂, (q.1 0) ^ 2 + 4 ≠ 0 := fun q ↦ by positivity
  exact h2.smul ((((contDiff_const.mul h1).div ((h1.pow 2).add contDiff_const) hd).smul contDiff_const).add
    ((((h1.pow 2).sub contDiff_const).div ((h1.pow 2).add contDiff_const) hd).smul contDiff_const))

/-- Smoothness of the inclusion `ClosedDiskTwo ↪ ℝ²`. -/
theorem contMDiff_closedDiskTwo_val :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) := by
  let J := (𝓡 1).prod (𝓡∂ 1)
  intro w
  have hcov : ∃ i : Fin 3, w ∈ (diskCoverChart i).source := closedDiskTwoOrientedAtlas.covers w
  rcases hcov with ⟨i, hi⟩
  have hsm : ContDiff ℝ ∞ (diskCoverEmb i) := by
    fin_cases i
    · have h : diskCoverEmb 0 = fun q ↦ prodFin1Equiv q - WithLp.toLp 2 ![0, (2 : ℝ)] := by
        ext q j; fin_cases j <;> simp [diskCoverEmb, prodFin1Equiv]
      change ContDiff ℝ ∞ (diskCoverEmb 0); rw [h]; exact prodFin1Equiv.contDiff.sub contDiff_const
    · exact contDiff_collarEmb (sphereBasePt 0)
    · exact contDiff_collarEmb (sphereBasePt 1)
  have hrefl : OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)) ∈ atlas _ (EuclideanSpace ℝ (Fin 2)) := by
    simp [atlas]
  have hon : ContMDiffOn J (𝓡 2) ∞ (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) (diskCoverChart i).source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (IsManifold.subset_maximalAtlas (diskCoverChart_mem_atlas i))
      (IsManifold.subset_maximalAtlas hrefl) (subset_refl _) (fun _ _ ↦ mem_univ _)]
    refine hsm.contDiffOn.congr ?_
    rintro p ⟨x, hx, rfl⟩
    exact diskCoverEmb_eq_val i (((diskCoverChart i).extend J).map_source (by rwa [(diskCoverChart i).extend_source]))
  exact (hon w hi).contMDiffAt ((diskCoverChart i).open_source.mem_nhds hi)

/-! ### 3. Stokes' Theorem on `D²`: `∫_{∂D²} (x dy - y dx) = ∫_{D²} d(x dy - y dx) = 2π` -/

/-- Pullback of `x dy - y dx` to `ClosedDiskTwo`. -/
def angleFormDisk : DiffForm ((𝓡 1).prod (𝓡∂ 1)) ClosedDiskTwo 1 :=
  pullbackForm (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) contMDiff_closedDiskTwo_val angleFormR2

/-- Restriction of the angle 1-form to the manifold boundary `∂ClosedDiskTwo`. -/
def angleFormBdy : DiffForm (𝓡 1) (((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo) 1 :=
  pullbackForm (boundaryIncl closedDiskTwoOriented) contMDiff_boundary_val angleFormDisk

/-- The angle 1-form on `∂D²` is closed (`d(i^* ω) = 0`). -/
theorem extDeriv_angleFormBdy : extDeriv angleFormBdy = 0 :=
  diffForm_two_eq_zero_of_dim_one (extDeriv angleFormBdy)

/-- Computing `∫_{D²} d(x dy - y dx) = ∫_{D²} 2 dx dy = 2π`. -/
theorem disk_integralForm_extDeriv_angleForm :
    integralFormW closedDiskTwoOriented (extDeriv angleFormDisk) = 2 * Real.pi := by
  let J := (𝓡 1).prod (𝓡∂ 1)
  let ρ : SmoothPartitionOfUnity (Fin 3) J ClosedDiskTwo Set.univ :=
    Classical.choose (exists_pou_subordinate J closedDiskTwoOrientedAtlas)
  have hρ := Classical.choose_spec (exists_pou_subordinate J closedDiskTwoOrientedAtlas)
  change integralForm J (halfSpaceBasis 1) closedDiskTwoOrientedAtlas (extDeriv angleFormDisk) = _
  rw [integralForm_eq_withPOU J (halfSpaceBasis 1) (isClosed_halfPosSet 1)
    closedDiskTwoOrientedAtlas ρ hρ (extDeriv angleFormDisk)]
  unfold integralFormWithPOU
  change ∑ᶠ i : Fin 3, chartIntegral J (halfSpaceBasis 1) (diskCoverChart i) (diskCoverSign i)
      (DiffForm.smulFun (ρ i) (extDeriv angleFormDisk)) = _
  rw [finsum_eq_sum_of_fintype]
  have hpb_ext : extDeriv angleFormDisk =
      pullbackForm (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2))
        contMDiff_closedDiskTwo_val (extDeriv angleFormR2) :=
    (pullbackForm_extDeriv Subtype.val contMDiff_closedDiskTwo_val angleFormR2).symm
  have hrefl : OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)) ∈ atlas _ (EuclideanSpace ℝ (Fin 2)) := by
    simp [atlas]
  have hterm : ∀ i : Fin 3,
      chartIntegral J (halfSpaceBasis 1) (diskCoverChart i) (diskCoverSign i)
        (DiffForm.smulFun (ρ i) (extDeriv angleFormDisk)) =
      ∫ w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        if hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then 2 * ρ i ⟨w, hw⟩ else 0 := by
    intro i
    let e := diskCoverChart i; let s := (e.extend J).target
    have hs_meas : MeasurableSet s := measurableSet_extend_target J (isClosed_halfPosSet 1) e
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := diskCoverEmb i ∘ prodFin1Equiv.symm
    let U : Set (EuclideanSpace ℝ (Fin 2)) := prodFin1Equiv '' s
    have hU_meas : MeasurableSet U :=
      prodFin1Equiv.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hs_meas
    have hU_pre : prodFin1Equiv ⁻¹' U = s := by ext p; simp [U]
    have hval_on : ∀ p ∈ s,
        ((diskCoverSign i : ℤ) : ℝ) *
          (formInChart J (DiffForm.smulFun (ρ i) (extDeriv angleFormDisk)) e p) (halfSpaceBasis 1) =
        |(fderiv ℝ f (prodFin1Equiv p)).det| *
          (if hw : f (prodFin1Equiv p) ∈ Metric.closedBall 0 1 then 2 * ρ i ⟨f (prodFin1Equiv p), hw⟩ else 0) := by
      intro p hp
      have hpb := formInChart_pullback_eq (e₁ := e) (e₂ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)))
        (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2))
        contMDiff_closedDiskTwo_val (extDeriv angleFormR2)
        (IsManifold.subset_maximalAtlas (diskCoverChart_mem_atlas i))
        (IsManifold.subset_maximalAtlas hrefl) hp (mem_univ _)
      have hnhds : s ∈ 𝓝[halfPosSet 1] p := by
        have hw : (e.extend J).symm p ∈ e.source := by
          have := (e.extend J).map_target hp; rwa [e.extend_source] at this
        exact (e.extend J).right_inv hp ▸ e.extend_target_mem_nhdsWithin hw
      have hF_ev : (((OpenPartialHomeomorph.refl _).extend (𝓡 2)) ∘ Subtype.val ∘ (e.extend J).symm) =ᶠ[𝓝[halfPosSet 1] p]
          diskCoverEmb i := by filter_upwards [hnhds] with q hq; exact diskCoverEmb_eq_val i hq
      have hF_fd : fderivWithin ℝ (((OpenPartialHomeomorph.refl _).extend (𝓡 2)) ∘ Subtype.val ∘ (e.extend J).symm)
          (halfPosSet 1) p = fderiv ℝ (diskCoverEmb i) p := by
        rw [hF_ev.fderivWithin_eq (diskCoverEmb_eq_val i hp)]
        exact (diskCoverEmb_diff i p).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (J.uniqueDiffOn p (e.extend_target_subset_range hp))
      have hform : (formInChart J (extDeriv angleFormDisk) e p) (halfSpaceBasis 1) =
          2 * (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).det := by
        rw [hpb_ext]
        have hpb' : formInChart J (pullbackForm Subtype.val contMDiff_closedDiskTwo_val (extDeriv angleFormR2)) e p =
            (formInChart (𝓡 2) (extDeriv angleFormR2) (OpenPartialHomeomorph.refl _)
              ((((OpenPartialHomeomorph.refl _).extend (𝓡 2)) ∘ Subtype.val ∘ (e.extend J).symm) p)).compContinuousLinearMap
              (fderivWithin ℝ (((OpenPartialHomeomorph.refl _).extend (𝓡 2)) ∘ Subtype.val ∘ (e.extend J).symm)
                (halfPosSet 1) p) := hpb
        rw [hpb', hF_fd, formInChart_refl_euclid, det_prodFin1Equiv_symm_comp]
        exact extDeriv_angleFormR2_apply _ _
      have hdet_f : (fderiv ℝ f (prodFin1Equiv p)).det =
          (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).det := by
        have hfd_p : HasFDerivAt (diskCoverEmb i) (fderiv ℝ (diskCoverEmb i) p) (prodFin1Equiv.symm (prodFin1Equiv p)) := by
          rw [prodFin1Equiv.symm_apply_apply]; exact (diskCoverEmb_diff i p).hasFDerivAt
        have hfd_f : fderiv ℝ f (prodFin1Equiv p) =
            (fderiv ℝ (diskCoverEmb i) p).comp prodFin1Equiv.symm.toContinuousLinearMap :=
          (hfd_p.comp (prodFin1Equiv p) prodFin1Equiv.symm.hasFDerivAt).fderiv
        rw [hfd_f]
        have hconj : (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).toLinearMap =
            prodFin1Equiv.symm.toLinearEquiv.toLinearMap.comp
              (((fderiv ℝ (diskCoverEmb i) p).comp prodFin1Equiv.symm.toContinuousLinearMap).toLinearMap.comp
                prodFin1Equiv.symm.toLinearEquiv.symm.toLinearMap) :=
          LinearMap.ext fun v ↦ by simp
        change ((fderiv ℝ (diskCoverEmb i) p).comp prodFin1Equiv.symm.toContinuousLinearMap).toLinearMap.det =
          (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).toLinearMap.det
        rw [hconj, LinearMap.det_conj]
      have habs : |(fderiv ℝ f (prodFin1Equiv p)).det| =
          ((diskCoverSign i : ℤ) : ℝ) * (prodFin1Equiv.symm.toContinuousLinearMap.comp (fderiv ℝ (diskCoverEmb i) p)).det := by
        rw [hdet_f]
        have h1 := abs_of_pos (diskCoverEmb_det_pos i hp); rw [abs_mul] at h1
        have hunit : |((diskCoverSign i : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (diskCoverSign i) with h | h <;> simp [h]
        rwa [hunit, one_mul] at h1
      have hfp : f (prodFin1Equiv p) = ((e.extend J).symm p).1 := by
        simp only [f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]; exact (diskCoverEmb_eq_val i hp).symm
      have hmem_ball : f (prodFin1Equiv p) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        hfp ▸ ((e.extend J).symm p).2
      rw [dif_pos hmem_ball, habs, show (⟨f (prodFin1Equiv p), hmem_ball⟩ : ClosedDiskTwo) = (e.extend J).symm p from Subtype.ext hfp]
      change ((diskCoverSign i : ℤ) : ℝ) * (ρ i ((e.extend J).symm p) *
        (formInChart J (extDeriv angleFormDisk) e p) (halfSpaceBasis 1)) = _
      rw [hform]; ring
    simp only [chartIntegral]
    rw [← integral_const_mul, setIntegral_congr_fun hs_meas hval_on, ← hU_pre,
      measurePreserving_prodFin1Equiv.setIntegral_preimage_emb
        prodFin1Equiv.toHomeomorph.isClosedEmbedding.measurableEmbedding
        (fun x ↦ |(fderiv ℝ f x).det| * (if hw : f x ∈ Metric.closedBall 0 1 then 2 * ρ i ⟨f x, hw⟩ else 0)) U]
    have hf_diff : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := fun x _ ↦
      (((diskCoverEmb_diff i (prodFin1Equiv.symm x)).hasFDerivAt.comp x
        prodFin1Equiv.symm.hasFDerivAt).differentiableAt.hasFDerivAt).hasFDerivWithinAt
    have hf_inj : InjOn f U := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
      have hp' : f (prodFin1Equiv p) = ((e.extend J).symm p).1 := by
        simp only [f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]; exact (diskCoverEmb_eq_val i hp).symm
      have hq' : f (prodFin1Equiv q) = ((e.extend J).symm q).1 := by
        simp only [f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]; exact (diskCoverEmb_eq_val i hq).symm
      rw [hp', hq'] at heq
      have hpq : p = q := by rw [← (e.extend J).right_inv hp, ← (e.extend J).right_inv hq, Subtype.ext heq]
      exact congrArg prodFin1Equiv hpq
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas hf_diff hf_inj
      (fun w ↦ if hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then 2 * ρ i ⟨w, hw⟩ else 0)
    simp only [smul_eq_mul] at hcov; rw [← hcov]
    have himg_sub : f '' U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hfp : f (prodFin1Equiv p) = ((e.extend J).symm p).1 := by
        simp only [f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]; exact (diskCoverEmb_eq_val i hp).symm
      exact hfp ▸ ((e.extend J).symm p).2
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_closedBall.nullMeasurableSet himg_sub
      (Filter.Eventually.of_forall fun w ⟨hw_ball, hw_not⟩ ↦ ?_)).symm
    rw [dif_pos hw_ball]
    have hnot_src : (⟨w, hw_ball⟩ : ClosedDiskTwo) ∉ e.source := fun hmem ↦ by
      apply hw_not
      refine ⟨prodFin1Equiv (e.extend J ⟨w, hw_ball⟩),
        ⟨e.extend J ⟨w, hw_ball⟩, (e.extend J).map_source (by rwa [e.extend_source]), rfl⟩, ?_⟩
      simp only [f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      rw [← diskCoverEmb_eq_val i ((e.extend J).map_source (by rwa [e.extend_source])),
        (e.extend J).left_inv (by rwa [e.extend_source])]
    have hρ0 : ρ i ⟨w, hw_ball⟩ = 0 := by by_contra hne0; exact hnot_src (hρ i (subset_tsupport _ hne0))
    rw [hρ0, mul_zero]
  have hint_ball : ∀ i : Fin 3, IntegrableOn
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ if hw : w ∈ Metric.closedBall 0 1 then 2 * ρ i ⟨w, hw⟩ else 0)
      (Metric.closedBall 0 1) volume := fun i ↦ by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_const.mul (ρ i).2.continuous).congr fun ⟨w, hw⟩ ↦ by
      change _ = if hw : w ∈ Metric.closedBall 0 1 then 2 * ρ i ⟨w, hw⟩ else 0; rw [dif_pos hw]; rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← integral_finsetSum _ (fun i _ ↦ hint_ball i)]
  have hsum2 : EqOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin 3, if hw : w ∈ Metric.closedBall 0 1 then 2 * ρ i ⟨w, hw⟩ else 0)
      (fun _ ↦ (2 : ℝ)) (Metric.closedBall 0 1) := fun w hw ↦ by
    simp only [dif_pos hw, ← Finset.mul_sum]
    have h1 := ρ.sum_eq_one (x := (⟨w, hw⟩ : ClosedDiskTwo)) (mem_univ _)
    rw [finsum_eq_sum_of_fintype] at h1; rw [h1, mul_one]
  rw [setIntegral_congr_fun measurableSet_closedBall hsum2, setIntegral_const, smul_eq_mul,
    Measure.real, EuclideanSpace.volume_closedBall_fin_two]
  norm_num [ENNReal.toReal_ofReal Real.pi_nonneg]; ring

/-- Stokes' theorem on `D²`: `∫_{∂D²} (x dy - y dx) = ∫_{D²} d(x dy - y dx) = 2π`. -/
theorem disk_stokes_two_pi :
    integralForm (𝓡 1) (stdBasis 1) (boundaryOrientedAtlas closedDiskTwoOrientedAtlas) angleFormBdy =
      2 * Real.pi := by
  change integralForm (𝓡 1) (stdBasis 1) (boundaryOrientedAtlas closedDiskTwoOrientedAtlas)
    (pullbackForm (Subtype.val : ((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo → ClosedDiskTwo)
      contMDiff_boundary_val angleFormDisk) = 2 * Real.pi
  rw [← manifold_stokes_theorem closedDiskTwoOrientedAtlas angleFormDisk]
  exact disk_integralForm_extDeriv_angleForm

/-- The boundary angle 1-form defines a nonzero class in `H¹_{dR}(∂D²)`. -/
theorem deRhamMk_angleFormBdy_ne_zero :
    deRhamMk (𝓡 1) (((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo) angleFormBdy extDeriv_angleFormBdy ≠ 0 := by
  let O := boundaryOrientedAtlas closedDiskTwoOrientedAtlas
  have hne : integralForm (𝓡 1) (stdBasis 1) O angleFormBdy ≠ 0 := by
    rw [show O = boundaryOrientedAtlas closedDiskTwoOrientedAtlas from rfl, disk_stokes_two_pi]; positivity
  let hc : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo) :=
    instChartedSpaceBoundary
  let hm : IsManifold (𝓡 1) ∞ (((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo) :=
    instIsManifoldBoundary
  let hcp : CompactSpace (((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo) :=
    instCompactSpaceBoundary
  exact @deRhamMk_ne_zero_of_integral_ne_zero 0 (((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo) _ hc hm hcp _
    O angleFormBdy extDeriv_angleFormBdy hne

end SymmetryPhysics.Topology.GeometricBordism
