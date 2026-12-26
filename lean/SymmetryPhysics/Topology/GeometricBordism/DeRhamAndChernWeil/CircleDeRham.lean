/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ManifoldStokes

/-!
# Oriented Atlas and Nontrivial First de Rham Cohomology of `S¹`

Constructs an explicit oriented 2-chart atlas `smoothSphereOneOrientedAtlas` on `SmoothSphere 1`
using antipodal stereographic projections, defines the smooth angle 1-form `angleFormSphere`
(`dθ = x dy - y dx` restricted to `S¹ ↪ ℝ²`), proves `d(dθ) = 0` and
`0 < integralForm (𝓡 1) (stdBasis 1) smoothSphereOneOrientedAtlas angleFormSphere`, and applies
`deRhamMk_ne_zero_of_integral_ne_zero` to establish
`Nontrivial (DeRhamCohomology (𝓡 1) (SmoothSphere 1) 1)`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff MeasureTheory
open SymmetryPhysics.Topology.GeometricBordism.Generators
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Planar Cross Product and Stereographic Parameterization of `S¹` -/

/-- 2D signed cross product (determinant) `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def cross2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Unit vector orthogonal to `v ∈ S¹` used by Mathlib's stereographic chart `stereographic' 1 v`. -/
def collarOrthoVec (v : SmoothSphere 1) : EuclideanSpace ℝ (Fin 2) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
    (ne_zero_of_mem_unit_sphere v)) 0 : EuclideanSpace ℝ (Fin 2))

lemma norm_collarOrthoVec (v : SmoothSphere 1) : ‖collarOrthoVec v‖ = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  exact ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
    (ne_zero_of_mem_unit_sphere v)).orthonormal.1 0)

lemma cross2_collarOrthoVec_sq (v : SmoothSphere 1) : (cross2 v.1 (collarOrthoVec v)) ^ 2 = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hv : (v.1 0) ^ 2 + (v.1 1) ^ 2 = 1 := by
    have h1 : ‖v.1‖ = 1 := norm_eq_of_mem_sphere v
    have h2 : (v.1 0) ^ 2 + (v.1 1) ^ 2 = ‖v.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [h2, h1, one_pow]
  have hu : (collarOrthoVec v 0) ^ 2 + (collarOrthoVec v 1) ^ 2 = 1 := by
    have h1 : ‖collarOrthoVec v‖ = 1 := norm_collarOrthoVec v
    have h2 : (collarOrthoVec v 0) ^ 2 + (collarOrthoVec v 1) ^ 2 = ‖collarOrthoVec v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [h2, h1, one_pow]
  have horth : v.1 0 * collarOrthoVec v 0 + v.1 1 * collarOrthoVec v 1 = 0 := by
    have hmem := ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
      (ne_zero_of_mem_unit_sphere v)) 0).2
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, Fin.sum_univ_two, mul_comm, collarOrthoVec] using h
  unfold cross2; nlinarith [sq (v.1 0 * collarOrthoVec v 0 + v.1 1 * collarOrthoVec v 1)]

/-- Orientation sign `±1` assigned to the stereographic chart at `v ∈ S¹`. -/
def collarSign (v : SmoothSphere 1) : ℤˣ :=
  if 0 < cross2 v.1 (collarOrthoVec v) then -1 else 1

lemma collarSign_mul_cross2 (v : SmoothSphere 1) :
    ((collarSign v : ℤ) : ℝ) * cross2 v.1 (collarOrthoVec v) = -1 := by
  rcases sq_eq_one_iff.mp (cross2_collarOrthoVec_sq v) with h | h <;> simp [collarSign, h]

/-- Explicit stereographic parameterization `ℝ¹ → ℝ²` of `S¹ \ {v}`. -/
def sphereParam (v : SmoothSphere 1) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  let s := x 0
  (4 * s / (s ^ 2 + 4)) • collarOrthoVec v + ((s ^ 2 - 4) / (s ^ 2 + 4)) • v.1

lemma sphereParam_eq_val (v : SmoothSphere 1) (x : EuclideanSpace ℝ (Fin 1)) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    ((stereographic' 1 v).symm x : EuclideanSpace ℝ (Fin 2)) = sphereParam v x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  rw [stereographic'_symm_apply]
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1 (ne_zero_of_mem_unit_sphere v)
  have hUsymm : (b.repr.symm x : EuclideanSpace ℝ (Fin 2)) = (x 0) • collarOrthoVec v := by
    have h1' : b.repr.symm x = (x 0) • b 0 := by
      have hx : x = (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; rw [Subsingleton.elim i 0]; simp
      conv_lhs => rw [hx, map_smul]
      congr 1; exact b.repr_symm_single 0
    exact congrArg Subtype.val h1'
  have hnorm : ‖(b.repr.symm x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (x 0) ^ 2 := by
    rw [hUsymm, norm_smul, Real.norm_eq_abs, norm_collarOrthoVec, mul_one, sq_abs]
  dsimp only; rw [hnorm, hUsymm]
  simp only [sphereParam, smul_smul, div_eq_inv_mul]

lemma hasFDerivAt_sphereParam (v : SmoothSphere 1) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (sphereParam v)
      (coordZeroCLM.smulRight
        ((4 * (4 - (x 0) ^ 2) / ((x 0) ^ 2 + 4) ^ 2) • collarOrthoVec v +
          (16 * (x 0) / ((x 0) ^ 2 + 4) ^ 2) • v.1)) x := by
  set s := x 0
  have hd_ne : s ^ 2 + 4 ≠ 0 := by positivity
  have hb : HasDerivAt (fun r : ℝ ↦ 4 * r / (r ^ 2 + 4)) (4 * (4 - s ^ 2) / (s ^ 2 + 4) ^ 2) s := by
    have h1 := ((hasDerivAt_id s).const_mul 4).div ((hasDerivAt_pow 2 s).add_const 4) hd_ne
    have hval : (4 * 1 * (s ^ 2 + 4) - 4 * s * (↑(2 : ℕ) * s ^ (2 - 1))) / (s ^ 2 + 4) ^ 2 =
        4 * (4 - s ^ 2) / (s ^ 2 + 4) ^ 2 := by norm_num; ring
    change HasDerivAt ((fun r : ℝ ↦ 4 * r) / fun r ↦ r ^ 2 + 4) _ s
    simpa only [id_eq, hval] using h1
  have ha : HasDerivAt (fun r : ℝ ↦ (r ^ 2 - 4) / (r ^ 2 + 4)) (16 * s / (s ^ 2 + 4) ^ 2) s := by
    have h1 := ((hasDerivAt_pow 2 s).sub_const 4).div ((hasDerivAt_pow 2 s).add_const 4) hd_ne
    have hval : (↑(2 : ℕ) * s ^ (2 - 1) * (s ^ 2 + 4) - (s ^ 2 - 4) * (↑(2 : ℕ) * s ^ (2 - 1))) / (s ^ 2 + 4) ^ 2 =
        16 * s / (s ^ 2 + 4) ^ 2 := by norm_num; ring
    change HasDerivAt ((fun r : ℝ ↦ r ^ 2 - 4) / fun r ↦ r ^ 2 + 4) _ s
    simpa only [hval] using h1
  have h := ((hb.hasFDerivAt.comp x coordZeroCLM.hasFDerivAt).smul_const (collarOrthoVec v)).add
    ((ha.hasFDerivAt.comp x coordZeroCLM.hasFDerivAt).smul_const v.1)
  have hlin :
      (((ContinuousLinearMap.toSpanSingleton ℝ (4 * (4 - s ^ 2) / (s ^ 2 + 4) ^ 2)).comp
          coordZeroCLM).smulRight (collarOrthoVec v)) +
        (((ContinuousLinearMap.toSpanSingleton ℝ (16 * s / (s ^ 2 + 4) ^ 2)).comp
          coordZeroCLM).smulRight v.1) =
      coordZeroCLM.smulRight
        ((4 * (4 - s ^ 2) / (s ^ 2 + 4) ^ 2) • collarOrthoVec v +
          (16 * s / (s ^ 2 + 4) ^ 2) • v.1) := by
    ext w i; simp [ContinuousLinearMap.smulRight_apply]; ring
  rwa [hlin] at h

lemma cross2_sphereParam_deriv (v : SmoothSphere 1) (x : EuclideanSpace ℝ (Fin 1)) :
    cross2 (sphereParam v x) (fderiv ℝ (sphereParam v) x (stdBasis 1 0)) =
      -(4 / ((x 0) ^ 2 + 4)) * cross2 v.1 (collarOrthoVec v) := by
  rw [(hasFDerivAt_sphereParam v x).fderiv]
  set s := x 0
  have hd_ne : s ^ 2 + 4 ≠ 0 := by positivity
  have hev : (coordZeroCLM.smulRight
      ((4 * (4 - s ^ 2) / (s ^ 2 + 4) ^ 2) • collarOrthoVec v +
        (16 * s / (s ^ 2 + 4) ^ 2) • v.1)) (stdBasis 1 0) =
      (4 * (4 - s ^ 2) / (s ^ 2 + 4) ^ 2) • collarOrthoVec v +
        (16 * s / (s ^ 2 + 4) ^ 2) • v.1 := by
    simp [stdBasis, ContinuousLinearMap.smulRight_apply]
  rw [hev]; unfold cross2 sphereParam
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp; ring

/-! ### 2. Explicit Oriented 2-Chart Atlas on `SmoothSphere 1` -/

/-- Antipodal poles `e₀, -e₀ ∈ S¹` used for the 2-chart stereographic cover of `S¹`. -/
def sphereBasePt : Fin 2 → SmoothSphere 1
  | 0 => smoothSphereBasepoint 1
  | 1 => -smoothSphereBasepoint 1

/-- Stereographic chart on `S¹` centred away from `sphereBasePt i`. -/
def sphereCoverChart (i : Fin 2) : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1)) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  stereographic' 1 (sphereBasePt i)

/-- Explicit oriented 2-chart atlas on `SmoothSphere 1` using antipodal stereographic charts. -/
def smoothSphereOneOrientedAtlas : OrientedAtlas (𝓡 1) (SmoothSphere 1) where
  ι := Fin 2
  chart := sphereCoverChart
  mem_atlas i := ⟨sphereBasePt i, rfl⟩
  covers z := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    by_cases h : z = smoothSphereBasepoint 1
    · refine ⟨1, ?_⟩
      simp only [sphereCoverChart, sphereBasePt, stereographic'_source, mem_compl_iff, mem_singleton_iff, h]
      exact ne_neg_of_mem_unit_sphere ℝ (smoothSphereBasepoint 1)
    · exact ⟨0, by simpa [sphereCoverChart, sphereBasePt] using h⟩
  sign i := collarSign (sphereBasePt i)
  oriented i j x hx := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    let τ := (𝓡 1).extendCoordChange (sphereCoverChart i) (sphereCoverChart j)
    have hτ_open : IsOpen τ.source := by
      have h1 : (sphereCoverChart i).target ∩ (sphereCoverChart i).symm ⁻¹' (sphereCoverChart j).source = τ.source := by
        ext z; simp [τ, ModelWithCorners.extendCoordChange]
      rw [← h1]
      exact (sphereCoverChart i).continuousOn_symm.isOpen_inter_preimage
        (sphereCoverChart i).open_target (sphereCoverChart j).open_source
    have hτ_diff : HasFDerivAt τ (fderivWithin ℝ τ (Set.range (𝓡 1)) x) x := by
      have hci : sphereCoverChart i ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1) := ⟨sphereBasePt i, rfl⟩
      have hcj : sphereCoverChart j ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1) := ⟨sphereBasePt j, rfl⟩
      have hcd := ((𝓡 1).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas hci)
        (IsManifold.subset_maximalAtlas hcj)).differentiableOn
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x hx
      have hfd := hcd.hasFDerivWithinAt.hasFDerivAt (hτ_open.mem_nhds hx)
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hfd.fderiv]; exact hfd
    have hcomp_ev : (sphereParam (sphereBasePt j) ∘ τ) =ᶠ[𝓝 x] sphereParam (sphereBasePt i) := by
      filter_upwards [hτ_open.mem_nhds hx] with y hy
      have hy2 : (sphereCoverChart i).symm y ∈ (sphereCoverChart j).source := by
        simpa [τ, ModelWithCorners.extendCoordChange] using hy.2
      rw [Function.comp_apply, ← sphereParam_eq_val, ← sphereParam_eq_val]
      congr 1; exact (sphereCoverChart j).left_inv hy2
    have hchain : (fderiv ℝ (sphereParam (sphereBasePt j)) (τ x)).comp (fderivWithin ℝ τ (Set.range (𝓡 1)) x) =
        fderiv ℝ (sphereParam (sphereBasePt i)) x := by
      have h1 := (hasFDerivAt_sphereParam (sphereBasePt j) (τ x)).comp x hτ_diff
      have h2 := (hasFDerivAt_sphereParam (sphereBasePt i) x).congr_of_eventuallyEq hcomp_ev
      rw [(hasFDerivAt_sphereParam (sphereBasePt j) (τ x)).fderiv,
        (hasFDerivAt_sphereParam (sphereBasePt i) x).fderiv]
      exact h1.unique h2
    have hdet1 : (fderivWithin ℝ τ (Set.range (𝓡 1)) x) (stdBasis 1 0) =
        (fderivWithin ℝ τ (Set.range (𝓡 1)) x).det • stdBasis 1 0 := by
      have hmat : (fderivWithin ℝ τ (Set.range (𝓡 1)) x).det =
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
            (fderivWithin ℝ τ (Set.range (𝓡 1)) x).toLinearMap).det :=
        (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis _).symm
      rw [Matrix.det_fin_one] at hmat
      ext k; rw [Subsingleton.elim k 0]
      rw [hmat]; simp [LinearMap.toMatrix_apply, stdBasis]
    have hval_eq : sphereParam (sphereBasePt j) (τ x) = sphereParam (sphereBasePt i) x := hcomp_ev.eq_of_nhds
    have hcr : cross2 (sphereParam (sphereBasePt i) x) (fderiv ℝ (sphereParam (sphereBasePt i)) x (stdBasis 1 0)) =
        (fderivWithin ℝ τ (Set.range (𝓡 1)) x).det *
          cross2 (sphereParam (sphereBasePt j) (τ x)) (fderiv ℝ (sphereParam (sphereBasePt j)) (τ x) (stdBasis 1 0)) := by
      rw [← hchain, ContinuousLinearMap.comp_apply, hdet1, map_smul, ← hval_eq]
      unfold cross2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [cross2_sphereParam_deriv, cross2_sphereParam_deriv] at hcr
    have hsi := collarSign_mul_cross2 (sphereBasePt i)
    have hsj := collarSign_mul_cross2 (sphereBasePt j)
    have hjsq : ((collarSign (sphereBasePt j) : ℤ) : ℝ) * ((collarSign (sphereBasePt j) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (collarSign (sphereBasePt j)) with h | h <;> simp [h]
    have hi_pos : 0 < 4 / ((x 0) ^ 2 + 4) := by positivity
    have hj_pos : 0 < 4 / (((τ x) 0) ^ 2 + 4) := by positivity
    set si : ℝ := ((collarSign (sphereBasePt i) : ℤ) : ℝ)
    set sj : ℝ := ((collarSign (sphereBasePt j) : ℤ) : ℝ)
    set ci : ℝ := cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))
    set cj : ℝ := cross2 (sphereBasePt j).1 (collarOrthoVec (sphereBasePt j))
    set D : ℝ := (fderivWithin ℝ τ (Set.range (𝓡 1)) x).det
    have hprod : (4 / (((τ x) 0) ^ 2 + 4)) * (si * sj * D) = 4 / ((x 0) ^ 2 + 4) := by
      have h1 : si * (-(4 / ((x 0) ^ 2 + 4)) * ci) =
          si * (D * (-(4 / (((τ x) 0) ^ 2 + 4)) * cj)) := congrArg (si * ·) hcr
      have hL : si * (-(4 / ((x 0) ^ 2 + 4)) * ci) = 4 / ((x 0) ^ 2 + 4) := by
        calc si * (-(4 / ((x 0) ^ 2 + 4)) * ci) = -(4 / ((x 0) ^ 2 + 4)) * (si * ci) := by ring
          _ = 4 / ((x 0) ^ 2 + 4) := by rw [hsi]; ring
      have hR : si * (D * (-(4 / (((τ x) 0) ^ 2 + 4)) * cj)) = (4 / (((τ x) 0) ^ 2 + 4)) * (si * sj * D) := by
        calc si * (D * (-(4 / (((τ x) 0) ^ 2 + 4)) * cj))
            = (sj * sj) * si * (D * (-(4 / (((τ x) 0) ^ 2 + 4)) * cj)) := by rw [hjsq, one_mul]
          _ = -(4 / (((τ x) 0) ^ 2 + 4)) * (si * sj * D) * (sj * cj) := by ring
          _ = (4 / (((τ x) 0) ^ 2 + 4)) * (si * sj * D) := by rw [hsj]; ring
      linarith
    exact pos_of_mul_pos_right (hprod.symm ▸ hi_pos) hj_pos.le

/-! ### 3. The Angle 1-Form `ω = x dy - y dx` and `H¹_{dR}(S¹) ≠ 0` -/

/-- Coordinate 1-form `dx_j` on `EuclideanSpace ℝ (Fin 2)`. -/
private def coordFormR2 (j : Fin 2) : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  { toFun := fun v ↦ v 0 j
    map_update_add' := fun v i a b ↦ by
      rw [Subsingleton.elim i 0]; simp
    map_update_smul' := fun v i r a ↦ by
      rw [Subsingleton.elim i 0]; simp
    map_eq_zero_of_eq' := fun _ i₁ i₂ _ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne
    cont := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp (continuous_apply 0) }

/-- Linear map `w ↦ w₀ dy - w₁ dx` representing the angle 1-form on `ℝ²`. -/
def angleLinR2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (coordFormR2 1)) -
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (coordFormR2 0))

lemma angleLinR2_apply (w v : EuclideanSpace ℝ (Fin 2)) :
    angleLinR2 w (fun _ ↦ v) = cross2 w v := by
  simp [angleLinR2, cross2]; rfl

lemma formInChart_refl_euclid {d k : ℕ} (α : DiffForm (𝓡 d) (EuclideanSpace ℝ (Fin d)) k)
    (y : EuclideanSpace ℝ (Fin d)) :
    formInChart (𝓡 d) α (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) y = α y := by
  ext v
  have hctd : chartTangentDeriv (𝓡 d) (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    unfold chartTangentDeriv
    have hfun : ((𝓡 d).extendCoordChange (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d)))
        (chartAt (EuclideanSpace ℝ (Fin d)) (((OpenPartialHomeomorph.refl _).extend (𝓡 d)).symm y)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := rfl
    rw [hfun, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, fderiv_id]
    rfl
  change (α y) (fun j ↦ chartTangentDeriv (𝓡 d) (OpenPartialHomeomorph.refl _) y (v j)) = (α y) v
  rw [hctd]; rfl

/-- The smooth 1-form `ω = x dy - y dx` on `EuclideanSpace ℝ (Fin 2)`. -/
def angleFormR2 : DiffForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 1 where
  toFun := fun w ↦ angleLinR2 w
  smooth_in_chart e he := by
    have hrefl : e = OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)) := by
      simpa [atlas] using he
    subst hrefl
    refine angleLinR2.contDiff.contDiffOn.congr fun y _ ↦ ?_
    ext v
    have hctd : chartTangentDeriv (𝓡 2) (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      unfold chartTangentDeriv
      have hfun : ((𝓡 2).extendCoordChange (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)))
          (chartAt (EuclideanSpace ℝ (Fin 2)) (((OpenPartialHomeomorph.refl _).extend (𝓡 2)).symm y)) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = id := rfl
      rw [hfun, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, fderiv_id]
      rfl
    change (angleLinR2 y) (fun j ↦ chartTangentDeriv (𝓡 2) (OpenPartialHomeomorph.refl _) y (v j)) = (angleLinR2 y) v
    rw [hctd]; rfl

lemma extDeriv_angleFormR2_apply (w : EuclideanSpace ℝ (Fin 2))
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (extDeriv angleFormR2 w) v = 2 * cross2 (v 0) (v 1) := by
  have he : OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)) ∈ atlas _ (EuclideanSpace ℝ (Fin 2)) := by
    simp [atlas]
  have hw_tgt : w ∈ ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))).extend (𝓡 2)).target := by simp
  have h1 := formInChart_extDeriv angleFormR2 (IsManifold.subset_maximalAtlas he) hw_tgt
  have h2 : formInChart (𝓡 2) (extDeriv angleFormR2) (OpenPartialHomeomorph.refl _) w = extDeriv angleFormR2 w :=
    formInChart_refl_euclid (extDeriv angleFormR2) w
  rw [← h2, h1]; unfold euclidExtDeriv
  have hlin : formInChart (𝓡 2) angleFormR2 (OpenPartialHomeomorph.refl _) = fun x ↦ angleLinR2 x :=
    funext fun x ↦ formInChart_refl_euclid angleFormR2 x
  rw [hlin, ModelWithCorners.Boundaryless.range_eq_univ]
  change (extDerivWithin (fun x ↦ angleLinR2 x) Set.univ w) v = 2 * cross2 (v 0) (v 1)
  rw [extDerivWithin_apply angleLinR2.hasFDerivAt.hasFDerivWithinAt.differentiableWithinAt uniqueDiffWithinAt_univ]
  have hfd : ∀ (u : Fin 1 → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)),
      (fderivWithin ℝ (fun x ↦ angleLinR2 x u) Set.univ w) z = cross2 z (u 0) := fun u z ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (u 0 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (u 0 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ angleLinR2 x u) = L := by
      ext x
      have hu : u = fun _ ↦ u 0 := funext fun j ↦ congrArg u (Subsingleton.elim j 0)
      rw [hu, angleLinR2_apply]; simp [L, cross2]; ring
    rw [heq, fderivWithin_univ, L.fderiv]
    simp [L, cross2]; ring
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
    hfd, Fin.removeNth, Fin.succAbove_zero]
  have h10 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
  have h01 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
  rw [h10, h01]; unfold cross2; ring

/-- The angle 1-form on `SmoothSphere 1` obtained by pulling back `x dy - y dx` along `S¹ ↪ ℝ²`. -/
def angleFormSphere : DiffForm (𝓡 1) (SmoothSphere 1) 1 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  pullbackForm (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2))
    (contMDiff_coe_sphere (m := ∞)) angleFormR2

/-- Every differential 2-form on a 1-dimensional manifold vanishes identically. -/
theorem diffForm_two_eq_zero_of_dim_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    (α : DiffForm (𝓡 1) M 2) : α = 0 := by
  ext x v
  let e₁ : TangentSpace (𝓡 1) x := modelToTangent (𝓡 1) x unitVec1
  have hrep : v = fun i : Fin 2 ↦ (((modelToTangent (𝓡 1) x).symm (v i)) 0) • e₁ := by
    funext i
    apply (modelToTangent (𝓡 1) x).symm.injective
    ext j; rw [Subsingleton.elim j 0]
    simp [e₁, modelToTangent, unitVec1]
  rw [hrep, ContinuousAlternatingMap.map_smul_univ]
  have hzero : α x (fun _ : Fin 2 ↦ e₁) = 0 :=
    (α x).map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := 1) rfl (by decide)
  rw [hzero, smul_zero]; rfl

/-- The angle 1-form on `SmoothSphere 1` is closed (`d(dθ) = 0`). -/
theorem extDeriv_angleFormSphere : extDeriv angleFormSphere = 0 :=
  diffForm_two_eq_zero_of_dim_one (extDeriv angleFormSphere)

/-- The angle 1-form integrates strictly positively over the oriented circle `SmoothSphere 1`. -/
theorem smoothSphereOne_integralForm_angleForm_pos :
    0 < integralForm (𝓡 1) (stdBasis 1) smoothSphereOneOrientedAtlas angleFormSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let ρ := Classical.choose (exists_pou_subordinate (𝓡 1) smoothSphereOneOrientedAtlas)
  have hρ := Classical.choose_spec (exists_pou_subordinate (𝓡 1) smoothSphereOneOrientedAtlas)
  rw [integralForm_eq_withPOU (𝓡 1) (stdBasis 1) (isClosed_range_euclidean 1)
    smoothSphereOneOrientedAtlas ρ hρ angleFormSphere]
  unfold integralFormWithPOU
  change 0 < ∑ᶠ i : Fin 2, chartIntegral (𝓡 1) (stdBasis 1) (sphereCoverChart i)
      (collarSign (sphereBasePt i)) (DiffForm.smulFun (ρ i) angleFormSphere)
  rw [finsum_eq_sum_of_fintype]
  have hchart_val : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
      ((collarSign (sphereBasePt i) : ℤ) : ℝ) *
        (formInChart (𝓡 1) (DiffForm.smulFun (ρ i) angleFormSphere) (sphereCoverChart i) x) (stdBasis 1) =
      ρ i ((sphereCoverChart i).symm x) * (4 / ((x 0) ^ 2 + 4)) := by
    intro i x
    have hrefl_atl : OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)) ∈ atlas _ (EuclideanSpace ℝ (Fin 2)) := by
      simp [atlas]
    have hx_tgt : x ∈ ((sphereCoverChart i).extend (𝓡 1)).target := by simp [sphereCoverChart]
    have hci : sphereCoverChart i ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1) := ⟨sphereBasePt i, rfl⟩
    have hpb := formInChart_pullback_eq (J := 𝓡 2) (e₁ := sphereCoverChart i)
      (e₂ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)))
      (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2))
      (contMDiff_coe_sphere (m := ∞)) angleFormR2 (IsManifold.subset_maximalAtlas hci)
      (IsManifold.subset_maximalAtlas hrefl_atl) hx_tgt (mem_univ _)
    have hF_eq : (((OpenPartialHomeomorph.refl _).extend (𝓡 2)) ∘ Subtype.val ∘ ((sphereCoverChart i).extend (𝓡 1)).symm) =
        sphereParam (sphereBasePt i) := funext fun y ↦ sphereParam_eq_val (sphereBasePt i) y
    have hfd : fderivWithin ℝ (sphereParam (sphereBasePt i)) (Set.range (𝓡 1)) x =
        fderiv ℝ (sphereParam (sphereBasePt i)) x := by
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    have hval : (formInChart (𝓡 1) angleFormSphere (sphereCoverChart i) x) (stdBasis 1) =
        cross2 (sphereParam (sphereBasePt i) x) (fderiv ℝ (sphereParam (sphereBasePt i)) x (stdBasis 1 0)) := by
      have hpb' : formInChart (𝓡 1) angleFormSphere (sphereCoverChart i) x =
          (formInChart (𝓡 2) angleFormR2 (OpenPartialHomeomorph.refl _) (sphereParam (sphereBasePt i) x)).compContinuousLinearMap
            (fderiv ℝ (sphereParam (sphereBasePt i)) x) := by
        change formInChart (𝓡 1) (pullbackForm (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2))
          (contMDiff_coe_sphere (m := ∞)) angleFormR2) (sphereCoverChart i) x = _
        have hpb2 := hpb
        dsimp only at hpb2
        rwa [hF_eq, hfd] at hpb2
      rw [hpb', formInChart_refl_euclid]
      have hstd : (fun j : Fin 1 ↦ (fderiv ℝ (sphereParam (sphereBasePt i)) x) (stdBasis 1 j)) =
          fun _ ↦ (fderiv ℝ (sphereParam (sphereBasePt i)) x) (stdBasis 1 0) :=
        funext fun j ↦ by rw [Subsingleton.elim j 0]
      change angleLinR2 (sphereParam (sphereBasePt i) x)
        (fun j : Fin 1 ↦ (fderiv ℝ (sphereParam (sphereBasePt i)) x) (stdBasis 1 j)) = _
      rw [hstd]; exact angleLinR2_apply _ _
    change ((collarSign (sphereBasePt i) : ℤ) : ℝ) *
      (ρ i ((sphereCoverChart i).symm x) * (formInChart (𝓡 1) angleFormSphere (sphereCoverChart i) x) (stdBasis 1)) = _
    rw [hval, cross2_sphereParam_deriv]
    have hcs := collarSign_mul_cross2 (sphereBasePt i)
    calc ((collarSign (sphereBasePt i) : ℤ) : ℝ) *
          (ρ i ((sphereCoverChart i).symm x) * (-(4 / ((x 0) ^ 2 + 4)) * cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))))
        = -ρ i ((sphereCoverChart i).symm x) * (4 / ((x 0) ^ 2 + 4)) *
            (((collarSign (sphereBasePt i) : ℤ) : ℝ) * cross2 (sphereBasePt i).1 (collarOrthoVec (sphereBasePt i))) := by ring
      _ = ρ i ((sphereCoverChart i).symm x) * (4 / ((x 0) ^ 2 + 4)) := by rw [hcs]; ring
  have hterm_eq : ∀ i : Fin 2,
      chartIntegral (𝓡 1) (stdBasis 1) (sphereCoverChart i) (collarSign (sphereBasePt i))
        (DiffForm.smulFun (ρ i) angleFormSphere) =
      ∫ s : ℝ, ρ i ((sphereCoverChart i).symm (euclidFin1Equiv.symm s)) * (4 / (s ^ 2 + 4)) := fun i ↦ by
    have htgt : ((sphereCoverChart i).extend (𝓡 1)).target = Set.univ := by ext x; simp [sphereCoverChart]
    simp only [chartIntegral, htgt, setIntegral_univ, ← integral_const_mul]
    rw [show (fun x ↦ ((collarSign (sphereBasePt i) : ℤ) : ℝ) *
        (formInChart (𝓡 1) (DiffForm.smulFun (ρ i) angleFormSphere) (sphereCoverChart i) x) (stdBasis 1)) =
        (fun x ↦ ρ i ((sphereCoverChart i).symm x) * (4 / ((x 0) ^ 2 + 4))) from funext (hchart_val i)]
    exact (volume_preserving_euclidFin1Equiv.symm.integral_comp'
      (g := fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ i ((sphereCoverChart i).symm x) * (4 / ((x 0) ^ 2 + 4)))).symm
  have hcont_g : ∀ i : Fin 2,
      Continuous (fun s : ℝ ↦ ρ i ((sphereCoverChart i).symm (euclidFin1Equiv.symm s)) * (4 / (s ^ 2 + 4))) := fun i ↦ by
    have hcont_e : Continuous (fun s : ℝ ↦ euclidFin1Equiv.symm s) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
    have hcont_symm : Continuous (fun s : ℝ ↦ (sphereCoverChart i).symm (euclidFin1Equiv.symm s)) :=
      (continuousOn_univ.mp (by simpa [sphereCoverChart] using (sphereCoverChart i).continuousOn_invFun)).comp
        hcont_e
    exact ((ρ i).2.continuous.comp hcont_symm).mul
      (continuous_const.div ((continuous_pow 2).add continuous_const) fun s ↦ by positivity)
  have hint_g : ∀ i : Fin 2,
      Integrable (fun s : ℝ ↦ ρ i ((sphereCoverChart i).symm (euclidFin1Equiv.symm s)) * (4 / (s ^ 2 + 4))) volume := fun i ↦ by
    have hdom : Integrable (fun s : ℝ ↦ 4 * (1 + s ^ 2)⁻¹) volume := integrable_inv_one_add_sq.const_mul 4
    refine hdom.mono' (hcont_g i).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    have h0 : 0 ≤ ρ i ((sphereCoverChart i).symm (euclidFin1Equiv.symm s)) := ρ.nonneg i _
    have h1 : ρ i ((sphereCoverChart i).symm (euclidFin1Equiv.symm s)) ≤ 1 := ρ.le_one i _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (by positivity))]
    have hfrac : 4 / (s ^ 2 + 4) ≤ 4 * (1 + s ^ 2)⁻¹ := by
      have hle : 1 + s ^ 2 ≤ s ^ 2 + 4 := by linarith
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) (by norm_num)
    calc _ ≤ 1 * (4 / (s ^ 2 + 4)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 / (s ^ 2 + 4) := one_mul _
      _ ≤ 4 * (1 + s ^ 2)⁻¹ := hfrac
  have hnonneg : ∀ i : Fin 2,
      0 ≤ ∫ s : ℝ, ρ i ((sphereCoverChart i).symm (euclidFin1Equiv.symm s)) * (4 / (s ^ 2 + 4)) := fun i ↦
    integral_nonneg fun s ↦ mul_nonneg (ρ.nonneg i _) (by positivity)
  let z₀ : SmoothSphere 1 := (sphereCoverChart 0).symm 0
  have hsum1 : ∑ i : Fin 2, ρ i z₀ = 1 := by
    have h1 := ρ.sum_eq_one (x := z₀) (mem_univ _)
    change ∑ᶠ i : Fin 2, ρ i z₀ = 1 at h1
    rwa [finsum_eq_sum_of_fintype] at h1
  have hex : ∃ i : Fin 2, 0 < ρ i z₀ := by
    by_contra hall; push Not at hall
    have hle : ∑ i : Fin 2, ρ i z₀ ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hz₀_src : z₀ ∈ (sphereCoverChart i₀).source := hρ i₀ (subset_tsupport _ hi₀.ne')
  let s₀ : ℝ := euclidFin1Equiv ((sphereCoverChart i₀) z₀)
  have hpos_i0 : 0 < ∫ s : ℝ, ρ i₀ ((sphereCoverChart i₀).symm (euclidFin1Equiv.symm s)) * (4 / (s ^ 2 + 4)) := by
    have hne0 : ρ i₀ ((sphereCoverChart i₀).symm (euclidFin1Equiv.symm s₀)) * (4 / (s₀ ^ 2 + 4)) ≠ 0 := by
      have hinv : (sphereCoverChart i₀).symm (euclidFin1Equiv.symm s₀) = z₀ := by
        simp only [s₀, MeasurableEquiv.symm_apply_apply]; exact (sphereCoverChart i₀).left_inv hz₀_src
      rw [hinv]; exact mul_ne_zero hi₀.ne' (by positivity)
    exact integral_pos_of_integrable_nonneg_nonzero (hcont_g i₀) (hint_g i₀)
      (fun s ↦ mul_nonneg (ρ.nonneg i₀ _) (by positivity)) hne0
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm_eq i)]
  exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hpos_i0⟩

/-- The angle 1-form defines a nonzero de Rham cohomology class `[dθ] ≠ 0` in `H¹_{dR}(S¹)`. -/
theorem deRhamMk_angleFormSphere_ne_zero :
    deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere ≠ 0 :=
  deRhamMk_ne_zero_of_integral_ne_zero smoothSphereOneOrientedAtlas angleFormSphere
    extDeriv_angleFormSphere smoothSphereOne_integralForm_angleForm_pos.ne'

/-- First de Rham cohomology of the circle `S¹` is nontrivial: `H¹_{dR}(S¹) ≠ 0`. -/
theorem smoothSphereOne_deRham_nontrivial :
    Nontrivial (DeRhamCohomology (𝓡 1) (SmoothSphere 1) 1) :=
  ⟨⟨deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere, 0,
    deRhamMk_angleFormSphere_ne_zero⟩⟩

end SymmetryPhysics.Topology.GeometricBordism
